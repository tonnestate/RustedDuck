//! Native HTTPS fetch policy. Limits cover bytes admitted to the Git
//! protocol, per-entry/decode workspace, request count and cooperative
//! deadline. TLS/socket buffering and total RSS are not counted as bytes.
use super::ExternalVerifyError;
use gix::protocol::transport::client::blocking_io::http;
use http::Http;
use std::io::{self,BufRead,Read,Write};
use std::sync::{Arc,Mutex,atomic::{AtomicU8,AtomicU64,Ordering}};
use std::time::{Duration,Instant};
type Result<T>=std::result::Result<T,ExternalVerifyError>;

#[derive(Clone,Copy,Debug,Eq,PartialEq)]
pub struct GitNetworkLimits{
    pub max_transfer_bytes:u64,
    pub max_decode_bytes:u64,
    pub max_requests:u64,
    pub timeout_seconds:u64,
}
impl Default for GitNetworkLimits{
    fn default()->Self{
        Self{max_transfer_bytes:512*1024*1024,max_decode_bytes:64*1024*1024,
            max_requests:128,timeout_seconds:120}
    }
}
impl GitNetworkLimits{
    pub(super) fn validate(self)->Result<()>{
        if self.max_transfer_bytes==0||self.max_decode_bytes==0||
            self.max_decode_bytes>i64::MAX as u64||self.max_requests==0||
            self.timeout_seconds==0||self.timeout_seconds>86_400{
            return Err(ExternalVerifyError::Limit);
        }
        Ok(())
    }
}
fn https_scope(s:&str)->Result<String>{
    if !s.starts_with("https://")||s.len()>4096||
        s.bytes().any(|b|b.is_ascii_whitespace()||b.is_ascii_control()||
            matches!(b,b'@'|b'?'|b'#'|b'\\')){
        return Err(ExternalVerifyError::RemoteRejected);
    }
    let url=gix::url::parse(s).map_err(|_|ExternalVerifyError::RemoteRejected)?;
    if url.scheme!=gix::url::Scheme::Https||url.user().is_some()||url.password().is_some()||
        !url.host().is_some_and(|host|!host.is_empty()&&!host.starts_with('-')){
        return Err(ExternalVerifyError::RemoteRejected);
    }
    Ok(url.to_bstring().to_string())
}
/// Intentionally no Debug, Display, serialization or credential storage.
pub(super) struct HttpsCredentials{scope:String,username:String,token:String}
impl HttpsCredentials{
    pub(super) fn new(url:&str,username:String,token:String)->Result<Self>{
        if username.is_empty()||username.len()>1024||username.contains(':')||
            token.is_empty()||token.len()>16*1024||
            username.chars().chain(token.chars()).any(char::is_control){
            return Err(ExternalVerifyError::AuthenticationRejected);
        }
        Ok(Self{scope:https_scope(url)?,username,token})
    }
}
const LIMIT:u8=1;
const TIMEOUT:u8=2;
const AUTH:u8=3;
const SCOPE:u8=4;
struct Budget{
    remaining:AtomicU64,requests:AtomicU64,failed:AtomicU8,deadline:Instant,
}
impl Budget{
    fn new(limits:GitNetworkLimits)->Result<Self>{
        limits.validate()?;
        let deadline=Instant::now().checked_add(Duration::from_secs(limits.timeout_seconds))
            .ok_or(ExternalVerifyError::Limit)?;
        Ok(Self{remaining:AtomicU64::new(limits.max_transfer_bytes),
            requests:AtomicU64::new(limits.max_requests),failed:AtomicU8::new(0),deadline})
    }
    fn mark(&self,code:u8){
        let _=self.failed.compare_exchange(0,code,Ordering::Relaxed,Ordering::Relaxed);
    }
    fn time_left(&self)->io::Result<Duration>{
        let left=self.deadline.saturating_duration_since(Instant::now());
        if left.is_zero(){
            self.mark(TIMEOUT);return Err(io::Error::new(io::ErrorKind::TimedOut,"Git network deadline"));
        }
        if self.failed.load(Ordering::Relaxed)!=0{
            return Err(io::Error::other("Git network policy rejected"));
        }
        Ok(left)
    }
    fn available(&self)->io::Result<usize>{
        self.time_left()?;
        Ok(usize::try_from(self.remaining.load(Ordering::Relaxed)).unwrap_or(usize::MAX))
    }
    fn charge(&self,n:usize){
        if self.remaining.fetch_update(Ordering::Relaxed,Ordering::Relaxed,
            |left|left.checked_sub(n as u64)).is_err(){
            self.mark(LIMIT);
        }
    }
    fn request(&self)->io::Result<()>{
        self.time_left()?;
        if self.requests.fetch_update(Ordering::Relaxed,Ordering::Relaxed,
            |left|left.checked_sub(1)).is_err(){
            self.mark(LIMIT);return Err(io::Error::other("Git request limit"));
        }
        Ok(())
    }
    fn limit(&self)->io::Error{
        self.mark(LIMIT);io::Error::other("Git transfer byte limit")
    }
    fn status(&self)->Result<()>{
        // Record expiration after the receive stage even when a downstream
        // library error has hidden the original I/O error.
        if Instant::now()>=self.deadline{self.mark(TIMEOUT);}
        match self.failed.load(Ordering::Relaxed){
            0=>Ok(()),TIMEOUT=>Err(ExternalVerifyError::NetworkTimeout),
            AUTH=>Err(ExternalVerifyError::AuthenticationRejected),
            SCOPE=>Err(ExternalVerifyError::RemoteRejected),
            _=>Err(ExternalVerifyError::Limit),
        }
    }
}
/// Gitoxide reads HTTP headers and bodies serially. Only expose up to the
/// remaining common budget, including through BufRead::fill_buf.
struct MeteredRead<T>{inner:T,budget:Arc<Budget>,exposed:usize}
impl<T> MeteredRead<T>{
    fn new(inner:T,budget:Arc<Budget>)->Self{Self{inner,budget,exposed:0}}
}
impl<T:BufRead> Read for MeteredRead<T>{
    fn read(&mut self,out:&mut [u8])->io::Result<usize>{
        if out.is_empty(){return Ok(0);}
        let data=self.fill_buf()?;
        let n=data.len().min(out.len());out[..n].copy_from_slice(&data[..n]);
        self.consume(n);Ok(n)
    }
}
impl<T:BufRead> BufRead for MeteredRead<T>{
    fn fill_buf(&mut self)->io::Result<&[u8]>{
        let left=self.budget.available()?;
        let bytes=self.inner.fill_buf()?;
        if left==0&&!bytes.is_empty(){return Err(self.budget.limit());}
        self.exposed=left.min(bytes.len());
        Ok(&bytes[..self.exposed])
    }
    fn consume(&mut self,amt:usize){
        let n=amt.min(self.exposed);
        if amt!=n{self.budget.mark(LIMIT);}
        self.inner.consume(n);self.budget.charge(n);self.exposed-=n;
    }
}
struct MeteredWrite<T>{inner:T,budget:Arc<Budget>}
impl<T:Write> Write for MeteredWrite<T>{
    fn write(&mut self,data:&[u8])->io::Result<usize>{
        if data.is_empty(){return Ok(0);}
        let left=self.budget.available()?;
        if left==0{return Err(self.budget.limit());}
        let n=self.inner.write(&data[..data.len().min(left)])?;
        self.budget.charge(n);Ok(n)
    }
    fn flush(&mut self)->io::Result<()>{self.budget.time_left()?;self.inner.flush()}
}
fn permitted_endpoint(scope:&str,url:&str,base:&str,post:bool)->bool{
    if base!=scope{return false;}
    let prefix=scope.trim_end_matches('/');
    let suffix=if post{"/git-upload-pack"}else{"/info/refs?service=git-upload-pack"};
    url==format!("{prefix}{suffix}")
}
fn policy_error()->gix::Error{gix::error::message("RustedDuck Git network policy rejected").raise()}

/// Wrap Gitoxide's existing reqwest backend, with no change to the Git
/// protocol implementation. Reject all requests outside the exact repo
/// endpoints and override all externally supplied HTTP configuration.
struct BoundedHttp<H>{inner:H,scope:String,budget:Arc<Budget>}
impl<H:Http> BoundedHttp<H>{
    fn admit(&self,url:&str,base:&str,post:bool)->gix::Result<()>{
        if !permitted_endpoint(&self.scope,url,base,post){
            self.budget.mark(SCOPE);return Err(policy_error());
        }
        self.budget.request().map_err(|_|policy_error())
    }
    fn options(&self)->http::Options{
        let client_budget=self.budget.clone();
        let request_budget=self.budget.clone();
        let backend=http::reqwest::Options{
            configure_client:Some(Box::new(move |builder|{
                let remaining=client_budget.time_left().map_err(|_|policy_error())?;
                Ok(builder.no_proxy().https_only(true).timeout(remaining)
                    .connect_timeout(remaining.min(Duration::from_secs(20))))
            })),
            configure_request:Some(Box::new(move |request|{
                let remaining=request_budget.time_left().map_err(|_|policy_error())?;
                *request.timeout_mut()=Some(remaining);Ok(())
            })),
        };
        http::Options{
            follow_redirects:http::options::FollowRedirects::None,
            ssl_verify:true,proxy:Some(String::new()),verbose:false,
            backend:Some(Arc::new(Mutex::new(backend))),..Default::default()
        }
    }
}
impl<H:Http> Http for BoundedHttp<H>{
    type Headers=MeteredRead<H::Headers>;
    type ResponseBody=MeteredRead<H::ResponseBody>;
    type PostBody=MeteredWrite<H::PostBody>;
    fn get(&mut self,url:&str,base_url:&str,headers:impl IntoIterator<Item=impl AsRef<str>>)
        ->gix::Result<http::GetResponse<Self::Headers,Self::ResponseBody>>{
        self.admit(url,base_url,false)?;
        let r=self.inner.get(url,base_url,headers)?;
        Ok(http::GetResponse{headers:MeteredRead::new(r.headers,self.budget.clone()),
            body:MeteredRead::new(r.body,self.budget.clone())})
    }
    fn post(&mut self,url:&str,base_url:&str,headers:impl IntoIterator<Item=impl AsRef<str>>,
        body:http::PostBodyDataKind)
        ->gix::Result<http::PostResponse<Self::Headers,Self::ResponseBody,Self::PostBody>>{
        self.admit(url,base_url,true)?;
        let r=self.inner.post(url,base_url,headers,body)?;
        Ok(http::PostResponse{headers:MeteredRead::new(r.headers,self.budget.clone()),
            body:MeteredRead::new(r.body,self.budget.clone()),
            post_body:MeteredWrite{inner:r.post_body,budget:self.budget.clone()}})
    }
    fn configure(&mut self,_:&dyn std::any::Any)->gix::Result<()>{
        let options=self.options();self.inner.configure(&options)
    }
}
fn authenticate(action:gix::credentials::helper::Action,scope:&str,
    credentials:Option<&HttpsCredentials>,budget:&Budget)
    ->gix::Result<Option<gix::credentials::protocol::Outcome>>{
    use gix::credentials::{helper::Action,protocol::Outcome};
    match action{
        Action::Get(ctx)=>{
            let same=ctx.url.as_ref().is_some_and(|u|{
                let bytes:&[u8]=u.as_ref();bytes==scope.as_bytes()
            });
            let Some(c)=credentials.filter(|c|same&&c.scope==scope) else{
                budget.mark(AUTH);return Err(policy_error());
            };
            Ok(Some(Outcome{
                credentials:gix::sec::identity::Credentials::UsernamePassword{
                    username:c.username.clone(),password:c.token.clone(),oauth_refresh_token:None,
                },
                next:ctx.into(),
            }))
        }
        Action::Store(_)=>Ok(None),
        Action::Erase(_)=>{budget.mark(AUTH);Ok(None)}
    }
}
pub(super) fn fetch(remote:&gix::Remote<'_>,limits:GitNetworkLimits,
    credentials:Option<&HttpsCredentials>)->Result<()>{
    let (url,version)=remote.sanitized_url_and_version(gix::remote::Direction::Fetch)
        .map_err(|_|ExternalVerifyError::RemoteRejected)?;
    let scope=https_scope(&url.to_bstring().to_string())?;
    if credentials.is_some_and(|c|c.scope!=scope){return Err(ExternalVerifyError::AuthenticationRejected);}
    let budget=Arc::new(Budget::new(limits)?);
    let mut backend=BoundedHttp{inner:http::reqwest::Remote::default(),scope:scope.clone(),budget:budget.clone()};
    backend.configure(&()).map_err(|_|ExternalVerifyError::GitFailed)?;
    let transport=http::Transport::new_http(backend,url,version,false);
    let connection=remote.to_connection_with_transport(transport)
        .with_transport_options(Box::new(()))
        .with_credentials(|action|authenticate(action,&scope,credentials,&budget));
    let outcome=(||{
        let prepared=connection.prepare_fetch(gix::progress::Discard,Default::default())?;
        prepared.receive(gix::progress::Discard,&||budget.time_left().is_err())?;
        Ok::<(),gix::Error>(())
    })();
    budget.status()?;
    outcome.map_err(|_|ExternalVerifyError::GitFailed)
}
#[cfg(test)]
mod tests{
    use super::*;
    fn budget(bytes:u64,requests:u64)->Arc<Budget>{
        Arc::new(Budget::new(GitNetworkLimits{max_transfer_bytes:bytes,max_requests:requests,..Default::default()}).unwrap())
    }
    #[test]
    fn exact_combined_header_body_upload_limit_and_overflow(){
        let b=budget(8,3);
        let mut head=MeteredRead::new(io::Cursor::new(b"ab"),b.clone());
        let mut out=Vec::new();head.read_to_end(&mut out).unwrap();
        let mut upload=MeteredWrite{inner:Vec::new(),budget:b.clone()};
        upload.write_all(b"cd").unwrap();
        let mut body=MeteredRead::new(io::Cursor::new(b"efgh"),b.clone());
        body.read_to_end(&mut out).unwrap();assert_eq!(&out,b"abefgh");
        assert!(b.status().is_ok());
        let mut extra=MeteredRead::new(io::Cursor::new(b"x"),b.clone());
        assert!(extra.read_to_end(&mut out).is_err());
        assert!(matches!(b.status(),Err(ExternalVerifyError::Limit)));
    }
    #[test]
    fn request_cap_and_deadline(){
        let b=budget(10,1);b.request().unwrap();assert!(b.request().is_err());
        assert!(matches!(b.status(),Err(ExternalVerifyError::Limit)));
        let mut b=Budget::new(GitNetworkLimits::default()).unwrap();
        b.deadline=Instant::now();assert!(b.time_left().is_err());
        assert!(matches!(b.status(),Err(ExternalVerifyError::NetworkTimeout)));
    }
    #[test]
    fn scope_and_credentials_are_exact_and_never_approved_into_storage(){
        use gix::credentials::helper::Action;
        let scope=https_scope("https://example.invalid/team/repo.git").unwrap();
        let c=HttpsCredentials::new(&scope,"user".into(),"test-secret".into()).unwrap();
        assert!(permitted_endpoint(&scope,&format!("{scope}/git-upload-pack"),&scope,true));
        assert!(permitted_endpoint(&scope,&format!("{scope}/info/refs?service=git-upload-pack"),&scope,false));
        assert!(!permitted_endpoint(&scope,&format!("{scope}/git-receive-pack"),&scope,true));
        assert!(!permitted_endpoint(&scope,"https://other.invalid/git-upload-pack",&scope,true));
        assert!(https_scope("https://u@example.invalid/repo").is_err());
        assert!(HttpsCredentials::new(&scope,"a:b".into(),"token".into()).is_err());
        let b=budget(10,5);
        let got=authenticate(Action::get_for_url(scope.as_str()),&scope,Some(&c),&b).unwrap().unwrap();
        assert!(matches!(got.credentials,gix::sec::identity::Credentials::UsernamePassword{..}));
        assert!(authenticate(got.next.store(),&scope,Some(&c),&b).unwrap().is_none());
        assert!(authenticate(Action::get_for_url("https://example.invalid/another.git"),&scope,Some(&c),&b).is_err());
        assert!(matches!(b.status(),Err(ExternalVerifyError::AuthenticationRejected)));
    }
}
