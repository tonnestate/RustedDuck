package io.rustedduck.jdbc;

import java.io.File;
import java.io.IOException;
import java.lang.reflect.*;
import java.math.*;
import java.nio.*;
import java.sql.*;
import java.time.*;
import java.util.*;
import java.util.logging.Logger;

/**
 * JDBC interface adapter. Dynamic proxies explicitly reject unsupported
 * methods; the native Rust library owns SQL, parameter binding and MVCC.
 */
public final class RustedDuckDriver implements Driver {
    private static final String PREFIX="jdbc:rustedduck:";
    private static final Map<String,Owner> OWNERS=new HashMap<>();
    static {
        try { DriverManager.registerDriver(new RustedDuckDriver()); }
        catch(SQLException e){throw new ExceptionInInitializerError(e);}
    }
    @Override public boolean acceptsURL(String url){return url!=null&&url.startsWith(PREFIX);}
    @Override public Connection connect(String url,Properties properties)throws SQLException{
        if(!acceptsURL(url))return null;
        if(properties!=null&&!properties.isEmpty())throw unsupported("connection properties");
        String path=url.substring(PREFIX.length());
        Owner owner=acquire(path);long id;
        try{id=Native.handle(2,owner.handle,Native.EMPTY);}
        catch(SQLException|RuntimeException|Error e){release(owner);throw e;}
        Conn handler=new Conn(owner,id,url);handler.proxy=proxy(Connection.class,handler);return handler.proxy;
    }
    @Override public DriverPropertyInfo[] getPropertyInfo(String url,Properties p){return new DriverPropertyInfo[0];}
    @Override public int getMajorVersion(){return 0;}
    @Override public int getMinorVersion(){return 1;}
    @Override public boolean jdbcCompliant(){return false;}
    @Override public Logger getParentLogger(){return Logger.getLogger("io.rustedduck.jdbc");}

    static SQLFeatureNotSupportedException unsupported(String m){return new SQLFeatureNotSupportedException(m+" is not supported","0A000");}
    static SQLException invalid(String m){return new SQLException(m,"HY000");}
    static final class Owner {
        final String key;final long handle;int refs=1;
        Owner(String key,long handle){this.key=key;this.handle=handle;}
    }
    private static synchronized Owner acquire(String path)throws SQLException{
        if(path.isEmpty()||path.equals(":memory:"))return new Owner(null,Native.handle(0,0,Native.utf8(":memory:")));
        final String key;
        try{key=new File(path).getCanonicalPath();}catch(IOException e){throw new SQLException("invalid database path",e);}
        Owner previous=OWNERS.get(key);
        if(previous!=null){previous.refs++;return previous;}
        Owner owner=new Owner(key,Native.handle(0,0,Native.utf8(key)));OWNERS.put(key,owner);return owner;
    }
    private static synchronized void release(Owner owner)throws SQLException{
        if(--owner.refs==0){
            if(owner.key!=null)OWNERS.remove(owner.key);
            Native.call(1,owner.handle);
        }
    }
    @SuppressWarnings("unchecked")
    static <T>T proxy(Class<T> type,InvocationHandler h){
        return (T)Proxy.newProxyInstance(RustedDuckDriver.class.getClassLoader(),new Class<?>[]{type},h);
    }
    abstract static class Handler implements InvocationHandler {
        @Override public final Object invoke(Object proxy,Method method,Object[] args)throws Throwable{
            String name=method.getName();Object[] a=args==null?new Object[0]:args;
            if(method.getDeclaringClass()==Object.class){
                return switch(name){case "toString"->"RustedDuck "+proxy.getClass().getInterfaces()[0].getSimpleName();
                    case "hashCode"->System.identityHashCode(proxy);case "equals"->proxy==a[0];default->throw unsupported(name);};
            }
            if(name.equals("isWrapperFor"))return ((Class<?>)a[0]).isInstance(proxy);
            if(name.equals("unwrap")){
                if(((Class<?>)a[0]).isInstance(proxy))return proxy;
                throw invalid("not a wrapper for "+a[0]);
            }
            return dispatch(name,a);
        }
        abstract Object dispatch(String name,Object[] a)throws SQLException;
    }
    static final class Conn extends Handler {
        final Owner owner;final long id;final String url;Connection proxy;
        boolean closed=false,autoCommit=true;
        final Set<Stmt> statements=Collections.newSetFromMap(new IdentityHashMap<>());
        Conn(Owner owner,long id,String url){this.owner=owner;this.id=id;this.url=url;}
        void check()throws SQLException{if(closed)throw new SQLException("connection closed","08003");}
        int state()throws SQLException{return Native.read(Native.call(19,id)).getInt();}
        void beforeExecute()throws SQLException{check();if(!autoCommit&&state()==0)Native.call(16,id);}
        void end(boolean commit)throws SQLException{if(state()!=0)Native.call(commit?17:18,id);}
        void close()throws SQLException{
            if(closed)return;SQLException failure=null;
            for(Stmt s:new ArrayList<>(statements))try{s.close();}catch(SQLException e){if(failure==null)failure=e;else failure.addSuppressed(e);}
            try{Native.call(3,id);}catch(SQLException e){if(failure==null)failure=e;else failure.addSuppressed(e);}
            closed=true;
            try{release(owner);}catch(SQLException e){if(failure==null)failure=e;else failure.addSuppressed(e);}
            if(failure!=null)throw failure;
        }
        private void cursorOptions(Object[] a,int start)throws SQLException{
            if(a.length>=start+2&&((Integer)a[start]!=ResultSet.TYPE_FORWARD_ONLY||
                (Integer)a[start+1]!=ResultSet.CONCUR_READ_ONLY))throw unsupported("scrollable/updatable result sets");
            if(a.length==start+3&&(Integer)a[start+2]!=ResultSet.HOLD_CURSORS_OVER_COMMIT)
                throw unsupported("cursor holdability");
        }
        @Override synchronized Object dispatch(String n,Object[] a)throws SQLException{
            if(n.equals("close")){close();return null;}
            if(n.equals("isClosed"))return closed;
            if(n.equals("isValid")){if((Integer)a[0]<0)throw invalid("negative timeout");return !closed;}
            check();
            switch(n){
                case "createStatement":{
                    cursorOptions(a,0);Stmt s=new Stmt(this,0,0);s.proxy=proxy(Statement.class,s);statements.add(s);return s.proxy;
                }
                case "prepareStatement":{
                    if(a.length==2&&(!(a[1] instanceof Integer)||((Integer)a[1])!=Statement.NO_GENERATED_KEYS))
                        throw unsupported("generated keys");
                    cursorOptions(a,1);
                    long p=Native.handle(5,id,Native.utf8((String)a[0]));
                    try{
                        int count=Math.toIntExact(Native.read(Native.call(7,p)).getLong());
                        Stmt s=new Stmt(this,p,count);s.proxy=proxy(PreparedStatement.class,s);statements.add(s);return s.proxy;
                    }catch(SQLException|RuntimeException e){Native.call(6,p);throw e;}
                }
                case "getAutoCommit":return autoCommit;
                case "setAutoCommit":{
                    boolean next=(Boolean)a[0];if(next!=autoCommit){if(next)end(true);autoCommit=next;}return null;
                }
                case "commit":case "rollback":{
                    if(a.length!=0)throw unsupported("savepoint rollback");
                    if(autoCommit)throw invalid("transaction control in autoCommit mode");
                    end(n.equals("commit"));return null;
                }
                case "getTransactionIsolation":return Connection.TRANSACTION_REPEATABLE_READ;
                case "setTransactionIsolation":
                    if((Integer)a[0]!=Connection.TRANSACTION_REPEATABLE_READ)throw unsupported("transaction isolation");return null;
                case "getHoldability":return ResultSet.HOLD_CURSORS_OVER_COMMIT;
                case "setHoldability":
                    if((Integer)a[0]!=ResultSet.HOLD_CURSORS_OVER_COMMIT)throw unsupported("cursor holdability");return null;
                case "isReadOnly":return false;
                case "setReadOnly":if((Boolean)a[0])throw unsupported("read-only connection");return null;
                case "getCatalog":return null;
                case "getSchema":return "main";
                case "setSchema":if(!"main".equals(a[0]))throw unsupported("default schema change");return null;
                case "nativeSQL":return a[0];
                case "getWarnings":return null;
                case "clearWarnings":return null;
                case "getNetworkTimeout":return 0;
                case "getMetaData":return proxy(DatabaseMetaData.class,new DbMeta(this));
                default:throw unsupported("Connection."+n);
            }
        }
    }
    static final class Stmt extends Handler {
        final Conn conn;final long prepared;final int parameterCount;Statement proxy;
        static final int MAX_BATCH_ITEMS=4096;
        static final long MAX_BATCH_BYTES=16L*1024*1024;
        final List<Object> batch=new ArrayList<>();final Param[] bindings;
        long batchBytes=0;
        boolean closed=false,closeOnCompletion=false;Result current;long update=-1;
        int fetchSize=0;long maxRows=0;
        Stmt(Conn c,long p,int count){conn=c;prepared=p;parameterCount=count;bindings=new Param[count];}
        void check()throws SQLException{conn.check();if(closed)throw invalid("statement closed");}
        void clearResult()throws SQLException{if(current!=null){Result old=current;current=null;old.close(false);}update=-1;}
        void close()throws SQLException{
            if(closed)return;closed=true;SQLException failure=null;
            try{clearResult();}catch(SQLException e){failure=e;}
            try{if(prepared!=0)Native.call(6,prepared);}catch(SQLException e){if(failure==null)failure=e;else failure.addSuppressed(e);}
            batch.clear();batchBytes=0;conn.statements.remove(this);if(failure!=null)throw failure;
        }
        void requirePrepared()throws SQLException{if(prepared==0)throw invalid("not a prepared statement");}
        static long parameterBytes(Param[] values,boolean complete)throws SQLException{
            long bytes=0;
            for(int i=0;i<values.length;i++){
                Param p=values[i];
                if(p==null){if(complete)throw invalid("unbound parameter "+(i+1));continue;}
                bytes+=Math.max(128L,2L*p.bytes.length+2);
                if(bytes>1_048_576)throw invalid("bound parameter byte limit");
            }
            return bytes;
        }
        void bindAll(Param[] values)throws SQLException{
            parameterBytes(values,true);
            Native.call(9,prepared);
            for(int i=0;i<values.length;i++){
                Param p=values[i];
                Native.call(8,prepared,i+1,p.kind,p.bytes);
            }
        }
        void addBatchItem(Object value,long bytes)throws SQLException{
            if(batch.size()>=MAX_BATCH_ITEMS||bytes>MAX_BATCH_BYTES-batchBytes)
                throw invalid("JDBC batch resource limit");
            batch.add(value);batchBytes+=bytes;
        }
        boolean execute(String sql,Param[] values)throws SQLException{
            clearResult();
            if(prepared!=0){
                if(sql!=null)throw invalid("SQL text not allowed on PreparedStatement");
                bindAll(values);
            }else if(sql==null)throw invalid("SQL text required");
            conn.beforeExecute();
            long handle=prepared!=0?Native.handle(10,prepared,Native.EMPTY):Native.handle(4,conn.id,Native.utf8(sql));
            try{
                ByteBuffer info=Native.read(Native.call(12,handle));int kind=info.getInt();
                long rows=info.getLong(),cols=info.getLong(),affected=info.getLong();
                if(kind==0){update=affected;Native.call(11,handle);return false;}
                if(kind!=1)throw invalid("invalid native result kind");
                Result r=new Result(this,handle,rows,Math.toIntExact(cols),maxRows);
                r.proxy=proxy(ResultSet.class,r);current=r;return true;
            }catch(SQLException|RuntimeException e){try{Native.call(11,handle);}catch(SQLException x){e.addSuppressed(x);}throw e;}
        }
        void set(int index,Param value)throws SQLException{
            requirePrepared();if(index<1||index>bindings.length)throw invalid("parameter index out of range");
            Param previous=bindings[index-1];bindings[index-1]=value;
            try{parameterBytes(bindings,false);}catch(SQLException e){bindings[index-1]=previous;throw e;}
        }
        @Override Object dispatch(String n,Object[] a)throws SQLException{
            synchronized(conn){
                if(n.equals("close")){close();return null;}
                if(n.equals("isClosed"))return closed||conn.closed;
                check();
                switch(n){
                    case "execute":case "executeQuery":case "executeUpdate":case "executeLargeUpdate":{
                        if(a.length>1)throw unsupported("generated keys");
                        boolean rows=execute(a.length==0?null:(String)a[0],bindings);
                        if(n.equals("execute"))return rows;
                        if(n.equals("executeQuery")){if(!rows)throw invalid("no result set");return current.proxy;}
                        if(rows){clearResult();throw invalid("query returned rows");}
                        if(n.equals("executeLargeUpdate"))return update;
                        return narrow(update);
                    }
                    case "getResultSet":return current==null?null:current.proxy;
                    case "getUpdateCount":return narrow(update);
                    case "getLargeUpdateCount":return update;
                    case "getMoreResults":
                        if(a.length!=0&&(Integer)a[0]!=Statement.CLOSE_CURRENT_RESULT)throw unsupported("multiple retained results");
                        clearResult();return false;
                    case "getConnection":return conn.proxy;
                    case "clearParameters":requirePrepared();Arrays.fill(bindings,null);Native.call(9,prepared);return null;
                    case "setNull":if(a.length!=2)throw unsupported("typed null name");set((Integer)a[0],Param.of(null));return null;
                    case "setObject":
                        if(a.length!=2)throw unsupported("explicit parameter conversion");
                        set((Integer)a[0],Param.of(a[1]));return null;
                    case "setBoolean":case "setByte":case "setShort":case "setInt":case "setLong":
                    case "setFloat":case "setDouble":case "setBigDecimal":case "setString":case "setNString":
                    case "setBytes":case "setDate":case "setTime":case "setTimestamp":
                        if(a.length!=2)throw unsupported("Calendar or stream parameter conversion");
                        set((Integer)a[0],Param.of(a[1]));return null;
                    case "getParameterMetaData":requirePrepared();return proxy(ParameterMetaData.class,new Params(parameterCount));
                    case "addBatch":
                        if(prepared!=0){
                            if(a.length!=0)throw invalid("prepared batch takes no SQL");
                            addBatchItem(bindings.clone(),parameterBytes(bindings,true));
                        }else{
                            if(a.length!=1)throw invalid("SQL batch item required");
                            String sql=(String)a[0];addBatchItem(sql,2L*sql.length()+64);
                        }return null;
                    case "clearBatch":batch.clear();batchBytes=0;return null;
                    case "executeBatch":case "executeLargeBatch":{
                        long[] counts=new long[batch.size()];int i=0;
                        try{
                            for(Object item:batch){
                                boolean rows=prepared==0?execute((String)item,bindings):execute(null,(Param[])item);
                                if(rows){clearResult();throw invalid("batch item returned rows");}
                                counts[i++]=update;
                            }
                        }catch(SQLException e){throw new BatchUpdateException(e.getMessage(),e.getSQLState(),e.getErrorCode(),Arrays.copyOf(counts,i),e);}
                        finally{batch.clear();batchBytes=0;}
                        if(n.equals("executeLargeBatch"))return counts;
                        int[] small=new int[counts.length];for(int j=0;j<small.length;j++)small[j]=narrow(counts[j]);return small;
                    }
                    case "getFetchSize":return fetchSize;
                    case "setFetchSize":if((Integer)a[0]<0)throw invalid("negative fetch size");fetchSize=(Integer)a[0];return null;
                    case "getMaxRows":return narrow(maxRows);
                    case "getLargeMaxRows":return maxRows;
                    case "setMaxRows":case "setLargeMaxRows":
                        long max=((Number)a[0]).longValue();if(max<0)throw invalid("negative max rows");maxRows=max;return null;
                    case "getResultSetType":return ResultSet.TYPE_FORWARD_ONLY;
                    case "getResultSetConcurrency":return ResultSet.CONCUR_READ_ONLY;
                    case "getResultSetHoldability":return ResultSet.HOLD_CURSORS_OVER_COMMIT;
                    case "getFetchDirection":return ResultSet.FETCH_FORWARD;
                    case "setFetchDirection":if((Integer)a[0]!=ResultSet.FETCH_FORWARD)throw unsupported("fetch direction");return null;
                    case "getWarnings":return null;
                    case "clearWarnings":return null;
                    case "getQueryTimeout":return 0;
                    case "setQueryTimeout":if((Integer)a[0]!=0)throw unsupported("query timeout");return null;
                    case "closeOnCompletion":closeOnCompletion=true;return null;
                    case "isCloseOnCompletion":return closeOnCompletion;
                    default:throw unsupported("Statement."+n);
                }
            }
        }
    }
    static int narrow(long n)throws SQLException{
        if(n<Integer.MIN_VALUE||n>Integer.MAX_VALUE)throw new SQLException("integer count overflow","22003");return (int)n;
    }
    record Param(int kind,byte[] bytes){
        static Param of(Object o)throws SQLException{
            if(o==null)return new Param(0,Native.EMPTY);
            if(o instanceof Boolean v)return new Param(4,new byte[]{(byte)(v?1:0)});
            if(o instanceof String v)return new Param(26,Native.utf8(v));
            if(o instanceof StructuredPacket v)return new Param(101,v.bytes());
            if(o instanceof StructuredValue v){
                byte[] ty=Native.utf8(v.typeSql()),json=Native.utf8(v.json());
                if(ty.length>16384||json.length>262144)throw invalid("structured parameter input limit");
                return new Param(102,ByteBuffer.allocate(4+ty.length+json.length).order(ByteOrder.LITTLE_ENDIAN)
                    .putInt(ty.length).put(ty).put(json).array());
            }
            if(o instanceof byte[] v){if(v.length>524288)throw invalid("BLOB parameter byte limit");return new Param(16,v.clone());}
            if(o instanceof java.sql.Date v)return typed(15,v.toLocalDate().toString());
            if(o instanceof java.sql.Time v)return typed(16,v.toLocalTime().format(java.time.format.DateTimeFormatter.ISO_LOCAL_TIME));
            if(o instanceof Timestamp v)return localTimestamp(v.toLocalDateTime());
            if(o instanceof LocalDate v)return typed(15,v.toString());
            if(o instanceof LocalTime v)return typed(16,v.format(java.time.format.DateTimeFormatter.ISO_LOCAL_TIME));
            if(o instanceof LocalDateTime v)return localTimestamp(v);
            if(o instanceof OffsetDateTime v)return typed(22,v.format(java.time.format.DateTimeFormatter.ISO_OFFSET_DATE_TIME));
            if(o instanceof OffsetTime v)return typed(23,v.format(java.time.format.DateTimeFormatter.ISO_OFFSET_TIME));
            if(o instanceof UUID v)return typed(24,v.toString());
            if(o instanceof CalendarInterval v)return typed(18,v.months()+" months "+v.days()+" days "+v.microseconds()+" microseconds");
            if(o instanceof Float||o instanceof Double){
                double v=((Number)o).doubleValue();if(!Double.isFinite(v))throw unsupported("nonfinite DOUBLE parameter");
                return new Param(5,ByteBuffer.allocate(8).order(ByteOrder.LITTLE_ENDIAN).putDouble(v).array());
            }
            if(o instanceof BigDecimal d){
                if(d.scale()<0)d=d.setScale(0);
                int p=Math.max(d.precision(),d.scale()),s=d.scale();
                if(p<1||p>38||s>38)throw new SQLException("DECIMAL precision limit","22003");
                return new Param(6,ByteBuffer.allocate(18).put((byte)p).put((byte)s).put(integer(d.unscaledValue(),true)).array());
            }
            BigInteger n;
            if(o instanceof BigInteger v)n=v;
            else if(o instanceof Byte||o instanceof Short||o instanceof Integer||o instanceof Long)n=BigInteger.valueOf(((Number)o).longValue());
            else throw unsupported("parameter type "+o.getClass().getName());
            boolean signed=n.signum()<0||n.bitLength()<128;
            return new Param(signed?1:2,integer(n,signed));
        }
        static Param typed(int tag,String text){
            byte[] b=Native.utf8(text),out=new byte[b.length+1];out[0]=(byte)tag;
            System.arraycopy(b,0,out,1,b.length);return new Param(100,out);
        }
        static Param localTimestamp(LocalDateTime value){
            // Preserve a non-microsecond-aligned Java timestamp as NS,
            // subject to the native nanosecond coordinate range.
            return typed(value.getNano()%1000==0?17:21,value.format(java.time.format.DateTimeFormatter.ISO_LOCAL_DATE_TIME));
        }
        static byte[] integer(BigInteger n,boolean signed)throws SQLException{
            if(signed?(n.bitLength()>127):(n.signum()<0||n.bitLength()>128))
                throw new SQLException("128-bit integer overflow","22003");
            byte[] a=n.toByteArray(),out=new byte[16];Arrays.fill(out,(byte)(n.signum()<0?255:0));
            for(int i=0;i<Math.min(16,a.length);i++)out[i]=a[a.length-1-i];return out;
        }
    }
    record Field(String name,byte[] type){
        int tag(){return Byte.toUnsignedInt(type[0]);}
        int sqlType(){return switch(tag()){
            case 1->Types.TINYINT;case 2,4->Types.SMALLINT;case 3,5->Types.INTEGER;case 0,6->Types.BIGINT;
            case 8,9,10,14->Types.DECIMAL;case 7->Types.BOOLEAN;case 11->Types.VARCHAR;case 12->Types.REAL;case 13->Types.DOUBLE;
            case 15->Types.DATE;case 16->Types.TIME;case 17,19,20,21->Types.TIMESTAMP;case 22->Types.TIMESTAMP_WITH_TIMEZONE;
            case 23->Types.TIME_WITH_TIMEZONE;case 26->Types.BLOB;case 27,28,29,30,31,32,33,34,35,36,37,38,41,42->Types.ARRAY;
            default->Types.OTHER;
        };}
        int precision(){return tag()==14?Byte.toUnsignedInt(type[1]):switch(tag()){
            case 1,4->3;case 2,5->5;case 3,6->10;case 0,8->20;case 9,10->39;case 12->7;case 13->15;default->0;};}
        int scale(){return tag()==14?Byte.toUnsignedInt(type[2]):0;}
        String typeName(){return switch(tag()){
            case 0->"BIGINT";case 1->"TINYINT";case 2->"SMALLINT";case 3->"INTEGER";case 4->"UTINYINT";
            case 5->"USMALLINT";case 6->"UINTEGER";case 7->"BOOLEAN";case 8->"UBIGINT";case 9->"HUGEINT";case 10->"UHUGEINT";
            case 11->"VARCHAR";case 12->"FLOAT";case 13->"DOUBLE";case 14->"DECIMAL("+precision()+","+scale()+")";
            case 15->"DATE";case 16->"TIME";case 17->"TIMESTAMP";case 18->"INTERVAL";case 19->"TIMESTAMP_S";
            case 20->"TIMESTAMP_MS";case 21->"TIMESTAMP_NS";case 22->"TIMESTAMPTZ";case 23->"TIMETZ";case 24->"UUID";
            case 26->"BLOB";case 27,28->seq("BIGINT");case 29,30->seq("VARCHAR");case 31,32->seq("BOOLEAN");
            case 33,34->seq("FLOAT");case 35,36->seq("DOUBLE");case 37,38->seq("DECIMAL("+Byte.toUnsignedInt(type[1])+","+Byte.toUnsignedInt(type[2])+")");
            case 39->"BITSTRING";case 40->"MAP";case 41,42->seq("UBIGINT");case 43->"NESTED";default->"UNKNOWN";
        };}
        String seq(String base){
            return switch(tag()){case 28,30,32,34,36,42->base+"["+Native.read(type).getInt(1)+"]";
                case 38->base+"["+Native.read(type).getInt(3)+"]";default->base+"[]";};
        }
        String className(){return switch(tag()){
            case 0,6->Long.class.getName();case 1,2,3,4,5->Integer.class.getName();
            case 8,9,10->BigInteger.class.getName();case 7->Boolean.class.getName();
            case 12,13->Double.class.getName();case 14->BigDecimal.class.getName();
            case 15->LocalDate.class.getName();case 16->LocalTime.class.getName();
            case 17,19,20,21->LocalDateTime.class.getName();case 22->OffsetDateTime.class.getName();
            case 24->UUID.class.getName();case 26->byte[].class.getName();
            case 27,28,29,30,31,32,33,34,35,36,37,38,41,42->Object[].class.getName();
            case 18->CalendarInterval.class.getName();default->String.class.getName();
        };}
    }
    public record CalendarInterval(int months,int days,long microseconds){}
    /** Opaque native schema/value packet; byte arrays are copied. */
    public record StructuredPacket(byte[] bytes){
        public StructuredPacket{Objects.requireNonNull(bytes);if(bytes.length>262144)throw new IllegalArgumentException("structured packet limit");bytes=bytes.clone();}
        @Override public byte[] bytes(){return bytes.clone();}
        private boolean sqlNull(){
            if(bytes.length<5)return false;
            int n=ByteBuffer.wrap(bytes).order(ByteOrder.LITTLE_ENDIAN).getInt();
            return n>=0&&n==bytes.length-5&&bytes[bytes.length-1]==2;
        }
    }
    public record StructuredValue(String typeSql,String json){
        public StructuredValue{Objects.requireNonNull(typeSql);Objects.requireNonNull(json);}
    }
    static final class Result extends Handler {
        final Stmt stmt;final long id,rows;final Field[] fields;ResultSet proxy;
        long pos=-1;boolean closed=false,wasNull=false;
        Result(Stmt stmt,long id,long rows,int cols,long max)throws SQLException{
            this.stmt=stmt;this.id=id;this.rows=max==0?rows:Math.min(rows,max);fields=new Field[cols];
            for(int i=0;i<cols;i++)fields[i]=new Field(Native.text(Native.call(13,id,i,0,Native.EMPTY)),Native.call(14,id,i,0,Native.EMPTY));
        }
        void check()throws SQLException{if(closed)throw invalid("result closed");stmt.check();}
        void close(boolean notify)throws SQLException{
            if(closed)return;closed=true;Native.call(11,id);
            if(notify&&stmt.current==this){stmt.current=null;if(stmt.closeOnCompletion)stmt.close();}
        }
        int column(Object arg)throws SQLException{
            if(arg instanceof String s){for(int i=0;i<fields.length;i++)if(fields[i].name.equalsIgnoreCase(s))return i;throw invalid("unknown column "+s);}
            int n=(Integer)arg;if(n<1||n>fields.length)throw invalid("column index out of range");return n-1;
        }
        Object cell(Object arg)throws SQLException{
            if(pos<0||pos>=rows)throw invalid("cursor is not on a row");
            int c=column(arg);byte[] bytes=Native.call(15,id,pos,c,Native.EMPTY);
            Object result=decode(bytes,fields[c]);wasNull=result==null;return result;
        }
        @Override Object dispatch(String n,Object[] a)throws SQLException{
            synchronized(stmt.conn){
                if(n.equals("close")){close(true);return null;}
                if(n.equals("isClosed"))return closed||stmt.closed||stmt.conn.closed;
                check();
                switch(n){
                    case "next":if(pos<rows)pos++;return pos<rows;
                    case "wasNull":return wasNull;
                    case "getRow":return pos>=0&&pos<rows?narrow(pos+1):0;
                    case "isBeforeFirst":return rows>0&&pos<0;
                    case "isAfterLast":return rows>0&&pos>=rows;
                    case "isFirst":return rows>0&&pos==0;
                    case "isLast":return rows>0&&pos==rows-1;
                    case "findColumn":return column(a[0])+1;
                    case "getMetaData":return proxy(ResultSetMetaData.class,new Meta(fields));
                    case "getStatement":return stmt.proxy;
                    case "getType":return ResultSet.TYPE_FORWARD_ONLY;
                    case "getConcurrency":return ResultSet.CONCUR_READ_ONLY;
                    case "getHoldability":return ResultSet.HOLD_CURSORS_OVER_COMMIT;
                    case "getFetchDirection":return ResultSet.FETCH_FORWARD;
                    case "getFetchSize":return stmt.fetchSize;
                    case "setFetchSize":if((Integer)a[0]<0)throw invalid("negative fetch size");return null;
                    case "getWarnings":return null;
                    case "clearWarnings":return null;
                    case "getObject":{
                        if(a.length==2&&a[1]==StructuredPacket.class){
                            if(pos<0||pos>=rows)throw invalid("cursor is not on a row");
                            StructuredPacket p=new StructuredPacket(Native.call(21,id,pos,column(a[0]),Native.EMPTY));
                            wasNull=p.sqlNull();return wasNull?null:p;
                        }
                        Object v=cell(a[0]);if(a.length==1)return v;
                        if(a.length==2&&a[1] instanceof Class<?> c)return objectAs(v,c);
                        throw unsupported("custom type map");
                    }
                    case "getString":case "getNString":{Object v=cell(a[0]);return v==null?null:v.toString();}
                    case "getBytes":{Object v=cell(a[0]);if(v==null||v instanceof byte[])return v;throw invalid("not binary");}
                    case "getBoolean":{Object v=cell(a[0]);return v==null?false:(Boolean)objectAs(v,Boolean.class);}
                    case "getByte":case "getShort":case "getInt":case "getLong":{
                        Object v=cell(a[0]);BigDecimal d=v==null?BigDecimal.ZERO:number(v);
                        try{return switch(n){case "getByte"->Byte.valueOf(d.byteValueExact());case "getShort"->Short.valueOf(d.shortValueExact());
                            case "getInt"->Integer.valueOf(d.intValueExact());default->Long.valueOf(d.longValueExact());};}
                        catch(ArithmeticException e){throw new SQLException("integer conversion overflow or fraction","22003",e);}
                    }
                    case "getFloat":{Object v=cell(a[0]);return v==null?0f:v instanceof Number x?x.floatValue():number(v).floatValue();}
                    case "getDouble":{Object v=cell(a[0]);return v==null?0d:v instanceof Number x?x.doubleValue():number(v).doubleValue();}
                    case "getBigDecimal":{if(a.length!=1)throw unsupported("scaled getBigDecimal");Object v=cell(a[0]);return v==null?null:number(v);}
                    case "getDate":{if(a.length!=1)throw unsupported("Calendar conversion");Object v=cell(a[0]);return v==null?null:java.sql.Date.valueOf((LocalDate)objectAs(v,LocalDate.class));}
                    case "getTime":{if(a.length!=1)throw unsupported("Calendar conversion");Object v=cell(a[0]);return v==null?null:java.sql.Time.valueOf((LocalTime)objectAs(v,LocalTime.class));}
                    case "getTimestamp":{if(a.length!=1)throw unsupported("Calendar conversion");Object v=cell(a[0]);
                        if(v==null)return null;if(v instanceof OffsetDateTime t)return Timestamp.from(t.toInstant());
                        return Timestamp.valueOf((LocalDateTime)objectAs(v,LocalDateTime.class));}
                    default:throw unsupported("ResultSet."+n);
                }
            }
        }
    }
    static BigDecimal number(Object v)throws SQLException{
        try{
            if(v instanceof BigDecimal d)return d;
            if(v instanceof BigInteger n)return new BigDecimal(n);
            if(v instanceof Boolean b)return b?BigDecimal.ONE:BigDecimal.ZERO;
            return new BigDecimal(v.toString());
        }catch(NumberFormatException e){throw new SQLException("not a finite number","22018",e);}
    }
    static Object objectAs(Object v,Class<?> c)throws SQLException{
        if(v==null||c.isInstance(v))return v;
        if(c==String.class)return v.toString();
        if(c==BigDecimal.class)return number(v);
        if(c==Boolean.class){if(v instanceof Number)return number(v).signum()!=0;throw invalid("not a boolean");}
        try{
            if(c==BigInteger.class)return number(v).toBigIntegerExact();
            if(c==Long.class)return number(v).longValueExact();
            if(c==Integer.class)return number(v).intValueExact();
            if(c==Short.class)return number(v).shortValueExact();
            if(c==Byte.class)return number(v).byteValueExact();
            if(c==Double.class)return v instanceof Number n?n.doubleValue():number(v).doubleValue();
            if(c==Float.class)return v instanceof Number n?n.floatValue():number(v).floatValue();
        }catch(ArithmeticException e){throw new SQLException("numeric conversion overflow","22003",e);}
        throw unsupported("conversion to "+c.getName());
    }
    static BigInteger integer(ByteBuffer b,int size,boolean unsigned){
        byte[] bytes=new byte[size];for(int i=size-1;i>=0;i--)bytes[i]=b.get();
        return unsigned?new BigInteger(1,bytes):new BigInteger(bytes);
    }
    static BigDecimal decimal(ByteBuffer b){b.get();int scale=Byte.toUnsignedInt(b.get());return new BigDecimal(integer(b,16,false),scale);}
    static LocalDateTime timestamp(long v,long units){
        return LocalDateTime.ofEpochSecond(Math.floorDiv(v,units),(int)(Math.floorMod(v,units)*(1_000_000_000L/units)),ZoneOffset.UTC);
    }
    static Object decode(byte[] bytes,Field field)throws SQLException{
        try{
            ByteBuffer b=Native.read(bytes);int kind=b.getInt();
            Object value=switch(kind){
                case 0->null;
                case 1,2,3->{
                    BigInteger v=integer(b,16,kind!=1);
                    yield switch(field.tag()){
                        case 0,6->Long.valueOf(v.longValueExact());
                        case 1,2,3,4,5->Integer.valueOf(v.intValueExact());
                        default->v;
                    };
                }
                case 4->b.get()!=0;case 5->b.getDouble();case 6->decimal(b);
                case 7->LocalDate.ofEpochDay(b.getInt());case 8->LocalTime.ofNanoOfDay(Math.multiplyExact(b.getLong(),1000));
                case 9->timestamp(b.getLong(),1_000_000);case 10->timestamp(b.getLong(),1);
                case 11->timestamp(b.getLong(),1000);case 12->timestamp(b.getLong(),1_000_000_000);
                case 13->timestamp(b.getLong(),1_000_000).atOffset(ZoneOffset.UTC);
                case 15->{b.order(ByteOrder.BIG_ENDIAN);yield new UUID(b.getLong(),b.getLong());}
                case 16->{byte[] out=new byte[b.remaining()];b.get(out);yield out;}
                case 14,17,18,19,26->{byte[] out=new byte[b.remaining()];b.get(out);yield Native.text(out);}
                case 25->new CalendarInterval(b.getInt(),b.getInt(),b.getLong());
                case 20,21,22,23,24,27->{
                    int count=Math.toIntExact(b.getLong());if(count<0||count>b.remaining())throw invalid("invalid list count");
                    Object[] out=new Object[count];
                    for(int i=0;i<count;i++){
                        int present=b.get();if(present==0)continue;if(present!=1)throw invalid("invalid list validity");
                        out[i]=switch(kind){
                            case 20->b.getLong();case 21->integer(b,8,true);case 22->b.get()!=0;case 23->b.getDouble();
                            case 24->decimal(b);default->{int len=Math.toIntExact(b.getLong());if(len<0||len>b.remaining())throw invalid("invalid list text length");
                                byte[] text=new byte[len];b.get(text);yield Native.text(text);}
                        };
                    }yield out;
                }
                default->throw invalid("unknown cell kind "+kind);
            };
            if(b.hasRemaining())throw invalid("trailing native cell data");return value;
        }catch(RuntimeException e){throw new SQLException("native cell conversion failed","22003",e);}
    }
    static final class Meta extends Handler {
        final Field[] fields;Meta(Field[] f){fields=f.clone();}
        @Override Object dispatch(String n,Object[] a)throws SQLException{
            if(n.equals("getColumnCount"))return fields.length;
            if(a.length!=1||!(a[0] instanceof Integer))throw unsupported("ResultSetMetaData."+n);
            int i=(Integer)a[0];if(i<1||i>fields.length)throw invalid("column index out of range");Field f=fields[i-1];
            return switch(n){
                case "getColumnLabel","getColumnName"->f.name;case "getColumnType"->f.sqlType();case "getColumnTypeName"->f.typeName();
                case "getColumnClassName"->f.className();case "getPrecision"->f.precision();case "getScale"->f.scale();
                case "isNullable"->ResultSetMetaData.columnNullableUnknown;case "isReadOnly"->true;
                case "isWritable","isDefinitelyWritable","isAutoIncrement","isCurrency"->false;
                case "isSigned"->Set.of(0,1,2,3,9,12,13,14).contains(f.tag());
                case "isCaseSensitive"->f.tag()==11;case "isSearchable"->false;
                case "getSchemaName","getTableName","getCatalogName"->"";
                case "getColumnDisplaySize"->0;default->throw unsupported("ResultSetMetaData."+n);
            };
        }
    }
    // Metadata requests are passed as bounded pattern data, not SQL.
    static byte[] catalogFilter(boolean include,String... patterns)throws SQLException{
        if(patterns.length!=4)throw invalid("wrong catalog filter count");
        java.io.ByteArrayOutputStream out=new java.io.ByteArrayOutputStream();out.write(include?1:0);
        for(String p:patterns){
            byte[] b=p==null?null:Native.utf8(p);
            if(b!=null&&b.length>4096)throw invalid("catalog pattern byte limit");
            out.writeBytes(ByteBuffer.allocate(4).order(ByteOrder.LITTLE_ENDIAN).putInt(b==null?-1:b.length).array());
            if(b!=null)out.writeBytes(b);
        }
        return out.toByteArray();
    }
    // getPrimaryKeys takes identifiers, not LIKE patterns.
    static String exact(String s){return s==null?null:s.replace("\\","\\\\").replace("%","\\%").replace("_","\\_");}
    static ResultSet metadata(Conn conn,int kind,boolean include,String... patterns)throws SQLException{
        long handle=Native.read(Native.call(20,conn.id,kind,0,catalogFilter(include,patterns))).getLong();
        Stmt owner=new Stmt(conn,0,0);owner.closeOnCompletion=true;
        try{
            ByteBuffer info=Native.read(Native.call(12,handle));if(info.getInt()!=1)throw invalid("invalid metadata result");
            long count=info.getLong();int columns=Math.toIntExact(info.getLong());
            Result r=new Result(owner,handle,count,columns,0);
            r.proxy=proxy(ResultSet.class,r);owner.current=r;conn.statements.add(owner);return r.proxy;
        }catch(SQLException|RuntimeException e){try{Native.call(11,handle);}catch(SQLException x){e.addSuppressed(x);}throw e;}
    }
    // Report implemented capabilities and real snapshot catalog data.
    static boolean localCatalog(Object catalog){return catalog==null||"".equals(catalog);}
    static final class DbMeta extends Handler {
        final Conn conn;DbMeta(Conn c){conn=c;}
        @Override Object dispatch(String n,Object[] a)throws SQLException{
            synchronized(conn){
                conn.check();
                return switch(n){
                    case "getConnection"->conn.proxy;case "getURL"->conn.url;
                    case "getCatalogs"->metadata(conn,7,true,null,null,null,null);
                    case "getTypeInfo"->metadata(conn,19,true,null,null,null,null);
                    case "getTableTypes"->metadata(conn,6,true,null,null,null,null);
                    case "getSchemas"->a.length==0?metadata(conn,0,true,null,null,null,null):
                        metadata(conn,0,true,exact((String)a[0]),(String)a[1],null,null);
                    case "getTables"->{
                        String[] types=(String[])a[3];
                        boolean include=types==null||Arrays.asList(types).contains("TABLE");
                        yield metadata(conn,1,include,exact((String)a[0]),(String)a[1],(String)a[2],null);
                    }
                    case "getColumns"->metadata(conn,2,true,exact((String)a[0]),(String)a[1],(String)a[2],(String)a[3]);
                    case "getPrimaryKeys"->metadata(conn,8,true,exact((String)a[0]),exact((String)a[1]),exact((String)a[2]),null);
                    case "getImportedKeys"->metadata(conn,12,localCatalog(a[0]),null,null,exact((String)a[1]),exact((String)a[2]));
                    case "getExportedKeys"->metadata(conn,13,localCatalog(a[0]),exact((String)a[1]),exact((String)a[2]),null,null);
                    case "getCrossReference"->metadata(conn,14,localCatalog(a[0])&&localCatalog(a[3]),
                        exact((String)a[1]),exact((String)a[2]),exact((String)a[4]),exact((String)a[5]));
                    case "getIndexInfo"->metadata(conn,(Boolean)a[3]?17:15,true,exact((String)a[0]),exact((String)a[1]),exact((String)a[2]),null);
                    case "getDriverName"->"RustedDuck JDBC";case "getDriverVersion"->"0.1.0";
                    case "getDriverMajorVersion"->0;case "getDriverMinorVersion"->1;
                    case "getDatabaseProductName"->"RustedDuck";case "getDatabaseProductVersion"->"0.1.0";
                    case "getDatabaseMajorVersion"->0;case "getDatabaseMinorVersion"->1;
                    case "getDefaultTransactionIsolation"->Connection.TRANSACTION_REPEATABLE_READ;
                    case "supportsTransactionIsolationLevel"->(Integer)a[0]==Connection.TRANSACTION_REPEATABLE_READ;
                    case "supportsTransactions","supportsBatchUpdates","supportsDataDefinitionAndDataManipulationTransactions"->true;
                    case "dataDefinitionCausesTransactionCommit","dataDefinitionIgnoredInTransactions",
                        "supportsDataManipulationTransactionsOnly","supportsSavepoints","supportsStoredProcedures",
                        "supportsGetGeneratedKeys","supportsMultipleResultSets","supportsNamedParameters",
                        "supportsStatementPooling","supportsMultipleOpenResults","supportsResultSetConcurrency"->{
                            if(n.equals("supportsResultSetConcurrency"))
                                yield (Integer)a[0]==ResultSet.TYPE_FORWARD_ONLY&&(Integer)a[1]==ResultSet.CONCUR_READ_ONLY;
                            yield false;
                        }
                    case "supportsResultSetType"->(Integer)a[0]==ResultSet.TYPE_FORWARD_ONLY;
                    case "supportsResultSetHoldability"->(Integer)a[0]==ResultSet.HOLD_CURSORS_OVER_COMMIT;
                    case "getResultSetHoldability"->ResultSet.HOLD_CURSORS_OVER_COMMIT;
                    case "isReadOnly"->false;
                    case "getIdentifierQuoteString"->"\"";
                    case "getSearchStringEscape"->"\\";
                    default->throw unsupported("DatabaseMetaData."+n);
                };
            }
        }
    }
    static final class Params extends Handler {
        final int count;Params(int count){this.count=count;}
        @Override Object dispatch(String n,Object[] a)throws SQLException{
            if(n.equals("getParameterCount"))return count;
            if(a.length!=1||!(a[0] instanceof Integer))throw unsupported("ParameterMetaData."+n);
            int i=(Integer)a[0];if(i<1||i>count)throw invalid("parameter index out of range");
            return switch(n){
                case "getParameterType"->Types.OTHER;case "getParameterTypeName"->"UNKNOWN";
                case "getParameterClassName"->Object.class.getName();case "getParameterMode"->ParameterMetaData.parameterModeIn;
                case "isNullable"->ParameterMetaData.parameterNullableUnknown;case "getPrecision","getScale"->0;
                case "isSigned"->false;default->throw unsupported("ParameterMetaData."+n);
            };
        }
    }
}
