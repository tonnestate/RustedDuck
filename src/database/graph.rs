//! Read graph coordinates directly from native columnar tables. No
//! SQL text synthesis, no separate graph store, no mutation.
use super::*;
use crate::graph::{DynamicGraph,Edge,Seed,WeightedGraph};

fn column(e:&Entry,name:&str)->Result<usize,DatabaseError>{
    e.names.iter().position(|v|v==name).ok_or_else(||error(format!("unknown graph column {name}")))
}
fn id_column(e:&Entry,name:&str)->Result<usize,DatabaseError>{
    let c=column(e,name)?;
    if !matches!(e.types[c],LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt){
        return Err(error("graph node IDs require signed integer columns"));
    }
    Ok(wide::start(&e.types,c))
}
fn weight_column(e:&Entry,name:Option<&str>)->Result<Option<usize>,DatabaseError>{
    let Some(name)=name else{return Ok(None);};
    let c=column(e,name)?;
    if !matches!(e.types[c],LogicalType::TinyInt|LogicalType::SmallInt|LogicalType::Integer|LogicalType::BigInt|LogicalType::Float|LogicalType::Double){
        return Err(error("graph weights require signed integers or FLOAT/DOUBLE"));
    }
    Ok(Some(c))
}
fn id(block:&PredicateBlock,lane:usize,row:usize)->Result<i64,DatabaseError>{
    block.column(lane).and_then(|c|c.get(row)).ok_or_else(||error("NULL graph node ID"))
}
fn weight(e:&Entry,block:&PredicateBlock,c:Option<usize>,row:usize)->Result<f64,DatabaseError>{
    let Some(c)=c else{return Ok(1.0);};
    let v=super::wide_select::read_value_at(block,e.types[c],&e.dictionary,wide::start(&e.types,c),row);
    let value=match v{
        Value::Integer(n)=>n as f64,
        Value::Float(_)=>v.as_float().ok_or_else(||error("invalid graph weight"))?,
        _=>return Err(error("NULL or unsupported graph weight")),
    };
    if !value.is_finite()||value<0.0{return Err(error("graph weights must be finite and nonnegative"));}
    Ok(value)
}
impl Database{
    /// Build a reusable graph snapshot from ordinary relational tables.
    /// Node IDs must be unique; every edge endpoint must be present.
    pub fn load_weighted_graph(&self,node_table:&str,node_id:&str,edge_table:&str,source:&str,target:&str,edge_weight:Option<&str>)->Result<WeightedGraph,DatabaseError>{
        let (nodes,edges)=self.graph_inputs(node_table,node_id,edge_table,source,target,edge_weight)?;
        WeightedGraph::new(&nodes,&edges).map_err(|e|error(format!("graph admission: {e:?}")))
    }
    /// Load an editable versioned graph from native relational columns.
    pub fn load_dynamic_graph(&self,node_table:&str,node_id:&str,edge_table:&str,source:&str,target:&str,edge_weight:Option<&str>)->Result<DynamicGraph,DatabaseError>{
        let (nodes,edges)=self.graph_inputs(node_table,node_id,edge_table,source,target,edge_weight)?;
        DynamicGraph::new(&nodes,&edges).map_err(|e|error(format!("graph admission: {e:?}")))
    }
    fn graph_inputs(&self,node_table:&str,node_id:&str,edge_table:&str,source:&str,target:&str,edge_weight:Option<&str>)->Result<(Vec<i64>,Vec<Edge>),DatabaseError>{
        let n=self.catalog.get(node_table).ok_or_else(||error("unknown graph node table"))?;
        let e=self.catalog.get(edge_table).ok_or_else(||error("unknown graph edge table"))?;
        if n.rows>self.limits.max_factor_rows||e.rows>self.limits.max_factor_rows||n.rows>1_000_000||e.rows>8_000_000{return Err(QueryError::InputFactorLimit.into());}
        let lane=id_column(n,node_id)?;
        let source=id_column(e,source)?;let target=id_column(e,target)?;
        let w=weight_column(e,edge_weight)?;
        let mut nodes=Vec::with_capacity(n.rows);
        for b in 0..n.table.block_count(){
            let block=n.table.block_at(b)?;
            for row in 0..block.row_count(){nodes.push(id(&block,lane,row)?);}
        }
        let mut edges=Vec::with_capacity(e.rows);
        for b in 0..e.table.block_count(){
            let block=e.table.block_at(b)?;
            for row in 0..block.row_count(){
                edges.push(Edge{source:id(&block,source,row)?,target:id(&block,target,row)?,weight:weight(e,&block,w,row)?});
            }
        }
        Ok((nodes,edges))
    }
    /// Read query-specific restart weights from a native seed relation.
    pub fn load_pagerank_seeds(&self,table:&str,node_id:&str,seed_weight:Option<&str>)->Result<Vec<Seed>,DatabaseError>{
        let e=self.catalog.get(table).ok_or_else(||error("unknown graph seed table"))?;
        if e.rows>self.limits.max_factor_rows||e.rows>1_000_000{return Err(QueryError::InputFactorLimit.into());}
        let lane=id_column(e,node_id)?;let w=weight_column(e,seed_weight)?;
        let mut seeds=Vec::with_capacity(e.rows);
        for b in 0..e.table.block_count(){
            let block=e.table.block_at(b)?;
            for row in 0..block.row_count(){seeds.push(Seed{node:id(&block,lane,row)?,weight:weight(e,&block,w,row)?});}
        }
        Ok(seeds)
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use crate::graph::PprOptions;
    #[test]
    fn relational_graph_reused_for_multiple_queries(){
        let mut db=Database::default();
        db.execute("CREATE TABLE nodes(id BIGINT)").unwrap();
        db.execute("CREATE TABLE edges(src BIGINT,dst BIGINT,w DOUBLE)").unwrap();
        db.execute("CREATE TABLE seeds(id BIGINT,w DOUBLE)").unwrap();
        db.execute("INSERT INTO nodes VALUES (1),(2),(3)").unwrap();
        db.execute("INSERT INTO edges VALUES (1,2,1.0),(2,1,1.0)").unwrap();
        db.execute("INSERT INTO seeds VALUES (1,1.0)").unwrap();
        let g=db.load_weighted_graph("nodes","id","edges","src","dst",Some("w")).unwrap();
        let seeds=db.load_pagerank_seeds("seeds","id",Some("w")).unwrap();
        let result=g.personalized_pagerank(&seeds,PprOptions::default()).unwrap();
        assert!(result.converged);assert_eq!(result.ranked(1)[0].node,1);
        let result=g.personalized_pagerank(&[Seed{node:3,weight:1.0}],PprOptions::default()).unwrap();
        assert_eq!(result.ranked(1)[0].node,3);
    }
}
