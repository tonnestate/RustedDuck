//! Internal typed relation loader for snapshot projections. Reuse the
//! native catalog, dictionary, compressed blocks and SQL executor.
use super::*;

impl Database{
    pub(crate) fn install_snapshot_relation(&mut self,name:&str,
        schema:&[(&str,LogicalType)],rows:Vec<Vec<Value>>)->Result<(),DatabaseError>{
        if self.in_transaction(){return Err(error("snapshot projection inside transaction"));}
        if rows.len()>self.limits.max_table_rows||rows.iter().any(|r|r.len()!=schema.len()){
            return Err(error("snapshot relation shape or row limit"));
        }
        let create=Statement::Create(name.to_owned(),schema.iter()
            .map(|(n,t)|(n.to_string(),*t,None,false)).collect(),Vec::new(),Vec::new(),Vec::new());
        let rows=rows.into_iter().map(|r|r.into_iter().map(insert_input_from_value)
            .collect::<Result<Vec<_>,_>>()).collect::<Result<Vec<_>,_>>()?;
        let insert=Statement::Insert(name.to_owned(),None,rows,sql::ConflictAction::Error);
        self.install_ctas(create,insert)?;
        Ok(())
    }
    /// A mixed-store coordinator owns the transaction boundary. Explicit
    /// SQL transactions and row-producing statements cannot nest inside it.
    pub(crate) fn execute_coordinated_mutation(&mut self,statement:&str)->Result<usize,DatabaseError>{
        let stmt=sql::parse_with_types(statement,&self.type_aliases).map_err(DatabaseError::Sql)?;
        match &stmt{
            Statement::Begin|Statement::Commit|Statement::Rollback|Statement::Select(_)|Statement::Returning(..)=>
                return Err(error("mixed transaction requires SQL mutation without RETURNING")),
            _=>{}
        }
        let result=self.execute_statement(stmt)?;
        match result{
            ResultSet::Affected(n) if !self.in_transaction()=>Ok(n),
            _=>Err(error("mixed transaction requires affected row count")),
        }
    }

    pub(crate) fn execute_snapshot_select(&mut self,statement:&str)->Result<ResultSet,DatabaseError>{
        let stmt=sql::parse_with_types(statement,&self.type_aliases).map_err(DatabaseError::Sql)?;
        match stmt{
            Statement::Select(_)=>self.execute_statement(stmt),
            _=>Err(error("knowledge snapshot accepts SELECT only")),
        }
    }
}
