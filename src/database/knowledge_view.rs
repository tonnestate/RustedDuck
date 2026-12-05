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
    /// Attach detached projection tables to a private SQL catalog.
    /// No implicit replacement of ordinary user tables is permitted.
    pub(crate) fn attach_knowledge_projection(&mut self,projection:Database)->Result<(),DatabaseError>{
        if self.in_transaction()||projection.in_transaction(){return Err(error("projection inside SQL transaction"));}
        if self.catalog.len().checked_add(projection.catalog.len()).map_or(true,|n|n>self.limits.max_tables){
            return Err(error("projection catalog limit"));
        }
        if projection.catalog.keys().any(|name|self.catalog.contains_key(name)){
            return Err(error("knowledge projection table name collision"));
        }
        self.catalog.extend(projection.catalog);
        Ok(())
    }

    /// Conservative syntactic certificate for simple base-table SELECTs.
    /// No inferred dependencies, subqueries, table functions, volatile
    /// expressions, CTEs or computed predicates. Require an explicit
    /// ORDER BY or a single aggregate row before narrowing the scope.
    pub(crate) fn paired_select_tables(&self,statement:&str)->Option<BTreeSet<String>>{
        let Statement::Select(s)=sql::parse_with_types(statement,&self.type_aliases).ok()? else{return None;};
        if s.relations.is_empty()||!s.ctes.is_empty()||!s.set_ops.is_empty()||
            !s.join_expressions.is_empty()||!s.join_predicates.is_empty()||
            s.asof||s.positional||s.using_join.is_some()||!s.using_columns.is_empty()||
            s.grouping_sets.is_some()||s.having.is_some()||s.qualify.is_some()||
            !s.items.iter().all(|i|matches!(i,Item::Star|Item::Column(_)|Item::Aggregate(..)))||
            s.joins.iter().any(|j|*j!=sql::JoinType::Inner){
            return None;
        }
        let aggregate_only=s.groups.is_empty()&&!s.items.is_empty()&&
            s.items.iter().all(|i|matches!(i,Item::Aggregate(..)));
        if s.order.is_empty()&&!aggregate_only{return None;}
        fn simple(c:&Condition,depth:usize)->bool{
            if depth>64{return false;}
            match c{
                Condition::Compare(..)|Condition::RealCompare(..)|Condition::TextCompare(..)|
                Condition::IsNull(_)|Condition::Truth(_)|Condition::ColumnCompare(..)|Condition::Constant(_)=>true,
                Condition::And(a,b)|Condition::Or(a,b)=>simple(a,depth+1)&&simple(b,depth+1),
                Condition::Not(a)=>simple(a,depth+1),
                _=>false,
            }
        }
        if s.filter.as_ref().is_some_and(|c|!simple(c,0)){return None;}
        let mut names=BTreeSet::new();
        for r in &s.relations{
            if r.json_source.is_some()||r.series_source.is_some()||r.unnest_source.is_some()||
                r.ppr_source.is_some()||r.derived.is_some()||r.table.is_empty(){
                return None;
            }
            names.insert(r.table.clone());
        }
        Some(names)
    }

    pub(crate) fn execute_snapshot_select(&mut self,statement:&str)->Result<ResultSet,DatabaseError>{
        let stmt=sql::parse_with_types(statement,&self.type_aliases).map_err(DatabaseError::Sql)?;
        match stmt{
            Statement::Select(_)=>self.execute_statement(stmt),
            _=>Err(error("knowledge snapshot accepts SELECT only")),
        }
    }
}
