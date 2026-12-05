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
            names.insert(sql::base_relation_name(&r.table).to_owned());
        }
        Some(names)
    }

    /// A narrower certificate for one ordinary BIGINT table. All names
    /// influencing projection, predicates and ordering must resolve exactly.
    /// Unsupported forms continue through the existing table-level scope.
    pub(crate) fn paired_select_columns(&self,statement:&str)->Option<(String,BTreeSet<String>)>{
        let tables=self.paired_select_tables(statement)?;
        let Statement::Select(s)=sql::parse_with_types(statement,&self.type_aliases).ok()? else{return None;};
        if tables.len()!=1||s.relations.len()!=1||!s.equalities.is_empty()||
            !s.range_comparisons.is_empty()||!s.joins.is_empty()||
            s.distinct.is_some()||s.distinct_args.iter().any(|b|*b)||!s.groups.is_empty(){
            return None;
        }
        let r=&s.relations[0];
        let table=sql::base_relation_name(&r.table);
        let entry=self.catalog.get(table)?;
        if entry.types.iter().any(|t|*t!=LogicalType::BigInt)||
            !entry.keys.is_empty()||!entry.checks.is_empty()||!entry.foreign.is_empty(){
            return None;
        }
        let mut columns=BTreeSet::new();
        let mut add=|n:&Name|{
            if n.qualifier.as_ref().is_some_and(|q|q!=&r.alias)||
                entry.names.iter().filter(|c|*c==&n.column).count()!=1{return false;}
            columns.insert(n.column.clone());true
        };
        for item in &s.items{
            match item{
                Item::Column(n)|Item::Aggregate(_,Some(n))=>if !add(n){return None;},
                Item::Aggregate(Agg::Count,None)=>{},
                _=>return None,
            }
        }
        fn predicate(c:&Condition,depth:usize,add:&mut impl FnMut(&Name)->bool)->bool{
            if depth>64{return false;}
            match c{
                Condition::Compare(n,..)|Condition::RealCompare(n,..)|Condition::TextCompare(n,..)|
                Condition::IsNull(n)|Condition::Truth(n)=>add(n),
                Condition::ColumnCompare(a,_,b)=>add(a)&&add(b),
                Condition::Constant(_)=>true,
                Condition::And(a,b)|Condition::Or(a,b)=>predicate(a,depth+1,add)&&predicate(b,depth+1,add),
                Condition::Not(a)=>predicate(a,depth+1,add),
                _=>false,
            }
        }
        if s.filter.as_ref().is_some_and(|c|!predicate(c,0,&mut add)){return None;}
        // Output aliases and positional orders are intentionally not resolved
        // here: they fall back to table scope rather than guessing.
        for order in &s.order{
            let OrderKey::Column(n)=&order.key else{return None;};
            if s.aliases.iter().flatten().any(|alias|alias==&n.column)||!add(n){return None;}
        }
        drop(add);
        if columns.is_empty()||columns.len()>4096{return None;}
        Some((table.to_owned(),columns))
    }

    /// Conservative mutation footprint used only for cache eviction.
    /// No FOREIGN KEY catalog, query-derived mutation, type change,
    /// rename, or unfamiliar statement may retain another table's pins.
    pub(crate) fn paired_mutation_table(&self,statement:&str)->Option<String>{
        if self.catalog.values().any(|entry|!entry.foreign.is_empty()){return None;}
        let stmt=sql::parse_with_types(statement,&self.type_aliases).ok()?;
        match stmt{
            Statement::Insert(name,..)|Statement::Update(name,..)|Statement::Delete(name,..)=>Some(name),
            Statement::Create(name,_,_,_,foreign) if foreign.is_empty()=>Some(name),
            _=>None,
        }
    }

    /// Evaluate a native SELECT on one detached, immutable input block.
    /// Only the incremental planner may call this, after binding and
    /// checking the restricted algebraic shape of the query.
    fn paired_partial_select(&self,table:&str,id:Option<usize>,select:&Select)->Result<ResultSet,DatabaseError>{
        let entry=self.catalog.get(table).ok_or_else(||error("partial table missing"))?;
        let mut blocks=Vec::new();let mut rows=0;
        if let Some(id)=id{
            let block=entry.table.block_at(id)?;
            rows=block.row_count();
            let columns=(0..block.column_count()).map(|i|block.column(i).expect("bound column").clone()).collect();
            blocks.push(crate::predicate::PredicateBlock::from_columns(rows,columns,cache_limit()).map_err(QueryError::from)?);
        }
        let mut db=Database::new(self.limits);
        db.type_aliases=self.type_aliases.clone();
        db.catalog.insert(table.to_owned(),Entry{
            names:entry.names.clone(),types:entry.types.clone(),rows,
            dictionary:entry.dictionary.clone(),defaults:entry.defaults.clone(),
            not_null:entry.not_null.clone(),checks:entry.checks.clone(),keys:entry.keys.clone(),
            foreign:entry.foreign.clone(),table:Table::new(entry.table.column_count(),blocks)?,
        });
        db.select(select.clone())
    }

    pub(crate) fn execute_snapshot_select(&mut self,statement:&str)->Result<ResultSet,DatabaseError>{
        let stmt=sql::parse_with_types(statement,&self.type_aliases).map_err(DatabaseError::Sql)?;
        match stmt{
            Statement::Select(_)=>self.execute_statement(stmt),
            _=>Err(error("knowledge snapshot accepts SELECT only")),
        }
    }
}
