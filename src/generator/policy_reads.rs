//! Which tables each policy's clauses read, and which columns of the guarded table.
//!
//! What the database reads when it evaluates the clauses, whatever the model enforces. A
//! clause the classifier left alone runs all the same, and so does every function body it
//! calls. The report feeds a refusal, so a read the schema cannot name is reported as such
//! rather than left out.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet};
use core::ops::ControlFlow;

use sqlparser::ast::{
    Expr, FunctionArg, FunctionArgExpr, FunctionArguments, Ident, JoinConstraint, JoinOperator,
    ObjectName, Query, Select, SelectItem, SelectItemQualifiedWildcardKind, SetExpr, Statement,
    TableFactor, TableWithJoins, Visit, Visitor,
};
use sqlparser::parser::Parser;

use crate::classifier::patterns::ClassifiedPolicy;
use crate::parser::names::{lookup_table_id, stored_identifier, table_identity};
use crate::parser::sql_parser::{
    ColumnDefinition, ColumnLike, DataStatementLike, DatabaseLike, DialectLike, ExpressionContext,
    ExpressionScope, FunctionLike, IdentifierCase, PolicyLike, TableLike, TargetName, ViewLike,
};
use crate::types::{PolicyReads, TableId};

/// One entry per translated policy whose table the catalog places, ordered by table and
/// then name.
///
/// A policy the catalog does not declare, or whose table it cannot place, has no entry,
/// since nothing a consumer compares against names its table.
pub(crate) fn policy_reads<DB: DatabaseLike>(
    policies: &[ClassifiedPolicy],
    db: &DB,
) -> Vec<PolicyReads> {
    let mut declared: BTreeMap<TableId, BTreeMap<&str, &DB::Policy>> = BTreeMap::new();
    for policy in db.policies() {
        if let Ok(Some(table)) =
            db.resolve_target_table(policy.target_table_name(), IdentifierCase::AsWritten)
        {
            declared
                .entry(table_identity(table))
                .or_default()
                .insert(policy.name(), policy);
        }
    }
    let mut entries: Vec<PolicyReads> = policies
        .iter()
        .filter_map(|classified| {
            let table = classified.resolved_table()?;
            let policy = declared.get(table)?.get(classified.name())?;
            let guarded = lookup_table_id(db, table)?;
            Some(read_set(classified, guarded, *policy, db))
        })
        .collect();
    entries.sort_by(|left, right| (&left.table, &left.name).cmp(&(&right.table, &right.name)));
    entries
}

fn read_set<'db, DB: DatabaseLike>(
    classified: &ClassifiedPolicy,
    guarded: &'db DB::Table,
    policy: &'db DB::Policy,
    db: &'db DB,
) -> PolicyReads {
    let mut reads = Reads {
        db,
        tables: BTreeSet::new(),
        family: BTreeMap::new(),
        columns: BTreeSet::new(),
        walked_views: Vec::new(),
        unbound: false,
        unresolved: Vec::new(),
    };
    reads.through(guarded);
    reads.ancestors(guarded);
    for clause in [policy.using_clause(db), policy.check_clause(db)] {
        match clause {
            Ok(Some(clause)) => {
                reads.subqueries(clause.expression());
                reads.clause_columns(clause.expression(), guarded);
            }
            Ok(None) => {}
            Err(error) => reads.unresolved(error.to_string()),
        }
    }
    let mut called = Vec::new();
    match policy.using_functions(db) {
        Ok(functions) => called.extend(functions),
        Err(error) => reads.unresolved(error.to_string()),
    }
    match policy.check_functions(db) {
        Ok(functions) => called.extend(functions),
        Err(error) => reads.unresolved(error.to_string()),
    }
    reads.bodies(called);
    PolicyReads {
        name: classified.name().to_string(),
        table: table_identity(guarded),
        command: classified.command(),
        reads: reads.tables.into_iter().collect(),
        guarded_columns: reads.columns.into_iter().collect(),
        unresolved: reads.unresolved,
    }
}

struct Reads<'db, DB: DatabaseLike> {
    db: &'db DB,
    tables: BTreeSet<TableId>,
    /// The guarded table, every table below it and every table it inherits from, whose
    /// columns are the guarded ones.
    family: BTreeMap<TableId, &'db DB::Table>,
    columns: BTreeSet<String>,
    /// The views whose definitions [`Self::columns_of`] has already walked.
    walked_views: Vec<&'db DB::View>,
    /// Whether a column reference of the clause or body being walked could not be bound,
    /// so that every guarded column it may read counts.
    unbound: bool,
    unresolved: Vec<String>,
}

impl<'db, DB: DatabaseLike> Reads<'db, DB> {
    fn unresolved(&mut self, reason: String) {
        if !self.unresolved.contains(&reason) {
            self.unresolved.push(reason);
        }
    }

    /// Marks the clause or body being walked as one whose columns cannot all be bound.
    fn unbind(&mut self) {
        self.unbound = true;
    }

    /// `table` as a statement naming it without `ONLY` reads it, with every partition and
    /// `INHERITS` child below it and without a foreign table, which holds no rows of its own,
    /// and each of them joins the guarded family.
    fn through(&mut self, table: &'db DB::Table) {
        for (table, foreign) in self.below(table) {
            self.family.insert(table_identity(table), table);
            if !foreign {
                self.tables.insert(table_identity(table));
            }
        }
    }

    /// `table` with every partition and `INHERITS` child below it, each with whether it is
    /// a foreign table.
    fn below(&mut self, table: &'db DB::Table) -> Vec<(&'db DB::Table, bool)> {
        let mut seen: Vec<(&'db DB::Table, bool)> = Vec::new();
        let mut pending = vec![table];
        while let Some(table) = pending.pop() {
            // Termination only. `PostgreSQL` allows no cycle here, and a catalog claiming
            // one must not spin.
            if seen.iter().any(|(held, _)| core::ptr::eq(*held, table)) {
                continue;
            }
            let foreign = match table.is_foreign(self.db) {
                Ok(foreign) => foreign,
                Err(error) => {
                    self.unresolved(error.to_string());
                    false
                }
            };
            seen.push((table, foreign));
            match (table.partitions(self.db), table.inheritors(self.db)) {
                (Ok(partitions), Ok(inheritors)) => pending.extend(partitions.chain(inheritors)),
                (Err(error), _) | (_, Err(error)) => self.unresolved(error.to_string()),
            }
        }
        seen
    }

    /// Adds every table `guarded` inherits from or is a partition of to the guarded family,
    /// since a read through one of them reads the columns it shares with `guarded`.
    fn ancestors(&mut self, guarded: &'db DB::Table) {
        let mut pending = vec![guarded];
        while let Some(table) = pending.pop() {
            match (table.inherits_from(self.db), table.partition_root(self.db)) {
                (Ok(parents), Ok(root)) => {
                    for parent in parents.chain(root) {
                        if self.family.insert(table_identity(parent), parent).is_none() {
                            pending.push(parent);
                        }
                    }
                }
                (Err(error), _) | (_, Err(error)) => self.unresolved(error.to_string()),
            }
        }
    }

    /// The tables every subquery of `clause` reads, each outermost one asked once since its
    /// answer covers the subqueries nested in it.
    fn subqueries(&mut self, clause: &Expr) {
        struct Outermost<'r, 'db, DB: DatabaseLike> {
            reads: &'r mut Reads<'db, DB>,
            depth: usize,
        }

        impl<DB: DatabaseLike> Visitor for Outermost<'_, '_, DB> {
            type Break = ();

            fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<()> {
                if self.depth == 0 {
                    match query.referenced_tables(self.reads.db) {
                        Ok(tables) => self
                            .reads
                            .tables
                            .extend(tables.into_iter().map(table_identity)),
                        Err(error) => self.reads.unresolved(error.to_string()),
                    }
                }
                self.depth += 1;
                ControlFlow::Continue(())
            }

            fn post_visit_query(&mut self, _query: &Query) -> ControlFlow<()> {
                self.depth -= 1;
                ControlFlow::Continue(())
            }
        }

        let _ = crate::visit::walk(
            clause,
            &mut Outermost {
                reads: self,
                depth: 0,
            },
        );
    }

    /// The guarded columns `clause`, a clause of a policy on `guarded`, reads, where the
    /// guarded table is in reach by its own name. A clause whose columns cannot all be bound
    /// reads every guarded column.
    fn clause_columns(&mut self, clause: &Expr, guarded: &'db DB::Table) {
        self.unbound = false;
        let scope = ExpressionScope::Table(guarded);
        let context =
            ExpressionContext::for_expression(clause, &scope, self.db, IdentifierCase::AsWritten);
        let own_name = vec![(stored_table_name(guarded), guarded)];
        self.columns_of(clause, context, own_name, &mut BTreeSet::new());
        if self.unbound {
            let family: Vec<&'db DB::Table> = self.family.values().copied().collect();
            for table in family {
                self.every_column(table);
            }
        }
    }

    /// The tables the bodies of `called` read, and of every function those bodies call in
    /// turn, with the guarded columns they read. A server function in `pg_catalog` reads no
    /// table of the schema.
    fn bodies(&mut self, mut pending: Vec<&'db DB::Function>) {
        let mut seen: Vec<&'db DB::Function> = Vec::new();
        while let Some(function) = pending.pop() {
            if seen.iter().any(|held| core::ptr::eq(*held, function)) {
                continue;
            }
            seen.push(function);
            if is_server_function(function) {
                continue;
            }
            match function.referenced_tables(self.db) {
                Ok(tables) => {
                    self.tables
                        .extend(tables.iter().copied().map(table_identity));
                    self.body_columns(function, &tables);
                }
                Err(error) => self.unresolved(error.to_string()),
            }
            match function.referenced_functions(self.db) {
                Ok(functions) => pending.extend(functions),
                Err(error) => self.unresolved(error.to_string()),
            }
        }
    }

    /// The guarded columns the body of `function` reads, `read` being the tables it reads
    /// under the path it runs with.
    ///
    /// Relations in the body bind under the database's own path, so a guarded table `read`
    /// holds that no relation of the body reached is one the function's own path reaches,
    /// and every column of it counts, as every column of each guarded table in `read` does
    /// for a body whose columns cannot all be bound.
    fn body_columns(&mut self, function: &'db DB::Function, read: &[&'db DB::Table]) {
        self.unbound = false;
        let mut reached = BTreeSet::new();
        if self.walk_body(function, &mut reached).is_none() || self.unbound {
            reached.clear();
        }
        for table in read {
            if self.family.contains_key(&table_identity(*table))
                && !reached.contains(&table_identity(*table))
            {
                self.every_column(table);
            }
        }
    }

    /// Walks every statement and expression of the body of `function`, adding the guarded
    /// tables its relations reach to `reached`, or answers `None` for a body it cannot read.
    fn walk_body(
        &mut self,
        function: &'db DB::Function,
        reached: &mut BTreeSet<TableId>,
    ) -> Option<()> {
        let db = self.db;
        let scope = ExpressionScope::FunctionBody(function);
        let case = IdentifierCase::AsWritten;
        if function.stored_language().as_deref() == Some("plpgsql") {
            let body = function.plpgsql_sites(db).ok()?;
            for site in &body.sites().ok()? {
                self.columns_of(&site.sql(), site.context(case), Vec::new(), reached);
            }
            return Some(());
        }
        if let Some(expression) = function.body_expression(db).ok()? {
            let context = ExpressionContext::for_expression(&expression, &scope, db, case);
            self.columns_of(&*expression, context, Vec::new(), reached);
            return Some(());
        }
        let parsed;
        let statements: &[Statement] =
            if let Some(statements) = function.atomic_statements(db).ok()? {
                parsed = statements;
                &parsed
            } else {
                let text = function.body()?;
                parsed = Parser::parse_sql(db.dialect().sqlparser_dialect(), text)
                    .ok()?
                    .into();
                &parsed
            };
        for statement in statements {
            let context = ExpressionContext::for_statement(statement, &scope, db, case);
            self.columns_of(statement, context, Vec::new(), reached);
        }
        Some(())
    }

    /// The guarded columns `root` reads, its column references bound by `context`, or every
    /// guarded column the walk reaches when `context` could not be built.
    ///
    /// `exposed` holds the names a whole row of a guarded table is in reach under besides
    /// those the relations of `root` give, and `reached` collects every guarded table a
    /// relation of `root` names, with the tables below it, which a read through it reads.
    /// The definition of every view `root` reads that reaches a guarded table is walked in
    /// turn.
    fn columns_of<N: Visit + ?Sized, E>(
        &mut self,
        root: &N,
        context: Result<ExpressionContext<'_, 'db, DB>, E>,
        mut exposed: Vec<(String, &'db DB::Table)>,
        reached: &mut BTreeSet<TableId>,
    ) {
        let Ok(context) = context else {
            return self.unbind();
        };
        let mut relations = Relations {
            reads: self,
            exposed: &mut exposed,
            views: Vec::new(),
        };
        let _ = crate::visit::walk(root, &mut relations);
        let views = relations.views;
        for &(_, table) in &exposed {
            for (below, _) in self.below(table) {
                reached.insert(table_identity(below));
            }
        }
        let _ = crate::visit::walk(
            root,
            &mut Columns {
                reads: self,
                context: &context,
                exposed: &exposed,
            },
        );
        for view in views {
            self.view_columns(view, reached);
        }
    }

    /// The guarded columns the definition of `view` reads, unless it reads no guarded table
    /// or has been walked already.
    fn view_columns(&mut self, view: &'db DB::View, reached: &mut BTreeSet<TableId>) {
        if self
            .walked_views
            .iter()
            .any(|walked| core::ptr::eq(*walked, view))
        {
            return;
        }
        self.walked_views.push(view);
        let definition = view.definition();
        let reads_guarded = definition
            .referenced_tables(self.db)
            .map_or(true, |tables| {
                tables
                    .into_iter()
                    .any(|table| self.family.contains_key(&table_identity(table)))
            });
        if !reads_guarded {
            return;
        }
        let context = ExpressionContext::new(definition, self.db, IdentifierCase::AsWritten);
        self.columns_of(definition, context, Vec::new(), reached);
    }

    /// The guarded table a relation named `name` reaches, if it reaches one.
    fn guarded_relation(&self, name: &ObjectName) -> Option<&'db DB::Table> {
        let table = self
            .db
            .resolve_target_table(target_of(name)?, IdentifierCase::AsWritten)
            .ok()??;
        self.family.get(&table_identity(table)).copied()
    }

    /// Records the column `definition` reaches when it is a guarded one, following both
    /// sides of a column a join merged.
    fn definition(&mut self, definition: &ColumnDefinition<'_, '_, 'db, DB>) {
        match definition {
            ColumnDefinition::Base { table, column, .. } => {
                if let Some(guarded) = self.family.get(&table_identity(*table)).copied() {
                    self.column(guarded, column);
                }
            }
            ColumnDefinition::Merged { left, right, .. } => {
                self.definition(&left.definition());
                self.definition(&right.definition());
            }
            _ => {}
        }
    }

    /// Records `column` of the guarded table `table`, and the columns its generation
    /// expression reads the first time it is recorded.
    fn column(&mut self, table: &'db DB::Table, column: &DB::Column) {
        if !self.record(column.stored_column_name()) {
            return;
        }
        let Some(generation) = column.generation_expression() else {
            return;
        };
        let scope = ExpressionScope::Table(table);
        let context = ExpressionContext::for_expression(
            generation,
            &scope,
            self.db,
            IdentifierCase::AsWritten,
        );
        self.columns_of(generation, context, Vec::new(), &mut BTreeSet::new());
    }

    /// Records every column of the guarded table `table`.
    fn every_column(&mut self, table: &'db DB::Table) {
        match table.columns(self.db) {
            Ok(columns) => {
                for column in columns {
                    self.record(column.stored_column_name());
                }
            }
            Err(error) => self.unresolved(error.to_string()),
        }
    }

    /// Records the column stored as `name`, answering whether it was not recorded yet.
    fn record(&mut self, name: Cow<'_, str>) -> bool {
        if self.columns.contains(name.as_ref()) {
            return false;
        }
        self.columns.insert(name.into_owned())
    }
}

/// Collects the names under which the relations of a node expose a guarded table, and the
/// views they read.
struct Relations<'r, 'db, DB: DatabaseLike> {
    reads: &'r Reads<'db, DB>,
    exposed: &'r mut Vec<(String, &'db DB::Table)>,
    views: Vec<&'db DB::View>,
}

impl<DB: DatabaseLike> Visitor for Relations<'_, '_, DB> {
    type Break = ();

    fn pre_visit_table_factor(&mut self, factor: &TableFactor) -> ControlFlow<()> {
        let TableFactor::Table { name, alias, .. } = factor else {
            return ControlFlow::Continue(());
        };
        if let Some(table) = self.reads.guarded_relation(name) {
            let exposed = alias.as_ref().map_or_else(
                || stored_table_name(table),
                |alias| stored_ident(&alias.name),
            );
            self.exposed.push((exposed, table));
        } else if let Some(Ok(Some(view))) = target_of(name).map(|target| {
            self.reads
                .db
                .resolve_target_view(target, IdentifierCase::AsWritten)
        }) {
            self.views.push(view);
        }
        ControlFlow::Continue(())
    }
}

fn is_server_function<F: FunctionLike>(function: &F) -> bool {
    let declared_in = function.target_name();
    declared_in.schema().is_some_and(|schema| {
        stored_identifier(schema, declared_in.schema_is_quoted()) == "pg_catalog"
    })
}

/// Records the guarded columns the references, wildcards and joins of a node read.
struct Columns<'r, 'c, 'q, 'db, DB: DatabaseLike> {
    reads: &'r mut Reads<'db, DB>,
    context: &'c ExpressionContext<'q, 'db, DB>,
    exposed: &'r [(String, &'db DB::Table)],
}

impl<'db, DB: DatabaseLike> Columns<'_, '_, '_, 'db, DB> {
    /// Records the guarded column `expression`, a column reference whose last part is
    /// `name`, binds, or the whole row `name` names when it binds no column.
    fn reference(&mut self, expression: &Expr, name: &Ident) {
        match self.context.reference(expression) {
            Ok(Some((definition, _))) => self.reads.definition(&definition),
            Ok(None) => self.whole_row(name),
            Err(_) => self.reads.unbind(),
        }
    }

    /// Records every column of the guarded table whose whole row `name` names.
    fn whole_row(&mut self, name: &Ident) {
        let name = stored_ident(name);
        let exposed = self.exposed;
        for &(_, table) in exposed.iter().filter(|(exposed, _)| *exposed == name) {
            self.reads.every_column(table);
        }
    }

    fn qualified_whole_row(&mut self, name: &ObjectName) {
        if let Some(last) = name.0.last().and_then(|part| part.as_ident()) {
            self.whole_row(last);
        }
    }

    /// Records what the select lists of `body` expand a wildcard into.
    fn set_expr(&mut self, body: &SetExpr) {
        match body {
            SetExpr::Select(select) => self.select(select),
            SetExpr::SetOperation { left, right, .. } => {
                self.set_expr(left);
                self.set_expr(right);
            }
            _ => {}
        }
    }

    /// Records every column a wildcard of `select` lists and every column a `USING` or
    /// `NATURAL` join of its `FROM` compares.
    fn select(&mut self, select: &Select) {
        for item in &select.projection {
            match item {
                SelectItem::Wildcard(_) => {
                    for table in self.guarded_factors(&select.from) {
                        self.reads.every_column(table);
                    }
                }
                SelectItem::QualifiedWildcard(
                    SelectItemQualifiedWildcardKind::ObjectName(name),
                    _,
                ) => self.qualified_whole_row(name),
                _ => {}
            }
        }
        for from in &select.from {
            self.joins(from);
        }
    }

    /// Records the columns each `USING` or `NATURAL` join of `from` compares on a guarded
    /// table of either side. A `NATURAL` join compares the columns its sides share, and
    /// may compare every column where the context cannot enumerate a side.
    fn joins(&mut self, from: &TableWithJoins) {
        let mut left = Vec::new();
        self.factor(&from.relation, &mut left);
        for join in &from.joins {
            let mut right = Vec::new();
            self.factor(&join.relation, &mut right);
            match join_constraint(&join.join_operator) {
                Some(JoinConstraint::Using(names) | JoinConstraint::UsingAlias(names, _)) => {
                    for &table in left.iter().chain(&right) {
                        for name in names {
                            self.named_column(table, name);
                        }
                    }
                }
                Some(JoinConstraint::Natural) => {
                    if let Ok(Some(comparisons)) = self.context.join_comparisons(join) {
                        for comparison in &comparisons {
                            self.reads.definition(&comparison.left().definition());
                            self.reads.definition(&comparison.right().definition());
                        }
                    } else {
                        for &table in left.iter().chain(&right) {
                            self.reads.every_column(table);
                        }
                    }
                }
                _ => {}
            }
            left.append(&mut right);
        }
    }

    /// Pushes the guarded tables `factor` names onto `tables`, after recording the joins of
    /// a nested join.
    fn factor(&mut self, factor: &TableFactor, tables: &mut Vec<&'db DB::Table>) {
        if let TableFactor::NestedJoin {
            table_with_joins, ..
        } = factor
        {
            self.joins(table_with_joins);
        }
        collect_factor(self.reads, factor, tables);
    }

    /// The guarded tables the relations of `from` name.
    fn guarded_factors(&self, from: &[TableWithJoins]) -> Vec<&'db DB::Table> {
        let mut tables = Vec::new();
        for from in from {
            collect_factor(self.reads, &from.relation, &mut tables);
            for join in &from.joins {
                collect_factor(self.reads, &join.relation, &mut tables);
            }
        }
        tables
    }

    /// Records the column of the guarded table `table` the last part of `name` names.
    fn named_column(&mut self, table: &'db DB::Table, name: &ObjectName) {
        let Some(name) = name.0.last().and_then(|part| part.as_ident()) else {
            return;
        };
        let name = stored_ident(name);
        match table.columns(self.reads.db) {
            Ok(mut columns) => {
                if let Some(column) = columns.find(|column| column.stored_column_name() == name) {
                    self.reads.column(table, column);
                }
            }
            Err(error) => self.reads.unresolved(error.to_string()),
        }
    }
}

/// Pushes the guarded tables `factor` names onto `tables`, those of a nested join included.
fn collect_factor<'db, DB: DatabaseLike>(
    reads: &Reads<'db, DB>,
    factor: &TableFactor,
    tables: &mut Vec<&'db DB::Table>,
) {
    match factor {
        TableFactor::Table { name, .. } => tables.extend(reads.guarded_relation(name)),
        TableFactor::NestedJoin {
            table_with_joins, ..
        } => {
            collect_factor(reads, &table_with_joins.relation, tables);
            for join in &table_with_joins.joins {
                collect_factor(reads, &join.relation, tables);
            }
        }
        _ => {}
    }
}

impl<DB: DatabaseLike> Visitor for Columns<'_, '_, '_, '_, DB> {
    type Break = ();

    fn pre_visit_expr(&mut self, expression: &Expr) -> ControlFlow<()> {
        match expression {
            Expr::Identifier(name) => self.reference(expression, name),
            Expr::CompoundIdentifier(parts) => {
                if let Some(name) = parts.last() {
                    self.reference(expression, name);
                }
            }
            Expr::QualifiedWildcard(name, _) => self.qualified_whole_row(name),
            Expr::Function(call) => {
                if let FunctionArguments::List(list) = &call.args {
                    for argument in &list.args {
                        let (FunctionArg::Unnamed(argument)
                        | FunctionArg::Named { arg: argument, .. }
                        | FunctionArg::ExprNamed { arg: argument, .. }) = argument;
                        if let FunctionArgExpr::QualifiedWildcard(name) = argument {
                            self.qualified_whole_row(name);
                        }
                    }
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<()> {
        self.set_expr(&query.body);
        ControlFlow::Continue(())
    }

    /// A statement writing rows reads through its targets, joins and `RETURNING` lists in
    /// ways not followed column by column, so every guarded column it reaches counts.
    fn pre_visit_statement(&mut self, statement: &Statement) -> ControlFlow<()> {
        if matches!(
            statement,
            Statement::Insert(_)
                | Statement::Update(_)
                | Statement::Delete(_)
                | Statement::Merge(_)
        ) {
            self.reads.unbind();
        }
        ControlFlow::Continue(())
    }
}

/// The constraint a join compares its sides under, if its operator takes one.
fn join_constraint(operator: &JoinOperator) -> Option<&JoinConstraint> {
    match operator {
        JoinOperator::Join(constraint)
        | JoinOperator::Inner(constraint)
        | JoinOperator::Left(constraint)
        | JoinOperator::LeftOuter(constraint)
        | JoinOperator::Right(constraint)
        | JoinOperator::RightOuter(constraint)
        | JoinOperator::FullOuter(constraint)
        | JoinOperator::CrossJoin(constraint)
        | JoinOperator::Semi(constraint)
        | JoinOperator::LeftSemi(constraint)
        | JoinOperator::RightSemi(constraint)
        | JoinOperator::Anti(constraint)
        | JoinOperator::LeftAnti(constraint)
        | JoinOperator::RightAnti(constraint)
        | JoinOperator::StraightJoin(constraint)
        | JoinOperator::AsOf { constraint, .. } => Some(constraint),
        JoinOperator::CrossApply
        | JoinOperator::OuterApply
        | JoinOperator::ArrayJoin
        | JoinOperator::LeftArrayJoin
        | JoinOperator::InnerArrayJoin => None,
    }
}

/// The name a relation written `name` is looked up by, `None` for one of more than two
/// parts, which no relation of the schema is named by.
fn target_of(name: &ObjectName) -> Option<TargetName<'_>> {
    match name.0.as_slice() {
        [table] => {
            let table = table.as_ident()?;
            Some(TargetName::new(&table.value, table.quote_style.is_some()))
        }
        [schema, table] => {
            let (schema, table) = (schema.as_ident()?, table.as_ident()?);
            Some(
                TargetName::new(&table.value, table.quote_style.is_some())
                    .with_schema(&schema.value, schema.quote_style.is_some()),
            )
        }
        _ => None,
    }
}

/// The name `ident` is stored under.
fn stored_ident(ident: &Ident) -> String {
    stored_identifier(&ident.value, ident.quote_style.is_some()).into_owned()
}

/// The name `table` is stored under, which a relation naming it without an alias exposes.
fn stored_table_name<T: TableLike>(table: &T) -> String {
    stored_identifier(table.table_name(), table.table_name_is_quoted()).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::sql_parser::parse_schema;

    /// A clause the catalog cannot answer for this policy is reported unresolved, never read
    /// as reading nothing beyond the guarded table.
    #[test]
    fn a_clause_the_catalog_cannot_answer_leaves_the_policy_unresolved() {
        let db = parse_schema("CREATE TABLE docs (id INT PRIMARY KEY);").expect("parses");
        let elsewhere = parse_schema(
            "CREATE TABLE docs (id INT PRIMARY KEY);
             CREATE POLICY held_elsewhere ON docs USING (id > 0);",
        )
        .expect("parses");
        let policy = elsewhere.policies().next().expect("the policy");
        let classified = ClassifiedPolicy::from_policy(policy, &elsewhere)
            .expect("the policy is in its database");
        let guarded = db.tables().next().expect("docs");
        let entry = read_set(&classified, guarded, policy, &db);
        assert!(
            entry
                .unresolved
                .iter()
                .any(|reason| reason.contains("held_elsewhere")),
            "{:?}",
            entry.unresolved
        );
    }

    /// A guarded table the catalog does not hold is reported unresolved, so its columns are
    /// read as unknown rather than as none.
    #[test]
    fn a_guarded_table_the_catalog_does_not_hold_leaves_the_policy_unresolved() {
        let db = parse_schema(
            "CREATE TABLE docs (id INT PRIMARY KEY);
             CREATE POLICY unbound ON docs USING (id IN (SELECT id FROM a.b.c.members));",
        )
        .expect("parses");
        let elsewhere = parse_schema("CREATE TABLE ghost (id INT PRIMARY KEY);").expect("parses");
        let policy = db.policies().next().expect("the policy");
        let classified =
            ClassifiedPolicy::from_policy(policy, &db).expect("the policy is in its database");
        let guarded = elsewhere.tables().next().expect("ghost");
        let entry = read_set(&classified, guarded, policy, &db);
        assert!(
            entry
                .unresolved
                .iter()
                .any(|reason| reason.contains("ghost")),
            "{:?}",
            entry.unresolved
        );
    }
}
