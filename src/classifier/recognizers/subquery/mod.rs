use super::invariant::query_row_changing_call;
use super::*;
use crate::classifier::exclusion;
use crate::classifier::expansion::ExpansionState;
use crate::classifier::function_registry::DeclaredSource;
use crate::classifier::patterns::OutsideSet;
use crate::generator::db_lookup::{checks_every_row_setting, resolve_row_identity};
use crate::parser::canonical::canonical_expression;
use crate::parser::names::{lookup_table_id, resolve_table_id, table_identity};
use crate::parser::sql_parser::DataTypeLike;
use crate::types::{ColumnName, TableId};
use alloc::collections::BTreeSet;
use core::ops::ControlFlow;
use sql_traits::prelude::{ExpressionScope, IdentifierCase, SemanticProofs};
use sqlparser::ast::{
    Distinct, GroupByExpr, Ident, JoinOperator, LimitClause, ObjectName, Query, SetExpr,
    TableAlias, TableInheritance, TableWithJoins, Visitor, VisitorMut,
};

mod indirect;
mod lookup;
mod referring;
pub(crate) use indirect::owner_key_of;
pub use indirect::recognize_p19_indirect_membership;
pub(crate) use lookup::{single_row_lookup, united_selects};
pub(crate) use referring::diagnose_p31_referring_rows;
pub use referring::recognize_p31_referring_rows;

/// Immutable visitor that gates `handle` on expressions outside nested subqueries.
struct TopLevelOnly<F> {
    depth: usize,
    descend: bool,
    handle: F,
}

impl<F: FnMut(&Expr) -> ControlFlow<()>> TopLevelOnly<F> {
    fn top_level(handle: F) -> Self {
        Self {
            depth: 0,
            descend: false,
            handle,
        }
    }
}

impl<F: FnMut(&Expr) -> ControlFlow<()>> Visitor for TopLevelOnly<F> {
    type Break = ();

    fn pre_visit_query(&mut self, _: &Query) -> ControlFlow<()> {
        self.depth += 1;
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _: &Query) -> ControlFlow<()> {
        self.depth -= 1;
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<()> {
        if self.depth == 0 || self.descend {
            (self.handle)(expr)
        } else {
            ControlFlow::Continue(())
        }
    }
}

/// As [`TopLevelOnly`], but for mutable traversal via [`VisitorMut`].
struct TopLevelOnlyMut<F> {
    depth: usize,
    descend: bool,
    handle: F,
}

impl<F: FnMut(&mut Expr) -> ControlFlow<()>> TopLevelOnlyMut<F> {
    fn new(descend: bool, handle: F) -> Self {
        Self {
            depth: 0,
            descend,
            handle,
        }
    }
}

impl<F: FnMut(&mut Expr) -> ControlFlow<()>> VisitorMut for TopLevelOnlyMut<F> {
    type Break = ();

    fn pre_visit_query(&mut self, _: &mut Query) -> ControlFlow<()> {
        self.depth += 1;
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _: &mut Query) -> ControlFlow<()> {
        self.depth -= 1;
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<()> {
        if self.depth == 0 || self.descend {
            (self.handle)(expr)
        } else {
            ControlFlow::Continue(())
        }
    }
}

/// EXISTS membership check.
pub fn recognize_p4<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    classify_membership_select(
        readable_exists_select(expr)?,
        db,
        registry,
        outer_table,
        state,
    )
}

/// Parent inheritance via correlated EXISTS.
pub fn recognize_p5<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    command: PolicyCommand,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    let select = readable_exists_select(expr)?;
    let analysis = analyze_p5_parent_inheritance(select, db, outer_table)?;

    let mut matches = Vec::new();
    for candidate in analysis.candidates {
        let P5InheritanceCandidate {
            parent_table,
            parent_alias,
            fk_columns,
            inner_predicates,
        } = candidate;
        // A join the rule never mentions still decides which rows the subquery returns,
        // so a filtering one has to be refused whether or not anything reads it.
        let rule = combine_predicates_with_and(inner_predicates);
        if !joins_drop_no_row(
            select,
            rule.as_ref(),
            &parent_table,
            parent_alias.as_deref(),
            db,
        ) {
            continue;
        }
        // No predicate of its own means the parent's own read rule is the whole
        // requirement: "you may do this over a parent row you can already see". P5 gates
        // on the parent's `can_select` regardless, so the inherited rule adds nothing.
        let inner_classified = match rule {
            Some(rule) => {
                let Some(inner_expr) = inherited_rule_on_parent(
                    rule,
                    select,
                    &parent_table,
                    parent_alias.as_deref(),
                    db,
                ) else {
                    continue;
                };
                crate::classifier::policy_classifier::classify_expr_in_state(
                    &inner_expr,
                    db,
                    registry,
                    &parent_table,
                    command,
                    state,
                )
            }
            None => ClassifiedExpr {
                pattern: PatternClass::P10ConstantBool(ConstantBool { value: true }),
                confidence: ConfidenceLevel::A,
            },
        };
        // Only accept relationship patterns, not attribute checks. A constant `TRUE` is
        // admitted because it is the bare delegation above, where the parent's gate is
        // the entire rule.
        if !p5_accepts_inner(&inner_classified.pattern) {
            continue;
        }
        let Some(parent_id) = resolve_table_id(db, &parent_table) else {
            continue;
        };
        // A bare delegation needs a gate behind it, and only a definite yes is one: an
        // unrestricted parent declares no relation for the walk to reach.
        if matches!(
            inner_classified.pattern,
            PatternClass::P10ConstantBool(ConstantBool { value: true })
        ) && !parent_enforces_row_security(db, &parent_id)
        {
            continue;
        }

        matches.push(ClassifiedExpr {
            confidence: inner_classified.confidence,
            pattern: PatternClass::P5ParentInheritance(ParentInheritance {
                parent_table: parent_id,
                fk_columns,
                inner_pattern: Box::new(inner_classified),
            }),
        });
    }

    if matches.len() == 1 {
        return matches.into_iter().next();
    }
    None
}

/// The inherited rule read onto the parent's own columns, or [`None`] where it reads a
/// joined relation the join does not equate with a parent column.
fn inherited_rule_on_parent<DB: DatabaseLike>(
    mut rule: Expr,
    select: &Select,
    parent_table: &str,
    parent_alias: Option<&str>,
    db: &DB,
) -> Option<Expr> {
    strip_qualifier_from_expr_deep(&mut rule, parent_table, parent_alias);
    // Resolving a joined column's bare name against the parent grants rows the database refuses.
    if predicate_references_other_table(&rule, parent_table, None)
        && !rewrite_through_join(&mut rule, select, parent_table, parent_alias, db)
    {
        return None;
    }
    Some(rule)
}

/// Whether the parent positively enforces row security, which is what gives a bare
/// delegation a gate to walk to.
fn parent_enforces_row_security<DB: DatabaseLike>(db: &DB, parent: &TableId) -> bool {
    lookup_table_id(db, parent).is_some_and(|table| table.has_row_level_security(db) == Ok(true))
}

/// Whether an inherited parent rule is a relationship the P5 gate may carry.
/// Attribute checks are refused: they read the parent row rather than relate
/// the caller to it. A constant `TRUE` is the bare delegation, where the
/// parent's own gate is the entire rule.
fn p5_accepts_inner(pattern: &PatternClass) -> bool {
    match pattern {
        PatternClass::P1NumericThreshold(NumericThreshold { .. })
        | PatternClass::P2RoleNameInList(RoleNameInList { .. })
        | PatternClass::P3DirectOwnership(DirectOwnership { .. })
        | PatternClass::P4ExistsMembership(ExistsMembership { .. })
        | PatternClass::P5ParentInheritance(ParentInheritance { .. })
        | PatternClass::P7AbacAnd(AbacAnd { .. })
        | PatternClass::P8Composite(Composite { .. })
        | PatternClass::P10ConstantBool(ConstantBool { value: true }) => true,
        PatternClass::ExpandedFunction(ExpandedFunction { inner, .. }) => {
            p5_accepts_inner(&inner.pattern)
        }
        _ => false,
    }
}

/// Rewrite each reference to a joined relation into the parent's own column, where the
/// join makes the two equal for every row the subquery can return.
///
/// `SELECT o.id FROM orders o JOIN customers c ON o.customer_id = c.id WHERE c.id = $caller`
/// returns exactly the orders `WHERE o.customer_id = $caller` returns, so the second
/// spelling is the answer to the first. Two conditions make that an equality rather than
/// a resemblance, and both are required:
///
/// - The joined column is the joined table's whole primary key, so a parent row matches
///   at most one row of it and the substituted value is single.
/// - The parent's column is a declared foreign key to that table, so a parent row matches
///   at least one row of it and the join drops nothing. Without the key an orphan row
///   passes the rewritten filter and is dropped by the join, which is a wrong allow.
///
/// Returns false when any reference fails either condition, leaving `expr` untouched, so
/// the caller refuses rather than translating half a filter.
fn rewrite_through_join<DB: DatabaseLike>(
    expr: &mut Expr,
    select: &Select,
    parent_table: &str,
    parent_alias: Option<&str>,
    db: &DB,
) -> bool {
    let Some(equalities) = inner_join_equalities(select, Some(expr)) else {
        return false;
    };
    let sources = relation_sources(select);
    let Some(parent_meta) = lookup_table(db, parent_table) else {
        return false;
    };

    let mut rewrites: Vec<((String, String), Ident)> = Vec::new();
    for reference in foreign_references(expr, parent_table, parent_alias) {
        let (qualifier, column) = &reference;
        // The relation the qualifier names, so the parent's key to it can be read.
        let Some(source) = sources.iter().find(|source| {
            qualifier_matches_table(qualifier, &source.table_name, source.alias.as_deref())
        }) else {
            return false;
        };
        let Some(parent_column) = equalities.iter().find_map(|equality| {
            equality.parent_side(parent_table, parent_alias, qualifier, column.as_str())
        }) else {
            return false;
        };
        if !fk_targets_column(
            parent_meta,
            db,
            parent_column.as_str(),
            &source.table_name,
            column.as_str(),
        ) {
            return false;
        }
        rewrites.push((
            (qualifier.clone(), column.as_str().to_string()),
            Ident::new(parent_column.as_str()),
        ));
    }
    if rewrites.is_empty() {
        return false;
    }
    for ((qualifier, column), to) in rewrites {
        replace_compound_identifier(expr, (&qualifier, &column), &to);
    }
    // The comma spelling states its join in the rule, so the rewrite turns that half
    // into `x = x`. Dropping it is what makes the two spellings answer alike, and it
    // changes nothing: every shape reading a column already leaves its NULL rows out,
    // which is all `x = x` filters.
    let Some(remaining) = drop_self_equalities(expr) else {
        return false;
    };
    *expr = remaining;
    true
}

/// The rule without the `x = x` a rewrite leaves behind, or `None` when nothing else
/// remains: a subquery whose only condition was its join filters rows the bare parent
/// rule would grant, so it is not the same question.
fn drop_self_equalities(expr: &Expr) -> Option<Expr> {
    let mut predicates = Vec::new();
    flatten_and_predicates(expr, &mut predicates);
    let kept: Vec<Expr> = predicates
        .into_iter()
        .filter(|predicate| {
            !matches!(
                predicate,
                Expr::BinaryOp { left, op: BinaryOperator::Eq, right }
                    if matches!((left.as_ref(), right.as_ref()),
                        (Expr::Identifier(l), Expr::Identifier(r))
                            if stored_ident_name(l) == stored_ident_name(r))
            )
        })
        .cloned()
        .collect();
    combine_predicates_with_and(kept)
}

/// One equality an inner join states.
struct JoinEquality {
    left: (Option<String>, String),
    right: (Option<String>, String),
}

/// The qualifier and column of a reference to something other than the parent.
fn foreign_of<'s>(
    side: &'s (Option<String>, String),
    parent_table: &str,
    parent_alias: Option<&str>,
) -> Option<(&'s str, &'s str)> {
    let qualifier = side.0.as_deref()?;
    (!qualifier_matches_table(qualifier, parent_table, parent_alias))
        .then_some((qualifier, side.1.as_str()))
}

/// The parent's column `side` names. A bare name in this scope is the parent's own,
/// which is what every other reader here assumes and what the classifier's column gate
/// then verifies.
fn parent_of(
    side: &(Option<String>, String),
    parent_table: &str,
    parent_alias: Option<&str>,
) -> Option<ColumnName> {
    side.0
        .as_deref()
        .is_none_or(|found| qualifier_matches_table(found, parent_table, parent_alias))
        .then(|| ColumnName::from_stored(side.1.as_str()))
}

impl JoinEquality {
    /// The parent's column this equality ties `qualifier`.`column` to, if it does.
    fn parent_side(
        &self,
        parent_table: &str,
        parent_alias: Option<&str>,
        qualifier: &str,
        column: &str,
    ) -> Option<ColumnName> {
        let names = |side: &(Option<String>, String), q: &str, c: &str| {
            side.0
                .as_deref()
                .is_some_and(|found| qualifier_matches_table(found, q, None))
                && side.1 == c
        };
        if names(&self.left, qualifier, column) {
            return parent_of(&self.right, parent_table, parent_alias);
        }
        if names(&self.right, qualifier, column) {
            return parent_of(&self.left, parent_table, parent_alias);
        }
        None
    }

    /// The parent column and the foreign reference this equality ties together, when it
    /// ties exactly those two.
    fn link(
        &self,
        parent_table: &str,
        parent_alias: Option<&str>,
    ) -> Option<(ColumnName, &str, &str)> {
        if let (Some(parent), Some((qualifier, column))) = (
            parent_of(&self.left, parent_table, parent_alias),
            foreign_of(&self.right, parent_table, parent_alias),
        ) {
            return Some((parent, qualifier, column));
        }
        if let (Some(parent), Some((qualifier, column))) = (
            parent_of(&self.right, parent_table, parent_alias),
            foreign_of(&self.left, parent_table, parent_alias),
        ) {
            return Some((parent, qualifier, column));
        }
        None
    }
}

/// Whether every relation the select joins beside the parent leaves the parent's rows
/// alone: it drops none and duplicates none.
///
/// A join is a filter unless a declared key guarantees the match, so a parent row with
/// no partner is dropped by the database while a model that never saw the join grants
/// it. The key has to run from the parent to the joined column. A key the other way
/// says every joined row has a parent, which is not the same statement.
fn joins_drop_no_row<DB: DatabaseLike>(
    select: &Select,
    rule: Option<&Expr>,
    parent_table: &str,
    parent_alias: Option<&str>,
    db: &DB,
) -> bool {
    let joined: Vec<RelationSource> = relation_sources(select)
        .into_iter()
        .filter(|source| {
            // An unprovable pair counts as joined, and the key checks below then refuse.
            !written_tables_are_same(db, &source.table_name, parent_table).unwrap_or(false)
                && source
                    .alias
                    .as_deref()
                    .is_none_or(|alias| !qualifier_matches_table(alias, parent_table, parent_alias))
        })
        .collect();
    if joined.is_empty() {
        return true;
    }
    let Some(parent_meta) = lookup_table(db, parent_table) else {
        return false;
    };
    let Some(equalities) = inner_join_equalities(select, rule) else {
        return false;
    };

    joined.iter().all(|source| {
        equalities.iter().any(|equality| {
            let Some((parent_column, qualifier, column)) =
                equality.link(parent_table, parent_alias)
            else {
                return false;
            };
            qualifier_matches_table(qualifier, &source.table_name, source.alias.as_deref())
                && fk_targets_column(
                    parent_meta,
                    db,
                    parent_column.as_str(),
                    &source.table_name,
                    column,
                )
        })
    })
}

/// Every equality an inner join of the select states, plus every equality the rule
/// itself carries, which is where the comma-separated `FROM` spelling puts its join.
///
/// `None` when a join is not an inner one: an outer join admits rows whose right side is
/// absent, and a comparison against that absence is not the one the rewrite would write.
fn inner_join_equalities(select: &Select, rule: Option<&Expr>) -> Option<Vec<JoinEquality>> {
    let mut equalities = Vec::new();
    let mut predicates = Vec::new();
    let mut inner_only = true;
    visit_visible_join_groups(select, &mut |group| {
        for join in &group.joins {
            if !matches!(
                join.join_operator,
                JoinOperator::Join(_) | JoinOperator::Inner(_)
            ) {
                inner_only = false;
                continue;
            }
            if let Some(condition) = join_on_expr(&join.join_operator) {
                flatten_and_predicates(condition, &mut predicates);
            } else {
                inner_only = false;
            }
        }
    });
    if !inner_only {
        return None;
    }
    if let Some(rule) = rule {
        flatten_and_predicates(rule, &mut predicates);
    }
    // An equality between two column references is a candidate join. Anything else is
    // part of the rule and is left to the classifier.
    for predicate in predicates {
        let Expr::BinaryOp {
            left,
            op: BinaryOperator::Eq,
            right,
        } = predicate
        else {
            continue;
        };
        let (Some(left), Some(right)) = (
            extract_qualified_column(left),
            extract_qualified_column(right),
        ) else {
            continue;
        };
        equalities.push(JoinEquality {
            left: (left.0, left.1.as_str().to_string()),
            right: (right.0, right.1.as_str().to_string()),
        });
    }
    Some(equalities)
}

/// Every `qualifier`.`column` the expression reads that the parent does not own,
/// deduplicated, and not descending into a nested subquery, whose references are its own.
fn foreign_references(
    expr: &Expr,
    parent_table: &str,
    parent_alias: Option<&str>,
) -> Vec<(String, ColumnName)> {
    let mut found: Vec<(String, ColumnName)> = Vec::new();
    let mut v = TopLevelOnly::top_level(|expr: &Expr| {
        if let Expr::CompoundIdentifier(parts) = expr {
            if let [.., qualifier, last] = parts.as_slice() {
                if !qualifier_matches_table(
                    stored_ident_name(qualifier).as_ref(),
                    parent_table,
                    parent_alias,
                ) {
                    let pair = (
                        stored_ident_name(qualifier).into_owned(),
                        ColumnName::from_stored(stored_ident_name(last)),
                    );
                    if !found.contains(&pair) {
                        found.push(pair);
                    }
                }
            }
        }
        ControlFlow::Continue(())
    });
    let _ = crate::visit::walk(expr, &mut v);
    found
}

/// Replace every `qualifier`.`column` reference with the bare identifier `to`.
///
/// Unlike `strip_qualifier`, rewrites at every nesting depth.
fn replace_compound_identifier(expr: &mut Expr, from: (&str, &str), to: &Ident) {
    struct Replacer<'a> {
        qualifier: &'a str,
        column: &'a str,
        to: &'a Ident,
    }

    impl VisitorMut for Replacer<'_> {
        type Break = ();

        fn pre_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<()> {
            if let Expr::CompoundIdentifier(parts) = &*expr {
                if let [.., qualifier, last] = parts.as_slice() {
                    if stored_ident_name(qualifier) == self.qualifier
                        && stored_ident_name(last) == self.column
                    {
                        *expr = Expr::Identifier(self.to.clone());
                    }
                }
            }
            ControlFlow::Continue(())
        }
    }

    let (qualifier, column) = from;
    let _ = crate::visit::walk_mut(
        expr,
        &mut Replacer {
            qualifier,
            column,
            to,
        },
    );
}

/// The single `Select` a query's body is, if it is one.
pub(super) fn query_select(query: &Query) -> Option<&Select> {
    match query.body.as_ref() {
        SetExpr::Select(select) => Some(select.as_ref()),
        _ => None,
    }
}

/// The clause by which a subquery shapes its rows beyond reading its FROM and WHERE, if
/// any.
///
/// Membership and parent inheritance read the subquery as a plain set of rows, so a clause
/// that drops rows from it lets the model grant rows the policy refuses. `TABLESAMPLE` is
/// named first because it thins the rows before any other clause sees them. `ONLY` leaves
/// out the rows of every table inheriting from the one it names, which a plain read
/// includes, while `t *` spells the plain read. `HAVING` is named ahead of the `GROUP BY` it
/// usually rides on because it is the clause doing the filtering. Plain `DISTINCT` drops
/// duplicate rows only, leaving the set itself intact.
pub(super) fn select_result_shaping_clause(select: &Select) -> Option<&'static str> {
    if any_named_source(select, &|factor| {
        matches!(
            factor,
            TableFactor::Table {
                sample: Some(_),
                ..
            }
        )
    }) {
        return Some("TABLESAMPLE");
    }
    if any_named_source(select, &|factor| {
        matches!(
            factor,
            TableFactor::Table {
                inheritance: Some(TableInheritance::Only { .. }),
                ..
            }
        )
    }) {
        return Some("ONLY");
    }
    if select.having.is_some() {
        return Some("HAVING");
    }
    if select.qualify.is_some() {
        return Some("QUALIFY");
    }
    let grouped = match &select.group_by {
        GroupByExpr::All(_) => true,
        GroupByExpr::Expressions(expressions, modifiers) => {
            !expressions.is_empty() || !modifiers.is_empty()
        }
    };
    if grouped {
        return Some("GROUP BY");
    }
    matches!(select.distinct, Some(Distinct::On(_))).then_some("DISTINCT ON")
}

/// True when `test` holds for any relation the `FROM` reads, nested joins included.
fn any_named_source(select: &Select, test: &dyn Fn(&TableFactor) -> bool) -> bool {
    select
        .from
        .iter()
        .any(|item| table_with_joins_has(item, test))
}

fn table_with_joins_has(item: &TableWithJoins, test: &dyn Fn(&TableFactor) -> bool) -> bool {
    core::iter::once(&item.relation)
        .chain(item.joins.iter().map(|join| &join.relation))
        .any(|factor| match factor {
            TableFactor::NestedJoin {
                table_with_joins, ..
            } => table_with_joins_has(table_with_joins, test),
            _ => test(factor),
        })
}

/// True when a row count is a literal of at least one, so it cannot empty a result.
fn limit_keeps_a_row(rows: &Expr) -> bool {
    extract_integer_value(rows).is_some_and(|rows| rows >= 1)
}

/// The clause by which a query's row limit can leave `EXISTS` with nothing, if any.
///
/// `EXISTS` asks only whether one row survives, so a limit matters where it can empty a
/// non-empty result: a count that is not a literal of at least one, or an offset past the
/// first row.
fn exists_emptying_limit_clause(query: &Query) -> Option<&'static str> {
    match &query.limit_clause {
        None => {}
        Some(LimitClause::LimitOffset {
            limit,
            offset,
            limit_by,
        }) => {
            if !limit_by.is_empty() || limit.as_ref().is_some_and(|rows| !limit_keeps_a_row(rows)) {
                return Some("LIMIT");
            }
            if offset
                .as_ref()
                .is_some_and(|offset| extract_integer_value(&offset.value) != Some(0))
            {
                return Some("OFFSET");
            }
        }
        Some(LimitClause::OffsetCommaLimit { .. }) => return Some("LIMIT"),
    }
    let fetch_keeps_a_row = query.fetch.as_ref().is_none_or(|fetch| {
        !fetch.percent && fetch.quantity.as_ref().is_none_or(limit_keeps_a_row)
    });
    (!fetch_keeps_a_row).then_some("FETCH")
}

/// The clause by which a query's row limit can drop a row from the set it reads, if any.
///
/// A plain set is not a set of one, so unlike `EXISTS` any limit refuses at all: which
/// rows survive turns on an order nothing here pins.
pub(super) fn set_limiting_clause(query: &Query) -> Option<&'static str> {
    if query.limit_clause.is_some() {
        return Some("LIMIT");
    }
    query.fetch.is_some().then_some("FETCH")
}

/// The `Select` a query projects when nothing narrows it, so its value is the projected
/// expression itself.
///
/// `PostgreSQL` empties a result with no `FROM` at all: `SELECT current_setting('k')
/// WHERE false`, `LIMIT 0`, `FETCH FIRST 0 ROWS` and `HAVING false` each return no row,
/// and a scalar subquery returning no row is NULL. `ORDER BY`, `DISTINCT` and a `WITH`
/// binding cannot drop the single row, so they are left alone.
pub(crate) fn projected_select(query: &Query) -> Option<&Select> {
    unnarrowed_select(query).filter(|select| select.from.is_empty())
}

/// The `Select` a query projects over what a call in its `FROM` returns, with the call and
/// the alias the `FROM` names it by, when nothing narrows the rows and the call passes no
/// argument.
///
/// A call to a function returning no set hands its `FROM` one row, so the projection is
/// the value of that row. Whether the function returns a set is the caller's to settle. An
/// alias renaming the columns, `WITH ORDINALITY` and a join each change the row, so they
/// are refused.
pub(crate) fn projected_call_select(query: &Query) -> Option<(&Select, &ObjectName, &Ident)> {
    if query_binds_its_own_names(query) {
        return None;
    }
    let select = unnarrowed_select(query)?;
    let [TableWithJoins { relation, joins }] = select.from.as_slice() else {
        return None;
    };
    let TableFactor::Table {
        name,
        alias,
        args: Some(args),
        with_ordinality: false,
        ..
    } = relation
    else {
        return None;
    };
    if !joins.is_empty() || !args.args.is_empty() || args.settings.is_some() {
        return None;
    }
    let qualifier = match alias {
        Some(TableAlias { name, columns, .. }) if columns.is_empty() => name,
        Some(_) => return None,
        None => name.0.last()?.as_ident()?,
    };
    Some((select, name, qualifier))
}

/// The single `Select` a query's body is when no limit, filter or grouping narrows the
/// rows its `FROM` gives.
fn unnarrowed_select(query: &Query) -> Option<&Select> {
    if set_limiting_clause(query).is_some() {
        return None;
    }
    let select = query_select(query)?;
    (select.selection.is_none() && select_result_shaping_clause(select).is_none()).then_some(select)
}

/// Why a subquery cannot be read as the plain set of rows in the table its `FROM` names.
pub(super) enum SubqueryRefusal {
    /// A clause thins the rows the subquery returns.
    Shaped(&'static str),
    /// A `WITH` clause binds names inside the subquery, so a name in its `FROM` may be
    /// that binding rather than the table it looks like.
    BindsItsOwnNames,
    /// A `FOR UPDATE` or `FOR SHARE` clause locks the rows it reads, which `PostgreSQL`
    /// also filters by the locked table's `UPDATE` policies.
    LocksItsRows,
    /// `ARRAY(subquery)` over an array column holds every row's elements rather than one
    /// value per row.
    FlattensArrays,
    /// A call in what the subquery selects or orders by may return other than one row per
    /// matched row, so `EXISTS` no longer tests whether a row matches.
    ChangesRowCount(String),
}

impl SubqueryRefusal {
    /// Why the subquery cannot become a membership relation, for the operator.
    ///
    /// A shaped subquery returns a subset, which pre-computing recovers. A binding is not
    /// a subset at all: the rows may come from anywhere the `WITH` reads. A lock is a
    /// subset again, but of a set the reader's own update rights decide. A call that
    /// aggregates or returns a set decides the row count itself. Each wants different
    /// advice.
    fn reason(self) -> String {
        match self {
            Self::Shaped(clause) => format!(
                "Subquery result is shaped by {clause}, so it admits fewer rows than a \
                 membership relation would grant, pre-compute the shaped set as its own table"
            ),
            Self::BindsItsOwnNames => String::from(
                "Subquery binds its own names in a WITH clause, so a table it reads may be \
                 that binding rather than the table of the same name, drop the WITH or read \
                 the tables directly",
            ),
            Self::LocksItsRows => String::from(
                "Subquery takes a row lock, so PostgreSQL filters it by the locked table's \
                 UPDATE policies as well and it finds fewer rows than a membership relation \
                 would grant, drop the lock from the policy",
            ),
            Self::FlattensArrays => String::from(
                "ARRAY(subquery) over an array column builds one array of every row's \
                 elements, so = ANY tests each element rather than one value per row, which \
                 no membership relation carries",
            ),
            Self::ChangesRowCount(call) => format!(
                "Subquery calls '{call}' in what it selects or orders by, which may be an \
                 aggregate returning one row where no row matches or a set-returning function \
                 returning no row where one does, so EXISTS does not test whether a member \
                 row exists, select a constant such as 1 instead"
            ),
        }
    }
}

/// The refusal a subquery's own name bindings earn, if it makes any.
///
/// Every binding is refused, referenced or not: a policy subquery that defines a `WITH` it
/// never reads is dead SQL, and deciding which bindings shadow a `FROM` name is the kind
/// of resolution whose failure direction is a grant.
pub(super) fn query_binds_its_own_names(query: &Query) -> bool {
    query.with.is_some()
}

/// The refusal a subquery's row locks earn, if it takes any.
///
/// Refused whatever the locked table's own policies say. Reading them here would mean
/// threading the schema through every extractor, and where the locked table has row level
/// security off the lock changes nothing, so this over-refuses that one shape in the safe
/// direction. The lock strength is deliberately not read: `PostgreSQL` filters all four
/// alike, and naming them would need a new arm the day `sqlparser` learns the two it still
/// refuses.
pub(super) fn query_locks_its_rows(query: &Query) -> Option<SubqueryRefusal> {
    if query.locks.is_empty() {
        return None;
    }
    Some(SubqueryRefusal::LocksItsRows)
}

/// Everything about the query itself, rather than its `SELECT`, that stops the subquery
/// being read as the plain set of rows in the table its `FROM` names.
///
/// One composition point, so a further query-level refusal reaches both spellings at once.
fn query_level_refusal(query: &Query) -> Option<SubqueryRefusal> {
    query_binds_its_own_names(query)
        .then_some(SubqueryRefusal::BindsItsOwnNames)
        .or_else(|| query_locks_its_rows(query))
}

/// The `Select` an `EXISTS` tests, paired with the reason it cannot be read plainly.
fn exists_subquery_select(expr: &Expr) -> Option<(&Select, Option<SubqueryRefusal>)> {
    let Expr::Exists {
        subquery,
        negated: false,
    } = expr
    else {
        return None;
    };
    let select = query_select(subquery)?;
    let refusal = query_level_refusal(subquery)
        .or_else(|| exists_emptying_limit_clause(subquery).map(SubqueryRefusal::Shaped))
        .or_else(|| select_result_shaping_clause(select).map(SubqueryRefusal::Shaped))
        .or_else(|| query_row_changing_call(subquery).map(SubqueryRefusal::ChangesRowCount));
    Some((select, refusal))
}

/// As [`exists_subquery_select`], for the callers that need the rows read plainly.
fn readable_exists_select(expr: &Expr) -> Option<&Select> {
    let (select, refusal) = exists_subquery_select(expr)?;
    refusal.is_none().then_some(select)
}

/// `EXISTS (SELECT ... WHERE kept AND gate)` as `gate AND EXISTS (SELECT ... WHERE kept)`,
/// for every conjunct `gate` that names no column and reads more than the policy text, so
/// no row of the subquery decides it.
///
/// A gate that is false or `NULL` leaves no row, and the conjunction denies both alike. No
/// composite is read under `NOT`, so a `NULL` gate never becomes a grant. Only a subquery
/// read as the plain set of its rows is split, and of those not one that yields a row when
/// its filter keeps none, through an aggregate, nor one without a `FROM`, whose only row
/// the gate alone decides.
///
/// `None` where no conjunct is such a gate.
pub(crate) fn exists_gated_beside(expr: &Expr) -> Option<Expr> {
    let Expr::Exists {
        subquery,
        negated: false,
    } = expr
    else {
        return None;
    };
    let select = readable_exists_select(expr)?;
    if select.from.is_empty() || !yields_no_row_when_empty(subquery) {
        return None;
    }
    let mut conjuncts = Vec::new();
    flatten_and_predicates(select.selection.as_ref()?, &mut conjuncts);
    let (gates, kept): (Vec<&Expr>, Vec<&Expr>) = conjuncts.into_iter().partition(|conjunct| {
        names_no_column(conjunct) && !conjunct_reads_only_the_row(conjunct, &[], &[])
    });
    let gate = combine_predicates_with_and(gates.into_iter().cloned().collect())?;
    let mut ungated = subquery.clone();
    if let SetExpr::Select(select) = ungated.body.as_mut() {
        select.selection = combine_predicates_with_and(kept.into_iter().cloned().collect());
    }
    Some(Expr::BinaryOp {
        left: Box::new(gate),
        op: BinaryOperator::And,
        right: Box::new(Expr::Exists {
            subquery: ungated,
            negated: false,
        }),
    })
}

/// Whether `expr` names no column anywhere, its subqueries included.
fn names_no_column(expr: &Expr) -> bool {
    struct Columns;

    impl Visitor for Columns {
        type Break = ();

        fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<()> {
            match expr {
                Expr::Identifier(_) | Expr::CompoundIdentifier(_) => ControlFlow::Break(()),
                _ => ControlFlow::Continue(()),
            }
        }
    }

    crate::visit::walk(expr, &mut Columns).is_continue()
}

/// The `(tested value, subquery)` of `x IN (SELECT ...)`, `x = ANY (SELECT ...)` or
/// `x = ANY (ARRAY(SELECT ...))`, paired with the reason the set of tested values cannot be
/// read plainly, if any.
///
/// Any row limit shapes that set here, `LIMIT 1` included: membership then tests one
/// arbitrary slice of the result rather than the whole of it, so reading it as full
/// membership grants rows the policy refuses. Ordering alone is irrelevant to a set
/// membership test.
fn membership_subquery_operands<'e, DB: DatabaseLike>(
    expr: &'e Expr,
    db: &DB,
) -> Option<(&'e Expr, &'e Query, Option<SubqueryRefusal>)> {
    let (lhs, query, constructed) = match expr {
        Expr::In {
            expr: lhs,
            target: InTarget::Subquery(subquery),
            negated: false,
            global: false,
        } => (lhs.as_ref(), subquery.as_ref(), false),
        Expr::AnyOp {
            left,
            compare_op: BinaryOperator::Eq,
            right,
            ..
        } => (
            left.as_ref(),
            set_query(right)?,
            matches!(right.as_ref(), Expr::Function(_)),
        ),
        _ => return None,
    };

    if let Some(refusal) = query_level_refusal(query) {
        return Some((lhs, query, Some(refusal)));
    }
    let refusal = set_limiting_clause(query)
        .or_else(|| select_result_shaping_clause(query_select(query)?))
        .map(SubqueryRefusal::Shaped)
        .or_else(|| {
            (constructed && constructs_from_array_column(query, db))
                .then_some(SubqueryRefusal::FlattensArrays)
        });
    Some((lhs, query, refusal))
}

/// Whether `ARRAY(query)` projects an array column, whose arrays the constructor
/// flattens into one array of their elements.
fn constructs_from_array_column<DB: DatabaseLike>(query: &Query, db: &DB) -> bool {
    let Some(select) = query_select(query) else {
        return false;
    };
    let Some(projected) = projected_columns(select) else {
        return false;
    };
    let sources = relation_sources(select);
    projected
        .into_iter()
        .filter_map(extract_qualified_column)
        .any(|(qualifier, column)| {
            sources
                .iter()
                .filter(|source| {
                    qualifier.as_deref().is_none_or(|qualifier| {
                        qualifier_matches_table(
                            qualifier,
                            &source.table_name,
                            source.alias.as_deref(),
                        )
                    })
                })
                .filter_map(|source| lookup_table(db, &source.table_name))
                .any(|table| column_holds_arrays(table, db, column.as_str()) == Some(true))
        })
}

/// As [`membership_subquery_operands`], for the callers that need the set read plainly.
fn readable_membership_subquery_operands<'e, DB: DatabaseLike>(
    expr: &'e Expr,
    db: &DB,
) -> Option<(&'e Expr, &'e Query)> {
    let (lhs, query, refusal) = membership_subquery_operands(expr, db)?;
    refusal.is_none().then_some((lhs, query))
}

/// Membership and parent inheritance written as `x IN (SELECT y FROM t WHERE p)`, and the
/// `= ANY` spelling of the same, the caller-on-the-left form included.
///
/// Verified on `PostgreSQL` 18 to admit exactly the rows `EXISTS (SELECT 1 FROM t WHERE p
/// AND y = x)` admits, over rows covering a member, a non-member, no membership row at
/// all, a row whose key is NULL, a member beside a NULL key, and a member failing a
/// residual predicate: zero disagreements. The only difference is NULL against false,
/// which filters either way. So it is rewritten into that `EXISTS` and handed to the
/// recognizers in dispatch order, which keeps every refusal they already make.
pub fn recognize_p4_in_subquery<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    command: PolicyCommand,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    let rewritten = membership_exists_from_in_subquery(expr, db, registry, outer_table)?;
    recognize_p5(&rewritten, db, registry, outer_table, command, state)
        .or_else(|| recognize_p4(&rewritten, db, registry, outer_table, state))
}

/// `x IN (SELECT y FROM t WHERE p)` as `EXISTS (SELECT y FROM t WHERE p AND t.y = outer.x)`.
///
/// A row value `(x1, x2) IN (SELECT y1, y2 ...)` pairs each tested value with the
/// projected column in its position, one equality per pair under the same `AND`. In a
/// clause that is not negated the two agree on every row. The row comparison is true
/// exactly where every pair is, and a `NULL` in any pair filters either way.
///
/// Both operands gain the qualifier the `IN` form leaves to scoping: the projection names
/// the subquery's own source, the tested value the guarded table. Without them a column
/// both tables spell alike reads as either, which drops the correlation and grants the
/// guarded table whole.
///
/// The tested value moves from the enclosing scope into the subquery's, where a source
/// visible under the tested value's qualifier would capture it. That source is renamed
/// first, which is what a membership table read against itself needs.
fn membership_exists_from_in_subquery<DB: DatabaseLike>(
    expr: &Expr,
    db: &DB,
    registry: &FunctionRegistry,
    outer_table: &str,
) -> Option<Expr> {
    let (tested, query) = readable_membership_subquery_operands(expr, db)?;
    let tested = match unparenthesize(tested) {
        Expr::Tuple(values) => values.as_slice(),
        _ => core::slice::from_ref(tested),
    };
    let tested = tested
        .iter()
        .map(|value| {
            if is_current_user_expr(value, registry) {
                Some(value.clone())
            } else if matches!(value, Expr::Identifier(_) | Expr::CompoundIdentifier(_)) {
                Some(qualified_column(value, outer_table))
            } else {
                None
            }
        })
        .collect::<Option<Vec<_>>>()?;
    let original_projection = projected_columns(query_select(query)?)?;
    if original_projection.len() != tested.len() {
        return None;
    }
    let mut proofs = if original_projection
        .iter()
        .any(|expression| matches!(unparenthesize(expression), Expr::Cast { .. }))
    {
        lookup_table(db, outer_table).and_then(|table| {
            SemanticProofs::for_expression(
                expr,
                &ExpressionScope::Table(table),
                db,
                IdentifierCase::AsWritten,
            )
            .ok()
        })
    } else {
        None
    };

    let mut rewritten = query.clone();
    let SetExpr::Select(body) = rewritten.body.as_mut() else {
        return None;
    };
    for value in &tested {
        if let Expr::CompoundIdentifier(parts) = value {
            if let Some(qualifier) = parts.iter().rev().nth(1) {
                unshadow_scope(body, &stored_ident_name(qualifier))?;
            }
        }
    }
    let mut projected = projected_columns(body)?;
    for (mut original, renamed) in original_projection.into_iter().zip(&mut projected) {
        let facts = if matches!(unparenthesize(original), Expr::Cast { .. }) {
            proofs.as_mut().and_then(|proofs| {
                sqlparser_expr_eval::evaluate_with_facts(
                    original,
                    &sqlparser::dialect::PostgreSqlDialect {},
                    &sqlparser_expr_eval::PostgreSqlOptions::default(),
                    &mut proofs.view(),
                    &sqlparser_expr_eval::Guarantees::new(),
                    sqlparser_expr_eval::EvaluationSettings::default(),
                )
                .ok()
            })
        } else {
            None
        };
        loop {
            match (original, *renamed) {
                (Expr::Nested(operand), Expr::Nested(renamed_operand)) => {
                    original = operand;
                    *renamed = renamed_operand;
                }
                (
                    Expr::Cast { expr: operand, .. },
                    Expr::Cast {
                        expr: renamed_operand,
                        ..
                    },
                ) if facts
                    .as_ref()
                    .and_then(|facts| facts.get(original))
                    .is_some_and(sqlparser_expr_eval::NodeFacts::identity_cast) =>
                {
                    original = operand;
                    *renamed = renamed_operand;
                }
                _ => break,
            }
        }
    }
    let projected: Vec<Expr> = match relation_sources(body).as_slice() {
        [source] => {
            let qualifier = source.alias.as_deref().unwrap_or(&source.table_name);
            projected
                .into_iter()
                .map(|column| qualified_column(column, qualifier))
                .collect()
        }
        _ => projected.into_iter().cloned().collect(),
    };
    let bounds = projected
        .into_iter()
        .zip(tested)
        .map(|(projected, tested)| Expr::BinaryOp {
            left: Box::new(projected),
            op: BinaryOperator::Eq,
            right: Box::new(tested),
        });
    let selection = body.selection.take().into_iter().chain(bounds);
    body.selection = selection.reduce(|left, right| Expr::BinaryOp {
        left: Box::new(left),
        op: BinaryOperator::And,
        right: Box::new(right),
    });
    Some(Expr::Exists {
        subquery: Box::new(rewritten),
        negated: false,
    })
}

/// The alias [`unshadow_scope`] gives a source hiding an enclosing one.
const UNSHADOWED_ALIAS: &str = "rls2fga_unshadowed";

/// Requalifies references to `outer` as [`UNSHADOWED_ALIAS`] for [`unshadow_scope`], and
/// marks the rewrite refused where that could change a reference's meaning.
struct Renamer<'a> {
    outer: &'a str,
    refused: bool,
}

impl VisitorMut for Renamer<'_> {
    type Break = ();

    fn pre_visit_query(&mut self, query: &mut Query) -> ControlFlow<()> {
        let binds_nothing =
            matches!(query.body.as_ref(), SetExpr::Select(nested) if nested.from.is_empty());
        if binds_nothing {
            ControlFlow::Continue(())
        } else {
            self.refused = true;
            ControlFlow::Break(())
        }
    }

    fn pre_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<()> {
        let Expr::CompoundIdentifier(parts) = expr else {
            return ControlFlow::Continue(());
        };
        let qualifiers = parts.split_last().map_or(&[][..], |(_, rest)| rest);
        if qualifiers
            .iter()
            .any(|part| stored_ident_name(part) == UNSHADOWED_ALIAS)
            || (qualifiers.len() > 1
                && qualifiers
                    .last()
                    .is_some_and(|part| stored_ident_name(part) == self.outer))
        {
            self.refused = true;
            return ControlFlow::Break(());
        }
        if let [qualifier, _] = parts.as_mut_slice() {
            if stored_ident_name(qualifier) == self.outer {
                *qualifier = Ident::new(UNSHADOWED_ALIAS);
            }
        }
        ControlFlow::Continue(())
    }
}

/// Rename the source of `select` visible as `outer`, so a reference to the enclosing
/// source of that name reaches it from inside `select`.
///
/// `None` where the renaming cannot keep every reference's meaning: a source among
/// several, a nested query binding names of its own, a reference longer than
/// `qualifier.column`, or one already naming the new alias.
fn unshadow_scope(select: &mut Select, outer: &str) -> Option<()> {
    let hides_outer = |factor: &TableFactor| {
        table_factor_parts(factor).is_none_or(|(table_name, alias)| {
            alias.unwrap_or_else(|| stored_relation_name(&table_name)) == outer
        })
    };
    let mut shadows = false;
    visit_visible_join_groups(select, &mut |group| {
        for factor in
            core::iter::once(&group.relation).chain(group.joins.iter().map(|join| &join.relation))
        {
            if !matches!(factor, TableFactor::NestedJoin { alias: None, .. }) && hides_outer(factor)
            {
                shadows = true;
            }
        }
    });
    if !shadows {
        return Some(());
    }
    if !matches!(
        select.from.as_slice(),
        [TableWithJoins {
            relation: TableFactor::Table { .. },
            joins,
        }] if joins.is_empty()
    ) {
        return None;
    }

    let mut renamer = Renamer {
        outer,
        refused: false,
    };
    let _ = crate::visit::walk_mut(select, &mut renamer);
    if renamer.refused {
        return None;
    }
    let [TableWithJoins {
        relation: TableFactor::Table { alias, .. },
        ..
    }] = select.from.as_mut_slice()
    else {
        return None;
    };
    *alias = Some(TableAlias {
        explicit: true,
        name: Ident::new(UNSHADOWED_ALIAS),
        columns: Vec::new(),
        at: None,
    });
    Some(())
}

/// `col` as `qualifier.col`, leaving anything already qualified alone.
///
/// The synthesized qualifier is quoted around the table's stored name, so its own stored
/// form is exactly that name whatever case the schema declared it in.
fn qualified_column(expr: &Expr, qualifier: &str) -> Expr {
    let Expr::Identifier(column) = expr else {
        return expr.clone();
    };
    Expr::CompoundIdentifier(vec![
        Ident::with_quote('"', stored_relation_name(qualifier)),
        column.clone(),
    ])
}

/// The columns a select projects in order, qualifiers kept. `*`, or any item that is not
/// a column reference, yields `None`.
fn projected_columns(select: &Select) -> Option<Vec<&Expr>> {
    select.projection.iter().map(projected_column).collect()
}

/// The column one projection item names, qualifier kept.
fn projected_column(item: &SelectItem) -> Option<&Expr> {
    let (SelectItem::UnnamedExpr(expr) | SelectItem::ExprWithAlias { expr, .. }) = item else {
        return None;
    };
    extract_column_name(expr).is_some().then_some(expr)
}

fn classify_membership_select<'db, DB: DatabaseLike>(
    select: &Select,
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<ClassifiedExpr> {
    match analyze_membership_select(select, db, registry, outer_table, state) {
        MembershipSelectAnalysis::Unique {
            join_table,
            columns:
                MembershipColumns {
                    pairs,
                    user_column,
                    member_match: MemberMatch::Caller,
                    extra_predicates,
                },
        } => Some(ClassifiedExpr {
            pattern: PatternClass::P4ExistsMembership(ExistsMembership {
                join_table: resolve_table_id(db, &join_table)?,
                pairs,
                user_column,
                extra_predicates,
            }),
            confidence: ConfidenceLevel::A,
        }),
        MembershipSelectAnalysis::Unique {
            join_table,
            columns:
                MembershipColumns {
                    pairs,
                    user_column,
                    member_match: MemberMatch::InCallerSet { source, separator },
                    extra_predicates,
                },
        } => Some(ClassifiedExpr {
            pattern: PatternClass::P18MembershipInCallerSet(MembershipInCallerSet {
                membership: ExistsMembership {
                    join_table: resolve_table_id(db, &join_table)?,
                    pairs,
                    user_column,
                    extra_predicates,
                },
                separator,
                source: *source,
            }),
            confidence: ConfidenceLevel::A,
        }),
        MembershipSelectAnalysis::Unique {
            join_table,
            columns:
                MembershipColumns {
                    pairs,
                    member_match:
                        MemberMatch::RequestValues {
                            compared, outside, ..
                        },
                    extra_predicates,
                    ..
                },
        } => {
            // A field taken out of a declared document is indirection, which caps at B.
            let confidence = compared
                .iter()
                .map(|compared| session::grade(&compared.source))
                .min()
                .unwrap_or(ConfidenceLevel::A);
            Some(ClassifiedExpr {
                pattern: PatternClass::P32MembershipOnRequestValues(MembershipOnRequestValues {
                    join_table: resolve_table_id(db, &join_table)?,
                    pairs,
                    compared,
                    extra_predicates,
                    outside,
                }),
                confidence,
            })
        }
        MembershipSelectAnalysis::Uncorrelated {
            member_table,
            user_column,
            extra_predicates,
        } => Some(ClassifiedExpr {
            pattern: PatternClass::P13UncorrelatedMembership(UncorrelatedMembership {
                member_table: resolve_table_id(db, &member_table)?,
                user_column,
                extra_predicates,
            }),
            confidence: ConfidenceLevel::A,
        }),
        MembershipSelectAnalysis::RequestValuesRow {
            table,
            compared,
            outside,
            extra_predicates,
            alternatives,
        } => {
            // A field taken out of a declared document is indirection, which caps at B.
            let confidence = compared
                .iter()
                .map(|compared| session::grade(&compared.source))
                .min()
                .unwrap_or(ConfidenceLevel::A);
            Some(ClassifiedExpr {
                pattern: PatternClass::P33RequestValuesInTable(RequestValuesInTable {
                    table: resolve_table_id(db, &table)?,
                    compared,
                    extra_predicates,
                    alternatives,
                    outside,
                }),
                confidence,
            })
        }
        MembershipSelectAnalysis::AmbiguousMultiple
        | MembershipSelectAnalysis::AmbiguousNoUniqueJoin
        | MembershipSelectAnalysis::JoinsAnotherTable { .. }
        | MembershipSelectAnalysis::ScansEntityByOwnKey { .. }
        | MembershipSelectAnalysis::ReadsFunctionRows { .. }
        | MembershipSelectAnalysis::RescansGuardedTable
        | MembershipSelectAnalysis::UnkeyedPairing { .. }
        | MembershipSelectAnalysis::NoMatch => None,
    }
}

enum MembershipSelectAnalysis {
    Unique {
        join_table: String,
        columns: MembershipColumns,
    },
    AmbiguousMultiple,
    AmbiguousNoUniqueJoin,
    /// The subquery reads more than one table, so it carries conditions a single
    /// membership relation cannot express.
    JoinsAnotherTable {
        tables: Vec<String>,
    },
    /// The join column is the scanned table's own identity, so the subquery selects
    /// entities rather than membership rows.
    ScansEntityByOwnKey {
        join_table: String,
    },
    /// The subquery names no outer column at all, so it asks only whether the caller
    /// is a member of anything. Every row of the guarded table then passes together.
    Uncorrelated {
        member_table: String,
        user_column: ColumnName,
        extra_predicates: ResidualPredicates,
    },
    /// The subquery names no outer column and no caller, comparing the scanned row with
    /// values the request carries alone, so it asks only whether some row holds the
    /// request's values. Every row of the guarded table then passes together.
    RequestValuesRow {
        table: String,
        compared: Vec<ComparedValue>,
        outside: Vec<OutsideSet>,
        extra_predicates: ResidualPredicates,
        alternatives: Vec<Vec<ResidualPredicate>>,
    },
    /// The equalities pair several columns, and the pairing names no single parent
    /// object per membership row.
    UnkeyedPairing {
        reason: String,
    },
    /// The subquery reads the rows a function call in its `FROM` returns. Whether the
    /// function's body reads the guarded table, and as whom, is the declared helper route's
    /// question, so the call is refused by name rather than guessed to be the guarded table.
    ReadsFunctionRows {
        function: String,
    },
    /// The subquery scans the guarded table itself, which `PostgreSQL` refuses to plan:
    /// reading it re-enters the policy being evaluated. Verified on `PostgreSQL` 18, which
    /// raises `infinite recursion detected in policy`.
    RescansGuardedTable,
    NoMatch,
}

fn analyze_membership_select<'db, DB: DatabaseLike>(
    select: &Select,
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> MembershipSelectAnalysis {
    if let Some(function) = called_source(select) {
        return MembershipSelectAnalysis::ReadsFunctionRows { function };
    }

    if membership_sources_include_ambiguous_unresolvable_shape(select, db)
        && selection_references_current_user(select, registry)
    {
        return MembershipSelectAnalysis::AmbiguousNoUniqueJoin;
    }

    // Fail closed on self-joins: not expressible as static tuples.
    let all_sources = relation_sources(select);
    let unique_table_count = all_sources
        .iter()
        .map(|source| {
            resolve_table_id(db, &source.table_name)
                .map_or_else(|| source.table_name.clone(), |table| table.to_string())
        })
        .collect::<BTreeSet<_>>()
        .len();
    if unique_table_count != all_sources.len() {
        return MembershipSelectAnalysis::AmbiguousMultiple;
    }

    // Scanning the guarded table inside its own policy is a read PostgreSQL refuses to
    // plan, and the scan is a fresh one either way, so nothing in the subquery names the
    // guarded row. Inside a definer expansion whose reads provably bypass row level
    // security the scan is the owner's, which probe A shows never recurses, so the
    // membership routes below answer it.
    if !state.reading_as_owner()
        && all_sources.iter().any(|source| {
            // A source the schema cannot place may be the guarded table, so it refuses.
            written_tables_are_same(db, &source.table_name, outer_table).unwrap_or(true)
        })
    {
        return MembershipSelectAnalysis::RescansGuardedTable;
    }

    let MembershipMatches {
        mut matches,
        uncorrelated,
        request_row,
    } = membership_matches(select, &all_sources, db, registry, outer_table, state);
    if matches.len() > 1 {
        return MembershipSelectAnalysis::AmbiguousMultiple;
    }
    match matches.pop() {
        Some((join_table, mut columns)) => {
            let Some(join_table_id) = resolve_table_id(db, &join_table) else {
                return MembershipSelectAnalysis::UnkeyedPairing {
                    reason: format!("the membership table '{join_table}' does not resolve"),
                };
            };
            let Some(outer_table_id) = resolve_table_id(db, outer_table) else {
                return MembershipSelectAnalysis::UnkeyedPairing {
                    reason: format!("the guarded table '{outer_table}' does not resolve"),
                };
            };
            columns.pairs = match resolve_membership_pairing(
                columns.pairs,
                &join_table_id,
                &outer_table_id,
                db,
            ) {
                Ok((pairs, _)) => pairs,
                Err(reason) => return MembershipSelectAnalysis::UnkeyedPairing { reason },
            };
            // A membership row points at a parent. When the join column is the
            // scanned table's own identity, the rows are the entities themselves and
            // keying them by the child's identifier pairs unrelated rows.
            if let [pair] = columns.pairs.as_slice() {
                if scans_root_entity_by_its_key(db, &join_table, pair.join_column.as_str()) {
                    return MembershipSelectAnalysis::ScansEntityByOwnKey {
                        join_table: join_table_id.to_string(),
                    };
                }
            }
            // A third table in the subquery carries conditions that no single
            // membership relation can express, and keeping only the matching side
            // would drop them.
            let foreign: Vec<String> = all_sources
                .iter()
                .filter(|source| {
                    // An unprovable pair counts as foreign, which refuses rather than
                    // dropping a third table's conditions.
                    !written_tables_are_same(db, &source.table_name, &join_table).unwrap_or(false)
                })
                .map(|source| {
                    resolve_table_id(db, &source.table_name)
                        .map_or_else(|| source.table_name.clone(), |table| table.to_string())
                })
                .collect();
            if !foreign.is_empty() {
                return MembershipSelectAnalysis::JoinsAnotherTable { tables: foreign };
            }
            MembershipSelectAnalysis::Unique {
                join_table,
                columns,
            }
        }
        None if selection_references_current_user(select, registry) => uncorrelated
            .and_then(|(source, predicates)| {
                analyze_uncorrelated_membership(
                    select,
                    db,
                    outer_table,
                    &source,
                    &predicates.selection,
                    registry,
                    state,
                )
            })
            .unwrap_or(MembershipSelectAnalysis::AmbiguousNoUniqueJoin),
        None => request_row
            .and_then(|(table, columns)| {
                request_values_row(select, db, outer_table, table, columns)
            })
            .unwrap_or(MembershipSelectAnalysis::NoMatch),
    }
}

/// The subquery asks only whether a row of its one table holds the values the request
/// carries, naming no column of the guarded table and no caller.
///
/// The translation decides the whole table at once, so the subquery has to read exactly
/// one table other than the guarded one, with no joins.
fn request_values_row<DB: DatabaseLike>(
    select: &Select,
    db: &DB,
    outer_table: &str,
    table: String,
    columns: MembershipColumns,
) -> Option<MembershipSelectAnalysis> {
    let mut has_joins = false;
    visit_visible_join_groups(select, &mut |group| has_joins |= !group.joins.is_empty());
    if has_joins || written_tables_are_same(db, &table, outer_table).unwrap_or(true) {
        return None;
    }
    let MemberMatch::RequestValues {
        compared,
        outside,
        alternatives,
    } = columns.member_match
    else {
        return None;
    };
    Some(MembershipSelectAnalysis::RequestValuesRow {
        table,
        compared,
        outside,
        extra_predicates: columns.extra_predicates,
        alternatives,
    })
}

/// Columns whose value the evaluating session's time zone decides.
pub(crate) fn session_zoned_columns<DB: DatabaseLike>(table: &DB::Table, db: &DB) -> Vec<String> {
    table
        .columns(db)
        .into_iter()
        .flatten()
        .filter(|column| type_carries_a_zone(&column.data_type(db).name(db)))
        .map(|column| column.stored_column_name().into_owned())
        .collect()
}

/// The names of `table`'s columns, as the schema stores them.
pub(crate) fn stored_column_names<DB: DatabaseLike>(table: &DB::Table, db: &DB) -> Vec<String> {
    table
        .columns(db)
        .into_iter()
        .flatten()
        .map(|column| column.stored_column_name().into_owned())
        .collect()
}

/// A qualified or quoted spelling names the same type as the bare one.
fn type_carries_a_zone(data_type: &str) -> bool {
    let lowered = data_type.to_ascii_lowercase();
    let terminal = lowered
        .rsplit('.')
        .next()
        .unwrap_or(&lowered)
        .trim_matches('"');
    terminal.starts_with("timestamptz")
        || terminal.starts_with("timetz")
        || ((terminal.starts_with("timestamp") || terminal.starts_with("time"))
            && terminal.contains("with time zone"))
}

/// The subquery asks only whether the caller is a member of something, naming no column
/// of the guarded table.
///
/// Every refusal here matters, because the translation grants the whole table at once:
/// exactly one source with no joins, exactly one comparison against the caller, and
/// nothing reaching outside that one table. Anything else stays refused.
fn analyze_uncorrelated_membership<'db, DB: DatabaseLike>(
    select: &Select,
    db: &'db DB,
    outer_table: &str,
    source: &RelationSource,
    predicates: &[AnalyzedMembershipPredicate<'_>],
    registry: &FunctionRegistry,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<MembershipSelectAnalysis> {
    let mut has_joins = false;
    visit_visible_join_groups(select, &mut |group| has_joins |= !group.joins.is_empty());
    if has_joins {
        return None;
    }
    // Reading the guarded table itself is a self-reference, not a member source.
    if written_tables_are_same(db, &source.table_name, outer_table).unwrap_or(true) {
        return None;
    }
    let member = lookup_table(db, &source.table_name)?;
    let columns = stored_column_names(member, db);
    let session_zoned_columns = session_zoned_columns(member, db);

    select.selection.as_ref()?;

    let mut user_column: Option<ColumnName> = None;
    let mut extras: Vec<ResidualPredicate> = Vec::new();
    for analyzed in predicates {
        let predicate = analyzed.predicate;
        match &analyzed.analysis {
            MembershipEqAnalysis::UserColumn(column, MemberMatch::Caller)
                if user_column.is_none() =>
            {
                user_column = Some(column.clone());
                continue;
            }
            // A second caller comparison, a link to the outer row, or a join column
            // all mean this is not the shape. So does a column holding a grant rather
            // than a person, since granting the whole table to whoever appears in it
            // needs the rows to name people.
            //
            // That last case is a second line rather than the one that refuses today:
            // the caller reaches here only when the subquery references the caller, and
            // a declared set is not the caller, so the shape stops earlier. Kept so a
            // widening of that entry condition cannot turn grant keys into users, and
            // pinned by `an_uncorrelated_subquery_testing_a_declared_set_is_refused`.
            MembershipEqAnalysis::UserColumn(..)
            | MembershipEqAnalysis::RequestValue(_)
            | MembershipEqAnalysis::FkCandidate { .. }
            | MembershipEqAnalysis::OuterCorrelation => return None,
            MembershipEqAnalysis::NotRelevant => {}
        }
        if predicate_references_other_table(predicate, &source.table_name, source.alias.as_deref())
        {
            return None;
        }
        let mut normalized = predicate.clone();
        strip_qualifier_from_expr(&mut normalized, &source.table_name, source.alias.as_deref());
        let scope = MembershipScope {
            table: &source.table_name,
            alias: source.alias.as_deref(),
            columns: &columns,
            guarded_table: outer_table,
        };
        let residual = residual_admitted(
            &mut normalized,
            Some(db),
            registry,
            &scope,
            state,
            &session_zoned_columns,
        )?;
        extras.push(residual);
    }

    Some(MembershipSelectAnalysis::Uncorrelated {
        member_table: source.table_name.clone(),
        user_column: user_column?,
        extra_predicates: ResidualPredicates::new(extras),
    })
}

/// How an accepted membership pairing names its parent.
pub(crate) enum MembershipPairing {
    /// One pair on a column that is not the guarded key, so the parent is decided from
    /// the join column alone.
    Single,
    /// The pairs are the host columns of one declared foreign key onto this
    /// table's full primary key.
    ForeignKey {
        /// The referenced table, as the schema spells it.
        parent_table: TableId,
    },
    /// The outer columns are the guarded table's own full primary key, so the
    /// parent is the guarded row itself.
    SelfKeyed,
}

/// The pairs ordered by the key that names the parent object, with the route that
/// accepted them, or the refusal reason.
///
/// Pairs name one parent object per membership row when their outer columns are the
/// guarded table's own primary key, when they are the host columns of one declared foreign
/// key onto a table's full primary key, or when one pair names a column of the join table.
/// The one resolver for classification and emission, so an oracle-supplied pattern is
/// validated by the same rules the recognizer applies.
pub(crate) fn resolve_membership_pairing<DB: DatabaseLike>(
    pairs: Vec<MembershipJoinPair>,
    join_table: &TableId,
    outer_table: &TableId,
    db: &DB,
) -> Result<(Vec<MembershipJoinPair>, MembershipPairing), String> {
    if pairs.is_empty() {
        return Err("the membership subquery correlates no column pair".to_string());
    }
    if pairs.len() == 1 {
        return Ok(match self_key_pair_order(&pairs, outer_table, db) {
            Some(ordered) => (ordered, MembershipPairing::SelfKeyed),
            None => (pairs, MembershipPairing::Single),
        });
    }
    if let Some(column) = first_duplicate_pair_column(&pairs) {
        return Err(format!(
            "the membership equalities pair '{column}' twice, which is not a key pairing"
        ));
    }
    match composite_fk_pair_order(&pairs, join_table, db) {
        FkPairing::One {
            ordered,
            parent_table,
        } => return Ok((ordered, MembershipPairing::ForeignKey { parent_table })),
        FkPairing::Several => {
            return Err(format!(
                "two foreign keys of '{join_table}' cover the joined columns, so the \
                 parent they name is ambiguous"
            ))
        }
        FkPairing::None => {}
    }
    if let Some(ordered) = self_key_pair_order(&pairs, outer_table, db) {
        return Ok((ordered, MembershipPairing::SelfKeyed));
    }
    Err(format!(
        "the {} membership equalities match neither a declared foreign key of \
         '{join_table}' nor the primary key of '{outer_table}', so no single parent \
         object is named",
        pairs.len()
    ))
}

/// A column either side of the pairing names twice, if any.
fn first_duplicate_pair_column(pairs: &[MembershipJoinPair]) -> Option<&ColumnName> {
    let mut join_seen = BTreeSet::new();
    let mut outer_seen = BTreeSet::new();
    for pair in pairs {
        if !join_seen.insert(pair.join_column.as_str()) {
            return Some(&pair.join_column);
        }
        if !outer_seen.insert(pair.outer_column.as_str()) {
            return Some(&pair.outer_column);
        }
    }
    None
}

/// How the declared foreign keys of the join table cover a pairing.
enum FkPairing {
    /// Exactly one covers it, and the pairs come back in its referenced key's order.
    One {
        ordered: Vec<MembershipJoinPair>,
        parent_table: TableId,
    },
    /// More than one covers it, so the parent is ambiguous.
    Several,
    /// None covers it.
    None,
}

/// The pairs reordered by the primary key of the table one declared foreign key
/// references, when the pairs' join columns are exactly that key's host columns.
///
/// The referenced columns must be the referenced table's full primary key, which is
/// how the parent's own rows name its objects, so the order threads through to one
/// spelling per object. Hosts and referenced columns pair positionally.
fn composite_fk_pair_order<DB: DatabaseLike>(
    pairs: &[MembershipJoinPair],
    join_table: &TableId,
    db: &DB,
) -> FkPairing {
    let Some(table) = lookup_table_id(db, join_table) else {
        return FkPairing::None;
    };
    let join_set: BTreeSet<&str> = pairs.iter().map(|pair| pair.join_column.as_str()).collect();
    let mut matched: Option<(Vec<MembershipJoinPair>, TableId)> = None;
    for fk in table.foreign_keys(db).into_iter().flatten() {
        let Ok(hosts) = fk.host_columns(db) else {
            continue;
        };
        let hosts: Vec<String> = hosts.map(|c| c.stored_column_name().into_owned()).collect();
        if hosts.len() != pairs.len()
            || hosts.iter().map(String::as_str).collect::<BTreeSet<_>>() != join_set
        {
            continue;
        }
        let (Ok(referenced_table), Ok(referenced)) =
            (fk.referenced_table(db), fk.referenced_columns(db))
        else {
            continue;
        };
        let referenced: Vec<String> = referenced
            .map(|c| c.stored_column_name().into_owned())
            .collect();
        let Ok(pk) = referenced_table.primary_key_columns(db) else {
            continue;
        };
        let pk: Vec<String> = pk.map(|c| c.stored_column_name().into_owned()).collect();
        if pk.is_empty()
            || pk.len() != referenced.len()
            || pk.iter().collect::<BTreeSet<_>>() != referenced.iter().collect::<BTreeSet<_>>()
        {
            continue;
        }
        let ordered: Option<Vec<MembershipJoinPair>> = pk
            .iter()
            .map(|pk_col| {
                let position = referenced.iter().position(|column| column == pk_col)?;
                let host = hosts.get(position)?.as_str();
                pairs
                    .iter()
                    .find(|pair| pair.join_column.as_str() == host)
                    .cloned()
            })
            .collect();
        let Some(ordered) = ordered else {
            continue;
        };
        if matched.is_some() {
            return FkPairing::Several;
        }
        matched = Some((ordered, table_identity(referenced_table)));
    }
    matched.map_or(FkPairing::None, |(ordered, parent_table)| FkPairing::One {
        ordered,
        parent_table,
    })
}

/// The pairs reordered by the guarded table's primary key, when the outer columns
/// are exactly that key. The parent is then the guarded row itself, named as its
/// own key names it.
fn self_key_pair_order<DB: DatabaseLike>(
    pairs: &[MembershipJoinPair],
    outer_table: &TableId,
    db: &DB,
) -> Option<Vec<MembershipJoinPair>> {
    let table = lookup_table_id(db, outer_table)?;
    let pk: Vec<String> = table
        .primary_key_columns(db)
        .ok()?
        .map(|c| c.stored_column_name().into_owned())
        .collect();
    if pk.len() != pairs.len() {
        return None;
    }
    pk.iter()
        .map(|pk_col| {
            pairs
                .iter()
                .find(|pair| pair.outer_column.as_str() == pk_col.as_str())
                .cloned()
        })
        .collect()
}

/// True when `column` is `table`'s own identity rather than a link to a parent:
/// the single-column primary key, and not itself a foreign key.
///
/// A dependent row keyed by its parent (`doc_owner(doc_id PRIMARY KEY REFERENCES
/// docs)`) is a membership row and stays translatable. A root entity scanned by its
fn scans_root_entity_by_its_key<DB: DatabaseLike>(db: &DB, table: &str, column: &str) -> bool {
    let Some(meta) = lookup_table(db, table) else {
        return false;
    };
    // Returning true refuses the policy, so an unreadable key cannot rule the scan out.
    let Ok(primary_key) = meta.primary_key_column(db) else {
        return true;
    };
    let is_primary_key = primary_key.is_some_and(|pk| pk.stored_column_name() == column);
    if !is_primary_key {
        return false;
    }
    !meta.foreign_keys(db).into_iter().flatten().any(|fk| {
        fk.host_column(db)
            .ok()
            .flatten()
            .is_some_and(|host| host.stored_column_name() == column)
    })
}

pub(crate) fn diagnose_p4_membership_ambiguity<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<String> {
    fn diagnose_select<'db, DB: DatabaseLike>(
        select: &Select,
        db: &'db DB,
        registry: &FunctionRegistry,
        outer_table: &str,
        state: &ExpansionState<'_, 'db, DB>,
    ) -> Option<String> {
        match analyze_membership_select(select, db, registry, outer_table, state) {
            MembershipSelectAnalysis::AmbiguousMultiple => Some(
                "Ambiguous membership pattern: multiple candidate membership sources matched"
                    .to_string(),
            ),
            MembershipSelectAnalysis::AmbiguousNoUniqueJoin => Some(
                "Ambiguous membership pattern: could not infer a unique membership join"
                    .to_string(),
            ),
            MembershipSelectAnalysis::JoinsAnotherTable { tables } => Some(format!(
                "Membership subquery reads {} together, and a single OpenFGA relation cannot \
                 carry a condition on the joined table, so split the check or pre-compute a \
                 membership table",
                tables.join(" and ")
            )),
            MembershipSelectAnalysis::ScansEntityByOwnKey { join_table } => Some(format!(
                "Subquery selects '{join_table}' rows by their own primary key, so they are \
                 '{join_table}' entities rather than membership rows, and the foreign key \
                 from the policy's table to '{join_table}' should make the link parent \
                 inheritance"
            )),
            MembershipSelectAnalysis::RescansGuardedTable => {
                let outer_table = resolve_table_id(db, outer_table)
                    .map_or_else(|| outer_table.to_string(), |table| table.to_string());
                Some(format!(
                    "Subquery reads '{outer_table}', the table the policy guards, so PostgreSQL \
                     raises infinite recursion on every read and no reference in it names the \
                     guarded row, so drop the inner scan and correlate against '{outer_table}' \
                     directly"
                ))
            }
            MembershipSelectAnalysis::ReadsFunctionRows { function } => {
                Some(reads_function_rows(&function))
            }
            MembershipSelectAnalysis::UnkeyedPairing { reason } => Some(reason),
            MembershipSelectAnalysis::Unique { .. }
            | MembershipSelectAnalysis::Uncorrelated { .. }
            | MembershipSelectAnalysis::RequestValuesRow { .. }
            | MembershipSelectAnalysis::NoMatch => None,
        }
    }

    if let Expr::Exists { .. } = expr {
        let (select, refusal) = exists_subquery_select(expr)?;
        return match refusal {
            Some(refusal) => Some(refusal.reason()),
            None => diagnose_select(select, db, registry, outer_table, state),
        };
    }

    let (_, query, refusal) = membership_subquery_operands(expr, db)?;
    if let Some(refusal) = refusal {
        return Some(refusal.reason());
    }
    let select = query_select(query)?;
    // A set read from no table is the caller's, and the fallback names what it lacks.
    if select.from.is_empty() {
        return None;
    }
    // A function read through `*` projects no column either, and the call is what names
    // the refusal.
    if let Some(function) = called_source(select) {
        return Some(reads_function_rows(&function));
    }
    if projected_columns(select).is_none() {
        return Some(
            "Subquery selects an expression rather than a column, so nothing links it to the \
             guarded row, so project the correlating column instead"
                .to_string(),
        );
    }
    // Diagnose the rewrite the recognizer classifies, so the reason names the shape the
    // analyzer saw rather than the one the policy spells.
    let rewritten = membership_exists_from_in_subquery(expr, db, registry, outer_table)?;
    let Expr::Exists { subquery, .. } = &rewritten else {
        return None;
    };
    diagnose_select(query_select(subquery)?, db, registry, outer_table, state)
}

/// Why a subquery reading the rows `function` returns does not translate.
fn reads_function_rows(function: &str) -> String {
    format!(
        "Subquery reads the rows function '{function}' returns, which translate only when \
         '{function}' is a declared helper and the column is compared with every row it \
         returns"
    )
}

pub(crate) fn diagnose_p5_parent_inheritance_ambiguity<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    command: PolicyCommand,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<String> {
    // The `IN (SELECT ...)` spelling reaches the recognizers rewritten, so the diagnosis
    // has to read the same expression they refused.
    let rewritten = membership_exists_from_in_subquery(expr, db, registry, outer_table);
    let expr = rewritten.as_ref().unwrap_or(expr);
    let select = readable_exists_select(expr)?;
    let analysis = analyze_p5_parent_inheritance(select, db, outer_table)?;

    if analysis.candidates.len() > 1 {
        return Some(
            "Ambiguous parent inheritance pattern: multiple candidate parent sources matched"
                .to_string(),
        );
    }
    if let Some(parent) = analysis.unkeyed_parent {
        return Some(format!(
            "Ambiguous parent inheritance pattern: the columns correlated with '{parent}' do \
             not cover the key naming its rows, so they name no single parent row"
        ));
    }
    if let Some(parent) = analysis.unbound_parent {
        return Some(format!(
            "Ambiguous parent inheritance pattern: the columns correlated with '{parent}' go \
             beyond the key naming its rows, and no validated foreign key checked whenever \
             that key is set states every correlated pair"
        ));
    }
    // The parent is unambiguous and its own rule is what failed, so say which rule and
    // why. Without this the operator reads "could not infer a unique membership join"
    // for a filter whose parent was inferred perfectly well.
    analysis.candidates.into_iter().find_map(|candidate| {
        let parent_name = || {
            resolve_table_id(db, &candidate.parent_table)
                .map_or_else(|| candidate.parent_table.clone(), |table| table.to_string())
        };
        let rule = combine_predicates_with_and(candidate.inner_predicates);
        // Only where the recognizer would otherwise have accepted, so a shape refused for
        // another reason keeps its own.
        let reached = joins_drop_no_row(
            select,
            rule.as_ref(),
            &candidate.parent_table,
            candidate.parent_alias.as_deref(),
            db,
        ) && !resolve_table_id(db, &candidate.parent_table)
            .is_some_and(|parent| parent_enforces_row_security(db, &parent));
        let Some(rule) = rule else {
            return reached.then(|| nothing_to_inherit(&parent_name()));
        };
        let Some(inner) = inherited_rule_on_parent(
            rule,
            select,
            &candidate.parent_table,
            candidate.parent_alias.as_deref(),
            db,
        ) else {
            return Some(format!(
                "The rule inherited from '{}' reads another relation of the subquery, \
                 which one relation cannot carry",
                parent_name()
            ));
        };
        match crate::classifier::policy_classifier::classify_expr_in_state(
            &inner,
            db,
            registry,
            &candidate.parent_table,
            command,
            state,
        )
        .pattern
        {
            PatternClass::Unknown(UnclassifiedExpr { reason, .. }) => Some(format!(
                "The rule inherited from '{}' is not translatable: {reason}",
                parent_name()
            )),
            PatternClass::P10ConstantBool(ConstantBool { value: true }) if reached => {
                Some(nothing_to_inherit(&parent_name()))
            }
            _ => None,
        }
    })
}

/// Why a bare delegation to a parent that enforces nothing is refused.
fn nothing_to_inherit(parent_table: &str) -> String {
    format!(
        "The rule inherited from '{parent_table}' is that table's own read rule, and \
         '{parent_table}' enforces no row security, so there is nothing to inherit"
    )
}

#[derive(Debug, Clone)]
pub(super) struct P5InheritanceCandidate {
    pub(super) parent_table: String,
    /// Alias the subquery gave the parent table, if any. Predicates nested inside
    /// this subquery refer to the parent through it.
    pub(super) parent_alias: Option<String>,
    pub(super) fk_columns: Vec<ColumnName>,
    pub(super) inner_predicates: Vec<Expr>,
}

#[derive(Debug, Clone, Default)]
pub(super) struct P5InheritanceAnalysis {
    pub(super) candidates: Vec<P5InheritanceCandidate>,
    /// A source correlated on several columns that do not cover its row key.
    pub(super) unkeyed_parent: Option<String>,
    /// A source correlated on its row key and further columns that no declared foreign key
    /// holds every row to.
    pub(super) unbound_parent: Option<String>,
}

pub(super) fn analyze_p5_parent_inheritance<DB: DatabaseLike>(
    select: &Select,
    db: &DB,
    outer_table: &str,
) -> Option<P5InheritanceAnalysis> {
    let sources = relation_sources(select);
    if sources.is_empty() {
        return None;
    }

    let outer_table_meta = lookup_table(db, outer_table)?;
    let selection = select.selection.as_ref()?;

    let outer_cols = stored_column_names(outer_table_meta, db);
    let mut predicates = Vec::new();
    flatten_and_predicates(selection, &mut predicates);

    let mut analysis = P5InheritanceAnalysis::default();

    for source in sources {
        let Some(parent_table) = lookup_table(db, &source.table_name) else {
            continue;
        };
        let parent_cols = stored_column_names(parent_table, db);

        let mut pairs: Vec<(ColumnName, ColumnName)> = Vec::new();
        let mut inner_predicates = Vec::new();
        for pred in &predicates {
            match extract_parent_join_columns(
                pred,
                outer_table,
                &outer_cols,
                &source.table_name,
                source.alias.as_deref(),
                &parent_cols,
            ) {
                Some(pair) if pairs.contains(&pair) => {}
                Some(pair) => pairs.push(pair),
                None => inner_predicates.push((*pred).clone()),
            }
        }
        let correlations = pairs.len();
        if correlations == 0 {
            continue;
        }
        let Some((mut pairs, key_len)) = resolve_table_id(db, &source.table_name)
            .and_then(|parent| resolve_row_identity(&parent, db))
            .and_then(|key| pairs_in_key_order(pairs, &key))
        else {
            // A single correlation off the key is how a membership row is read.
            if correlations > 1 {
                analysis.unkeyed_parent.get_or_insert(source.table_name);
            }
            continue;
        };
        let beyond_key = pairs.get(key_len..).unwrap_or_default();
        if beyond_key.is_empty() {
            // The policy states the join, so a declared key adds integrity rather than
            // meaning. It is still required wherever the subquery carries a rule of its own,
            // because then the shape competes with a membership lookup and the key is what
            // tells them apart. A bare correlation competes with nothing.
            if !inner_predicates.is_empty()
                && foreign_keys_stating_pairs(outer_table_meta, db, &pairs, &source.table_name)
                    .next()
                    .is_none()
            {
                continue;
            }
        } else if !foreign_keys_stating_pairs(outer_table_meta, db, &pairs, &source.table_name)
            .any(|fk| checks_every_bridged_row(fk, db, beyond_key))
        {
            // The bridge names the row by its key alone, so only a foreign key checking every
            // bridged row against the whole pair keeps the further equalities true.
            analysis.unbound_parent.get_or_insert(source.table_name);
            continue;
        }
        pairs.truncate(key_len);

        analysis.candidates.push(P5InheritanceCandidate {
            parent_table: source.table_name,
            parent_alias: source.alias,
            fk_columns: pairs.into_iter().map(|(outer, _)| outer).collect(),
            inner_predicates,
        });
    }

    Some(analysis)
}

/// The pairs naming `key` first, in key order, then the rest, beside how many name `key`,
/// or `None` when they do not cover `key` or a column fills two pairs.
fn pairs_in_key_order(
    mut pairs: Vec<(ColumnName, ColumnName)>,
    key: &[ColumnName],
) -> Option<(Vec<(ColumnName, ColumnName)>, usize)> {
    {
        let mut outers = BTreeSet::new();
        let mut parents = BTreeSet::new();
        for (outer, parent) in &pairs {
            if !outers.insert(outer.as_str()) || !parents.insert(parent.as_str()) {
                return None;
            }
        }
        if !key.iter().all(|column| parents.contains(column.as_str())) {
            return None;
        }
    }
    pairs.sort_by_key(|(_, parent)| {
        key.iter()
            .position(|column| column == parent)
            .unwrap_or(key.len())
    });
    Some((pairs, key.len()))
}

/// Whether `fk` checks every row whose key columns are set, so the columns of `beyond_key`
/// hold the parent's values wherever the bridge is written.
fn checks_every_bridged_row<DB: DatabaseLike>(
    fk: &DB::ForeignKey,
    db: &DB,
    beyond_key: &[(ColumnName, ColumnName)],
) -> bool {
    checks_every_row_setting(fk, db, |host| {
        !beyond_key
            .iter()
            .any(|(outer, _)| outer.as_str() == host.stored_column_name())
    })
}

pub(super) fn selection_references_current_user(
    select: &Select,
    registry: &FunctionRegistry,
) -> bool {
    let Some(selection) = select.selection.as_ref() else {
        return false;
    };
    let mut predicates = Vec::new();
    flatten_and_predicates(selection, &mut predicates);
    predicates.into_iter().any(|predicate| match predicate {
        Expr::BinaryOp { left, right, .. }
        | Expr::IsDistinctFrom(left, right)
        | Expr::IsNotDistinctFrom(left, right) => {
            is_current_user_expr(left, registry) || is_current_user_expr(right, registry)
        }
        _ => is_current_user_expr(predicate, registry),
    })
}
pub(super) fn table_factor_parts(tf: &TableFactor) -> Option<(String, Option<String>)> {
    if let TableFactor::Table { name, alias, .. } = tf {
        Some((
            name.to_string(),
            alias
                .as_ref()
                .map(|a| stored_ident_name(&a.name).into_owned()),
        ))
    } else {
        None
    }
}

#[derive(Debug, Clone)]
struct RelationSource {
    table_name: String,
    alias: Option<String>,
}

/// Visits join groups whose relation names remain visible in the enclosing query.
fn visit_visible_join_groups<'a>(select: &'a Select, visitor: &mut impl FnMut(&'a TableWithJoins)) {
    fn visit_group<'a>(group: &'a TableWithJoins, visitor: &mut impl FnMut(&'a TableWithJoins)) {
        visitor(group);
        for factor in
            core::iter::once(&group.relation).chain(group.joins.iter().map(|join| &join.relation))
        {
            if let TableFactor::NestedJoin {
                table_with_joins,
                alias: None,
            } = factor
            {
                visit_group(table_with_joins, visitor);
            }
        }
    }

    for group in &select.from {
        visit_group(group, visitor);
    }
}

fn relation_sources(select: &Select) -> Vec<RelationSource> {
    let mut sources = Vec::new();
    visit_visible_join_groups(select, &mut |from| {
        if let Some(source) = relation_source_from_table_factor(&from.relation) {
            sources.push(source);
        }
        for join in &from.joins {
            if let Some(source) = relation_source_from_table_factor(&join.relation) {
                sources.push(source);
            }
        }
    });

    sources
}

fn relation_source_from_table_factor(tf: &TableFactor) -> Option<RelationSource> {
    let (table_name, alias) = table_factor_parts(tf)?;
    Some(RelationSource { table_name, alias })
}

/// The name of the first function called in `FROM`, among the items [`relation_sources`]
/// reads.
fn called_source(select: &Select) -> Option<String> {
    select
        .from
        .iter()
        .flat_map(|from| {
            core::iter::once(&from.relation).chain(from.joins.iter().map(|join| &join.relation))
        })
        .find_map(|factor| match factor {
            TableFactor::Table {
                name,
                args: Some(_),
                ..
            } => Some(name.to_string()),
            _ => None,
        })
}

fn membership_sources_include_ambiguous_unresolvable_shape<DB: DatabaseLike>(
    select: &Select,
    db: &DB,
) -> bool {
    let mut relation_factor_count = 0usize;
    let mut has_non_plain_source = false;
    let mut has_unresolvable_source = false;

    visit_visible_join_groups(select, &mut |from| {
        if !matches!(from.relation, TableFactor::NestedJoin { alias: None, .. }) {
            relation_factor_count += 1;
        }
        match &from.relation {
            TableFactor::Table { name, .. } => {
                if lookup_table(db, &name.to_string()).is_none() {
                    has_unresolvable_source = true;
                }
            }
            TableFactor::NestedJoin { alias: None, .. } => {}
            _ => has_non_plain_source = true,
        }
        for join in &from.joins {
            if !matches!(join.relation, TableFactor::NestedJoin { alias: None, .. }) {
                relation_factor_count += 1;
            }
            match &join.relation {
                TableFactor::Table { name, .. } => {
                    if lookup_table(db, &name.to_string()).is_none() {
                        has_unresolvable_source = true;
                    }
                }
                TableFactor::NestedJoin { alias: None, .. } => {}
                _ => has_non_plain_source = true,
            }
        }
    });

    relation_factor_count > 1 && (has_non_plain_source || has_unresolvable_source)
}

struct MembershipMatches<'a> {
    matches: Vec<(String, MembershipColumns)>,
    uncorrelated: Option<(RelationSource, MembershipPredicateAnalyses<'a>)>,
    /// The one source's columns where they compare request values and link no guarded row.
    request_row: Option<(String, MembershipColumns)>,
}

fn membership_matches<'db, 'a, DB: DatabaseLike>(
    select: &'a Select,
    sources: &[RelationSource],
    db: &'db DB,
    registry: &FunctionRegistry,
    outer_table: &str,
    state: &ExpansionState<'_, 'db, DB>,
) -> MembershipMatches<'a> {
    let mut matches = Vec::new();
    let mut uncorrelated = None;
    let mut request_row = None;
    for source in sources {
        let Some(table) = lookup_table(db, &source.table_name) else {
            continue;
        };
        let col_names = stored_column_names(table, db);
        let predicates = analyze_membership_predicates(
            select,
            &source.table_name,
            source.alias.as_deref(),
            &col_names,
            registry,
        );

        let scope = MembershipScope {
            table: &source.table_name,
            alias: source.alias.as_deref(),
            columns: &col_names,
            guarded_table: outer_table,
        };
        if let Some(columns) = extract_membership_columns_with_analysis(
            select,
            &scope,
            Some(db),
            &predicates,
            registry,
            state,
        ) {
            if !columns.pairs.is_empty() {
                matches.push((source.table_name.clone(), columns));
            } else if sources.len() == 1 {
                request_row = Some((source.table_name.clone(), columns));
            }
        }
        if sources.len() == 1 {
            uncorrelated = Some((source.clone(), predicates));
        }
    }
    MembershipMatches {
        matches,
        uncorrelated,
        request_row,
    }
}

pub(super) fn join_on_expr(op: &JoinOperator) -> Option<&Expr> {
    use sqlparser::ast::JoinConstraint;
    use sqlparser::ast::JoinOperator::{
        CrossJoin, FullOuter, Inner, Join, Left, LeftOuter, Right, RightOuter,
    };
    let (Join(c) | Inner(c) | Left(c) | LeftOuter(c) | Right(c) | RightOuter(c) | FullOuter(c)
    | CrossJoin(c)) = op
    else {
        return None;
    };
    if let JoinConstraint::On(expr) = c {
        Some(expr)
    } else {
        None
    }
}

/// How a membership row names who it admits.
///
/// The two are not interchangeable: a column holding the caller is a subject a tuple can
/// name, while a column holding a grant the caller carries is not a person at all, so
/// reading one as the other would declare grant keys to be users.
#[derive(Clone, PartialEq)]
pub(super) enum MemberMatch {
    /// The column holds the caller's own identity.
    Caller,
    /// The column holds a value the caller's declared set has to contain.
    InCallerSet {
        /// The declared source, carrying the parameter the caller supplies.
        source: Box<DeclaredSource>,
        /// Separator the policy splits the setting on.
        separator: Option<String>,
    },
    /// The columns hold values the request carries, each compared with one of them.
    RequestValues {
        /// Each column compared with a value the request carries.
        compared: Vec<ComparedValue>,
        /// The sets declared helpers return that the row has to stay outside.
        outside: Vec<OutsideSet>,
        /// Conjuncts each an `OR` of residuals, met where one of its arms is, which only a
        /// row linked to no guarded row carries.
        alternatives: Vec<Vec<ResidualPredicate>>,
    },
}

/// The columns one membership subquery names, once the analysis has read every predicate.
struct MembershipColumns {
    /// The equalities linking the scanned table to the guarded table, as accumulated.
    /// [`resolve_membership_pairing`] is what orders them and refuses an unkeyed set.
    pairs: Vec<MembershipJoinPair>,
    /// Column of the scanned table naming who the row admits, the first one compared for
    /// a row keyed by request values.
    user_column: ColumnName,
    member_match: MemberMatch,
    extra_predicates: ResidualPredicates,
}

/// A qualified or bare column reference, as the subquery spells it.
type ColumnRef = (Option<String>, ColumnName);

enum MembershipEqAnalysis {
    NotRelevant,
    UserColumn(ColumnName, MemberMatch),
    /// A column of the scanned table equal to one value the request carries, other than
    /// the caller or another principal.
    RequestValue(ComparedValue),
    /// A correlation between a column of the scanned table and another reference, which
    /// reaches the guarded row directly or through the subquery's other equalities.
    FkCandidate {
        join_column: ColumnName,
        correlated: ColumnRef,
    },
    OuterCorrelation,
}

struct AnalyzedMembershipPredicate<'a> {
    predicate: &'a Expr,
    analysis: MembershipEqAnalysis,
}

struct MembershipPredicateAnalyses<'a> {
    selection: Vec<AnalyzedMembershipPredicate<'a>>,
    joins: Vec<AnalyzedMembershipPredicate<'a>>,
}

fn analyze_membership_predicates<'a>(
    select: &'a Select,
    join_table: &str,
    join_alias: Option<&str>,
    join_cols: &[String],
    registry: &FunctionRegistry,
) -> MembershipPredicateAnalyses<'a> {
    let mut selection = Vec::new();
    if let Some(predicate) = &select.selection {
        flatten_and_predicates(predicate, &mut selection);
    }
    let selection = selection
        .into_iter()
        .map(|predicate| AnalyzedMembershipPredicate {
            predicate,
            analysis: analyze_membership_eq_predicate(
                predicate, join_table, join_alias, join_cols, registry,
            ),
        })
        .collect();

    let mut joins = Vec::new();
    visit_visible_join_groups(select, &mut |group| {
        for join in &group.joins {
            if let Some(predicate) = join_on_expr(&join.join_operator) {
                flatten_and_predicates(predicate, &mut joins);
            }
        }
    });
    let joins = joins
        .into_iter()
        .map(|predicate| AnalyzedMembershipPredicate {
            predicate,
            analysis: analyze_membership_eq_predicate(
                predicate, join_table, join_alias, join_cols, registry,
            ),
        })
        .collect();

    MembershipPredicateAnalyses { selection, joins }
}

fn analyze_membership_eq_predicate(
    predicate: &Expr,
    join_table: &str,
    join_alias: Option<&str>,
    join_cols: &[String],
    registry: &FunctionRegistry,
) -> MembershipEqAnalysis {
    // The membership row holds a grant the caller may carry rather than the caller, in
    // either spelling of the set: `= ANY(string_to_array(...))` or `IN (SELECT unnest(...))`.
    let in_caller_set = match predicate {
        Expr::AnyOp {
            left,
            compare_op: BinaryOperator::Eq,
            right,
            ..
        } => Some((left, caller_set(right, registry))),
        Expr::In {
            expr,
            target: InTarget::Subquery(subquery),
            negated: false,
            global: false,
        } => Some((expr, caller_set_in_subquery(subquery, registry))),
        _ => None,
    };
    if let Some((tested, declared)) = in_caller_set {
        if let (Some((qualifier, column)), Some((source, separator))) =
            (extract_qualified_column(tested), declared)
        {
            if is_join_column_ref(
                qualifier.as_deref(),
                column.as_str(),
                join_table,
                join_alias,
                join_cols,
            ) {
                return MembershipEqAnalysis::UserColumn(
                    column,
                    MemberMatch::InCallerSet {
                        source: Box::new(source.clone()),
                        separator,
                    },
                );
            }
        }
        return MembershipEqAnalysis::NotRelevant;
    }

    let Expr::BinaryOp {
        left,
        op: BinaryOperator::Eq,
        right,
    } = predicate
    else {
        return MembershipEqAnalysis::NotRelevant;
    };

    let left_col = extract_qualified_column(left);
    let right_col = extract_qualified_column(right);

    if let Some((qual, col)) = left_col.clone() {
        if is_join_column_ref(
            qual.as_deref(),
            col.as_str(),
            join_table,
            join_alias,
            join_cols,
        ) && is_current_user_expr(right, registry)
        {
            return MembershipEqAnalysis::UserColumn(col, MemberMatch::Caller);
        }
    }
    if let Some((qual, col)) = right_col.clone() {
        if is_join_column_ref(
            qual.as_deref(),
            col.as_str(),
            join_table,
            join_alias,
            join_cols,
        ) && is_current_user_expr(left, registry)
        {
            return MembershipEqAnalysis::UserColumn(col, MemberMatch::Caller);
        }
    }
    for (column, value) in [(&left_col, right.as_ref()), (&right_col, left.as_ref())] {
        let Some((qualifier, column)) = column else {
            continue;
        };
        if !is_join_column_ref(
            qualifier.as_deref(),
            column.as_str(),
            join_table,
            join_alias,
            join_cols,
        ) {
            continue;
        }
        // A bare read of a value a request may leave unset reads `''` once a
        // transaction-local value has ended, which a request omitting the value never
        // matches in the model, so only the read `NULLIF` wraps compares it.
        if let Some((source, _)) =
            session::declared_scalar(value, registry).filter(|(source, _)| {
                source.is_scalar()
                    && (!source.may_be_unset() || session::nullif_read(value, registry).is_some())
            })
        {
            return MembershipEqAnalysis::RequestValue(ComparedValue {
                value_columns: vec![column.clone()],
                source: source.into_owned(),
            });
        }
    }

    let (Some((left_qual, left_name)), Some((right_qual, right_name))) = (left_col, right_col)
    else {
        return MembershipEqAnalysis::NotRelevant;
    };

    let left_is_join = is_join_column_ref(
        left_qual.as_deref(),
        left_name.as_str(),
        join_table,
        join_alias,
        join_cols,
    );
    let right_is_join = is_join_column_ref(
        right_qual.as_deref(),
        right_name.as_str(),
        join_table,
        join_alias,
        join_cols,
    );

    if left_is_join && !right_is_join {
        return MembershipEqAnalysis::FkCandidate {
            join_column: left_name,
            correlated: (right_qual, right_name),
        };
    }
    if right_is_join && !left_is_join {
        return MembershipEqAnalysis::FkCandidate {
            join_column: right_name,
            correlated: (left_qual, left_name),
        };
    }
    if !left_is_join && !right_is_join {
        return MembershipEqAnalysis::OuterCorrelation;
    }

    MembershipEqAnalysis::NotRelevant
}

/// The guarded table's column this reference names.
///
/// `None` means the value compared is some other scan's, so a bridge keyed on it would
/// grant rows the correlation never admitted. A bare name is the guarded row's, since a
/// column of the scanned table would have been read as the join side.
fn guarded_row_column(reference: ColumnRef, outer_table: &str) -> Option<ColumnName> {
    let (qualifier, column) = reference;
    match qualifier {
        Some(qualifier) if !qualifier_matches_table(&qualifier, outer_table, None) => None,
        _ => Some(column),
    }
}

/// The membership columns `select` reads with no schema to resolve them against.
#[cfg(test)]
pub(super) fn extract_membership_columns(
    select: &Select,
    scope: &MembershipScope<'_>,
    registry: &FunctionRegistry,
) -> Option<(Vec<MembershipJoinPair>, ColumnName, ResidualPredicates)> {
    let empty = crate::parser::sql_parser::parse_schema("").expect("an empty schema parses");
    let helper_sets = HelperSets::new(&empty, None);
    let predicates =
        analyze_membership_predicates(select, scope.table, scope.alias, scope.columns, registry);
    extract_membership_columns_with_analysis(
        select,
        scope,
        None,
        &predicates,
        registry,
        &ExpansionState::new(&helper_sets),
    )
    .map(|columns| (columns.pairs, columns.user_column, columns.extra_predicates))
}

fn extract_membership_columns_with_analysis<'db, DB: DatabaseLike>(
    select: &Select,
    scope: &MembershipScope<'_>,
    db: Option<&'db DB>,
    analyzed_predicates: &MembershipPredicateAnalyses<'_>,
    registry: &FunctionRegistry,
    state: &ExpansionState<'_, 'db, DB>,
) -> Option<MembershipColumns> {
    let MembershipScope {
        table: join_table,
        alias: join_alias,
        columns: join_cols,
        guarded_table: outer_table,
    } = *scope;
    let mut correlated: Vec<MembershipJoinPair> = Vec::new();
    let mut fk_col_is_explicit = false; // true only when found via an explicit `join_col = outer_col` predicate
    let mut user_col: Option<(ColumnName, MemberMatch)> = None;
    let mut extras: Vec<ResidualPredicate> = Vec::new();
    let unqualified_scope = db.map_or_else(Default::default, |db| {
        build_unqualified_membership_scope(select, db, join_table, join_cols)
    });
    let session_zoned_columns = db
        .and_then(|db| lookup_table(db, join_table).map(|table| session_zoned_columns(table, db)))
        .unwrap_or_default();

    // A row naming the caller keeps a comparison with a request value as a residual
    // filter, and only a row naming nobody is keyed by the values the request carries.
    let names_caller = analyzed_predicates
        .selection
        .iter()
        .chain(&analyzed_predicates.joins)
        .any(|analyzed| matches!(analyzed.analysis, MembershipEqAnalysis::UserColumn(..)));
    let mut request_values: Vec<ComparedValue> = Vec::new();
    let mut outside: Vec<OutsideSet> = Vec::new();
    let mut alternatives: Vec<Vec<ResidualPredicate>> = Vec::new();
    // JOIN predicates provide correlation but do not enter the generated filter.

    // Process WHERE predicates (with extras).
    for analyzed in &analyzed_predicates.selection {
        let pred = analyzed.predicate;
        match &analyzed.analysis {
            MembershipEqAnalysis::UserColumn(col, how) => {
                if !name_member(&mut user_col, col, how) {
                    return None;
                }
                continue;
            }
            MembershipEqAnalysis::RequestValue(compared) if !names_caller => {
                if !request_values.contains(compared) {
                    request_values.push(compared.clone());
                }
                continue;
            }
            MembershipEqAnalysis::RequestValue(_) | MembershipEqAnalysis::NotRelevant => {}
            MembershipEqAnalysis::FkCandidate {
                join_column,
                correlated: reference,
            } => {
                let pair = MembershipJoinPair {
                    join_column: join_column.clone(),
                    outer_column: guarded_row_column(reference.clone(), outer_table)?,
                };
                if !correlated.contains(&pair) {
                    correlated.push(pair);
                }
                fk_col_is_explicit = true;
                continue;
            }
            MembershipEqAnalysis::OuterCorrelation => {
                // Neither side is the membership row's, so PostgreSQL filters
                // through the guarded row per hit. The tuple query reads only
                // the membership table and cannot carry that filter.
                return None;
            }
        }

        // Scope validation: reject predicates that reference columns from
        // tables other than the join table.  Such predicates require a JOIN
        // that the generated single-table tuple query cannot provide, so
        // they would produce semantically invalid SQL.
        if predicate_references_other_table(pred, join_table, join_alias) {
            return None;
        }
        if predicate_has_ambiguous_unqualified_column(pred, &unqualified_scope) {
            return None;
        }
        // Qualifiers are stripped on the AST, which keeps quoted and dollar-quoted forms intact.
        let mut normalized_pred = pred.clone();
        strip_qualifier_from_expr(&mut normalized_pred, join_table, join_alias);
        // The loader answers a residual once for every request, while a declared helper's set
        // is read for each one, so a row naming nobody stays outside it through a tuple.
        if let Some(db) = db.filter(|_| !names_caller) {
            if let Some(excluded) =
                exclusion::outside_helper_set(&normalized_pred, db, registry, join_table, state)
            {
                outside.push(excluded.ok()?);
                continue;
            }
        }
        let residual = residual_admitted(
            &mut normalized_pred,
            db,
            registry,
            scope,
            state,
            &session_zoned_columns,
        );
        match residual {
            Some(residual) => extras.push(residual),
            // A row naming nobody keeps each arm of an `OR` as rows of their own.
            None if !names_caller => alternatives.push(
                lookup::split(&normalized_pred, BinaryOperator::Or)
                    .into_iter()
                    .map(|arm| {
                        residual_admitted(
                            &mut arm.clone(),
                            db,
                            registry,
                            scope,
                            state,
                            &session_zoned_columns,
                        )
                    })
                    .collect::<Option<Vec<_>>>()
                    .filter(|arms| arms.len() > 1)?,
            ),
            None => return None,
        }
    }

    // Also scan JOIN ON conditions for explicit FK correlation.
    // These are NOT added to extras because the generated tuple query does not include a JOIN.
    for analyzed in &analyzed_predicates.joins {
        if fk_col_is_explicit {
            break;
        }
        match &analyzed.analysis {
            MembershipEqAnalysis::UserColumn(col, how) => {
                if !name_member(&mut user_col, col, how) {
                    return None;
                }
            }
            MembershipEqAnalysis::FkCandidate {
                join_column,
                correlated: reference,
            } => {
                let pair = MembershipJoinPair {
                    join_column: join_column.clone(),
                    outer_column: guarded_row_column(reference.clone(), outer_table)?,
                };
                if !correlated.contains(&pair) {
                    correlated.push(pair);
                }
                fk_col_is_explicit = true;
            }
            MembershipEqAnalysis::RequestValue(_)
            | MembershipEqAnalysis::OuterCorrelation
            | MembershipEqAnalysis::NotRelevant => {}
        }
    }

    // The tuple query reads no JOIN, so a request value compared there would be dropped
    // from a row naming nobody.
    if !names_caller
        && analyzed_predicates
            .joins
            .iter()
            .any(|analyzed| matches!(analyzed.analysis, MembershipEqAnalysis::RequestValue(_)))
    {
        return None;
    }
    // A principal compared alone is a subject a tuple names, which a row naming nobody
    // does not model, so the value the request carries for it keys the row only beside
    // another such value.
    if let [only] = request_values.as_slice() {
        if only.source.principal_kind().is_some() {
            return None;
        }
    }
    let first_compared = request_values
        .first()
        .and_then(|compared| compared.value_columns.first())
        .cloned();
    // Each arm of an alternative is a gate of its own, which only a test stated once for
    // every guarded row carries.
    if !alternatives.is_empty() && !correlated.is_empty() {
        return None;
    }
    let (user_column, member_match) = match (user_col, first_compared) {
        (Some(member), None) => member,
        (None, Some(first)) => (
            first,
            MemberMatch::RequestValues {
                compared: request_values,
                outside,
                alternatives,
            },
        ),
        _ => return None,
    };
    // A row linked to no guarded row holds for every row alike, which only a row naming
    // nobody states as a test of the request.
    if correlated.is_empty() && !matches!(member_match, MemberMatch::RequestValues { .. }) {
        return None;
    }

    let extra_predicates = ResidualPredicates::new(extras);

    Some(MembershipColumns {
        pairs: correlated,
        user_column,
        member_match,
        extra_predicates,
    })
}

/// The conjunct's residual, or `None` when it reads relations no proof covers, or reads
/// none and is decided by neither a request value nor the membership row.
fn residual_admitted<'db, DB: DatabaseLike>(
    expr: &mut Expr,
    db: Option<&'db DB>,
    registry: &FunctionRegistry,
    scope: &MembershipScope<'_>,
    state: &ExpansionState<'_, 'db, DB>,
    zoned: &[String],
) -> Option<ResidualPredicate> {
    // The loader answers once, as itself, so what the row cannot decide must read alike for everybody.
    let relations = residual_relations(expr, db, registry, scope, state)?;
    let sql = match db {
        Some(database) => {
            let table = lookup_table(database, scope.table)?;
            canonical_expression(expr, table, database).ok()?
        }
        None => expr.to_string(),
    };
    let residual = residual_predicate_reading(expr, zoned, relations, sql);
    let admit = !residual.relations.is_empty()
        || residual.request.is_some()
        || conjunct_reads_only_the_row(expr, scope.columns, zoned);
    admit.then_some(residual)
}

/// Record the column naming the member, or report that a different one already does.
///
/// A membership carries one member column. The same comparison written twice is one
/// condition, while a second column or a second way of matching the same column is a
/// condition the row would lose, leaving the grant resting on half the policy.
fn name_member(
    member: &mut Option<(ColumnName, MemberMatch)>,
    column: &ColumnName,
    how: &MemberMatch,
) -> bool {
    let (named, matched) = member.get_or_insert_with(|| (column.clone(), how.clone()));
    named == column && matched == how
}
fn is_join_column_ref(
    qualifier: Option<&str>,
    column: &str,
    join_table: &str,
    join_alias: Option<&str>,
    join_cols: &[String],
) -> bool {
    is_scan_column_ref(qualifier, column, join_table, join_alias, join_cols, None)
}

/// Drop `join_table` or `join_alias` qualifiers, leaving bare identifiers that a
/// single-table query can host. Rewrites the AST, not the text, so quoted and
/// dollar-quoted forms survive.
pub(super) fn strip_qualifier_from_expr(
    expr: &mut Expr,
    join_table: &str,
    join_alias: Option<&str>,
) {
    strip_qualifier(expr, join_table, join_alias, false);
}

/// As [`strip_qualifier_from_expr`], but also rewriting references inside nested
/// subqueries.
///
/// Used when the qualifier names a table from an enclosing scope, so a nested
/// reference to it means the same table. A nested query that rebinds the same
/// alias to a different table would be rewritten too, which no realistic policy
/// does.
pub(super) fn strip_qualifier_from_expr_deep(
    expr: &mut Expr,
    join_table: &str,
    join_alias: Option<&str>,
) {
    strip_qualifier(expr, join_table, join_alias, true);
}

fn strip_qualifier(
    expr: &mut Expr,
    join_table: &str,
    join_alias: Option<&str>,
    descend_into_subqueries: bool,
) {
    let mut v = TopLevelOnlyMut::new(descend_into_subqueries, |expr: &mut Expr| {
        if let Expr::CompoundIdentifier(parts) = &*expr {
            if let [.., qualifier, last] = parts.as_slice() {
                if qualifier_matches_table(
                    stored_ident_name(qualifier).as_ref(),
                    join_table,
                    join_alias,
                ) {
                    *expr = Expr::Identifier(last.clone());
                }
            }
        }
        ControlFlow::Continue(())
    });
    let _ = crate::visit::walk_mut(expr, &mut v);
}

pub(super) fn predicate_references_other_table(
    expr: &Expr,
    join_table: &str,
    join_alias: Option<&str>,
) -> bool {
    let mut v = TopLevelOnly::top_level(|expr: &Expr| {
        if let Expr::CompoundIdentifier(parts) = expr {
            if let [.., qualifier, _] = parts.as_slice() {
                if !qualifier_matches_table(
                    stored_ident_name(qualifier).as_ref(),
                    join_table,
                    join_alias,
                ) {
                    return ControlFlow::Break(());
                }
            }
        }
        ControlFlow::Continue(())
    });
    crate::visit::walk(expr, &mut v).is_break()
}

#[derive(Debug, Default)]
struct UnqualifiedMembershipScope {
    enforce: bool,
    unknown_other_source: bool,
    join_columns: BTreeSet<String>,
    other_columns: BTreeSet<String>,
}

fn build_unqualified_membership_scope<DB: DatabaseLike>(
    select: &Select,
    db: &DB,
    join_table: &str,
    join_cols: &[String],
) -> UnqualifiedMembershipScope {
    let sources = relation_sources(select);
    if sources.len() <= 1 {
        return UnqualifiedMembershipScope::default();
    }

    let join_table_stored = stored_relation_name(join_table);
    let join_columns = join_cols.iter().map(ToString::to_string).collect();

    let mut scope = UnqualifiedMembershipScope {
        enforce: true,
        unknown_other_source: false,
        join_columns,
        other_columns: BTreeSet::new(),
    };

    for source in sources {
        if stored_relation_name(&source.table_name) == join_table_stored {
            continue;
        }

        let Some(table) = lookup_table(db, &source.table_name) else {
            scope.unknown_other_source = true;
            continue;
        };

        // An unreadable column list is as blind as an unresolvable table, and this scope
        // only ever adds a refusal, so both take the same flag.
        let Ok(columns) = table.columns(db) else {
            scope.unknown_other_source = true;
            continue;
        };
        for col in columns {
            scope
                .other_columns
                .insert(col.stored_column_name().into_owned());
        }
    }

    scope
}

fn predicate_has_ambiguous_unqualified_column(
    expr: &Expr,
    scope: &UnqualifiedMembershipScope,
) -> bool {
    if !scope.enforce {
        return false;
    }
    let mut v = TopLevelOnly::top_level(|expr: &Expr| {
        if let Expr::Identifier(ident) = expr {
            let col = stored_ident_name(ident).into_owned();
            let in_join = scope.join_columns.contains(&col);
            let in_other = scope.other_columns.contains(&col);
            if !in_join || in_other || scope.unknown_other_source {
                return ControlFlow::Break(());
            }
        }
        ControlFlow::Continue(())
    });
    crate::visit::walk(expr, &mut v).is_break()
}

/// Whether a column qualifier names this scan.
///
/// Every argument is a stored identifier, which is what makes plain equality
/// `PostgreSQL`'s own rule: an unquoted spelling folded on the way in, a quoted one kept
/// its case, and `"M"` therefore never answers for `m`. An alias replaces the table's own
/// name for its scope, so a qualifier spelling the hidden name refers to an enclosing
/// scope's table.
pub(super) fn qualifier_matches_table(
    qualifier: &str,
    table_name: &str,
    alias: Option<&str>,
) -> bool {
    match alias {
        Some(alias) => qualifier == alias,
        None => qualifier == stored_relation_name(table_name),
    }
}

/// Whether two written table spellings denote one table, `None` when the schema does not
/// say.
///
/// Each caller decides what an unprovable answer means, because the safe direction
/// differs: a self scan must refuse when it cannot be ruled out, and a foreign source
/// must refuse when it cannot be ruled in.
fn written_tables_are_same<DB: DatabaseLike>(db: &DB, left: &str, right: &str) -> Option<bool> {
    let left = resolve_table_id(db, left)?;
    let right = resolve_table_id(db, right)?;
    Some(left == right)
}

fn combine_predicates_with_and(predicates: Vec<Expr>) -> Option<Expr> {
    let mut iter = predicates.into_iter();
    let first = iter.next()?;
    Some(iter.fold(first, |acc, next| Expr::BinaryOp {
        left: Box::new(acc),
        op: BinaryOperator::And,
        right: Box::new(next),
    }))
}

pub(super) fn extract_parent_join_columns(
    predicate: &Expr,
    outer_table: &str,
    outer_cols: &[String],
    parent_table: &str,
    parent_alias: Option<&str>,
    parent_cols: &[String],
) -> Option<(ColumnName, ColumnName)> {
    let Expr::BinaryOp {
        left,
        op: BinaryOperator::Eq,
        right,
    } = predicate
    else {
        return None;
    };

    let left_col = extract_qualified_column(left)?;
    let right_col = extract_qualified_column(right)?;

    let left_is_parent = is_parent_column_ref(
        left_col.0.as_deref(),
        left_col.1.as_str(),
        parent_table,
        parent_alias,
        parent_cols,
        outer_cols,
    );
    let right_is_parent = is_parent_column_ref(
        right_col.0.as_deref(),
        right_col.1.as_str(),
        parent_table,
        parent_alias,
        parent_cols,
        outer_cols,
    );

    let left_is_outer = is_outer_column_ref(
        left_col.0.as_deref(),
        left_col.1.as_str(),
        outer_table,
        outer_cols,
        parent_cols,
    );
    let right_is_outer = is_outer_column_ref(
        right_col.0.as_deref(),
        right_col.1.as_str(),
        outer_table,
        outer_cols,
        parent_cols,
    );

    if left_is_parent && right_is_outer {
        return Some((right_col.1, left_col.1));
    }
    if right_is_parent && left_is_outer {
        return Some((left_col.1, right_col.1));
    }

    None
}

fn is_parent_column_ref(
    qualifier: Option<&str>,
    column: &str,
    parent_table: &str,
    parent_alias: Option<&str>,
    parent_cols: &[String],
    outer_cols: &[String],
) -> bool {
    is_scan_column_ref(
        qualifier,
        column,
        parent_table,
        parent_alias,
        parent_cols,
        Some(outer_cols),
    )
}

fn is_outer_column_ref(
    qualifier: Option<&str>,
    column: &str,
    outer_table: &str,
    outer_cols: &[String],
    parent_cols: &[String],
) -> bool {
    is_scan_column_ref(
        qualifier,
        column,
        outer_table,
        None,
        outer_cols,
        Some(parent_cols),
    )
}

/// Whether the reference names a column of `table` the scan reads, a bare name binding
/// only while no sibling scan names it.
fn is_scan_column_ref(
    qualifier: Option<&str>,
    column: &str,
    table: &str,
    alias: Option<&str>,
    scan_cols: &[String],
    sibling_cols: Option<&[String]>,
) -> bool {
    if !scan_cols.iter().any(|c| c == column) {
        return false;
    }

    match qualifier {
        Some(q) => qualifier_matches_table(q, table, alias),
        None => sibling_cols.is_none_or(|sibling| !sibling.iter().any(|c| c == column)),
    }
}

/// Whether `column` of `parent` is a declared foreign key to `table`.`target`.
///
/// One check for both halves a rewrite through a join needs: a matching row always
/// exists, and there is at most one of it, since a foreign key can only target a
/// column the referenced table constrains as unique.
fn fk_targets_column<DB: DatabaseLike>(
    parent: &DB::Table,
    db: &DB,
    column: &str,
    table: &str,
    target: &str,
) -> bool {
    has_fk_pointing_to(parent, db, column, table, Some(target))
}

/// Each declared foreign key of `outer_table` into `parent_table_name` running from
/// exactly the outer columns of `pairs`, each to the parent column it pairs with.
fn foreign_keys_stating_pairs<'db, DB: DatabaseLike>(
    outer_table: &'db DB::Table,
    db: &'db DB,
    pairs: &'db [(ColumnName, ColumnName)],
    parent_table_name: &'db str,
) -> impl Iterator<Item = &'db DB::ForeignKey> + 'db {
    outer_table
        .foreign_keys(db)
        .into_iter()
        .flatten()
        .filter(move |fk| {
            let into_parent = fk.referenced_table(db).is_ok_and(|referenced| {
                qualifier_matches_table(
                    referenced.stored_table_name().as_ref(),
                    parent_table_name,
                    None,
                )
            });
            into_parent
                && fk
                    .host_columns(db)
                    .ok()
                    .zip(fk.referenced_columns(db).ok())
                    .is_some_and(|(hosts, targets)| {
                        let stated: Vec<_> = hosts.zip(targets).collect();
                        stated.len() == pairs.len()
                            && pairs.iter().all(|(outer, parent)| {
                                stated.iter().any(|(host, target)| {
                                    host.stored_column_name() == outer.as_str()
                                        && target.stored_column_name() == parent.as_str()
                                })
                            })
                    })
        })
}

/// Whether `column` of `table` hosts a declared foreign key into `referenced_table`,
/// naming `referenced_column` when given.
fn has_fk_pointing_to<DB: DatabaseLike>(
    table: &DB::Table,
    db: &DB,
    column: &str,
    referenced_table: &str,
    referenced_column: Option<&str>,
) -> bool {
    table
        .foreign_keys(db)
        .into_iter()
        .flatten()
        .filter(|fk| {
            fk.host_column(db)
                .ok()
                .flatten()
                .is_some_and(|host| host.stored_column_name() == column)
        })
        .any(|fk| {
            let table_matches = fk.referenced_table(db).is_ok_and(|referenced| {
                qualifier_matches_table(
                    referenced.stored_table_name().as_ref(),
                    referenced_table,
                    None,
                )
            });
            let column_matches = referenced_column.is_none_or(|target| {
                fk.referenced_column(db).is_ok_and(|referenced| {
                    referenced.is_some_and(|column| column.stored_column_name() == target)
                })
            });
            table_matches && column_matches
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use sqlparser::dialect::PostgreSqlDialect;
    use sqlparser::parser::Parser;

    /// `sql` after [`unshadow_scope`] renames the source hiding `team_members`, or `None`.
    fn unshadowed(sql: &str) -> Option<String> {
        let mut select = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(sql)
            .unwrap()
            .parse_select()
            .unwrap();
        unshadow_scope(&mut select, "team_members").map(|()| select.to_string())
    }

    #[test]
    fn the_hiding_source_is_renamed_with_every_reference_to_it() {
        assert_eq!(
            unshadowed("SELECT team_id FROM team_members WHERE team_members.member_id = 'a'")
                .as_deref(),
            Some(
                "SELECT team_id FROM team_members AS rls2fga_unshadowed \
                 WHERE rls2fga_unshadowed.member_id = 'a'"
            )
        );
    }

    #[test]
    fn references_to_other_sources_keep_their_meaning() {
        let sql = "SELECT team_id FROM teams WHERE users.id = 'a'";
        assert_eq!(unshadowed(sql).as_deref(), Some(sql));
        assert_eq!(
            unshadowed(
                "SELECT team_id FROM team_members WHERE users.id = 'a' AND public.users.id = 'a'"
            )
            .as_deref(),
            Some(
                "SELECT team_id FROM team_members AS rls2fga_unshadowed \
                 WHERE users.id = 'a' AND public.users.id = 'a'"
            )
        );
    }

    #[test]
    fn unaliased_join_groups_leave_unshadowed_references_alone() {
        for sql in [
            "SELECT teams.id FROM (teams JOIN users ON teams.id = users.id)",
            "SELECT teams.id FROM ((teams JOIN users ON teams.id = users.id))",
            "SELECT teams.id FROM teams JOIN (users JOIN roles ON users.id = roles.id) ON teams.id = users.id",
        ] {
            assert_eq!(unshadowed(sql).as_deref(), Some(sql));
        }
    }

    #[test]
    fn grouped_shadowing_and_hidden_sources_are_refused() {
        for sql in [
            "SELECT teams.id FROM (teams JOIN team_members ON teams.id = team_members.team_id)",
            "SELECT teams.id FROM teams JOIN (users JOIN team_members ON users.id = team_members.member_id) ON teams.id = users.id",
            "SELECT hidden.id FROM (teams JOIN users ON teams.id = users.id) AS hidden",
            "SELECT teams.id FROM teams JOIN (users JOIN roles ON users.id = roles.id) AS team_members ON teams.id = team_members.id",
        ] {
            assert_eq!(unshadowed(sql), None, "{sql}");
        }
    }

    /// Each spelling holds a reference the rename would point somewhere else, or a source
    /// the rename cannot alias.
    #[test]
    fn a_rename_that_could_move_a_reference_is_refused() {
        for sql in [
            "SELECT team_id FROM team_members WHERE public.team_members.member_id = 'a'",
            "SELECT team_id FROM team_members WHERE rls2fga_unshadowed.member_id = 'a'",
            "SELECT team_id FROM team_members WHERE team_id IN (SELECT id FROM teams)",
            "SELECT x FROM unnest(ARRAY['a']) AS x",
        ] {
            assert_eq!(unshadowed(sql), None, "{sql}");
        }
    }
}
