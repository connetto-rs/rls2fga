//! The casts a catalog answers around the date, time and enum literals of a policy clause.
//!
//! `PostgreSQL` reads a literal compared with a column as the column's type when it creates
//! the policy, and stores it as that value cast to that type. Comparing the column with the
//! uncast value reads it as the same type again, so the clause means what it did.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use alloc::collections::BTreeSet;
use core::ops::ControlFlow;

use sql_traits::utils::scalar_family::ScalarFamily;
use sqlparser::ast::{
    helpers::attached_token::AttachedToken, BinaryOperator, DataType, Expr, GroupByExpr, Ident,
    InTarget, ObjectName, Query, Select, SelectFlavor, SetExpr, TableFactor, TableWithJoins,
    TimezoneInfo, TypedString, Value, ValueWithSpan, Visit, VisitMut, Visitor, VisitorMut,
};

use crate::parser::expr::peel_noting_casts;
use crate::parser::sql_parser::{
    ColumnDefinition, ColumnLike, DataTypeLike, DatabaseLike, EnumerationKind, ExpressionContext,
    IdentifierCase, OperandType, TableLike,
};

/// The most fractional digits of a second `PostgreSQL` keeps.
const MAX_PRECISION: u64 = 6;

/// The date or timestamp type a comparison reads its operands as.
///
/// An operator takes its operands without a type modifier, so a column declared
/// `timestamp(0)` compares as `timestamp`, and a literal compared with it keeps its digits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Temporal {
    Date,
    Timestamp { zone: bool },
}

impl Temporal {
    /// The type a cast reads its literal as, `None` when a precision rounds the literal.
    fn of_cast(data_type: &DataType) -> Option<Self> {
        match data_type {
            DataType::Date => Some(Self::Date),
            DataType::Timestamp(precision, zone)
                if precision.is_none_or(|digits| digits >= MAX_PRECISION) =>
            {
                Some(Self::Timestamp {
                    zone: matches!(zone, TimezoneInfo::WithTimeZone | TimezoneInfo::Tz),
                })
            }
            _ => None,
        }
    }

    fn of_column<DB: DatabaseLike>(column: &DB::Column, db: &DB) -> Option<Self> {
        match column.data_type(db).scalar_family(db)? {
            ScalarFamily::Date => Some(Self::Date),
            ScalarFamily::Timestamp => Some(Self::Timestamp { zone: false }),
            ScalarFamily::TimestampTz => Some(Self::Timestamp { zone: true }),
            _ => None,
        }
    }
}

/// `clause` on `table` with every quoted literal cast to the type of the column it is
/// compared with read uncast, as `PostgreSQL` reads it against that column.
///
/// A cast to another type or zone is kept, since `PostgreSQL` converts across those when
/// the query runs, and so is one whose precision rounds the literal.
pub(crate) fn without_column_type_casts<DB: DatabaseLike>(
    clause: &Expr,
    table: &DB::Table,
    db: &DB,
) -> Expr {
    if !holds_typed_literal(clause) {
        return clause.clone();
    }
    let mut query = wrapping_query::<DB>(clause.clone(), table);
    // A scope the catalog cannot build proves no column's type, so every cast stays.
    let marked = ExpressionContext::new(&query, db, IdentifierCase::AsWritten).map_or_else(
        |_| BTreeSet::new(),
        |context| {
            let mut finder = Finder {
                context: &context,
                marked: BTreeSet::new(),
            };
            let walk = Visit::visit(&query, &mut finder);
            debug_assert!(walk.is_continue(), "the search never breaks");
            finder.marked
        },
    );
    if marked.is_empty() {
        return clause.clone();
    }
    let walk = VisitMut::visit(&mut query, &mut Uncast { marked: &marked });
    debug_assert!(walk.is_continue(), "the rewrite never breaks");
    let mut rewritten = Expr::Value(Value::Null.with_empty_span());
    let walk = VisitMut::visit(
        &mut query,
        &mut Restore {
            target: &mut rewritten,
        },
    );
    debug_assert!(
        walk.is_break(),
        "the clause is the wrapper query's first expression"
    );
    rewritten
}

/// The type a quoted literal is written as, under one cast or as `type 'text'`, and the
/// literal.
fn typed_literal(expr: &Expr) -> Option<(&DataType, &ValueWithSpan)> {
    let quoted = |value: &ValueWithSpan| matches!(value.value, Value::SingleQuotedString(_));
    let mut casts = 0_usize;
    let mut outermost = None;
    let peeled = peel_noting_casts(expr, |data_type| {
        casts += 1;
        outermost.get_or_insert(data_type);
    });
    match (peeled, casts) {
        (Expr::Value(value), 1) if quoted(value) => Some((outermost?, value)),
        (
            Expr::TypedString(TypedString {
                data_type,
                value,
                uses_odbc_syntax: false,
            }),
            0,
        ) if quoted(value) => Some((data_type, value)),
        _ => None,
    }
}

/// Whether a cast `PostgreSQL` may read as a column's type, a date, a timestamp or a type
/// the catalog declares, is written around a literal of `clause`.
fn holds_typed_literal(clause: &Expr) -> bool {
    struct Holds;
    impl Visitor for Holds {
        type Break = ();

        fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<Self::Break> {
            let column_typed = typed_literal(expr).is_some_and(|(data_type, _)| {
                Temporal::of_cast(data_type).is_some() || matches!(data_type, DataType::Custom(..))
            });
            if column_typed {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        }
    }
    Visit::visit(clause, &mut Holds).is_break()
}

/// `SELECT FROM table WHERE clause`, the query whose scopes resolve the clause's columns.
fn wrapping_query<DB: DatabaseLike>(clause: Expr, table: &DB::Table) -> Query {
    let ident = |value: &str, quoted: bool| Ident {
        value: value.to_string(),
        quote_style: quoted.then_some('"'),
        span: sqlparser::tokenizer::Span::empty(),
    };
    let mut name = Vec::with_capacity(2);
    if let Some(schema) = table.table_schema() {
        name.push(ident(schema, table.table_schema_is_quoted()));
    }
    name.push(ident(table.table_name(), table.table_name_is_quoted()));
    let from = TableWithJoins {
        relation: TableFactor::Table {
            name: ObjectName::from(name),
            alias: None,
            args: None,
            with_hints: Vec::new(),
            version: None,
            with_ordinality: false,
            partitions: Vec::new(),
            json_path: None,
            sample: None,
            index_directives: Vec::new(),
            inheritance: None,
        },
        joins: Vec::new(),
    };
    let select = Select {
        select_token: AttachedToken::empty(),
        optimizer_hints: Vec::new(),
        distinct: None,
        select_modifiers: None,
        top: None,
        top_before_distinct: false,
        projection: Vec::new(),
        exclude: None,
        into: None,
        from: vec![from],
        lateral_views: Vec::new(),
        prewhere: None,
        selection: Some(clause),
        connect_by: Vec::new(),
        group_by: GroupByExpr::Expressions(Vec::new(), Vec::new()),
        cluster_by: Vec::new(),
        distribute_by: Vec::new(),
        sort_by: Vec::new(),
        having: None,
        named_window: Vec::new(),
        qualify: None,
        window_before_qualify: false,
        value_table_mode: None,
        flavor: SelectFlavor::Standard,
    };
    Query {
        with: None,
        body: Box::new(SetExpr::Select(Box::new(select))),
        order_by: None,
        limit_clause: None,
        fetch: None,
        locks: Vec::new(),
        for_clause: None,
        settings: None,
        format_clause: None,
        pipe_operators: Vec::new(),
    }
}

/// Finds the literals cast to the type of the column they are compared with.
struct Finder<'c, 'q, 'db, DB: DatabaseLike> {
    context: &'c ExpressionContext<'q, 'db, DB>,
    marked: BTreeSet<*const Expr>,
}

impl<DB: DatabaseLike> Finder<'_, '_, '_, DB> {
    fn mark_against<'e>(&mut self, column: &Expr, literals: impl IntoIterator<Item = &'e Expr>) {
        let reference = match column {
            Expr::Nested(inner) => inner.as_ref(),
            other => other,
        };
        // Only a stored column proves its type, so one a derived table computes keeps
        // every cast it is compared with.
        let Ok(Some((
            ColumnDefinition::Base {
                column: stored,
                database,
                ..
            },
            _,
        ))) = self.context.reference(reference)
        else {
            return;
        };
        let temporal = Temporal::of_column(stored, database);
        let enumerated = stored
            .data_type(database)
            .enumeration(database)
            .is_some_and(|enumeration| enumeration.kind() == EnumerationKind::Enum);
        for literal in literals {
            let Some((data_type, _)) = typed_literal(literal) else {
                continue;
            };
            let column_typed = match temporal {
                Some(temporal) => Temporal::of_cast(data_type) == Some(temporal),
                None => enumerated && self.same_type(reference, literal),
            };
            if column_typed {
                self.marked.insert(core::ptr::from_ref(literal));
            }
        }
    }

    /// Whether `literal` is cast to the very type `column` holds, which an enum's labels
    /// read as alike whether a cast names it or the comparison takes it from the column.
    fn same_type(&self, column: &Expr, literal: &Expr) -> bool {
        match (self.context.type_of(column), self.context.type_of(literal)) {
            (
                Ok(OperandType::Known {
                    type_name: held,
                    typmod: None,
                }),
                Ok(OperandType::Known {
                    type_name: cast,
                    typmod: None,
                }),
            ) => held == cast,
            _ => false,
        }
    }
}

impl<DB: DatabaseLike> Visitor for Finder<'_, '_, '_, DB> {
    type Break = ();

    fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<Self::Break> {
        match expr {
            Expr::BinaryOp {
                left,
                op:
                    BinaryOperator::Eq
                    | BinaryOperator::NotEq
                    | BinaryOperator::Lt
                    | BinaryOperator::LtEq
                    | BinaryOperator::Gt
                    | BinaryOperator::GtEq,
                right,
            }
            | Expr::IsDistinctFrom(left, right)
            | Expr::IsNotDistinctFrom(left, right) => {
                self.mark_against(left, [right.as_ref()]);
                self.mark_against(right, [left.as_ref()]);
            }
            Expr::Between {
                expr: subject,
                low,
                high,
                ..
            } => self.mark_against(subject, [low.as_ref(), high.as_ref()]),
            Expr::In {
                expr: subject,
                target: InTarget::List(list),
                ..
            } => self.mark_against(subject, list),
            _ => {}
        }
        ControlFlow::Continue(())
    }
}

/// Replaces each marked typed literal with the literal it types.
struct Uncast<'m> {
    marked: &'m BTreeSet<*const Expr>,
}

impl VisitorMut for Uncast<'_> {
    type Break = ();

    fn pre_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<Self::Break> {
        if self.marked.contains(&core::ptr::from_ref(&*expr)) {
            if let Some((_, literal)) = typed_literal(expr) {
                *expr = Expr::Value(literal.clone());
            }
        }
        ControlFlow::Continue(())
    }
}

/// Swaps `target` with the first expression a walk meets, which in the wrapper query is
/// its clause, and stops.
struct Restore<'t> {
    target: &'t mut Expr,
}

impl VisitorMut for Restore<'_> {
    type Break = ();

    fn pre_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<Self::Break> {
        core::mem::swap(self.target, expr);
        ControlFlow::Break(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::sql_parser::{parse_schema, PolicyLike, TargetName};

    /// Only a stored column proves a cast, so one compared with a derived table's computed
    /// output stays while the one beside it, compared with a stored column, goes.
    #[test]
    fn only_a_stored_column_proves_its_cast() {
        let db = parse_schema(
            "CREATE TABLE docs (id INT PRIMARY KEY, day_on DATE);
             CREATE TABLE members (doc_id INT, joined_on DATE);
             CREATE POLICY p ON docs USING (EXISTS (
               SELECT 1 FROM (SELECT doc_id, joined_on + 1 AS joined_on FROM members) AS m
               WHERE m.doc_id = docs.id AND m.joined_on > '2026-01-01'::date
                 AND docs.day_on > '2026-01-01'::date));",
        )
        .expect("the schema parses");
        let policy = db.policies().next().expect("the schema declares p");
        let clause = policy
            .using_expression(&db)
            .expect("the literals read")
            .expect("p stores a USING clause");
        let table = db
            .resolve_target_table(TargetName::new("docs", false), IdentifierCase::AsWritten)
            .expect("docs resolves")
            .expect("docs exists");
        let rewritten = without_column_type_casts(clause, table, &db).to_string();
        assert!(
            rewritten.contains("m.joined_on > '2026-01-01'::DATE")
                && rewritten.contains("docs.day_on > '2026-01-01'")
                && !rewritten.contains("docs.day_on > '2026-01-01'::DATE"),
            "{rewritten}"
        );
    }

    /// The clause names a relation in three parts, which the two-part catalog
    /// cannot hold, so its scope fails to build and the cast beside a stored
    /// column of the type it names stays.
    #[test]
    fn a_cast_stays_when_the_scope_cannot_be_built() {
        let db = parse_schema(
            "CREATE TABLE docs (id INT PRIMARY KEY, day_on DATE);
             CREATE POLICY p ON docs USING (day_on > '2026-01-01'::date
               AND EXISTS (SELECT 1 FROM other.public.docs));",
        )
        .expect("the schema parses");
        let policy = db.policies().next().expect("the schema declares p");
        let clause = policy
            .using_expression(&db)
            .expect("the literals read")
            .expect("p stores a USING clause");
        let table = db
            .resolve_target_table(TargetName::new("docs", false), IdentifierCase::AsWritten)
            .expect("docs resolves")
            .expect("docs exists");
        let rewritten = without_column_type_casts(clause, table, &db).to_string();
        assert!(
            rewritten.contains("day_on > '2026-01-01'::DATE"),
            "{rewritten}"
        );
    }
}
