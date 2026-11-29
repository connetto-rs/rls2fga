//! The casts a catalog answers around the date, time and enum literals of a policy clause,
//! and around the literals it passes to functions.
//!
//! `PostgreSQL` reads a literal compared with a column as the column's type when it creates
//! the policy, and stores it as that value cast to that type. Comparing the column with the
//! uncast value reads it as the same type again, so the clause means what it did. A literal
//! passed to a function is read and stored as the type of its parameter alike.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use alloc::collections::BTreeMap;
use core::ops::ControlFlow;

use sql_traits::errors::LookupError;
use sql_traits::utils::scalar_family::ScalarFamily;
use sqlparser::ast::{
    helpers::attached_token::AttachedToken, ArgMode, BinaryOperator, DataType, Expr, Function,
    FunctionArg, FunctionArgExpr, FunctionArguments, GroupByExpr, Ident, InTarget, ObjectName,
    Query, Select, SelectFlavor, SetExpr, TableFactor, TableWithJoins, TimezoneInfo, TypedString,
    Value, ValueWithSpan, Visit, VisitMut, Visitor, VisitorMut,
};

use crate::parser::expr::peel_noting_casts;
use crate::parser::sql_parser::{
    CallApplication, CallResolution, ColumnDefinition, ColumnLike, DataTypeLike, DatabaseLike,
    EnumerationKind, ExpressionContext, FunctionLike, IdentifierCase, OperandType, TableLike,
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
/// compared with read uncast, as `PostgreSQL` reads it against that column, and every
/// quoted literal or `NULL` cast to the type of the parameter it passes read uncast, as
/// `PostgreSQL` reads it passed to that function.
///
/// A cast to another type or zone is kept, since `PostgreSQL` converts across those when
/// the query runs, and so is one whose precision rounds the literal.
pub(crate) fn without_implied_casts<DB: DatabaseLike>(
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
        |_| BTreeMap::new(),
        |context| {
            let mut finder = Finder {
                context: &context,
                db,
                marked: BTreeMap::new(),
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

/// The type a literal is written as, under one cast or as `type 'text'`, and the literal.
fn typed_literal(expr: &Expr) -> Option<(&DataType, &ValueWithSpan)> {
    let mut casts = 0_usize;
    let mut outermost = None;
    let peeled = peel_noting_casts(expr, |data_type| {
        casts += 1;
        outermost.get_or_insert(data_type);
    });
    match (peeled, casts) {
        (Expr::Value(value), 1) => Some((outermost?, value)),
        (
            Expr::TypedString(TypedString {
                data_type,
                value,
                uses_odbc_syntax: false,
            }),
            0,
        ) => Some((data_type, value)),
        _ => None,
    }
}

/// The type a quoted literal is written as, and the literal.
fn typed_quoted_literal(expr: &Expr) -> Option<(&DataType, &ValueWithSpan)> {
    typed_literal(expr).filter(|(_, value)| matches!(value.value, Value::SingleQuotedString(_)))
}

/// The quoted literal or `NULL` a call passes as `argument` under a cast.
fn typed_argument(argument: &Expr) -> Option<&ValueWithSpan> {
    typed_literal(argument)
        .map(|(_, value)| value)
        .filter(|value| matches!(value.value, Value::SingleQuotedString(_) | Value::Null))
}

/// The expressions a call passes, by position or by name.
fn passed_expressions(arguments: &[FunctionArg]) -> impl Iterator<Item = &Expr> {
    arguments.iter().filter_map(|argument| match argument {
        FunctionArg::Unnamed(FunctionArgExpr::Expr(passed))
        | FunctionArg::Named {
            arg: FunctionArgExpr::Expr(passed),
            ..
        }
        | FunctionArg::ExprNamed {
            arg: FunctionArgExpr::Expr(passed),
            ..
        } => Some(passed),
        _ => None,
    })
}

/// Whether `clause` writes a cast `PostgreSQL` may read as a column's type, a date, a
/// timestamp or a type the catalog declares, around a quoted literal, or any cast around a
/// literal a call passes, which may be its parameter's type.
fn holds_typed_literal(clause: &Expr) -> bool {
    struct Holds;
    impl Visitor for Holds {
        type Break = ();

        fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<Self::Break> {
            let column_typed = typed_quoted_literal(expr).is_some_and(|(data_type, _)| {
                Temporal::of_cast(data_type).is_some() || matches!(data_type, DataType::Custom(..))
            });
            let parameter_typed = match expr {
                Expr::Function(Function {
                    args: FunctionArguments::List(list),
                    ..
                }) => passed_expressions(&list.args).any(|passed| typed_argument(passed).is_some()),
                _ => false,
            };
            if column_typed || parameter_typed {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        }

        fn pre_visit_table_factor(&mut self, factor: &TableFactor) -> ControlFlow<Self::Break> {
            let passed = match factor {
                TableFactor::Table {
                    args: Some(arguments),
                    ..
                } => arguments.args.as_slice(),
                TableFactor::Function { args, .. } => args.as_slice(),
                _ => return ControlFlow::Continue(()),
            };
            if passed_expressions(passed).any(|passed| typed_argument(passed).is_some()) {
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

/// Finds the literals cast to the type of the column they are compared with or of the
/// parameter they pass.
struct Finder<'c, 'q, 'db, DB: DatabaseLike> {
    context: &'c ExpressionContext<'q, 'db, DB>,
    db: &'db DB,
    /// Each literal typed as its column's or its parameter's type, by the literal it types.
    marked: BTreeMap<*const Expr, ValueWithSpan>,
}

impl<'db, DB: DatabaseLike> Finder<'_, '_, 'db, DB> {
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
            let Some((data_type, value)) = typed_quoted_literal(literal) else {
                continue;
            };
            let column_typed = match temporal {
                Some(temporal) => Temporal::of_cast(data_type) == Some(temporal),
                None => enumerated && self.same_type(reference, literal),
            };
            if column_typed {
                self.marked
                    .insert(core::ptr::from_ref(literal), value.clone());
            }
        }
    }

    /// Whether `literal` is cast to the very type `column` holds, which an enum's labels
    /// read as alike whether a cast names it or the comparison takes it from the column.
    fn same_type(&self, column: &Expr, literal: &Expr) -> bool {
        matches!(self.context.type_of(column), Ok(held @ OperandType::Known { .. })
            if self.context.type_of(literal).is_ok_and(|cast| cast == held))
    }

    /// Marks each literal `call` passes cast to the very type its parameter declares, which
    /// `PostgreSQL` reads alike uncast.
    ///
    /// Only a call of the one function of its name proves it, since an uncast literal may
    /// select another of that name. A cast to a domain, one carrying a modifier, and one
    /// passed to a polymorphic or `VARIADIC` parameter stay.
    fn mark_arguments(&mut self, call: Result<Option<CallApplication<'_, 'db, DB>>, LookupError>) {
        let Ok(Some(call)) = call else {
            return;
        };
        let CallResolution::Selected(selected) = call.resolution() else {
            return;
        };
        let function = selected.function();
        if selected.variadic().is_some() || !self.only_of_its_name(function) {
            return;
        }
        let parameters: Vec<_> = function
            .argument_modes()
            .zip(function.argument_types(self.db))
            .filter(|(mode, _)| *mode != ArgMode::Out)
            .map(|(_, declared)| declared)
            .collect();
        for (argument, passed) in call.arguments().iter().zip(selected.arguments()) {
            let Some(value) = typed_argument(argument) else {
                continue;
            };
            let target = passed.evidence().target();
            let parameter_typed = !passed.evidence().is_polymorphic_binding()
                && parameters
                    .get(passed.parameter())
                    .is_some_and(|declared| declared.domain(self.db).is_none())
                && matches!(self.context.type_of(argument),
                    Ok(OperandType::Known { type_name, typmod: None }) if type_name == *target);
            if parameter_typed {
                self.marked
                    .insert(core::ptr::from_ref(*argument), value.clone());
            }
        }
    }

    /// Whether `function` is the only function the database declares under its name, in
    /// any schema and of any arity.
    fn only_of_its_name(&self, function: &DB::Function) -> bool {
        let name = function.target_name();
        let mut named = self.db.functions().filter(|declared| {
            declared
                .target_name()
                .name()
                .eq_ignore_ascii_case(name.name())
        });
        matches!((named.next(), named.next()), (Some(only), None) if core::ptr::eq(only, function))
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
            Expr::Function(_) => {
                let call = self.context.call(expr);
                self.mark_arguments(call);
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_table_factor(&mut self, factor: &TableFactor) -> ControlFlow<Self::Break> {
        let call = self.context.relation_call(factor);
        self.mark_arguments(call);
        ControlFlow::Continue(())
    }
}

/// Replaces each marked typed literal with the literal it types.
struct Uncast<'m> {
    marked: &'m BTreeMap<*const Expr, ValueWithSpan>,
}

impl VisitorMut for Uncast<'_> {
    type Break = ();

    fn pre_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<Self::Break> {
        if let Some(literal) = self.marked.get(&core::ptr::from_ref(&*expr)) {
            *expr = Expr::Value(literal.clone());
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
        let rewritten = without_implied_casts(clause, table, &db).to_string();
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
        let rewritten = without_implied_casts(clause, table, &db).to_string();
        assert!(
            rewritten.contains("day_on > '2026-01-01'::DATE"),
            "{rewritten}"
        );
    }

    /// The `USING` clause of the one policy `schema` declares, on `docs`, without the casts
    /// its literals imply.
    fn rewritten_using(schema: &str) -> String {
        let db = parse_schema(schema).expect("the schema parses");
        let policy = db.policies().next().expect("the schema declares a policy");
        let clause = policy
            .using_expression(&db)
            .expect("the literals read")
            .expect("the policy stores a USING clause");
        let table = db
            .resolve_target_table(TargetName::new("docs", false), IdentifierCase::AsWritten)
            .expect("docs resolves")
            .expect("docs exists");
        without_implied_casts(clause, table, &db).to_string()
    }

    /// A call written as a `LATERAL` item passes its arguments as any other call does, so
    /// `NULL` cast to its parameter's type reads uncast there too.
    #[test]
    fn a_lateral_call_reads_its_parameter_typed_null_uncast() {
        let rewritten = rewritten_using(
            "CREATE TYPE doc_role AS ENUM ('read', 'write');
             CREATE TABLE docs (id TEXT PRIMARY KEY);
             CREATE FUNCTION docs_with(min_role doc_role) RETURNS SETOF TEXT
             LANGUAGE sql STABLE AS $$ SELECT NULL::text $$;
             CREATE POLICY p ON docs USING (
               id IN (SELECT d FROM LATERAL docs_with(NULL::doc_role) AS d));",
        );
        assert!(rewritten.contains("docs_with(NULL)"), "{rewritten}");
    }

    /// A call into a schema the catalog does not hold reaches no declared parameter, so
    /// the cast on its argument stays.
    #[test]
    fn an_unresolved_call_keeps_its_argument_casts() {
        let rewritten = rewritten_using(
            "CREATE TABLE docs (id TEXT PRIMARY KEY);
             CREATE POLICY p ON docs USING (id = auth.label_of('write'::text));",
        );
        assert!(rewritten.contains("'write'::TEXT"), "{rewritten}");
    }
}
