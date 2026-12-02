//! The casts a catalog answers around the date, time and enum literals of a policy clause,
//! and around the literals it passes to functions.
//!
//! `PostgreSQL` reads a literal compared with a column as the column's type when it creates
//! the policy, and stores it as that value cast to that type. Comparing the column with the
//! uncast value reads it as the same type again, so the clause means what it did. A literal
//! passed to a function is read and stored as the type of its parameter alike.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use alloc::collections::{BTreeMap, BTreeSet};
use core::ops::ControlFlow;

use sql_traits::errors::LookupError;
use sql_traits::prelude::{ExpressionScope, SemanticProofs};
use sql_traits::utils::scalar_family::ScalarFamily;
use sql_values::postgres::{BuiltinType, ConstExpr, PgValue, ShowType};
use sqlparser::ast::{
    helpers::attached_token::AttachedToken, ArgMode, BinaryOperator, CastKind, DataType, Expr,
    Function, FunctionArg, FunctionArgExpr, FunctionArguments, GroupByExpr, Ident, InTarget,
    ObjectName, Query, Select, SelectFlavor, SelectItem, SetExpr, TableFactor, TableWithJoins,
    TimezoneInfo, TypedString, Value, ValueWithSpan, Visitor, VisitorMut,
};
use sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
use sqlparser_canonicalize::SemanticContext;
use sqlparser_expr_eval::{
    coerce, evaluate, evaluate_with_facts, Coercion, CoercionStep, Context, Evaluation,
    EvaluationSettings, Guarantees, MembershipCoercions, MembershipElement, OperatorCoercions,
    PatternCoercions, QuantifiedCoercions, QuantifiedElements, RangeCoercions, Type, Volatility,
};

use crate::classifier::recognizers::unparenthesize;
use crate::parser::deparsed::{deparsed_spellings, expanded_row_comparisons, listed_memberships};
use crate::parser::expr::peel_noting_casts;
use crate::parser::sql_parser::{
    CallApplication, CallResolution, ColumnDefinition, ColumnLike, DataTypeLike, DatabaseLike,
    EnumerationKind, ExpressionContext, FunctionLike, IdentifierCase, OperandType, QueryOutput,
    TableLike,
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
/// the query runs, and so is one whose precision rounds the literal. The clause is spelled
/// as [`deparsed_spellings`] spells it.
pub(crate) fn without_implied_casts<DB: DatabaseLike>(
    clause: &Expr,
    table: &DB::Table,
    db: &DB,
) -> Expr {
    let mut clause = clause.clone();
    expanded_row_comparisons(&mut clause);
    let mut clause = with_typed_operands(clause, table, db);
    listed_memberships(&mut clause);
    if holds_typed_literal(&clause) {
        clause = without_typed_literals(clause, table, db);
    }
    if names_columns_as_deparsed(&clause) {
        clause = deparsed_column_references(clause, table, db);
    }
    deparsed_spellings(&mut clause);
    clause
}

/// `clause` with every literal [`Finder`] marks read uncast.
fn without_typed_literals<DB: DatabaseLike>(clause: Expr, table: &DB::Table, db: &DB) -> Expr {
    let mut query = wrapping_query::<DB>(clause, table);
    // A scope the catalog cannot build proves no column's type, so every cast stays.
    let marked = ExpressionContext::new(&query, db, IdentifierCase::AsWritten).map_or_else(
        |_| BTreeMap::new(),
        |context| {
            let mut finder = Finder {
                context: &context,
                db,
                marked: BTreeMap::new(),
            };
            let walk = crate::visit::walk(&query, &mut finder);
            debug_assert!(walk.is_continue(), "the search never breaks");
            finder.marked
        },
    );
    if !marked.is_empty() {
        let walk = crate::visit::walk_mut(&mut query, &mut Uncast { marked: &marked });
        debug_assert!(walk.is_continue(), "the rewrite never breaks");
    }
    wrapped_clause(query)
}

/// The clause [`wrapping_query`] wrapped `query` around.
fn wrapped_clause(mut query: Query) -> Expr {
    let mut rewritten = Expr::Value(Value::Null.with_empty_span());
    let walk = crate::visit::walk_mut(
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

/// `clause` on `table` with its column references spelled as `PostgreSQL` deparses them,
/// bare outside its subqueries, where the table is the one relation, and qualified by the
/// name of the relation each reaches inside them, a `*` there listing those references.
fn deparsed_column_references<DB: DatabaseLike>(clause: Expr, table: &DB::Table, db: &DB) -> Expr {
    let mut query = wrapping_query::<DB>(clause, table);
    let respelled = ExpressionContext::new(&query, db, IdentifierCase::AsWritten).map_or_else(
        |_| Respelled::default(),
        |context| {
            let mut references = References {
                context: &context,
                db,
                table: crate::parser::names::table_identity(table),
                depth: 0,
                respelled: Respelled::default(),
            };
            let walk = crate::visit::walk(&query, &mut references);
            debug_assert!(walk.is_continue(), "the search never breaks");
            references.respelled
        },
    );
    if !respelled.references.is_empty() || !respelled.projections.is_empty() {
        let mut respelled = respelled;
        let walk = crate::visit::walk_mut(&mut query, &mut respelled);
        debug_assert!(walk.is_continue(), "the rewrite never breaks");
    }
    wrapped_clause(query)
}

/// Whether `clause` holds a qualified name or a subquery.
fn names_columns_as_deparsed(clause: &Expr) -> bool {
    struct Names;
    impl Visitor for Names {
        type Break = ();

        fn pre_visit_query(&mut self, _: &Query) -> ControlFlow<Self::Break> {
            ControlFlow::Break(())
        }

        fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<Self::Break> {
            if matches!(expr, Expr::CompoundIdentifier(_)) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        }
    }
    crate::visit::walk(clause, &mut Names).is_break()
}

/// The spellings [`References`] found, each column reference under its address and each
/// select list holding a `*` under the address of its `SELECT`.
#[derive(Default)]
struct Respelled {
    references: BTreeMap<*const Expr, Expr>,
    projections: BTreeMap<*const Select, Vec<SelectItem>>,
}

impl VisitorMut for Respelled {
    type Break = ();

    fn pre_visit_query(&mut self, query: &mut Query) -> ControlFlow<Self::Break> {
        let mut pending = vec![query.body.as_mut()];
        while let Some(set) = pending.pop() {
            match set {
                SetExpr::Select(select) => {
                    if let Some(projection) = self
                        .projections
                        .remove(&core::ptr::from_ref(select.as_ref()))
                    {
                        select.projection = projection;
                    }
                }
                SetExpr::SetOperation { left, right, .. } => {
                    pending.push(left.as_mut());
                    pending.push(right.as_mut());
                }
                _ => {}
            }
        }
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, expression: &mut Expr) -> ControlFlow<Self::Break> {
        if let Some(replacement) = self.references.remove(&core::ptr::from_ref(&*expression)) {
            *expression = replacement;
        }
        ControlFlow::Continue(())
    }
}

/// Finds the column references of the wrapper query's clause and the `*` of its
/// subqueries, and records each as `PostgreSQL` deparses it.
struct References<'c, 'q, 'db, DB: DatabaseLike> {
    context: &'c ExpressionContext<'q, 'db, DB>,
    db: &'db DB,
    table: crate::types::TableId,
    depth: usize,
    respelled: Respelled,
}

impl<DB: DatabaseLike> References<'_, '_, '_, DB> {
    /// `reference` bare, where it names a column of the wrapper query's table through the
    /// table outside the subqueries.
    fn bare(&self, reference: &Expr) -> Option<Expr> {
        let Expr::CompoundIdentifier(parts) = reference else {
            return None;
        };
        let (column, relation) = parts.split_last()?;
        let names_the_table = !relation.is_empty()
            && crate::parser::names::resolve_table_id(
                self.db,
                &ObjectName::from(relation.to_vec()).to_string(),
            )
            .is_some_and(|named| named == self.table)
            && matches!(
                self.context.reference(reference),
                Ok(Some((ColumnDefinition::Base { .. }, _)))
            );
        names_the_table.then(|| Expr::Identifier(column.clone()))
    }

    /// `reference` qualified by the name of the relation it reaches, inside a subquery.
    fn qualified(&self, reference: &Expr) -> Option<Expr> {
        if !matches!(reference, Expr::Identifier(_) | Expr::CompoundIdentifier(_)) {
            return None;
        }
        let (_, binding) = self.context.reference(reference).ok()??;
        let spelled = qualified_reference(binding.relation(), binding.exposed()?);
        (spelled != *reference).then_some(spelled)
    }

    /// The select list of `select` with each `*` listing the references it expands to, or
    /// `None` where it holds none or one expands to columns the catalog cannot list.
    fn expanded_projection(&self, select: &Select) -> Option<Vec<SelectItem>> {
        if !select.projection.iter().any(is_wildcard) {
            return None;
        }
        let outputs = self.context.select_output_types(select).ok()??;
        let mut projection = Vec::with_capacity(outputs.len());
        for (index, item) in select.projection.iter().enumerate() {
            if !is_wildcard(item) {
                projection.push(item.clone());
                continue;
            }
            for (output, _) in &outputs {
                match output {
                    QueryOutput::Column {
                        item: listed,
                        wildcard,
                        ..
                    } if *listed == index => {
                        let binding = (*wildcard)?;
                        projection.push(SelectItem::UnnamedExpr(qualified_reference(
                            binding.relation(),
                            binding.exposed()?,
                        )));
                    }
                    QueryOutput::Column { .. } => {}
                    QueryOutput::Unexpanded { .. } => return None,
                }
            }
        }
        Some(projection)
    }
}

fn is_wildcard(item: &SelectItem) -> bool {
    matches!(
        item,
        SelectItem::Wildcard(_) | SelectItem::QualifiedWildcard(..)
    )
}

/// The reference to the column `exposed` through `relation`, bare where no relation names
/// it.
fn qualified_reference(relation: Option<(&str, bool)>, (column, quoted): (&str, bool)) -> Expr {
    let ident = |name: &str, quoted: bool| {
        if quoted {
            Ident::with_quote('"', name)
        } else {
            Ident::new(name)
        }
    };
    match relation {
        Some((relation, relation_quoted)) => Expr::CompoundIdentifier(vec![
            ident(relation, relation_quoted),
            ident(column, quoted),
        ]),
        None => Expr::Identifier(ident(column, quoted)),
    }
}

impl<DB: DatabaseLike> Visitor for References<'_, '_, '_, DB> {
    type Break = ();

    fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<Self::Break> {
        self.depth += 1;
        if self.depth > 1 {
            let mut pending = vec![query.body.as_ref()];
            while let Some(set) = pending.pop() {
                match set {
                    SetExpr::Select(select) => {
                        if let Some(projection) = self.expanded_projection(select) {
                            self.respelled
                                .projections
                                .insert(core::ptr::from_ref(select.as_ref()), projection);
                        }
                    }
                    SetExpr::SetOperation { left, right, .. } => {
                        pending.push(left);
                        pending.push(right);
                    }
                    _ => {}
                }
            }
        }
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _: &Query) -> ControlFlow<Self::Break> {
        self.depth -= 1;
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<Self::Break> {
        let spelled = match self.depth {
            1 => self.bare(expr),
            _ => self.qualified(expr),
        };
        if let Some(spelled) = spelled {
            self.respelled
                .references
                .insert(core::ptr::from_ref(expr), spelled);
        }
        ControlFlow::Continue(())
    }
}

fn constant_expression<Handle: Clone + Ord + core::fmt::Debug>(
    value: &Evaluation<Handle>,
) -> Option<Expr> {
    let Type::Builtin(target) = value.ty()? else {
        return None;
    };
    builtin_literal(constant_output(value)?.as_deref(), *target)
}

/// The constant a written literal cast evaluates to, spelled as `PostgreSQL` stores it. A
/// domain's constant is the literal of its base type under a cast to the domain, and an
/// enumeration's is its label under a cast to the enumeration. Another catalog type's
/// output is not proved, so its cast is kept as written.
fn stored_constant<C: SemanticContext>(context: &C, value: &Evaluation<C::Type>) -> Option<Expr> {
    let target = value.ty()?;
    let Type::Catalog(_) = target else {
        return constant_expression(value);
    };
    let output = constant_output(value)?;
    let cast = |literal: Expr, data_type: &Type<C::Type>| {
        Some(Expr::Cast {
            kind: CastKind::DoubleColon,
            expr: Box::new(literal),
            data_type: context.type_spelling(data_type).ok()??.into_owned(),
            format: None,
        })
    };
    let label = |enumeration: &Type<C::Type>| {
        let Type::Catalog(handle) = enumeration else {
            return None;
        };
        context.enum_labels(handle)?;
        let label = Expr::value(output.as_deref().map_or(Value::Null, |label| {
            Value::SingleQuotedString(label.to_string())
        }));
        cast(label, enumeration)
    };
    match target.base(context) {
        alloc::borrow::Cow::Borrowed(enumeration) => label(enumeration),
        alloc::borrow::Cow::Owned(Type::Builtin(base)) => {
            cast(builtin_literal(output.as_deref(), base)?, target)
        }
        alloc::borrow::Cow::Owned(base) => cast(label(&base)?, target),
    }
}

/// The text output of the constant `value` holds, `Some(None)` for a null, `None` when
/// `value` may raise or holds no known constant.
#[expect(
    clippy::option_option,
    reason = "an unproved constant, a proved null and a proved output are three readings"
)]
fn constant_output<Handle: Clone + Ord + core::fmt::Debug>(
    value: &Evaluation<Handle>,
) -> Option<Option<alloc::borrow::Cow<'_, str>>> {
    if value.may_raise() {
        return None;
    }
    match value.constant() {
        Some(PgValue::Text(value)) => Some(Some(alloc::borrow::Cow::Borrowed(value.as_str()))),
        Some(PgValue::Boolean(value)) => Some(Some(alloc::borrow::Cow::Borrowed(if *value {
            "t"
        } else {
            "f"
        }))),
        Some(value) => Some(Some(alloc::borrow::Cow::Owned(value.to_string()))),
        None if value.is_always_null() => Some(None),
        None => None,
    }
}

/// The literal of `output` read as the built-in `target`, as `PostgreSQL` deparses it.
fn builtin_literal(output: Option<&str>, target: BuiltinType) -> Option<Expr> {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(&ConstExpr::new(output, target, ShowType::IfNeeded).to_string())
        .ok()?
        .parse_expr()
        .ok()
}

fn converted_operand<C: SemanticContext>(
    context: &mut C,
    operand: &Expr,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
    replacements: &BTreeMap<*const Expr, Expr>,
) -> Expr {
    let Some(conversion) = conversion else {
        return materialized(operand, replacements);
    };
    if conversion.steps.is_empty() {
        return materialized(operand, replacements);
    }
    if let Expr::Collate { expr, collation } = operand {
        return Expr::Collate {
            expr: Box::new(converted_operand(
                context,
                expr,
                Some(conversion),
                replacements,
            )),
            collation: collation.clone(),
        };
    }
    if sqlparser_expr_eval::coercion_volatility(context, conversion)
        .is_ok_and(|volatility| volatility == Volatility::Immutable)
    {
        if let Ok(value) = evaluate(
            operand,
            &PostgreSqlDialect {},
            &sqlparser_expr_eval::PostgreSqlOptions::default(),
            context,
            &Guarantees::new(),
        ) {
            if let Ok(converted) = coerce(context, value, conversion) {
                if let Some(constant) = constant_expression(&converted) {
                    return constant;
                }
            }
        }
    }
    match context.type_spelling(&conversion.target) {
        Ok(Some(target)) => Expr::Cast {
            kind: CastKind::DoubleColon,
            expr: Box::new(materialized(operand, replacements)),
            data_type: target.into_owned(),
            format: None,
        },
        _ => materialized(operand, replacements),
    }
}

/// One comparison per field of a row compared with a subquery, `None` for an unproved field.
type RowComparisons<C> = [Option<
    OperatorCoercions<<C as Context>::Operator, <C as Context>::Cast, <C as Context>::Type>,
>];

/// The row constructor `operand` compared with a subquery as `PostgreSQL` stores it under
/// `fields`, one comparison per field. Each field converts as its comparison converts it, and
/// the row is spelled `(a, b)` without `ROW`, a one-field row as its field alone.
///
/// `None` when a field is unproved or `fields` does not fit the fields of a row constructor.
fn converted_row<C: SemanticContext>(
    context: &mut C,
    operand: &Expr,
    fields: &RowComparisons<C>,
    replacements: &BTreeMap<*const Expr, Expr>,
) -> Option<Expr> {
    let written = row_fields(operand)?;
    if written.len() != fields.len() {
        return None;
    }
    let converted = written
        .into_iter()
        .zip(fields)
        .map(|(field, comparison)| {
            comparison.as_ref().map(|comparison| {
                converted_operand(context, field, comparison.left.as_ref(), replacements)
            })
        })
        .collect::<Option<Vec<Expr>>>()?;
    Some(spelled_row(converted))
}

/// The row of `fields` as `PostgreSQL` writes it, `(a, b)` without `ROW`, and a one-field row
/// as its field alone.
fn spelled_row(mut fields: Vec<Expr>) -> Expr {
    if fields.len() == 1 {
        fields.remove(0)
    } else {
        Expr::Tuple(fields)
    }
}

/// The fields of the row constructor `operand`, `(a, b)` or `ROW(a, b)`, under any
/// parentheses.
fn row_fields(operand: &Expr) -> Option<Vec<&Expr>> {
    match unparenthesize(operand) {
        Expr::Tuple(fields) => Some(fields.iter().collect()),
        Expr::Function(Function {
            args: FunctionArguments::List(list),
            ..
        }) => list
            .args
            .iter()
            .map(|argument| match argument {
                FunctionArg::Unnamed(FunctionArgExpr::Expr(field)) => Some(field),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}

fn converted_array<C: SemanticContext>(
    context: &mut C,
    operand: &Expr,
    elements: &QuantifiedElements<C::Cast, C::Type>,
    array: Option<&Coercion<C::Cast, C::Type>>,
    replacements: &BTreeMap<*const Expr, Expr>,
) -> Option<Expr> {
    let operand = unparenthesize(operand);
    let (constructor, conversions) = match elements {
        QuantifiedElements::Whole => {
            return Some(converted_operand(context, operand, array, replacements));
        }
        QuantifiedElements::Constructor(conversions) => (operand, conversions),
        QuantifiedElements::PushedCast(conversions) => {
            let Expr::Cast { expr, .. } = operand else {
                return None;
            };
            (unparenthesize(expr), conversions)
        }
    };
    let Expr::Array(constructor) = constructor else {
        return None;
    };
    if conversions.len() != constructor.elem.len() {
        return None;
    }
    let array_expression = Expr::Array(sqlparser::ast::Array {
        elem: constructor
            .elem
            .iter()
            .zip(conversions)
            .map(|(element, conversion)| {
                converted_operand(context, element, conversion.as_ref(), replacements)
            })
            .collect(),
        named: constructor.named,
    });
    Some(converted_operand(
        context,
        &array_expression,
        array,
        &BTreeMap::new(),
    ))
}

/// `subject IN (list)` as `PostgreSQL` stores it under `coercions`: `= ANY` over the array
/// of the elements it collects, then one `=` per element it compares on its own, joined by
/// `OR`, and `NOT IN` as `<> ALL` and `<>` joined by `AND`.
///
/// `None` when the proof does not resolve every element, or resolves the list as written.
fn resolved_membership<C: SemanticContext>(
    context: &mut C,
    subject: &Expr,
    list: &[Expr],
    negated: bool,
    coercions: &MembershipCoercions<C::Operator, C::Cast, C::Type>,
    replacements: &BTreeMap<*const Expr, Expr>,
) -> Option<Expr> {
    if coercions.elements.len() != list.len() {
        return None;
    }
    let (comparison, joiner) = if negated {
        (BinaryOperator::NotEq, BinaryOperator::And)
    } else {
        (BinaryOperator::Eq, BinaryOperator::Or)
    };
    let mut array = Vec::new();
    let mut compared = Vec::new();
    let mut converts = false;
    for (element, resolution) in list.iter().zip(&coercions.elements) {
        match resolution {
            MembershipElement::Array(conversion) => {
                converts |= conversion.is_some();
                array.push(converted_operand(
                    context,
                    element,
                    conversion.as_ref(),
                    replacements,
                ));
            }
            MembershipElement::Comparison(operands) => {
                converts = true;
                compared.push(Expr::Nested(Box::new(Expr::BinaryOp {
                    left: Box::new(converted_operand(
                        context,
                        subject,
                        operands.left.as_ref(),
                        replacements,
                    )),
                    op: comparison.clone(),
                    right: Box::new(converted_operand(
                        context,
                        element,
                        operands.right.as_ref(),
                        replacements,
                    )),
                })));
            }
        }
    }
    let quantified = match (&coercions.array, array.is_empty()) {
        (Some(resolution), false) => {
            converts |= resolution.comparison.left.is_some() || resolution.array.is_some();
            let left = Box::new(converted_operand(
                context,
                subject,
                resolution.comparison.left.as_ref(),
                replacements,
            ));
            let mut right = Expr::Array(sqlparser::ast::Array {
                elem: array,
                named: true,
            });
            right = converted_operand(context, &right, resolution.array.as_ref(), &BTreeMap::new());
            let right = Box::new(right);
            Some(if negated {
                Expr::AllOp {
                    left,
                    compare_op: comparison.clone(),
                    right,
                }
            } else {
                Expr::AnyOp {
                    left,
                    compare_op: comparison.clone(),
                    right,
                    is_some: false,
                }
            })
        }
        (None, true) => None,
        _ => return None,
    };
    if !converts {
        return None;
    }
    let parts = usize::from(quantified.is_some()) + compared.len();
    let resolved = quantified
        .into_iter()
        .chain(compared)
        .reduce(|joined, next| Expr::BinaryOp {
            left: Box::new(joined),
            op: joiner.clone(),
            right: Box::new(next),
        })?;
    Some(match resolved {
        Expr::Nested(single) if parts == 1 => *single,
        single if parts == 1 => single,
        combined => Expr::Nested(Box::new(combined)),
    })
}

/// Replaces each expression with the one recorded under its address.
struct Replace(BTreeMap<*const Expr, Expr>);

impl VisitorMut for Replace {
    type Break = ();

    fn post_visit_expr(&mut self, expression: &mut Expr) -> ControlFlow<Self::Break> {
        if let Some(replacement) = self.0.remove(&core::ptr::from_ref(&*expression)) {
            *expression = replacement;
        }
        ControlFlow::Continue(())
    }
}

/// `expression` with every written cast of a literal replaced by the constant the catalog
/// proves `PostgreSQL` stores for it, so `'A0EE...'::uuid` reads as its lower-case output
/// and `INTERVAL '90 minutes'` as `'01:30:00'::interval`. Each cast is read on its own, as
/// the facts of the whole clause leave out the casts inside its subqueries.
fn folded_literal_casts<DB: DatabaseLike>(
    mut expression: Expr,
    table: &DB::Table,
    database: &DB,
) -> Expr {
    let mut replacements = BTreeMap::new();
    // A type outside `pg_catalog` is spelled as the deparse reads it on the search path.
    let path: Vec<(&str, bool)> = database.search_path().collect();
    if let Ok(mut proofs) = SemanticProofs::for_expression_deparsed_on_path(
        &expression,
        &ExpressionScope::Table(table),
        database,
        IdentifierCase::AsWritten,
        &path,
    ) {
        let mut view = proofs.view();
        let _ = crate::visit::visit_expressions(&expression, |occurrence| {
            if matches!(
                occurrence,
                Expr::Cast { .. } | Expr::TypedString(_) | Expr::Interval(_)
            ) && matches!(
                peel_noting_casts(occurrence, |_| {}),
                Expr::Value(_) | Expr::TypedString(_) | Expr::Interval(_)
            ) {
                if let Ok(facts) = evaluate_with_facts(
                    occurrence,
                    &PostgreSqlDialect {},
                    &sqlparser_expr_eval::PostgreSqlOptions::default(),
                    &mut view,
                    &Guarantees::new(),
                    EvaluationSettings::default(),
                ) {
                    if let Some(node) = facts.get(occurrence) {
                        if node.volatility() == Volatility::Immutable
                            || view.stores_constant(occurrence).unwrap_or(false)
                            || read_before_domain_check(&mut view, occurrence)
                        {
                            if let Some(constant) = stored_constant(&view, node.base()) {
                                replacements.insert(core::ptr::from_ref(occurrence), constant);
                            }
                        }
                    }
                }
            }
            ControlFlow::<()>::Continue(())
        });
    }
    if !replacements.is_empty() {
        let _ = crate::visit::walk_mut(&mut expression, &mut Replace(replacements));
    }
    expression
}

/// Whether `occurrence` casts a quoted literal to a domain through immutable steps before
/// the domain's check. `PostgreSQL` reads the literal when it parses the clause and keeps
/// only the check, which it stores as the cast to the domain.
fn read_before_domain_check<C: Context>(context: &mut C, occurrence: &Expr) -> bool {
    let Expr::Cast { expr, .. } = occurrence else {
        return false;
    };
    if !matches!(
        expr.as_ref(),
        Expr::Value(ValueWithSpan {
            value: Value::SingleQuotedString(_),
            ..
        })
    ) {
        return false;
    }
    let Ok(Some(mut plan)) =
        context.explicit_cast(occurrence, &Type::Builtin(BuiltinType::Unknown))
    else {
        return false;
    };
    matches!(plan.steps.pop(), Some(CoercionStep::DomainCheck { .. }))
        && sqlparser_expr_eval::coercion_volatility(context, &plan)
            .is_ok_and(|volatility| volatility == Volatility::Immutable)
}

/// `expression` with every cast over an `ARRAY[...]` constructor the catalog proves
/// `PostgreSQL` pushes into the elements spelled as the constructor of converted elements,
/// so `ARRAY[x]::uuid[]` reads as `ARRAY[x::uuid]`.
fn pushed_constructor_casts<DB: DatabaseLike>(
    mut expression: Expr,
    table: &DB::Table,
    database: &DB,
) -> Expr {
    let mut elements = BTreeMap::new();
    let mut casts = BTreeSet::new();
    if let Ok(mut proofs) = SemanticProofs::for_expression(
        &expression,
        &ExpressionScope::Table(table),
        database,
        IdentifierCase::AsWritten,
    ) {
        let mut view = proofs.view();
        if let Ok(facts) = evaluate_with_facts(
            &expression,
            &PostgreSqlDialect {},
            &sqlparser_expr_eval::PostgreSqlOptions::default(),
            &mut view,
            &Guarantees::new(),
            EvaluationSettings::default(),
        ) {
            let _ = crate::visit::visit_expressions(&expression, |occurrence| {
                if let Expr::Cast { expr, .. } = occurrence {
                    let constructor_expression = unparenthesize(expr);
                    if let (Expr::Array(constructor), Some(conversions)) = (
                        constructor_expression,
                        facts.occurrences().pushed_cast(constructor_expression),
                    ) {
                        if conversions.len() == constructor.elem.len() {
                            for (element, conversion) in constructor.elem.iter().zip(conversions) {
                                if conversion.is_some() {
                                    elements.insert(
                                        core::ptr::from_ref(element),
                                        converted_operand(
                                            &mut view,
                                            element,
                                            conversion.as_ref(),
                                            &BTreeMap::new(),
                                        ),
                                    );
                                }
                            }
                            casts.insert(core::ptr::from_ref(occurrence));
                        }
                    }
                }
                ControlFlow::<()>::Continue(())
            });
        }
    }
    if !casts.is_empty() {
        let _ = crate::visit::walk_mut(&mut expression, &mut Replace(elements));
        let _ = crate::visit::walk_mut(&mut expression, &mut Uncasted(casts));
    }
    expression
}

/// Replaces each cast recorded under its address with the constructor it wraps.
struct Uncasted(BTreeSet<*const Expr>);

impl VisitorMut for Uncasted {
    type Break = ();

    fn post_visit_expr(&mut self, expression: &mut Expr) -> ControlFlow<Self::Break> {
        if self.0.remove(&core::ptr::from_ref(&*expression)) {
            if let Expr::Cast { expr, .. } = expression {
                let constructor = unparenthesize(expr).clone();
                *expression = constructor;
            }
        }
        ControlFlow::Continue(())
    }
}

/// Materializes catalog-proved operands whose literal spelling affects output identity.
fn with_typed_operands<DB: DatabaseLike>(
    expression: Expr,
    table: &DB::Table,
    database: &DB,
) -> Expr {
    let expression = folded_literal_casts(expression, table, database);
    let mut expression = pushed_constructor_casts(expression, table, database);
    let mut replacements = BTreeMap::new();
    if let Ok(mut proofs) = SemanticProofs::for_expression(
        &expression,
        &ExpressionScope::Table(table),
        database,
        IdentifierCase::AsWritten,
    ) {
        let mut view = proofs.view();
        // Inner expressions come first, so an enclosing rewrite is built over theirs.
        let _ = crate::visit::walk(
            &expression,
            &mut PostOrder(|occurrence: &Expr| {
                let proved = match occurrence {
                    Expr::Like { any: false, .. } | Expr::ILike { any: false, .. } => view
                        .pattern_coercions(occurrence)
                        .ok()
                        .flatten()
                        .filter(|coercions| {
                            coercions.subject.is_some()
                                || coercions.pattern.is_some()
                                || coercions.escape.is_some()
                        })
                        .map(Proved::Pattern),
                    Expr::BinaryOp { .. } => view
                        .operator_coercions(occurrence)
                        .ok()
                        .flatten()
                        .filter(|coercions| coercions.left.is_some() || coercions.right.is_some())
                        .map(Proved::Operator),
                    Expr::Between { .. } => view
                        .range_coercions(occurrence)
                        .ok()
                        .flatten()
                        .map(Proved::Range),
                    Expr::In {
                        target: InTarget::List(_),
                        global: false,
                        ..
                    } => view
                        .membership_coercions(occurrence)
                        .ok()
                        .flatten()
                        .map(Proved::Membership),
                    Expr::AnyOp { .. } | Expr::AllOp { .. } => view
                        .quantified_coercions(occurrence)
                        .ok()
                        .flatten()
                        .filter(|coercions| match coercions {
                            QuantifiedCoercions::Scalar {
                                comparison,
                                elements,
                                array,
                            } => {
                                comparison.left.is_some()
                                    || array.is_some()
                                    || match elements {
                                        QuantifiedElements::Whole => false,
                                        QuantifiedElements::Constructor(conversions) => {
                                            conversions.iter().any(Option::is_some)
                                        }
                                        QuantifiedElements::PushedCast(_) => true,
                                    }
                            }
                            QuantifiedCoercions::Row(_) => true,
                        })
                        .map(Proved::Quantified),
                    Expr::Function(Function {
                        args: FunctionArguments::List(list),
                        ..
                    }) => {
                        if let Ok(Some(sqlparser_expr_eval::CallResolution::Function(coercions))) =
                            view.call_resolution(occurrence)
                        {
                            let passed: Vec<&Expr> = passed_expressions(&list.args).collect();
                            if passed.len() == list.args.len()
                                && passed.len() == coercions.arguments.len()
                            {
                                for (argument, conversion) in
                                    passed.into_iter().zip(&coercions.arguments)
                                {
                                    record_conversion(
                                        &mut view,
                                        &mut replacements,
                                        argument,
                                        conversion.as_ref(),
                                    );
                                }
                            }
                        }
                        if let Ok(Some(coercions)) = view.operator_coercions(occurrence) {
                            let mut passed = passed_expressions(&list.args);
                            if let (Some(left), Some(right), None) =
                                (passed.next(), passed.next(), passed.next())
                            {
                                record_conversion(
                                    &mut view,
                                    &mut replacements,
                                    left,
                                    coercions.left.as_ref(),
                                );
                                record_conversion(
                                    &mut view,
                                    &mut replacements,
                                    right,
                                    coercions.right.as_ref(),
                                );
                            }
                        }
                        None
                    }
                    // Only the tested value is converted, so rewrites inside the subquery stand.
                    Expr::In {
                        expr,
                        target: InTarget::Subquery(_),
                        ..
                    } => {
                        match view.quantified_coercions(occurrence).ok().flatten() {
                            Some(QuantifiedCoercions::Scalar {
                                comparison: comparison @ OperatorCoercions { left: Some(_), .. },
                                elements: QuantifiedElements::Whole,
                                array: None,
                            }) => record_conversion(
                                &mut view,
                                &mut replacements,
                                expr,
                                comparison.left.as_ref(),
                            ),
                            Some(QuantifiedCoercions::Row(fields)) => {
                                if let Some(converted) =
                                    converted_row(&mut view, expr, &fields, &replacements)
                                {
                                    replacements.insert(core::ptr::from_ref(&**expr), converted);
                                }
                            }
                            _ => {}
                        }
                        None
                    }
                    _ => None,
                };
                if let Some(replacement) =
                    proved.and_then(|proved| rebuilt(&mut view, occurrence, proved, &replacements))
                {
                    replacements.insert(core::ptr::from_ref(occurrence), replacement);
                }
            }),
        );
    }
    let _ = crate::visit::walk_mut(&mut expression, &mut Replace(replacements));
    expression
}

/// The coercions proved for one expression, rebuilt over its rewritten operands.
enum Proved<C: Context> {
    Pattern(PatternCoercions<C::Operator, C::Function, C::Cast, C::Type>),
    Operator(OperatorCoercions<C::Operator, C::Cast, C::Type>),
    Range(RangeCoercions<C::Operator, C::Cast, C::Type>),
    Membership(MembershipCoercions<C::Operator, C::Cast, C::Type>),
    Quantified(QuantifiedCoercions<C::Operator, C::Cast, C::Type>),
}

/// `current` as `PostgreSQL` stores it under `proved`, `None` when its shape takes nothing
/// from the proof.
fn rebuilt<C: SemanticContext>(
    context: &mut C,
    current: &Expr,
    proved: Proved<C>,
    replacements: &BTreeMap<*const Expr, Expr>,
) -> Option<Expr> {
    match (current, proved) {
        (
            Expr::Like {
                negated,
                any: false,
                expr,
                pattern,
                escape_char,
            }
            | Expr::ILike {
                negated,
                any: false,
                expr,
                pattern,
                escape_char,
            },
            Proved::Pattern(coercions),
        ) => {
            let expr = Box::new(converted_operand(
                context,
                expr,
                coercions.subject.as_ref(),
                replacements,
            ));
            let pattern = Box::new(converted_operand(
                context,
                pattern,
                coercions.pattern.as_ref(),
                replacements,
            ));
            let escape_char = escape_char.as_deref().map(|escape| {
                Box::new(converted_operand(
                    context,
                    escape,
                    coercions.escape.as_ref(),
                    replacements,
                ))
            });
            Some(if matches!(current, Expr::Like { .. }) {
                Expr::Like {
                    negated: *negated,
                    any: false,
                    expr,
                    pattern,
                    escape_char,
                }
            } else {
                Expr::ILike {
                    negated: *negated,
                    any: false,
                    expr,
                    pattern,
                    escape_char,
                }
            })
        }
        (Expr::BinaryOp { left, op, right }, Proved::Operator(coercions)) => Some(Expr::BinaryOp {
            left: Box::new(converted_operand(
                context,
                left,
                coercions.left.as_ref(),
                replacements,
            )),
            op: op.clone(),
            right: Box::new(converted_operand(
                context,
                right,
                coercions.right.as_ref(),
                replacements,
            )),
        }),
        (
            Expr::Between {
                expr,
                negated,
                low,
                high,
            },
            Proved::Range(coercions),
        ) => {
            let mut comparison = |bound: &Expr,
                                  coercions: &OperatorCoercions<C::Operator, C::Cast, C::Type>,
                                  operator| Expr::BinaryOp {
                left: Box::new(converted_operand(
                    context,
                    expr,
                    coercions.left.as_ref(),
                    replacements,
                )),
                op: operator,
                right: Box::new(converted_operand(
                    context,
                    bound,
                    coercions.right.as_ref(),
                    replacements,
                )),
            };
            Some(Expr::BinaryOp {
                left: Box::new(comparison(
                    low,
                    &coercions.low,
                    if *negated {
                        BinaryOperator::Lt
                    } else {
                        BinaryOperator::GtEq
                    },
                )),
                op: if *negated {
                    BinaryOperator::Or
                } else {
                    BinaryOperator::And
                },
                right: Box::new(comparison(
                    high,
                    &coercions.high,
                    if *negated {
                        BinaryOperator::Gt
                    } else {
                        BinaryOperator::LtEq
                    },
                )),
            })
        }
        (
            Expr::In {
                expr,
                target: InTarget::List(list),
                negated,
                global: false,
            },
            Proved::Membership(coercions),
        ) => resolved_membership(context, expr, list, *negated, &coercions, replacements),
        (
            Expr::AnyOp {
                left,
                compare_op,
                right,
                ..
            }
            | Expr::AllOp {
                left,
                compare_op,
                right,
            },
            Proved::Quantified(QuantifiedCoercions::Scalar {
                comparison,
                elements,
                array,
            }),
        ) => {
            let right = Box::new(converted_array(
                context,
                right,
                &elements,
                array.as_ref(),
                replacements,
            )?);
            let left = Box::new(converted_operand(
                context,
                left,
                comparison.left.as_ref(),
                replacements,
            ));
            let compare_op = compare_op.clone();
            Some(match current {
                Expr::AnyOp { is_some, .. } => Expr::AnyOp {
                    left,
                    compare_op,
                    right,
                    is_some: *is_some,
                },
                _ => Expr::AllOp {
                    left,
                    compare_op,
                    right,
                },
            })
        }
        (
            Expr::AnyOp {
                left,
                compare_op,
                right,
                ..
            }
            | Expr::AllOp {
                left,
                compare_op,
                right,
            },
            Proved::Quantified(QuantifiedCoercions::Row(fields)),
        ) => {
            let left = Box::new(converted_row(context, left, &fields, replacements)?);
            let right = Box::new(materialized(right, replacements));
            let compare_op = compare_op.clone();
            Some(match current {
                Expr::AnyOp { is_some, .. } => Expr::AnyOp {
                    left,
                    compare_op,
                    right,
                    is_some: *is_some,
                },
                _ => Expr::AllOp {
                    left,
                    compare_op,
                    right,
                },
            })
        }
        _ => None,
    }
}

/// Records `operand` converted by `conversion`, over what is already rewritten inside it.
fn record_conversion<C: SemanticContext>(
    context: &mut C,
    replacements: &mut BTreeMap<*const Expr, Expr>,
    operand: &Expr,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
) {
    if conversion.is_some() {
        replacements.insert(
            core::ptr::from_ref(operand),
            converted_operand(context, operand, conversion, replacements),
        );
    }
}

/// A copy of `original` with the replacement recorded for each expression inside it.
///
/// Both walks meet the expressions in the same order, so each expression of the copy is
/// matched with the original address its replacement is recorded under.
fn materialized(original: &Expr, replacements: &BTreeMap<*const Expr, Expr>) -> Expr {
    let mut copy = original.clone();
    if replacements.is_empty() {
        return copy;
    }
    let mut order = Vec::new();
    let _ = crate::visit::walk(
        original,
        &mut PostOrder(|expression: &Expr| {
            order.push(core::ptr::from_ref(expression));
        }),
    );
    let _ = crate::visit::walk_mut(
        &mut copy,
        &mut Copied {
            order: order.iter(),
            replacements,
        },
    );
    copy
}

/// Calls its function on each expression after the expressions inside it.
struct PostOrder<F>(F);

impl<F: FnMut(&Expr)> Visitor for PostOrder<F> {
    type Break = ();

    fn post_visit_expr(&mut self, expression: &Expr) -> ControlFlow<Self::Break> {
        (self.0)(expression);
        ControlFlow::Continue(())
    }
}

/// Replaces each expression of a copy with the replacement of the original expression met
/// at the same step.
struct Copied<'a> {
    order: core::slice::Iter<'a, *const Expr>,
    replacements: &'a BTreeMap<*const Expr, Expr>,
}

impl VisitorMut for Copied<'_> {
    type Break = ();

    fn post_visit_expr(&mut self, expression: &mut Expr) -> ControlFlow<Self::Break> {
        if let Some(replacement) = self
            .order
            .next()
            .and_then(|original| self.replacements.get(original))
        {
            *expression = replacement.clone();
        }
        ControlFlow::Continue(())
    }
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

/// `value` spelled as `PostgreSQL` prints the `timestamptz` it reads, when it reads as one.
fn normalized_instant(value: &ValueWithSpan) -> Option<ValueWithSpan> {
    let Value::SingleQuotedString(text) = &value.value else {
        return None;
    };
    sql_values::postgres::PgTimestampTz::parse(text, sql_values::postgres::InputContext::new())
        .ok()
        .map(|instant| Value::SingleQuotedString(instant.to_string()).with_empty_span())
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
    crate::visit::walk(clause, &mut Holds).is_break()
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
                let literal_value = if temporal == Some(Temporal::Timestamp { zone: true }) {
                    normalized_instant(value).unwrap_or_else(|| value.clone())
                } else {
                    value.clone()
                };
                self.marked
                    .insert(core::ptr::from_ref(literal), literal_value);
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
    /// Only a call no other function of its name can take proves it, since an uncast literal
    /// may select another of that name. A call passing `positional` arguments by position
    /// reaches only the functions of its name accepting that many, and one naming an argument
    /// may reach any of them. A cast to a domain, one carrying a modifier, and one passed to a
    /// polymorphic or `VARIADIC` parameter stay.
    fn mark_arguments(
        &mut self,
        call: Result<Option<CallApplication<'_, 'db, DB>>, LookupError>,
        positional: Option<usize>,
    ) {
        let Ok(Some(call)) = call else {
            return;
        };
        let CallResolution::Selected(selected) = call.resolution() else {
            return;
        };
        let function = selected.function();
        if selected.variadic().is_some() || !self.only_reached(function, positional) {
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

    /// Whether `function` is the only function the database declares under its name, in any
    /// schema, that a call passing `positional` arguments by position can reach, or of any
    /// arity when the call names an argument.
    fn only_reached(&self, function: &DB::Function, positional: Option<usize>) -> bool {
        let name = function.target_name();
        let mut reached = self.db.functions().filter(|declared| {
            declared
                .target_name()
                .name()
                .eq_ignore_ascii_case(name.name())
                && positional.is_none_or(|count| declared.accepts_argument_count(count))
        });
        matches!((reached.next(), reached.next()), (Some(only), None) if core::ptr::eq(only, function))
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
            Expr::Function(function) => {
                let positional = match &function.args {
                    FunctionArguments::List(list) => positional_count(&list.args),
                    _ => None,
                };
                let call = self.context.call(expr);
                self.mark_arguments(call, positional);
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_table_factor(&mut self, factor: &TableFactor) -> ControlFlow<Self::Break> {
        let positional = match factor {
            TableFactor::Table {
                args: Some(arguments),
                ..
            } => positional_count(&arguments.args),
            TableFactor::Function { args, .. } => positional_count(args),
            _ => None,
        };
        let call = self.context.relation_call(factor);
        self.mark_arguments(call, positional);
        ControlFlow::Continue(())
    }
}

/// How many arguments a call passes, when it passes every one by position.
fn positional_count(arguments: &[FunctionArg]) -> Option<usize> {
    arguments
        .iter()
        .all(|argument| matches!(argument, FunctionArg::Unnamed(_)))
        .then_some(arguments.len())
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

    /// A two-field row proof fits only a row constructor with two positional fields, and the
    /// fitted row reads as `(a, b)` without `ROW`.
    #[test]
    fn a_row_proof_converts_only_a_row_it_fits() {
        let parsed = |operand: &str| {
            Parser::new(&PostgreSqlDialect {})
                .try_with_sql(operand)
                .and_then(|mut parser| parser.parse_expr())
                .expect("the operand parses")
        };
        for operand in ["(a, b, c)", "ROW(a => 1, b)", "a"] {
            assert!(
                row_fields(&parsed(operand)).is_none_or(|fields| fields.len() != 2),
                "{operand}"
            );
        }
        let row = parsed("ROW(a, b)");
        let fields = row_fields(&row).expect("ROW(a, b) is a row constructor");
        assert_eq!(
            spelled_row(fields.into_iter().cloned().collect()).to_string(),
            "(a, b)"
        );
    }

    #[test]
    fn interval_input_modifiers_preserve_the_written_unit() {
        let database = parse_schema("CREATE TABLE docs (id INT PRIMARY KEY)").unwrap();
        let table = database
            .resolve_target_table(TargetName::new("docs", false), IdentifierCase::AsWritten)
            .unwrap()
            .unwrap();
        for (sql, expected) in [
            ("'2'::interval year", "2 years"),
            ("'90'::interval minute", "01:30:00"),
        ] {
            let expression = Parser::new(&PostgreSqlDialect {})
                .try_with_sql(sql)
                .unwrap()
                .parse_expr()
                .unwrap();
            let mut proofs = SemanticProofs::for_expression(
                &expression,
                &ExpressionScope::Table(table),
                &database,
                IdentifierCase::AsWritten,
            )
            .unwrap();
            let mut context = proofs.view();
            let value = evaluate(
                &expression,
                &PostgreSqlDialect {},
                &sqlparser_expr_eval::PostgreSqlOptions::default(),
                &mut context,
                &Guarantees::new(),
            )
            .unwrap();
            assert_eq!(value.constant().unwrap().to_string(), expected, "{sql}");
        }
    }

    #[test]
    fn proved_text_operands_preserve_trailing_blanks() {
        for (column_type, clause, expected) in [
            ("TEXT", "code = 'ab '", "code = 'ab '::TEXT"),
            ("VARCHAR(4)", "code = 'ab '", "code::TEXT = 'ab '::TEXT"),
            (
                "NATIONAL CHARACTER VARYING(4)",
                "code = 'ab '",
                "code::TEXT = 'ab '::TEXT",
            ),
            (
                "NATIONAL CHAR VARYING(4)",
                "code = 'ab '",
                "code::TEXT = 'ab '::TEXT",
            ),
            (
                "NCHAR VARYING(4)",
                "code = 'ab '",
                "code::TEXT = 'ab '::TEXT",
            ),
            ("CHAR(4)", "code = 'ab '", "code = 'ab '::bpchar"),
            ("CHAR(4)", "code = 'ab '::text", "code::TEXT = 'ab '::TEXT"),
            ("CHAR(4)", "code::text = 'ab '", "code::TEXT = 'ab '::TEXT"),
        ] {
            for written in [clause, expected] {
                let database = parse_schema(&format!(
                    "CREATE TABLE docs (id INT PRIMARY KEY, code {column_type});
                     CREATE POLICY p ON docs USING ({written});"
                ))
                .expect("the schema parses");
                let policy = database.policies().next().expect("the schema declares p");
                let expression = policy
                    .using_expression(&database)
                    .expect("the literals read")
                    .expect("p stores a USING clause");
                let table = database
                    .resolve_target_table(TargetName::new("docs", false), IdentifierCase::AsWritten)
                    .expect("docs resolves")
                    .expect("docs exists");
                assert_eq!(
                    without_implied_casts(expression, table, &database).to_string(),
                    expected,
                    "{column_type}, {written}"
                );
            }
        }
    }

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
            rewritten.contains("m.joined_on > DATE '2026-01-01'")
                && rewritten.contains("docs.day_on > '2026-01-01'")
                && !rewritten.contains("docs.day_on > DATE '2026-01-01'"),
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
            rewritten.contains("day_on > DATE '2026-01-01'"),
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

    /// `PostgreSQL` stores `= ANY` over a subquery as `IN`, so both spellings read alike.
    #[test]
    fn an_equality_any_over_a_subquery_reads_as_in() {
        let schema = |clause: &str| {
            format!(
                "CREATE TABLE docs (id TEXT PRIMARY KEY);
                 CREATE TABLE members (doc_id TEXT);
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        let membership = rewritten_using(&schema("id IN (SELECT doc_id FROM members)"));
        assert_eq!(
            rewritten_using(&schema("id = ANY (SELECT doc_id FROM members)")),
            membership
        );
        assert_ne!(
            rewritten_using(&schema("id <> ANY (SELECT doc_id FROM members)")),
            membership
        );
    }

    /// `PostgreSQL` names each output of a subquery in a clause and prints the name it
    /// figures, quoted as `quote_identifier` quotes it, except for a column of that very
    /// name and the `?column?` of an expression it names nothing. The stored names are
    /// the ones `pg_get_expr` printed on `PostgreSQL` 18.7.
    #[test]
    fn a_subquery_output_reads_with_the_name_postgres_prints() {
        let schema = |clause: &str| {
            format!(
                "CREATE TABLE docs (id INT PRIMARY KEY, name TEXT, \"Weird\" INT);
                 CREATE FUNCTION f() RETURNS INT LANGUAGE sql STABLE AS 'SELECT 1';
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        for (written, stored) in [
            ("id = (SELECT f())", "id = ( SELECT f() AS f)"),
            (
                "id = ANY (ARRAY(SELECT f()))",
                "id = ANY (ARRAY( SELECT f() AS f))",
            ),
            (
                "name = (SELECT x.\"Weird\"::text FROM docs x)",
                "name = (SELECT x.\"Weird\"::text AS \"Weird\" FROM docs x)",
            ),
            (
                "name = (SELECT coalesce(x.name, x.name) FROM docs x)",
                "name = (SELECT COALESCE(x.name, x.name) AS \"coalesce\" FROM docs x)",
            ),
            (
                "name = (SELECT current_user)",
                "name = (SELECT CURRENT_USER AS \"current_user\")",
            ),
            (
                "EXISTS (SELECT EXISTS (SELECT 1))",
                "EXISTS (SELECT EXISTS (SELECT 1) AS \"exists\")",
            ),
            (
                "id IN (SELECT x.id AS id FROM docs x)",
                "id IN (SELECT x.id FROM docs x)",
            ),
            (
                "id = (SELECT x.id + 1 AS \"?column?\" FROM docs x)",
                "id = (SELECT x.id + 1 FROM docs x)",
            ),
            (
                "id = (SELECT (SELECT x.id FROM docs x))",
                "id = (SELECT (SELECT x.id FROM docs x) AS id)",
            ),
        ] {
            assert_eq!(
                rewritten_using(&schema(written)),
                rewritten_using(&schema(stored)),
                "`{written}`"
            );
        }
        assert_ne!(
            rewritten_using(&schema("id = (SELECT x.id AS \"Odd\" FROM docs x)")),
            rewritten_using(&schema("id = (SELECT x.id FROM docs x)"))
        );
    }

    /// `PostgreSQL` reads a literal cast to a domain with its base type's input and stores
    /// it as that literal under a cast to the domain, as `pg_get_expr` printed on
    /// `PostgreSQL` 18.7.
    #[test]
    fn a_literal_cast_to_a_domain_reads_as_its_base_literal_under_the_domain() {
        let schema = |clause: &str| {
            format!(
                "CREATE TYPE doc_role AS ENUM ('read', 'write');
                 CREATE DOMAIN doc_role_domain AS doc_role;
                 CREATE TABLE docs (id TEXT PRIMARY KEY);
                 CREATE FUNCTION within(min_role doc_role_domain) RETURNS SETOF TEXT
                 LANGUAGE sql STABLE AS $$ SELECT NULL::text $$;
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        assert_eq!(
            rewritten_using(&schema("id IN (SELECT within('write'::doc_role_domain))")),
            rewritten_using(&schema(
                "id IN (SELECT within('write'::doc_role::doc_role_domain) AS within)"
            ))
        );
    }

    /// `PostgreSQL` pushes a cast over an `ARRAY[...]` constructor into its elements, so the
    /// written clause and the one the catalog stores read alike.
    #[test]
    fn a_cast_over_a_constructor_reads_as_its_converted_elements() {
        let schema = |clause: &str| {
            format!(
                "CREATE TABLE docs (id UUID PRIMARY KEY, owners UUID[]);
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        for (written, stored) in [
            (
                "owners @> ARRAY[current_setting('app.user_id', true)]::uuid[]",
                "owners @> ARRAY[(current_setting('app.user_id'::text, true))::uuid]",
            ),
            (
                "owners @> ARRAY['a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11', id::text]::uuid[]",
                "owners @> ARRAY['a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid, ((id)::text)::uuid]",
            ),
        ] {
            let rewritten = rewritten_using(&schema(written));
            assert_eq!(rewritten, rewritten_using(&schema(stored)), "{written}");
            assert!(!rewritten.contains("[]"), "{rewritten}");
        }
    }

    #[test]
    fn constant_constructor_casts_preserve_membership_elements() {
        let schema = |clause: &str| {
            format!(
                "CREATE TABLE docs (id INTEGER PRIMARY KEY, code VARCHAR(20));
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        let written = rewritten_using(&schema("code::text IN ('a'::text, 'b'::text)"));
        let stored = rewritten_using(&schema(
            "(code)::text = ANY ((ARRAY['a'::varchar, 'b'::varchar])::text[])",
        ));
        assert_eq!(stored, written);
    }

    /// A literal compared with a subquery's output is converted into the constant
    /// `PostgreSQL` stores, whichever of `IN` and `= ANY` the clause spells.
    #[test]
    fn a_literal_tested_against_a_subquery_reads_as_its_stored_constant() {
        let schema = |clause: &str| {
            format!(
                "CREATE TABLE docs (id UUID PRIMARY KEY);
                 CREATE FUNCTION subjects() RETURNS SETOF uuid LANGUAGE sql STABLE
                 AS $$ SELECT NULL::uuid $$;
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        let membership = rewritten_using(&schema(
            "'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11' IN (SELECT subjects())",
        ));
        assert!(
            membership.contains("'a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'"),
            "{membership}"
        );
        assert_eq!(
            rewritten_using(&schema(
                "'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11' = ANY (SELECT subjects())"
            )),
            membership
        );
    }

    /// A row compared with a subquery converts each field as `PostgreSQL` stores it and
    /// reads as `(a, b)` without `ROW`, whichever of `IN` and `= ANY` the clause spells,
    /// and a one-field row reads as its field alone.
    #[test]
    fn a_row_tested_against_a_subquery_converts_each_field() {
        let schema = |clause: &str| {
            format!(
                "CREATE TABLE docs (id UUID PRIMARY KEY);
                 CREATE TABLE members (doc_id UUID, subject UUID);
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        let membership = rewritten_using(&schema(
            "(id, 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11') IN (SELECT doc_id, subject FROM members)",
        ));
        assert!(
            membership.contains("'a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'"),
            "{membership}"
        );
        for written in [
            "ROW(id, 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11') IN (SELECT doc_id, subject FROM members)",
            "(id, 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11') = ANY (SELECT doc_id, subject FROM members)",
        ] {
            assert_eq!(rewritten_using(&schema(written)), membership, "{written}");
        }
        assert_eq!(
            rewritten_using(&schema(
                "ROW('A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11') IN (SELECT subject FROM members)"
            )),
            rewritten_using(&schema(
                "'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11' IN (SELECT subject FROM members)"
            ))
        );
    }

    /// A conversion inside an operand an enclosing comparison converts too stands, as the
    /// `''` that `NULLIF` compares with a setting read inside `COALESCE`.
    #[test]
    fn a_conversion_inside_a_converted_operand_stands() {
        let schema = |clause: &str| {
            format!(
                "CREATE TABLE docs (id TEXT PRIMARY KEY);
                 CREATE POLICY p ON docs USING ({clause});"
            )
        };
        assert_eq!(
            rewritten_using(&schema(
                "COALESCE(NULLIF(current_setting('app.first', true), ''), \
                 current_setting('app.second', true)) <> 'x'"
            )),
            rewritten_using(&schema(
                "COALESCE(NULLIF(current_setting('app.first', true), ''::text), \
                 current_setting('app.second', true)) <> 'x'::text"
            ))
        );
    }
}
