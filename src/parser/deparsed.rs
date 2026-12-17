//! The spellings `pg_get_expr` gives a policy clause, applied alike to a clause written in
//! a schema and to one read back from a catalog, so the two read as one expression.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use core::ops::ControlFlow;

use sql_traits::utils::{figured_output_name, quote_identifier};
use sqlparser::ast::{
    BinaryOperator, CastKind, DataType, Expr, Fetch, FunctionArguments, Ident, InTarget,
    LimitClause, ObjectNamePart, Query, SelectItem, SetExpr, TypedString, UnaryOperator, Value,
    ValueWithSpan, VisitorMut,
};

use crate::classifier::recognizers::unparenthesize;
use crate::parser::expr::deparsed_type;
use crate::parser::names::{role_keyword, stored_identifier};

const NILADIC_KEYWORDS: &[&str] = &[
    "current_date",
    "current_time",
    "current_timestamp",
    "localtime",
    "localtimestamp",
    "current_catalog",
    "current_schema",
];

const CONDITIONAL_KEYWORDS: &[&str] = &["coalesce", "nullif", "greatest", "least"];

/// Reads `=` between two row constructors as the `AND` of the comparisons of their
/// fields, and `<>` as the `OR`, the expression `PostgreSQL` stores for either.
///
/// Rows of different lengths stay, since `PostgreSQL` refuses them.
pub(crate) fn expanded_row_comparisons(clause: &mut Expr) {
    struct Expanded;
    impl VisitorMut for Expanded {
        type Break = ();

        fn post_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<Self::Break> {
            let Expr::BinaryOp { left, op, right } = expr else {
                return ControlFlow::Continue(());
            };
            let joiner = match op {
                BinaryOperator::Eq => BinaryOperator::And,
                BinaryOperator::NotEq => BinaryOperator::Or,
                _ => return ControlFlow::Continue(()),
            };
            let (Expr::Tuple(left_fields), Expr::Tuple(right_fields)) =
                (unparenthesize(left), unparenthesize(right))
            else {
                return ControlFlow::Continue(());
            };
            if left_fields.len() != right_fields.len() || left_fields.len() < 2 {
                return ControlFlow::Continue(());
            }
            let comparison = op.clone();
            let expanded = left_fields
                .iter()
                .zip(right_fields)
                .map(|(left, right)| {
                    Expr::Nested(Box::new(Expr::BinaryOp {
                        left: Box::new(left.clone()),
                        op: comparison.clone(),
                        right: Box::new(right.clone()),
                    }))
                })
                .reduce(|joined, next| Expr::BinaryOp {
                    left: Box::new(joined),
                    op: joiner.clone(),
                    right: Box::new(next),
                });
            if let Some(expanded) = expanded {
                *expr = Expr::Nested(Box::new(expanded));
            }
            ControlFlow::Continue(())
        }
    }
    let walk = crate::visit::walk_mut(clause, &mut Expanded);
    debug_assert!(walk.is_continue(), "the rewrite never breaks");
}

/// Reads `= ANY` over an `ARRAY[...]` constructor as the `IN` list it stores, `<> ALL`
/// over one as the `NOT IN` list, and `= ANY` over a subquery as the `IN` it stores.
///
/// Both compare the subject with each element in turn and answer `NULL` alike, so the
/// spellings mean the same. A constructor under a cast of its own stays, since the cast
/// converts every element. `<> ALL` over a subquery stays, since the deparse keeps it.
pub(crate) fn listed_memberships(clause: &mut Expr) {
    struct Listed;
    impl VisitorMut for Listed {
        type Break = ();

        fn post_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<Self::Break> {
            let (negated, left, right) = match expr {
                Expr::AnyOp {
                    left,
                    compare_op: BinaryOperator::Eq,
                    right,
                    ..
                } => (false, left, right),
                Expr::AllOp {
                    left,
                    compare_op: BinaryOperator::NotEq,
                    right,
                } => (true, left, right),
                _ => return ControlFlow::Continue(()),
            };
            let target = match unparenthesize(right) {
                Expr::Array(array) if !array.elem.is_empty() => InTarget::List(array.elem.clone()),
                Expr::Subquery(query) if !negated => InTarget::Subquery(query.clone()),
                _ => return ControlFlow::Continue(()),
            };
            let subject = taken(left);
            *expr = Expr::In {
                expr: Box::new(subject),
                target,
                negated,
                global: false,
            };
            ControlFlow::Continue(())
        }
    }
    let walk = crate::visit::walk_mut(clause, &mut Listed);
    debug_assert!(walk.is_continue(), "the rewrite never breaks");
}

/// Spells `clause` as the deparse does where the spellings mean the same.
///
/// Every cast is written `::` with its target as [`deparsed_type`] spells it and without a
/// parenthesis its operand does not need. `NOT` over `EXISTS`, `IN`, `LIKE` or
/// `IS DISTINCT FROM` reads as the negated form, the `~~` operators as the `LIKE` they
/// store, a niladic keyword or a conditional expression in upper case, `FETCH FIRST`
/// as `LIMIT`, and each output of a subquery under the name the deparse prints for it.
pub(crate) fn deparsed_spellings(clause: &mut Expr) {
    let walk = crate::visit::walk_mut(clause, &mut Deparsed);
    debug_assert!(walk.is_continue(), "the rewrite never breaks");
}

struct Deparsed;

impl VisitorMut for Deparsed {
    type Break = ();

    fn pre_visit_query(&mut self, query: &mut Query) -> ControlFlow<Self::Break> {
        let Some(Fetch {
            with_ties: false,
            percent: false,
            quantity: Some(_),
        }) = &query.fetch
        else {
            return ControlFlow::Continue(());
        };
        let limit = query.fetch.take().and_then(|fetch| fetch.quantity);
        match &mut query.limit_clause {
            None => {
                query.limit_clause = Some(LimitClause::LimitOffset {
                    limit,
                    offset: None,
                    limit_by: Vec::new(),
                });
            }
            Some(LimitClause::LimitOffset {
                limit: written @ None,
                limit_by,
                ..
            }) if limit_by.is_empty() => *written = limit,
            Some(_) => {
                query.fetch = Some(Fetch {
                    with_ties: false,
                    percent: false,
                    quantity: limit,
                });
            }
        }
        ControlFlow::Continue(())
    }

    fn post_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<Self::Break> {
        if let Some(query) = sublink_query(expr) {
            named_outputs(&mut query.body);
        }
        match expr {
            Expr::Cast {
                kind,
                expr: operand,
                data_type,
                format: None,
            } if matches!(kind, CastKind::Cast | CastKind::DoubleColon) => {
                *data_type = deparsed_type(data_type);
                while let Expr::Nested(inner) = operand.as_mut() {
                    if !binds_tighter_than_a_cast(inner) {
                        break;
                    }
                    let inner = taken(inner);
                    **operand = inner;
                }
                if !binds_tighter_than_a_cast(operand) {
                    let loose = taken(operand);
                    **operand = Expr::Nested(Box::new(loose));
                }
                *kind = CastKind::DoubleColon;
                if let (
                    Expr::Value(
                        value @ ValueWithSpan {
                            value: Value::SingleQuotedString(_),
                            ..
                        },
                    ),
                    DataType::Date | DataType::Timestamp(..) | DataType::Time(..),
                ) = (operand.as_mut(), &*data_type)
                {
                    *expr = Expr::TypedString(TypedString {
                        data_type: data_type.clone(),
                        value: value.clone(),
                        uses_odbc_syntax: false,
                    });
                }
            }
            Expr::TypedString(TypedString { data_type, .. }) => {
                *data_type = deparsed_type(data_type);
            }
            Expr::UnaryOp {
                op: UnaryOperator::Not,
                expr: negated,
            } => {
                if let Some(positive) = negation_of(negated) {
                    *expr = positive;
                }
            }
            Expr::BinaryOp { left, op, right } => {
                let (insensitive, negated) = match op {
                    BinaryOperator::PGLikeMatch => (false, false),
                    BinaryOperator::PGNotLikeMatch => (false, true),
                    BinaryOperator::PGILikeMatch => (true, false),
                    BinaryOperator::PGNotILikeMatch => (true, true),
                    _ => return ControlFlow::Continue(()),
                };
                let subject = Box::new(taken(left));
                let pattern = Box::new(taken(right));
                *expr = if insensitive {
                    Expr::ILike {
                        negated,
                        any: false,
                        expr: subject,
                        pattern,
                        escape_char: None,
                    }
                } else {
                    Expr::Like {
                        kind: sqlparser::ast::LikeKind::Like,
                        negated,
                        any: false,
                        expr: subject,
                        pattern,
                        escape_char: None,
                    }
                };
            }
            Expr::Function(function) => {
                let [ObjectNamePart::Identifier(name)] = function.name.0.as_mut_slice() else {
                    return ControlFlow::Continue(());
                };
                let keyword = name.quote_style.is_none()
                    && match &function.args {
                        FunctionArguments::None => {
                            role_keyword(&name.value).is_some()
                                || listed(&name.value, NILADIC_KEYWORDS)
                        }
                        FunctionArguments::List(_) => listed(&name.value, CONDITIONAL_KEYWORDS),
                        FunctionArguments::Subquery(_) => false,
                    };
                if keyword {
                    name.value.make_ascii_uppercase();
                }
            }
            _ => {}
        }
        ControlFlow::Continue(())
    }
}

/// The negated form of what `NOT` wraps in `negated`, when it has one.
fn negation_of(negated: &mut Expr) -> Option<Expr> {
    let mut inner = negated;
    while let Expr::Nested(nested) = inner {
        inner = nested.as_mut();
    }
    let positive = match inner {
        Expr::IsDistinctFrom(left, right) => {
            Expr::IsNotDistinctFrom(Box::new(taken(left)), Box::new(taken(right)))
        }
        Expr::Exists {
            negated: written @ false,
            ..
        }
        | Expr::In {
            negated: written @ false,
            ..
        }
        | Expr::Like {
            negated: written @ false,
            ..
        }
        | Expr::ILike {
            negated: written @ false,
            ..
        } => {
            *written = true;
            taken(inner)
        }
        _ => return None,
    };
    Some(positive)
}

/// The query a subquery in an expression runs, whose outputs the deparse names only
/// where the name is not the one a reader would take from the output itself.
fn sublink_query(expr: &mut Expr) -> Option<&mut Query> {
    match expr {
        Expr::Subquery(query)
        | Expr::Exists {
            subquery: query, ..
        }
        | Expr::In {
            target: InTarget::Subquery(query),
            ..
        } => Some(query),
        Expr::Function(function) => match &mut function.args {
            FunctionArguments::Subquery(query) => Some(query),
            _ => None,
        },
        _ => None,
    }
}

/// Names each output of `body` as `PostgreSQL`'s `get_target_list` prints a subquery's.
///
/// The output is named by its alias, or by the name `PostgreSQL` figures for it. A column
/// reference of that very name and an expression that figures `?column?` print bare, and
/// any other output prints its name after `AS`, quoted as `quote_identifier` quotes it.
/// An output whose name is not modeled stays as written.
fn named_outputs(body: &mut SetExpr) {
    match body {
        SetExpr::Select(select) => {
            for item in &mut select.projection {
                let (expr, output) = match item {
                    SelectItem::UnnamedExpr(expr) => {
                        let Some((name, literal)) = figured_output_name(expr) else {
                            continue;
                        };
                        let output = stored_identifier(&name, literal).into_owned();
                        (expr, output)
                    }
                    SelectItem::ExprWithAlias { expr, alias } => {
                        let output = stored_identifier(&alias.value, alias.quote_style.is_some())
                            .into_owned();
                        (expr, output)
                    }
                    _ => continue,
                };
                let shown = match unparenthesize(expr) {
                    Expr::Identifier(column) => named_otherwise(column, &output),
                    Expr::CompoundIdentifier(parts) => parts
                        .last()
                        .is_none_or(|column| named_otherwise(column, &output)),
                    _ => output != "?column?",
                };
                let expr = taken(expr);
                *item = if shown {
                    SelectItem::ExprWithAlias {
                        expr,
                        alias: printed_identifier(output),
                    }
                } else {
                    SelectItem::UnnamedExpr(expr)
                };
            }
        }
        SetExpr::SetOperation { left, right, .. } => {
            named_outputs(left);
            named_outputs(right);
        }
        SetExpr::Query(query) => named_outputs(&mut query.body),
        _ => {}
    }
}

/// Whether the column `column` names is stored under another name than `output`.
fn named_otherwise(column: &Ident, output: &str) -> bool {
    stored_identifier(&column.value, column.quote_style.is_some()) != output
}

/// `name` as an identifier quoted where `quote_identifier` quotes it.
fn printed_identifier(name: String) -> Ident {
    if quote_identifier(&name).starts_with('"') {
        Ident::with_quote('"', name)
    } else {
        Ident::new(name)
    }
}

/// Whether `spelling` is one of `keywords`, in any case.
fn listed(spelling: &str, keywords: &[&str]) -> bool {
    keywords
        .iter()
        .any(|keyword| spelling.eq_ignore_ascii_case(keyword))
}

/// Whether `expr` needs no parenthesis as the operand of a cast.
fn binds_tighter_than_a_cast(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Identifier(_)
            | Expr::CompoundIdentifier(_)
            | Expr::Value(_)
            | Expr::TypedString(_)
            | Expr::Function(_)
            | Expr::Nested(_)
            | Expr::Cast { .. }
            | Expr::Array(_)
    )
}

/// `expr`, leaving `NULL` in its place.
fn taken(expr: &mut Expr) -> Expr {
    core::mem::replace(expr, Expr::Value(Value::Null.with_empty_span()))
}
