#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use sqlparser::ast::{
    BinaryOperator, Expr, FunctionArguments, InTarget, Query, Select, SelectItem, TableFactor,
    UnaryOperator, Value,
};

use crate::classifier::function_registry::{DeclaredSource, FunctionRegistry, UnreadBody};
use crate::classifier::patterns::*;
use crate::classifier::role_keywords::role_name;
pub use crate::parser::expr::extract_column_name;
pub(crate) use crate::parser::expr::unwrap_cast_or_nested;
use crate::parser::expr::{extract_column_name_through_coalesce, is_coalesce_wrapped, CastChain};
use crate::parser::expr::{function_arg_expr, function_call, positional_function_arg};
use crate::parser::function_analyzer::FunctionSemantic;
use crate::parser::function_analyzer::{current_setting_literal_key, empty_sentinel_nullif};
use crate::parser::names::{
    builtin_function_name, folded_function_name, is_current_user_keyword_name,
    is_public_flag_column_name, lookup_table, parse_target, stored_ident_name,
    stored_relation_name, RoleKeyword,
};
use crate::parser::sql_parser::{
    ColumnLike, DataTypeLike, DatabaseLike, ForeignKeyLike, RoleLike, TableLike,
};
use crate::types::ColumnName;

/// P7/P9 attribute-condition detection (non-user column comparisons, temporal guards).
mod attribute;
/// Casts that can rename a value compared with a request value.
mod casts;
/// Keys of the row contained in a set built from a subquery.
mod containment;
/// P29 a row its own columns flag, read by key or up a recursive walk.
mod flag;
/// P20 calls to a declared `SECURITY DEFINER` helper.
mod helper;
/// Whether a residual answers every caller alike.
mod invariant;
/// P26 the caller compared with an immutable function of one row column.
mod owner_expression;
/// Request-scoped values a deployment declared readable.
mod session;
/// P4/P5 membership and parent-inheritance recognizers (correlated EXISTS / IN subqueries).
mod subquery;
/// The caller compared unequal with one column of the row.
mod unequal_caller;
/// Comparisons an unset setting's empty reading makes true.
mod unset;

use attribute::{attribute_literal, listed_value};
pub use attribute::{
    attribute_literal_predicate, attribute_request_predicate, is_attribute_check,
    residual_predicate,
};
pub(crate) use attribute::{
    boolean_column_comparison, clock_refusals, column_comparison, comparison_renaming_cast,
    conjunct_reads_only_the_row, local_literal_comparison, residual_predicate_reading,
    temporal_literal_comparison, temporal_literal_comparisons, transaction_time_bound,
    TemporalColumns,
};
pub(crate) use casts::{compared_cast_reason, renaming_casts, renaming_reason};
pub(crate) use containment::contained_keys_as_memberships;
pub(crate) use flag::{recognize_flagged_row, recognize_parent_flag, FlagRefusal, ParentFlag};
pub use helper::HelperSets;
pub(crate) use helper::{
    recognize_declared_helper, recognize_excluded_helper, recognize_excluded_pairs,
    recognize_row_in_helper_pairs, HelperRefusal,
};
use invariant::yields_no_row_when_empty;
pub(crate) use invariant::{residual_relations, MembershipScope};
pub use owner_expression::recognize_owner_expression;
pub use session::recognize_session_attribute;
pub(crate) use session::{
    caller_set, caller_set_in_subquery, lowered_value, refused_absence_tests,
    refused_emptied_reads, row_valued_set, sole_projection, undeclared_set_reads,
};
pub(crate) use subquery::exists_gated_beside;
pub(crate) use subquery::owner_key_of;
pub use subquery::recognize_p19_indirect_membership;
pub(crate) use subquery::session_zoned_columns;
pub(crate) use subquery::{
    diagnose_p31_referring_rows, diagnose_p4_membership_ambiguity,
    diagnose_p5_parent_inheritance_ambiguity,
};
pub(crate) use subquery::{projected_call_select, projected_select};
pub use subquery::{
    recognize_p31_referring_rows, recognize_p4, recognize_p4_in_subquery, recognize_p5,
};
pub(crate) use subquery::{resolve_membership_pairing, MembershipPairing};
pub(crate) use subquery::{single_row_lookup, united_selects};
pub(crate) use unequal_caller::{recognize_unequal_caller, UnequalCallerRefusal};
pub(crate) use unset::{empty_readings, fallback_empty_readings};

/// Recognize P1: `role_fn(user, resource) >= N`, in either operand order.
pub fn recognize_p1<DB: DatabaseLike>(
    expr: &Expr,
    _db: &DB,
    registry: &FunctionRegistry,
    command: PolicyCommand,
) -> Option<ClassifiedExpr> {
    if let Expr::BinaryOp { left, op, right } = expr {
        let (func_expr, threshold_expr, operator) = match op {
            BinaryOperator::GtEq => (left.as_ref(), right.as_ref(), ThresholdOperator::Gte),
            BinaryOperator::Gt => (left.as_ref(), right.as_ref(), ThresholdOperator::Gt),
            BinaryOperator::LtEq => (right.as_ref(), left.as_ref(), ThresholdOperator::Gte),
            BinaryOperator::Lt => (right.as_ref(), left.as_ref(), ThresholdOperator::Gt),
            _ => return None,
        };

        let func_name = extract_function_name(func_expr)?;
        if !registry.is_role_threshold(&func_name) {
            return None;
        }
        // Guard against resource attribute comparisons.
        if !function_has_current_user_arg(func_expr, registry) {
            return None;
        }

        let threshold = extract_integer_value(threshold_expr)?;

        return Some(ClassifiedExpr {
            pattern: PatternClass::P1NumericThreshold(NumericThreshold {
                resource_column: role_threshold_resource_column(func_expr, &func_name, registry),
                function_name: registry.resolved_name(&func_name),
                operator,
                threshold,
                command,
            }),
            confidence: ConfidenceLevel::A,
        });
    }
    None
}

/// Role name IN-list or `pg_has_role` built-in.
pub fn recognize_p2<DB: DatabaseLike>(
    expr: &Expr,
    db: &DB,
    registry: &FunctionRegistry,
) -> Option<ClassifiedExpr> {
    if let Some((inner_expr, list)) = constant_in_list(expr) {
        if let Some(func_name) = extract_function_name(inner_expr) {
            if registry.is_role_threshold(&func_name) {
                if !function_has_current_user_arg(inner_expr, registry) {
                    return None;
                }

                let role_names = extract_role_names_from_in_list(list)?;
                if !role_names.is_empty() {
                    return Some(ClassifiedExpr {
                        pattern: PatternClass::P2RoleNameInList(RoleNameInList {
                            resource_column: role_threshold_resource_column(
                                inner_expr, &func_name, registry,
                            ),
                            function_name: registry.resolved_name(&func_name),
                            role_names,
                        }),
                        confidence: ConfidenceLevel::A,
                    });
                }
            }
        }
    }

    recognize_pg_has_role(expr, db, registry)
}

/// The column a role-threshold call passes as its resource.
///
/// The registry says which argument that is, so a call passing an expression rather than a
/// column answers `None` and the translation falls back to the schema.
fn role_threshold_resource_column(
    call: &Expr,
    function_name: &str,
    registry: &FunctionRegistry,
) -> Option<ColumnName> {
    let Some(FunctionSemantic::RoleThreshold {
        resource_param_index,
        ..
    }) = registry.get(function_name)
    else {
        return None;
    };
    let function = function_call(call)?;
    extract_column_name(positional_function_arg(function, *resource_param_index)?)
}

/// `pg_has_role`, answered from the schema's memberships.
///
/// The member names a role, never a person. The classifier has already read
/// `current_user` and its kin as the role's name, and the two-argument form asks about
/// the acting role, as `PostgreSQL` answers under `SET ROLE`. Both roles are then known,
/// so the call is a constant for every row and every request. A member or target the
/// schema never creates makes `PostgreSQL` raise, and an argument that is no literal is
/// not settled here, so either is refused.
fn recognize_pg_has_role<DB: DatabaseLike>(
    expr: &Expr,
    db: &DB,
    registry: &FunctionRegistry,
) -> Option<ClassifiedExpr> {
    use sqlparser::ast::FunctionArguments;

    let Expr::Function(func) = expr else {
        return None;
    };
    if builtin_function_name(func).as_deref() != Some("pg_has_role") {
        return None;
    }
    let FunctionArguments::List(arg_list) = &func.args else {
        return None;
    };
    let args: Vec<&Expr> = arg_list.args.iter().filter_map(function_arg_expr).collect();
    let refused = |reason: String| ClassifiedExpr {
        pattern: PatternClass::Unknown(UnclassifiedExpr {
            sql_text: expr.to_string(),
            reason,
        }),
        confidence: ConfidenceLevel::D,
    };

    let (member, role_expr, privilege_expr) = match args.as_slice() {
        [member, role_expr, privilege] => (string_literal(member)?, role_expr, privilege),
        [role_expr, privilege] => {
            match role_name(
                registry,
                RoleKeyword::Acting,
                "pg_has_role's implicit current_user",
            ) {
                Ok(member) => (member, role_expr, privilege),
                Err(unnamed) => return Some(refused(unnamed.to_string())),
            }
        }
        _ => return None,
    };
    // The privilege decides which members the call admits, so a privilege the crate cannot
    // read is refused rather than taken for plain membership. A dump deparses both literals
    // with casts, `'editor'::name` and `'MEMBER'::text`, which the reader peels.
    let privilege = match RolePrivilege::parse(&string_literal(privilege_expr)?)? {
        RolePrivilege::Member => sql_traits::traits::RolePrivilege::Member,
        RolePrivilege::Usage => sql_traits::traits::RolePrivilege::Usage,
        RolePrivilege::SetRole => sql_traits::traits::RolePrivilege::Set,
        RolePrivilege::AdminOption => sql_traits::traits::RolePrivilege::Admin,
    };
    let target = string_literal(role_expr)?;
    // `pg_has_role` looks a name up as written, without folding its case.
    let (Some(member_role), Some(target_role)) = (db.role(&member), db.role(&target)) else {
        return Some(refused(format!(
            "pg_has_role asks about role '{member}' and role '{target}', and the schema \
             does not create both, so PostgreSQL raises"
        )));
    };
    Some(ClassifiedExpr {
        pattern: PatternClass::P10ConstantBool(ConstantBool {
            value: member_role.has_role(target_role, privilege, db),
        }),
        confidence: ConfidenceLevel::A,
    })
}

/// Every element as a role literal, or `None` when any element is not one.
///
/// A non-literal element is a per-row grant the literals cannot stand in for, so
/// keeping only the literals would translate a subset of the policy and report it
/// as faithful.
fn extract_role_names_from_in_list(list: &[Expr]) -> Option<Vec<String>> {
    list.iter()
        .map(|e| {
            // A dump deparses list elements with casts, which change no value here.
            if let Expr::Value(v) = unwrap_cast_or_nested(e) {
                return match &v.value {
                    Value::SingleQuotedString(s) => Some(s.clone()),
                    Value::Number(n, _) => Some(n.clone()),
                    _ => None,
                };
            }
            None
        })
        .collect()
}

/// `x IN (a, b)` and its dumped spelling `x = ANY (ARRAY[a, b])`, one
/// expression with two spellings. Negated lists refuse elsewhere.
pub(super) fn constant_in_list(expr: &Expr) -> Option<(&Expr, &[Expr])> {
    match expr {
        Expr::In {
            expr,
            target: InTarget::List(list),
            negated: false,
            global: false,
        } => Some((expr, list)),
        Expr::AnyOp {
            left,
            compare_op: BinaryOperator::Eq,
            right,
            is_some: false,
        } => match unwrap_cast_or_nested(right) {
            Expr::Array(array) => Some((left, &array.elem)),
            _ => None,
        },
        _ => None,
    }
}

/// Direct ownership check.
///
/// The caller is a setting or field the deployment declares as the caller, or a function
/// registered or inferred as the caller's accessor. A role keyword names a role, never a
/// person, and reaches this recognizer already read as that role's name.
pub fn recognize_p3<DB: DatabaseLike>(
    expr: &Expr,
    _db: &DB,
    registry: &FunctionRegistry,
) -> Option<ClassifiedExpr> {
    let Expr::BinaryOp {
        left,
        op: BinaryOperator::Eq,
        right,
    } = expr
    else {
        return None;
    };
    let (left, right) = (left.as_ref(), right.as_ref());

    // Either operand may carry the caller, and either may reach its column through a
    // COALESCE default, which `extract_column_name` alone does not see through.
    let caller = |expr: &Expr| reads_the_caller(expr, registry);
    let (col_name, column_side, accessor_side) = if let (Some(col), true) =
        (extract_column_name(left), caller(right))
    {
        (col, left, right)
    } else if let (true, Some(col)) = (caller(left), extract_column_name(right)) {
        (col, right, left)
    } else if let (Some(col), true) = (extract_column_name_through_coalesce(left), caller(right)) {
        (col, left, right)
    } else if let (true, Some(col)) = (caller(left), extract_column_name_through_coalesce(right)) {
        (col, right, left)
    } else {
        return None;
    };
    if caller_renaming_cast(accessor_side, &CastChain::default(), registry).is_some()
        || casts::row_renaming_cast(column_side).is_some()
    {
        return None;
    }

    // The fallback value of a COALESCE default takes part in the comparison.
    let confidence = if is_coalesce_wrapped(column_side) {
        ConfidenceLevel::B
    } else {
        ConfidenceLevel::A
    };
    Some(ClassifiedExpr {
        pattern: PatternClass::P3DirectOwnership(DirectOwnership { column: col_name }),
        confidence,
    })
}

/// Recognise "the caller is an element of an array column" in each spelling
/// `PostgreSQL` accepts: `caller = ANY (col)`, `col @> ARRAY[caller]`,
/// `ARRAY[caller] <@ col` and `ARRAY[caller] && col`.
///
/// Verified on `PostgreSQL` 18: the four agree on every row except an array holding
/// only NULL, where `= ANY` yields NULL and the others false. Both filter the row
/// out, so all four admit the same rows and translate alike.
pub fn recognize_array_patterns(
    expr: &Expr,
    registry: &FunctionRegistry,
) -> Option<ClassifiedExpr> {
    let column = array_membership_column(expr, registry)?;
    Some(ClassifiedExpr {
        pattern: PatternClass::P11ArrayMembership(ArrayMembership { column }),
        confidence: ConfidenceLevel::A,
    })
}

/// The array column whose elements the caller is tested against, if `expr` is one
/// of the four membership spellings.
///
/// The array side must resolve to a column: `= ANY (SELECT ...)` is membership
/// through a table, handled by the P4 recognizers, and treating its subquery as a
/// column would emit SQL naming a column that does not exist.
fn array_membership_column(expr: &Expr, registry: &FunctionRegistry) -> Option<ColumnName> {
    /// How the caller is written on its side of the operator.
    enum CallerForm {
        /// `= ANY` compares the caller itself.
        Direct,
        /// The containment and overlap spellings wrap it in a one-element array.
        Singleton,
    }

    let (form, caller_side, array_side) = match expr {
        Expr::AnyOp {
            left,
            compare_op: BinaryOperator::Eq,
            right,
            ..
        } => (CallerForm::Direct, left.as_ref(), right.as_ref()),
        Expr::BinaryOp {
            left,
            op: BinaryOperator::AtArrow,
            right,
        } => (CallerForm::Singleton, right.as_ref(), left.as_ref()),
        Expr::BinaryOp {
            left,
            op: BinaryOperator::ArrowAt,
            right,
        } => (CallerForm::Singleton, left.as_ref(), right.as_ref()),
        // `&&` is symmetric, so either side may hold the singleton.
        Expr::BinaryOp {
            left,
            op: BinaryOperator::PGOverlap,
            right,
        } => {
            if is_singleton_caller_element(left, registry) {
                (CallerForm::Singleton, left.as_ref(), right.as_ref())
            } else {
                (CallerForm::Singleton, right.as_ref(), left.as_ref())
            }
        }
        _ => return None,
    };

    let names_the_caller = match form {
        CallerForm::Direct => is_current_user_expr(caller_side, registry),
        CallerForm::Singleton => is_singleton_caller_element(caller_side, registry),
    };
    if !names_the_caller || casts::row_renaming_cast(array_side).is_some() {
        return None;
    }

    extract_column_name(unwrap_cast_or_nested(array_side))
}

/// Whether `expr` is a one-element array literal holding the caller, where a cast on the
/// array casts the caller too.
fn is_singleton_caller_element(expr: &Expr, registry: &FunctionRegistry) -> bool {
    let (array_casts, peeled) = CastChain::peeled(expr);
    let Expr::Array(array) = peeled else {
        return false;
    };
    let [only] = array.elem.as_slice() else {
        return false;
    };
    reads_the_caller(only, registry) && caller_renaming_cast(only, &array_casts, registry).is_none()
}

/// Recognise `data ->> 'owner' = caller`, the caller's identity stored in a jsonb
/// field, in either operand order and through casts.
///
/// Only a `->>` last hop qualifies: `->` yields `jsonb`, so `data -> 'owner'` compares
/// a JSON string (quotes included) rather than the text the caller is spelled with.
pub fn recognize_jsonb_field_ownership(
    expr: &Expr,
    registry: &FunctionRegistry,
) -> Option<ClassifiedExpr> {
    let Expr::BinaryOp {
        left,
        op: BinaryOperator::Eq,
        right,
    } = expr
    else {
        return None;
    };

    let (row_side, caller_side) = if reads_the_caller(right, registry) {
        (left, right)
    } else if reads_the_caller(left, registry) {
        (right, left)
    } else {
        return None;
    };
    if !is_current_user_expr(caller_side, registry) || casts::row_renaming_cast(row_side).is_some()
    {
        return None;
    }
    let (column, path) = jsonb_text_path(row_side)?;

    Some(ClassifiedExpr {
        pattern: PatternClass::P12JsonbFieldOwnership(JsonbFieldOwnership { column, path }),
        confidence: ConfidenceLevel::A,
    })
}

/// The `(column, key chain)` of a jsonb text extraction, or `None` if `expr` is not one.
fn jsonb_text_path(expr: &Expr) -> Option<(ColumnName, Vec<String>)> {
    let (base, path) = json_text_path(expr)?;
    Some((extract_column_name(base)?, path))
}

/// Peel an arrow chain into the value it reads, the key chain, and whether the last hop
/// rendered text.
///
/// The one place an arrow chain is walked, so a rule about it cannot be applied by one
/// reader and dropped by another. The terminator is reported rather than fixed, because
/// the two readers need opposite ones: a value comparison needs `->>`, whose text form
/// is what a column holds, while expanding an array needs `->`, since `jsonb_array_elements_text`
/// takes jsonb and `PostgreSQL` refuses the text `->>` would hand it.
fn json_path(expr: &Expr) -> Option<(&Expr, Vec<String>, bool)> {
    let Expr::BinaryOp { left, op, right } = unwrap_cast_or_nested(expr) else {
        return None;
    };
    let rendered_text = match op {
        BinaryOperator::LongArrow => true,
        BinaryOperator::Arrow => false,
        _ => return None,
    };

    // A jsonb key is a string. An integer index addresses an array element, which names
    // no field, so a non-string key refuses the whole path.
    let mut path = vec![string_literal(right)?];
    let mut node = unwrap_cast_or_nested(left);
    // Walk the `->` hops leading up to the last one, innermost key last.
    while let Expr::BinaryOp {
        left: inner,
        op: BinaryOperator::Arrow,
        right: key,
    } = node
    {
        path.push(string_literal(key)?);
        node = unwrap_cast_or_nested(inner);
    }
    path.reverse();

    Some((node, path, rendered_text))
}

/// A chain ending in `->>`, whose value is text.
fn json_text_path(expr: &Expr) -> Option<(&Expr, Vec<String>)> {
    match json_path(expr)? {
        (node, path, true) => Some((node, path)),
        _ => None,
    }
}

/// A chain ending in `->`, whose value is still jsonb.
fn json_value_path(expr: &Expr) -> Option<(&Expr, Vec<String>)> {
    match json_path(expr)? {
        (node, path, false) => Some((node, path)),
        _ => None,
    }
}

pub(super) use crate::parser::expr::string_literal;

/// Constant boolean policy.
pub fn recognize_p10_constant_bool<DB: DatabaseLike>(
    expr: &Expr,
    database: &DB,
    _registry: &FunctionRegistry,
) -> Option<ClassifiedExpr> {
    constant_bool_value(expr, database).map(|value| ClassifiedExpr {
        pattern: PatternClass::P10ConstantBool(ConstantBool { value }),
        confidence: ConfidenceLevel::A,
    })
}

/// Boolean flag check.
pub fn recognize_p6<DB: DatabaseLike>(
    expr: &Expr,
    database: &DB,
    registry: &FunctionRegistry,
) -> Option<ClassifiedExpr> {
    /// Pick confidence: A when the column is explicitly registered, B otherwise.
    ///
    /// Heuristic-only matches are capped at B because column names like `published`
    /// or `visible` commonly represent editorial state rather than access control;
    fn p6_confidence(col: &str, registry: &FunctionRegistry) -> ConfidenceLevel {
        if registry.is_confirmed_public_flag_column(col) {
            ConfidenceLevel::A
        } else {
            ConfidenceLevel::B
        }
    }

    if let Some((col_name, is_true)) = extract_boolean_column_equality(expr, database) {
        if is_true && is_public_flag_column_name(col_name.as_str()) {
            return Some(ClassifiedExpr {
                pattern: PatternClass::P6BooleanFlag(BooleanFlag {
                    column: col_name.clone(),
                    admits_null: false,
                }),
                confidence: p6_confidence(col_name.as_str(), registry),
            });
        }
        return None;
    }

    let (inner, admits_null) = match expr {
        Expr::IsTrue(inner) => (inner.as_ref(), false),
        Expr::IsNotFalse(inner) => (inner.as_ref(), true),
        Expr::Identifier(_) | Expr::CompoundIdentifier(_) => (expr, false),
        _ => return None,
    };
    let col_name = extract_column_name(inner)?;
    if !is_public_flag_column_name(col_name.as_str()) {
        return None;
    }
    Some(ClassifiedExpr {
        pattern: PatternClass::P6BooleanFlag(BooleanFlag {
            column: col_name.clone(),
            admits_null,
        }),
        confidence: p6_confidence(col_name.as_str(), registry),
    })
}

/// Negated public-flag check: not expressible as static `OpenFGA` tuples.
pub fn is_negated_boolean_flag<DB: DatabaseLike>(expr: &Expr, database: &DB) -> Option<String> {
    if let Some((col_name, value)) = extract_boolean_column_equality(expr, database) {
        if !value && is_public_flag_column_name(col_name.as_str()) {
            return Some(col_name.to_string());
        }
        return None;
    }

    match expr {
        Expr::IsFalse(inner) | Expr::IsNotTrue(inner) => {
            let col_name = extract_column_name(inner)?;
            if is_public_flag_column_name(col_name.as_str()) {
                return Some(col_name.to_string());
            }
            None
        }
        _ => None,
    }
}

fn extract_boolean_column_equality<DB: DatabaseLike>(
    expr: &Expr,
    database: &DB,
) -> Option<(ColumnName, bool)> {
    let Expr::BinaryOp {
        left,
        op: BinaryOperator::Eq,
        right,
    } = expr
    else {
        return None;
    };

    if let (Some(col), Some(value)) = (
        extract_column_name(left),
        constant_bool_value(right, database),
    ) {
        return Some((col, value));
    }
    if let (Some(value), Some(col)) = (
        constant_bool_value(left, database),
        extract_column_name(right),
    ) {
        return Some((col, value));
    }

    None
}

pub(crate) fn constant_bool_value<DB: DatabaseLike>(expr: &Expr, database: &DB) -> Option<bool> {
    let mut proofs = sql_traits::prelude::SemanticProofs::for_expression(
        expr,
        &sql_traits::prelude::ExpressionScope::Empty,
        database,
        sql_traits::prelude::IdentifierCase::AsWritten,
    )
    .ok()?;
    let evaluated = sqlparser_expr_eval::evaluate(
        expr,
        &sqlparser::dialect::PostgreSqlDialect {},
        &mut proofs.view(),
        &sqlparser_expr_eval::Guarantees::new(),
    )
    .ok()?;
    match evaluated.constant()? {
        sql_values::postgres::PgValue::Boolean(value) => Some(*value),
        _ => None,
    }
}

/// Whether the clause filters every row out whatever the data holds.
///
/// A qual that is not true rejects the row, so a constant false admits nothing, an `AND`
/// admits nothing as soon as either side does, and an `OR` only when both do. Answered from
/// the expression rather than from its classification, since a pattern graded `no_access`
/// may equally be one the crate could not translate, which says nothing about the database.
pub(crate) fn is_constantly_false<DB: DatabaseLike>(expr: &Expr, database: &DB) -> bool {
    if constant_bool_value(expr, database) == Some(false) {
        return true;
    }
    match unparenthesize(expr) {
        Expr::BinaryOp {
            left,
            op: BinaryOperator::And,
            right,
        } => is_constantly_false(left, database) || is_constantly_false(right, database),
        Expr::BinaryOp {
            left,
            op: BinaryOperator::Or,
            right,
        } => is_constantly_false(left, database) && is_constantly_false(right, database),
        _ => false,
    }
}

/// Function name called by `expr`, preserving qualification and quoting.
pub fn extract_function_name(expr: &Expr) -> Option<String> {
    function_call(expr).map(|function| function.name.to_string())
}

/// Names of every function `expr` calls that does not identify the caller, as the
/// registry spells them, in source order, deduplicated. A schema-qualified call keeps its
/// schema, so the registry answers for the function the call reaches.
///
/// Unlike [`extract_function_name`] this descends into operands and subqueries, so
/// it answers for diagnosis rather than recognition. Widening `extract_function_name`
/// instead would let P1 and P2 match a role function buried under an unrelated call.
/// The skip runs on the node so `is_current_user_expr` stays the only predicate that
/// decides what identifies the caller, keyword shape included. A constructor is not a
/// call either, so `ARRAY(subquery)` is left to [`subquery_set_constructors`].
pub(crate) fn called_function_names(expr: &Expr, registry: &FunctionRegistry) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let _ = crate::visit::visit_expressions(expr, |node| {
        if let Expr::Function(func) = node {
            if !is_current_user_expr(node, registry) && !takes_a_subquery(func) {
                let name = registry.resolved_name(&func.name.to_string());
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        core::ops::ControlFlow::<()>::Continue(())
    });
    names
}

/// Why each call in `expr` to a function no body reads does not translate, in source
/// order, deduplicated. A declared role accessor is read by its body, so one the schema
/// does not define is refused for that, a body selecting what a function returns names why
/// that output reads as no declared setting, and any other body the schema gives is blamed
/// for being neither a role keyword nor one declared setting, which is all a call compared
/// with a value is read as.
pub(crate) fn unread_function_calls(expr: &Expr, registry: &FunctionRegistry) -> Vec<String> {
    let mut reasons: Vec<String> = Vec::new();
    let _ = crate::visit::visit_expressions(expr, |node| {
        if let Expr::Function(func) = node {
            let name = func.name.to_string();
            let reason = if registry.is_undefined_role_accessor(&name) {
                Some(format!(
                    "'{name}' is declared a role accessor, which is read by its body, and \
                     the schema does not define it"
                ))
            } else {
                match registry.unread_body(&name) {
                    Some(UnreadBody::Output(refusal)) => {
                        Some(format!("The body of '{name}' {refusal}"))
                    }
                    Some(UnreadBody::Unrecognized) => Some(format!(
                        "The body of '{name}' is neither a role keyword nor one declared \
                         setting nor a fallback across them, which is all a call compared \
                         with a value is read as"
                    )),
                    None => None,
                }
            };
            if let Some(reason) = reason.filter(|reason| !reasons.contains(reason)) {
                reasons.push(reason);
            }
        }
        core::ops::ControlFlow::<()>::Continue(())
    });
    reasons
}

/// Normalized names of every set constructor in `expr`, in source order, deduplicated.
///
/// `ARRAY(subquery)` parses as a function, so without this the blame names a registry
/// entry an operator cannot create.
pub(crate) fn subquery_set_constructors(expr: &Expr) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let _ = crate::visit::visit_expressions(expr, |node| {
        if let Expr::Function(func) = node {
            if takes_a_subquery(func) {
                let name = folded_function_name(func)
                    .unwrap_or_else(|| sql_traits::utils::last_str(&func.name).to_string());
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        core::ops::ControlFlow::<()>::Continue(())
    });
    names
}

/// Whether the node is a constructor spelled like a call. Under the `PostgreSQL` dialect
/// only `ARRAY(subquery)` parses this way, since a real call's arguments are a list, so
/// this never claims a user defined function that happens to be named `array`.
fn takes_a_subquery(func: &sqlparser::ast::Function) -> bool {
    matches!(func.args, FunctionArguments::Subquery(_))
}

/// The query a quantified comparison reads its set from, `(SELECT ...)` or
/// `ARRAY(SELECT ...)`.
pub(crate) fn set_query(set: &Expr) -> Option<&Query> {
    match set {
        Expr::Subquery(query) => Some(query),
        Expr::Function(constructor) => match &constructor.args {
            FunctionArguments::Subquery(query) => Some(query),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `column` of `table` holds arrays once its domains are read through, `None`
/// where `table` has no such column.
pub(crate) fn column_holds_arrays<DB: DatabaseLike>(
    table: &DB::Table,
    db: &DB,
    column: &str,
) -> Option<bool> {
    let mut stored = table
        .columns(db)
        .ok()?
        .find(|candidate| candidate.stored_column_name() == column)?
        .data_type(db);
    while let Some(base) = stored.base_type(db) {
        stored = base;
    }
    Some(stored.array_dimensions(db).is_some())
}

/// Spellings of every operator in `expr` that no recognizer knows how to translate,
/// in source order, deduplicated.
///
/// A jsonb or array operator carries no function to blame, so without this the reason
/// names nothing at all. Comparison and boolean operators are omitted: a clause that
/// translates uses them too, so naming them would point at the wrong half.
pub(crate) fn unrecognized_operators(expr: &Expr) -> Vec<String> {
    let mut ops: Vec<String> = Vec::new();
    let _ = crate::visit::visit_expressions(expr, |node| {
        if let Expr::BinaryOp { op, .. } = node {
            if !operator_is_ordinary(op) {
                let spelling = op.to_string();
                if !ops.contains(&spelling) {
                    ops.push(spelling);
                }
            }
        }
        core::ops::ControlFlow::<()>::Continue(())
    });
    ops
}

/// Whether `op` is a comparison or boolean connective, which says nothing about why a
/// clause failed to translate.
fn operator_is_ordinary(op: &BinaryOperator) -> bool {
    matches!(
        op,
        BinaryOperator::Eq
            | BinaryOperator::NotEq
            | BinaryOperator::Gt
            | BinaryOperator::GtEq
            | BinaryOperator::Lt
            | BinaryOperator::LtEq
            | BinaryOperator::And
            | BinaryOperator::Or
    )
}

/// to a current-user expression.
///
/// Used by the P1/P2 recognizers to guard against false positives where a
/// role-threshold function is called with non-user arguments, e.g.
fn function_has_current_user_arg(expr: &Expr, registry: &FunctionRegistry) -> bool {
    use sqlparser::ast::FunctionArguments;
    let Expr::Function(func) = expr else {
        return false;
    };
    let FunctionArguments::List(arg_list) = &func.args else {
        return false;
    };
    arg_list
        .args
        .iter()
        .filter_map(function_arg_expr)
        .any(|e| is_current_user_expr(e, registry))
}

fn extract_integer_value(expr: &Expr) -> Option<i32> {
    match unwrap_cast_or_nested(expr) {
        Expr::Value(v) => match &v.value {
            Value::Number(n, _) => n.parse().ok(),
            _ => None,
        },
        // A sign is not a wrapper: it decides the value, so both are read here.
        Expr::UnaryOp {
            op: UnaryOperator::Plus,
            expr: inner,
        } => extract_integer_value(inner),
        Expr::UnaryOp {
            op: UnaryOperator::Minus,
            expr: inner,
        } => extract_integer_value(inner).map(|value| -value),
        _ => None,
    }
}

/// Split a conjunction into its leaves, seeing through the parentheses `pg_dump`
/// writes around every conjunct it deparses.
fn flatten_and_predicates<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    match unparenthesize(expr) {
        Expr::BinaryOp {
            left,
            op: BinaryOperator::And,
            right,
        } => {
            flatten_and_predicates(left, out);
            flatten_and_predicates(right, out);
        }
        leaf => out.push(leaf),
    }
}

fn extract_qualified_column(expr: &Expr) -> Option<(Option<String>, ColumnName)> {
    match expr {
        Expr::Identifier(id) => Some((None, ColumnName::from_stored(stored_ident_name(id)))),
        Expr::CompoundIdentifier(parts) => match parts.as_slice() {
            [.., qualifier, last] => Some((
                Some(stored_ident_name(qualifier).into_owned()),
                ColumnName::from_stored(stored_ident_name(last)),
            )),
            _ => None,
        },
        _ => None,
    }
}

/// One read of a request value, with the node it bottoms out at, the field path taken out
/// of it, and the casts written around it.
///
/// One traversal, under parentheses, casts, a scalar subquery that is only its
/// projection, and an arrow chain, so the name, the setting key, the field path and the
/// casts an expression carries can never disagree about which read they describe.
pub(crate) struct AccessorRead<'e> {
    /// The accessor itself, a call, a keyword or a `current_setting`.
    pub(crate) root: &'e Expr,
    /// The field path taken out of the accessor's value, empty for the value itself.
    pub(crate) path: Vec<String>,
    /// Every cast between the accessor and the compared value, outermost first. The parse
    /// into `json` an arrow needs is structure and is left out.
    pub(crate) casts: CastChain,
}

/// The read `expr` makes, ending on `->>` or on no arrow at all.
pub(crate) fn accessor_read(expr: &Expr) -> Option<AccessorRead<'_>> {
    accessor_read_ending(expr, PathEnd::Text)
}

/// As [`accessor_read`], for a chain whose last hop is `->` and so is still jsonb.
/// Expanding a jsonb array needs that, since `->>` renders the array as text and
/// `PostgreSQL` refuses to expand text.
pub(crate) fn accessor_value_read(expr: &Expr) -> Option<AccessorRead<'_>> {
    accessor_read_ending(expr, PathEnd::JsonValue)
}

/// Which arrow the caller's read is allowed to end on.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PathEnd {
    /// `->>`, whose value is the text a column holds.
    Text,
    /// `->`, whose value is still jsonb.
    JsonValue,
}

fn accessor_read_ending(expr: &Expr, end: PathEnd) -> Option<AccessorRead<'_>> {
    let (mut casts, peeled) = CastChain::peeled(expr);
    let mut read = match peeled {
        // `(SELECT auth.uid())`, and only that: a subquery reading a table or carrying a
        // clause that can empty its result is a conjunct in disguise, and the pattern
        // keeps only a column name, so whatever it gates would vanish from the model.
        Expr::Subquery(query) => {
            let [SelectItem::UnnamedExpr(inner) | SelectItem::ExprWithAlias { expr: inner, .. }] =
                projected_select(query)?.projection.as_slice()
            else {
                return None;
            };
            accessor_read_ending(inner, end)?
        }
        other => {
            let hop = match end {
                PathEnd::Text => json_text_path(other),
                PathEnd::JsonValue => json_value_path(other),
            };
            match hop {
                // Every hop below the last is `->`, so the walk continues on that end.
                Some((base, mut path)) => {
                    let mut base = accessor_read_ending(base, PathEnd::JsonValue)?;
                    base.path.append(&mut path);
                    base.casts = base.casts.without_json_parse();
                    base
                }
                None => AccessorRead {
                    root: other,
                    path: Vec::new(),
                    casts: CastChain::default(),
                },
            }
        }
    };
    casts.extend(read.casts);
    read.casts = casts;
    Some(read)
}

/// The node an accessor expression bottoms out at, refusing a field taken out of it.
///
/// A field pulled out of the value is not the value: `sub` inside a token is an identity,
/// and so is `tenant`, and nothing in the expression says which of them the caller is.
/// Name a key holding the identity itself instead.
fn accessor_root(expr: &Expr) -> Option<&Expr> {
    accessor_read(expr)
        .filter(|read| read.path.is_empty())
        .map(|read| read.root)
}

fn current_user_accessor_name(expr: &Expr) -> Option<String> {
    match accessor_root(expr)? {
        Expr::Function(func) => Some(func.name.to_string()),
        Expr::Identifier(ident) => ident
            .quote_style
            .is_none()
            .then(|| ident.value.to_ascii_lowercase()),
        _ => None,
    }
}

/// The declared caller source `read` reads, either a setting the deployment declares as
/// the caller read inline, or a field of a JSON setting it declares as the caller, read
/// inline or through a wrapper whose whole body reads the setting.
///
/// A wrapper returning the whole caller setting names the caller only once its body has
/// been read as an accessor, which checks what it returns and how it runs, so it is not
/// accepted here.
pub(super) fn caller_source<'r>(
    read: &AccessorRead<'_>,
    registry: &'r FunctionRegistry,
) -> Option<&'r DeclaredSource> {
    let key = match current_setting_literal_key(read.root) {
        Some(key) => key,
        None if !read.path.is_empty() => session::setting_key_read_by(read.root, registry)?,
        None => return None,
    };
    registry.sources().caller(&key, &read.path)
}

/// The read `expr` makes, seen through `NULLIF(<read>, '')` around the whole read of a
/// caller a request may leave unset, with every cast around and inside the wrap,
/// outermost first.
///
/// A request carrying such a caller never sends `''`, so the wrap turns only the unset
/// readings into `NULL` and the wrapped read names the caller the bare one does. On a
/// caller every request sets `''` is a caller the wrap would hide, and so is a field's
/// `''`, so either read stays the wrap.
fn caller_read_of<'e>(expr: &'e Expr, registry: &FunctionRegistry) -> Option<AccessorRead<'e>> {
    let read = accessor_read(expr)?;
    let Expr::Function(function) = read.root else {
        return Some(read);
    };
    if !read.path.is_empty() || !empty_sentinel_nullif(function) {
        return Some(read);
    }
    let inner = accessor_read(positional_function_arg(function, 0)?)?;
    if !inner.path.is_empty()
        || caller_source(&inner, registry).is_none_or(|source| !source.may_be_unset())
    {
        return Some(read);
    }
    let mut casts = read.casts;
    casts.extend(inner.casts);
    Some(AccessorRead { casts, ..inner })
}

/// Whether `expr` reads a source the deployment declares as the caller.
fn reads_declared_caller(expr: &Expr, registry: &FunctionRegistry) -> bool {
    caller_read_of(expr, registry).is_some_and(|read| caller_source(&read, registry).is_some())
}

/// The cast on `expr`'s read of the caller that can rename the caller, inside the casts
/// `outer` already found around it.
///
/// A cast is proven by the type the deployment declares the caller canonical for, or for
/// an accessor function by the type it returns, which a cast to that same type cannot
/// change.
fn caller_renaming_cast(
    expr: &Expr,
    outer: &CastChain,
    registry: &FunctionRegistry,
) -> Option<String> {
    let read = caller_read_of(expr, registry)?;
    let declared = caller_source(&read, registry)
        .and_then(DeclaredSource::canonical_type)
        .or_else(|| accessor_return_type(read.root, registry).map(str::to_string));
    outer
        .renaming(declared.as_deref())
        .or_else(|| read.casts.renaming(declared.as_deref()))
        .map(str::to_string)
}

/// The type an accessor function the registry knows returns.
fn accessor_return_type<'r>(root: &Expr, registry: &'r FunctionRegistry) -> Option<&'r str> {
    let Expr::Function(function) = root else {
        return None;
    };
    match registry.get(&function.name.to_string())? {
        FunctionSemantic::CurrentUserAccessor { returns } => Some(returns.as_str()),
        _ => None,
    }
}

/// Peel parentheses, which the parse has already resolved into tree shape and which
/// therefore say nothing about what an expression means. A cast is left in place: it
/// changes the value, and a leaf that reaches generated SQL has to keep it.
pub(crate) fn unparenthesize(mut expr: &Expr) -> &Expr {
    while let Expr::Nested(inner) = expr {
        expr = inner.as_ref();
    }
    expr
}
/// Whether `expr` is a keyword naming the acting role, which the classifier reads as that
/// role's name before any recognizer runs. A recognizer called directly can still meet
/// one, and must never take it for a column.
fn is_sql_current_user_keyword_expr(expr: &Expr) -> bool {
    match accessor_root(expr) {
        Some(Expr::Identifier(ident)) => {
            ident.quote_style.is_none() && is_current_user_keyword_name(&ident.value)
        }
        Some(Expr::Function(func)) => {
            parse_target(&func.name.to_string()).is_some_and(|target| target.schema().is_none())
                && matches!(func.args, FunctionArguments::None)
                && folded_function_name(func)
                    .is_some_and(|name| is_current_user_keyword_name(&name))
        }
        _ => false,
    }
}

/// For `caller IS NOT NULL`, whether every request passes it, its read neither `NULL` for a
/// request carrying no caller nor hiding a caller behind `NULLIF(_, '')`.
///
/// The same test on a row column is a filter of its own and is not this.
pub(crate) fn caller_presence(expr: &Expr, registry: &FunctionRegistry) -> Option<bool> {
    let Expr::IsNotNull { expr: inner, .. } = unparenthesize(expr) else {
        return None;
    };
    is_current_user_expr(inner, registry).then(|| {
        !may_read_unset_caller(inner, registry) && refused_emptied_reads(inner, registry).is_empty()
    })
}

/// Whether `read` may read a caller a request leaves unset. An accessor's body reads some
/// caller the deployment declares, so any declared caller a request may leave unset may be
/// the one it reads.
pub(super) fn may_read_unset_caller(read: &Expr, registry: &FunctionRegistry) -> bool {
    match caller_read_of(read, registry).and_then(|read| caller_source(&read, registry)) {
        Some(source) => source.may_be_unset(),
        None => registry
            .sources()
            .iter()
            .any(|source| source.is_caller() && source.may_be_unset()),
    }
}

/// Whether `expr` is the caller, read so that the value compared is the value sent.
pub(crate) fn is_current_user_expr(expr: &Expr, registry: &FunctionRegistry) -> bool {
    reads_the_caller(expr, registry)
        && caller_renaming_cast(expr, &CastChain::default(), registry).is_none()
}

/// Whether `expr` reads the caller, whatever casts it is written under.
fn reads_the_caller(expr: &Expr, registry: &FunctionRegistry) -> bool {
    reads_declared_caller(expr, registry)
        || current_user_accessor_name(expr)
            .is_some_and(|name| registry.is_current_user_accessor(&name))
}

#[cfg(test)]
mod tests;
