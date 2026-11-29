//! One column of the row compared unequal with the caller.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;

use sqlparser::ast::{BinaryOperator, Expr};

use super::{
    caller_read_of, caller_renaming_cast, caller_source, casts, reads_the_caller, session,
};
use crate::classifier::function_registry::{DeclaredSource, FunctionRegistry};
use crate::classifier::patterns::{ClassifiedExpr, PatternClass, RequestValueAbsent};
use crate::parser::expr::{extract_column_name, CastChain};
use crate::types::ColumnName;

/// `<column> IS DISTINCT FROM <caller>` or `<column> <> <caller>`, which keeps the rows
/// whose column names someone other than the caller.
#[derive(Debug)]
pub(crate) struct UnequalCaller<'r> {
    /// The column of the guarded row compared with the caller.
    pub(crate) column: ColumnName,
    /// Whether the comparison is `IS DISTINCT FROM`, which reads `NULL` as a value.
    pub(crate) null_safe: bool,
    /// The caller a request may leave unset, which the read reads as `NULL` there, absent
    /// where every request carries a caller.
    pub(crate) unset_caller: Option<&'r DeclaredSource>,
}

impl UnequalCaller<'_> {
    /// Whether a row holding `NULL` in the column is hidden from some request. `<>` hides it
    /// from every one, and `IS DISTINCT FROM` from a request carrying no caller.
    pub(crate) fn hides_null_rows(&self) -> bool {
        !self.null_safe || self.unset_caller.is_some()
    }

    /// The request test every row needs beside its column naming someone else, the request
    /// carrying the caller where `<>` compares `NULL` with a caller a request left unset.
    pub(crate) fn gate(&self) -> Option<ClassifiedExpr> {
        if self.null_safe {
            return None;
        }
        let source = self.unset_caller?;
        Some(ClassifiedExpr {
            confidence: session::grade(source),
            pattern: PatternClass::P28RequestValueAbsent(RequestValueAbsent {
                source: source.clone(),
                negated: true,
            }),
        })
    }
}

/// Why a caller inequality does not translate.
#[derive(Debug, thiserror::Error)]
pub(crate) enum UnequalCallerRefusal {
    #[error(
        "'{read}' reads a caller a request may leave unset without NULLIF(..., ''), so an \
         unset caller reads as the '' a pooled connection holds, which equals a row holding \
         '' and raises where the read is cast, while the model reads it as NULL"
    )]
    ReadBare { read: String },
    #[error(
        "'{read}' reads a caller a request may leave unset through current_setting without \
         missing_ok, which raises 42704 where a request never set it, while the model reads \
         it as NULL"
    )]
    RaisesWhenUnset { read: String },
}

/// Recognize `<column> IS DISTINCT FROM <caller>` and `<column> <> <caller>`, in either
/// operand order, the caller read as [`super::recognize_p3`] reads it.
///
/// A read of a caller a request may leave unset has to go through `NULLIF(<read>, '')`,
/// inline or in an accessor's body, which reads both unset states as `NULL`.
///
/// `None` where the expression has another shape, a cast on either side can rename a
/// value, or the column is reached through a function.
pub(crate) fn recognize_unequal_caller<'r>(
    expr: &Expr,
    registry: &'r FunctionRegistry,
) -> Option<Result<UnequalCaller<'r>, UnequalCallerRefusal>> {
    let (left, right, null_safe) = match expr {
        Expr::BinaryOp {
            left,
            op: BinaryOperator::NotEq,
            right,
        } => (left.as_ref(), right.as_ref(), false),
        Expr::IsDistinctFrom(left, right) => (left.as_ref(), right.as_ref(), true),
        _ => return None,
    };
    let caller = |expr: &Expr| reads_the_caller(expr, registry);
    let (column, column_side, read) =
        if let (Some(column), true) = (extract_column_name(left), caller(right)) {
            (column, left, right)
        } else if let (true, Some(column)) = (caller(left), extract_column_name(right)) {
            (column, right, left)
        } else {
            return None;
        };
    if caller_renaming_cast(read, &CastChain::default(), registry).is_some()
        || casts::row_renaming_cast(column_side).is_some()
    {
        return None;
    }
    let unset_caller = if let Some(source) = session::emptied_caller(read, registry) {
        if session::raises_when_unset(read, registry) {
            return Some(Err(UnequalCallerRefusal::RaisesWhenUnset {
                read: read.to_string(),
            }));
        }
        Some(source)
    } else if may_read_unset_caller(read, registry) {
        return Some(Err(UnequalCallerRefusal::ReadBare {
            read: read.to_string(),
        }));
    } else {
        None
    };
    Some(Ok(UnequalCaller {
        column,
        null_safe,
        unset_caller,
    }))
}

/// Whether `read`, which reads the caller through no `NULLIF(_, '')`, may read one a
/// request leaves unset. An accessor's body reads some caller the deployment declares, so
/// any declared caller a request may leave unset may be the one it reads.
fn may_read_unset_caller(read: &Expr, registry: &FunctionRegistry) -> bool {
    match caller_read_of(read, registry).and_then(|read| caller_source(&read, registry)) {
        Some(source) => source.may_be_unset(),
        None => registry
            .sources()
            .iter()
            .any(|source| source.is_caller() && source.may_be_unset()),
    }
}
