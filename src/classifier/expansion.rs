//! Expanding a policy call to a declared single-expression `LANGUAGE sql`
//! function, so the documented workaround for policy self-recursion translates
//! from the dump alone.
//!
//! Every gate refuses by returning `Expansion::Refused`, which the classifier
//! turns into an [`crate::classifier::patterns::UnclassifiedExpr`] refusal, so a
//! body the expansion cannot prove falls closed rather than widening access.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use core::cell::{Cell, RefCell};
use core::ops::ControlFlow;

use sqlparser::ast::{
    helpers::attached_token::AttachedToken, Expr, Function, FunctionArg, FunctionArgExpr,
    FunctionArguments, FunctionCalledOnNull, FunctionSecurity, FunctionSetValue, Ident, ObjectName,
    ObjectNamePart, Query, TableFactor, Value, Visitor, VisitorMut,
};

use crate::classifier::function_registry::FunctionRegistry;
use crate::classifier::recognizers::{
    called_helper, query_binds_its_own_names, sole_projection, united_selects, unparenthesize,
    HelperSets,
};
use crate::parser::function_analyzer::{
    body_reads_effective_user, body_returned_value, body_single_projection, returned_value_type,
};
use crate::parser::names::{
    lookup_table, stored_ident_name, stored_identifier, stored_relation_name, table_has_column,
    table_identity, unquote_identifier,
};
use crate::parser::sql_parser::{DatabaseLike, FunctionLike, RoleLike, TableLike};
use crate::types::{ColumnName, TableId};

/// Expansions one classification may perform, bounding the work a schema can
/// demand: a body that doubles its calls per level is cut here rather than
/// growing geometrically under the depth limit alone.
const EXPANSION_BUDGET: u32 = 32;

/// What one classification has already expanded, beside the helper sets the
/// classification run shares.
///
/// The stack cuts call cycles by name, and it must survive the recognizer
/// re-entries into classification, so it rides beside the depth counter rather
/// than resetting with it.
pub struct ExpansionState<'run, 'db, DB: DatabaseLike> {
    in_flight: RefCell<Vec<String>>,
    /// Tables whose readability a walk of their policies is deciding, which a residual
    /// inside that walk cannot lean on.
    readability_in_flight: RefCell<Vec<TableId>>,
    budget: Cell<u32>,
    owner_reads: Cell<u32>,
    /// The sets of the declared helpers the run has answered, which every clause of the
    /// run reads.
    helper_sets: &'run HelperSets<'db, DB>,
}

impl<'run, 'db, DB: DatabaseLike> ExpansionState<'run, 'db, DB> {
    /// A fresh state, which is what one whole clause classification carries, reading
    /// helper sets from `helper_sets`.
    #[must_use]
    pub fn new(helper_sets: &'run HelperSets<'db, DB>) -> Self {
        Self {
            in_flight: RefCell::new(Vec::new()),
            readability_in_flight: RefCell::new(Vec::new()),
            budget: Cell::new(EXPANSION_BUDGET),
            owner_reads: Cell::new(0),
            helper_sets,
        }
    }

    /// The sets of the declared helpers the run has answered.
    pub(crate) fn helper_sets(&self) -> &'run HelperSets<'db, DB> {
        self.helper_sets
    }

    fn expanding(&self, name: &str) -> bool {
        self.in_flight.borrow().iter().any(|held| held == name)
    }

    /// Record that `name` is being expanded. Paired with [`ExpansionState::leave`].
    pub(crate) fn enter(&self, name: String) {
        self.in_flight.borrow_mut().push(name);
    }

    pub(crate) fn leave(&self) {
        self.in_flight.borrow_mut().pop();
    }

    /// Run `walk` deciding the readability of `table`, or [`None`] where a walk of the
    /// same table is already deciding it further up.
    pub(crate) fn deciding_readability<T>(
        &self,
        table: &TableId,
        walk: impl FnOnce() -> T,
    ) -> Option<T> {
        if self.readability_in_flight.borrow().contains(table) {
            return None;
        }
        self.readability_in_flight.borrow_mut().push(table.clone());
        let decided = walk();
        self.readability_in_flight.borrow_mut().pop();
        Some(decided)
    }

    /// True while a definer body whose reads provably bypass row level security
    /// is being classified, so a scan of the guarded table is the owner's read
    /// rather than the recursion `PostgreSQL` refuses to plan.
    pub(crate) fn reading_as_owner(&self) -> bool {
        self.owner_reads.get() > 0
    }

    pub(crate) fn enter_owner_read(&self) {
        self.owner_reads.set(self.owner_reads.get() + 1);
    }

    pub(crate) fn leave_owner_read(&self) {
        self.owner_reads.set(self.owner_reads.get() - 1);
    }

    fn take_budget(&self) -> bool {
        let left = self.budget.get();
        if left == 0 {
            return false;
        }
        self.budget.set(left - 1);
        true
    }
}

/// How a call to a declared function expands.
pub(crate) enum Expansion {
    /// The substituted body, ready to classify in the call's place.
    Body {
        /// The called function, as spelled in its declaration.
        function: String,
        /// The name `PostgreSQL` stores for it, which is what tells two declarations
        /// differing only by quoting apart on the expansion stack.
        identity: String,
        /// The body's table reads run as an owner `PostgreSQL` lets past those
        /// tables' policies.
        reads_bypass_rls: bool,
        /// Row columns that must be non-null before the body can return true.
        presence_columns: Vec<ColumnName>,
        /// The body with the call-site arguments substituted.
        expr: Box<Expr>,
        /// The type the expanded declaration returns, each row's for a set, lower case.
        returned: Option<String>,
    },
    /// The call names a declared function the expansion cannot prove, so the
    /// clause falls closed with this reason.
    Refused {
        /// Why the call is not expanded.
        reason: String,
    },
}

/// Where a call to a declared function stands, which decides the body it expands to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CallPosition {
    /// The whole clause, so the body is one boolean expression.
    Clause,
    /// One side of a comparison, so the call is the value its body returns, which is
    /// expanded only where the body selects rows of a table.
    Compared,
}

/// Expand `expr` when it is a call to a declared, unregistered `LANGUAGE sql` function,
/// bare or as the whole projection of a scalar subquery that keeps its one row.
///
/// At [`CallPosition::Clause`] the body is a single expression. At
/// [`CallPosition::Compared`] it is a query selecting rows of a table, which expands to
/// that query as a scalar subquery, or a query returning every row one call returns, which
/// expands to what that call expands to.
///
/// `None` means the expression is not such a call, and the caller's ordinary
/// blame path stands. At [`CallPosition::Compared`] that includes every call whose body
/// selects no table, directly or through the call it forwards to.
pub(crate) fn expand_function_call<DB: DatabaseLike>(
    expr: &Expr,
    db: &DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, '_, DB>,
    position: CallPosition,
) -> Option<Expansion> {
    let func = called_function(expr)?;
    let call = Call {
        name: &func.name,
        arguments: plain_arguments(func)?,
        definer: None,
    };
    expand_call(&call, db, registry, table, state, position)
}

/// The arguments of `func`, `None` where a window, filter, parameter list or argument
/// modifier makes it more than the plain call this expands.
fn plain_arguments(func: &Function) -> Option<&[FunctionArg]> {
    if func.over.is_some()
        || func.filter.is_some()
        || func.null_treatment.is_some()
        || !matches!(func.parameters, FunctionArguments::None)
        || !func.within_group.is_empty()
    {
        return None;
    }
    let FunctionArguments::List(arg_list) = &func.args else {
        return None;
    };
    if arg_list.duplicate_treatment.is_some() || !arg_list.clauses.is_empty() {
        return None;
    }
    Some(&arg_list.args)
}

/// A plain call to expand.
struct Call<'call, DB: DatabaseLike> {
    /// The function called.
    name: &'call ObjectName,
    /// Its arguments, as the caller spells them.
    arguments: &'call [FunctionArg],
    /// The `SECURITY DEFINER` function, with its name, whose body forwards its value to
    /// this call, so the call runs as that function's owner unless it is a definer itself.
    /// `None` for a call the policy makes.
    definer: Option<(&'call DB::Function, &'call str)>,
}

/// [`expand_function_call`] for the plain call `call`.
fn expand_call<DB: DatabaseLike>(
    call: &Call<'_, DB>,
    db: &DB,
    registry: &FunctionRegistry,
    table: &str,
    state: &ExpansionState<'_, '_, DB>,
    position: CallPosition,
) -> Option<Expansion> {
    let mut call_args = Vec::with_capacity(call.arguments.len());
    for arg in call.arguments {
        let FunctionArg::Unnamed(arg) = arg else {
            return None;
        };
        call_args.push(call_argument(arg, db, table)?);
    }

    let call_name = call.name.to_string();
    // A declaration wins: a registered semantic, or the standing owner-bound
    // refusal, is already how this call translates.
    if registry.get(&call_name).is_some() {
        return None;
    }
    let terminal = stored_relation_name(&call_name);
    if registry.is_owner_bound_accessor(&call_name) {
        return None;
    }

    let named: Vec<&DB::Function> = db
        .functions()
        .filter(|declared| call_matches_declared(call.name, *declared, db))
        .collect();
    let first_named = named.first()?;
    let function_name = registry.resolved_target_name(&first_named.target_name());
    let candidates: Vec<&DB::Function> = named
        .iter()
        .copied()
        .filter(|declared| declared.argument_names(db).count() == call_args.len())
        .collect();
    let function = match candidates.as_slice() {
        [only] => *only,
        _ if position == CallPosition::Compared => return None,
        [] => {
            return Some(refused(format!(
                "Function '{function_name}' is declared with a different argument count \
                 than this call passes, so the call is not the declared body"
            )))
        }
        _ => {
            return Some(refused(format!(
                "More than one declaration of '{function_name}' matches this call, so \
                 which body the call runs cannot be known"
            )))
        }
    };
    let body = call_body(function, db, &function_name, position)?;

    if state.expanding(&terminal) {
        return Some(refused(format!(
            "Expanding '{function_name}' reaches a call of itself, and the call cycle \
             is not translated"
        )));
    }
    if !state.take_budget() {
        return Some(refused(format!(
            "Expanding '{function_name}' exceeds the expansion budget for one clause, \
             so the remainder is not translated"
        )));
    }
    let (mut body, string_body) = match body {
        Ok(body) => body,
        Err(reason) => return Some(refused(reason.to_string())),
    };
    let bound = bound_names(&body);
    if let Some(name) = bound.iter().find(|name| {
        db.tables()
            .any(|table| table.stored_table_name() == name.as_str())
    }) {
        return Some(refused(format!(
            "The body of '{function_name}' binds '{name}' in a WITH, which also names a \
             table, so which of the two a reference reads cannot be told"
        )));
    }
    if string_body {
        let search_path = function_search_path(function);
        let mut qualify = QualifyStringBodyTables {
            db,
            search_path: &search_path,
            bound: &bound,
            failed: None,
        };
        let _ = crate::visit::walk_mut(&mut body, &mut qualify);
        if let Some(reason) = qualify.failed {
            return Some(refused(format!(
                "The body of '{function_name}' {reason}, so the call is not expanded"
            )));
        }
    }

    // The body runs as the owner of the definer it is, or else of the definer forwarding
    // to it.
    let own_definer = matches!(function.security_mode(), FunctionSecurity::Definer);
    let runs_as = if own_definer {
        Some((function, function_name.as_str()))
    } else {
        call.definer
    };
    if let Some((_, definer_name)) = runs_as {
        if body_reads_effective_user(
            &function
                .body()
                .map_or_else(|| body.to_string(), str::to_string),
        ) {
            return Some(refused(if own_definer {
                format!(
                    "Function '{function_name}' is SECURITY DEFINER and its body reads \
                     current_user, whose value is the owner's for every caller"
                )
            } else {
                format!(
                    "Function '{function_name}' runs as the owner of SECURITY DEFINER \
                     '{definer_name}', which forwards to it, and its body reads current_user, \
                     whose value is that owner's for every caller"
                )
            }));
        }
    }

    let mut scan = BodyScan {
        bound,
        ..BodyScan::default()
    };
    let _ = crate::visit::walk(&body, &mut scan);
    if let Some(shape) = scan.unmodeled_relation {
        return Some(refused(format!(
            "The body of '{function_name}' reads {shape}, a relation shape the \
             expansion does not model"
        )));
    }

    // Declared argument names, in position order, as PostgreSQL stores them.
    let named_args: Vec<(usize, String)> = function
        .stored_argument_names(db)
        .enumerate()
        .filter_map(|(index, name)| name.map(|name| (index, name.into_owned())))
        .collect();

    // Q6: a bare body name matching both an argument and a column of a table in
    // scope resolves to the column, silently, so the clause would compare the
    // column to itself and admit every row.
    for (_, stored_arg) in &named_args {
        let occurs_bare = scan
            .bare_idents
            .iter()
            .any(|ident| stored_ident_name(ident).as_ref() == stored_arg);
        if !occurs_bare {
            continue;
        }
        if let Some(table) = scan
            .tables
            .iter()
            .find(|table| table_has_column(db, table, stored_arg))
        {
            let table = lookup_table(db, table)
                .map(table_identity)
                .map_or_else(|| table.clone(), |table| table.to_string());
            return Some(refused(format!(
                "The body of '{function_name}' reads '{stored_arg}', which is both its \
                 argument and a column of '{table}', so PostgreSQL reads the column and \
                 the shadowed argument is silently unused"
            )));
        }
    }

    let mut reads_bypass_rls = false;
    if let Some((definer, definer_name)) = runs_as.filter(|_| !scan.tables.is_empty()) {
        let Ok(function_owner) = definer.owner(db) else {
            return Some(refused(format!(
                "The owner of '{definer_name}' cannot be read, so whether its reads \
                 bypass row level security cannot be known"
            )));
        };
        let owner_bypasses = owner_bypasses_rls(db, function_owner);
        for spelling in &scan.tables {
            let Some(table) = lookup_table(db, spelling) else {
                return Some(refused(format!(
                    "The body of '{function_name}' reads '{spelling}', which the schema \
                     does not declare"
                )));
            };
            if owner_bypasses {
                continue;
            }
            let Ok(table_owner) = table.owner(db) else {
                return Some(refused(format!(
                    "The owner of '{}' cannot be read, so whether \
                     '{function_name}' reads it unfiltered cannot be known",
                    table_identity(table)
                )));
            };
            if !owners_share_identity(db, function_owner, table_owner) {
                let owner = function_owner.map_or_else(
                    || "the schema principal".to_string(),
                    |owner| owner_identity(db, owner),
                );
                return Some(refused(format!(
                    "Function '{function_name}' runs as {owner}, which does not provably \
                     read '{}' unfiltered, so the rows its body counts cannot be \
                     known from the schema",
                    table_identity(table)
                )));
            }
            if table.has_forced_row_level_security(db) != Ok(false) {
                return Some(refused(format!(
                    "'{}' has FORCE ROW LEVEL SECURITY and '{function_name}' runs \
                     as its owner, which does not bypass row security, so the definer's own \
                     read of it is filtered and the self-referential shape recurses at runtime",
                    table_identity(table)
                )));
            }
        }
        reads_bypass_rls = true;
    }

    // A column argument substitutes as the policy table's own reference, since a
    // policy expression resolves a bare column against its table and the body's
    // subqueries would otherwise capture the name. A qualifier one of the body's
    // relations claims cannot be spelled from inside, so it refuses.
    let outer_parts = qualifier_idents(table);
    let outer_stored = stored_relation_name(table);
    let capture_prone = call_args.iter().any(|arg| match arg {
        CallArgument::WholeRow | CallArgument::Value(Expr::Identifier(_)) => {
            scan.scope_names.contains(&outer_stored)
        }
        CallArgument::Value(Expr::CompoundIdentifier(parts)) => {
            parts.first().is_some_and(|qualifier| {
                let qualifier = stored_ident_name(qualifier);
                scan.scope_names.iter().any(|name| *name == qualifier)
            })
        }
        CallArgument::Value(Expr::Value(_)) => false,
        // A computed argument carries the same hazards through its inner references.
        // A query-bearing one is left for the substitution loop's own refusal.
        CallArgument::Value(wrapped) => {
            !contains_query(wrapped) && {
                let columns = argument_columns(wrapped);
                (columns.has_bare_column && scan.scope_names.contains(&outer_stored))
                    || columns
                        .qualifiers
                        .iter()
                        .any(|qualifier| scan.scope_names.iter().any(|name| name == qualifier))
            }
        }
    });
    if capture_prone {
        return Some(refused(format!(
            "The body of '{function_name}' reads a relation named like the argument's \
             table, so the substituted reference would be captured by the body's own \
             scope"
        )));
    }
    let mut replacements: Vec<Expr> = Vec::with_capacity(call_args.len());
    for arg in &call_args {
        let replacement = match arg {
            CallArgument::WholeRow => Expr::QualifiedWildcard(
                ObjectName::from(outer_parts.clone()),
                AttachedToken::empty(),
            ),
            CallArgument::Value(Expr::Identifier(column)) => {
                let mut parts = outer_parts.clone();
                parts.push(column.clone());
                Expr::CompoundIdentifier(parts)
            }
            CallArgument::Value(arg @ (Expr::CompoundIdentifier(_) | Expr::Value(_))) => {
                Expr::clone(arg)
            }
            CallArgument::Value(wrapped) => {
                let Some(qualified) = qualify_argument_columns(wrapped, &outer_parts) else {
                    return Some(refused(format!(
                        "Argument '{wrapped}' of '{function_name}' contains a subquery, \
                         whose scopes cannot be told apart from the policy's"
                    )));
                };
                Expr::Nested(Box::new(qualified))
            }
        };
        replacements.push(replacement);
    }

    let null_short_circuits = !matches!(
        function.null_input_behavior(),
        FunctionCalledOnNull::CalledOnNullInput
    );
    let mut presence_columns = Vec::new();
    let mut has_null_literal = false;
    if null_short_circuits {
        for arg in &call_args {
            // A row a policy reads is never `NULL` itself, so passing it whole
            // short-circuits nothing.
            let CallArgument::Value(arg) = arg else {
                continue;
            };
            if let Some(column) = call_argument_column(arg, table) {
                if !presence_columns.contains(&column) {
                    presence_columns.push(column);
                }
                continue;
            }
            match arg {
                Expr::Value(value) if matches!(value.value, Value::Null) => {
                    has_null_literal = true;
                }
                Expr::Value(value) if !matches!(value.value, Value::Placeholder(_)) => {}
                _ => {
                    return Some(refused(format!(
                        "Function '{function_name}' has a null input contract, but argument \
                         '{arg}' is not a column or literal whose nullability can be preserved"
                    )))
                }
            }
        }
    }

    let mut substituted = body;
    let mut rewrite = Substitute {
        replacements: &replacements,
        named_args: &named_args,
        function_terminal: &terminal,
        scope_names: &scan.scope_names,
        failed: None,
    };
    let _ = crate::visit::walk_mut(&mut substituted, &mut rewrite);
    if let Some(reason) = rewrite.failed {
        return Some(refused(format!(
            "The body of '{function_name}' {reason}, so the call is not expanded"
        )));
    }
    if has_null_literal {
        if position == CallPosition::Compared {
            return Some(refused(format!(
                "Function '{function_name}' is STRICT and this call passes NULL, so it \
                 returns NULL and the comparison never holds"
            )));
        }
        substituted = Expr::Value(Value::Boolean(false).into());
        presence_columns.clear();
    }

    let returned = function
        .return_type_name(db)
        .map(|declared| returned_value_type(&declared));
    if position == CallPosition::Compared {
        if let Some((forwarded_name, forwarded_arguments)) = forwarded_call(&substituted) {
            if string_body && forwarded_name.0.len() == 1 {
                return Some(refused(format!(
                    "The body of '{function_name}' calls '{forwarded_name}' without a schema, \
                     which the expansion does not resolve through its search_path"
                )));
            }
            // The forwarded call expands under this one's name, so a cycle back to it is
            // cut as one.
            state.enter(terminal.clone());
            let forwarded = expand_call(
                &Call {
                    name: forwarded_name,
                    arguments: forwarded_arguments,
                    definer: runs_as,
                },
                db,
                registry,
                table,
                state,
                position,
            );
            state.leave();
            return match forwarded? {
                refusal @ Expansion::Refused { .. } => Some(refusal),
                Expansion::Body {
                    function: callee,
                    reads_bypass_rls,
                    presence_columns: forwarded_presence,
                    expr,
                    returned: forwarded_returned,
                    ..
                } => {
                    if forwarded_returned != returned {
                        let declared = |returned: Option<String>| {
                            returned.unwrap_or_else(|| "no declared type".to_string())
                        };
                        return Some(refused(format!(
                            "Function '{function_name}' returns {} and forwards '{callee}', \
                             which returns {}, so PostgreSQL converts the value the lookup \
                             selects before the comparison reads it",
                            declared(returned),
                            declared(forwarded_returned)
                        )));
                    }
                    for column in forwarded_presence {
                        if !presence_columns.contains(&column) {
                            presence_columns.push(column);
                        }
                    }
                    Some(Expansion::Body {
                        function: function_name,
                        identity: terminal,
                        reads_bypass_rls,
                        presence_columns,
                        expr,
                        returned,
                    })
                }
            };
        }
    }

    Some(Expansion::Body {
        function: function_name,
        identity: terminal,
        reads_bypass_rls,
        presence_columns,
        expr: Box::new(substituted),
        returned,
    })
}

fn refused(reason: String) -> Expansion {
    Expansion::Refused { reason }
}

/// What one argument of an expanded call passes.
enum CallArgument<'call> {
    /// The guarded row whole, spelled by the table's name or as the `orders.*` that
    /// `PostgreSQL` stores for it.
    WholeRow,
    /// Any other value, read in the policy's scope.
    Value(&'call Expr),
}

/// What `arg` passes, or `None` where it is no plain value of the policy's scope.
///
/// A bare name reads the guarded table's column before the row itself, as `PostgreSQL`
/// resolves it.
fn call_argument<'call, DB: DatabaseLike>(
    arg: &'call FunctionArgExpr,
    db: &DB,
    table: &str,
) -> Option<CallArgument<'call>> {
    let relation = match arg {
        FunctionArgExpr::QualifiedWildcard(relation)
        | FunctionArgExpr::Expr(Expr::QualifiedWildcard(relation, _)) => relation,
        FunctionArgExpr::Expr(Expr::Identifier(name))
            if names_policy_table([name], table)
                && !table_has_column(db, table, &stored_ident_name(name)) =>
        {
            return Some(CallArgument::WholeRow);
        }
        FunctionArgExpr::Expr(value) => return Some(CallArgument::Value(value)),
        FunctionArgExpr::Wildcard | FunctionArgExpr::WildcardWithOptions(_) => return None,
    };
    names_policy_table(relation.0.iter().map(object_name_part_ident), table)
        .then_some(CallArgument::WholeRow)
}

/// Why the body of a declared function is not read as the value a call to it returns.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
enum BodyRefusal {
    #[error(
        "Function '{function}' is LANGUAGE {language}, and only a single-expression \
         LANGUAGE sql body expands"
    )]
    Language { function: String, language: String },
    #[error(
        "Function '{function}' declares no language, and only a single-expression \
         LANGUAGE sql body expands"
    )]
    NoLanguage { function: String },
    #[error("The body of '{function}' does not parse back ({error}), so the call is not expanded")]
    Unparsable { function: String, error: String },
    #[error(
        "Function '{function}' has no single-expression SELECT body, so the call is not \
         expanded"
    )]
    NoSingleExpression { function: String },
    #[error("Function '{function}' has no readable body, so the call is not expanded")]
    Unreadable { function: String },
}

/// The body a call at `position` expands to, and whether it was read from the body's text
/// rather than bound at creation.
///
/// `None` where a compared call's body neither selects a table nor forwards every row of
/// one call, which leaves the call to the blame the comparison already earns.
fn call_body<DB: DatabaseLike>(
    function: &DB::Function,
    db: &DB,
    function_name: &str,
    position: CallPosition,
) -> Option<Result<(Expr, bool), BodyRefusal>> {
    let compared = position == CallPosition::Compared;
    let function_name = || function_name.to_string();
    match function.stored_language().as_deref() {
        Some("sql") => {}
        _ if compared => return None,
        Some(_) => {
            return Some(Err(BodyRefusal::Language {
                function: function_name(),
                language: function.language().unwrap_or("unknown").to_string(),
            }))
        }
        None => {
            return Some(Err(BodyRefusal::NoLanguage {
                function: function_name(),
            }))
        }
    }
    let body = match (function.body_expression(db), function.body()) {
        (Err(error), _) => Err(BodyRefusal::Unparsable {
            function: function_name(),
            error: error.to_string(),
        }),
        (Ok(Some(parsed)), _) => Ok((parsed.into_owned(), false)),
        (Ok(None), Some(text)) => if compared {
            body_returned_value(text)
        } else {
            body_single_projection(text)
        }
        .map(|body| (body, true))
        .ok_or_else(|| BodyRefusal::NoSingleExpression {
            function: function_name(),
        }),
        (Ok(None), None) => Err(BodyRefusal::Unreadable {
            function: function_name(),
        }),
    };
    if compared
        && !body
            .as_ref()
            .is_ok_and(|(body, _)| selects_table_rows(body) || forwarded_call(body).is_some())
    {
        return None;
    }
    Some(body)
}

/// Whether `body` is a scalar subquery selecting from tables, or uniting such selects, each
/// table named without arguments, so none of them is a function a call reads.
fn selects_table_rows(body: &Expr) -> bool {
    let Expr::Subquery(query) = body else {
        return false;
    };
    let names_a_table =
        |relation: &TableFactor| matches!(relation, TableFactor::Table { args: None, .. });
    united_selects(&query.body).is_some_and(|selects| {
        selects.iter().all(|select| {
            !select.from.is_empty()
                && select.from.iter().all(|from| {
                    names_a_table(&from.relation)
                        && from.joins.iter().all(|join| names_a_table(&join.relation))
                })
        })
    })
}

/// The one call whose every row `body` returns, its name and arguments, as
/// `SELECT f(...)`, `SELECT * FROM f(...)` or `SELECT c FROM f(...) a(c)` binding no name
/// in a `WITH`.
fn forwarded_call(body: &Expr) -> Option<(&ObjectName, &[FunctionArg])> {
    if let Some(function) = called_function(body) {
        return Some((&function.name, plain_arguments(function)?));
    }
    let Expr::Subquery(query) = body else {
        return None;
    };
    if query_binds_its_own_names(query) {
        return None;
    }
    called_helper(query).map(|called| (called.name, called.arguments))
}

/// The call `expr` makes, bare or as all a scalar subquery projects.
///
/// `(SELECT f(...))` with nothing that can drop its one row is the value of the call, and
/// is how a policy has `PostgreSQL` run a call reading no row column once per statement
/// rather than once per row. A subquery that can return no row is `NULL` instead.
pub(crate) fn called_function(expr: &Expr) -> Option<&Function> {
    match expr {
        Expr::Function(function) => Some(function),
        Expr::Subquery(query) => called_function(unparenthesize(sole_projection(query)?)),
        _ => None,
    }
}

enum FunctionSearchPath {
    Missing,
    Static(Vec<String>),
    Invalid(&'static str),
}

fn object_name_part_ident(part: &ObjectNamePart) -> &Ident {
    match part {
        ObjectNamePart::Identifier(ident) => ident,
        ObjectNamePart::Function(function) => &function.name,
    }
}

fn static_search_path_entry(value: &Expr) -> Option<String> {
    match value {
        Expr::Identifier(ident) => {
            Some(stored_identifier(&ident.value, ident.quote_style.is_some()).into_owned())
        }
        Expr::Value(value) => {
            let Value::SingleQuotedString(value) = &value.value else {
                return None;
            };
            let value = value.trim();
            if value.contains(',') {
                return None;
            }
            let quoted = value.len() >= 2 && value.starts_with('"') && value.ends_with('"');
            let unquoted = unquote_identifier(value);
            let stored = stored_identifier(unquoted.as_ref(), quoted);
            (stored != "$user").then(|| stored.into_owned())
        }
        _ => None,
    }
}

fn function_search_path<F: FunctionLike>(function: &F) -> FunctionSearchPath {
    let Some(parameter) = function
        .configuration_parameters()
        .iter()
        .rev()
        .find(|parameter| {
            matches!(
                parameter.name.0.as_slice(),
                [part]
                    if stored_identifier(
                        object_name_part_ident(part).value.as_str(),
                        object_name_part_ident(part).quote_style.is_some(),
                    ) == "search_path"
            )
        })
    else {
        return FunctionSearchPath::Missing;
    };
    match &parameter.value {
        FunctionSetValue::Default => FunctionSearchPath::Invalid("uses DEFAULT"),
        FunctionSetValue::FromCurrent => FunctionSearchPath::Invalid("uses FROM CURRENT"),
        FunctionSetValue::Values(values) => {
            let mut path = Vec::with_capacity(values.len());
            for value in values {
                let Some(schema) = static_search_path_entry(value) else {
                    return FunctionSearchPath::Invalid(
                        "contains a value that is not a static schema identifier",
                    );
                };
                path.push(schema);
            }
            FunctionSearchPath::Static(path)
        }
    }
}

fn resolve_body_table<'db, DB: DatabaseLike>(
    db: &'db DB,
    name: &ObjectName,
    search_path: &[String],
) -> Result<Option<&'db DB::Table>, &'static str> {
    for implicit in ["pg_temp", "pg_catalog"] {
        if !search_path.iter().any(|schema| schema == implicit) {
            return Err(implicit);
        }
    }
    let [part] = name.0.as_slice() else {
        return Ok(None);
    };
    let ident = object_name_part_ident(part);
    let target = stored_identifier(&ident.value, ident.quote_style.is_some());
    for schema in search_path {
        if matches!(schema.as_str(), "pg_temp" | "pg_catalog") {
            return Err(if schema == "pg_temp" {
                "pg_temp"
            } else {
                "pg_catalog"
            });
        }
        let mut found = None;
        for table in db.tables() {
            let table_schema = table.stored_table_schema();
            if table.stored_table_name() != target
                || table_schema.as_deref().unwrap_or("public") != schema
            {
                continue;
            }
            if found.replace(table).is_some() {
                return Ok(None);
            }
        }
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}
fn declared_ident(value: &str, quoted: bool) -> Ident {
    if quoted {
        Ident::with_quote('"', value)
    } else {
        Ident::new(value)
    }
}

fn qualified_table_name<T: TableLike>(table: &T) -> ObjectName {
    let schema = declared_ident(
        table.table_schema().unwrap_or("public"),
        table.table_schema_is_quoted(),
    );
    let table = declared_ident(table.table_name(), table.table_name_is_quoted());
    ObjectName(vec![
        ObjectNamePart::Identifier(schema),
        ObjectNamePart::Identifier(table),
    ])
}

struct QualifyStringBodyTables<'db, 'path, DB: DatabaseLike> {
    db: &'db DB,
    search_path: &'path FunctionSearchPath,
    bound: &'path [String],
    failed: Option<String>,
}

impl<DB: DatabaseLike> VisitorMut for QualifyStringBodyTables<'_, '_, DB> {
    type Break = ();

    fn pre_visit_table_factor(&mut self, table_factor: &mut TableFactor) -> ControlFlow<()> {
        let TableFactor::Table { name, args, .. } = table_factor else {
            return ControlFlow::Continue(());
        };
        if name.0.len() != 1 {
            return ControlFlow::Continue(());
        }
        let spelling = name.to_string();
        if args.is_some() {
            self.failed = Some(format!(
                "calls '{spelling}' in FROM without a schema, which the expansion does not \
                 resolve through its search_path"
            ));
            return ControlFlow::Break(());
        }
        if reads_binding(self.bound, name) {
            return ControlFlow::Continue(());
        }
        let table = match self.search_path {
            FunctionSearchPath::Missing => {
                self.failed = Some(format!(
                    "reads unqualified table '{spelling}' without a fixed search_path"
                ));
                return ControlFlow::Break(());
            }
            FunctionSearchPath::Invalid(reason) => {
                self.failed = Some(format!(
                    "reads unqualified table '{spelling}', but its search_path {reason}"
                ));
                return ControlFlow::Break(());
            }
            FunctionSearchPath::Static(path) => match resolve_body_table(self.db, name, path) {
                Ok(table) => table,
                Err(schema) => {
                    self.failed = Some(format!(
                        "reads unqualified table '{spelling}', which {schema} may shadow before \
                         its fixed search_path resolves it"
                    ));
                    return ControlFlow::Break(());
                }
            },
        };
        let Some(table) = table else {
            self.failed = Some(format!(
                "reads unqualified table '{spelling}', which its fixed search_path does not \
                 resolve to a declared table"
            ));
            return ControlFlow::Break(());
        };
        *name = qualified_table_name(table);
        ControlFlow::Continue(())
    }
}

/// The names the `WITH` clauses anywhere in `body` bind, as `PostgreSQL` stores them.
///
/// The caller refuses a body binding a name that also names a table, so a one-part
/// reference to a bound name reads the binding wherever the body is valid.
fn bound_names(body: &Expr) -> Vec<String> {
    struct Collect(Vec<String>);
    impl Visitor for Collect {
        type Break = ();
        fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<()> {
            if let Some(with) = &query.with {
                self.0.extend(
                    with.cte_tables
                        .iter()
                        .map(|cte| stored_ident_name(&cte.alias.name).into_owned()),
                );
            }
            ControlFlow::Continue(())
        }
    }
    let mut collect = Collect(Vec::new());
    let _ = crate::visit::walk(body, &mut collect);
    collect.0
}

/// Whether `name` is one part naming a binding of `bound`.
fn reads_binding(bound: &[String], name: &ObjectName) -> bool {
    let [part] = name.0.as_slice() else {
        return false;
    };
    let stored = stored_ident_name(object_name_part_ident(part));
    bound.iter().any(|binding| *binding == stored)
}

/// The policy table's spelling as identifier parts, quoting preserved.
fn qualifier_idents(table: &str) -> Vec<Ident> {
    let Some(target) = crate::parser::names::parse_target(table) else {
        return Vec::new();
    };
    match target.schema() {
        Some(schema) => vec![
            declared_ident(schema, target.schema_is_quoted()),
            declared_ident(target.name(), target.name_is_quoted()),
        ],
        None => vec![declared_ident(target.name(), target.name_is_quoted())],
    }
}

/// The identifier shapes a computed argument carries, for the capture guard.
struct ArgumentColumns {
    /// A bare non-keyword identifier, which is the policy table's column.
    has_bare_column: bool,
    /// Stored first parts of qualified references, which a body scope may claim.
    qualifiers: Vec<String>,
}

fn argument_columns(expr: &Expr) -> ArgumentColumns {
    struct Collect(ArgumentColumns);
    impl Visitor for Collect {
        type Break = ();
        fn post_visit_expr(&mut self, expr: &Expr) -> ControlFlow<()> {
            match expr {
                Expr::Identifier(ident) => {
                    let keyword = ident.quote_style.is_none()
                        && crate::parser::names::is_current_user_keyword_name(&ident.value);
                    if !keyword {
                        self.0.has_bare_column = true;
                    }
                }
                Expr::CompoundIdentifier(parts) => {
                    if let Some(qualifier) = parts.first() {
                        self.0
                            .qualifiers
                            .push(stored_ident_name(qualifier).into_owned());
                    }
                }
                _ => {}
            }
            ControlFlow::Continue(())
        }
    }
    let mut collector = Collect(ArgumentColumns {
        has_bare_column: false,
        qualifiers: Vec::new(),
    });
    let _ = crate::visit::walk(expr, &mut collector);
    collector.0
}
/// Whether the computed argument's expression contains a subquery.
fn contains_query(expr: &Expr) -> bool {
    struct FindsQuery(bool);
    impl Visitor for FindsQuery {
        type Break = ();
        fn pre_visit_query(&mut self, _query: &Query) -> ControlFlow<Self::Break> {
            self.0 = true;
            ControlFlow::Break(())
        }
    }
    let mut finder = FindsQuery(false);
    let _ = crate::visit::walk(expr, &mut finder);
    finder.0
}

/// Rewrite each bare column of a computed argument into the policy table's own
/// reference, the bare-argument arm's exact substitution, so the body's scopes
/// cannot capture it. An unquoted current-user keyword stays: qualifying it would
/// turn the keyword into a column read.
///
/// `None` when the expression contains a subquery, whose inner scopes cannot be
/// told apart from the caller's without re-implementing name resolution.
fn qualify_argument_columns(expr: &Expr, outer_parts: &[Ident]) -> Option<Expr> {
    struct Qualify<'a> {
        outer_parts: &'a [Ident],
    }
    impl VisitorMut for Qualify<'_> {
        type Break = ();
        fn post_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<()> {
            if let Expr::Identifier(ident) = &*expr {
                let keyword = ident.quote_style.is_none()
                    && crate::parser::names::is_current_user_keyword_name(&ident.value);
                if !keyword {
                    let mut parts = self.outer_parts.to_vec();
                    parts.push(ident.clone());
                    *expr = Expr::CompoundIdentifier(parts);
                }
            }
            ControlFlow::Continue(())
        }
    }
    if contains_query(expr) {
        return None;
    }
    let mut rewritten = expr.clone();
    let mut qualify = Qualify { outer_parts };
    let _ = crate::visit::walk_mut(&mut rewritten, &mut qualify);
    Some(rewritten)
}

/// Whether `qualifiers` name the policy table `table`, spelled whole or by its own name.
fn names_policy_table<'a, I>(qualifiers: I, table: &str) -> bool
where
    I: IntoIterator<Item = &'a Ident>,
    I::IntoIter: ExactSizeIterator,
{
    let mut qualifiers = qualifiers.into_iter();
    let expected = qualifier_idents(table);
    let same = |left: &Ident, right: &Ident| stored_ident_name(left) == stored_ident_name(right);
    if qualifiers.len() == 1 {
        return qualifiers
            .next()
            .zip(expected.last())
            .is_some_and(|(left, right)| same(left, right));
    }
    qualifiers.len() == expected.len()
        && qualifiers
            .zip(&expected)
            .all(|(left, right)| same(left, right))
}

/// The guarded table's column `arg` reads, bare or qualified by the policy table's name.
pub(crate) fn call_argument_column(arg: &Expr, table: &str) -> Option<ColumnName> {
    let column = match arg {
        Expr::Identifier(column) => column,
        Expr::CompoundIdentifier(parts) => {
            let (column, qualifiers) = parts.split_last()?;
            if !names_policy_table(qualifiers, table) {
                return None;
            }
            column
        }
        _ => return None,
    };
    Some(ColumnName::from_stored(
        stored_ident_name(column).into_owned(),
    ))
}

/// Whether `call` names `declared`.
///
/// A declaration stored without a schema sits in the first schema on the search path, and
/// that is the schema a dump's qualified call spells, so the effective schema is compared
/// rather than the stored one. The registry canonicalizes an unqualified declaration by
/// the same search-path entry.
pub(crate) fn call_matches_declared<DB: DatabaseLike>(
    call: &ObjectName,
    declared: &DB::Function,
    db: &DB,
) -> bool {
    let mut call_parts = call.0.iter().rev().map(object_name_part_ident);
    let Some(call_name) = call_parts.next() else {
        return false;
    };
    if stored_ident_name(call_name) != declared.stored_name() {
        return false;
    }
    let Some(call_schema) = call_parts.next() else {
        return true;
    };
    let target = declared.target_name();
    let declared_schema = if let Some(schema) = target.schema() {
        stored_identifier(schema, target.schema_is_quoted())
    } else {
        let Some((schema, quoted)) = db.search_path().next() else {
            return false;
        };
        stored_identifier(schema, quoted)
    };
    stored_ident_name(call_schema) == declared_schema
}

fn owner_identity<DB: DatabaseLike>(db: &DB, owner: &str) -> String {
    db.role(owner).map_or_else(
        || {
            let owner = owner.trim();
            let quoted = owner.len() >= 2 && owner.starts_with('"') && owner.ends_with('"');
            stored_identifier(unquote_identifier(owner).as_ref(), quoted).into_owned()
        },
        |role| role.stored_name().into_owned(),
    )
}

fn owners_share_identity<DB: DatabaseLike>(
    db: &DB,
    function_owner: Option<&str>,
    table_owner: Option<&str>,
) -> bool {
    match (function_owner, table_owner) {
        (None, None) => true,
        (Some(function_owner), Some(table_owner)) => {
            owner_identity(db, function_owner) == owner_identity(db, table_owner)
        }
        _ => false,
    }
}

/// Whether `owner` reads every table unfiltered, `FORCE ROW LEVEL SECURITY` included.
fn owner_bypasses_rls<DB: DatabaseLike>(db: &DB, owner: Option<&str>) -> bool {
    owner
        .and_then(|owner| db.role(owner))
        .is_some_and(|role| role.is_superuser() || role.can_bypass_rls())
}

/// Everything the substitution and the ownership gate need to know about the
/// body: the tables it reads, every name a bare or qualified reference may
/// resolve against, and every bare identifier.
#[derive(Default)]
struct BodyScan {
    /// Names the body's `WITH` clauses bind, which a reference reads instead of a table.
    bound: Vec<String>,
    /// Table spellings the body reads, for the ownership gate. A call in `FROM` reads a
    /// function, which the classification of the expanded body reads as it does a call in a
    /// clause.
    tables: Vec<String>,
    /// Normalized table and alias names in scope, which claim a qualifier.
    scope_names: Vec<String>,
    /// Every bare identifier, for the shadowed-argument guard.
    bare_idents: Vec<Ident>,
    /// A table factor the scan does not model, which refuses the expansion.
    unmodeled_relation: Option<&'static str>,
}

impl Visitor for BodyScan {
    type Break = ();

    fn pre_visit_table_factor(&mut self, table_factor: &TableFactor) -> ControlFlow<()> {
        match table_factor {
            TableFactor::Table {
                name, alias, args, ..
            } => {
                let spelling = name.to_string();
                // An alias hides the table's own name for that scope, so only
                // the name a qualifier can actually resolve against is held.
                match alias {
                    Some(alias) => self
                        .scope_names
                        .push(stored_ident_name(&alias.name).into_owned()),
                    None => self.scope_names.push(stored_relation_name(&spelling)),
                }
                if args.is_none() && !reads_binding(&self.bound, name) {
                    self.tables.push(spelling);
                }
            }
            TableFactor::Derived { alias, .. } => {
                if let Some(alias) = alias {
                    self.scope_names
                        .push(stored_ident_name(&alias.name).into_owned());
                }
            }
            _ => self.unmodeled_relation = Some("a joined or function-valued relation"),
        }
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<()> {
        if let Expr::Identifier(ident) = expr {
            self.bare_idents.push(ident.clone());
        }
        ControlFlow::Continue(())
    }
}

/// Rewrites parameter references to the call-site arguments, bottom up so a
/// substituted argument is never rewritten again.
struct Substitute<'a> {
    /// Per-position call arguments, already spelled for the body's scope.
    replacements: &'a [Expr],
    /// Declared argument positions by stored name.
    named_args: &'a [(usize, String)],
    /// Normalized terminal name of the function, which qualifies its own
    /// arguments in the `f.arg` spelling.
    function_terminal: &'a str,
    /// Normalized names a qualifier resolves against before the function name.
    scope_names: &'a [String],
    failed: Option<&'static str>,
}

impl Substitute<'_> {
    fn argument_for(&self, stored: &str) -> Option<&Expr> {
        self.named_args
            .iter()
            .find(|(_, name)| name == stored)
            .and_then(|(index, _)| self.replacements.get(*index))
    }

    /// The guarded row's own column `field`, where the parameter stored as `argument`
    /// takes that row whole.
    ///
    /// A field of any other argument fails the substitution, since the name left as
    /// written would read the guarded table's column of that name.
    fn argument_field(&mut self, argument: &str, field: &Ident) -> Option<Expr> {
        let Expr::QualifiedWildcard(relation, _) = self.argument_for(argument)? else {
            self.failed = Some("reads a field of an argument other than the guarded row");
            return None;
        };
        let mut parts: Vec<Ident> = relation
            .0
            .iter()
            .map(object_name_part_ident)
            .cloned()
            .collect();
        parts.push(field.clone());
        Some(Expr::CompoundIdentifier(parts))
    }
}

impl VisitorMut for Substitute<'_> {
    type Break = ();

    fn post_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<()> {
        let replacement = match &*expr {
            Expr::Value(value) => {
                if let Value::Placeholder(placeholder) = &value.value {
                    if let Some(argument) = placeholder
                        .strip_prefix('$')
                        .and_then(|index| index.parse::<usize>().ok())
                        .and_then(|index| index.checked_sub(1))
                        .and_then(|index| self.replacements.get(index))
                    {
                        Some(argument.clone())
                    } else {
                        self.failed = Some("names a positional parameter the declaration lacks");
                        None
                    }
                } else {
                    None
                }
            }
            Expr::Identifier(ident) => self
                .argument_for(stored_ident_name(ident).as_ref())
                .cloned(),
            // `PostgreSQL` reads a table of the body's scope first, then a parameter
            // named through the function, then a field of a parameter.
            Expr::CompoundIdentifier(parts) => match parts.as_slice() {
                [qualifier, name] => {
                    let qualifier = stored_ident_name(qualifier);
                    if self.scope_names.iter().any(|held| *held == qualifier) {
                        None
                    } else if let Some(argument) = (qualifier == self.function_terminal)
                        .then(|| self.argument_for(stored_ident_name(name).as_ref()))
                        .flatten()
                    {
                        Some(argument.clone())
                    } else {
                        self.argument_field(&qualifier, name)
                    }
                }
                [function, argument, name]
                    if stored_ident_name(function) == self.function_terminal =>
                {
                    self.argument_field(&stored_ident_name(argument), name)
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(replacement) = replacement {
            *expr = replacement;
        }
        ControlFlow::Continue(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::expr::parse_expr_for_tests as parse_expr;

    fn outer() -> Vec<Ident> {
        qualifier_idents("docs")
    }

    #[test]
    fn a_bare_column_in_a_computed_argument_qualifies() {
        let rewritten = qualify_argument_columns(&parse_expr("coalesce(level, 0)"), &outer())
            .expect("no subquery, so the rewrite succeeds");
        assert_eq!(rewritten.to_string(), "coalesce(docs.level, 0)");
    }

    #[test]
    fn a_current_user_keyword_in_a_computed_argument_stays() {
        // `current_user` parses as a no-argument function and never reaches the
        // rewrite. `current_role` parses as a bare identifier, so it is the spelling
        // the keyword skip protects.
        for spelling in ["current_user::text", "current_role::text"] {
            let rewritten = qualify_argument_columns(&parse_expr(spelling), &outer())
                .expect("no subquery, so the rewrite succeeds");
            assert_eq!(
                rewritten.to_string().to_lowercase(),
                spelling.to_lowercase(),
                "`{spelling}` must stay unqualified"
            );
        }
    }

    #[test]
    fn a_quoted_current_user_column_still_qualifies() {
        let rewritten = qualify_argument_columns(&parse_expr("\"current_user\"::text"), &outer())
            .expect("no subquery, so the rewrite succeeds");
        assert_eq!(rewritten.to_string(), "docs.\"current_user\"::TEXT");
    }

    #[test]
    fn a_subquery_in_a_computed_argument_refuses() {
        assert_eq!(
            qualify_argument_columns(&parse_expr("(SELECT max(level) FROM other)"), &outer()),
            None,
            "a subquery's inner scopes cannot be told apart from the caller's"
        );
    }
}
