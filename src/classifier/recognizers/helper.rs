//! P20, a column compared with the set a declared `SECURITY DEFINER` helper returns.
//!
//! The helper reads as its owner, so the rows it returns are facts the tuple loader reads
//! the same way. `sql-traits` answers what the body returns, and this module checks that
//! every key it returns names a row of one table, which is what lets the set become
//! relations on that table's type.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use alloc::collections::BTreeMap;
use alloc::rc::Rc;
use core::cell::RefCell;
use sqlparser::ast::{
    BinaryOperator, DataType, Expr, FunctionArg, FunctionArgExpr, FunctionArguments, Ident,
    InTarget, ObjectName, Query, Select, SelectItem, SelectItemQualifiedWildcardKind, TableAlias,
    TableFactor, TableFunctionArgs, TableWithJoins, UnaryOperator, Value,
    WildcardAdditionalOptions,
};

use crate::classifier::exclusion::{nullable_pairs, nullable_projection, NullableExclusion};
use crate::classifier::expansion::call_matches_declared;
use crate::classifier::function_registry::{DeclaredSource, FunctionRegistry};
use crate::classifier::patterns::*;
use crate::classifier::recognizers::session::{declared_scalar, grade};
use crate::classifier::recognizers::subquery::{
    query_select, select_result_shaping_clause, set_limiting_clause,
};
use crate::classifier::recognizers::{projected_select, set_query, unparenthesize};
use crate::clock::{ClockOffset, ClockReading, ClockThreshold};
use crate::generator::db_lookup::{
    checks_every_row_setting, column_kind, declared_column, resolve_row_identity,
    row_uniquely_keys, single_identity_column,
};
use crate::generator::model_bounds::MAX_CONDITIONS;
use crate::parser::expr::{peel_noting_casts, CastChain};
use crate::parser::implied_casts::without_implied_casts;
use crate::parser::names::{
    lookup_table, lookup_table_id, stored_ident_name, stored_identifier, stored_relation_name,
    table_identity,
};
use crate::parser::sql_parser::{
    ArmCondition, BodyItem, CalledArm, CallerGate, CapOperand, CheckConstraintLike, ColumnLike,
    ComparisonOperands, DataTypeLike, DatabaseLike, Deployment, EnumerationKind, ForeignKeyLike,
    FunctionLike, GrantArm, GrantedTo, HelperArm, HelperSet, JoinedRow, ParentArm, Restriction,
    Returned, RowCap, SessionSetting, SetSource, SettingArm, SettingComparison, SettingContent,
    SettingPresence, SettingRows, SettingValue, TableLike, TimeBound, TimeComparison, UnsetSetting,
    WalkArm,
};
use crate::types::{ColumnKind, ColumnName, RequestNormalization, TypeName};
use sql_traits::errors::{HelperSetError, LookupError};
use sql_traits::utils::normalize_sqlparser_type;

/// Why a call to a declared helper does not translate.
#[derive(Debug, thiserror::Error)]
pub(crate) enum HelperRefusal {
    /// `sql-traits` cannot say what the helper returns.
    #[error("declared helper '{function}' does not translate, because {source}")]
    Unanswered {
        /// The helper the policy calls.
        function: String,
        /// Why the answer was refused.
        #[source]
        source: Box<HelperSetError>,
    },
    /// A helper the body calls was never declared.
    #[error("declared helper '{function}' calls '{called}', which is not declared")]
    UndeclaredCallee {
        /// The helper whose body calls it.
        function: String,
        /// The helper called.
        called: String,
    },
    /// Several declarations take as many arguments as the call passes, so which one runs
    /// depends on argument types this reading does not infer.
    #[error(
        "more than one declaration of '{function}' takes this call's arguments, so which \
         body runs cannot be known"
    )]
    Overloaded {
        /// The helper.
        function: String,
    },
    /// The policy passes the helper something other than a literal.
    #[error("declared helper '{function}' is passed '{argument}', which is not a literal")]
    NonLiteralArgument {
        /// The helper.
        function: String,
        /// The argument as written.
        argument: String,
    },
    /// The registry was not read for a deployment, so nothing says which setting is the
    /// caller.
    #[error("declared helper '{function}' is read without a deployment naming the caller")]
    NoDeployment {
        /// The helper.
        function: String,
    },
    /// A table or column of the answer cannot be looked up.
    #[error(transparent)]
    Lookup(#[from] LookupError),
    /// A column keys no one table's rows.
    #[error(
        "column '{column}' of '{table}' names no row of one table, since it is not the \
         table's key, its foreign keys do not reference one table's key, and nothing it is \
         compared with covers a single table"
    )]
    NamesNoRows {
        /// The table.
        table: String,
        /// The column.
        column: String,
    },
    /// The compared column names other rows than the helper returns.
    #[error(
        "column '{column}' names rows of '{named}', while declared helper '{function}' \
         returns keys of '{returned}'"
    )]
    OtherLevel {
        /// The compared column.
        column: String,
        /// The table its values name.
        named: Box<TableId>,
        /// The helper.
        function: String,
        /// The table the helper returns keys of.
        returned: Box<TableId>,
    },
    /// A gate on a caller the deployment lets go unset decides the arm in a way the request
    /// gate on whether the request carries a caller does not state.
    #[error(
        "declared helper '{function}' tests whether setting '{setting}' holds a caller, \
         which the deployment lets a request leave unset, {reason}"
    )]
    GateOnUnsetCaller {
        /// The helper.
        function: String,
        /// The caller setting.
        setting: String,
        /// Why the request carrying a caller does not decide the gate.
        reason: UnsetCallerGateRefusal,
    },
    /// A gate excludes a caller spelled otherwise than the identity a check sends.
    #[error(
        "declared helper '{function}' excludes the caller {value}, which is not spelled as \
         the identity a check sends"
    )]
    UnnamedCaller {
        /// The helper.
        function: String,
        /// The excluded value as written.
        value: String,
    },
    /// A gate excludes callers from rows admitting whoever presents a value the request
    /// carries.
    #[error(
        "declared helper '{function}' excludes callers from rows a value the request \
         carries admits"
    )]
    ExcludedFromRequestValue {
        /// The helper.
        function: String,
    },
    /// An arm compares a column with a value a request may leave unset, read without
    /// `NULLIF`, so the `''` an ended transaction-local value reads as keeps rows.
    #[error(
        "declared helper '{function}' compares a column with setting '{setting}' read \
         without NULLIF, which a request leaving it unset may read as '' and match rows \
         holding ''"
    )]
    UnsetReadAsEmpty {
        /// The helper.
        function: String,
        /// The setting compared with.
        setting: String,
    },
    /// An arm compares a column with a normalized value whose key a declared setting
    /// already takes, so the caller could not send both.
    #[error(
        "declared helper '{function}' compares a column with {normalization}({setting}), \
         whose key in the settings map a declared setting already takes"
    )]
    NormalizedKeyTaken {
        /// The helper.
        function: String,
        /// The setting normalized.
        setting: String,
        /// The function normalizing it.
        normalization: &'static str,
    },
    /// A gate excludes callers from rows admitting whoever acts for a principal they name.
    #[error(
        "declared helper '{function}' excludes callers from rows naming the {kind} the \
         request acts for"
    )]
    ExcludedFromPrincipal {
        /// The helper.
        function: String,
        /// The type of the principal the rows name.
        kind: String,
    },
    /// An arm names a principal whose type no `OpenFGA` type name spells.
    #[error(
        "declared helper '{function}' keeps rows naming a principal of type '{kind}', \
         which no type name spells"
    )]
    UnspellablePrincipalType {
        /// The helper.
        function: String,
        /// The principal's type, as the deployment declares it.
        kind: String,
    },
    /// An arm compares the caller beside another comparison with the request, which the
    /// tuple naming the caller cannot state.
    #[error(
        "declared helper '{function}' compares column '{column}' of '{table}' with the \
         caller beside another comparison with the request, which no tuple naming the \
         caller also states"
    )]
    CallerBesideRequestValues {
        /// The helper.
        function: String,
        /// The grant table.
        table: String,
        /// The column compared with the caller.
        column: String,
    },
    /// A request value is compared with arms whose rows depend on the request.
    #[error(
        "declared helper '{function}' is compared with the request's value \
         '{setting}', so only arms returning the same rows to every request read, and \
         one of its arms is a parent, a walk, another helper's rows or keeps its rows by \
         what the request carries"
    )]
    RequestDependentValues {
        /// The helper.
        function: String,
        /// The setting compared with the set.
        setting: String,
    },
    /// An arm of a set compared with a request value keeps its rows by the statement
    /// time.
    #[error(
        "declared helper '{function}' keeps the rows of '{table}' it compares with a \
         request value by the statement time, which a set compared with a request value \
         does not carry"
    )]
    TimeBoundedRequestValues {
        /// The helper.
        function: String,
        /// The table the arm reads.
        table: String,
    },
    /// A grant arm bounds its rows against the clock more than once, while several of
    /// its rows can grant one caller one row, so no one tuple carries the bounds of the
    /// row that meets them all.
    #[error(
        "grant table '{table}' can hold several rows granting one caller the same row, \
         and several clock bounds cannot be compressed into one fact without mixing rows"
    )]
    MixedTimeBounds {
        /// The grant table.
        table: String,
    },
    /// Each bound keeping `NULL` doubles the ways a row meets the bounds a grant arm or a
    /// walk's edge puts on it, each a condition of its own, and the rows need more than an
    /// `OpenFGA` model admits.
    #[error(
        "table '{table}' keeps NULL in {bounds} clock bounds, which takes more than the \
         {MAX_CONDITIONS} conditions an OpenFGA model admits"
    )]
    TooManyNullBounds {
        /// The grant or edge table.
        table: String,
        /// The bounds keeping `NULL`.
        bounds: usize,
    },
    /// A grant arm returns several columns, which no one relation names.
    #[error(
        "declared helper '{function}' returns {columns} columns of '{table}' from one arm, \
         while a relation names one"
    )]
    SeveralColumns {
        /// The helper.
        function: String,
        /// The table the arm reads.
        table: String,
        /// How many columns the arm returns.
        columns: usize,
    },
    /// A helper's rows are read as keys where its arms return labels.
    #[error(
        "declared helper '{function}' returns labels in the column read as keys, which name \
         no row"
    )]
    LabelledKey {
        /// The helper.
        function: String,
    },
    /// A helper's rows are read as keys of one column while another column of them holds
    /// no labels either.
    #[error(
        "declared helper '{function}' returns {keys} columns no arm returns labels in, while \
         only one column of keys beside labels reads as a set of keys"
    )]
    SeveralKeys {
        /// The helper.
        function: String,
        /// How many of its columns hold no labels.
        keys: usize,
    },
    /// A column compared with the labels a helper returns is of no enum type, so no label
    /// list bounds the values it holds.
    #[error(
        "column '{column}' is compared with the labels declared helper '{function}' returns, \
         while it is of no enum type listing the labels it can hold"
    )]
    LabelOperand {
        /// The helper.
        function: String,
        /// The compared column.
        column: String,
    },
    /// A grant arm compared with a request value keeps only the rows whose columns pair
    /// with the rows another helper returns.
    #[error(
        "declared helper '{function}' keeps the rows of '{table}' only where they pair with \
         the rows '{cap}' returns, which no request-value gate carries"
    )]
    Capped {
        /// The helper.
        function: String,
        /// The table the arm reads.
        table: String,
        /// The helper returning the pairs.
        cap: String,
    },
    /// A cap returns some of its pairs through a parent arm, the rows of a table whose
    /// parent another helper returns, which no row keys.
    #[error(
        "{capped} is capped by '{cap}', which returns pairs through a parent, while a pair is \
         read from the row returning it"
    )]
    CapByParent {
        /// What the cap keeps rows of.
        capped: Capped,
        /// The helper returning the pairs.
        cap: String,
    },
    /// A cap returns labels beside the values its rows hold, which no row holds.
    #[error(
        "{capped} is capped by '{cap}', which returns labels beside its rows, while a pair is \
         read from the row returning it"
    )]
    CapByLabels {
        /// What the cap keeps rows of.
        capped: Capped,
        /// The helper returning the pairs.
        cap: String,
    },
    /// A cap is lifted by a read the request's absence does not decide.
    #[error(
        "declared helper '{function}' lifts its cap where setting '{setting}' reads NULL, \
         {reason}"
    )]
    Lift {
        /// The capped helper.
        function: String,
        /// The setting the lift reads.
        setting: String,
        /// Why its absence does not decide the lift.
        reason: PresenceRefusal,
    },
    /// An arm keeps its rows only where a read the request's absence does not decide
    /// reads `NULL`.
    #[error(
        "declared helper '{function}' keeps an arm's rows only where setting '{setting}' \
         reads NULL, {reason}"
    )]
    KeptWhileUnset {
        /// The helper.
        function: String,
        /// The setting the arm requires unset.
        setting: String,
        /// Why its absence does not decide the arm.
        reason: PresenceRefusal,
    },
    /// An arm keeps its rows only where a setting does not read `NULL`, by a read that
    /// whether the request carries the setting does not decide.
    #[error(
        "declared helper '{function}' keeps an arm's rows only where setting '{setting}' \
         does not read NULL, {reason}"
    )]
    KeptWhileSet {
        /// The helper.
        function: String,
        /// The setting the arm requires set.
        setting: String,
        /// Why whether the request carries it does not decide the arm.
        reason: PresenceRefusal,
    },
    /// A cap operand is neither a column nor a literal the model spells.
    #[error(
        "{capped} pairs '{operand}' with the rows '{cap}' returns, which is no literal a pair \
         is named by"
    )]
    CapOperand {
        /// What the cap keeps rows of.
        capped: Capped,
        /// The helper returning the pairs.
        cap: String,
        /// The operand as written.
        operand: String,
    },
    /// A cap reads more of a row than the level's row names, while several rows of the
    /// arm's table can name one returned row and no key holds each row as its own object.
    #[error(
        "declared helper '{function}' pairs column '{column}' of '{table}' with the rows \
         '{cap}' returns, while several rows of '{table}' can return one row and no key names \
         each of its rows"
    )]
    CapOnSeveralRows {
        /// The capped helper.
        function: String,
        /// The table the arm reads.
        table: String,
        /// The paired column.
        column: String,
        /// The helper returning the pairs.
        cap: String,
    },
    /// A cap pairs literals with no column.
    #[error(
        "{capped} pairs literals with the rows '{cap}' returns beside no column of '{table}', \
         so no pair names the row it returns"
    )]
    CapLiteralsBeside {
        /// What the cap keeps rows of.
        capped: Capped,
        /// The table whose rows the cap keeps.
        table: String,
        /// The helper returning the pairs.
        cap: String,
    },
    /// A cap pairs columns of two rows, the arm's own and a joined one or two joined ones,
    /// which no one table's rows link to the pair they name.
    #[error(
        "declared helper '{function}' pairs columns of '{first}' and of '{second}' with the \
         rows '{cap}' returns, which no one row holds"
    )]
    CapAcrossRows {
        /// The capped helper.
        function: String,
        /// The table of the first row read.
        first: String,
        /// The table of the other row read.
        second: String,
        /// The helper returning the pairs.
        cap: String,
    },
    /// A cap pairs columns whose types differ, or whose text spelling does not decide
    /// equality.
    #[error(
        "{capped} pairs column '{column}' of '{table}' with column '{paired}' of the rows \
         '{cap}' returns, and the two are not of one type whose text spelling decides \
         equality, which names a pair"
    )]
    CapUnlikeTypes {
        /// What the cap keeps rows of.
        capped: Capped,
        /// The table of the arm's row or of the joined row the column belongs to.
        table: String,
        /// The paired column of that table.
        column: String,
        /// The helper returning the pairs.
        cap: String,
        /// The column of the cap's rows it pairs with.
        paired: String,
    },
    /// A grant arm read where no row link reaches it keeps only the rows naming a joined
    /// row that meets the join's conditions.
    #[error(
        "declared helper '{function}' keeps the rows of '{table}' only where they name a \
         row of '{joined}' meeting the join, which neither a request-value gate nor a cap's \
         pairs carry"
    )]
    Joined {
        /// The helper.
        function: String,
        /// The table the arm reads.
        table: String,
        /// The table the arm joins.
        joined: String,
    },
    /// A grant arm of a request-value set keeps only the rows no row of another table
    /// blocks.
    #[error(
        "declared helper '{function}' keeps the rows of '{table}' only where no row of \
         '{blocking}' blocks them, which no request-value gate carries"
    )]
    AntiJoined {
        /// The helper.
        function: String,
        /// The table the arm reads.
        table: String,
        /// The table whose rows block the arm's.
        blocking: String,
    },
    /// A grant arm of a request-value set keeps only the rows outside the set another
    /// helper returns.
    #[error(
        "declared helper '{function}' keeps the rows of '{table}' only outside the set \
         '{excluded}' returns, which no request-value gate carries"
    )]
    Excluding {
        /// The helper.
        function: String,
        /// The table the arm reads.
        table: String,
        /// The helper whose set the arm's rows stay outside.
        excluded: String,
    },
    /// A grant arm keeps the rows outside the set another helper returns, compared where
    /// one side may hold `NULL`.
    #[error("declared helper '{function}' excludes the set '{excluded}' returns, and {source}")]
    NullableExclusion {
        /// The helper.
        function: String,
        /// The helper whose set the arm's rows stay outside.
        excluded: String,
        /// The column that may hold `NULL`.
        #[source]
        source: Box<NullableExclusion>,
    },
    /// A grant arm joins or anti-joins the rows of a table through columns other than
    /// that table's key, so no one row is named by the arm's row.
    #[error(
        "declared helper '{function}' names the rows of '{other}' from the rows of '{table}' \
         through columns other than the key of '{other}', so no link names one row"
    )]
    JoinOffKey {
        /// The helper.
        function: String,
        /// The table the arm reads.
        table: String,
        /// The joined or blocking table.
        other: String,
    },
    /// The rows a grant arm joins or anti-joins are bounded against the clock.
    #[error(
        "declared helper '{function}' bounds the rows of '{other}' it joins against the \
         clock, which no row link carries"
    )]
    JoinTimeBounds {
        /// The helper.
        function: String,
        /// The joined or blocking table.
        other: String,
    },
    /// A grant arm whose rows are held each as its own object, for the rows it joins or
    /// anti-joins or for a set a column of it stays outside, or a walk holding each edge
    /// row as its own object, for a bound or a set its term puts on it, reads a table no
    /// key names one row of.
    #[error(
        "declared helper '{function}' holds each row of '{table}' as its own object, which \
         no key names one row of"
    )]
    JoinedTableUnkeyed {
        /// The helper.
        function: String,
        /// The table the arm or the walk reads.
        table: String,
    },
    /// A row blocking a grant arm's rows is told by a value no tuple spells, so a blocking
    /// row would go unwritten and the arm would keep the row it blocks.
    #[error(
        "declared helper '{function}' tells the rows of '{other}' that block its rows by a \
         value no tuple spells"
    )]
    UnspelledBlockingValue {
        /// The helper.
        function: String,
        /// The blocking table.
        other: String,
    },
    /// An arm returns the rows of a set a request may leave unset, reading it so that
    /// `PostgreSQL` raises for a request leaving it unset where the model finds no row.
    #[error(
        "declared helper '{function}' returns the rows of '{setting}', which a request may \
         leave unset, {reason}"
    )]
    UnsetSettingRows {
        /// The helper.
        function: String,
        /// The setting the arm returns the rows of.
        setting: String,
        /// How the read fails for a request leaving it unset.
        reason: PresenceRefusal,
    },
    /// A column compared with the rows of a set the request carries is of another type
    /// than they are, or of one whose text spelling does not decide equality, which the
    /// request presents them by.
    #[error(
        "declared helper '{function}' compares column '{column}' of '{table}' with the rows \
         of '{setting}', and the two are not of one type whose text spelling decides \
         equality, which the request presents them by"
    )]
    SettingUnlikeType {
        /// The helper.
        function: String,
        /// The table of the compared column.
        table: String,
        /// The compared column.
        column: String,
        /// The setting the helper returns the rows of.
        setting: String,
    },
    /// The parameter a request would present some fields of a set of rows under is one a
    /// declared setting already takes.
    #[error(
        "declared helper '{function}' reads some fields of '{setting}', which a request \
         would present under '{parameter}', a parameter another declared setting takes"
    )]
    SettingParameterTaken {
        /// The helper.
        function: String,
        /// The setting read.
        setting: String,
        /// The parameter both would take.
        parameter: String,
    },
}

/// Why whether the request carries a setting does not decide a condition on the setting
/// reading `NULL`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub(crate) enum PresenceRefusal {
    /// `current_setting(name)` raises `42704` on a setting the request never set.
    #[error(
        "but reads it through current_setting without missing_ok, which raises 42704 where \
         a request never set it"
    )]
    RaisesWhenUnset,
    /// The read is `''` on a pooled connection whose earlier transaction set it.
    #[error(
        "but reads it without NULLIF(..., ''), so a pooled connection whose earlier \
         transaction set it reads '' rather than NULL for a request leaving it unset"
    )]
    ReadBare,
    /// The deployment declares the setting no single value a request may leave unset.
    #[error("which the deployment does not declare as one value a request may leave unset")]
    NotMaybeUnset,
    /// The deployment declares the setting the caller, which every request sets.
    #[error("which the deployment declares as the caller every request sets")]
    CallerAlwaysSet,
}

/// Why whether the request carries a caller it may leave unset does not decide a gate
/// on that caller.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub(crate) enum UnsetCallerGateRefusal {
    /// `current_setting(name)` raises `42704` on a setting the request never set.
    #[error(
        "but reads it through current_setting without missing_ok, which raises 42704 where \
         a request never set it"
    )]
    RaisesWhenUnset,
    /// The read is `''` on a pooled connection whose earlier transaction set it.
    #[error(
        "but reads it without NULLIF(..., '') or <> '', so the '' a pooled connection reads \
         for an unset caller keeps the arm's rows, or raises where the read is cast"
    )]
    ReadBare,
}

/// What a cap keeps rows of, as its refusals name it.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub(crate) enum Capped {
    /// A grant arm of this declared helper.
    #[error("declared helper '{0}'")]
    Helper(String),
    /// The rows of the table a policy clause guards.
    #[error("the policy")]
    Policy,
}

/// Recognize `<column> = ANY (ARRAY(SELECT h(...)))`, `<column> = ANY (SELECT h(...))`
/// and `<column> IN (SELECT h(...))` for a declared helper `h`, and the same spellings
/// comparing a declared request value in place of the column.
///
/// `None` where the expression has another shape or calls an undeclared function, so
/// today's handling stands.
pub(crate) fn recognize_declared_helper<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    helper_sets: &HelperSets<'db, DB>,
) -> Option<ClassifiedExpr> {
    let (compared, query) = helper_set_operands(expr)?;
    let (pattern, confidence) = if let Some(helper) =
        helper_compared_with(compared, query, db, registry, table, helper_sets)
    {
        (
            helper.map(PatternClass::P20DeclaredHelper),
            ConfidenceLevel::A,
        )
    } else {
        let (source, _) = declared_scalar(compared, registry)?;
        let (function, arguments, overloaded) = declared_call(query, db, registry)?;
        let pattern = if overloaded {
            Err(HelperRefusal::Overloaded {
                function: registry.resolved_target_name(&function.target_name()),
            })
        } else {
            request_value_in_helper_set(function, arguments, &source, registry, helper_sets)
        };
        (
            pattern.map(PatternClass::P27RequestValueInHelperSet),
            grade(&source),
        )
    };
    Some(match pattern {
        Ok(pattern) => ClassifiedExpr {
            pattern,
            confidence,
        },
        Err(refusal) => ClassifiedExpr {
            pattern: PatternClass::Unknown(UnclassifiedExpr {
                sql_text: expr.to_string(),
                reason: refusal.to_string(),
            }),
            confidence: ConfidenceLevel::D,
        },
    })
}

/// Recognize the rows a declared helper `h` does not return, written
/// `NOT (<column> = ANY (ARRAY(SELECT h(...))))`, `<column> <> ALL (ARRAY(SELECT h(...)))`
/// or `<column> NOT IN (SELECT h(...))`, as the helper whose set they exclude.
///
/// `None` where the expression has another shape or calls an undeclared function.
pub(crate) fn recognize_excluded_helper<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    helper_sets: &HelperSets<'db, DB>,
) -> Option<Result<DeclaredHelper, HelperRefusal>> {
    let (compared, query) = excluded_set_operands(expr)?;
    helper_compared_with(compared, query, db, registry, table, helper_sets)
}

/// Recognize the rows whose operands name no pair a declared helper `h` returning `TABLE
/// (...)` returns, written `NOT ((<operands>) IN (SELECT * FROM h(...)))`, `(<operands>) NOT
/// IN (SELECT * FROM h(...))` or `(<operands>) <> ALL (SELECT * FROM h(...))`, as the pairs
/// they exclude, the subquery naming each column `h` returns in order in place of `*` or not.
///
/// `None` where the expression has another shape or reads no declared helper.
pub(crate) fn recognize_excluded_pairs<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    helper_sets: &HelperSets<'db, DB>,
) -> Option<Result<RowInHelperPairs, HelperRefusal>> {
    let (compared, query) = excluded_set_operands(expr)?;
    Some(
        compared_pairs(compared, query, db, registry, table)?.and_then(|read| {
            let (values, set) = helper_sets.answered(read.function, read.arguments, registry)?;
            row_in_helper_pairs(
                read.operands,
                (read.function, &values, &set),
                (table, read.guarded),
                db,
                registry,
            )
        }),
    )
}

/// Recognize `(<operands>) IN (SELECT * FROM h(...))` and `(<operands>) = ANY (SELECT *
/// FROM h(...))` for a declared helper `h` returning `TABLE (...)`, the subquery naming
/// each column `h` returns in order in place of `*` or not.
///
/// `None` where the expression has another shape or reads no declared helper.
pub(crate) fn recognize_row_in_helper_pairs<'db, DB: DatabaseLike>(
    expr: &Expr,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    helper_sets: &HelperSets<'db, DB>,
) -> Option<ClassifiedExpr> {
    let (compared, query) = helper_set_operands(expr)?;
    let classified = compared_pairs(compared, query, db, registry, table)?.and_then(|read| {
        row_in_helper_rows(
            read.operands,
            read.function,
            read.arguments,
            (table, read.guarded),
            db,
            registry,
            helper_sets,
        )
    });
    Some(classified.unwrap_or_else(|refusal| ClassifiedExpr {
        pattern: PatternClass::Unknown(UnclassifiedExpr {
            sql_text: expr.to_string(),
            reason: refusal.to_string(),
        }),
        confidence: ConfidenceLevel::D,
    }))
}

/// A row of the guarded table compared with the rows one call of a declared helper
/// returning `TABLE (...)` returns.
struct ComparedPairs<'e, 'db, DB: DatabaseLike> {
    /// The row's operands, as many as the helper returns columns.
    operands: &'e [Expr],
    /// The helper called.
    function: &'db DB::Function,
    /// The call's arguments.
    arguments: &'e [FunctionArg],
    /// The guarded table.
    guarded: &'db DB::Table,
}

/// `compared`, a row, compared with the rows of the one call `query` reads every column of,
/// `None` where either has another shape, and refused where another declaration takes as
/// many arguments.
fn compared_pairs<'e, 'db, DB: DatabaseLike>(
    compared: &'e Expr,
    query: &'e Query,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
) -> Option<Result<ComparedPairs<'e, 'db, DB>, HelperRefusal>> {
    let Expr::Tuple(operands) = compared else {
        return None;
    };
    let (function, arguments, overloaded) = pairs_read_in_from(query, db, registry)?;
    // PostgreSQL refuses a row compared with rows of another width, so a dump holds none.
    if function.returned_columns(db).count() != operands.len() {
        return None;
    }
    let guarded = lookup_table(db, table)?;
    Some(if overloaded {
        Err(HelperRefusal::Overloaded {
            function: registry.resolved_target_name(&function.target_name()),
        })
    } else {
        Ok(ComparedPairs {
            operands,
            function,
            arguments,
            guarded,
        })
    })
}

/// `operands` of `table` compared with the rows one call of `function` returns, as the
/// pairs those rows are where no arm returns labels, and otherwise as each label beside the
/// keys the rows pair with it.
fn row_in_helper_rows<'db, DB: DatabaseLike>(
    operands: &[Expr],
    function: &'db DB::Function,
    arguments: &[FunctionArg],
    (table, guarded): (&str, &DB::Table),
    db: &DB,
    registry: &FunctionRegistry,
    helper_sets: &HelperSets<'db, DB>,
) -> Result<ClassifiedExpr, HelperRefusal> {
    let (values, set) = helper_sets.answered(function, arguments, registry)?;
    let labelled = label_columns(&set, operands.len(), db);
    if labelled.contains(&true) {
        return row_in_labelled_rows(
            operands,
            (function, &values, &set),
            &labelled,
            (table, guarded),
            db,
            registry,
        );
    }
    Ok(ClassifiedExpr {
        pattern: PatternClass::P30RowInHelperPairs(row_in_helper_pairs(
            operands,
            (function, &values, &set),
            (table, guarded),
            db,
            registry,
        )?),
        confidence: ConfidenceLevel::A,
    })
}

/// The pattern for `operands` of `table` compared with the rows one call of `function`
/// returns, each a column of `table` or a literal, plain or cast to the type `function`
/// declares the column it pairs with in.
fn row_in_helper_pairs<DB: DatabaseLike>(
    operands: &[Expr],
    (function, values, set): (&DB::Function, &[Value], &HelperSet<'_, DB>),
    (table, guarded): (&str, &DB::Table),
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<RowInHelperPairs, HelperRefusal> {
    let paired = helper_pairs(
        &Capped::Policy,
        &ReadSet::called(function, values, set),
        None,
        db,
        registry,
    )?;
    let declared = function.returned_columns(db).map(|(_, declared)| declared);
    row_in_pairs(operands.iter().zip(declared), paired, (table, guarded), db)
}

/// `operands` of `table`, each beside the type the helper declares the column of `pairs`
/// it pairs with at its position in, compared with `pairs`, which `rows` return, each a
/// column of `table` or a literal, plain or cast to that type, and spelled as a request
/// presents it where a set the request carries returns pairs.
fn row_in_pairs<'o, DB: DatabaseLike + 'o>(
    operands: impl Iterator<Item = (&'o Expr, &'o DB::DataType)>,
    paired: PairedArms<'_, '_, DB>,
    (table, guarded): (&str, &DB::Table),
    db: &DB,
) -> Result<RowInHelperPairs, HelperRefusal> {
    let PairedArms {
        pairs,
        rows,
        setting_types,
    } = paired;
    let arms = CapArms {
        capped: &Capped::Policy,
        cap: &pairs.function,
        pairs: &rows,
        settings: &pairs.settings,
        setting_types: &setting_types,
    };
    let mut columns = Vec::new();
    let mut literals = Vec::new();
    for (position, (operand, declared)) in operands.enumerate() {
        if let Some(name) = compared_column(operand, table) {
            let column = guarded
                .columns(db)?
                .find(|column| column.stored_column_name() == name.as_str())
                .ok_or_else(|| arms.operand(operand.to_string()))?;
            arms.pairs_alike(guarded, column, position, db)?;
            columns.push((position, name));
        } else if let Some(name) = cast_column(operand, table) {
            // A column under a cast, which `PostgreSQL` stores when the column's type
            // differs from the one the rows return at its position, is refused, naming
            // that difference when there is one.
            if let Some(column) = guarded
                .columns(db)?
                .find(|column| column.stored_column_name() == name.as_str())
            {
                arms.pairs_alike(guarded, column, position, db)?;
            }
            return Err(arms.operand(operand.to_string()));
        } else {
            let value = paired_literal(operand, &declared.normalized_name(db))
                .filter(|value| pairs.settings.is_empty() || literal_text(value).is_some())
                .ok_or_else(|| arms.operand(operand.to_string()))?;
            literals.push((position, value));
        }
    }
    if columns.is_empty() {
        return Err(HelperRefusal::CapLiteralsBeside {
            capped: Capped::Policy,
            table: table_identity(guarded).to_string(),
            cap: pairs.function,
        });
    }
    Ok(RowInHelperPairs {
        columns,
        literals,
        pairs,
    })
}

/// One label operand of a row compared with a helper returning labels: the column of the
/// guarded table it is, `None` for a literal, beside the labels it can hold.
type LabelChoice = (usize, Option<ColumnName>, Vec<String>);

/// How the operands of a row compared with a helper returning labels beside its keys read
/// the keys the rows pair with each label.
enum LabelledKeys<'f, DB: DatabaseLike> {
    /// One column of keys, the column of the guarded table at `position` among the
    /// operands, naming rows of `level`.
    One {
        position: usize,
        column: ColumnName,
        level: TableId,
    },
    /// Several columns of keys, each at its position among the operands beside the type
    /// the helper declares it in, read as the pairs the rows return beside each label.
    Pairs(Vec<(usize, &'f DB::DataType)>),
}

/// `operands` of `table` compared with the rows one call of `function` returns, columns of
/// keys beside columns of labels, as the disjunction over every label each label operand
/// can hold of that operand holding it and the key operands naming keys the rows pair with
/// those labels, the keys of one column, or the pairs of several.
///
/// A label operand is a column of an enum type, which holds one of its labels, or a literal
/// naming one, and `PostgreSQL` compares a row holding `NULL` with no row, as the
/// disjunction keeps none.
fn row_in_labelled_rows<DB: DatabaseLike>(
    operands: &[Expr],
    (function, values, set): (&DB::Function, &[Value], &HelperSet<'_, DB>),
    labelled: &[bool],
    (table, guarded): (&str, &DB::Table),
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<ClassifiedExpr, HelperRefusal> {
    let name = registry.resolved_target_name(&function.target_name());
    let operand_refusal = |operand: &Expr| HelperRefusal::CapOperand {
        capped: Capped::Policy,
        cap: name.clone(),
        operand: operand.to_string(),
    };
    let guarded_column = |column: &ColumnName| -> Result<Option<&DB::Column>, HelperRefusal> {
        Ok(guarded
            .columns(db)?
            .find(|candidate| candidate.stored_column_name() == column.as_str()))
    };
    let keys: Vec<(usize, &Expr)> = operands
        .iter()
        .zip(labelled)
        .enumerate()
        .filter(|(_, (_, labels))| !**labels)
        .map(|(position, (operand, _))| (position, operand))
        .collect();
    let read: LabelledKeys<'_, DB> = match keys.as_slice() {
        [] => {
            return Err(HelperRefusal::SeveralKeys {
                function: name,
                keys: 0,
            })
        }
        [(position, key_operand)] => {
            let column = compared_column(key_operand, table).ok_or_else(|| {
                HelperRefusal::CapLiteralsBeside {
                    capped: Capped::Policy,
                    table: table_identity(guarded).to_string(),
                    cap: name.clone(),
                }
            })?;
            let compared = guarded_column(&column)?.ok_or_else(|| operand_refusal(key_operand))?;
            let level = rows_named_by(guarded, compared, db)?
                .ok_or_else(|| names_no_rows(guarded, compared))?;
            LabelledKeys::One {
                position: *position,
                column,
                level,
            }
        }
        _ => {
            let declared: Vec<&DB::DataType> = function
                .returned_columns(db)
                .map(|(_, declared)| declared)
                .collect();
            LabelledKeys::Pairs(
                keys.iter()
                    .filter_map(|(position, _)| Some((*position, *declared.get(*position)?)))
                    .collect(),
            )
        }
    };
    let mut choices: Vec<LabelChoice> = Vec::new();
    for (((position, operand), (_, declared)), _) in operands
        .iter()
        .enumerate()
        .zip(function.returned_columns(db))
        .zip(labelled)
        .filter(|(_, labels)| **labels)
    {
        if let Some(column) = compared_column(operand, table) {
            let held = guarded_column(&column)?.ok_or_else(|| operand_refusal(operand))?;
            let labels = enum_labels(held, db).ok_or_else(|| HelperRefusal::LabelOperand {
                function: name.clone(),
                column: column.to_string(),
            })?;
            choices.push((position, Some(column), labels));
        } else {
            let Some(AttributeLiteral::Text(label)) =
                paired_literal(operand, &declared.normalized_name(db))
            else {
                return Err(operand_refusal(operand));
            };
            choices.push((position, None, vec![label]));
        }
    }
    let mut assignments: Vec<Vec<(usize, Option<&ColumnName>, &str)>> = vec![Vec::new()];
    for (position, column, labels) in &choices {
        assignments = assignments
            .into_iter()
            .flat_map(|held| {
                labels.iter().map(move |label| {
                    let mut assigned = held.clone();
                    assigned.push((*position, column.as_ref(), label.as_str()));
                    assigned
                })
            })
            .collect();
    }
    let mut disjuncts = Vec::with_capacity(assignments.len());
    for assignment in assignments {
        let labels: Vec<(usize, Value)> = assignment
            .iter()
            .map(|(position, _, label)| (*position, Value::SingleQuotedString((*label).into())))
            .collect();
        let keyed = match &read {
            LabelledKeys::One {
                position,
                column,
                level,
            } => {
                let selection = Selection {
                    key: *position,
                    labels,
                };
                let call = helper_call(
                    &ReadSet::called(function, values, set),
                    &selection,
                    column,
                    level,
                    db,
                    registry,
                )?;
                if call.arms.is_empty() {
                    continue;
                }
                PatternClass::P20DeclaredHelper(DeclaredHelper {
                    column: column.clone(),
                    call,
                })
            }
            LabelledKeys::Pairs(declared) => {
                let paired = helper_pairs(
                    &Capped::Policy,
                    &ReadSet::called(function, values, set),
                    Some(&labels),
                    db,
                    registry,
                )?;
                if paired.pairs.returns_none() {
                    continue;
                }
                let operands = declared
                    .iter()
                    .filter_map(|(position, declared)| Some((operands.get(*position)?, *declared)));
                PatternClass::P30RowInHelperPairs(row_in_pairs(
                    operands,
                    paired,
                    (table, guarded),
                    db,
                )?)
            }
        };
        let mut parts: Vec<ClassifiedExpr> = assignment
            .iter()
            .filter_map(|(_, column, label)| {
                Some(label_test((*column)?, label, db, registry, table))
            })
            .collect();
        parts.push(ClassifiedExpr {
            pattern: keyed,
            confidence: ConfidenceLevel::A,
        });
        disjuncts.push(joined(BoolOp::And, parts));
    }
    if disjuncts.is_empty() {
        // No label returns a key, so the comparison keeps no row.
        return Ok(ClassifiedExpr {
            pattern: PatternClass::P10ConstantBool(ConstantBool { value: false }),
            confidence: ConfidenceLevel::A,
        });
    }
    Ok(joined(BoolOp::Or, disjuncts))
}

/// `parts` joined by `op`, the one part alone where there is one.
fn joined(op: BoolOp, parts: Vec<ClassifiedExpr>) -> ClassifiedExpr {
    match <[ClassifiedExpr; 1]>::try_from(parts) {
        Ok([part]) => part,
        Err(parts) => ClassifiedExpr {
            confidence: composite_confidence(&parts),
            pattern: PatternClass::P8Composite(Composite { op, parts }),
        },
    }
}

/// `<column> = '<label>'` on the guarded row, graded as the policy writing it is.
fn label_test<DB: DatabaseLike>(
    column: &ColumnName,
    label: &str,
    db: &DB,
    registry: &FunctionRegistry,
    table: &str,
) -> ClassifiedExpr {
    let confidence = if registry.is_confirmed_attribute_column(db, table, column.as_str()) {
        ConfidenceLevel::A
    } else {
        ConfidenceLevel::B
    };
    ClassifiedExpr {
        pattern: PatternClass::P9AttributeCondition(AttributeCondition {
            column: column.clone(),
            value_description: format!("'{label}'"),
            predicate: Some(AttributePredicate {
                column: column.clone(),
                test: AttributeTest::Compare {
                    operator: AttributeOperator::Eq,
                    value: AttributeLiteral::Text(label.to_string()),
                },
            }),
            request_predicate: None,
        }),
        confidence,
    }
}

/// The labels of the enum type `column` holds, in the order the type declares them, `None`
/// where it is of no enum type.
fn enum_labels<DB: DatabaseLike>(column: &DB::Column, db: &DB) -> Option<Vec<String>> {
    let enumeration = column.data_type(db).enumeration(db)?;
    matches!(enumeration.kind(), EnumerationKind::Enum).then(|| {
        enumeration
            .into_members()
            .map(|member| member.label().to_string())
            .collect()
    })
}

/// The literal `operand` writes, plain or a quoted string cast only to `declared`, the type
/// a helper declares the column it pairs with in, so the tuple query coerces it alike.
fn paired_literal(operand: &Expr, declared: &str) -> Option<AttributeLiteral> {
    let mut cast = false;
    let mut converted = false;
    let peeled = peel_noting_casts(operand, |data_type| {
        cast = true;
        converted |=
            sql_traits::utils::normalize_postgres_type(&normalize_sqlparser_type(data_type))
                != declared;
    });
    match peeled {
        Expr::Value(value)
            if !converted
                && (!cast
                    || matches!(
                        value.value,
                        Value::SingleQuotedString(_) | Value::DollarQuotedString(_)
                    )) =>
        {
            literal(&value.value)
        }
        _ => None,
    }
}

/// The helper `query` calls compared with `compared`, `None` where `query` calls no
/// declared helper or `compared` is no column of `table`.
///
/// `query` calls a helper returning one column, or reads one column of the rows a helper
/// returning `TABLE (...)` returns, which [`helper_call`] reads only as keys beside labels.
fn helper_compared_with<'db, DB: DatabaseLike>(
    compared: &Expr,
    query: &Query,
    db: &'db DB,
    registry: &FunctionRegistry,
    table: &str,
    helper_sets: &HelperSets<'db, DB>,
) -> Option<Result<DeclaredHelper, HelperRefusal>> {
    let (function, arguments, overloaded, key) = match declared_call(query, db, registry) {
        Some((function, arguments, overloaded)) => (function, arguments, overloaded, 0),
        None => column_read_in_from(query, db, registry)?,
    };
    let column = compared_column(compared, table)?;
    let guarded = lookup_table(db, table)?;
    let guarded_column = guarded
        .columns(db)
        .ok()?
        .find(|candidate| candidate.stored_column_name() == column.as_str())?;

    Some(if overloaded {
        Err(HelperRefusal::Overloaded {
            function: registry.resolved_target_name(&function.target_name()),
        })
    } else {
        declared_helper(
            (function, arguments, key),
            column,
            guarded,
            guarded_column,
            db,
            registry,
            helper_sets,
        )
    })
}

/// The declared helper `query` calls with its arguments, and whether another declaration
/// takes the same number of them. `None` where `query` calls no declared helper, or reads
/// a call returning several columns through `*`.
fn declared_call<'query, 'db, DB: DatabaseLike>(
    query: &'query Query,
    db: &'db DB,
    registry: &FunctionRegistry,
) -> Option<(&'db DB::Function, &'query [FunctionArg], bool)> {
    let called = called_helper(query)?;
    let (function, overloaded) =
        declared_function(called.name, called.arguments.len(), db, registry)?;
    if called.every_column && function.returned_columns(db).count() > 1 {
        return None;
    }
    Some((function, called.arguments, overloaded))
}

/// The declared helper `name` calls with `arguments` arguments, and whether another
/// declaration takes as many. `None` where the call reaches no declared helper.
fn declared_function<'db, DB: DatabaseLike>(
    name: &ObjectName,
    arguments: usize,
    db: &'db DB,
    registry: &FunctionRegistry,
) -> Option<(&'db DB::Function, bool)> {
    let mut reached = db
        .functions()
        .filter(|declared| call_matches_declared(name, *declared, db))
        .filter(|declared| declared.stored_argument_names(db).count() == arguments);
    let function = reached.next()?;
    if !registry.declares_helper(function) {
        return None;
    }
    Some((function, reached.next().is_some()))
}

/// The compared value and the query of the three spellings of set membership, the
/// classifier having already taken the parentheses around the whole off.
fn helper_set_operands(expr: &Expr) -> Option<(&Expr, &Query)> {
    match expr {
        Expr::In {
            expr: compared,
            target: InTarget::Subquery(query),
            negated: false,
            global: false,
        } => Some((compared, query)),
        Expr::AnyOp {
            left,
            compare_op: BinaryOperator::Eq,
            right,
            ..
        } => Some((left, set_query(right)?)),
        _ => None,
    }
}

/// The compared value and the query of the three spellings of set exclusion, which
/// `PostgreSQL` evaluates alike, `NULL` included.
fn excluded_set_operands(expr: &Expr) -> Option<(&Expr, &Query)> {
    match expr {
        Expr::UnaryOp {
            op: UnaryOperator::Not,
            expr,
        } => helper_set_operands(unparenthesize(expr)),
        Expr::In {
            expr: compared,
            target: InTarget::Subquery(query),
            negated: true,
            global: false,
        } => Some((compared, query)),
        Expr::AllOp {
            left,
            compare_op: BinaryOperator::NotEq,
            right,
        } => Some((left, set_query(right)?)),
        _ => None,
    }
}

/// The one call a set query reads.
struct CalledHelper<'query> {
    /// The function called.
    name: &'query ObjectName,
    /// Its arguments.
    arguments: &'query [FunctionArg],
    /// Whether the query reads every column the call returns through `*`, which is its one
    /// value only where the call returns one column.
    every_column: bool,
}

/// The one call a set query reads, `None` where the query reads anything else or keeps
/// fewer rows than the call returns.
fn called_helper(query: &Query) -> Option<CalledHelper<'_>> {
    match projected_select(query) {
        Some(select) => projected_call(select),
        None => call_read_in_from(query),
    }
}

/// The call `SELECT h(...)` makes, reading no table and keeping its one row.
fn projected_call(select: &Select) -> Option<CalledHelper<'_>> {
    let [SelectItem::UnnamedExpr(Expr::Function(call))
    | SelectItem::ExprWithAlias {
        expr: Expr::Function(call),
        ..
    }] = select.projection.as_slice()
    else {
        return None;
    };
    let FunctionArguments::List(list) = &call.args else {
        return None;
    };
    let plain_call = call.over.is_none()
        && call.filter.is_none()
        && call.null_treatment.is_none()
        && call.within_group.is_empty()
        && matches!(call.parameters, FunctionArguments::None)
        && list.duplicate_treatment.is_none()
        && list.clauses.is_empty();
    plain_call.then_some(CalledHelper {
        name: &call.name,
        arguments: list.args.as_slice(),
        every_column: false,
    })
}

/// The call `SELECT c FROM h(...) a(c)` or `SELECT * FROM h(...)` reads as its only
/// relation, projecting the one column a set-returning function of a base type returns
/// and keeping every row.
fn call_read_in_from(query: &Query) -> Option<CalledHelper<'_>> {
    let read = function_read(query)?;
    let function = read.name.0.last()?.as_ident()?;
    let (relation, column) = returned_column(function, read.alias)?;
    let every_column = reads_every_column(&read.select.projection, relation);
    let reads_column = every_column
        || matches!(read.select.projection.as_slice(), [SelectItem::UnnamedExpr(projected)
            | SelectItem::ExprWithAlias { expr: projected, .. }]
            if projects_column(unparenthesize(projected), relation, &stored_ident_name(column)));
    reads_column.then_some(CalledHelper {
        name: read.name,
        arguments: read.arguments,
        every_column,
    })
}

/// One function call a query reads as its only relation, keeping every row it returns.
struct FunctionRead<'query> {
    /// The query's `SELECT`.
    select: &'query Select,
    /// The function called.
    name: &'query ObjectName,
    /// The alias the call is read under.
    alias: Option<&'query TableAlias>,
    /// Its arguments.
    arguments: &'query [FunctionArg],
}

/// The call `query` reads as its only relation, with no filter, join or clause thinning
/// the rows it returns.
///
/// The factor is spelled exhaustively so a field the parser adds to a `FROM` item is a
/// compile error here rather than a set admitted without a proof.
fn function_read(query: &Query) -> Option<FunctionRead<'_>> {
    if set_limiting_clause(query).is_some() {
        return None;
    }
    let select = query_select(query)?;
    let [TableWithJoins { relation, joins }] = select.from.as_slice() else {
        return None;
    };
    if !joins.is_empty()
        || select.selection.is_some()
        || select_result_shaping_clause(select).is_some()
    {
        return None;
    }
    let TableFactor::Table {
        name,
        alias,
        args: Some(TableFunctionArgs {
            args,
            settings: None,
        }),
        version: None,
        sample: None,
        json_path: None,
        with_hints,
        with_ordinality: false,
        partitions,
        index_directives,
        inheritance: None,
    } = relation
    else {
        return None;
    };
    // Hints, partitions and index directives are other dialects' syntax, which a
    // PostgreSQL dump never carries, so any of them leaves the set unproven.
    let plain = with_hints.is_empty() && partitions.is_empty() && index_directives.is_empty();
    plain.then_some(FunctionRead {
        select,
        name,
        alias: alias.as_ref(),
        arguments: args,
    })
}

/// One call of a declared helper returning `TABLE (...)` a query reads as its only
/// relation.
struct TableRead<'query, 'db, DB: DatabaseLike> {
    /// The call as the query reads it.
    read: FunctionRead<'query>,
    /// The helper the call reaches.
    function: &'db DB::Function,
    /// Whether another declaration takes as many arguments.
    overloaded: bool,
    /// The name the query reads the call's rows under.
    relation: &'query Ident,
    /// The name the query reads each column the helper returns by, in order.
    names: Vec<String>,
}

/// The call of a declared helper returning `TABLE (...)` `query` reads as its only relation,
/// `None` where it reads anything else.
fn table_read<'query, 'db, DB: DatabaseLike>(
    query: &'query Query,
    db: &'db DB,
    registry: &FunctionRegistry,
) -> Option<TableRead<'query, 'db, DB>> {
    let read = function_read(query)?;
    let (function, overloaded) = declared_function(read.name, read.arguments.len(), db, registry)?;
    let relation = match read.alias {
        Some(alias) => &alias.name,
        None => read.name.0.last()?.as_ident()?,
    };
    // An alias listing columns renames the first ones the call returns.
    let renamed = read.alias.map_or(&[][..], |alias| alias.columns.as_slice());
    let returned: Vec<_> = function
        .returned_columns(db)
        .map(|(name, _)| name)
        .collect();
    if returned.len() < 2
        || renamed.len() > returned.len()
        || renamed.iter().any(|column| column.data_type.is_some())
    {
        return None;
    }
    let names = returned
        .iter()
        .enumerate()
        .map(|(position, name)| {
            renamed.get(position).map_or_else(
                || stored_identifier(name.name(), name.name_is_quoted()),
                |column| stored_ident_name(&column.name),
            )
        })
        .map(alloc::borrow::Cow::into_owned)
        .collect();
    Some(TableRead {
        read,
        function,
        overloaded,
        relation,
        names,
    })
}

/// The declared helper returning `TABLE (...)` whose every column `query` reads from the
/// one call it reads, through `*` or naming each in the order the helper returns them,
/// beside the call's arguments and whether another declaration takes as many. `None`
/// where `query` reads anything else.
fn pairs_read_in_from<'query, 'db, DB: DatabaseLike>(
    query: &'query Query,
    db: &'db DB,
    registry: &FunctionRegistry,
) -> Option<(&'db DB::Function, &'query [FunctionArg], bool)> {
    let TableRead {
        read,
        function,
        overloaded,
        relation,
        names,
    } = table_read(query, db, registry)?;
    let reads_every = reads_every_column(&read.select.projection, relation)
        || (read.select.projection.len() == names.len()
            && read
                .select
                .projection
                .iter()
                .zip(&names)
                .all(|(item, column)| {
                    matches!(item, SelectItem::UnnamedExpr(projected)
                    | SelectItem::ExprWithAlias { expr: projected, .. }
                    if projects_column(unparenthesize(projected), relation, column))
                }));
    reads_every.then_some((function, read.arguments, overloaded))
}

/// Whether `projection` is a lone `*`, or `relation.*`, keeping every column `relation`
/// returns as it returns them.
fn reads_every_column(projection: &[SelectItem], relation: &Ident) -> bool {
    match projection {
        [SelectItem::Wildcard(options)] => adds_nothing(options),
        [SelectItem::QualifiedWildcard(
            SelectItemQualifiedWildcardKind::ObjectName(qualifier),
            options,
        )] => {
            matches!(qualifier.0.as_slice(), [part] if part
                .as_ident()
                .is_some_and(|part| stored_ident_name(part) == stored_ident_name(relation)))
                && adds_nothing(options)
        }
        _ => false,
    }
}

/// The declared helper returning `TABLE (...)` one of whose columns `query` reads alone from
/// the one call it reads, beside the call's arguments, whether another declaration takes as
/// many, and the position of the column read. `None` where `query` reads anything else.
fn column_read_in_from<'query, 'db, DB: DatabaseLike>(
    query: &'query Query,
    db: &'db DB,
    registry: &FunctionRegistry,
) -> Option<(&'db DB::Function, &'query [FunctionArg], bool, usize)> {
    let TableRead {
        read,
        function,
        overloaded,
        relation,
        names,
    } = table_read(query, db, registry)?;
    let [SelectItem::UnnamedExpr(projected)
    | SelectItem::ExprWithAlias {
        expr: projected, ..
    }] = read.select.projection.as_slice()
    else {
        return None;
    };
    let position = names
        .iter()
        .position(|column| projects_column(unparenthesize(projected), relation, column))?;
    Some((function, read.arguments, overloaded, position))
}

/// Whether a `*` keeps every column as the relation returns it, which every option other
/// dialects add to it changes.
fn adds_nothing(options: &WildcardAdditionalOptions) -> bool {
    matches!(
        options,
        WildcardAdditionalOptions {
            wildcard_token: _,
            opt_ilike: None,
            opt_exclude: None,
            opt_except: None,
            opt_replace: None,
            opt_rename: None,
            opt_alias: None,
        }
    )
}

/// The relation name and the column name `PostgreSQL` gives the one column a function of
/// a base type returns, which is the alias's column where it lists one, else the alias,
/// else the function's own name.
fn returned_column<'a>(
    function: &'a Ident,
    alias: Option<&'a TableAlias>,
) -> Option<(&'a Ident, &'a Ident)> {
    let Some(alias) = alias else {
        return Some((function, function));
    };
    match alias.columns.as_slice() {
        [] => Some((&alias.name, &alias.name)),
        [column] if column.data_type.is_none() => Some((&alias.name, &column.name)),
        _ => None,
    }
}

/// Whether `projected` reads the column stored as `column` of `relation`, bare or
/// qualified by the relation.
fn projects_column(projected: &Expr, relation: &Ident, column: &str) -> bool {
    match projected {
        Expr::Identifier(read) => stored_ident_name(read) == column,
        Expr::CompoundIdentifier(parts) => matches!(
            parts.as_slice(),
            [qualifier, read] if stored_ident_name(qualifier) == stored_ident_name(relation)
                && stored_ident_name(read) == column
        ),
        _ => false,
    }
}

/// The guarded table's column the set is compared with, uncast.
pub(super) fn compared_column(expr: &Expr, table: &str) -> Option<ColumnName> {
    let column = match expr {
        Expr::Nested(inner) => return compared_column(inner, table),
        Expr::Identifier(column) => column,
        Expr::CompoundIdentifier(parts) => match parts.as_slice() {
            [qualifier, column] if stored_ident_name(qualifier) == stored_relation_name(table) => {
                column
            }
            _ => return None,
        },
        _ => return None,
    };
    Some(ColumnName::from_stored(stored_ident_name(column)))
}

/// The column of `table` under one or more casts of `expr`, under any parentheses.
fn cast_column(expr: &Expr, table: &str) -> Option<ColumnName> {
    let mut cast = false;
    let peeled = peel_noting_casts(expr, |_| cast = true);
    cast.then(|| compared_column(peeled, table)).flatten()
}

/// The value an argument passes, a literal under any parentheses and casts that render
/// it as text, which is how `pg_dump` spells `'read'` (`'read'::text`).
fn argument_value(argument: &FunctionArg) -> Option<&Value> {
    let FunctionArg::Unnamed(FunctionArgExpr::Expr(argument)) = argument else {
        return None;
    };
    match peeled_as_text(argument)? {
        Expr::Value(value) => Some(&value.value),
        _ => None,
    }
}

/// The pattern for one call of `function` whose column at `key` is compared with `column`
/// of `guarded`.
fn declared_helper<'db, DB: DatabaseLike>(
    (function, arguments, key): (&'db DB::Function, &[FunctionArg], usize),
    column: ColumnName,
    guarded: &DB::Table,
    guarded_column: &DB::Column,
    db: &DB,
    registry: &FunctionRegistry,
    helper_sets: &HelperSets<'db, DB>,
) -> Result<DeclaredHelper, HelperRefusal> {
    let (values, set) = helper_sets.answered(function, arguments, registry)?;
    let named = compared_rows(guarded, guarded_column, &set, db)?;
    let selection = Selection {
        key,
        labels: Vec::new(),
    };
    let call = helper_call(
        &ReadSet::called(function, &values, &set),
        &selection,
        &column,
        &named,
        db,
        registry,
    )?;
    Ok(DeclaredHelper { column, call })
}

/// The table whose rows `column` of `table` names, compared with the keys `set` returns.
///
/// A key pairing `column` with a key column is a link the model stores typed by that
/// table, so it types the comparison, and a single-column key into another column refuses
/// as in [`rows_named_by`]. A column no such key holds names the rows of the one table the
/// set covers, as membership in a set of that table's keys types it, since a wider key it
/// follows into another column only bounds its values, as an organization's own resource
/// row makes its key a resource's whatever the key into the organization says. Only where
/// the set covers no one table do those keys type the column.
fn compared_rows<DB: DatabaseLike>(
    table: &DB::Table,
    column: &DB::Column,
    set: &HelperSet<'_, DB>,
    db: &DB,
) -> Result<TableId, HelperRefusal> {
    if let Some(keyed) = named_rows(table, column, db, &mut KeyWalk::default(), false)? {
        return Ok(keyed);
    }
    if let Some(covered) = set.covered_table() {
        return Ok(table_identity(covered));
    }
    rows_named_by(table, column, db)?.ok_or_else(|| names_no_rows(table, column))
}

/// The pattern for one call of `function` the request's value `source` is compared with.
fn request_value_in_helper_set<'db, DB: DatabaseLike>(
    function: &'db DB::Function,
    arguments: &[FunctionArg],
    source: &DeclaredSource,
    registry: &FunctionRegistry,
    helper_sets: &HelperSets<'db, DB>,
) -> Result<RequestValueInHelperSet, HelperRefusal> {
    let (values, set) = helper_sets.answered(function, arguments, registry)?;
    let name = registry.resolved_target_name(&function.target_name());
    let mut arms = Vec::with_capacity(set.arms().len());
    for arm in set.arms() {
        // Only an arm returning the same rows to every request is a fact the loader
        // can state once.
        let grant = match arm {
            HelperArm::Grant(grant)
                if matches!(grant.granted_to(), GrantedTo::Anyone)
                    && grant.gate().is_none()
                    && grant.unset_settings().is_empty()
                    && grant.set_settings().is_empty() =>
            {
                grant
            }
            _ => {
                return Err(HelperRefusal::RequestDependentValues {
                    function: name,
                    setting: source.setting_key().to_string(),
                })
            }
        };
        bounded_by_no_time(&name, grant)?;
        uncapped(&name, grant, registry)?;
        unjoined(&name, grant, registry)?;
        let column = granted_column(&name, grant)?;
        arms.push(HelperValues {
            table: table_identity(grant.table()),
            value_column: ColumnName::from_stored(column.stored_column_name()),
            predicates: grant.restrictions().iter().map(restriction).collect(),
        });
    }
    Ok(RequestValueInHelperSet {
        source: source.clone(),
        function: name,
        arguments: values.iter().map(ToString::to_string).collect(),
        arms,
    })
}

/// Refuses an arm keeping rows by the statement time, which the gate stating a set
/// compared with a request value does not carry.
fn bounded_by_no_time<DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'_, DB>,
) -> Result<(), HelperRefusal> {
    if grant.time_bounds().is_empty() {
        return Ok(());
    }
    Err(HelperRefusal::TimeBoundedRequestValues {
        function: function.to_string(),
        table: table_identity(grant.table()).to_string(),
    })
}

/// The sets the declared helpers of one database return under one deployment, each
/// answered once per call and handed to every later call written alike.
///
/// A set depends only on the helper, the literals a call passes it and the deployment,
/// so policies calling one helper alike read its body once. A body reading the role a
/// request selected, by passing `current_setting('role')` to another helper, is read
/// once for each acting role instead.
pub struct HelperSets<'db, DB: DatabaseLike> {
    /// The database the helpers belong to.
    db: &'db DB,
    /// The deployment the sets are answered under, `None` where nobody declared one,
    /// which refuses every helper.
    deployment: Option<&'db Deployment>,
    /// The answers so far.
    answered: RefCell<BTreeMap<AnswerKey<'db>, CallAnswers<'db, DB>>>,
}

/// The helper's address in its database and the acting role its answers were answered
/// for, `None` for answers holding for every acting role.
type AnswerKey<'db> = (usize, Option<&'db str>);

/// What `sql-traits` answers for each call of one declared helper for one [`AnswerKey`],
/// keyed on the literals the call passes it.
type CallAnswers<'db, DB> = BTreeMap<Vec<Value>, Result<Rc<HelperSet<'db, DB>>, HelperSetError>>;

impl<'db, DB: DatabaseLike> HelperSets<'db, DB> {
    /// No set answered yet for the helpers of `db` under `deployment`.
    #[must_use]
    pub fn new(db: &'db DB, deployment: Option<&'db Deployment>) -> Self {
        Self {
            db,
            deployment,
            answered: RefCell::new(BTreeMap::new()),
        }
    }

    /// The literal arguments of one call of `function` and the set it returns for them to
    /// a request acting as the role `registry` classifies for.
    fn answered(
        &self,
        function: &'db DB::Function,
        arguments: &[FunctionArg],
        registry: &FunctionRegistry,
    ) -> Result<(Vec<Value>, Rc<HelperSet<'db, DB>>), HelperRefusal> {
        let name = registry.resolved_target_name(&function.target_name());
        let mut values = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let value =
                argument_value(argument).ok_or_else(|| HelperRefusal::NonLiteralArgument {
                    function: name.clone(),
                    argument: argument.to_string(),
                })?;
            values.push(value.clone());
        }
        let deployment = self.deployment.ok_or_else(|| HelperRefusal::NoDeployment {
            function: name.clone(),
        })?;
        let address = core::ptr::from_ref(function).addr();
        let shared = self.answer(function, &values, deployment, (address, None));
        let answer = match (shared, registry.classified_acting_role()) {
            // Only a body reading the role a request selected is refused an answer for
            // every acting role.
            (Err(HelperSetError::NoActingRole { .. }), Some(role)) => {
                let role = deployment.acting_roles().find(|acting| *acting == role);
                self.answer(function, &values, deployment, (address, role))
            }
            (shared, _) => shared,
        };
        let set = answer.map_err(|source| HelperRefusal::Unanswered {
            function: name,
            source: Box::new(source),
        })?;
        Ok((values, set))
    }

    /// The set `function` returns for `values` to a request acting as the role `key`
    /// names, or to every request where it names none, answered once per `key`.
    fn answer(
        &self,
        function: &'db DB::Function,
        values: &[Value],
        deployment: &'db Deployment,
        key: AnswerKey<'db>,
    ) -> Result<Rc<HelperSet<'db, DB>>, HelperSetError> {
        let known = self
            .answered
            .borrow()
            .get(&key)
            .and_then(|calls| calls.get(values))
            .cloned();
        known.unwrap_or_else(|| {
            let answer = function
                .helper_set(
                    values,
                    deployment,
                    key.1,
                    self.db,
                    &[
                        ArmCondition::Exclusion,
                        ArmCondition::UnsetSetting,
                        ArmCondition::SetSetting,
                        ArmCondition::EdgeCondition,
                        ArmCondition::ParentCondition,
                        ArmCondition::Cap,
                    ],
                )
                .map(Rc::new);
            self.answered
                .borrow_mut()
                .entry(key)
                .or_default()
                .insert(values.to_vec(), answer.clone());
            answer
        })
    }
}

/// The columns of a helper's rows a call reads: its keys, and the label each column of
/// labels has to hold.
#[derive(Debug, Clone, Default)]
struct Selection {
    /// The position of the column of keys, the one column of a helper returning one.
    key: usize,
    /// Each column of labels read at one label, beside that label, in the order the helper
    /// returns those columns. A column of labels not listed holds any of them.
    labels: Vec<(usize, Value)>,
}

/// What an arm returning `returned` returns at a selection: its column of keys, and each
/// column it reads where the selection reads a label, beside that label.
struct Selected<'s, S> {
    /// What the arm returns in the column of keys.
    key: S,
    /// Each column the arm reads a label off, beside the label it has to hold.
    labels: Vec<(S, &'s Value)>,
}

impl Selection {
    /// What an arm of `function` returning `returned` returns at this selection, `None`
    /// where it lists labels without the one the selection reads.
    fn of<'s, S: Copy>(
        &'s self,
        function: &str,
        returned: &[Returned<S>],
    ) -> Result<Option<Selected<'s, S>>, HelperRefusal> {
        let Some(Returned::Read(key)) = returned.get(self.key) else {
            return Err(HelperRefusal::LabelledKey {
                function: function.to_string(),
            });
        };
        let mut labels = Vec::new();
        for (position, label) in &self.labels {
            match returned.get(*position) {
                Some(Returned::Labels(listed)) if listed.contains(label) => {}
                Some(Returned::Read(read)) => labels.push((*read, label)),
                Some(Returned::Labels(_)) | None => return Ok(None),
            }
        }
        Ok(Some(Selected { key: *key, labels }))
    }
}

/// Which of the `width` columns `set` returns are columns of labels, some arm returning
/// labels in it, itself or through the helper it calls.
fn label_columns<DB: DatabaseLike>(set: &HelperSet<'_, DB>, width: usize, db: &DB) -> Vec<bool> {
    let mut labelled = vec![false; width];
    for arm in set.arms() {
        match arm {
            HelperArm::Grant(grant) => {
                for (column, returned) in labelled.iter_mut().zip(grant.returned()) {
                    *column |= matches!(returned, Returned::Labels(_));
                }
            }
            HelperArm::Called(called) => {
                let read = ReadSet::read(called.source(), called.set());
                let labelled_by_callee = label_columns(read.set, read.width(db), db);
                for (column, returned) in labelled.iter_mut().zip(called.returned()) {
                    *column |= match returned {
                        Returned::Labels(_) => true,
                        Returned::Read(position) => {
                            labelled_by_callee.get(*position) == Some(&true)
                        }
                    };
                }
            }
            HelperArm::Parent(_) | HelperArm::Walk(_) | HelperArm::Setting(_) => {}
        }
    }
    labelled
}

/// The rows a set holds, read from `function` called with `arguments`, or from `item` of
/// its body where the set is one, as the model names them.
struct ReadSet<'a, 'db, DB: DatabaseLike> {
    /// The helper called, or the one whose body declares `item`.
    function: &'db DB::Function,
    /// The arguments the helper is answered for.
    arguments: &'a [Value],
    /// The item of the helper's body the rows come from, `None` for the rows the helper
    /// returns.
    item: Option<&'a BodyItem<'db, DB>>,
    /// The rows.
    set: &'a HelperSet<'db, DB>,
}

impl<'a, 'db, DB: DatabaseLike> ReadSet<'a, 'db, DB> {
    /// The rows `set` holds, the ones a policy's call of `function` with `arguments`
    /// returns.
    fn called(
        function: &'db DB::Function,
        arguments: &'a [Value],
        set: &'a HelperSet<'db, DB>,
    ) -> Self {
        Self {
            function,
            arguments,
            item: None,
            set,
        }
    }

    /// The rows `set` holds, the ones an arm reads from `source`.
    fn read(source: &'a SetSource<'db, DB>, set: &'a HelperSet<'db, DB>) -> Self {
        let (call, item) = match source {
            SetSource::Helper(call) => (call, None),
            SetSource::Item(item) => (item.helper(), Some(item)),
        };
        Self {
            function: call.function(),
            arguments: call.arguments(),
            item,
            set,
        }
    }

    /// How many columns each row holds.
    fn width(&self, db: &DB) -> usize {
        match self.item {
            Some(item) => item.columns().len(),
            None => self.function.returned_columns(db).count(),
        }
        .max(1)
    }

    /// The item's name as `PostgreSQL` stores it.
    fn item_name(&self) -> Option<String> {
        self.item
            .map(|item| stored_identifier(item.name(), item.name_is_quoted()).into_owned())
    }

    /// Where the rows come from as a refusal names it, the helper, or the item and the
    /// helper declaring it.
    fn named(&self, registry: &FunctionRegistry) -> String {
        let helper = registry.resolved_target_name(&self.function.target_name());
        match self.item {
            Some(item) => format!("{} of {helper}", item.name()),
            None => helper,
        }
    }

    /// Refuses the rows unless the helper they come from is declared, read in a body of
    /// `function`.
    fn declared(&self, function: &str, registry: &FunctionRegistry) -> Result<(), HelperRefusal> {
        if registry.declares_helper(self.function) {
            return Ok(());
        }
        Err(HelperRefusal::UndeclaredCallee {
            function: function.to_string(),
            called: registry.resolved_target_name(&self.function.target_name()),
        })
    }
}

/// One call and what it returns at `selection`, read at `named`, the table whose rows
/// `compared` names, else at the first table along `named`'s keys whose rows the call
/// returns.
///
/// A key referencing another table's key names that table's rows too, so a call returning
/// the keys of a table `named` extends, as an ownable's key is a resource's, is read at
/// that table.
fn helper_call<DB: DatabaseLike>(
    call: &ReadSet<'_, '_, DB>,
    selection: &Selection,
    compared: &ColumnName,
    named: &TableId,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<HelperCall, HelperRefusal> {
    let mut level = named.clone();
    let mut tried = Vec::new();
    loop {
        match helper_call_at(call, selection, compared, &level, db, registry) {
            Err(HelperRefusal::OtherLevel {
                named, returned, ..
            }) if *named == level
                && !tried.contains(&*returned)
                && keys_name_rows_of(&level, &returned, db)? =>
            {
                tried.push(core::mem::replace(&mut level, *returned));
            }
            answer => return answer,
        }
    }
}

/// One call and what it returns at `selection`, refused unless every arm, and every grant
/// arm a walk's final query keeps the rows to, returns keys of `level` or of a table whose
/// key references `level`'s.
///
/// The call's rows are read as keys only in a column holding no labels, every other
/// column holding labels, so the keys it returns at a label are the ones its rows pair
/// with that label.
fn helper_call_at<DB: DatabaseLike>(
    read: &ReadSet<'_, '_, DB>,
    selection: &Selection,
    compared: &ColumnName,
    level: &TableId,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<HelperCall, HelperRefusal> {
    let name = registry.resolved_target_name(&read.function.target_name());
    let labelled = label_columns(read.set, read.width(db), db);
    if labelled.get(selection.key) != Some(&false) {
        return Err(HelperRefusal::LabelledKey { function: name });
    }
    let keys = labelled.iter().filter(|labels| !**labels).count();
    if keys > 1 {
        return Err(HelperRefusal::SeveralKeys {
            function: name,
            keys,
        });
    }
    let on_level = |returned: TableId| {
        if keys_name_rows_of(&returned, level, db)? {
            return Ok(());
        }
        Err(HelperRefusal::OtherLevel {
            column: compared.to_string(),
            named: Box::new(level.clone()),
            function: name.clone(),
            returned: Box::new(returned),
        })
    };
    // A grant arm and the rows it returns at the selection, `None` where it returns none.
    let grant_at = |grant: &GrantArm<'_, DB>| {
        let Some(selected) = selection.of(&name, grant.returned())? else {
            return Ok(None);
        };
        let column = selected.key;
        let read_labels = selected
            .labels
            .iter()
            .map(|(read, label)| AttributePredicate {
                column: ColumnName::from_stored(read.stored_column_name()),
                test: AttributeTest::In(literal(label).into_iter().collect()),
            })
            .collect();
        let returned = rows_returned_by(grant.table(), column, db)?
            .ok_or_else(|| names_no_rows(grant.table(), column))?;
        let lowered = helper_grant(
            &name,
            grant,
            (core::slice::from_ref(&column), read_labels),
            Some(level),
            db,
            registry,
        )?;
        Ok::<_, HelperRefusal>(Some((returned, lowered)))
    };
    let mut arms = Vec::with_capacity(read.set.arms().len());
    for arm in read.set.arms() {
        let (returned, arm) = match arm {
            HelperArm::Grant(grant) => {
                let Some((returned, lowered)) = grant_at(grant)? else {
                    continue;
                };
                (returned, HelperSetArm::Grant(Box::new(lowered)))
            }
            HelperArm::Parent(parent) => (
                table_identity(parent.child_table()),
                HelperSetArm::Parent(helper_parent(&name, parent, db, registry)?),
            ),
            HelperArm::Walk(walk) => (
                table_identity(walk.tree()),
                HelperSetArm::Walk(helper_walk(&name, walk, db, registry)?),
            ),
            // Every arm of the called set is checked against `level` in its own call.
            HelperArm::Called(called) => {
                if let Some(call) =
                    called_call(&name, called, selection, compared, level, db, registry)?
                {
                    if !call.arms.is_empty() {
                        arms.push(HelperSetArm::Called(call));
                    }
                }
                continue;
            }
            // The request names the level's rows by their key, whatever rows exist.
            HelperArm::Setting(setting) => {
                if let Some(setting) =
                    setting_at_call(&name, setting, selection, level, db, registry)?
                {
                    arms.push(HelperSetArm::Setting(setting));
                }
                continue;
            }
        };
        on_level(returned)?;
        arms.push(arm);
    }
    let reselected = read
        .set
        .selection()
        .map(|kept| {
            kept.iter()
                .filter_map(|grant| grant_at(grant).transpose())
                .map(|at| {
                    let (returned, lowered) = at?;
                    on_level(returned)?;
                    Ok(lowered)
                })
                .collect::<Result<Vec<_>, HelperRefusal>>()
        })
        .transpose()?;
    Ok(HelperCall {
        function: name,
        arguments: read.arguments.iter().map(ToString::to_string).collect(),
        item: read.item_name(),
        labels: selection
            .labels
            .iter()
            .map(|(_, label)| label.to_string())
            .collect(),
        level: level.clone(),
        arms,
        selection: reselected,
    })
}

/// The setting `arm` of `function` returns at `selection`, its key compared with the key
/// of `level`'s rows, `None` where a label it is read at is no text a request decides
/// equality by, which no row the request presents holds.
fn setting_at_call<DB: DatabaseLike>(
    function: &str,
    arm: &SettingArm<'_>,
    selection: &Selection,
    level: &TableId,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<Option<RequestSetting>, HelperRefusal> {
    let columns = setting_columns(function, arm, registry)?;
    let key = single_identity_column(level, db);
    match (key, columns.types.get(selection.key)) {
        (Some(key), Some(declared)) => {
            setting_alike(
                function,
                &columns.source,
                (level, key.as_str()),
                declared,
                db,
            )?;
        }
        _ => {
            return Err(HelperRefusal::SettingUnlikeType {
                function: function.to_string(),
                table: level.to_string(),
                column: String::new(),
                setting: columns.source.setting_key().to_string(),
            })
        }
    }
    let labels: Vec<(usize, &Value)> = selection
        .labels
        .iter()
        .map(|(position, label)| (*position, label))
        .collect();
    let Some(setting) = columns.read(&[selection.key], &labels) else {
        return Ok(None);
    };
    parameter_unclaimed(function, &setting, registry)?;
    Ok(Some(setting))
}

/// The table whose rows an arm returning `column` of `table` returns, `table` itself
/// where `column` is its key, since a key referencing another table's makes each row
/// one of that table's too, and else the rows [`rows_named_by`] reads.
fn rows_returned_by<DB: DatabaseLike>(
    table: &DB::Table,
    column: &DB::Column,
    db: &DB,
) -> Result<Option<TableId>, HelperRefusal> {
    match keyed_table(table, column, db) {
        Some(own) => Ok(Some(own)),
        None => rows_named_by(table, column, db),
    }
}

/// The call `called` makes from an arm of `function`, read at the selection the arm's own
/// `selection` makes of the called helper's columns, `None` where the arm lists labels
/// without the one `selection` reads, or reads one column of the called rows at two labels.
fn called_call<DB: DatabaseLike>(
    function: &str,
    called: &CalledArm<'_, DB>,
    selection: &Selection,
    compared: &ColumnName,
    level: &TableId,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<Option<HelperCall>, HelperRefusal> {
    let read = ReadSet::read(called.source(), called.set());
    read.declared(function, registry)?;
    let Some(selected) = selection.of(function, called.returned())? else {
        return Ok(None);
    };
    let mut labels: Vec<(usize, Value)> = Vec::with_capacity(selected.labels.len());
    for (position, label) in selected.labels {
        match labels.iter().find(|(held, _)| *held == position) {
            Some((_, held)) if held != label => return Ok(None),
            Some(_) => {}
            None => labels.push((position, label.clone())),
        }
    }
    labels.sort_unstable_by_key(|(position, _)| *position);
    let selection = Selection {
        key: selected.key,
        labels,
    };
    helper_call_at(&read, &selection, compared, level, db, registry).map(Some)
}

/// Whether every key of `table` is a key of `level`, its one-column key referencing
/// `level`'s through a chain of such keys, as an organization's key is a grantee's.
fn keys_name_rows_of<DB: DatabaseLike>(
    table: &TableId,
    level: &TableId,
    db: &DB,
) -> Result<bool, HelperRefusal> {
    reaches(table, level, db, &mut KeyWalk::default())
}

/// A reading of keys referencing other tables' keys, holding the tables whose keys it is
/// passing through, so a cycle of keys ends it, the table whose rows each key it read
/// names, so no key is read twice, and the columns whose keys it is following into the
/// columns they reference, so a cycle of such keys ends it too.
#[derive(Default)]
struct KeyWalk {
    passing: Vec<TableId>,
    read: Vec<(TableId, TableId)>,
    following: Vec<(TableId, String)>,
}

/// [`keys_name_rows_of`] within `walk`.
fn reaches<DB: DatabaseLike>(
    table: &TableId,
    level: &TableId,
    db: &DB,
    walk: &mut KeyWalk,
) -> Result<bool, HelperRefusal> {
    Ok(first_along(table, db, walk, |reached, _| Ok(reached == level))?.is_some())
}

/// The first table along `table`'s chain of keys, `table` included, that `found` holds of.
fn first_along<DB: DatabaseLike>(
    table: &TableId,
    db: &DB,
    walk: &mut KeyWalk,
    mut found: impl FnMut(&TableId, &mut KeyWalk) -> Result<bool, HelperRefusal>,
) -> Result<Option<TableId>, HelperRefusal> {
    let entered = walk.passing.len();
    let mut reached = table.clone();
    let first = loop {
        if found(&reached, walk)? {
            break Some(reached);
        }
        if walk.passing.contains(&reached) {
            break None;
        }
        walk.passing.push(reached.clone());
        match key_rows(&reached, db, walk)? {
            Some(named) => reached = named,
            None => break None,
        }
    };
    walk.passing.truncate(entered);
    Ok(first)
}

/// The table whose rows the one key column of `table` names, which `walk` is passing
/// through, `None` where `table` has no one key column.
fn key_rows<DB: DatabaseLike>(
    table: &TableId,
    db: &DB,
    walk: &mut KeyWalk,
) -> Result<Option<TableId>, HelperRefusal> {
    if let Some((_, named)) = walk.read.iter().find(|(read, _)| read == table) {
        return Ok(Some(named.clone()));
    }
    let (Some(held), Some(key)) = (
        lookup_table_id(db, table),
        single_identity_column(table, db),
    ) else {
        return Ok(None);
    };
    let Some(key) = held
        .columns(db)?
        .find(|column| column.stored_column_name() == key.as_str())
    else {
        return Ok(None);
    };
    let named = named_rows(held, key, db, walk, true)?;
    if let Some(named) = &named {
        walk.read.push((table.clone(), named.clone()));
    }
    Ok(named)
}

/// The rows `parent` returns, each a row whose parent the call it reads returns, while the
/// conditions the arm puts on the row hold, read as a walk's edge conditions are.
fn helper_parent<DB: DatabaseLike>(
    function: &str,
    parent: &ParentArm<'_, DB>,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<HelperParent, HelperRefusal> {
    let read = ReadSet::read(parent.source(), parent.set());
    read.declared(function, registry)?;
    let edges = helper_edges::<DB>(parent.table(), &[parent.key()], &[parent.column()]);
    let compared = ColumnName::from_stored(parent.column().stored_column_name());
    // Without a foreign key the parent is the table the called set covers.
    let referenced = rows_named_by(parent.table(), parent.column(), db)?
        .unwrap_or_else(|| table_identity(parent.parent_table()));
    let call = helper_call(
        &read,
        &Selection::default(),
        &compared,
        &referenced,
        db,
        registry,
    )?;
    let held = held_edges(
        function,
        parent.table(),
        parent.time_bounds(),
        parent.exclusions(),
        parent.caps(),
        db,
        registry,
    )?;
    Ok(HelperParent {
        edges,
        call,
        predicates: parent.restrictions().iter().map(restriction).collect(),
        held,
    })
}

/// The edges the rows of `table` draw, each from the row `child` names to the one
/// `parent` names, the two pairing up by position.
fn helper_edges<DB: DatabaseLike>(
    table: &DB::Table,
    child: &[&DB::Column],
    parent: &[&DB::Column],
) -> TreeEdges {
    let named = |columns: &[&DB::Column]| {
        columns
            .iter()
            .map(|column| ColumnName::from_stored(column.stored_column_name()))
            .collect()
    };
    TreeEdges {
        table: table_identity(table),
        child_columns: named(child),
        parent_columns: named(parent),
    }
}

/// The walk `walk` makes, following the edge rows meeting the conditions its term puts on
/// them.
///
/// A condition on an edge row's own columns keeps the edges the walk loads. A bound against
/// the statement time, a set to stay outside or a cap holds each edge row as its own
/// object, so the edge table needs a key naming one row.
fn helper_walk<DB: DatabaseLike>(
    function: &str,
    walk: &WalkArm<'_, DB>,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<HelperWalk, HelperRefusal> {
    Ok(HelperWalk {
        edges: helper_edges::<DB>(walk.table(), walk.child(), walk.parent()),
        direction: walk.direction(),
        predicates: walk.restrictions().iter().map(restriction).collect(),
        held: held_edges(
            function,
            walk.table(),
            walk.time_bounds(),
            walk.exclusions(),
            walk.caps(),
            db,
            registry,
        )?,
    })
}

/// Each row of `table`, an edge a walk follows or a row a parent arm returns, held as its
/// own object while it meets `time_bounds`, stays outside the sets of `exclusions` and
/// meets `caps`, `None` where there are none of them, and refused unless a key names one
/// row of the table.
fn held_edges<DB: DatabaseLike>(
    function: &str,
    table: &DB::Table,
    time_bounds: &[TimeBound<'_, DB>],
    exclusions: &[sql_traits::structs::ExcludedSet<'_, DB>],
    caps: &[RowCap<'_, DB>],
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<Option<HeldEdges>, HelperRefusal> {
    if time_bounds.is_empty() && exclusions.is_empty() && caps.is_empty() {
        return Ok(None);
    }
    let held = table_identity(table);
    let identity =
        resolve_row_identity(&held, db).ok_or_else(|| HelperRefusal::JoinedTableUnkeyed {
            function: function.to_string(),
            table: held.to_string(),
        })?;
    let time_bounds: Vec<_> = time_bounds.iter().map(time_bound).collect();
    within_condition_limit(&held, &time_bounds)?;
    let mut outside = Vec::with_capacity(exclusions.len());
    let mut edge_caps = caps
        .iter()
        .map(|cap| edge_cap(function, table, &PairsCall::within(cap), db, registry))
        .collect::<Result<Vec<_>, _>>()?;
    for excluded in exclusions {
        let &[column] = excluded.columns() else {
            let operands = column_operands(excluded.columns());
            let call = PairsCall::outside(excluded, &operands);
            edge_caps.push(edge_cap(function, table, &call, db, registry)?);
            continue;
        };
        outside.push(declared_exclusion(
            function,
            (table, column),
            excluded,
            db,
            registry,
            || compared_rows(table, column, excluded.set(), db),
        )?);
    }
    Ok(Some(HeldEdges {
        identity,
        time_bounds,
        outside,
        caps: edge_caps,
    }))
}

/// The grant `grant` makes on the object `objects` name, the one row of the level for an
/// arm of a call and the pair for an arm of a cap, its rows holding each label
/// `read_labels` reads off them.
///
/// A cap comparing the one object, the arm's own key, with the keys a helper returns keeps
/// the rows the call returns at `level`, which an arm of a call reads within that call.
fn helper_grant<DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'_, DB>,
    (objects, read_labels): (&[&DB::Column], Vec<AttributePredicate>),
    level: Option<&TableId>,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<HelperGrant, HelperRefusal> {
    let (outside, held_outside) = outside_sets(function, grant, objects, level, db, registry)?;
    let held = arm_joins(function, grant, held_outside, db)?;
    let table = grant.table();
    let grantee = match grant.granted_to() {
        GrantedTo::Request(compared) => request_grantee(function, table, compared, registry)?,
        GrantedTo::Set(set) => {
            let read = ReadSet::read(set.source(), set.set());
            read.declared(function, registry)?;
            let grantee_column = ColumnName::from_stored(set.column().stored_column_name());
            let named = compared_rows(table, set.column(), set.set(), db)?;
            let call = helper_call(
                &read,
                &Selection::default(),
                &grantee_column,
                &named,
                db,
                registry,
            )?;
            HelperGrantee::Set {
                grantee_column,
                call,
            }
        }
        GrantedTo::Anyone => HelperGrantee::Anyone,
    };
    let (carried_caller, excluded) = match grant.gate() {
        None => (None, Vec::new()),
        Some(gate) => (
            carried_caller(function, gate, &grantee, registry)?,
            excluded_callers(function, gate, &grantee)?,
        ),
    };
    let absent = grant
        .unset_settings()
        .iter()
        .map(|unset| {
            presence_source(
                unset.setting(),
                (unset.raises_when_unset(), unset.reads_empty_as_unset()),
                registry,
            )
            .map_err(|reason| HelperRefusal::KeptWhileUnset {
                function: function.to_string(),
                setting: unset.setting().name().to_string(),
                reason,
            })
        })
        .collect::<Result<_, _>>()?;
    let carried = grant
        .set_settings()
        .iter()
        .map(|set| {
            presence_source(
                set.setting(),
                (set.raises_when_unset(), set.reads_empty_as_unset()),
                registry,
            )
            .map_err(|reason| HelperRefusal::KeptWhileSet {
                function: function.to_string(),
                setting: set.setting().name().to_string(),
                reason,
            })
        })
        .collect::<Result<_, _>>()?;
    let mut caps = Vec::new();
    let mut within = Vec::new();
    for cap in grant.caps() {
        match (level, objects) {
            (Some(level), [object]) if caps_own_key(cap, object) => {
                within.push(within_call(function, cap, object, level, db, registry)?);
            }
            _ => caps.push(helper_cap(
                function,
                (grant.table(), grant.joined_rows()),
                &PairsCall::within(cap),
                db,
                registry,
            )?),
        }
    }
    for excluded in grant.exclusions() {
        // A set of values compared with one column is one `outside_sets` reads.
        if let [_] = excluded.columns() {
            continue;
        }
        let operands = column_operands(excluded.columns());
        caps.push(helper_cap(
            function,
            (grant.table(), grant.joined_rows()),
            &PairsCall::outside(excluded, &operands),
            db,
            registry,
        )?);
    }
    let (caps, held) = place_caps(function, grant, objects, caps, held, db)?;
    let grant = HelperGrant {
        table: table_identity(table),
        object_columns: objects
            .iter()
            .map(|object| ColumnName::from_stored(object.stored_column_name()))
            .collect(),
        grantee,
        excluded,
        carried_caller,
        absent,
        carried,
        rows: grant_rows(table, grant.restrictions(), read_labels, db)?,
        time_bounds: grant.time_bounds().iter().map(time_bound).collect(),
        caps,
        within,
        outside,
        held,
    };
    if grant.time_bounds.len() > 1 && !row_uniquely_keys(&grant.table, &grant.tuple_key(), db) {
        return Err(HelperRefusal::MixedTimeBounds {
            table: grant.table.to_string(),
        });
    }
    within_condition_limit(&grant.table, &grant.time_bounds)?;
    Ok(grant)
}

/// Whom a grant arm's rows admit by the comparisons with the request every one of them
/// meets, a caller or another principal the request acts for compared alone, or values,
/// sets and sets of rows the request carries, any number of them.
///
/// A principal compared beside another comparison is the value the request carries for
/// it, matched on the arm's one row with the others. A tuple names one subject, so the
/// caller compared beside another comparison is refused.
fn request_grantee<DB: DatabaseLike>(
    function: &str,
    table: &DB::Table,
    compared: &[SettingComparison<'_, DB>],
    registry: &FunctionRegistry,
) -> Result<HelperGrantee, HelperRefusal> {
    // A comparison written again admits the rows it admitted once.
    let compared = match compared.split_first() {
        Some((first, rest)) if rest.iter().all(|other| same_comparison(first, other)) => {
            core::slice::from_ref(first)
        }
        _ => compared,
    };
    let column = |column: &DB::Column| ColumnName::from_stored(column.stored_column_name());
    if let [only] = compared {
        match only.operands() {
            ComparisonOperands::Principal {
                column: principal,
                kind,
                ..
            } => {
                return Ok(HelperGrantee::Principal {
                    principal_column: column(principal),
                    principal_type: TypeName::try_from((*kind).to_string()).map_err(|_| {
                        HelperRefusal::UnspellablePrincipalType {
                            function: function.to_string(),
                            kind: (*kind).to_string(),
                        }
                    })?,
                });
            }
            ComparisonOperands::Caller { column: user, .. } => {
                return Ok(HelperGrantee::Caller {
                    user_column: column(user),
                });
            }
            ComparisonOperands::Scalar { .. }
            | ComparisonOperands::Set { .. }
            | ComparisonOperands::RowSet { .. } => {}
        }
    }
    let compared = compared
        .iter()
        .map(|compared| {
            let (source, value_columns) = match compared.operands() {
                ComparisonOperands::RowSet { columns } => (
                    DeclaredSource::whole(compared.setting(), compared.value().clone()),
                    columns
                        .iter()
                        .map(|(compared, _)| column(compared))
                        .collect(),
                ),
                ComparisonOperands::Set { column: member, .. } => (
                    DeclaredSource::whole(compared.setting(), compared.value().clone()),
                    vec![column(member)],
                ),
                ComparisonOperands::Scalar { column: member, .. }
                | ComparisonOperands::Principal { column: member, .. } => (
                    compared_scalar(function, compared, registry)?,
                    vec![column(member)],
                ),
                ComparisonOperands::Caller { column: user, .. } => {
                    return Err(HelperRefusal::CallerBesideRequestValues {
                        function: function.to_string(),
                        table: table_identity(table).to_string(),
                        column: user.stored_column_name().into_owned(),
                    })
                }
            };
            Ok(ComparedValue {
                value_columns,
                source,
            })
        })
        .collect::<Result<_, _>>()?;
    Ok(HelperGrantee::RequestValues { compared })
}

/// Whether `left` and `right` compare the same columns with the same setting read alike.
fn same_comparison<DB: DatabaseLike>(
    left: &SettingComparison<'_, DB>,
    right: &SettingComparison<'_, DB>,
) -> bool {
    let (left_columns, right_columns) = (compared_columns(left), compared_columns(right));
    left.setting() == right.setting()
        && left.normalization() == right.normalization()
        && left.excludes_unset() == right.excludes_unset()
        && left.raises_when_unset() == right.raises_when_unset()
        && left_columns.len() == right_columns.len()
        && left_columns.iter().zip(&right_columns).all(
            |((left_column, left_field), (right_column, right_field))| {
                same_column::<DB>(left_column, right_column)
                    && left_field.map(core::ptr::from_ref) == right_field.map(core::ptr::from_ref)
            },
        )
}

/// The columns `comparison` compares, each beside the field of a row it is compared with.
fn compared_columns<'db, DB: DatabaseLike>(
    comparison: &SettingComparison<'db, DB>,
) -> Vec<(&'db DB::Column, Option<&'db sql_traits::structs::RowField>)> {
    match comparison.operands() {
        ComparisonOperands::Caller { column, .. }
        | ComparisonOperands::Principal { column, .. }
        | ComparisonOperands::Scalar { column, .. }
        | ComparisonOperands::Set { column, .. } => vec![(*column, None)],
        ComparisonOperands::RowSet { columns } => columns
            .iter()
            .map(|(column, field)| (*column, Some(*field)))
            .collect(),
    }
}

/// Refuses `bounds` on rows of `table` where the ways a row meets them, each a condition
/// of its own, outnumber what an `OpenFGA` model admits.
fn within_condition_limit(
    table: &TableId,
    bounds: &[HelperTimeBound],
) -> Result<(), HelperRefusal> {
    let null_kept = bounds.iter().filter(|bound| bound.keeps_null).count();
    // Each way a row meets the bounds is a condition, unless every bound is one met by
    // `NULL`, which leaves one way comparing nothing with the clock.
    let all_null = usize::from(null_kept == bounds.len());
    let conditions = u32::try_from(null_kept)
        .ok()
        .and_then(|shift| 1_usize.checked_shl(shift))
        .map(|ways| ways - all_null);
    if conditions.is_none_or(|conditions| conditions > MAX_CONDITIONS) {
        return Err(HelperRefusal::TooManyNullBounds {
            table: table.to_string(),
            bounds: null_kept,
        });
    }
    Ok(())
}

/// The sets `grant`'s rows stay outside, those read on the level's row, where the
/// compared column is the arm's object, which names that row, or the arm's row is the
/// level's row, and those read on the pair an arm of a cap returns, where the compared
/// column is one of the pair's, apart from those read on each held row of the arm.
fn outside_sets<DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'_, DB>,
    objects: &[&DB::Column],
    level: Option<&TableId>,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<(Vec<DeclaredHelper>, Vec<DeclaredHelper>), HelperRefusal> {
    let table = grant.table();
    let object = match objects {
        [object] => level.map(|level| (*object, level)),
        _ => None,
    };
    let level_row = object
        .is_some_and(|(object, level)| keyed_table(table, object, db).as_ref() == Some(level));
    let mut on_level = Vec::new();
    let mut on_row = Vec::new();
    for excluded in grant.exclusions() {
        // A set of pairs is a cap keeping the rows outside it, which `helper_grant` reads.
        let &[column] = excluded.columns() else {
            continue;
        };
        let on_object = object.filter(|(object, _)| same_column::<DB>(object, column));
        let helper =
            declared_exclusion(
                function,
                (table, column),
                excluded,
                db,
                registry,
                || match on_object {
                    Some((_, level)) => Ok(level.clone()),
                    None => compared_rows(table, column, excluded.set(), db),
                },
            )?;
        // An arm of a cap returns its pairs on no level, and every row returning a pair
        // holds the same value in each of the pair's columns.
        let on_pair = level.is_none()
            && objects
                .iter()
                .any(|object| same_column::<DB>(object, column));
        if on_object.is_some() || level_row || on_pair {
            on_level.push(helper);
        } else {
            on_row.push(helper);
        }
    }
    Ok((on_level, on_row))
}

/// The set a row of `table` stays outside of, compared on `column`, read as the rows of
/// the table `named` answers the set holds.
///
/// A set a helper not declared returns, or one a `NULL` on either side of the comparison
/// would let a row past, is refused, so no row the body leaves out is kept.
fn declared_exclusion<'db, DB: DatabaseLike>(
    function: &str,
    (table, column): (&DB::Table, &'db DB::Column),
    excluded: &sql_traits::structs::ExcludedSet<'db, DB>,
    db: &DB,
    registry: &FunctionRegistry,
    named: impl FnOnce() -> Result<TableId, HelperRefusal>,
) -> Result<DeclaredHelper, HelperRefusal> {
    let read = ReadSet::read(excluded.source(), excluded.set());
    read.declared(function, registry)?;
    let compared = ColumnName::from_stored(column.stored_column_name());
    let nullable = |source| HelperRefusal::NullableExclusion {
        function: function.to_string(),
        excluded: read.named(registry),
        source: Box::new(source),
    };
    if column.is_nullable(db) != Ok(false) {
        return Err(nullable(NullableExclusion::Compared {
            table: table_identity(table).to_string(),
            column: compared,
        }));
    }
    let call = helper_call(
        &read,
        &Selection::default(),
        &compared,
        &named()?,
        db,
        registry,
    )?;
    if let Some(source) = nullable_projection(&call, db) {
        return Err(nullable(source));
    }
    Ok(DeclaredHelper {
        column: compared,
        call,
    })
}

/// The declared scalar a grant arm compares a column with, or the value of its own its
/// normalization makes of it, which the caller sends in the scalar's place.
///
/// A read without `NULLIF` of a scalar a request may leave unset reads `''` once a
/// transaction-local value has ended, and keeps the rows holding `''`, which a request
/// omitting the value never matches in the model, so it is refused.
fn compared_scalar<DB: DatabaseLike>(
    function: &str,
    compared: &SettingComparison<'_, DB>,
    registry: &FunctionRegistry,
) -> Result<DeclaredSource, HelperRefusal> {
    let setting = compared.setting().name();
    let source = registry
        .declared_source(setting, &[])
        .filter(|source| source.is_scalar())
        .ok_or_else(|| HelperRefusal::NoDeployment {
            function: function.to_string(),
        })?;
    if source.may_be_unset() && !compared.excludes_unset() {
        return Err(HelperRefusal::UnsetReadAsEmpty {
            function: function.to_string(),
            setting: setting.to_string(),
        });
    }
    let Some(normalization) = compared.normalization() else {
        return Ok(source.clone());
    };
    let normalization = match normalization {
        sql_traits::structs::RequestNormalization::Lower => RequestNormalization::Lower,
    };
    registry
        .sources()
        .normalized(source, normalization)
        .ok_or_else(|| HelperRefusal::NormalizedKeyTaken {
            function: function.to_string(),
            setting: setting.to_string(),
            normalization: normalization.function_name(),
        })
}

/// What an arm returning the rows of a set the request carries returns, each column the
/// helper returns beside the type the deployment declares it in.
struct SettingColumns<'db> {
    /// The declared set or set of rows.
    source: DeclaredSource,
    /// For a set of rows, the declared position of the field each column holds, empty for
    /// a set.
    fields: Vec<usize>,
    /// The type each column holds.
    types: Vec<&'db DataType>,
}

impl SettingColumns<'_> {
    /// The setting read at its columns at `keys`, in order, each column at `labels`
    /// holding its label, `None` where a label is no text a request decides equality
    /// by.
    fn read(&self, keys: &[usize], labels: &[(usize, &Value)]) -> Option<RequestSetting> {
        let literals = labels
            .iter()
            .map(|(position, label)| Some((*position, literal(label)?)))
            .collect::<Option<Vec<_>>>()?;
        let whole = RequestSetting {
            source: self.source.clone(),
            fields: self.fields.clone(),
            labels: Vec::new(),
        };
        whole.at(keys, &literals)
    }
}

/// What `arm` of `function` returns, the set or set of rows the deployment declares it
/// reads.
///
/// A request leaving the setting unset reads it as `NULL` or as `''`. A read with
/// `missing_ok` turns either into no row where `''` splits into no element or `NULLIF`
/// reads it as `NULL`, while `''` read as JSON raises, as a read without `missing_ok`
/// raises on a setting never set, so both are refused where a request may leave it unset.
fn setting_columns<'db>(
    function: &str,
    arm: &SettingArm<'db>,
    registry: &FunctionRegistry,
) -> Result<SettingColumns<'db>, HelperRefusal> {
    let setting = arm.setting().name();
    let source = registry
        .declared_source(setting, &[])
        .filter(|source| source.is_list())
        .ok_or_else(|| HelperRefusal::NoDeployment {
            function: function.to_string(),
        })?;
    let unset = if !source.may_be_unset() {
        None
    } else if arm.raises_when_unset() {
        Some(PresenceRefusal::RaisesWhenUnset)
    } else if !arm.excludes_unset() && source.separator().is_none() {
        Some(PresenceRefusal::ReadBare)
    } else {
        None
    };
    if let Some(reason) = unset {
        return Err(HelperRefusal::UnsetSettingRows {
            function: function.to_string(),
            setting: setting.to_string(),
            reason,
        });
    }
    let (fields, types) = match arm.returned() {
        SettingRows::Set { element, .. } => (Vec::new(), vec![*element]),
        SettingRows::RowSet { fields } => {
            let declared = source.row_fields();
            let positions = fields
                .iter()
                .map(|field| declared.iter().position(|held| held.name == field.name))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| HelperRefusal::NoDeployment {
                    function: function.to_string(),
                })?;
            (
                positions,
                fields.iter().map(|field| &field.data_type).collect(),
            )
        }
    };
    Ok(SettingColumns {
        source: source.clone(),
        fields,
        types,
    })
}

/// Refuses `column` of `table` compared with the values of `setting` a helper returns as
/// `declared`, unless both are of one type whose text spelling decides equality, since the
/// request presents each value by that spelling.
fn setting_alike<DB: DatabaseLike>(
    function: &str,
    setting: &DeclaredSource,
    (table, column): (&TableId, &str),
    declared: &DataType,
    db: &DB,
) -> Result<(), HelperRefusal> {
    let alike = declared_column(table, column, db).is_some_and(|held| {
        spelling_decides_equality(table, column, db)
            && held.data_type(db).normalized_name(db)
                == sql_traits::utils::normalize_postgres_type(&normalize_sqlparser_type(declared))
    });
    if alike {
        return Ok(());
    }
    Err(HelperRefusal::SettingUnlikeType {
        function: function.to_string(),
        table: table.to_string(),
        column: column.to_string(),
        setting: setting.setting_key().to_string(),
    })
}

/// Whether two values of `column` of `table` are equal exactly where they are spelled
/// alike.
fn spelling_decides_equality<DB: DatabaseLike>(table: &TableId, column: &str, db: &DB) -> bool {
    matches!(
        column_kind(table, column, db),
        ColumnKind::Text
            | ColumnKind::Bpchar
            | ColumnKind::Uuid
            | ColumnKind::Bool
            | ColumnKind::Integer
            | ColumnKind::Date
    )
}

/// Refuses `setting` where the parameter a request presents it under is one another
/// declared setting takes.
fn parameter_unclaimed(
    function: &str,
    setting: &RequestSetting,
    registry: &FunctionRegistry,
) -> Result<(), HelperRefusal> {
    let parameter = setting.request_parameter();
    if parameter.as_ref() == setting.source.condition_parameter() {
        return Ok(());
    }
    let sources = registry.sources();
    let taken = sources.iter().any(|source| {
        source.condition_parameter() == parameter.as_ref()
            || sources
                .normalized(source, RequestNormalization::Lower)
                .is_some_and(|lowered| lowered.condition_parameter() == parameter.as_ref())
    });
    if !taken {
        return Ok(());
    }
    Err(HelperRefusal::SettingParameterTaken {
        function: function.to_string(),
        setting: setting.source.setting_key().to_string(),
        parameter: parameter.to_string(),
    })
}

/// The bound as the comparison the request clock completes, `now()` read unshifted.
fn time_bound<DB: DatabaseLike>(bound: &TimeBound<'_, DB>) -> HelperTimeBound {
    let operator = match bound.comparison() {
        TimeComparison::Later => AttributeOperator::Gt,
        TimeComparison::LaterOrEqual => AttributeOperator::GtEq,
        TimeComparison::Earlier => AttributeOperator::Lt,
        TimeComparison::EarlierOrEqual => AttributeOperator::LtEq,
    };
    HelperTimeBound {
        comparison: AttributeRequestPredicate {
            column: ColumnName::from_stored(bound.column().stored_column_name()),
            operator,
            threshold: ClockThreshold {
                reading: ClockReading::Instant,
                offset: ClockOffset::ZERO,
            },
        },
        keeps_null: bound.keeps_null(),
    }
}

/// The rows `restrictions` keep of `table` and `read_labels` keep of them, split by its role
/// column where it has one.
fn grant_rows<DB: DatabaseLike>(
    table: &DB::Table,
    restrictions: &[Restriction<'_, DB>],
    read_labels: Vec<AttributePredicate>,
    db: &DB,
) -> Result<GrantRows, HelperRefusal> {
    let (role_column, mut roles) = split_column(table, db)?.unzip();
    let mut predicates = Vec::with_capacity(restrictions.len() + read_labels.len());
    for kept in restrictions.iter().map(restriction).chain(read_labels) {
        match (&mut roles, &kept.test) {
            (Some(roles), AttributeTest::In(values))
                if role_column.as_ref() == Some(&kept.column) =>
            {
                roles.retain(|role| values.iter().any(|value| same_literal(value, role)));
            }
            _ => predicates.push(kept),
        }
    }
    Ok(match (role_column, roles) {
        (Some(column), Some(values)) => GrantRows::Roles {
            column,
            values,
            predicates,
        },
        _ => GrantRows::Matching { predicates },
    })
}

/// The caller `gate` keeps rows only for a request carrying, where the deployment lets a
/// request leave it unset and `grantee` compares no column with it.
///
/// No subject names a check without a caller apart from a caller's, so the gate is stated
/// on whether the request carries the caller under its `settings` key, which holds where
/// `PostgreSQL` reads neither `NULL` nor `''`. A gate keeping rows for `''`, or raising
/// where the setting was never set, is refused.
fn carried_caller(
    function: &str,
    gate: &CallerGate<'_>,
    grantee: &HelperGrantee,
    registry: &FunctionRegistry,
) -> Result<Option<DeclaredSource>, HelperRefusal> {
    let setting = gate.setting();
    if setting.presence() != SettingPresence::MayBeUnset
        || matches!(grantee, HelperGrantee::Caller { .. })
    {
        return Ok(None);
    }
    let refusal = |reason| HelperRefusal::GateOnUnsetCaller {
        function: function.to_string(),
        setting: setting.name().to_string(),
        reason,
    };
    if gate.raises_when_unset() {
        return Err(refusal(UnsetCallerGateRefusal::RaisesWhenUnset));
    }
    if !gate.excludes_unset() {
        return Err(refusal(UnsetCallerGateRefusal::ReadBare));
    }
    registry
        .sources()
        .caller(setting.name(), &[])
        .cloned()
        .map(Some)
        .ok_or_else(|| HelperRefusal::NoDeployment {
            function: function.to_string(),
        })
}

/// The callers a gate on the caller setting keeps no row for, as the identities their
/// checks send.
///
/// `IS NOT NULL` and `<> ''` exclude no caller a check names, and a request carrying no
/// caller is [`carried_caller`]'s to gate.
fn excluded_callers(
    function: &str,
    gate: &CallerGate<'_>,
    grantee: &HelperGrantee,
) -> Result<Vec<String>, HelperRefusal> {
    let setting = gate.setting();
    let data_type = match setting.content() {
        SettingContent::Value(SettingValue::Caller(data_type)) => Some(data_type),
        _ => None,
    };
    // `sql-traits` names each excluded value once.
    let mut excluded = Vec::with_capacity(gate.excluded().len());
    for value in gate.excluded() {
        let text = match value {
            Value::SingleQuotedString(text) => Some(text.as_str()),
            Value::DollarQuotedString(text) => Some(text.value.as_str()),
            _ => None,
        };
        // No check sends an empty caller, so `<> ''` excludes nobody.
        if text == Some("") {
            continue;
        }
        let identity = text
            .zip(data_type)
            .and_then(|(text, data_type)| caller_identity(text, data_type))
            .ok_or_else(|| HelperRefusal::UnnamedCaller {
                function: function.to_string(),
                value: value.to_string(),
            })?;
        excluded.push(identity);
    }
    if !excluded.is_empty() {
        match grantee {
            HelperGrantee::RequestValues { .. } => {
                return Err(HelperRefusal::ExcludedFromRequestValue {
                    function: function.to_string(),
                })
            }
            HelperGrantee::Principal { principal_type, .. } => {
                return Err(HelperRefusal::ExcludedFromPrincipal {
                    function: function.to_string(),
                    kind: principal_type.to_string(),
                })
            }
            HelperGrantee::Caller { .. } | HelperGrantee::Set { .. } | HelperGrantee::Anyone => {}
        }
    }
    Ok(excluded)
}

/// The identity a check sends for a caller spelled `text`, which the deployment
/// promises to send in the canonical text of `data_type`.
///
/// `None` where `text` is not that canonical text, since the cast `PostgreSQL` applies
/// is not read here, and for a type with no such reading.
fn caller_identity(text: &str, data_type: &DataType) -> Option<String> {
    let canonical = match data_type {
        DataType::Text | DataType::Varchar(None) | DataType::CharacterVarying(None) => true,
        DataType::Uuid => {
            text.len() == 36
                && text.char_indices().all(|(index, character)| {
                    if matches!(index, 8 | 13 | 18 | 23) {
                        character == '-'
                    } else {
                        character.is_ascii_digit() || matches!(character, 'a'..='f')
                    }
                })
        }
        _ => false,
    };
    canonical.then(|| text.to_string())
}

/// The test one restriction puts on its column, `IN` its values, `IS NULL` or
/// `IS NOT NULL`.
///
/// `sql-traits` keeps only the literal kinds [`literal`] reads, and a value it ever
/// kept otherwise is dropped, which narrows, since the relations load no row for an
/// empty list.
fn restriction<DB: DatabaseLike>(kept: &Restriction<'_, DB>) -> AttributePredicate {
    let test = match kept {
        Restriction::In(set) => {
            AttributeTest::In(set.values().iter().filter_map(literal).collect())
        }
        Restriction::Null(_) => AttributeTest::IsNull,
        Restriction::NotNull(_) => AttributeTest::IsNotNull,
    };
    AttributePredicate {
        column: ColumnName::from_stored(kept.column().stored_column_name()),
        test,
    }
}

/// The table whose rows the values of `column` name, which are the rows of the table whose
/// key column its foreign keys pair it with, else its own table's where it is that table's
/// key, and `None` where it is neither.
///
/// A key of any width pairing `column` with the referenced table's key column makes every
/// value one row of that table. A key pairing it with another column makes every value one
/// of that column's where it checks every row on which `column` is set, so `column` names
/// the rows that column names. A single-column key refuses where it does not, or where the
/// column it references names none, while a wider one says nothing of `column` alone
/// there. Keys pairing `column` with several tables' key columns name the rows of the one
/// whose key reaches every other's through keys, as keys to an ownable and to a resource
/// name the ownable, which is a resource, and else those of the nearest table every one of
/// their keys reaches, as keys to a camera and to a geopositioning device name a device.
fn rows_named_by<DB: DatabaseLike>(
    table: &DB::Table,
    column: &DB::Column,
    db: &DB,
) -> Result<Option<TableId>, HelperRefusal> {
    named_rows(table, column, db, &mut KeyWalk::default(), true)
}

/// [`rows_named_by`] within `walk`, following a key into a column other than the key
/// column it references only where `follow` holds.
fn named_rows<DB: DatabaseLike>(
    table: &DB::Table,
    column: &DB::Column,
    db: &DB,
    walk: &mut KeyWalk,
    follow: bool,
) -> Result<Option<TableId>, HelperRefusal> {
    let mut referenced: Option<TableId> = None;
    for foreign_key in table.foreign_keys(db)? {
        let Some(paired) = foreign_key
            .host_columns(db)?
            .zip(foreign_key.referenced_columns(db)?)
            .find_map(|(host, paired)| core::ptr::eq(host, column).then_some(paired))
        else {
            continue;
        };
        let referenced_table = foreign_key.referenced_table(db)?;
        let parent = table_identity(referenced_table);
        let names_key = single_identity_column(&parent, db)
            .is_some_and(|key| key.as_str() == paired.stored_column_name());
        let named = if names_key {
            Some(parent)
        } else if follow
            && checks_every_row_setting(foreign_key, db, |host| core::ptr::eq(host, column))
        {
            paired_rows((table, column), (referenced_table, paired), db, walk)?
        } else {
            None
        };
        let Some(parent) = named else {
            if foreign_key.is_composite(db)? {
                continue;
            }
            return Err(names_no_rows(table, column));
        };
        referenced = match referenced {
            Some(held) if held != parent => {
                if reaches(&held, &parent, db, walk)? {
                    Some(held)
                } else if reaches(&parent, &held, db, walk)? {
                    Some(parent)
                } else {
                    // Each value is a row of both, so of the nearest table both extend.
                    let shared = first_along(&held, db, walk, |reached, walk| {
                        reaches(&parent, reached, db, walk)
                    })?;
                    Some(shared.ok_or_else(|| names_no_rows(table, column))?)
                }
            }
            _ => Some(parent),
        };
    }
    if referenced.is_some() {
        return Ok(referenced);
    }
    Ok(keyed_table(table, column, db))
}

/// The table whose rows `paired` names, which a key checked wherever `column` is set pairs
/// `column` with, `None` where it names no one table's or `walk` is already following a key
/// of it.
fn paired_rows<DB: DatabaseLike>(
    (table, column): (&DB::Table, &DB::Column),
    (referenced, paired): (&DB::Table, &DB::Column),
    db: &DB,
    walk: &mut KeyWalk,
) -> Result<Option<TableId>, HelperRefusal> {
    let target = (
        table_identity(referenced),
        paired.stored_column_name().into_owned(),
    );
    walk.following.push((
        table_identity(table),
        column.stored_column_name().into_owned(),
    ));
    let named = if walk.following.contains(&target) {
        Ok(None)
    } else {
        named_rows(referenced, paired, db, walk, true)
    };
    walk.following.pop();
    match named {
        Err(HelperRefusal::NamesNoRows { .. }) => Ok(None),
        named => named,
    }
}

/// `table`, where `column` is its one key column.
fn keyed_table<DB: DatabaseLike>(
    table: &DB::Table,
    column: &DB::Column,
    db: &DB,
) -> Option<TableId> {
    let own = table_identity(table);
    let is_key = single_identity_column(&own, db)
        .is_some_and(|key| key.as_str() == column.stored_column_name());
    is_key.then_some(own)
}

fn names_no_rows<T: TableLike, C: ColumnLike>(table: &T, column: &C) -> HelperRefusal {
    HelperRefusal::NamesNoRows {
        table: table_identity(table).to_string(),
        column: column.stored_column_name().into_owned(),
    }
}

/// The one column of `table` both `NOT NULL` and closed by a validated `CHECK` to
/// literals, with the literals in the order the check lists them.
///
/// A grant table's role column is that column, so every role is a relation and a grant
/// row one tuple. None where no column or several qualify.
fn split_column<DB: DatabaseLike>(
    table: &DB::Table,
    db: &DB,
) -> Result<Option<(ColumnName, Vec<AttributeLiteral>)>, HelperRefusal> {
    let mut found = None;
    for column in table.columns(db)? {
        if column.is_nullable(db)? {
            continue;
        }
        let name = column.stored_column_name();
        let mut domain = None;
        for check in column.check_constraints(db)? {
            if !check.is_validated(db)? {
                continue;
            }
            // A catalog casts each listed literal to the column's type, which DDL leaves implied.
            let expression = without_implied_casts(check.expression(db), table, db);
            if let Some(values) = closed_domain(&expression, &name) {
                domain = Some(values);
                break;
            }
        }
        let Some(domain) = domain else {
            continue;
        };
        if found.is_some() {
            return Ok(None);
        }
        found = Some((ColumnName::from_stored(name), domain));
    }
    Ok(found)
}

/// The literal domain imposed by equality or membership.
fn closed_domain(check: &Expr, column: &str) -> Option<Vec<AttributeLiteral>> {
    let (tested, listed): (&Expr, &[Expr]) = match peeled_as_text(check)? {
        Expr::In {
            expr,
            target: InTarget::List(list),
            negated: false,
            global: false,
        } => (expr, list),
        Expr::AnyOp {
            left,
            compare_op: BinaryOperator::Eq,
            right,
            ..
        } => match peeled_as_text(right)? {
            Expr::Array(array) => (left, &array.elem),
            _ => return None,
        },
        Expr::BinaryOp {
            left,
            op: BinaryOperator::Eq,
            right,
        } => {
            if matches!(peeled_as_text(left)?, Expr::Identifier(_)) {
                (left, core::slice::from_ref(right.as_ref()))
            } else {
                (right, core::slice::from_ref(left.as_ref()))
            }
        }
        _ => return None,
    };
    match peeled_as_text(tested)? {
        Expr::Identifier(tested) if stored_ident_name(tested) == column => {}
        _ => return None,
    }
    let mut values: Vec<AttributeLiteral> = Vec::with_capacity(listed.len());
    for element in listed {
        let Expr::Value(value) = peeled_as_text(element)? else {
            return None;
        };
        let value = literal(&value.value)?;
        if !values.iter().any(|held| same_literal(held, &value)) {
            values.push(value);
        }
    }
    (!values.is_empty()).then_some(values)
}

/// `expr` without the parentheses and casts around it, `None` where a cast can rename
/// the value, since only a cast rendering it as unbounded text changes nothing.
fn peeled_as_text(expr: &Expr) -> Option<&Expr> {
    let (casts, inner) = CastChain::peeled(expr);
    casts.renaming(None).is_none().then_some(inner)
}

fn literal(value: &Value) -> Option<AttributeLiteral> {
    match value {
        Value::SingleQuotedString(text) => Some(AttributeLiteral::Text(text.clone())),
        Value::DollarQuotedString(text) => Some(AttributeLiteral::Text(text.value.clone())),
        Value::Number(number, false) => Some(AttributeLiteral::Number(number.clone())),
        Value::Boolean(flag) => Some(AttributeLiteral::Boolean(*flag)),
        _ => None,
    }
}

/// Whether two literals compare equal, a number by value where it is an integer.
fn same_literal(left: &AttributeLiteral, right: &AttributeLiteral) -> bool {
    match (left, right) {
        (AttributeLiteral::Number(left), AttributeLiteral::Number(right)) => {
            left == right
                || matches!(
                    (left.parse::<i128>(), right.parse::<i128>()),
                    (Ok(left), Ok(right)) if left == right
                )
        }
        _ => left == right,
    }
}

/// The one column `grant` returns, refused where it returns several, which no one relation
/// names, or labels, which name no row.
fn granted_column<'db, DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'db, DB>,
) -> Result<&'db DB::Column, HelperRefusal> {
    match grant.returned() {
        [Returned::Read(column)] => Ok(column),
        [Returned::Labels(_)] => Err(HelperRefusal::LabelledKey {
            function: function.to_string(),
        }),
        returned => Err(HelperRefusal::SeveralColumns {
            function: function.to_string(),
            table: table_identity(grant.table()).to_string(),
            columns: returned.len(),
        }),
    }
}

/// Refuses an arm a cap keeps only some rows of, read where every row the arm's other
/// conditions keep is a value the request is compared with.
fn uncapped<DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'_, DB>,
    registry: &FunctionRegistry,
) -> Result<(), HelperRefusal> {
    match grant.caps().first() {
        None => Ok(()),
        Some(cap) => Err(HelperRefusal::Capped {
            function: function.to_string(),
            table: table_identity(grant.table()).to_string(),
            cap: ReadSet::read(cap.source(), cap.set()).named(registry),
        }),
    }
}

/// Refuses an arm keeping only the rows that name a joined row meeting the join, that no
/// row of another table blocks, or that stay outside another helper's set.
fn unjoined<DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'_, DB>,
    registry: &FunctionRegistry,
) -> Result<(), HelperRefusal> {
    let table = || table_identity(grant.table()).to_string();
    if let Some(joined) = grant.joined_rows().first() {
        return Err(HelperRefusal::Joined {
            function: function.to_string(),
            table: table(),
            joined: table_identity(joined.table()).to_string(),
        });
    }
    if let Some(anti_join) = grant.anti_joins().first() {
        return Err(HelperRefusal::AntiJoined {
            function: function.to_string(),
            table: table(),
            blocking: table_identity(anti_join.table()).to_string(),
        });
    }
    match grant.exclusions().first() {
        None => Ok(()),
        Some(excluded) => Err(HelperRefusal::Excluding {
            function: function.to_string(),
            table: table(),
            excluded: ReadSet::read(excluded.source(), excluded.set()).named(registry),
        }),
    }
}

/// The rows of `grant`'s table held by their key, with the rows each joins, the rows that
/// block it and the sets in `outside` a column of it stays outside, each named by columns
/// of the arm's own row, `None` where it names none, and refused unless a key names one
/// row of the arm's table and of each other table.
fn arm_joins<DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'_, DB>,
    outside: Vec<DeclaredHelper>,
    db: &DB,
) -> Result<Option<HeldRows>, HelperRefusal> {
    if grant.joined_rows().is_empty() && grant.anti_joins().is_empty() && outside.is_empty() {
        return Ok(None);
    }
    let table = table_identity(grant.table());
    let Some(identity) = resolve_row_identity(&table, db) else {
        return Err(HelperRefusal::JoinedTableUnkeyed {
            function: function.to_string(),
            table: table.to_string(),
        });
    };
    let joined = grant
        .joined_rows()
        .iter()
        .map(|joined| {
            helper_join(
                function,
                &table,
                joined.table(),
                joined.columns(),
                (joined.restrictions(), joined.time_bounds()),
                db,
            )
        })
        .collect::<Result<_, _>>()?;
    let blocked = grant
        .anti_joins()
        .iter()
        .map(|anti_join| {
            let columns: Vec<_> = anti_join
                .correlations()
                .iter()
                .map(|correlation| (correlation.arm_column(), correlation.blocking_column()))
                .collect();
            let blocked = helper_join(
                function,
                &table,
                anti_join.table(),
                &columns,
                (anti_join.restrictions(), anti_join.time_bounds()),
                db,
            )?;
            // A value the model cannot spell would leave a blocking row unwritten, and a
            // row nothing blocks is kept, so the arm would grant more than the body.
            if anti_join.restrictions().iter().any(|kept| match kept {
                Restriction::In(set) => set
                    .values()
                    .iter()
                    .any(|value| !matches!(value, Value::Null) && literal(value).is_none()),
                Restriction::Null(_) | Restriction::NotNull(_) => false,
            }) {
                return Err(HelperRefusal::UnspelledBlockingValue {
                    function: function.to_string(),
                    other: blocked.table.to_string(),
                });
            }
            Ok(blocked)
        })
        .collect::<Result<_, _>>()?;
    Ok(Some(HeldRows {
        identity,
        joined,
        blocked,
        outside,
    }))
}

/// The row of `other` the arm's row names through `columns`, each an arm column beside the
/// column of `other` it equals, and what that row has to hold.
fn helper_join<DB: DatabaseLike>(
    function: &str,
    table: &TableId,
    other: &DB::Table,
    columns: &[(&DB::Column, &DB::Column)],
    (restrictions, time_bounds): (&[Restriction<'_, DB>], &[TimeBound<'_, DB>]),
    db: &DB,
) -> Result<HelperJoin, HelperRefusal> {
    let other = table_identity(other);
    if !time_bounds.is_empty() {
        return Err(HelperRefusal::JoinTimeBounds {
            function: function.to_string(),
            other: other.to_string(),
        });
    }
    let off_key = || HelperRefusal::JoinOffKey {
        function: function.to_string(),
        table: table.to_string(),
        other: other.to_string(),
    };
    let identity = resolve_row_identity(&other, db).ok_or_else(off_key)?;
    if identity.len() != columns.len() {
        return Err(off_key());
    }
    let columns = identity
        .iter()
        .map(|key| {
            columns
                .iter()
                .find(|(_, named)| named.stored_column_name() == key.as_str())
                .map(|(arm, _)| ColumnName::from_stored(arm.stored_column_name()))
                .ok_or_else(off_key)
        })
        .collect::<Result<_, _>>()?;
    Ok(HelperJoin {
        table: other,
        identity,
        columns,
        predicates: restrictions.iter().map(restriction).collect(),
    })
}

/// Whether `cap` keeps the rows whose `object`, the arm's own key, the helper it calls
/// returns, for every request alike.
fn caps_own_key<DB: DatabaseLike>(cap: &RowCap<'_, DB>, object: &DB::Column) -> bool {
    cap.lift().is_none()
        && matches!(cap.operands(), [CapOperand::Column(column)] if same_column::<DB>(column, object))
}

/// The call whose keys at `level` a cap on the arm's own key `object` keeps the rows of.
fn within_call<DB: DatabaseLike>(
    function: &str,
    cap: &RowCap<'_, DB>,
    object: &DB::Column,
    level: &TableId,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<HelperCall, HelperRefusal> {
    let read = ReadSet::read(cap.source(), cap.set());
    read.declared(function, registry)?;
    helper_call_at(
        &read,
        &Selection::default(),
        &ColumnName::from_stored(object.stored_column_name()),
        level,
        db,
        registry,
    )
}

/// The call a cap or an exclusion of pairs compares a row's operands with, and the rows it
/// keeps.
struct PairsCall<'a, 'db, DB: DatabaseLike> {
    /// The rows holding the pairs, and where they come from.
    read: ReadSet<'a, 'db, DB>,
    /// The operands naming each row's pair, one per column the helper returns.
    operands: &'a [CapOperand<'db, DB>],
    /// The setting whose absence lifts a cap.
    lift: Option<&'a UnsetSetting<'db>>,
    /// Whether the rows naming a pair the helper returns are kept or the others.
    keeps: CapKeeps,
}

impl<'a, 'db, DB: DatabaseLike> PairsCall<'a, 'db, DB> {
    /// The call `cap` keeps the rows within.
    fn within(cap: &'a RowCap<'db, DB>) -> Self {
        Self {
            read: ReadSet::read(cap.source(), cap.set()),
            operands: cap.operands(),
            lift: cap.lift(),
            keeps: CapKeeps::Within,
        }
    }

    /// The call `excluded` keeps the rows outside, compared with `operands`, its columns.
    fn outside(
        excluded: &'a sql_traits::structs::ExcludedSet<'db, DB>,
        operands: &'a [CapOperand<'db, DB>],
    ) -> Self {
        Self {
            read: ReadSet::read(excluded.source(), excluded.set()),
            operands,
            lift: None,
            keeps: CapKeeps::Outside,
        }
    }
}

/// `columns`, each an operand of the row's pair.
fn column_operands<'db, DB: DatabaseLike>(columns: &[&'db DB::Column]) -> Vec<CapOperand<'db, DB>> {
    columns.iter().copied().map(CapOperand::Column).collect()
}

/// The cap `call` puts on the rows of `table`, each joining `joined`, its pairs read from
/// the cap's own arms, linked from each held row until [`place_caps`] moves it to the
/// level's row.
fn helper_cap<'db, DB: DatabaseLike>(
    function: &str,
    (table, joined): (&DB::Table, &[JoinedRow<'db, DB>]),
    call: &PairsCall<'_, 'db, DB>,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<HelperCap, HelperRefusal> {
    let (pairs, link, lift) =
        paired_cap(function, (table, joined), call, db, registry, |paired| {
            paired.held_link(call.operands, db)
        })?;
    Ok(HelperCap {
        pairs,
        link,
        lift,
        keeps: call.keeps,
    })
}

/// The cap `call` puts on the edge rows of `table`, its operands read on each edge row.
fn edge_cap<DB: DatabaseLike>(
    function: &str,
    table: &DB::Table,
    call: &PairsCall<'_, '_, DB>,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<EdgeCap, HelperRefusal> {
    let (pairs, (columns, literals), lift) =
        paired_cap(function, (table, &[]), call, db, registry, |paired| {
            let operands = paired.operands(call.operands, db)?;
            Ok((operands.own(), operands.literals))
        })?;
    Ok(EdgeCap {
        pairs,
        columns,
        literals,
        lift,
        keeps: call.keeps,
    })
}

/// The pairs `call` on the rows of `table` keeps them by, each row's pair as `link` reads
/// it, and the value whose absence lifts the cap.
///
/// A row holding `NULL` in a column it compares with the pairs it stays outside, or the
/// pairs holding `NULL` in a column, make the comparison `NULL`, which drops the row where
/// no tuple names it, so the exclusion is refused unless both sides are proven `NOT NULL`.
fn paired_cap<'db, DB: DatabaseLike, L>(
    function: &str,
    (table, joined): (&DB::Table, &[JoinedRow<'db, DB>]),
    call: &PairsCall<'_, 'db, DB>,
    db: &DB,
    registry: &FunctionRegistry,
    link: impl FnOnce(&PairedCap<'_, 'db, DB>) -> Result<L, HelperRefusal>,
) -> Result<(HelperPairs, L, Option<DeclaredSource>), HelperRefusal> {
    call.read.declared(function, registry)?;
    let nullable = |source| HelperRefusal::NullableExclusion {
        function: function.to_string(),
        excluded: call.read.named(registry),
        source: Box::new(source),
    };
    if call.keeps == CapKeeps::Outside {
        let compared = call.operands.iter().find_map(|operand| match operand {
            CapOperand::Column(column) if column.is_nullable(db) != Ok(false) => Some(column),
            CapOperand::Column(_) | CapOperand::Joined { .. } | CapOperand::Value(_) => None,
        });
        if let Some(column) = compared {
            return Err(nullable(NullableExclusion::Compared {
                table: table_identity(table).to_string(),
                column: ColumnName::from_stored(column.stored_column_name()),
            }));
        }
    }
    let capped = Capped::Helper(function.to_string());
    let PairedArms {
        pairs,
        rows,
        setting_types,
    } = helper_pairs(&capped, &call.read, None, db, registry)?;
    if call.keeps == CapKeeps::Outside {
        if let Some(source) = nullable_pairs(&pairs, db) {
            return Err(nullable(source));
        }
    }
    let paired = PairedCap {
        function,
        table,
        joined,
        arms: CapArms {
            capped: &capped,
            cap: &pairs.function,
            pairs: &rows,
            settings: &pairs.settings,
            setting_types: &setting_types,
        },
    };
    let link = link(&paired)?;
    let lift = call
        .lift
        .map(|lift| {
            presence_source(
                lift.setting(),
                (lift.raises_when_unset(), lift.reads_empty_as_unset()),
                registry,
            )
            .map_err(|reason| HelperRefusal::Lift {
                function: function.to_string(),
                setting: lift.setting().name().to_string(),
                reason,
            })
        })
        .transpose()?;
    Ok((pairs, link, lift))
}

/// The pairs `read` holds, each read from the arm of its set returning it, through each
/// of the arm's rows where the arm joins them, from the edge row a walk adds it through,
/// from the pairs of a declared helper an arm calls, or from a set the request carries,
/// beside the grant arms, the called helpers' among them, and the type each column of
/// each set the request carries is declared in, for the checks pairing operands with
/// their columns.
///
/// `labels` reads a helper returning labels at the label each column it lists holds, and
/// at any label in every other column of labels, the pairs then being the columns holding
/// none. A cap reads no labels, its pairs every column the helper returns.
fn helper_pairs<'set, 'db, DB: DatabaseLike>(
    capped: &Capped,
    read: &ReadSet<'set, 'db, DB>,
    labels: Option<&[(usize, Value)]>,
    db: &DB,
    registry: &FunctionRegistry,
) -> Result<PairedArms<'set, 'db, DB>, HelperRefusal> {
    let name = registry.resolved_target_name(&read.function.target_name());
    let keys = labels.map(|labels| pair_columns(read, labels, db));
    let selected = labels.unwrap_or_default();
    let mut arms = Vec::with_capacity(read.set.arms().len());
    let mut rows = Vec::with_capacity(read.set.arms().len());
    let mut walked = Vec::new();
    let mut calls = Vec::new();
    let mut settings = Vec::new();
    let mut setting_types = Vec::new();
    for arm in read.set.arms() {
        let grant = match arm {
            HelperArm::Grant(grant) => grant,
            HelperArm::Walk(walk) => {
                walked.push(walk);
                continue;
            }
            HelperArm::Called(call) => {
                calls.push(call);
                continue;
            }
            HelperArm::Setting(setting) => {
                let columns = setting_columns(&name, setting, registry)?;
                let mut positions = Vec::with_capacity(columns.types.len());
                let mut read_labels = Vec::new();
                for (position, _) in columns.types.iter().enumerate() {
                    match selected.iter().find(|(at, _)| *at == position) {
                        Some((_, label)) => read_labels.push((position, label)),
                        None if keys.as_ref().is_none_or(|keys| keys.contains(&position)) => {
                            positions.push(position);
                        }
                        None => {}
                    }
                }
                if let Some(setting) = columns.read(&positions, &read_labels) {
                    parameter_unclaimed(&name, &setting, registry)?;
                    settings.push(setting);
                    setting_types.push(
                        positions
                            .iter()
                            .filter_map(|position| columns.types.get(*position).copied())
                            .collect(),
                    );
                }
                continue;
            }
            HelperArm::Parent(_) => {
                return Err(HelperRefusal::CapByParent {
                    capped: capped.clone(),
                    cap: name,
                });
            }
        };
        let Some((columns, read)) =
            pair_at(grant.returned(), keys.as_deref(), selected, (capped, &name))?
        else {
            continue;
        };
        let read_labels = read
            .iter()
            .map(|(read, label)| AttributePredicate {
                column: ColumnName::from_stored(read.stored_column_name()),
                test: AttributeTest::In(literal(label).into_iter().collect()),
            })
            .collect();
        arms.push(helper_grant(
            &name,
            grant,
            (&columns, read_labels),
            None,
            db,
            registry,
        )?);
        rows.push(PairArm {
            grant,
            columns: keys.clone(),
        });
    }
    let mut called_pairs = Vec::with_capacity(calls.len());
    for call in calls {
        let called = ReadSet::read(call.source(), call.set());
        called.declared(&name, registry)?;
        let Some((columns, read)) =
            pair_at(call.returned(), keys.as_deref(), selected, (capped, &name))?
        else {
            continue;
        };
        // The called helper's own columns of labels, each read at the label read off it.
        let mut called_labels: Vec<(usize, Value)> = Vec::with_capacity(read.len());
        let mut read_twice = false;
        for (position, label) in read {
            match called_labels.iter().find(|(held, _)| *held == position) {
                Some((_, held)) => read_twice |= held != label,
                None => called_labels.push((position, label.clone())),
            }
        }
        if read_twice {
            continue;
        }
        called_labels.sort_unstable_by_key(|(position, _)| *position);
        let called_keys = labels.map(|_| pair_columns(&called, &called_labels, db));
        let returned = match &called_keys {
            None => columns,
            Some(called_keys) => columns
                .iter()
                .map(|position| called_keys.iter().position(|key| key == position))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| cap_by_labels(capped, &name))?,
        };
        let called_pairs_read = helper_pairs(
            capped,
            &called,
            labels.map(|_| called_labels.as_slice()),
            db,
            registry,
        )?;
        let PairedArms {
            pairs: mut called_read,
            rows: called_rows,
            setting_types: called_types,
        } = called_pairs_read;
        // A set the request carries names the pairs it holds wherever it is read, so the
        // called helper's are read here, at the columns this helper reads them in. A walk
        // of the called helper still starts from them, so they stay on it too.
        let called_settings = if called_read.walks.is_empty() {
            core::mem::take(&mut called_read.settings)
        } else {
            called_read.settings.clone()
        };
        for (setting, types) in called_settings.into_iter().zip(called_types) {
            let Some(setting) = setting.at(&returned, &[]) else {
                continue;
            };
            parameter_unclaimed(&name, &setting, registry)?;
            settings.push(setting);
            setting_types.push(
                returned
                    .iter()
                    .filter_map(|position| types.get(*position).copied())
                    .collect(),
            );
        }
        if called_read.returns_none() {
            continue;
        }
        rows.extend(called_rows.into_iter().filter_map(|row| {
            let columns = returned.iter().map(|position| row.column(*position));
            columns.collect::<Option<Vec<_>>>().map(|columns| PairArm {
                grant: row.grant,
                columns: Some(columns),
            })
        }));
        called_pairs.push(CalledPairs {
            pairs: called_read,
            returned,
        });
    }
    let paired = CapArms {
        capped,
        cap: &name,
        pairs: &rows,
        settings: &settings,
        setting_types: &setting_types,
    };
    let mut walks = Vec::with_capacity(walked.len());
    for walk in walked {
        // An edge names a pair by the spelling of its values, as the arms' rows do.
        for (position, (child, parent)) in walk.child().iter().zip(walk.parent()).enumerate() {
            paired.pairs_alike(walk.table(), child, position, db)?;
            paired.pairs_alike(walk.table(), parent, position, db)?;
        }
        walks.push(helper_walk(&name, walk, db, registry)?);
    }
    Ok(PairedArms {
        pairs: HelperPairs {
            function: name,
            arguments: read.arguments.iter().map(ToString::to_string).collect(),
            item: read.item_name(),
            labels: selected
                .iter()
                .map(|(_, label)| label.to_string())
                .collect(),
            arms,
            walks,
            called: called_pairs,
            settings,
        },
        rows,
        setting_types,
    })
}

/// The pairs a helper returns beside the arms returning them and the type each column of
/// each set the request carries among them is declared in.
struct PairedArms<'set, 'db, DB: DatabaseLike> {
    /// The pairs.
    pairs: HelperPairs,
    /// The grant arms returning them, the called helpers' among them.
    rows: Vec<PairArm<'set, 'db, DB>>,
    /// For each of `pairs`' sets the request carries, the type of each of its columns.
    setting_types: Vec<Vec<&'db DataType>>,
}

/// The positions of the columns `read` holds that no arm of its set returns labels in
/// and `labels` reads no label in, the columns of its pairs where it is read at `labels`.
fn pair_columns<DB: DatabaseLike>(
    read: &ReadSet<'_, '_, DB>,
    labels: &[(usize, Value)],
    db: &DB,
) -> Vec<usize> {
    label_columns(read.set, read.width(db), db)
        .iter()
        .enumerate()
        .filter(|(position, labelled)| {
            !**labelled && !labels.iter().any(|(read, _)| read == position)
        })
        .map(|(position, _)| position)
        .collect()
}

/// The columns an arm returns a pair in, in order, beside each column it reads at a label
/// and that label.
type PairAt<'l, S> = (Vec<S>, Vec<(S, &'l Value)>);

/// What an arm returning `returned` returns at `labels`: its columns at `keys`, every one
/// where there are none, in order, beside each column it reads where `labels` reads a
/// label and that label, `None` where it lists labels without the one `labels` reads.
/// Labels in a column of `keys`, which no row holds, are refused as returned by `cap`
/// where it caps `capped`.
///
/// A column of labels `labels` does not read holds any of them.
fn pair_at<'l, S: Copy>(
    returned: &[Returned<S>],
    keys: Option<&[usize]>,
    labels: &'l [(usize, Value)],
    (capped, cap): (&Capped, &str),
) -> Result<Option<PairAt<'l, S>>, HelperRefusal> {
    let mut columns = Vec::with_capacity(returned.len());
    let mut read = Vec::new();
    for (position, returned) in returned.iter().enumerate() {
        let key = keys.is_none_or(|keys| keys.contains(&position));
        let label = labels
            .iter()
            .find(|(at, _)| *at == position)
            .map(|(_, label)| label);
        match (returned, label) {
            (Returned::Read(column), Some(label)) => read.push((*column, label)),
            (Returned::Read(column), None) if key => columns.push(*column),
            (Returned::Labels(listed), Some(label)) if !listed.contains(label) => return Ok(None),
            (Returned::Labels(_), None) if key => return Err(cap_by_labels(capped, cap)),
            (Returned::Read(_) | Returned::Labels(_), _) => {}
        }
    }
    Ok(Some((columns, read)))
}

/// The refusal of `cap` capping `capped` while returning labels beside the values its rows
/// hold.
fn cap_by_labels(capped: &Capped, cap: &str) -> HelperRefusal {
    HelperRefusal::CapByLabels {
        capped: capped.clone(),
        cap: cap.to_string(),
    }
}

/// The declared value, one value or the caller, whose presence in the request decides a
/// test of `setting`'s read for `NULL`, where the read, as `(raises_when_unset,
/// reads_empty_as_unset)` states it, takes `missing_ok` and goes through
/// `NULLIF(<read>, '')`, which reads both states of an unset setting as `NULL`.
fn presence_source(
    setting: &SessionSetting,
    (raises_when_unset, reads_empty_as_unset): (bool, bool),
    registry: &FunctionRegistry,
) -> Result<DeclaredSource, PresenceRefusal> {
    if raises_when_unset {
        return Err(PresenceRefusal::RaisesWhenUnset);
    }
    if !reads_empty_as_unset {
        return Err(PresenceRefusal::ReadBare);
    }
    match registry.declared_source(setting.name(), &[]) {
        Some(source) if source.may_be_unset() && source.travels_in_settings() => Ok(source.clone()),
        Some(source) if source.is_caller() => Err(PresenceRefusal::CallerAlwaysSet),
        _ => Err(PresenceRefusal::NotMaybeUnset),
    }
}

/// `caps` on the level's row, or on the pair an arm of a cap returns, where none needs more
/// of a row than `objects` name and no row is held for its joins, and on each held row
/// otherwise, the arm's rows then held by their key, refused where no key names each of
/// them.
fn place_caps<DB: DatabaseLike>(
    function: &str,
    grant: &GrantArm<'_, DB>,
    objects: &[&DB::Column],
    caps: Vec<HelperCap>,
    held: Option<HeldRows>,
    db: &DB,
) -> Result<(Vec<HelperCap>, Option<HeldRows>), HelperRefusal> {
    if held.is_some() || caps.is_empty() {
        return Ok((caps, held));
    }
    let table = table_identity(grant.table());
    let objects: Vec<ColumnName> = objects
        .iter()
        .map(|object| ColumnName::from_stored(object.stored_column_name()))
        .collect();
    let keyed = row_uniquely_keys(&table, &objects.iter().collect::<Vec<_>>(), db);
    let shapes: Option<Vec<LevelShape>> = caps
        .iter()
        .map(|cap| level_shape(&cap.link, &objects, keyed))
        .collect();
    if let Some(shapes) = shapes {
        let caps = caps
            .into_iter()
            .zip(shapes)
            .map(|(cap, shape)| leveled(cap, shape))
            .collect();
        return Ok((caps, None));
    }
    let Some(identity) = resolve_row_identity(&table, db) else {
        let (column, cap) = caps
            .into_iter()
            .find(|cap| level_shape(&cap.link, &objects, keyed).is_none())
            .map_or_else(Default::default, |cap| {
                (paired_column(&cap.link, &objects), cap.pairs.function)
            });
        return Err(HelperRefusal::CapOnSeveralRows {
            function: function.to_string(),
            table: table.to_string(),
            column,
            cap,
        });
    };
    Ok((
        caps,
        Some(HeldRows {
            identity,
            joined: Vec::new(),
            blocked: Vec::new(),
            outside: Vec::new(),
        }),
    ))
}

/// How a cap linked from the held row reads on the level's row, or on the pair an arm of a
/// cap returns, instead.
#[derive(Clone, Copy)]
enum LevelShape {
    /// Its columns name the pair on the arm's own row, which names one row of the level.
    Row,
    /// Its literals beside the column at this position, the level's row, name the pairs.
    Pair(usize),
}

/// How `link` reads on the object `objects` name, `None` where it needs more of the arm's
/// row than they name: columns of the arm's own row name the pair where `objects` key the
/// table or every operand is one of them, and literals beside one object column alone name
/// the pairs whose column at its position holds that object.
fn level_shape(link: &CapLink, objects: &[ColumnName], keyed: bool) -> Option<LevelShape> {
    let CapLink::Held {
        reader: CapReader::Arm,
        columns,
        literals,
    } = link
    else {
        return None;
    };
    if literals.is_empty() {
        return (keyed || columns.iter().all(|(_, column)| objects.contains(column)))
            .then_some(LevelShape::Row);
    }
    match (columns.as_slice(), objects) {
        ([(position, column)], [object]) if column == object => Some(LevelShape::Pair(*position)),
        _ => None,
    }
}

/// `cap` linked from the level's row as `shape` reads it.
fn leveled(cap: HelperCap, shape: LevelShape) -> HelperCap {
    let link = match (cap.link, shape) {
        (CapLink::Held { columns, .. }, LevelShape::Row) => CapLink::Row {
            columns: columns.into_iter().map(|(_, column)| column).collect(),
        },
        (CapLink::Held { literals, .. }, LevelShape::Pair(object)) => {
            CapLink::Pair { object, literals }
        }
        (link, _) => link,
    };
    HelperCap { link, ..cap }
}

/// The column `link` pairs beside `objects`, or the first of them where it pairs no other.
fn paired_column(link: &CapLink, objects: &[ColumnName]) -> String {
    let columns = match link {
        CapLink::Held { columns, .. } => columns.as_slice(),
        CapLink::Row { .. } | CapLink::Pair { .. } => &[],
    };
    columns
        .iter()
        .map(|(_, column)| column)
        .find(|column| !objects.contains(column))
        .or(objects.first())
        .map_or_else(String::new, ToString::to_string)
}

/// A column operand of a held row's cap.
struct HeldOperand<'a, 'db, DB: DatabaseLike> {
    /// Its position among the cap's operands.
    position: usize,
    /// The joined row it is read from beside that row's index, `None` for the held row.
    joined: Option<(usize, &'a JoinedRow<'db, DB>)>,
    /// The column read.
    column: &'db DB::Column,
    /// The held row's column holding the same value, `None` where no join equates one.
    own: Option<&'db DB::Column>,
}

/// A cap's operands, columns and literals apart.
struct HeldOperands<'a, 'db, DB: DatabaseLike> {
    /// The column operands.
    columns: Vec<HeldOperand<'a, 'db, DB>>,
    /// Each literal operand beside its position.
    literals: Vec<(usize, AttributeLiteral)>,
}

impl<DB: DatabaseLike> HeldOperands<'_, '_, DB> {
    /// Each column operand the held row holds itself, beside its position.
    fn own(&self) -> Vec<(usize, ColumnName)> {
        self.columns
            .iter()
            .filter_map(|operand| {
                Some((
                    operand.position,
                    ColumnName::from_stored(operand.own?.stored_column_name()),
                ))
            })
            .collect()
    }
}

/// A grant arm returning a cap's pairs itself or through the helpers called for them.
struct PairArm<'set, 'db, DB: DatabaseLike> {
    /// The arm.
    grant: &'set GrantArm<'db, DB>,
    /// The position among the arm's returned columns of each column of the cap's pairs,
    /// `None` where the arm returns them in their order.
    columns: Option<Vec<usize>>,
}

impl<DB: DatabaseLike> PairArm<'_, '_, DB> {
    /// The position among the arm's returned columns of the pairs' column at `position`.
    fn column(&self, position: usize) -> Option<usize> {
        match &self.columns {
            None => Some(position),
            Some(columns) => columns.get(position).copied(),
        }
    }
}

/// The arms returning a cap's pairs, for the refusals naming them.
struct CapArms<'a, 'db, DB: DatabaseLike> {
    /// What the cap keeps rows of.
    capped: &'a Capped,
    /// The helper returning the pairs.
    cap: &'a str,
    /// The cap's arms.
    pairs: &'a [PairArm<'a, 'db, DB>],
    /// The sets the request carries among the cap's pairs.
    settings: &'a [RequestSetting],
    /// For each of `settings`, the type of each column of its pairs.
    setting_types: &'a [Vec<&'db DataType>],
}

/// A cap's operands beside the arms returning its pairs, for the refusals naming them.
struct PairedCap<'a, 'db, DB: DatabaseLike> {
    /// The helper whose rows the cap keeps.
    function: &'a str,
    /// The table of the capped rows.
    table: &'a DB::Table,
    /// The rows each capped row joins.
    joined: &'a [JoinedRow<'db, DB>],
    /// The arms returning the pairs.
    arms: CapArms<'a, 'db, DB>,
}

impl<'a, 'db, DB: DatabaseLike> PairedCap<'a, 'db, DB> {
    /// The column operands of `operands`, each read off the held row or a row it joins,
    /// beside the literal ones, refused where no column names the pair.
    fn operands(
        &self,
        operands: &[CapOperand<'db, DB>],
        db: &DB,
    ) -> Result<HeldOperands<'a, 'db, DB>, HelperRefusal> {
        let mut columns: Vec<HeldOperand<'a, 'db, DB>> = Vec::with_capacity(operands.len());
        let mut literals = Vec::new();
        for (position, operand) in operands.iter().enumerate() {
            match operand {
                CapOperand::Column(column) => {
                    self.arms.pairs_alike(self.table, column, position, db)?;
                    columns.push(HeldOperand {
                        position,
                        joined: None,
                        column,
                        own: Some(column),
                    });
                }
                CapOperand::Joined { row, column } => {
                    let joined = self
                        .joined
                        .get(*row)
                        .ok_or_else(|| self.arms.operand(column.column_name().to_string()))?;
                    self.arms
                        .pairs_alike(joined.table(), column, position, db)?;
                    let own = joined
                        .columns()
                        .iter()
                        .find(|(_, named)| same_column::<DB>(named, column))
                        .map(|(own, _)| *own);
                    if let Some(own) = own {
                        self.arms.pairs_alike(self.table, own, position, db)?;
                    }
                    columns.push(HeldOperand {
                        position,
                        joined: Some((*row, joined)),
                        column,
                        own,
                    });
                }
                CapOperand::Value(value) => {
                    let value =
                        literal(value).ok_or_else(|| self.arms.operand(value.to_string()))?;
                    literals.push((position, value));
                }
            }
        }
        if columns.is_empty() {
            return Err(HelperRefusal::CapLiteralsBeside {
                capped: Capped::Helper(self.function.to_string()),
                table: table_identity(self.table).to_string(),
                cap: self.arms.cap.to_string(),
            });
        }
        Ok(HeldOperands { columns, literals })
    }

    /// The row naming the pair each held row reaches through `operands`.
    ///
    /// That is the held row itself where every column operand is one of its columns or a
    /// joined row's column its join equates with one, and otherwise the one joined row every
    /// column operand is read from or equated with.
    fn held_link(
        &self,
        operands: &[CapOperand<'db, DB>],
        db: &DB,
    ) -> Result<CapLink, HelperRefusal> {
        let operands = self.operands(operands, db)?;
        let reader = operands.columns.iter().find_map(|operand| match operand {
            HeldOperand {
                joined: Some(joined),
                own: None,
                ..
            } => Some(*joined),
            _ => None,
        });
        let Some((read_row, reader)) = reader else {
            return Ok(CapLink::Held {
                reader: CapReader::Arm,
                columns: operands.own(),
                literals: operands.literals,
            });
        };
        let HeldOperands { columns, literals } = operands;
        let mut read = Vec::with_capacity(columns.len());
        for operand in columns {
            let column = if operand.joined.is_some_and(|(row, _)| row == read_row) {
                Some(operand.column)
            } else {
                operand.own.and_then(|own| {
                    reader
                        .columns()
                        .iter()
                        .find(|(equated, _)| same_column::<DB>(equated, own))
                        .map(|(_, named)| *named)
                })
            };
            let Some(column) = column else {
                let first = operand
                    .joined
                    .map_or_else(|| self.table, |(_, row)| row.table());
                return Err(HelperRefusal::CapAcrossRows {
                    function: self.function.to_string(),
                    first: table_identity(first).to_string(),
                    second: table_identity(reader.table()).to_string(),
                    cap: self.arms.cap.to_string(),
                });
            };
            self.arms
                .pairs_alike(reader.table(), column, operand.position, db)?;
            read.push((
                operand.position,
                ColumnName::from_stored(column.stored_column_name()),
            ));
        }
        Ok(CapLink::Held {
            reader: CapReader::Joined(read_row),
            columns: read,
            literals,
        })
    }
}

impl<DB: DatabaseLike> CapArms<'_, '_, DB> {
    /// The refusal of `operand`, neither a column nor a literal a pair is named by.
    fn operand(&self, operand: String) -> HelperRefusal {
        HelperRefusal::CapOperand {
            capped: self.capped.clone(),
            cap: self.cap.to_string(),
            operand,
        }
    }

    /// Refuses `column` of `table` paired with the column at `position` of a cap arm,
    /// unless both are of one type whose text spelling decides equality, since a pair
    /// object is named by that spelling on either side.
    fn pairs_alike(
        &self,
        table: &DB::Table,
        column: &DB::Column,
        position: usize,
        db: &DB,
    ) -> Result<(), HelperRefusal> {
        let declared = column.data_type(db);
        let table = table_identity(table);
        let name = column.stored_column_name();
        let decides = spelling_decides_equality(&table, &name, db);
        for pairs in self.pairs {
            let Some(Returned::Read(paired)) = pairs
                .column(position)
                .and_then(|returned| pairs.grant.returned().get(returned))
            else {
                continue;
            };
            let spelled = paired.data_type(db);
            if !decides || declared.normalized_name(db) != spelled.normalized_name(db) {
                return Err(HelperRefusal::CapUnlikeTypes {
                    capped: self.capped.clone(),
                    table: table.to_string(),
                    column: name.to_string(),
                    cap: self.cap.to_string(),
                    paired: paired.stored_column_name().into_owned(),
                });
            }
        }
        for (setting, types) in self.settings.iter().zip(self.setting_types) {
            if let Some(spelled) = types.get(position) {
                setting_alike(self.cap, &setting.source, (&table, &name), spelled, db)?;
            }
        }
        Ok(())
    }
}

/// Whether `left` and `right`, columns of one table, are the same column.
fn same_column<DB: DatabaseLike>(left: &DB::Column, right: &DB::Column) -> bool {
    left.stored_column_name() == right.stored_column_name()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::expr::parse_expr_for_tests as parse_expr;
    use crate::parser::sql_parser::parse_schema;
    use crate::test_support::{caller, caller_deployment, LOGIN_ROLE};

    /// A registry nobody read for a deployment cannot say which setting is the caller, so
    /// a declared helper it meets is refused naming that, rather than answered against
    /// settings nobody declared.
    #[test]
    fn a_helper_read_without_a_deployment_is_refused() {
        let db = parse_schema(
            "CREATE TABLE projects (id UUID PRIMARY KEY);
             CREATE TABLE tasks (id UUID PRIMARY KEY, project_id UUID);
             CREATE FUNCTION projects_with(level TEXT) RETURNS SETOF UUID
                 LANGUAGE sql STABLE SECURITY DEFINER SET search_path = public
                 AS 'SELECT id FROM projects';",
        )
        .expect("the schema parses");
        let mut registry = FunctionRegistry::new();
        registry.declare_helpers(["projects_with"]);
        let expr = parse_expr("project_id IN (SELECT projects_with('read'))");

        let helper_sets = HelperSets::new(&db, registry.deployment());
        let classified = recognize_declared_helper(&expr, &db, &registry, "tasks", &helper_sets)
            .expect("the call is a declared helper's");
        assert_eq!(
            classified.pattern,
            PatternClass::Unknown(UnclassifiedExpr {
                sql_text: expr.to_string(),
                reason: "declared helper 'projects_with' is read without a deployment naming \
                         the caller"
                    .to_string(),
            })
        );
    }

    /// A call is answered once, and a later call of the same helper with the same literals
    /// reads that answer, while another literal or another helper is answered apart.
    #[test]
    fn a_call_written_alike_reads_the_set_already_answered() {
        let db = parse_schema(
            "CREATE TABLE teams (id TEXT PRIMARY KEY);
             CREATE TABLE team_grants (team_id TEXT NOT NULL REFERENCES teams (id),
                 principal_id TEXT NOT NULL, role TEXT NOT NULL,
                 PRIMARY KEY (team_id, principal_id));
             CREATE FUNCTION teams_with(min_role TEXT) RETURNS SETOF TEXT
                 LANGUAGE sql STABLE SECURITY DEFINER SET search_path = public AS $$
                 SELECT g.team_id FROM team_grants g
                 WHERE g.principal_id = current_setting('app.user_id', true)
                   AND (g.role = 'admin' OR min_role = 'read')
                 $$;
             CREATE FUNCTION teams_led(min_role TEXT) RETURNS SETOF TEXT
                 LANGUAGE sql STABLE SECURITY DEFINER SET search_path = public AS $$
                 SELECT g.team_id FROM team_grants g
                 WHERE g.principal_id = current_setting('app.user_id', true)
                   AND g.role = 'admin'
                 $$;
             CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
             ALTER FUNCTION teams_with(TEXT) OWNER TO authz_owner;
             ALTER FUNCTION teams_led(TEXT) OWNER TO authz_owner;
             GRANT SELECT ON team_grants TO authz_owner;",
        )
        .expect("the schema parses");
        let deployment = caller_deployment();
        let helper_sets = HelperSets::new(&db, Some(&deployment));
        let helper = |name: &str| {
            db.functions()
                .find(|function| function.name() == name)
                .expect("the helper is declared")
        };
        let answered = |function, level: &str| {
            let literal = Expr::value(Value::SingleQuotedString(level.to_string()));
            let (_, set) = helper_sets
                .answered(
                    function,
                    &[FunctionArg::Unnamed(FunctionArgExpr::Expr(literal))],
                    &FunctionRegistry::new(),
                )
                .expect("the call is answered");
            set
        };

        let read = answered(helper("teams_with"), "read");
        assert!(Rc::ptr_eq(&read, &answered(helper("teams_with"), "read")));
        assert!(!Rc::ptr_eq(&read, &answered(helper("teams_with"), "write")));
        assert!(!Rc::ptr_eq(&read, &answered(helper("teams_led"), "read")));
    }

    /// A helper reading no role a request selected is answered once for every acting
    /// role, while one passing `current_setting('role')` on is answered for each role
    /// apart.
    #[test]
    fn only_a_helper_reading_the_selected_role_is_answered_per_role() {
        let db = parse_schema(
            "CREATE TABLE teams (id TEXT PRIMARY KEY);
             CREATE TABLE team_grants (team_id TEXT NOT NULL REFERENCES teams (id),
                 principal_id TEXT NOT NULL, kind TEXT NOT NULL,
                 PRIMARY KEY (team_id, principal_id, kind));
             CREATE FUNCTION teams_for(caller_kind TEXT) RETURNS SETOF TEXT
                 LANGUAGE sql STABLE SECURITY DEFINER SET search_path = public AS $$
                 SELECT g.team_id FROM team_grants g
                 WHERE g.principal_id = current_setting('app.user_id', true)
                   AND g.kind = caller_kind
                 $$;
             CREATE FUNCTION teams_as_role() RETURNS SETOF TEXT
                 LANGUAGE sql STABLE SECURITY DEFINER SET search_path = public AS $$
                 SELECT * FROM teams_for(current_setting('role'))
                 $$;
             CREATE FUNCTION teams_as_reader() RETURNS SETOF TEXT
                 LANGUAGE sql STABLE SECURITY DEFINER SET search_path = public AS $$
                 SELECT * FROM teams_for('reader')
                 $$;
             CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
             ALTER FUNCTION teams_for(TEXT) OWNER TO authz_owner;
             ALTER FUNCTION teams_as_role() OWNER TO authz_owner;
             ALTER FUNCTION teams_as_reader() OWNER TO authz_owner;
             GRANT SELECT ON team_grants TO authz_owner;",
        )
        .expect("the schema parses");
        let deployment = Deployment::new(LOGIN_ROLE, ["reader", "writer"], [caller("app.user_id")])
            .expect("a valid deployment");
        let helper_sets = HelperSets::new(&db, Some(&deployment));
        let answered = |name: &str, role: &str| {
            let function = db
                .functions()
                .find(|function| function.name() == name)
                .expect("the helper is declared");
            let mut registry = FunctionRegistry::new();
            registry.set_acting_role(Some(role));
            let (_, set) = helper_sets
                .answered(function, &[], &registry)
                .expect("the call is answered");
            set
        };

        assert!(Rc::ptr_eq(
            &answered("teams_as_reader", "reader"),
            &answered("teams_as_reader", "writer")
        ));
        let reader = answered("teams_as_role", "reader");
        assert!(Rc::ptr_eq(&reader, &answered("teams_as_role", "reader")));
        assert!(!Rc::ptr_eq(&reader, &answered("teams_as_role", "writer")));
    }
}
