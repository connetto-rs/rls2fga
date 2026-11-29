#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use alloc::collections::BTreeMap;
use serde::{Deserialize, Serialize};
use sqlparser::ast::{
    BinaryOperator, Expr, Function, FunctionArguments, SelectItem, SetExpr, Statement, Value,
};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use sqlparser::tokenizer::{Token, Tokenizer};

use crate::classifier::function_registry::DeclaredSources;
use crate::classifier::recognizers::{lowered_value, projected_select, renaming_reason};
use crate::parser::expr::{
    function_arg_expr, function_call, positional_function_arg, string_literal, CastChain,
};
use crate::parser::names::{
    builtin_function_name, folded_function_name, is_current_user_keyword_name, role_keyword,
    RoleKeyword,
};
use crate::types::{ColumnName, RequestNormalization};

/// Complete metadata for a role-threshold team membership join.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TeamMembershipConfig {
    /// Table that stores team memberships.
    pub table: String,
    /// User column in the membership table.
    pub user_col: ColumnName,
    /// Team column in the membership table.
    pub team_col: ColumnName,
}

/// Semantic classification of a SQL function body.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
#[allow(clippy::large_enum_variant)]
pub enum FunctionSemantic {
    /// A role-threshold function that returns an integer role level.
    /// Checks: direct ownership → team membership → explicit grants.
    #[serde(rename = "role_threshold")]
    RoleThreshold {
        /// Positional index of the user parameter in the function signature.
        user_param_index: usize,
        /// Positional index of the resource parameter in the function signature.
        resource_param_index: usize,
        /// Maps role name (e.g. `"viewer"`) to its integer level.
        role_levels: BTreeMap<String, i32>,
        /// Table that stores explicit role grants.
        grant_table: String,
        /// Column in `grant_table` identifying the grantee (user or team).
        grant_grantee_col: ColumnName,
        /// Column in `grant_table` identifying the target resource.
        grant_resource_col: ColumnName,
        /// Column in `grant_table` storing the integer role level.
        grant_role_col: ColumnName,
        /// Optional team membership join.
        #[serde(default)]
        team_membership: Option<TeamMembershipConfig>,
        /// Optional user principal table used for ownership/grant subject resolution.
        #[serde(default)]
        user_table: Option<String>,
        /// Primary-key column of `user_table`.
        #[serde(default)]
        user_pk_col: Option<ColumnName>,
        /// Optional team principal table used for ownership/grant subject resolution.
        #[serde(default)]
        team_table: Option<String>,
        /// Primary-key column of `team_table`.
        #[serde(default)]
        team_pk_col: Option<ColumnName>,
    },

    /// A function that returns the current authenticated user's ID.
    #[serde(rename = "current_user_accessor")]
    CurrentUserAccessor {
        /// SQL return type of the accessor (e.g. `"uuid"`).
        #[serde(default = "default_uuid")]
        returns: String,
    },

    /// A function policies compare with role names, such as Supabase's `auth.role()`.
    ///
    /// It is read by the body the schema gives it, which replaces this declaration, so a
    /// call to one the schema does not define is refused.
    #[serde(rename = "role_accessor")]
    RoleAccessor {
        /// SQL return type of the accessor (e.g. `"text"`).
        #[serde(default = "default_text")]
        returns: String,
    },

    /// A function whose whole body reads one `current_setting` key, so calling it is
    /// calling that key and the two spellings are one declaration.
    #[serde(rename = "setting_reader")]
    SettingReader {
        /// The key the body reads.
        key: String,
        /// True where the body wraps the whole read in `NULLIF(_, '')`, so calling it is
        /// that wrapped read.
        #[serde(default)]
        skips_empty: bool,
        /// The function the body applies to the read, so calling it is that function of
        /// the read, or `None` where the body returns the read itself.
        #[serde(default)]
        normalization: Option<RequestNormalization>,
    },

    /// A function whose whole body is a `COALESCE` of declared sources, so calling it
    /// hands over the value the first source gives, the way `PostgreSQL` reads the
    /// `COALESCE`.
    ///
    /// Supabase's `auth.role()` reads
    /// `COALESCE(NULLIF(current_setting('request.jwt.claim.role', true), ''), NULLIF
    /// (current_setting('request.jwt.claims', true), '')::jsonb ->> 'role')`, and a
    /// comparison of a call against a constant is a comparison of the value that read
    /// hands over.
    #[serde(rename = "setting_fallback")]
    SettingFallback {
        /// The sources the body tries, in the order the body reads them.
        sources: Vec<SettingFallbackSource>,
    },

    /// A function whose whole body expands one declared setting into rows, so calling it
    /// is reading that setting as a set and the two spellings are one declaration.
    ///
    /// Distinct from [`FunctionSemantic::SettingReader`] because the body decides how the
    /// setting becomes a set, and dropping that would lose the separator a split needs.
    #[serde(rename = "set_reader")]
    SetReader {
        /// The key the body reads.
        key: String,
        /// The field path taken out of that key's value.
        #[serde(default)]
        path: Vec<String>,
        /// The separator the body splits on, absent where the source is already a list.
        #[serde(default)]
        separator: Option<String>,
    },

    /// A `STABLE SECURITY DEFINER` SQL helper returning a set, which the deployment
    /// trusts to stand for the grants its body reads.
    ///
    /// Declaring one asserts that every role a request runs as may execute it, since a
    /// caller lacking `EXECUTE` gets an error where the model grants. What the helper
    /// returns is read through `sql-traits`' `FunctionLike::helper_set`, naming the
    /// conditions it reads, which refuses a body or an owner it cannot prove.
    #[serde(rename = "declared_helper")]
    DeclaredHelper {},

    /// A function whose semantics could not be determined.
    #[serde(rename = "unknown")]
    Unknown {
        /// Explanation of why analysis failed.
        reason: String,
    },
}

fn default_text() -> String {
    "text".to_string()
}

fn default_uuid() -> String {
    "uuid".to_string()
}

pub(crate) fn normalize_setting_key(key: &str) -> String {
    key.trim().to_ascii_lowercase()
}

/// The body's significant tokens, or [`None`] where the lexer cannot read it.
///
/// Whitespace carries the comments, so dropping it drops both. A literal, a
/// dollar-quoted block and a quoted identifier each arrive as their own token, so no
/// keyword spelled inside one is ever mistaken for code.
fn significant_tokens(sql: &str) -> Option<Vec<Token>> {
    Some(
        Tokenizer::new(&PostgreSqlDialect {}, sql)
            .tokenize()
            .ok()?
            .into_iter()
            .filter(|token| !matches!(token, Token::Whitespace(_)))
            .collect(),
    )
}

/// The folded value of an unquoted word, which is the only shape a keyword takes.
fn bare_word(token: &Token) -> Option<String> {
    match token {
        Token::Word(word) if word.quote_style.is_none() => Some(word.value.to_ascii_lowercase()),
        _ => None,
    }
}

fn contains_identifier_token(sql: &str, target: &str) -> bool {
    significant_tokens(sql).is_some_and(|tokens| {
        tokens
            .iter()
            .filter_map(bare_word)
            .any(|word| word == target)
    })
}

fn contains_disallowed_complex_token(tokens: &[Token]) -> bool {
    const COMPLEX_TOKENS: &[&str] = &[
        "insert", "update", "delete", "from", "where", "join", "begin", "end", "if", "loop",
        "raise", "perform", "execute", "call", "create", "drop", "alter",
    ];
    tokens
        .iter()
        .filter_map(bare_word)
        .any(|word| COMPLEX_TOKENS.contains(&word.as_str()))
}

/// True when the declaration returns one value that can name the caller.
///
/// Not a collection and not a set: those are many identities, not one. Not a document
/// either: `sub` inside a token is an identity and so is `tenant`, and a body that hands
/// back the whole token leaves nothing to say which of them the caller is.
fn returns_one_identity(return_type_lower: &str) -> bool {
    if return_type_lower.trim().is_empty() {
        return false;
    }

    // `TABLE(...)` reaches here as `"table"`, carrying no `setof` token to notice.
    !return_type_lower.contains("[]")
        && !contains_identifier_token(return_type_lower, "array")
        && !contains_identifier_token(return_type_lower, "setof")
        && !contains_identifier_token(return_type_lower, "table")
        && !contains_identifier_token(return_type_lower, "json")
        && !contains_identifier_token(return_type_lower, "jsonb")
}

/// Whether the tokens read the effective session role as code.
///
/// An alias is not a read: `AS current_user` names a column, and so does a bare
/// `current_user` following an expression, which is the alias form without `AS`. The
/// closing parens a preceding expression may end with are skipped, so
/// `(SELECT 1) current_user` reads as the alias it is.
fn reads_effective_user(tokens: &[Token]) -> bool {
    fn can_precede_an_operand(word: &str) -> bool {
        matches!(
            word,
            "select"
                | "where"
                | "and"
                | "or"
                | "not"
                | "when"
                | "then"
                | "else"
                | "case"
                | "on"
                | "from"
                | "join"
                | "left"
                | "right"
                | "inner"
                | "outer"
                | "cross"
                | "full"
                | "having"
                | "group"
                | "order"
                | "by"
                | "limit"
                | "offset"
                | "return"
                | "returning"
                | "into"
                | "values"
                | "set"
                | "is"
                | "in"
                | "exists"
                | "distinct"
                | "all"
                | "any"
                | "some"
                | "union"
                | "intersect"
                | "except"
                | "null"
                | "true"
                | "false"
        )
    }

    tokens.iter().enumerate().any(|(at, token)| {
        if !bare_word(token).is_some_and(|word| is_current_user_keyword_name(&word)) {
            return false;
        }
        // The preceding word, and whether only closing parens stand between the two.
        let mut only_closing_parens = true;
        let mut preceding = None;
        for earlier in tokens.get(..at).into_iter().flatten().rev() {
            if let Some(word) = bare_word(earlier) {
                preceding = Some(word);
                break;
            }
            if !matches!(earlier, Token::RParen) {
                only_closing_parens = false;
            }
        }
        let Some(preceding) = preceding else {
            return true;
        };
        if preceding == "as" {
            return false;
        }
        !only_closing_parens || can_precede_an_operand(&preceding)
    })
}

fn contains_function_call_token(tokens: &[Token], function_name: &str) -> bool {
    tokens.windows(2).any(|pair| {
        pair.first().and_then(bare_word).as_deref() == Some(function_name)
            && pair.get(1) == Some(&Token::LParen)
    })
}

/// Whether the body names an accessor at all, and does so as a direct expression.
///
/// [`None`] where the lexer cannot read the body, which names no accessor.
fn accessor_shape(body: &str) -> Option<bool> {
    let tokens = significant_tokens(body)?;
    let marks_an_accessor =
        contains_function_call_token(&tokens, "current_setting") || reads_effective_user(&tokens);
    Some(marks_an_accessor && !contains_disallowed_complex_token(&tokens))
}

/// Extract the literal setting key from `current_setting('key')` or
/// `current_setting('key', missing_ok)`.
///
/// The two-argument form returns NULL instead of raising when the key is unset.
/// That only makes the policy deny (a NULL comparison is never true), so the key
/// identifies the current user exactly as in the one-argument form.
pub(crate) fn current_setting_literal_key(expr: &Expr) -> Option<String> {
    let Expr::Function(func) = expr else {
        return None;
    };
    if builtin_function_name(func).as_deref() != Some("current_setting") {
        return None;
    }
    let FunctionArguments::List(arg_list) = &func.args else {
        return None;
    };
    let ([arg] | [arg, _]) = arg_list.args.as_slice() else {
        return None;
    };
    let key = string_literal(function_arg_expr(arg)?)?;

    Some(normalize_setting_key(&key))
}

/// Whether `expr`, a `current_setting` call, raises `42704` where the setting was never
/// set, its `missing_ok` argument absent or no literal `true`.
pub(crate) fn current_setting_raises_when_unset(expr: &Expr) -> bool {
    !matches!(
        expr,
        Expr::Function(Function { args: FunctionArguments::List(arg_list), .. })
            if matches!(
                arg_list.args.as_slice(),
                [_, missing_ok] if matches!(
                    function_arg_expr(missing_ok),
                    Some(Expr::Value(value)) if value.value == Value::Boolean(true)
                )
            )
    )
}

/// A body expression that reads the caller, and the cast in it that can rename what the
/// function returns. A cast is proven only by the type the deployment declares the caller
/// setting it reads canonical for.
struct BodyCallerRead {
    /// The caller setting whose declaration would prove the cast.
    key: String,
    /// The first cast that renames the caller.
    renaming: Option<String>,
}

/// The caller a body expression reads, a setting the deployment declares as the caller,
/// bare or wrapped in `NULLIF(_, '')` where a request may leave it unset. Such a request
/// never sends `''`, so the wrap turns only the unset readings into `NULL`, while on a
/// caller every request sets `''` is a caller the wrap would hide. A role keyword names a
/// role, never the caller.
fn body_caller_read(expr: &Expr, sources: &DeclaredSources) -> Option<BodyCallerRead> {
    let (casts, read, skips_empty) = emptied_read(expr)?;
    let key = current_setting_literal_key(read)?;
    let declared = sources
        .caller(&key, &[])
        .filter(|source| !skips_empty || source.may_be_unset())?
        .canonical_type();
    Some(BodyCallerRead {
        renaming: casts.renaming(declared.as_deref()).map(str::to_string),
        key,
    })
}

/// The read under `expr`'s casts, seen through `NULLIF(<read>, '')`, with every cast
/// around and inside the wrap, outermost first, and whether the wrap is there.
fn emptied_read(expr: &Expr) -> Option<(CastChain, &Expr, bool)> {
    let (mut casts, peeled) = CastChain::peeled(expr);
    match peeled {
        Expr::Function(function) if empty_sentinel_nullif(function) => {
            let (inner, read) = CastChain::peeled(positional_function_arg(function, 0)?);
            casts.extend(inner);
            Some((casts, read, true))
        }
        _ => Some((casts, peeled, false)),
    }
}

/// The role keyword a whole body returns, when the body is nothing but that keyword and
/// no cast in it can rename the name the keyword reads.
pub(crate) fn body_role_keyword(
    body: &str,
    return_type: &str,
    language: &str,
) -> Option<RoleKeyword> {
    if language != "sql"
        || !returns_one_identity(&return_type.to_lowercase())
        || contains_disallowed_complex_token(&significant_tokens(body)?)
    {
        return None;
    }
    let expr = body_single_projection(body)?;
    let (casts, peeled) = CastChain::peeled(&expr);
    if casts.renaming(Some("text")).is_some() {
        return None;
    }
    match peeled {
        Expr::Identifier(ident) if ident.quote_style.is_none() => role_keyword(&ident.value),
        Expr::Function(func) if matches!(func.args, FunctionArguments::None) => {
            role_keyword(&func.name.to_string())
        }
        _ => None,
    }
}

/// The single expression a one-statement `SELECT` body projects, when nothing in the
/// body can drop that row.
///
/// The one place a body is unwrapped to its expression, so a rule applied to one reader
/// cannot be dropped by another. The narrowing check is [`projected_select`], the same
/// one a scalar subquery in the policy goes through, because a body that yields no row
/// returns NULL and a comparison against NULL hides the row while the model would grant
/// it. Sharing it is what stops the two spellings of one hazard being guarded apart.
///
/// A body's `WITH` binds names the projection reads, so it moves into the `EXISTS` the
/// projection is, which scopes it over exactly what it scoped before. Any other projection
/// has nowhere to keep it and is `None`.
pub(crate) fn body_single_projection(body: &str) -> Option<Expr> {
    let statements = Parser::parse_sql(&PostgreSqlDialect {}, body).ok()?;
    let [Statement::Query(mut query)] = <[Statement; 1]>::try_from(statements).ok()? else {
        return None;
    };
    projected_select(&query)?;
    let with = query.with.take();
    let SetExpr::Select(select) = *query.body else {
        return None;
    };
    let [SelectItem::UnnamedExpr(expr) | SelectItem::ExprWithAlias { expr, .. }] =
        <[SelectItem; 1]>::try_from(select.projection).ok()?
    else {
        return None;
    };
    match (with, expr) {
        (None, expr) => Some(expr),
        (
            Some(with),
            Expr::Exists {
                mut subquery,
                negated,
            },
        ) if subquery.with.is_none() => {
            subquery.with = Some(with);
            Some(Expr::Exists { subquery, negated })
        }
        (Some(_), _) => None,
    }
}

/// The value a one-statement `SELECT` body returns, its single expression where
/// [`body_single_projection`] reads one and else the whole query as a scalar subquery.
///
/// A function returning one value hands back the first row of the query, and a scalar
/// subquery the only row, so the two agree only on a query selecting at most one row,
/// which whoever reads the subquery has to prove.
pub(crate) fn body_returned_value(body: &str) -> Option<Expr> {
    body_single_projection(body).or_else(|| {
        let statements = Parser::parse_sql(&PostgreSqlDialect {}, body).ok()?;
        let [Statement::Query(query)] = <[Statement; 1]>::try_from(statements).ok()? else {
            return None;
        };
        Some(Expr::Subquery(query))
    })
}

/// The type each value a function declared to return `declared` hands over has, lower
/// case, a set's element for a set returning one.
pub(crate) fn returned_value_type(declared: &str) -> String {
    let declared = declared.to_ascii_lowercase();
    declared
        .strip_prefix("setof ")
        .unwrap_or(&declared)
        .trim()
        .to_string()
}

/// The caller read a whole body makes, when the body has the shape of an accessor.
fn body_caller_read_of(
    body: &str,
    return_type: &str,
    language: &str,
    sources: &DeclaredSources,
) -> Option<BodyCallerRead> {
    // A *direct* accessor expression, not a complex function that merely references
    // current_user or current_setting incidentally, such as an audit trigger that
    // records the caller and returns something else.
    if language != "sql" || !returns_one_identity(return_type) || accessor_shape(body) != Some(true)
    {
        return None;
    }
    body_caller_read(&body_single_projection(body)?, sources)
}

/// The `current_setting` read a whole body returns.
pub(crate) struct BodySettingRead {
    /// The key the body reads.
    pub(crate) key: String,
    /// Every cast around and inside the read, outermost first, inside the call of the
    /// normalization where there is one.
    pub(crate) casts: CastChain,
    /// True where the body wraps the read in `NULLIF(_, '')`.
    pub(crate) skips_empty: bool,
    /// True where the read raises `42704` on a setting the request never set.
    pub(crate) raises_when_unset: bool,
    /// The function the body applies to the read and every cast around its call,
    /// outermost first.
    pub(crate) normalization: Option<(RequestNormalization, CastChain)>,
}

/// The `current_setting` read a whole body returns, bare or wrapped in `NULLIF(_, '')`,
/// either way optionally lowered by `lower`, so a call to the function is that read.
pub(crate) fn body_setting_read(body: &str) -> Option<BodySettingRead> {
    setting_read_of(&body_single_projection(body)?)
}

/// The `current_setting` read `expr` is, bare or wrapped in `NULLIF(_, '')`, either way
/// optionally lowered by `lower`.
pub(crate) fn setting_read_of(expr: &Expr) -> Option<BodySettingRead> {
    let (normalization, value) = match lowered_value(expr) {
        Some((casts, argument)) => (Some((RequestNormalization::Lower, casts)), argument),
        None => (None, expr),
    };
    let (casts, read, skips_empty) = emptied_read(value)?;
    Some(BodySettingRead {
        key: current_setting_literal_key(read)?,
        casts,
        skips_empty,
        raises_when_unset: current_setting_raises_when_unset(read),
        normalization,
    })
}

/// One source of a fallback body read.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SettingFallbackSource {
    /// The key the source reads.
    pub key: String,
    /// The field path taken out of that key's value, empty where the whole value is the
    /// source.
    #[serde(default)]
    pub path: Vec<String>,
    /// True where the source is wrapped in `NULLIF`, and so an empty value, or an unset
    /// one, keeps the fallback going.
    #[serde(default)]
    pub skips_empty: bool,
}

/// The `COALESCE` of declared sources a whole body reads, when the body has the shape of
/// a fallback, in the order the body tries them.
///
/// Each source must be declared one single value, and a cast that renames a source's
/// value is a refusal, since the caller's value then stands for a different value than
/// the one the deployment declares.
pub(crate) fn body_setting_fallback(
    body: &str,
    sources: &DeclaredSources,
) -> Option<Vec<SettingFallbackSource>> {
    let expr = body_single_projection(body)?;
    let (outer, peeled) = CastChain::peeled(&expr);
    let function = function_call(peeled)?;
    // The `COALESCE` argument list the body projects, since no other call is a fallback.
    let (Some("coalesce"), FunctionArguments::List(list)) =
        (folded_function_name(function).as_deref(), &function.args)
    else {
        return None;
    };
    // A `COALESCE` of one source is that source, which is the setting reader above.
    if list.args.len() < 2 {
        return None;
    }
    list.args
        .iter()
        .filter_map(function_arg_expr)
        .map(|arg| {
            let shape = fallback_source_shape(arg)?;
            let FallbackSourceShape {
                key,
                path,
                skips_empty,
                value_casts,
            } = shape;
            let declared = sources
                .get(&key, &path)
                .filter(|source| source.is_scalar())?;
            let mut casts = outer.clone();
            casts.extend(value_casts);
            if casts
                .renaming(declared.canonical_type().as_deref())
                .is_some()
            {
                return None;
            }
            Some(SettingFallbackSource {
                key: normalize_setting_key(&key),
                path,
                skips_empty,
            })
        })
        .collect()
}

/// One source shape a fallback read has, before the deployment declares it.
#[derive(Debug, Clone)]
pub(crate) struct FallbackSourceShape {
    /// The `current_setting` key the source reads.
    pub(crate) key: String,
    /// The field path taken out of that key's value, empty for the whole value.
    pub(crate) path: Vec<String>,
    /// True where the source is wrapped in `NULLIF(_, '')`.
    pub(crate) skips_empty: bool,
    /// The casts on the source's value, outermost first.
    pub(crate) value_casts: CastChain,
}

/// The shape one source of a fallback read has: a declared read, optionally wrapped in
/// `NULLIF(_, '')`, the whole value or one field of it.
///
/// The wrap is what the unset reading `PostgreSQL` gives a bare setting needs, and a
/// field the document does not carry reads as `NULL` the same way an unset setting does.
/// The wrap may sit on the value itself or, for a field, on the document it is taken
/// from, where the unset and the `''` readings of the document both leave the field
/// `NULL`.
pub(crate) fn fallback_source_shape(arg: &Expr) -> Option<FallbackSourceShape> {
    let (value_casts, peeled) = CastChain::peeled(arg);
    let (inner, skips_empty) = match function_call(peeled) {
        Some(function) if empty_sentinel_nullif(function) => {
            (positional_function_arg(function, 0)?, true)
        }
        _ => (peeled, false),
    };
    let (value_casts, key, path, skips_empty) = match CastChain::peeled(inner) {
        (
            inner_casts,
            Expr::BinaryOp {
                left,
                op: BinaryOperator::LongArrow,
                right,
            },
        ) => {
            let field = string_literal(right)?;
            let (document_casts, document) = CastChain::peeled(left);
            // The parse into `jsonb` the arrow needs is structure, not a value cast, and
            // any other cast of the document is not one `PostgreSQL` would run.
            if document_casts.without_json_parse().outermost().is_some() {
                return None;
            }
            let (document, skips_empty) = match function_call(document) {
                Some(function) if empty_sentinel_nullif(function) => {
                    (positional_function_arg(function, 0)?, true)
                }
                _ => (document, skips_empty),
            };
            let mut value_casts = value_casts;
            value_casts.extend(inner_casts);
            (
                value_casts,
                current_setting_literal_key(document)?,
                vec![field],
                skips_empty,
            )
        }
        (inner_casts, root) => {
            let mut value_casts = value_casts;
            value_casts.extend(inner_casts);
            (
                value_casts,
                current_setting_literal_key(root)?,
                vec![],
                skips_empty,
            )
        }
    };
    Some(FallbackSourceShape {
        key,
        path,
        skips_empty,
        value_casts,
    })
}

/// Whether `function` is `NULLIF(_, '')`, whose sentinel is the reading a bare
/// `current_setting` gives a setting the request left unset.
pub(crate) fn empty_sentinel_nullif(function: &Function) -> bool {
    builtin_function_name(function).as_deref() == Some("nullif")
        && positional_function_arg(function, 1)
            .is_some_and(|sentinel| string_literal(sentinel).is_some_and(|value| value.is_empty()))
}

impl FunctionSemantic {
    /// Classify a function body by its shape, reading the deployment's `sources`.
    ///
    /// A setting is per session, so whether the function runs as its owner does not
    /// change what a caller setting read returns.
    pub(crate) fn analyze_body_with_sources(
        body: &str,
        return_type: &str,
        language: &str,
        sources: &DeclaredSources,
    ) -> Option<FunctionSemantic> {
        let return_type_lower = return_type.to_lowercase();
        let read = body_caller_read_of(body, &return_type_lower, language, sources)?;
        read.renaming
            .is_none()
            .then(|| FunctionSemantic::CurrentUserAccessor {
                returns: return_type_lower.trim().to_string(),
            })
    }
}

/// Why a body that reads the caller is no accessor, when the reason is a cast that can
/// rename what it returns.
pub(crate) fn renamed_caller_body(
    body: &str,
    return_type: &str,
    language: &str,
    sources: &DeclaredSources,
) -> Option<String> {
    let read = body_caller_read_of(body, &return_type.to_lowercase(), language, sources)?;
    let cast = read.renaming?;
    let subject = format!("its body reads current_setting('{}'), which", read.key);
    Some(renaming_reason(&subject, &cast, Some(&read.key)))
}

/// True when the body reads a keyword naming the acting role as a token, keyword
/// spellings inside literals and comments excluded.
/// A body the lexer cannot read answers `true`: the caller refuses on it, and a body
/// nobody can read is not one to conclude anything else from.
pub(crate) fn body_reads_effective_user(body: &str) -> bool {
    significant_tokens(body).is_none_or(|tokens| reads_effective_user(&tokens))
}

#[cfg(test)]
mod tests {
    use super::{
        body_setting_fallback, body_single_projection, FunctionSemantic, RoleKeyword,
        SettingFallbackSource, TeamMembershipConfig,
    };
    use crate::classifier::function_registry::DeclaredSources;
    use crate::parser::sql_parser::SettingValue;
    use crate::test_support::{
        caller, caller_deployment, json_field, scalar, sources, typed_caller,
    };
    use crate::types::ColumnName;
    use alloc::collections::BTreeMap;
    use sqlparser::ast::DataType;

    /// The semantics of an invoker body, read for the suite's caller deployment.
    fn analyze_body(body: &str, return_type: &str, language: &str) -> Option<FunctionSemantic> {
        FunctionSemantic::analyze_body_with_sources(
            body,
            return_type,
            language,
            &DeclaredSources::of(&caller_deployment()),
        )
    }

    /// A body's `WITH` binds names its projection reads, so it rides into the `EXISTS` the
    /// projection is, and a projection that cannot hold it is no expression at all.
    #[test]
    fn a_body_with_bindings_projects_them_inside_its_exists() {
        let walk = "WITH RECURSIVE up (id) AS (SELECT resource UNION SELECT e.parent_id FROM up JOIN public.edges e ON e.id = up.id) SELECT EXISTS (SELECT 1 FROM up)";
        assert_eq!(
            body_single_projection(walk).map(|expr| expr.to_string()),
            Some(
                "EXISTS (WITH RECURSIVE up (id) AS (SELECT resource UNION SELECT e.parent_id \
                 FROM up JOIN public.edges e ON e.id = up.id) SELECT 1 FROM up)"
                    .to_string()
            )
        );
        assert_eq!(
            body_single_projection("WITH t AS (SELECT 1 AS v) SELECT (SELECT v FROM t)"),
            None
        );
        assert_eq!(
            body_single_projection(
                "WITH t AS (SELECT 1 AS v) SELECT EXISTS (WITH u AS (SELECT 2) SELECT 1 FROM t)"
            ),
            None
        );
        assert_eq!(body_single_projection("SELECT 1; SELECT 2"), None);
        assert_eq!(body_single_projection("DELETE FROM t"), None);
    }

    /// A body falling back across two declared sources reads as that fallback, the
    /// sources in the order the body tries them, the field of the document among them.
    #[test]
    fn a_fallback_body_reads_its_sources_in_order() {
        let body = "SELECT coalesce(nullif(current_setting('request.jwt.claim.role', true), ''), (nullif(current_setting('request.jwt.claims', true), '')::jsonb ->> 'role'))::text";
        let sources = sources([
            scalar("request.jwt.claim.role"),
            json_field(
                "request.jwt.claims",
                &["role"],
                SettingValue::Scalar(DataType::Text),
            ),
        ]);
        assert_eq!(
            body_setting_fallback(body, &sources),
            Some(vec![
                SettingFallbackSource {
                    key: "request.jwt.claim.role".to_string(),
                    path: vec![],
                    skips_empty: true,
                },
                SettingFallbackSource {
                    key: "request.jwt.claims".to_string(),
                    path: vec!["role".to_string()],
                    skips_empty: true,
                }
            ])
        );
    }

    /// A body reads no fallback when a source it reads is not declared, when the document
    /// of a field is cast to anything other than the `jsonb` parse, when a cast renames a
    /// source's value, and when the `COALESCE` reads one source, which is the setting
    /// reader above.
    #[test]
    fn a_fallback_body_with_a_part_it_cannot_read_is_no_fallback() {
        let both = sources([
            scalar("request.jwt.claim.role"),
            json_field(
                "request.jwt.claims",
                &["role"],
                SettingValue::Scalar(DataType::Text),
            ),
        ]);
        // A source the deployment does not declare.
        assert_eq!(
            body_setting_fallback(
                "SELECT coalesce(current_setting('request.jwt.claim.role', true), \
                 current_setting('request.jwt.claims', true)::jsonb ->> 'role')",
                &sources([scalar("request.jwt.claim.role")])
            ),
            None
        );
        // A document cast other than the `jsonb` parse.
        assert_eq!(
            body_setting_fallback(
                "SELECT coalesce(nullif(current_setting('request.jwt.claim.role', true), ''), \
                 (nullif(current_setting('request.jwt.claims', true), '')::text ->> 'role'))",
                &both
            ),
            None
        );
        // A cast that renames a source's value.
        assert_eq!(
            body_setting_fallback(
                "SELECT coalesce(nullif(current_setting('request.jwt.claim.role', true), ''), \
                 (nullif(current_setting('request.jwt.claims', true), '')::jsonb ->> 'role')::integer)::text",
                &both
            ),
            None
        );
        // A `COALESCE` of one source is that source, which is the setting reader above.
        assert_eq!(
            body_setting_fallback(
                "SELECT coalesce(current_setting('request.jwt.claim.role', true))",
                &sources([scalar("request.jwt.claim.role")])
            ),
            None
        );
    }

    /// Every non-code placement of the keyword, for the one question that decides whether a
    /// definer function is refused. A spelling inside a literal, a comment or a
    /// dollar-quoted block is text, not a read.
    #[test]
    fn the_keyword_is_read_only_where_it_is_code() {
        for body in [
            "SELECT 'current_user'",
            "SELECT 1 -- current_user",
            "SELECT 1 /* current_user */",
            "SELECT 1 /* outer /* current_user */ still */",
            "SELECT $tag$ current_user $tag$",
            "SELECT $$ current_user $$",
            r#"SELECT "current_user""#,
            "SELECT 1 AS current_user",
            "SELECT (who) current_user",
        ] {
            assert!(
                !super::body_reads_effective_user(body),
                "{body:?} spells the keyword somewhere it is not code"
            );
        }
        for body in [
            "SELECT current_user",
            "SELECT CURRENT_USER",
            "SELECT current_role",
            "SELECT (current_user)",
            "SELECT current_user /* and a comment */",
        ] {
            assert!(
                super::body_reads_effective_user(body),
                "{body:?} reads the keyword as code"
            );
        }
    }

    /// A body the lexer cannot read is refused rather than guessed at.
    #[test]
    fn an_unlexable_body_reads_as_reading_the_caller() {
        for body in ["SELECT 'unterminated", "SELECT $tag$ unterminated"] {
            assert!(
                super::body_reads_effective_user(body),
                "{body:?} cannot be lexed, so nothing may be concluded from it"
            );
        }
    }

    /// The complex-token refusal reads code only, so a keyword inside a literal or a
    /// comment does not stop a direct accessor being recognized.
    #[test]
    fn a_complex_keyword_outside_code_does_not_refuse_the_accessor() {
        for body in [
            "SELECT current_setting('app.user_id') -- update",
            "SELECT current_setting('app.user_id') /* delete from */",
            "SELECT current_setting('app.current_user_id') /* update from */",
            r#"SELECT current_setting('app.user_id') AS "from""#,
        ] {
            assert!(
                analyze_body(body, "UUID", "sql").is_some(),
                "{body:?} is a direct accessor"
            );
        }
        for body in [
            "SELECT current_setting('app.user_id') FROM audit",
            "UPDATE audit SET who = current_setting('app.user_id') RETURNING who",
        ] {
            assert!(
                analyze_body(body, "UUID", "sql").is_none(),
                "{body:?} is not a direct accessor"
            );
        }
    }

    /// The body-shape question answers on its own, not only through the composition that
    /// consumes it: a DML or control-flow keyword in code refuses, one in a literal or a
    /// comment does not, and an unlexable body answers nothing.
    #[test]
    fn the_accessor_shape_reads_code_only() {
        for body in [
            "SELECT current_user",
            "SELECT current_setting('app.user_id')",
            "SELECT current_user -- delete from audit",
            "SELECT current_user /* update */",
            "SELECT 'delete from' || current_user",
        ] {
            assert_eq!(
                super::accessor_shape(body),
                Some(true),
                "{body:?} is a direct accessor shape"
            );
        }
        for body in [
            "SELECT current_user FROM audit",
            "SELECT current_user WHERE true",
            "INSERT INTO audit(who) VALUES (current_user)",
            "SELECT 1",
        ] {
            assert_eq!(
                super::accessor_shape(body),
                Some(false),
                "{body:?} is not a direct accessor shape"
            );
        }
        assert_eq!(super::accessor_shape("SELECT 'unterminated"), None);
    }

    /// An unlexable body names no accessor.
    #[test]
    fn an_unlexable_body_names_no_accessor() {
        assert!(analyze_body("SELECT current_user, 'unterminated", "UUID", "sql").is_none());
    }

    #[test]
    fn analyze_body_detects_current_user_accessor() {
        let semantic = analyze_body(
            "SELECT current_setting('app.current_user_id')",
            "TEXT",
            "sql",
        );

        assert!(matches!(
            semantic,
            Some(FunctionSemantic::CurrentUserAccessor { ref returns }) if returns == "text"
        ));
    }

    /// A body that casts the caller returns the value sent only where the deployment
    /// declares the caller in that cast's type.
    #[test]
    fn analyze_body_infers_a_cast_caller_only_through_a_declared_type() {
        let analyze = |body: &str, declared: DataType| {
            FunctionSemantic::analyze_body_with_sources(
                body,
                "UUID",
                "sql",
                &sources([typed_caller("app.user_id", declared)]),
            )
        };
        let cast = "SELECT current_setting('app.user_id')::uuid";
        let renamed = "SELECT current_setting('app.user_id')::integer::text";

        assert!(analyze(cast, DataType::Text).is_none());
        assert!(analyze(cast, DataType::Uuid).is_some());
        assert!(analyze(cast, DataType::Integer(None)).is_none());
        assert!(analyze(renamed, DataType::Text).is_none());
        assert!(analyze(renamed, DataType::Integer(None)).is_some());
        assert!(analyze(
            "SELECT current_setting('app.user_id')::text",
            DataType::Text
        )
        .is_some());
        assert!(analyze("SELECT current_user::uuid", DataType::Text).is_none());
    }

    /// `NULLIF(<caller read>, '')` of a caller a request may leave unset reads both unset
    /// readings as `NULL`, and a request carrying a caller never sends `''`, so a body
    /// returning it is the accessor the bare read is, its casts proven the same way. On a
    /// caller every request sets `''` is a caller the wrap would hide, and a wrap against
    /// another value changes the caller, so neither is an accessor.
    #[test]
    fn a_body_reading_the_caller_through_nullif_is_an_accessor() {
        let analyze = |body: &str, declared: DataType| {
            FunctionSemantic::analyze_body_with_sources(
                body,
                "UUID",
                "sql",
                &sources([typed_caller("app.user_id", declared).may_be_unset()]),
            )
        };
        let wrapped = "SELECT NULLIF(current_setting('app.user_id', true), '')::uuid";
        assert!(matches!(
            analyze(wrapped, DataType::Uuid),
            Some(FunctionSemantic::CurrentUserAccessor { ref returns }) if returns == "uuid"
        ));
        assert!(
            FunctionSemantic::analyze_body_with_sources(
                wrapped,
                "UUID",
                "sql",
                &sources([typed_caller("app.user_id", DataType::Uuid)]),
            )
            .is_none(),
            "a caller every request sets may be ''"
        );
        assert!(
            analyze(wrapped, DataType::Text).is_none(),
            "a cast the declaration does not prove renames the caller"
        );
        assert!(analyze(
            "SELECT NULLIF(current_setting('app.user_id', true)::text, '')::uuid",
            DataType::Uuid
        )
        .is_some());
        assert!(analyze(
            "SELECT NULLIF(current_setting('app.user_id', true)::integer::text, '')::uuid",
            DataType::Uuid
        )
        .is_none());
        assert!(analyze(
            "SELECT NULLIF(current_setting('app.user_id', true), 'none')::uuid",
            DataType::Uuid
        )
        .is_none());
    }

    /// A role keyword names the role a request acts as, which every request of a
    /// deployment shares, so a body returning one is no caller accessor.
    #[test]
    fn a_body_returning_a_role_keyword_names_no_caller() {
        for body in [
            "SELECT current_user::text",
            "SELECT current_role::text",
            "SELECT session_user::text",
            "SELECT user",
        ] {
            assert!(
                analyze_body(body, "TEXT", "sql").is_none(),
                "{body:?} names a role, not the caller"
            );
        }
    }

    /// A body is a role keyword only when it is nothing but one, spelled as the keyword
    /// and cast to nothing that can rename it. `session_user` is the login role whatever
    /// the function runs as, and a quoted spelling is a column.
    #[test]
    fn a_body_is_a_role_keyword_only_through_its_keywords() {
        for (body, keyword) in [
            ("SELECT current_user", RoleKeyword::Acting),
            ("SELECT CURRENT_USER::text", RoleKeyword::Acting),
            ("SELECT current_role", RoleKeyword::Acting),
            ("SELECT user", RoleKeyword::Acting),
            ("SELECT (current_user)", RoleKeyword::Acting),
            ("SELECT session_user", RoleKeyword::Login),
            ("SELECT SESSION_USER::varchar", RoleKeyword::Login),
        ] {
            assert_eq!(
                super::body_role_keyword(body, "TEXT", "sql"),
                Some(keyword),
                "{body:?}"
            );
        }
        for (body, language) in [
            (r#"SELECT "current_user""#, "sql"),
            ("SELECT current_setting('app.user_id')", "sql"),
            ("SELECT current_user FROM audit", "sql"),
            ("SELECT current_user", "plpgsql"),
            ("SELECT 'a' || current_user", "sql"),
            ("SELECT 'current_user'", "sql"),
            ("SELECT current_user::int", "sql"),
        ] {
            assert_eq!(
                super::body_role_keyword(body, "TEXT", language),
                None,
                "{body:?} in {language} is no role keyword"
            );
        }
    }

    #[test]
    fn analyze_body_does_not_auto_classify_role_threshold() {
        let semantic = analyze_body(
            "SELECT grant_level FROM grants WHERE user_id = $1",
            "integer",
            "sql",
        );

        assert!(
            semantic.is_none(),
            "role-threshold-like SQL should remain unclassified without explicit metadata"
        );
    }

    #[test]
    fn analyze_body_rejects_complex_body_that_incidentally_references_current_user() {
        // A PL/pgSQL audit function that writes current_user to a log table and
        // returns a UUID is NOT a current-user accessor.
        let audit_body = "
            INSERT INTO audit_log (table_name, performed_by)
            VALUES ($1, current_user);
            SELECT gen_random_uuid()::uuid;
        ";
        let semantic = analyze_body(audit_body, "UUID", "plpgsql");
        assert!(
            semantic.is_none(),
            "complex body mentioning current_user should not be auto-classified as accessor"
        );

        // A function with a FROM clause is also too complex.
        let complex_body = "SELECT u.id FROM users u WHERE u.login = current_user LIMIT 1::uuid";
        let semantic2 = analyze_body(complex_body, "UUID", "sql");
        assert!(
            semantic2.is_none(),
            "body with FROM clause should not be classified as accessor"
        );
    }

    /// A `current_setting` key that spells a SQL keyword as a substring is still a
    /// literal read, so the body stays a direct accessor.
    #[test]
    fn analyze_body_ignores_keyword_substrings_inside_literals() {
        for (key, note) in [
            (
                "app.from_user_id",
                "keyword-like substrings inside literals should not trigger complex-body rejection",
            ),
            (
                "custom.update_marker",
                "literal text containing update/from/etc must not be treated as SQL structure",
            ),
        ] {
            let semantic = FunctionSemantic::analyze_body_with_sources(
                &format!("SELECT current_setting('{key}')"),
                "UUID",
                "sql",
                &sources([caller(key)]),
            );
            assert!(
                matches!(
                    semantic,
                    Some(FunctionSemantic::CurrentUserAccessor { ref returns }) if returns == "uuid"
                ),
                "{note}, got: {semantic:?}"
            );
        }
    }

    #[test]
    fn analyze_body_rejects_comment_only_current_user_marker() {
        let semantic = analyze_body(
            "SELECT gen_random_uuid()::uuid -- current_user marker in comment",
            "UUID",
            "sql",
        );
        assert!(
            semantic.is_none(),
            "current_user marker in SQL comments must not classify as accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_nested_block_comment_current_user_marker() {
        let semantic = analyze_body(
            "SELECT gen_random_uuid()::uuid /* outer /* inner */ current_user */",
            "UUID",
            "sql",
        );
        assert!(
            semantic.is_none(),
            "nested block-comment marker must not classify as accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_literal_only_current_user_marker() {
        let semantic = analyze_body(
            "SELECT '-- current_user marker in literal only'::uuid",
            "UUID",
            "sql",
        );
        assert!(
            semantic.is_none(),
            "current_user marker in string literals must not classify as accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_alias_named_user() {
        let semantic = analyze_body("SELECT gen_random_uuid()::uuid AS user", "UUID", "sql");
        assert!(
            semantic.is_none(),
            "identifier token `user` used as an alias must not classify as accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_alias_named_current_user_or_current_role() {
        let alias_current_user = analyze_body(
            "SELECT gen_random_uuid()::uuid AS current_user",
            "UUID",
            "sql",
        );
        assert!(
            alias_current_user.is_none(),
            "alias named current_user must not classify as accessor"
        );

        let alias_current_role = analyze_body(
            "SELECT gen_random_uuid()::uuid AS current_role",
            "UUID",
            "sql",
        );
        assert!(
            alias_current_role.is_none(),
            "alias named current_role must not classify as accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_alias_without_as_named_current_user_or_current_role() {
        let alias_current_user =
            analyze_body("SELECT gen_random_uuid()::uuid current_user", "UUID", "sql");
        assert!(
            alias_current_user.is_none(),
            "implicit alias named current_user must not classify as accessor"
        );

        let alias_current_role =
            analyze_body("SELECT gen_random_uuid()::uuid current_role", "UUID", "sql");
        assert!(
            alias_current_role.is_none(),
            "implicit alias named current_role must not classify as accessor"
        );
    }

    #[test]
    fn analyze_body_does_not_treat_user_keyword_as_accessor_marker() {
        let semantic = analyze_body("SELECT user", "UUID", "sql");
        assert!(
            semantic.is_none(),
            "`user` keyword is too ambiguous to auto-classify as current-user accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_non_direct_current_user_expressions() {
        let case_expr = analyze_body(
            "SELECT CASE WHEN TRUE THEN current_user ELSE gen_random_uuid() END",
            "UUID",
            "sql",
        );
        assert!(
            case_expr.is_none(),
            "CASE expression containing current_user must not classify as direct accessor"
        );

        let coalesce_expr = analyze_body(
            "SELECT COALESCE(current_user, gen_random_uuid())",
            "UUID",
            "sql",
        );
        assert!(
            coalesce_expr.is_none(),
            "COALESCE expression containing current_user must not classify as direct accessor"
        );

        let concat_expr = analyze_body("SELECT current_user || ''", "UUID", "sql");
        assert!(
            concat_expr.is_none(),
            "composed expressions around current_user must not classify as direct accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_dollar_quoted_literal_only_current_user_marker() {
        let untagged = analyze_body("SELECT $$ current_user $$::uuid", "UUID", "sql");
        assert!(
            untagged.is_none(),
            "current_user marker in untagged dollar-quoted literals must not classify as accessor"
        );

        let tagged = analyze_body(
            "SELECT $tag$current_setting('app.current_user_id')$tag$::uuid",
            "UUID",
            "sql",
        );
        assert!(
            tagged.is_none(),
            "current_setting marker in tagged dollar-quoted literals must not classify as accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_identifier_substring_current_user_marker() {
        let semantic = analyze_body("SELECT my_current_user_token::uuid", "UUID", "sql");
        assert!(
            semantic.is_none(),
            "identifier substrings like my_current_user_token are not accessor markers"
        );
    }

    #[test]
    fn analyze_body_rejects_non_allowlisted_current_setting_key_by_default() {
        let semantic = analyze_body("SELECT current_setting('timezone')", "UUID", "sql");
        assert!(
            semantic.is_none(),
            "non-allowlisted current_setting keys must not be inferred as current-user accessors"
        );
    }

    #[test]
    fn analyze_body_accepts_a_declared_caller_setting() {
        let semantic = FunctionSemantic::analyze_body_with_sources(
            "SELECT current_setting('tenant.current_user_uuid')",
            "UUID",
            "sql",
            &sources([caller("tenant.current_user_uuid")]),
        );
        assert!(
            matches!(
                semantic,
                Some(FunctionSemantic::CurrentUserAccessor { ref returns }) if returns == "uuid"
            ),
            "custom allowlisted key should be inferred as current-user accessor"
        );
    }

    #[test]
    fn analyze_body_rejects_non_literal_current_setting_argument() {
        let semantic = analyze_body("SELECT current_setting(app.current_user_id)", "UUID", "sql");
        assert!(
            semantic.is_none(),
            "non-literal current_setting arguments must not be inferred as current-user accessors"
        );
    }

    #[test]
    fn analyze_body_accepts_direct_accessor_with_keyword_substring_alias() {
        let semantic = analyze_body(
            "SELECT current_setting('app.current_user_id') AS from_id",
            "UUID",
            "sql",
        );
        assert!(
            matches!(
                semantic,
                Some(FunctionSemantic::CurrentUserAccessor { ref returns }) if returns == "uuid"
            ),
            "token-aware complexity scan should not reject direct accessors aliased as from_id"
        );
    }

    /// The declared type is recorded, not assumed: a text identity is at least as
    /// common as a UUID one.
    #[test]
    fn analyze_body_records_the_declared_return_type() {
        let semantic = analyze_body("SELECT current_setting('app.user_id', true)", "TEXT", "sql");

        assert!(
            matches!(
                semantic,
                Some(FunctionSemantic::CurrentUserAccessor { ref returns }) if returns == "text"
            ),
            "the accessor carries the type it was declared with, got: {semantic:?}"
        );
    }

    /// A declaration that names no single identity refuses the body, whether it names
    /// nothing, a row, a set, an array or a document.
    #[test]
    fn analyze_body_rejects_a_return_declaration_naming_no_single_identity() {
        let read = "SELECT current_setting('app.user_id', true)";
        let legacy_read = "SELECT current_setting('app.current_user_id')";
        let document = "SELECT current_setting('app.user_id', true)::jsonb";
        for (body, declaration, note) in [
            (
                read,
                "",
                "an undeclared return type is not a scalar identity",
            ),
            (read, "TABLE", "`RETURNS TABLE` is not one identity"),
            (
                read,
                "TABLE(id TEXT)",
                "`RETURNS TABLE(id TEXT)` is not one identity",
            ),
            (
                read,
                "SETOF TEXT",
                "`RETURNS SETOF TEXT` is a set, not one identity",
            ),
            (
                legacy_read,
                "SETOF UUID",
                "`RETURNS SETOF UUID` is a set, not one identity",
            ),
            (read, "TEXT[]", "`RETURNS TEXT[]` is not one identity"),
            (
                legacy_read,
                "UUID[]",
                "`RETURNS UUID[]` is an array, not one identity",
            ),
            (
                document,
                "JSON",
                "`RETURNS JSON` is a document, not an identity",
            ),
            (
                document,
                "JSONB",
                "`RETURNS JSONB` is a document, not an identity",
            ),
        ] {
            let semantic = analyze_body(body, declaration, "sql");

            assert!(semantic.is_none(), "{note}, got: {semantic:?}");
        }
    }

    #[test]
    fn current_user_accessor_default_return_type_deserializes_to_uuid() {
        let semantic: FunctionSemantic = serde_json::from_str(
            r#"{
  "kind": "current_user_accessor"
}"#,
        )
        .expect("semantic json should parse");

        assert!(matches!(
            semantic,
            FunctionSemantic::CurrentUserAccessor { ref returns } if returns == "uuid"
        ));
    }

    #[test]
    fn role_threshold_semantic_round_trips_with_all_fields() {
        let semantic = FunctionSemantic::RoleThreshold {
            user_param_index: 0,
            resource_param_index: 1,
            role_levels: BTreeMap::from([("viewer".to_string(), 1), ("editor".to_string(), 2)]),
            grant_table: "object_grants".to_string(),
            grant_grantee_col: ColumnName::from_stored("grantee_id"),
            grant_resource_col: ColumnName::from_stored("resource_id"),
            grant_role_col: ColumnName::from_stored("role_level"),
            team_membership: Some(TeamMembershipConfig {
                table: "team_memberships".to_string(),
                user_col: ColumnName::from_stored("user_id"),
                team_col: ColumnName::from_stored("team_id"),
            }),
            user_table: Some("users".to_string()),
            user_pk_col: Some(ColumnName::from_stored("id")),
            team_table: Some("teams".to_string()),
            team_pk_col: Some(ColumnName::from_stored("id")),
        };

        let json = serde_json::to_string(&semantic).expect("semantic should serialize");
        let parsed: FunctionSemantic =
            serde_json::from_str(&json).expect("semantic should deserialize");

        assert!(matches!(
            &parsed,
            FunctionSemantic::RoleThreshold {
                team_membership: Some(team_membership),
                user_table: Some(user_table),
                user_pk_col: Some(user_pk_col),
                team_table: Some(team_table),
                team_pk_col: Some(team_pk_col),
                ..
            } if team_membership.table == "team_memberships"
                && team_membership.user_col == "user_id"
                && team_membership.team_col == "team_id"
                && user_table == "users"
                && user_pk_col == "id"
                && team_table == "teams"
                && team_pk_col == "id"
        ));
    }

    #[test]
    fn role_threshold_team_membership_is_all_or_nothing() {
        let partial = r#"{
  "kind": "role_threshold",
  "user_param_index": 0,
  "resource_param_index": 1,
  "role_levels": {"viewer": 1},
  "grant_table": "object_grants",
  "grant_grantee_col": "grantee_id",
  "grant_resource_col": "resource_id",
  "grant_role_col": "role_level",
  "team_membership": {
    "table": "team_memberships",
    "user_col": "user_id"
  }
}"#;

        assert!(
            serde_json::from_str::<FunctionSemantic>(partial).is_err(),
            "a partial team membership configuration must be rejected"
        );

        let legacy = r#"{
  "kind": "role_threshold",
  "user_param_index": 0,
  "resource_param_index": 1,
  "role_levels": {"viewer": 1},
  "grant_table": "object_grants",
  "grant_grantee_col": "grantee_id",
  "grant_resource_col": "resource_id",
  "grant_role_col": "role_level",
  "team_membership_table": "team_memberships",
  "team_membership_user_col": "user_id",
  "team_membership_team_col": "team_id"
}"#;
        assert!(
            serde_json::from_str::<FunctionSemantic>(legacy).is_err(),
            "the three independent options must not be accepted"
        );
    }

    #[test]
    fn analyze_body_rejects_current_setting_accessor_body_when_language_is_not_sql() {
        let semantic = analyze_body(
            "SELECT current_setting('app.current_user_id')",
            "uuid",
            "plpgsql",
        );
        assert!(
            semantic.is_none(),
            "plpgsql body cannot be a direct SQL accessor regardless of its text"
        );
    }
}
