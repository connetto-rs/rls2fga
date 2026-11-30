pub(crate) mod canonical;
/// The spellings a catalog's deparse gives a policy clause.
pub(crate) mod deparsed;
/// SQL expression helpers used across classifier and generator code paths.
pub mod expr;
/// Heuristic analysis of SQL function bodies to infer their semantic role.
pub mod function_analyzer;
/// The casts a catalog answers around a policy's date, time and enum literals and the
/// literals it passes to functions.
pub(crate) mod implied_casts;
/// Identifier and table-name normalization helpers (schema-qualified names, quoted identifiers).
pub mod names;
/// Thin wrapper around `sql-traits` for schema parsing.
pub mod sql_parser;
