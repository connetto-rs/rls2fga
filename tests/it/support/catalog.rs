use rls2fga::parser::sql_parser::{parse_schema, parse_schema_in_time_zone, ParserDB, SchemaError};
use rls2fga::translator::Translator;

pub(crate) struct CatalogCase {
    pub(crate) name: String,
    pub(crate) schema: String,
    pub(crate) translator: Translator,
    pub(crate) session_time_zone: Option<String>,
}

impl CatalogCase {
    pub(crate) fn source(&self) -> Result<ParserDB, SchemaError> {
        match &self.session_time_zone {
            Some(time_zone) => parse_schema_in_time_zone(&self.schema, time_zone),
            None => parse_schema(&self.schema),
        }
    }

    #[cfg(all(not(target_os = "windows"), feature = "client"))]
    pub(crate) fn source_in_context(&self, time_zone: &str) -> Result<ParserDB, SchemaError> {
        parse_in_creation_context(&self.schema, time_zone)
    }
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn parse_in_creation_context(
    schema: &str,
    time_zone: &str,
) -> Result<ParserDB, SchemaError> {
    use rls2fga::parser::sql_parser::{AccessResolution, ParseOptions};
    use sqlparser::dialect::PostgreSqlDialect;
    let creator = super::containers::PG_USER;
    let schema = format!(
        "CREATE ROLE \"{creator}\" SUPERUSER CREATEDB CREATEROLE INHERIT LOGIN \
         REPLICATION BYPASSRLS;\n{schema}"
    );

    Ok(ParseOptions::default()
        .with_access_resolution(AccessResolution::OpenWorld)
        .with_session_role(creator)
        .with_session_time_zone(time_zone)?
        .parse::<PostgreSqlDialect>(&schema)?)
}
