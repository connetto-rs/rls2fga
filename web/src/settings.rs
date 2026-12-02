//! The translator settings the sidebar edits, and the translator they build.

use core::fmt::Write;

use anyhow::{Context, Result};
use rls2fga::generator::well_known::{
    WellKnownTypes, NOBODY_TYPE, PG_ROLE_TYPE, REQUEST_GATE_TYPE, REQUEST_TIME_PARAMETER,
    TEAM_TYPE, USER_TYPE,
};
use rls2fga::parser::sql_parser::{parse_schema_in_time_zone, Deployment};
use rls2fga::translator::{Translation, Translator, TranslatorBuilder};
use rls2fga::types::ConfidenceLevel;

/// Requests log in as `app_login`, act as `app_user`, and carry the caller as a `uuid`,
/// which the examples cast it to.
pub const DEPLOYMENT: &str = r#"{
  "login_role": "app_login",
  "acting_roles": ["app_user"],
  "settings": [
    {"name": "app.current_user_id", "value": {"caller": "uuid"}}
  ]
}"#;

/// The `TimeZone` a pasted schema is read as created in, so a `timestamptz` literal
/// written without an offset names one instant.
pub const SESSION_TIME_ZONE: &str = "UTC";

/// What the role-threshold example's `get_owner_role` means, which no schema can say.
pub const REGISTRY: &str = r#"{
  "get_owner_role": {
    "kind": "role_threshold",
    "user_param_index": 0,
    "resource_param_index": 1,
    "role_levels": {"viewer": 2, "editor": 3, "admin": 4},
    "grant_table": "owner_grants",
    "grant_grantee_col": "grantee_owner_id",
    "grant_resource_col": "granted_owner_id",
    "grant_role_col": "role_id",
    "team_membership": {"table": "team_members", "user_col": "user_id", "team_col": "team_id"}
  }
}"#;

/// Sidebar label and default of each name [`WellKnownTypes::new`] takes, in its
/// argument order.
pub const TYPE_NAMES: [(&str, &str); 5] = [
    ("Database user", USER_TYPE),
    ("Team", TEAM_TYPE),
    ("PostgreSQL role", PG_ROLE_TYPE),
    ("Request gate", REQUEST_GATE_TYPE),
    ("Nobody", NOBODY_TYPE),
];

/// Everything the translator is told besides the schema, as the sidebar holds it.
#[derive(Debug, Clone, PartialEq)]
pub struct Settings {
    pub min_confidence: ConfidenceLevel,
    /// JSON deployment, in the format `sql-traits` reads.
    pub deployment: String,
    /// JSON function registry, blank for none.
    pub registry: String,
    pub request_time_parameter: String,
    /// In [`TYPE_NAMES`] order.
    pub type_names: [String; 5],
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            min_confidence: ConfidenceLevel::B,
            deployment: DEPLOYMENT.to_owned(),
            registry: REGISTRY.to_owned(),
            request_time_parameter: REQUEST_TIME_PARAMETER.to_owned(),
            type_names: TYPE_NAMES.map(|(_, name)| name.to_owned()),
        }
    }
}

impl Settings {
    /// Translates `sql`, read after the roles the deployment runs as, under these
    /// settings.
    ///
    /// # Errors
    ///
    /// Returns an error naming the first setting that does not parse, or saying why the
    /// schema does not parse or plan.
    pub fn translate(&self, sql: &str) -> Result<Translation> {
        let deployment = self.deployment()?;
        let schema = format!("{}{sql}", role_statements(&deployment));
        let translator = self.translator(deployment)?;
        let database = parse_schema_in_time_zone(&schema, SESSION_TIME_ZONE)
            .context("parsing the SQL schema")?;
        translator
            .translate(&database)
            .context("planning the authorization model")
    }

    /// The deployment these settings describe.
    ///
    /// # Errors
    ///
    /// Returns an error naming the deployment setting when it does not parse.
    pub fn deployment(&self) -> Result<Deployment> {
        serde_json::from_str(&self.deployment).context("reading the deployment setting")
    }

    /// The translator these settings describe, for `deployment`.
    ///
    /// # Errors
    ///
    /// Returns an error naming the first other setting that does not parse.
    pub fn translator(&self, deployment: Deployment) -> Result<Translator> {
        let [user, team, pg_role, request_gate, nobody] = &self.type_names;
        let type_names = WellKnownTypes::new(
            user.as_str(),
            team.as_str(),
            pg_role.as_str(),
            request_gate.as_str(),
            nobody.as_str(),
        )
        .context("reading the reserved type names setting")?;
        let mut builder = TranslatorBuilder::new(deployment)
            .with_min_confidence(self.min_confidence)
            .with_well_known_types(type_names)
            .with_request_time_parameter(self.request_time_parameter.as_str())
            .context("reading the request time parameter setting")?;
        if !self.registry.trim().is_empty() {
            builder = builder
                .with_registry_json(&self.registry)
                .context("reading the function registry setting")?;
        }
        Ok(builder.build())
    }
}

/// The statements creating the roles `deployment` runs as, so it resolves against any
/// pasted schema.
pub fn role_statements(deployment: &Deployment) -> String {
    let login = quoted(deployment.login_role());
    let mut statements = format!("CREATE ROLE {login} LOGIN NOINHERIT;\n");
    for acting in deployment
        .acting_roles()
        .filter(|acting| *acting != deployment.login_role())
    {
        let acting = quoted(acting);
        writeln!(
            statements,
            "CREATE ROLE {acting} NOLOGIN;\nGRANT {acting} TO {login} WITH INHERIT FALSE, SET TRUE;"
        )
        .expect("writing to a String");
    }
    statements
}

/// `name` as a quoted identifier, which keeps its case.
fn quoted(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}

#[cfg(test)]
mod tests {
    use rls2fga::generator::well_known::USER_TYPE;

    use super::super::examples::EXAMPLES;
    use super::Settings;

    /// Translates `sql` under `settings` and returns the notes that say the model and
    /// the database disagree.
    fn diverging(settings: &Settings, sql: &str) -> Vec<String> {
        settings
            .translate(sql)
            .expect("the example translates")
            .notes()
            .iter()
            .filter(|note| note.severity().diverges_from_database())
            .map(|note| format!("{}: {}", note.subject(), note.message()))
            .collect()
    }

    #[test]
    fn the_default_settings_translate_every_example_faithfully() {
        let settings = Settings::default();
        for example in EXAMPLES {
            assert_eq!(
                diverging(&settings, example.sql),
                Vec::<String>::new(),
                "{}",
                example.label
            );
        }
    }

    #[test]
    fn a_caller_sent_as_text_makes_the_composite_example_diverge() {
        let settings = Settings {
            deployment: Settings::default().deployment.replace("uuid", "text"),
            ..Settings::default()
        };
        assert_ne!(diverging(&settings, EXAMPLES[0].sql), Vec::<String>::new());
    }

    #[test]
    fn roles_the_deployment_names_are_created_before_the_schema() {
        let settings = Settings {
            deployment: Settings::default()
                .deployment
                .replace("app_login", r#"Web \"Login\""#)
                .replace("app_user", "web_user"),
            ..Settings::default()
        };
        let sql = EXAMPLES[0].sql.replace("app_user", "web_user");
        assert_eq!(diverging(&settings, &sql), Vec::<String>::new());
    }

    #[test]
    fn a_blank_registry_declares_nothing() {
        let settings = Settings {
            registry: " \n".to_owned(),
            ..Settings::default()
        };
        assert!(settings.translate(EXAMPLES[0].sql).is_ok());
    }

    #[test]
    fn each_malformed_setting_is_named_in_the_error() {
        let defaults = Settings::default();
        let mut duplicated = defaults.type_names.clone();
        duplicated[1] = USER_TYPE.to_owned();
        let cases = [
            (
                "deployment",
                Settings {
                    deployment: r#"{"login_role": "app_login", "acting_roles": []}"#.to_owned(),
                    ..defaults.clone()
                },
            ),
            (
                "function registry",
                Settings {
                    registry: "{not json".to_owned(),
                    ..defaults.clone()
                },
            ),
            (
                "request time parameter",
                Settings {
                    request_time_parameter: "two words".to_owned(),
                    ..defaults.clone()
                },
            ),
            (
                "reserved type names",
                Settings {
                    type_names: duplicated,
                    ..defaults
                },
            ),
        ];
        for (name, settings) in cases {
            let error = format!("{:#}", settings.translate(EXAMPLES[0].sql).expect_err(name));
            assert!(error.contains(name), "{name}: {error}");
        }
    }
}
