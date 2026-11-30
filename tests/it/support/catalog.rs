//! The schemas the suite reads, and the live catalog differential each one runs when
//! `RLS2FGA_LIVE_CATALOG` names PostgreSQL servers.
//!
//! The variable holds connection URLs separated by whitespace, each to a server of its
//! own, since a role is cluster-wide and every schema declares the same ones. Each URL
//! connects as the server's bootstrap superuser, whose attributes the source side
//! declares before reading the schema. A server checks one schema at a time, inside a
//! transaction it rolls back.

use std::collections::BTreeMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::{Condvar, LazyLock, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use diesel::{connection::SimpleConnection, Connection, PgConnection, RunQueryDsl};
use pg_diesel::{database::PgDieselDatabaseBuilder, PgDieselDatabase};
use rls2fga::generator::tuple_generator::TupleQuery;
use rls2fga::parser::sql_parser::{
    parse_schema, parse_schema_in_time_zone, AccessResolution, ParseOptions, ParserDB, SchemaError,
};
use rls2fga::translator::{Outputs, PlanningError, Translation, Translator};
use sqlparser::dialect::PostgreSqlDialect;

/// The environment variable naming the servers the differential runs on.
const SERVERS: &str = "RLS2FGA_LIVE_CATALOG";

/// How long a schema waits for a free server before its test fails.
const ACQUIRE_BOUND: Duration = Duration::from_mins(15);

pub(crate) struct CatalogCase {
    pub(crate) name: String,
    pub(crate) schema: String,
    pub(crate) translator: Translator,
    pub(crate) session_time_zone: Option<String>,
}

impl CatalogCase {
    pub(crate) fn source(&self) -> Result<ParserDB, SchemaError> {
        self.schema().map(|schema| schema.db)
    }

    /// The case's schema, parsed in its creation time zone where it names one.
    pub(crate) fn schema(&self) -> Result<Schema, SchemaError> {
        match &self.session_time_zone {
            Some(time_zone) => Schema::parse_in_time_zone(&self.schema, time_zone),
            None => Schema::parse(&self.schema),
        }
    }
}

/// A parsed schema kept with the text it was parsed from, so its translation can be
/// checked against the catalog PostgreSQL builds from the same text.
pub(crate) struct Schema {
    sql: String,
    time_zone: Option<String>,
    db: ParserDB,
}

impl Schema {
    /// Parse `sql` as written.
    pub(crate) fn parse(sql: &str) -> Result<Self, SchemaError> {
        Ok(Self {
            db: parse_schema(sql)?,
            sql: sql.to_owned(),
            time_zone: None,
        })
    }

    /// Parse `sql` as a session in `time_zone` creates it.
    pub(crate) fn parse_in_time_zone(sql: &str, time_zone: &str) -> Result<Self, SchemaError> {
        Ok(Self {
            db: parse_schema_in_time_zone(sql, time_zone)?,
            sql: sql.to_owned(),
            time_zone: Some(time_zone.to_owned()),
        })
    }

    /// Translate the schema, after checking `translator` reads it as it reads the catalog
    /// PostgreSQL builds from it.
    pub(crate) fn translate(&self, translator: &Translator) -> Result<Translation, PlanningError> {
        check_against_live_catalog(self, translator);
        translator.translate(&self.db)
    }
}

/// Parse `schema` in the context the test containers create it in, as their bootstrap
/// superuser in `time_zone`.
#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn parse_in_creation_context(
    schema: &str,
    time_zone: &str,
) -> Result<ParserDB, SchemaError> {
    parse_as_creator(schema, super::containers::PG_USER, time_zone)
}

/// Parse `schema` as `creator`, a bootstrap superuser, creates it in `time_zone`.
fn parse_as_creator(schema: &str, creator: &str, time_zone: &str) -> Result<ParserDB, SchemaError> {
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

diesel::define_sql_function! {
    fn set_config(
        setting: diesel::sql_types::Text,
        value: diesel::sql_types::Text,
        is_local: diesel::sql_types::Bool,
    ) -> diesel::sql_types::Text;
}

#[derive(Debug, thiserror::Error)]
pub(crate) enum ComparisonError {
    #[error("PostgreSQL refused the schema or catalog query")]
    Database(#[from] diesel::result::Error),
    #[error("ParserDB refused the schema")]
    Parse(#[from] SchemaError),
    #[error("pg_diesel could not load the catalog")]
    Catalog(#[from] pg_diesel::database::PgDatabaseBuildError),
    #[error("translation failed")]
    Planning(#[from] PlanningError),
    #[error("translation differences\n{0}")]
    Different(String),
}

/// Every difference between two translations of one schema, empty where they agree.
fn compare_outputs(source: &Outputs, live: &Outputs) -> Vec<String> {
    let mut differences = Vec::new();
    macro_rules! compare {
        ($name:expr, $source:expr, $live:expr) => {
            if $source != $live {
                differences.push(format!("{}\nDDL {:#?}\nlive {:#?}", $name, $source, $live));
            }
        };
    }
    compare!("model", source.model(), live.model());
    compare!(
        "JSON model",
        serde_json::to_value(source.json_model()).expect("serializable source model"),
        serde_json::to_value(live.json_model()).expect("serializable live model")
    );
    compare!("notes", source.notes(), live.notes());
    compare!("report", source.report(), live.report());
    compare!(
        "confidence",
        source.confidence_summary(),
        live.confidence_summary()
    );
    let source_translation = source.translation();
    let live_translation = live.translation();
    compare!(
        "relations",
        source_translation.relations(),
        live_translation.relations()
    );
    compare!(
        "actions",
        source_translation.action_relations(),
        live_translation.action_relations()
    );
    compare!(
        "row naming",
        source_translation.row_naming(),
        live_translation.row_naming()
    );
    compare!(
        "resulting rows",
        source_translation.resulting_rows(),
        live_translation.resulting_rows()
    );
    compare!(
        "acting privileges",
        source_translation.acting_privileges(),
        live_translation.acting_privileges()
    );
    compare!(
        "view paths",
        source_translation.view_paths(),
        live_translation.view_paths()
    );
    compare!(
        "request principals",
        source_translation.request_principals(),
        live_translation.request_principals()
    );
    compare!(
        "policy reads",
        source_translation.policy_reads(),
        live_translation.policy_reads()
    );
    compare!(
        "clock parameters",
        source_translation.clock_parameters(),
        live_translation.clock_parameters()
    );
    compare!(
        "tuple query count",
        source.tuple_queries().len(),
        live.tuple_queries().len()
    );
    for (source, live) in source.tuple_queries().iter().zip(live.tuple_queries()) {
        let TupleQuery {
            comment: source_comment,
            sql: source_sql,
            description: source_description,
            condition: source_condition,
            skipped: source_skipped,
            monetary_locale: source_locale,
        } = source;
        let TupleQuery {
            comment: live_comment,
            sql: live_sql,
            description: live_description,
            condition: live_condition,
            skipped: live_skipped,
            monetary_locale: live_locale,
        } = live;
        compare!("tuple comment", source_comment, live_comment);
        compare!("tuple SQL", source_sql, live_sql);
        compare!("tuple description", source_description, live_description);
        compare!("tuple condition", source_condition, live_condition);
        compare!("skipped tuples", source_skipped, live_skipped);
        compare!("monetary locale", source_locale, live_locale);
    }
    differences
}

/// `Ok` where `differences` is empty, else every difference in one error.
fn agreement(differences: &[String]) -> Result<(), ComparisonError> {
    if differences.is_empty() {
        Ok(())
    } else {
        Err(ComparisonError::Different(differences.join("\n")))
    }
}

fn load_catalog(
    connection: &mut PgConnection,
    catalog: &str,
) -> Result<PgDieselDatabase, ComparisonError> {
    let schemas = diesel::select(diesel::dsl::sql::<diesel::sql_types::Array<diesel::sql_types::Text>>(
        "ARRAY(SELECT nspname::text FROM pg_namespace WHERE nspname !~ '^pg_' AND nspname <> 'information_schema' ORDER BY nspname)",
    ))
    .get_result::<Vec<String>>(connection)?;
    Ok(PgDieselDatabaseBuilder::default()
        .connection(connection)
        .catalog(catalog)
        .schemas(schemas)
        .try_into()?)
}

/// Compare `source` with the translation `translator` gives the catalog of `catalog`.
#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn compare_catalog_outputs(
    connection: &mut PgConnection,
    catalog: &str,
    translator: &Translator,
    source: &Outputs,
) -> Result<(), ComparisonError> {
    let live = load_catalog(connection, catalog)?;
    let live = translator.translate(&live)?.outputs_accepting_gaps();
    agreement(&compare_outputs(source, &live))
}

/// Fail the calling test where `translator` reads `schema` differently from the catalog
/// PostgreSQL builds from it. Does nothing while no server is named, and checks each
/// schema and translator pair once per process.
fn check_against_live_catalog(schema: &Schema, translator: &Translator) {
    static OUTCOMES: Mutex<BTreeMap<u64, Result<(), String>>> = Mutex::new(BTreeMap::new());
    let Some(pool) = Pool::from_environment() else {
        return;
    };
    let mut hasher = DefaultHasher::new();
    (&schema.sql, &schema.time_zone, format!("{translator:?}")).hash(&mut hasher);
    let key = hasher.finish();
    let known = locked(&OUTCOMES).get(&key).cloned();
    let outcome = known.unwrap_or_else(|| {
        let outcome = pool
            .run(|server| server.compare(schema, translator))
            .map_err(|error| format!("live catalog differential\n{error:#?}"));
        locked(&OUTCOMES).insert(key, outcome.clone());
        outcome
    });
    if let Err(failure) = outcome {
        panic!("{failure}");
    }
}

/// `mutex` locked, whether or not a test panicked while holding it.
fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// One PostgreSQL server, connected as its bootstrap superuser.
struct Server {
    url: String,
    connection: PgConnection,
    creator: String,
    database: String,
}

impl Server {
    fn open(url: &str) -> Result<Self, String> {
        let mut connection = PgConnection::establish(url).map_err(|error| error.to_string())?;
        connection
            .batch_execute("SET statement_timeout = '30s'")
            .map_err(|error| error.to_string())?;
        let (creator, database, bootstrap) = diesel::select(diesel::dsl::sql::<(
            diesel::sql_types::Text,
            diesel::sql_types::Text,
            diesel::sql_types::Bool,
        )>(
            "current_user::text, current_database()::text, \
             EXISTS (SELECT 1 FROM pg_roles WHERE oid = 10 AND rolname = current_user)",
        ))
        .get_result::<(String, String, bool)>(&mut connection)
        .map_err(|error| error.to_string())?;
        if !bootstrap {
            return Err(format!(
                "{creator} is not the bootstrap superuser, so the source side cannot declare it"
            ));
        }
        Ok(Self {
            url: url.to_owned(),
            connection,
            creator,
            database,
        })
    }

    /// Create `schema` on the server and compare the two translations `translator` gives.
    fn compare(&mut self, schema: &Schema, translator: &Translator) -> Result<(), ComparisonError> {
        let time_zone = schema.time_zone.as_deref().unwrap_or("UTC");
        self.connection.batch_execute("BEGIN")?;
        diesel::select(set_config("TimeZone", time_zone, true))
            .get_result::<String>(&mut self.connection)?;
        self.connection.batch_execute(&schema.sql)?;
        let source = parse_as_creator(&schema.sql, &self.creator, time_zone)?;
        let live = load_catalog(&mut self.connection, &self.database)?;
        match (translator.translate(&source), translator.translate(&live)) {
            (Ok(source), Ok(live)) => agreement(&compare_outputs(
                &source.outputs_accepting_gaps(),
                &live.outputs_accepting_gaps(),
            )),
            (Err(source), Err(live)) if source == live => Ok(()),
            (source, live) => Err(ComparisonError::Different(format!(
                "planning\nDDL {source:#?}\nlive {live:#?}"
            ))),
        }
    }

    /// Roll back what the last schema created, reconnecting once where that fails.
    fn reset(mut self) -> Result<Self, String> {
        if self.connection.batch_execute("ROLLBACK").is_ok() {
            return Ok(self);
        }
        Self::open(&self.url)
    }
}

struct Servers {
    free: Vec<Server>,
    /// Servers still serving, free or leased.
    live: usize,
}

/// The servers `RLS2FGA_LIVE_CATALOG` names, each lent to one schema at a time.
struct Pool {
    servers: Mutex<Servers>,
    available: Condvar,
}

impl Pool {
    /// The pool, connected on first use, or `None` while the variable is unset.
    fn from_environment() -> Option<&'static Self> {
        static POOL: LazyLock<Option<Pool>> = LazyLock::new(|| match std::env::var(SERVERS) {
            Ok(urls) => Some(Pool::connect(&urls)),
            Err(std::env::VarError::NotPresent) => None,
            Err(std::env::VarError::NotUnicode(_)) => panic!("{SERVERS} is not Unicode"),
        });
        POOL.as_ref()
    }

    fn connect(urls: &str) -> Self {
        let free: Vec<Server> = urls
            .split_whitespace()
            .map(|url| {
                Server::open(url).unwrap_or_else(|error| panic!("{SERVERS} server {url}: {error}"))
            })
            .collect();
        assert!(!free.is_empty(), "{SERVERS} names no server");
        Self {
            servers: Mutex::new(Servers {
                live: free.len(),
                free,
            }),
            available: Condvar::new(),
        }
    }

    /// Run `work` on a free server, rolling back what it created afterwards.
    fn run<T>(&self, work: impl FnOnce(&mut Server) -> T) -> T {
        let mut lease = self.acquire();
        let result = work(lease.server.as_mut().expect("a lease holds its server"));
        lease.finish();
        result
    }

    fn acquire(&self) -> Lease<'_> {
        let deadline = Instant::now() + ACQUIRE_BOUND;
        let mut servers = locked(&self.servers);
        loop {
            if let Some(server) = servers.free.pop() {
                return Lease {
                    pool: self,
                    server: Some(server),
                };
            }
            assert!(
                servers.live > 0,
                "every {SERVERS} server was retired after its connection broke"
            );
            let remaining = deadline.saturating_duration_since(Instant::now());
            assert!(
                !remaining.is_zero(),
                "no {SERVERS} server came free within {ACQUIRE_BOUND:?}"
            );
            servers = self
                .available
                .wait_timeout(servers, remaining)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    /// Return a reset server to the pool, or retire it where it could not be reset.
    fn give_back(&self, reset: Result<Server, String>) -> Result<(), String> {
        let mut servers = locked(&self.servers);
        let outcome = match reset {
            Ok(server) => {
                servers.free.push(server);
                Ok(())
            }
            Err(error) => {
                servers.live = servers.live.saturating_sub(1);
                Err(error)
            }
        };
        drop(servers);
        self.available.notify_all();
        outcome
    }
}

/// A server lent to one schema, returned to its pool when the lease ends.
struct Lease<'pool> {
    pool: &'pool Pool,
    server: Option<Server>,
}

impl Lease<'_> {
    /// End a lease whose work finished, failing the test where the server cannot be reset.
    fn finish(mut self) {
        let server = self.server.take().expect("a lease holds its server");
        self.pool
            .give_back(server.reset())
            .unwrap_or_else(|error| panic!("{SERVERS} server retired: {error}"));
    }
}

impl Drop for Lease<'_> {
    /// End a lease whose work panicked. The panic already fails the test, so a server that
    /// cannot be reset is only retired.
    fn drop(&mut self) {
        if let Some(server) = self.server.take() {
            if let Err(error) = self.pool.give_back(server.reset()) {
                eprintln!("{SERVERS} server retired: {error}");
            }
        }
    }
}
