//! What one `PostgreSQL` request contributes to every `OpenFGA` check answering it, and the
//! checks deciding one row of a statement it runs.
//!
//! [`Translation::request`](crate::translator::Translation::request) turns the role a session
//! acts as and the text of every setting it sets into the subject, contextual tuples and
//! context each check carries. [`Translation::judgement`](crate::translator::Translation::judgement)
//! names the checks deciding one statement on one row, and
//! [`RowChecks::verdict`](crate::request::RowChecks::verdict) folds their answers into the
//! [`Verdict`](crate::request::Verdict) `PostgreSQL` reaches on that row.
//!
//! ```
//! use rls2fga::parser::names::stored_identifier;
//! use rls2fga::parser::sql_parser::{parse_schema, Deployment};
//! use rls2fga::translator::TranslatorBuilder;
//! use rls2fga::types::{ActionStatement, ColumnCommand, ColumnName, TableId};
//! use sql_values::postgres::{InputContext, PgTimeZone, PgTimestampTz};
//!
//! let db = parse_schema(
//!     "CREATE ROLE authenticator LOGIN;
//!      CREATE ROLE web_user;
//!      CREATE TABLE docs(id UUID PRIMARY KEY, public BOOLEAN NOT NULL);
//!      GRANT SELECT ON docs TO web_user;
//!      ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
//!      CREATE POLICY docs_sel ON docs FOR SELECT USING (public);",
//! )
//! .unwrap();
//! let deployment = Deployment::new("authenticator", ["web_user"], []).unwrap();
//! let translation = TranslatorBuilder::new(deployment).build().translate(&db).unwrap();
//! let at = PgTimestampTz::parse("2026-03-29 12:00+02", InputContext::new()).unwrap();
//! let zone = PgTimeZone::parse("UTC").unwrap();
//! let session = rlsish::Request {
//!     role: "web_user".to_owned(),
//!     settings: Default::default(),
//! };
//! let request = translation
//!     .request(&session, &Default::default(), at, &zone)
//!     .unwrap();
//! assert_eq!(request.contextual.len(), 1, "the acting role alone");
//!
//! // `SELECT "public" FROM Docs`, its names folded as `PostgreSQL` stores them.
//! let docs = TableId::from_stored(None, stored_identifier("Docs", false).into_owned());
//! let read = ColumnName::from_stored(stored_identifier("public", true));
//! let columns = [(ColumnCommand::Select, vec![read])].into();
//! let judgement = translation
//!     .judgement(&docs, ActionStatement::Select, &columns)
//!     .unwrap();
//! assert!(judgement.privileged("web_user").unwrap());
//! let row = serde_json::json!({"id": "6f1c1d1e-0000-4000-8000-000000000001", "public": true});
//! let checks = judgement
//!     .checks(Some(&rls2fga::json_row::JsonRow(&row)), None)
//!     .unwrap();
//! assert_eq!(checks.checks()[0].object, "docs:6f1c1d1e-0000-4000-8000-000000000001");
//! ```

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;

use alloc::borrow::{Cow, ToOwned};
use alloc::collections::BTreeMap;
use core::ops::Range;

use serde_json::{Map, Value};

use crate::classifier::function_registry::DeclaredSource;
use crate::clock::ClockContextError;
use crate::parser::sql_parser::{SetPacking, SettingValue};
use crate::translator::Translation;
use crate::types::identity::{encode_identity, encode_part};
use crate::types::{
    ActionAnswer, ActionStatement, ColumnCommand, ColumnName, Record, RecordError, RelationName,
    RequestNormalization, RolePrivilege, RowNaming, RowValues, RowVersion, TableId,
    TranslationNote, TypeName,
};

// `encode_part` renders only hex digits after the escape marker and never the marker in a
// verbatim value, so no record names this subject.
const CALLER_LESS_ID: &str = "~nobody";

/// Everything one `PostgreSQL` request contributes to every `OpenFGA` check it makes.
///
/// A check about a [`RowCheck`] names [`user`](Self::user), carries
/// [`contextual`](Self::contextual) beside the check's own records, and carries
/// [`context`](Self::context) as its context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Request {
    /// The subject every check names, the caller encoded as the tuple queries encode it,
    /// or a subject no record names where the request carries no caller.
    pub user: String,
    /// The tuple stating the role the request acts as, and one per principal it sets.
    pub contextual: Vec<Record>,
    /// The `settings` map, every set and set of rows as a list, and the clock
    /// parameters.
    pub context: Map<String, Value>,
}

/// One value a request sets that a policy reads through a function the database
/// computes, which the caller asks that database for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Normalization {
    /// The `settings` key the result travels under, and its key in the map
    /// [`Translation::request`] takes.
    pub parameter: String,
    /// The function the policy applies.
    pub function: RequestNormalization,
    /// The text the function applies to.
    pub text: String,
}

/// Why a request cannot be built.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum RequestError {
    /// `PostgreSQL` raises reading the setting as the set it is declared as.
    #[error("{setting} is not {expected}")]
    Malformed {
        /// The setting, as the deployment names it.
        setting: String,
        /// What the deployment declares it holds.
        expected: &'static str,
    },
    /// A [`Normalization`] the request needs has no value.
    #[error("no value for the normalized parameter {parameter}")]
    MissingNormalization {
        /// The parameter lacking its value.
        parameter: String,
    },
    /// A clock parameter has no value at the request's instant.
    #[error(transparent)]
    Clock(#[from] ClockContextError),
}

/// What a row's checks answer, split the way `PostgreSQL` acts on the row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    /// Every judgement holds, so the statement reads or changes the row.
    Changed,
    /// A judgement about the stored row fails, so the statement leaves the row alone, as a
    /// `USING` clause filters it.
    Skipped,
    /// The stored row passes but a judgement about the row the statement produces, or a
    /// column relation, fails, so `PostgreSQL` aborts the whole statement.
    Aborted,
}

/// Why a statement or a row cannot be judged.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum JudgementError {
    /// No table or view of the translation is named so.
    #[error("the translation has no row naming for {0}")]
    NoRowNaming(String),
    /// The translation answers nothing for the statement on the table.
    #[error("the translation has no {action:?} answer for {table}")]
    NoAnswer {
        /// The table.
        table: String,
        /// The statement.
        action: ActionStatement,
    },
    /// The translation reports no privileges of the role on the table.
    #[error("the translation reports no privileges of acting role {0} on the table")]
    NoPrivileges(String),
    /// A judgement reads the stored row, and none was given.
    #[error("the statement reaches no stored row")]
    NoStoredRow,
    /// A judgement reads the row the statement produces, and none was given.
    #[error("the statement produces no resulting row")]
    NoResultingRow,
    /// A judgement reads the produced row on a type the translation gives no way to name.
    #[error("the translation names no resulting row of type {0}")]
    NoResultingNaming(TypeName),
    /// The row names no object.
    #[error("the row has no OpenFGA object name")]
    Unnamed,
    /// The row does not render its object or its records.
    #[error(transparent)]
    Record(#[from] RecordError),
    /// An answer nested where this judgement does not read it.
    #[error("unsupported answer {0}")]
    Unsupported(String),
    /// [`RowChecks::verdict`] was given another number of answers than it has checks.
    #[error("{expected} checks, {given} answers")]
    AnswerCount {
        /// The number of checks.
        expected: usize,
        /// The number of answers.
        given: usize,
    },
}

/// The checks deciding one statement on the rows of one table, in the order and
/// combination `PostgreSQL` applies them.
#[derive(Debug, Clone, Copy)]
pub struct Judgement<'t> {
    translation: &'t Translation,
    naming: &'t RowNaming,
    privileges: &'t TypeName,
    action: ActionStatement,
    answer: &'t ActionAnswer,
    columns: &'t BTreeMap<ColumnCommand, Vec<ColumnName>>,
}

/// One check about a row, asked as a [`Request`]'s user with the request's contextual
/// tuples and [`contextual`](Self::contextual) together.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowCheck {
    /// The object asked about.
    pub object: String,
    /// The relation asked.
    pub relation: RelationName,
    /// The facts of the row the statement produces, which no store holds.
    pub contextual: Vec<Record>,
}

/// Every check deciding one row, which [`RowChecks::verdict`] folds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RowChecks {
    checks: Vec<RowCheck>,
    paths: Vec<PathChecks>,
}

/// The checks of one path of an answer, as ranges into [`RowChecks::checks`].
#[derive(Debug, Clone, PartialEq, Eq)]
struct PathChecks {
    rows: RowsChecks,
    columns: Range<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum RowsChecks {
    Unrestricted,
    Denied,
    Judged {
        stored: Range<usize>,
        produced: Range<usize>,
    },
}

impl Translation {
    /// The normalizations the request setting `settings` needs, each to be computed by
    /// the database the policies run in and passed to [`Translation::request`].
    ///
    /// `settings` holds the text of every setting the request sets, keyed by its name.
    #[must_use]
    pub fn request_normalizations(
        &self,
        settings: &BTreeMap<String, String>,
    ) -> Vec<Normalization> {
        let reader = SettingsReader::new(settings);
        let mut normalizations = Vec::new();
        for note in self.notes() {
            let TranslationNote::CallerSuppliesConditionParameter {
                parameter,
                normalization: Some(function),
                ..
            } = note
            else {
                continue;
            };
            if normalizations
                .iter()
                .any(|known: &Normalization| known.parameter == *parameter)
            {
                continue;
            }
            let Some(source) = self.declared_sources().iter().find(|source| {
                self.declared_sources()
                    .normalized(source, *function)
                    .is_some_and(|normalized| normalized.request_parameter() == parameter)
            }) else {
                continue;
            };
            if let Some(text) = reader.text(source) {
                normalizations.push(Normalization {
                    parameter: parameter.clone(),
                    function: *function,
                    text: text.into_owned(),
                });
            }
        }
        normalizations
    }

    /// The request a session acting as `request.role` makes at `at`, its `TimeZone` being
    /// `zone`.
    ///
    /// `request.settings` holds the text of every setting the request sets, keyed by its
    /// name, compared without case, a setting it leaves unset absent. An absent setting reads
    /// as `PostgreSQL` reads it, unset whatever the deployment declares. A setting set to `''`
    /// is sent as `''`, which a read through `NULLIF` takes for unset and a bare read
    /// compares, and a set holding `''` holds no element. `normalized` holds the
    /// value of every [`Translation::request_normalizations`] entry, keyed by its
    /// parameter. For a deployment, `zone` is the one
    /// `sql_traits::ResolvedDeployment::time_zone` names for `request.role`.
    ///
    /// # Errors
    ///
    /// [`RequestError`] where a set does not parse, a normalization is missing or a clock
    /// parameter has no value at `at`.
    pub fn request(
        &self,
        request: &rlsish::Request,
        normalized: &BTreeMap<String, String>,
        at: sql_values::postgres::PgTimestampTz,
        zone: &sql_values::postgres::PgTimeZone,
    ) -> Result<Request, RequestError> {
        let rlsish::Request { role, settings } = request;
        let reader = SettingsReader::new(settings);
        let mut caller = None;
        let mut carried = Map::new();
        let mut context = self.clock_context(at, zone)?;
        for source in self.declared_sources().iter() {
            let parameter = source.request_parameter().to_owned();
            match source.value() {
                SettingValue::Set { packing, .. } => {
                    let elements = match reader.node(source) {
                        None => Vec::new(),
                        Some(node) => {
                            set_elements(node, packing).ok_or_else(|| RequestError::Malformed {
                                setting: source.setting_key().to_owned(),
                                expected: "the set the deployment declares",
                            })?
                        }
                    };
                    context.insert(parameter, Value::Array(elements));
                }
                SettingValue::RowSet { fields } => {
                    let names: Vec<&str> = fields.iter().map(|field| field.name.as_str()).collect();
                    let rows = match reader.node(source) {
                        None => Vec::new(),
                        Some(node) => {
                            row_keys(node, &names, &[]).ok_or_else(|| RequestError::Malformed {
                                setting: source.setting_key().to_owned(),
                                expected: "a JSON array of objects",
                            })?
                        }
                    };
                    context.insert(parameter, Value::Array(rows));
                }
                SettingValue::Caller(_)
                | SettingValue::Principal { .. }
                | SettingValue::Scalar(_) => {
                    let Some(text) = reader.text(source) else {
                        continue;
                    };
                    if matches!(source.value(), SettingValue::Caller(_)) {
                        caller = Some(encode_part(&text).into_owned());
                    }
                    if source.travels_in_settings() {
                        carried.insert(parameter, Value::String(text.into_owned()));
                    }
                }
            }
        }
        // A helper reading some fields of a set of rows, or its rows holding a label in a
        // field, compares them under a parameter of its own.
        for note in self.notes() {
            let TranslationNote::CallerSuppliesConditionParameter {
                parameter,
                setting_key: Some(key),
                row_fields,
                row_labels,
                ..
            } = note
            else {
                continue;
            };
            if row_fields.is_empty() || context.contains_key(parameter) {
                continue;
            }
            let Some(source) = self.declared_sources().iter().find(|source| {
                source.setting_key() == key
                    && source.path().is_empty()
                    && matches!(source.value(), SettingValue::RowSet { .. })
            }) else {
                continue;
            };
            let names: Vec<&str> = row_fields.iter().map(String::as_str).collect();
            let rows = match reader.node(source) {
                None => Vec::new(),
                Some(node) => {
                    row_keys(node, &names, row_labels).ok_or_else(|| RequestError::Malformed {
                        setting: source.setting_key().to_owned(),
                        expected: "a JSON array of objects",
                    })?
                }
            };
            context.insert(parameter.clone(), Value::Array(rows));
        }
        for normalization in self.request_normalizations(settings) {
            let value = normalized.get(&normalization.parameter).ok_or_else(|| {
                RequestError::MissingNormalization {
                    parameter: normalization.parameter.clone(),
                }
            })?;
            carried.insert(normalization.parameter, Value::String(value.clone()));
        }
        let well_known = self.well_known();
        let user = format!(
            "{}:{}",
            well_known.user,
            caller.as_deref().unwrap_or(CALLER_LESS_ID)
        );
        let mut contextual = Vec::from([Record {
            object: format!("{}:{}", well_known.pg_role, encode_part(role)),
            relation: RolePrivilege::Usage.relation_name(),
            subject: user.clone(),
            context: None,
        }]);
        for principal in self.request_principals() {
            if let Some(Value::String(identity)) = carried.get(&principal.request_parameter) {
                contextual.push(Record {
                    object: principal.object(identity),
                    relation: principal.relation.clone(),
                    subject: user.clone(),
                    context: None,
                });
            }
        }
        context.insert(
            crate::generator::well_known::SETTINGS_PARAMETER.to_owned(),
            Value::Object(carried),
        );
        Ok(Request {
            user,
            contextual,
            context,
        })
    }

    /// The checks deciding `action` on the rows of `table`, a table or a view running
    /// with its owner's rights as [`Translation::row_naming`] or
    /// [`Translation::view_paths`] names it, where the statement touches `columns` under
    /// each column command, a command `columns` omits touching none.
    ///
    /// # Errors
    ///
    /// [`JudgementError::NoRowNaming`] where the translation names no rows of `table`, and
    /// [`JudgementError::NoAnswer`] where it answers nothing for `action` on them.
    pub fn judgement<'t>(
        &'t self,
        table: &TableId,
        action: ActionStatement,
        columns: &'t BTreeMap<ColumnCommand, Vec<ColumnName>>,
    ) -> Result<Judgement<'t>, JudgementError> {
        let namings = self.row_naming();
        let unnamed = || JudgementError::NoRowNaming(table.to_string());
        let (naming, privileges) =
            if let Some(naming) = namings.iter().find(|naming| naming.table == *table) {
                (naming, &naming.type_name)
            } else {
                // A view running with its owner's rights reaches the rows of the table it
                // writes, answered by that table's answers, while its privileges are checked
                // on the view.
                let path = self
                    .view_paths()
                    .iter()
                    .find(|path| path.view == *table)
                    .ok_or_else(unnamed)?;
                let naming = namings
                    .iter()
                    .find(|naming| naming.table == path.table)
                    .ok_or_else(unnamed)?;
                (naming, &path.type_name)
            };
        let answer = &self
            .action_relations()
            .iter()
            .find(|entry| entry.type_name == naming.type_name && entry.statement == action)
            .ok_or_else(|| JudgementError::NoAnswer {
                table: table.to_string(),
                action,
            })?
            .answer;
        Ok(Judgement {
            translation: self,
            naming,
            privileges,
            action,
            answer,
            columns,
        })
    }
}

impl<'t> Judgement<'t> {
    /// The same statement on the same rows, decided by `answer` in place of the
    /// translation's own, for a checker that substitutes its own reading of the statement.
    #[must_use]
    pub fn answered_by(self, answer: &'t ActionAnswer) -> Self {
        Self { answer, ..self }
    }

    /// Whether `role` holds every privilege the statement needs where it touches its
    /// columns, as `PostgreSQL` checks before any row. A statement it does not hold fails
    /// whatever its rows.
    ///
    /// # Errors
    ///
    /// [`JudgementError::NoPrivileges`] where the translation reports none of `role` on
    /// the table.
    pub fn privileged(&self, role: &str) -> Result<bool, JudgementError> {
        self.translation
            .acting_privileges()
            .iter()
            .find(|held| &held.type_name == self.privileges && held.role == role)
            .map(|held| held.permits(self.action, self.columns))
            .ok_or_else(|| JudgementError::NoPrivileges(role.to_owned()))
    }

    /// The type and relation a `ListObjects` call enumerates exactly the rows the
    /// statement reaches on, where one relation about the stored row decides them.
    pub fn listed(&self) -> Option<(&'t TypeName, &'t RelationName)> {
        match self.answer {
            ActionAnswer::Judged(judgements) => match judgements.as_slice() {
                [only] if only.version == RowVersion::Existing => {
                    Some((&only.type_name, &only.relation))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The checks deciding the row `existing` is, before the statement, and `resulting`
    /// becomes, as `to_jsonb` prints them through [`JsonRow`](crate::json_row::JsonRow).
    ///
    /// # Errors
    ///
    /// [`JudgementError`] where a judgement reads a row not given, or a row does not
    /// render the object or records a check names.
    pub fn checks<R: RowValues + ?Sized>(
        &self,
        existing: Option<&R>,
        resulting: Option<&R>,
    ) -> Result<RowChecks, JudgementError> {
        let mut checks = RowChecks {
            checks: Vec::new(),
            paths: Vec::new(),
        };
        let paths = match self.answer {
            ActionAnswer::AnyOf(paths) => paths.as_slice(),
            answer => core::slice::from_ref(answer),
        };
        for path in paths {
            let (rows, columns) = match path {
                ActionAnswer::ByColumn(by_column) => (&*by_column.rows, Some(by_column)),
                rows => (rows, None),
            };
            let rows = self.rows(rows, existing, resulting, &mut checks.checks)?;
            let start = checks.checks.len();
            if let Some(columns) = columns {
                for command in &columns.commands {
                    let touched = self
                        .columns
                        .get(&command.command)
                        .map_or(&[][..], Vec::as_slice);
                    for column in touched {
                        checks.checks.push(RowCheck {
                            object: columns.gate.clone(),
                            relation: command.relation(column).clone(),
                            contextual: Vec::new(),
                        });
                    }
                }
            }
            checks.paths.push(PathChecks {
                rows,
                columns: start..checks.checks.len(),
            });
        }
        Ok(checks)
    }

    /// The checks of one path's rows, the stored row's first.
    fn rows<R: RowValues + ?Sized>(
        &self,
        answer: &ActionAnswer,
        existing: Option<&R>,
        resulting: Option<&R>,
        checks: &mut Vec<RowCheck>,
    ) -> Result<RowsChecks, JudgementError> {
        let judgements = match answer {
            ActionAnswer::Unrestricted => return Ok(RowsChecks::Unrestricted),
            ActionAnswer::Denied => return Ok(RowsChecks::Denied),
            ActionAnswer::Judged(judgements) => judgements,
            other => return Err(JudgementError::Unsupported(format!("{other:?}"))),
        };
        let stored_start = checks.len();
        for judgement in judgements
            .iter()
            .filter(|judgement| judgement.version == RowVersion::Existing)
        {
            let row = existing.ok_or(JudgementError::NoStoredRow)?;
            // A path through a view asks about the table's rows on a type of its own,
            // under the table's key.
            let object = self
                .naming
                .render_as(&judgement.type_name, row)?
                .ok_or(JudgementError::Unnamed)?;
            checks.push(RowCheck {
                object,
                relation: judgement.relation.clone(),
                contextual: Vec::new(),
            });
        }
        let produced_start = checks.len();
        for judgement in judgements
            .iter()
            .filter(|judgement| judgement.version == RowVersion::Resulting)
        {
            let row = resulting.ok_or(JudgementError::NoResultingRow)?;
            let naming = self
                .translation
                .resulting_rows()
                .iter()
                .find(|naming| naming.type_name == judgement.type_name)
                .ok_or_else(|| JudgementError::NoResultingNaming(judgement.type_name.clone()))?;
            checks.push(RowCheck {
                object: naming.object(row)?.ok_or(JudgementError::Unnamed)?,
                relation: judgement.relation.clone(),
                contextual: naming.records(row)?,
            });
        }
        Ok(RowsChecks::Judged {
            stored: stored_start..produced_start,
            produced: produced_start..checks.len(),
        })
    }
}

impl RowChecks {
    /// Every check, each answered once in this order.
    #[must_use]
    pub fn checks(&self) -> &[RowCheck] {
        &self.checks
    }

    /// What the row's `answers`, one per check in [`RowChecks::checks`]' order, make of
    /// it.
    ///
    /// An answer with several paths changes the row where any path does, and otherwise
    /// leaves it alone where any path only filters it.
    ///
    /// # Errors
    ///
    /// [`JudgementError::AnswerCount`] where `answers` and the checks differ in number.
    pub fn verdict(&self, answers: &[bool]) -> Result<Verdict, JudgementError> {
        if answers.len() != self.checks.len() {
            return Err(JudgementError::AnswerCount {
                expected: self.checks.len(),
                given: answers.len(),
            });
        }
        let all = |range: &Range<usize>| {
            answers
                .get(range.clone())
                .is_some_and(|answers| answers.iter().all(|granted| *granted))
        };
        let mut verdict = Verdict::Aborted;
        for path in &self.paths {
            let rows = match &path.rows {
                RowsChecks::Denied => Verdict::Skipped,
                RowsChecks::Judged { stored, .. } if !all(stored) => Verdict::Skipped,
                RowsChecks::Judged { produced, .. } if !all(produced) => Verdict::Aborted,
                RowsChecks::Unrestricted | RowsChecks::Judged { .. } => Verdict::Changed,
            };
            let path_verdict = match rows {
                Verdict::Changed if !all(&path.columns) => Verdict::Aborted,
                rows => rows,
            };
            match path_verdict {
                Verdict::Changed => return Ok(Verdict::Changed),
                Verdict::Skipped => verdict = Verdict::Skipped,
                Verdict::Aborted => {}
            }
        }
        Ok(verdict)
    }
}

/// The settings a request sets, read as the deployment declares each source.
struct SettingsReader<'s> {
    settings: &'s BTreeMap<String, String>,
}

impl<'s> SettingsReader<'s> {
    fn new(settings: &'s BTreeMap<String, String>) -> Self {
        Self { settings }
    }

    /// The setting's text, `None` where the request leaves it unset.
    fn setting(&self, source: &DeclaredSource) -> Option<&'s str> {
        self.settings
            .iter()
            .find(|(name, _)| name.eq_ignore_ascii_case(source.setting_key()))
            .map(|(_, text)| text.as_str())
    }

    /// The source's value: the whole setting's text, or the field of the document it
    /// takes. A document that is not `JSON`, a missing field and `null` are absent.
    fn node(&self, source: &DeclaredSource) -> Option<Read<'s>> {
        let text = self.setting(source)?;
        if source.path().is_empty() {
            return Some(Read::Text(text));
        }
        let mut document = serde_json::from_str::<Value>(text).ok()?;
        let mut node = &mut document;
        for segment in source.path() {
            node = node.get_mut(segment)?;
        }
        (!node.is_null()).then(|| Read::Json(node.take()))
    }

    /// The source's text as `->>` renders a field, `None` where it is absent.
    fn text(&self, source: &DeclaredSource) -> Option<Cow<'s, str>> {
        self.node(source).map(|node| match node {
            Read::Text(text) => Cow::Borrowed(text),
            Read::Json(value) => Cow::Owned(json_text(value)),
        })
    }
}

/// One source's value as a request sets it.
enum Read<'s> {
    /// The text of a whole setting.
    Text(&'s str),
    /// A field of a document.
    Json(Value),
}

impl Read<'_> {
    /// The value parsed as the `JSON` array it has to be, `None` where it is not one. The
    /// empty text is no array at all, as `NULLIF(text, '')::jsonb` reads it.
    fn array(self) -> Option<Vec<Value>> {
        match self {
            Read::Text("") => Some(Vec::new()),
            Read::Json(Value::Array(array)) => Some(array),
            Read::Json(Value::String(text)) => array(&text),
            Read::Text(text) => array(text),
            Read::Json(_) => None,
        }
    }
}

fn array(text: &str) -> Option<Vec<Value>> {
    match serde_json::from_str(text).ok()? {
        Value::Array(array) => Some(array),
        _ => None,
    }
}

/// `value` as `->>` and `jsonb_array_elements_text` render it.
fn json_text(value: Value) -> String {
    match value {
        Value::String(text) => text,
        other => other.to_string(),
    }
}

/// The elements a set holds, `None` where `PostgreSQL` raises reading them.
fn set_elements(node: Read<'_>, packing: &SetPacking) -> Option<Vec<Value>> {
    match packing {
        SetPacking::Delimited(delimiter) => {
            let text = match node {
                Read::Text(text) => Cow::Borrowed(text),
                Read::Json(value) => Cow::Owned(json_text(value)),
            };
            // `string_to_array` reads the empty text as no element, and keeps empty ones.
            Some(if text.is_empty() {
                Vec::new()
            } else {
                text.split(delimiter.as_str())
                    .map(|element| Value::String(element.to_owned()))
                    .collect()
            })
        }
        SetPacking::JsonArray => Some(
            node.array()?
                .into_iter()
                .filter(|element| !element.is_null())
                .map(|element| Value::String(json_text(element)))
                .collect(),
        ),
    }
}

/// Each row of a set of rows holding the text of each of `labels` in its field, its
/// `fields` joined by [`encode_identity`], `None` where `jsonb_to_recordset` raises. A row
/// missing a field or holding `null` in one never equals a row of columns, so it is left
/// out.
fn row_keys(node: Read<'_>, fields: &[&str], labels: &[(String, String)]) -> Option<Vec<Value>> {
    let rows = node.array()?;
    let mut keys = Vec::with_capacity(rows.len());
    for row in rows {
        let Value::Object(mut row) = row else {
            return None;
        };
        let labelled = labels.iter().all(|(field, text)| {
            row.get(field)
                .filter(|value| !value.is_null())
                .is_some_and(|value| json_text(value.clone()) == *text)
        });
        if !labelled {
            continue;
        }
        let parts: Option<Vec<String>> = fields
            .iter()
            .map(|field| {
                row.remove(*field)
                    .filter(|value| !value.is_null())
                    .map(json_text)
            })
            .collect();
        if let Some(parts) = parts {
            keys.push(Value::String(encode_identity(
                parts.iter().map(String::as_str),
            )));
        }
    }
    Some(keys)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_encoded_value_names_the_caller_less_subject() {
        let (marker, rest) = CALLER_LESS_ID.split_at(1);
        assert_eq!(marker, crate::types::identity::ESCAPE_MARKER.to_string());
        assert!(
            !rest
                .bytes()
                .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase()),
            "an escaped value holds only lowercase hex digits after the marker"
        );
        for value in ["", "~", CALLER_LESS_ID, "nobody", "~6e6f626f6479"] {
            assert_ne!(encode_part(value), CALLER_LESS_ID, "{value:?}");
        }
    }

    #[test]
    fn a_delimited_set_splits_as_string_to_array() {
        let delimited = SetPacking::Delimited(",".into());
        assert_eq!(set_elements(Read::Text(""), &delimited), Some(Vec::new()));
        assert_eq!(
            set_elements(Read::Text("a,,b"), &delimited),
            Some(Vec::from([
                Value::String("a".into()),
                Value::String(String::new()),
                Value::String("b".into()),
            ]))
        );
    }

    #[test]
    fn a_json_array_set_reads_its_elements_as_text_and_refuses_anything_else() {
        assert_eq!(
            set_elements(Read::Text(r#"["a", 1, null]"#), &SetPacking::JsonArray),
            Some(Vec::from([
                Value::String("a".into()),
                Value::String("1".into())
            ]))
        );
        assert_eq!(
            set_elements(Read::Text("a,b"), &SetPacking::JsonArray),
            None
        );
    }

    #[test]
    fn a_set_of_rows_lists_each_complete_row_in_field_order() {
        let node = Read::Text(
            r#"[{"id": "b", "namespace_id": "a"}, {"id": "c"}, {"id": "x y", "namespace_id": "n"}]"#,
        );
        assert_eq!(
            row_keys(node, &["namespace_id", "id"], &[]),
            Some(Vec::from([
                Value::String("a|b".into()),
                Value::String(encode_identity(["n", "x y"])),
            ]))
        );
        assert_eq!(row_keys(Read::Text("[1]"), &["id"], &[]), None);
        assert_eq!(row_keys(Read::Text("{}"), &["id"], &[]), None);
    }

    #[test]
    fn a_labelled_set_of_rows_lists_only_rows_holding_each_label() {
        let node = Read::Text(
            r#"[{"id": "a", "role": "reader"}, {"id": "b", "role": "writer"}, {"id": "c"}, {"id": "d", "role": null}, {"id": 7, "role": "reader"}]"#,
        );
        assert_eq!(
            row_keys(node, &["id"], &[("role".into(), "reader".into())]),
            Some(Vec::from([
                Value::String("a".into()),
                Value::String("7".into()),
            ]))
        );
    }
}
