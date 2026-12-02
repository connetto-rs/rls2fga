//! A case's translated model, loaded into its own `OpenFGA` store and asked about rows.

use alloc::{
    borrow::ToOwned,
    boxed::Box,
    collections::{btree_map::Entry, BTreeMap, BTreeSet},
    format,
    string::String,
    vec::Vec,
};

use diesel::RunQueryDsl;
use openfga_client::client::{
    ConsistencyPreference, CreateStoreRequest, DeleteStoreRequest, OpenFgaClient,
    OpenFgaServiceClient, RelationshipCondition, TupleKey, TupleKeyWithoutCondition,
};
use openfga_client::prost_wkt_types::Struct;
use openfga_client::tonic::transport::Channel;
use serde_json::{json, Value};

use super::database::{Database, JsonbRow};
use super::{ParityError, ProbeError};
use crate::generator::tuple_generator::{TupleCondition, TupleRow};
use crate::json_row::JsonRow;
use crate::request::{Judgement, Request, Verdict};
use crate::translator::Outputs;
use crate::types::{records_from_row, Record};

const MAX_TUPLES_PER_WRITE: usize = 100;

/// The rows one check about one statement names.
pub(super) struct RowProbe<'a> {
    /// The stored row the statement reaches, absent for an insert.
    pub(super) existing: Option<&'a Value>,
    /// The row the statement produces, absent for a read or a delete.
    pub(super) resulting: Option<&'a Value>,
}

/// The translated model in a store of its own, which [`Model::delete`] removes.
pub(super) struct Model {
    client: OpenFgaClient<Channel>,
    outputs: Outputs,
}

/// A [`Request`] as every check of it carries it.
pub(super) struct Asking {
    user: String,
    contextual: Vec<TupleKey>,
    context: Struct,
}

impl Asking {
    /// The check parts `request` states.
    pub(super) fn new(request: Request) -> Result<Self, ProbeError> {
        Ok(Self {
            user: request.user,
            contextual: request
                .contextual
                .iter()
                .map(tuple)
                .collect::<Result<_, _>>()?,
            context: serde_json::from_value(Value::Object(request.context))?,
        })
    }
}

impl Model {
    /// Create a store named after `case`, write the model, and load the records the
    /// seeded rows state.
    pub(super) async fn create(
        service: &mut OpenFgaServiceClient<Channel>,
        case: &str,
        outputs: Outputs,
        database: &mut Database,
    ) -> Result<Self, ParityError> {
        let store_id = service
            .create_store(CreateStoreRequest {
                name: store_name(case).to_owned(),
            })
            .await
            .map_err(|status| ParityError::Openfga(Box::new(status)))?
            .into_inner()
            .id;
        let filled = Self::fill(service, &store_id, outputs, database).await;
        if filled.is_err() {
            // The failure filling the store is the one reported, and the store goes with it.
            let _ = delete_store(service, store_id).await;
        }
        filled
    }

    /// Write the model into the store `store_id` and load the records the seeded rows
    /// state.
    async fn fill(
        service: &mut OpenFgaServiceClient<Channel>,
        store_id: &str,
        outputs: Outputs,
        database: &mut Database,
    ) -> Result<Self, ParityError> {
        let model_id =
            crate::client::write_authorization_model(service, store_id, &outputs.json_model())
                .await
                .map_err(|error| ParityError::WriteModel(Box::new(error)))?;
        let client = service
            .clone()
            .into_client(store_id, &model_id)
            .set_consistency(ConsistencyPreference::HigherConsistency);
        let records = load_records(&outputs, database)?;
        for chunk in records.chunks(MAX_TUPLES_PER_WRITE) {
            let tuples = chunk.iter().map(tuple).collect::<Result<Vec<_>, _>>()?;
            client
                .write(tuples, None)
                .await
                .map_err(|error| ParityError::Tuples(Box::new(error)))?;
        }
        Ok(Self { client, outputs })
    }

    /// Delete the store.
    pub(super) async fn delete(
        self,
        service: &mut OpenFgaServiceClient<Channel>,
    ) -> Result<(), ParityError> {
        delete_store(service, self.client.store_id().to_owned()).await
    }

    /// The translation the store holds the model of.
    pub(super) fn outputs(&self) -> &Outputs {
        &self.outputs
    }

    /// Ask `judgement`'s checks about the rows `probe` names as `asking`.
    pub(super) async fn permits(
        &self,
        judgement: &Judgement<'_>,
        asking: &Asking,
        probe: &RowProbe<'_>,
    ) -> Result<Verdict, ProbeError> {
        let checks = judgement.checks(
            probe.existing.map(JsonRow).as_ref(),
            probe.resulting.map(JsonRow).as_ref(),
        )?;
        let mut answers = Vec::with_capacity(checks.checks().len());
        for check in checks.checks() {
            let mut contextual = check
                .contextual
                .iter()
                .map(tuple)
                .collect::<Result<Vec<_>, _>>()?;
            contextual.extend(asking.contextual.iter().cloned());
            answers.push(
                self.client
                    .check(
                        TupleKeyWithoutCondition {
                            user: asking.user.clone(),
                            relation: check.relation.as_str().to_owned(),
                            object: check.object.clone(),
                        },
                        contextual,
                        asking.context.clone(),
                        false,
                    )
                    .await
                    .map_err(|error| ProbeError::Check(Box::new(error)))?,
            );
        }
        Ok(checks.verdict(&answers)?)
    }
}

/// Delete the store `store_id` with everything in it.
async fn delete_store(
    service: &mut OpenFgaServiceClient<Channel>,
    store_id: String,
) -> Result<(), ParityError> {
    service
        .delete_store(DeleteStoreRequest { store_id })
        .await
        .map_err(|status| ParityError::Openfga(Box::new(status)))?;
    Ok(())
}

/// A store name the service accepts, which caps them at 64 characters.
fn store_name(case: &str) -> &str {
    let from = case.char_indices().rev().nth(63).map_or(0, |(at, _)| at);
    case.get(from..).unwrap_or(case)
}

/// Load pure row descriptions and execute the remaining tuple queries.
fn load_records(outputs: &Outputs, database: &mut Database) -> Result<Vec<Record>, ParityError> {
    let mut records = BTreeSet::new();
    let mut rows: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for query in outputs.tuple_queries() {
        if query.skipped.is_some() {
            continue;
        }
        if let Some(description) = &query.description {
            if let Some(table) = description.row_table() {
                let table_rows = match rows.entry(table.sql_name()) {
                    Entry::Occupied(entry) => entry.into_mut(),
                    Entry::Vacant(entry) => {
                        let loaded = database.rows(entry.key())?;
                        entry.insert(loaded)
                    }
                };
                for row in table_rows.iter() {
                    records.extend(records_from_row(description, &JsonRow(row))?);
                }
                continue;
            }
        }
        // The translator supplies the tuple query and its runtime result shape, so no
        // `table!` schema exists for it.
        let tuples = diesel::sql_query(format!(
            "SELECT to_jsonb(t) AS row FROM ({}) t",
            query.sql.trim().trim_end_matches(';')
        ))
        .load::<JsonbRow>(database.connection())?;
        for JsonbRow { row } in tuples {
            let context = row.get("context").map(Value::to_string);
            let condition = match query.condition {
                Some(_) => Some(TupleCondition {
                    name: column(&row, "condition")?,
                    context: context
                        .as_deref()
                        .ok_or(ParityError::TupleColumn("context"))?,
                }),
                None => None,
            };
            records.insert(outputs.record_from_tuple_row(TupleRow {
                object: column(&row, "object")?,
                relation: column(&row, "relation")?,
                subject: column(&row, "subject")?,
                condition,
            })?);
        }
    }
    Ok(records.into_iter().collect())
}

/// The text column `name` of a tuple query's row.
fn column<'row>(row: &'row Value, name: &'static str) -> Result<&'row str, ParityError> {
    row.get(name)
        .and_then(Value::as_str)
        .ok_or(ParityError::TupleColumn(name))
}

/// Serialize the record without changing its relation or subject.
fn tuple(record: &Record) -> Result<TupleKey, serde_json::Error> {
    Ok(TupleKey {
        user: record.subject.clone(),
        relation: record.relation.as_str().to_owned(),
        object: record.object.clone(),
        condition: match &record.context {
            Some(context) => Some(RelationshipCondition {
                name: context.condition.as_str().to_owned(),
                context: Some(serde_json::from_value(json!(context.values))?),
            }),
            None => None,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{ConditionName, RecordContextValue, RelationName};

    /// Tuple serialization preserves emitted names and optional condition context.
    #[test]
    fn record_context_is_preserved() {
        let mut record = Record {
            object: "doc:1".into(),
            relation: RelationName::canonicalized("owner"),
            subject: "user:alice".into(),
            context: None,
        };
        let plain = tuple(&record).unwrap();
        assert_eq!(
            (
                plain.object.as_str(),
                plain.relation.as_str(),
                plain.user.as_str()
            ),
            ("doc:1", "owner", "user:alice")
        );
        assert_eq!(plain.condition, None);
        record.context = Some(RecordContextValue {
            condition: ConditionName::canonicalized("owner_matches"),
            values: BTreeMap::from([("owner".into(), "alice".into())]),
        });
        let condition = tuple(&record).unwrap().condition.unwrap();
        assert_eq!(condition.name, "owner_matches");
        assert_eq!(
            serde_json::to_value(condition.context.unwrap()).unwrap(),
            json!({"owner":"alice"})
        );
    }

    /// A store name keeps the tail of a long case name, which tells generated cases apart.
    #[test]
    fn store_names_fit() {
        assert_eq!(store_name("short"), "short");
        let long = format!("{}tail", "x".repeat(70));
        assert_eq!(store_name(&long).len(), 64);
        assert!(store_name(&long).ends_with("tail"));
    }
}
