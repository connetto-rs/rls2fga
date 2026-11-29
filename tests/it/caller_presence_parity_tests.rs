//! The caller's presence tested beside a grant, against `PostgreSQL` 18 with both tuple
//! loaders.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use rls2fga::types::ActionStatement;
use sqlparser::ast::DataType;

use crate::support;
use crate::support::parity::{assert_agrees, assert_postgres, Cluster, ParityCase, Principal};

const ALICE: &str = "aaaaaaaa-0000-0000-0000-000000000001";
const BOB: &str = "bbbbbbbb-0000-0000-0000-000000000002";

const PRESENCE: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE FUNCTION authz.caller_id() RETURNS UUID LANGUAGE sql STABLE SECURITY DEFINER
  SET search_path = '' AS $$ SELECT NULLIF(current_setting('app.user_id', true), '')::uuid $$;
ALTER FUNCTION authz.caller_id() OWNER TO authz_owner;
CREATE TABLE docs (id TEXT PRIMARY KEY, shared BOOLEAN NOT NULL);
CREATE TABLE notes (id TEXT PRIMARY KEY, owner_id UUID NOT NULL);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_signed_in ON docs FOR SELECT
  USING (shared AND (SELECT authz.caller_id()) IS NOT NULL);
CREATE POLICY notes_owned ON notes FOR SELECT
  USING (owner_id = (SELECT authz.caller_id()) AND (SELECT authz.caller_id()) IS NOT NULL);
";

fn caller(subject: &str) -> Principal {
    Principal::with_setting(subject, "app_reader", "app.user_id", subject)
}

fn presence_case(loading_from_rows: bool) -> ParityCase {
    let seed = format!(
        "INSERT INTO docs VALUES ('shared', true), ('private', false);
         INSERT INTO notes VALUES ('alice', '{ALICE}'), ('bob', '{BOB}')"
    );
    let mut case = ParityCase::reading(
        &format!(
            "caller-presence{}",
            if loading_from_rows { "-rows" } else { "" }
        ),
        PRESENCE,
        &[
            &seed,
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON docs, notes TO app_reader;
             GRANT USAGE ON SCHEMA authz TO app_reader;
             REVOKE EXECUTE ON ALL FUNCTIONS IN SCHEMA authz FROM PUBLIC;
             GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA authz TO app_reader",
        ],
        vec![
            caller(ALICE),
            caller(BOB),
            Principal::as_role("anonymous", "app_reader"),
        ],
    )
    .with_settings([
        support::deployment::typed_caller("app.user_id", DataType::Uuid).may_be_unset(),
    ]);
    case.loading_from_rows = loading_from_rows;
    case
}

/// A shared row is read by every request carrying a caller and by none carrying none,
/// and an owned row by its owner alone.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn caller_presence_beside_a_grant_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    for loading_from_rows in [false, true] {
        let case = presence_case(loading_from_rows);
        let run = support::parity::run_before(&cluster, &case, Duration::from_secs(180)).await;
        let expect = |subject: &str, object: &str, allowed| {
            assert_postgres(
                &case,
                &run,
                subject,
                object,
                ActionStatement::Select,
                allowed,
            );
        };
        for (subject, signed_in) in [(ALICE, true), (BOB, true), ("anonymous", false)] {
            expect(subject, "docs:shared", signed_in);
            expect(subject, "docs:private", false);
            expect(subject, "notes:alice", subject == ALICE);
            expect(subject, "notes:bob", subject == BOB);
        }
        assert_agrees(&case, &run);
    }
}
