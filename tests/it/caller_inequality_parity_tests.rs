//! A column compared unequal with the caller, against `PostgreSQL` 18 with both tuple
//! loaders.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use rls2fga::types::ActionStatement;
use sqlparser::ast::DataType;

use crate::support;
use crate::support::parity::{assert_agrees, assert_postgres, Cluster, ParityCase, Principal};

const ALICE: &str = "aaaaaaaa-0000-0000-0000-000000000001";
const BOB: &str = "bbbbbbbb-0000-0000-0000-000000000002";
const SHARED: &str = "c0000000-0000-0000-0000-00000000000c";
const PRIVATE: &str = "d0000000-0000-0000-0000-00000000000d";

const UNEQUAL: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE FUNCTION authz.caller_id() RETURNS UUID LANGUAGE sql STABLE SECURITY DEFINER
  SET search_path = '' AS $$ SELECT NULLIF(current_setting('app.user_id', true), '')::uuid $$;
ALTER FUNCTION authz.caller_id() OWNER TO authz_owner;
CREATE TABLE grants (resource_id UUID NOT NULL, user_id UUID NOT NULL, shared BOOLEAN NOT NULL,
  PRIMARY KEY (resource_id, user_id));
CREATE TABLE notes (id TEXT PRIMARY KEY, author_id UUID NOT NULL, public BOOLEAN NOT NULL);
CREATE TABLE fences (id TEXT PRIMARY KEY, holder_id UUID NOT NULL);
CREATE TABLE walls (id TEXT PRIMARY KEY, holder_id UUID NOT NULL);
CREATE TABLE memos (id TEXT PRIMARY KEY, author_id UUID NOT NULL);
CREATE TABLE badges (id TEXT PRIMARY KEY, holder_id UUID NOT NULL);
ALTER TABLE grants ENABLE ROW LEVEL SECURITY;
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
ALTER TABLE fences ENABLE ROW LEVEL SECURITY;
ALTER TABLE walls ENABLE ROW LEVEL SECURITY;
ALTER TABLE memos ENABLE ROW LEVEL SECURITY;
ALTER TABLE badges ENABLE ROW LEVEL SECURITY;
CREATE POLICY grants_others ON grants FOR SELECT
  USING (shared AND user_id IS DISTINCT FROM (SELECT authz.caller_id()));
CREATE POLICY notes_others ON notes FOR SELECT
  USING (public AND (SELECT authz.caller_id()) <> author_id);
CREATE POLICY fences_read ON fences FOR SELECT USING (true);
CREATE POLICY fences_others ON fences AS RESTRICTIVE FOR SELECT
  USING (holder_id IS DISTINCT FROM (SELECT authz.caller_id()));
CREATE POLICY walls_read ON walls FOR SELECT USING (true);
CREATE POLICY walls_others ON walls AS RESTRICTIVE FOR SELECT
  USING (holder_id <> (SELECT authz.caller_id()));
CREATE POLICY memos_others ON memos FOR SELECT USING (author_id <> (SELECT authz.caller_id()));
CREATE POLICY badges_others ON badges FOR SELECT
  USING (holder_id IS DISTINCT FROM (SELECT authz.caller_id()));
";

fn caller(subject: &str) -> Principal {
    Principal::with_setting(subject, "app_reader", "app.user_id", subject)
}

fn unequal_case(loading_from_rows: bool) -> ParityCase {
    let seed = format!(
        "INSERT INTO grants VALUES ('{SHARED}', '{ALICE}', true), ('{SHARED}', '{BOB}', true),
           ('{PRIVATE}', '{ALICE}', false);
         INSERT INTO notes VALUES ('by_alice', '{ALICE}', true), ('by_bob', '{BOB}', true),
           ('hidden', '{ALICE}', false);
         INSERT INTO fences VALUES ('alice', '{ALICE}'), ('bob', '{BOB}');
         INSERT INTO walls VALUES ('alice', '{ALICE}'), ('bob', '{BOB}');
         INSERT INTO memos VALUES ('alice', '{ALICE}'), ('bob', '{BOB}');
         INSERT INTO badges VALUES ('alice', '{ALICE}'), ('bob', '{BOB}')"
    );
    let mut case = ParityCase::reading(
        &format!(
            "caller-inequality{}",
            if loading_from_rows { "-rows" } else { "" }
        ),
        UNEQUAL,
        &[
            &seed,
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON grants, notes, fences, walls, memos, badges TO app_reader;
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

/// Each caller reads the rows naming someone else and never their own. A request carrying
/// no caller reads every row `IS DISTINCT FROM` keeps and none `<>` keeps, permissive,
/// restrictive or alone.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn caller_inequalities_agree_with_postgres() {
    let cluster = Cluster::start().await;
    for loading_from_rows in [false, true] {
        let case = unequal_case(loading_from_rows);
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
        for (subject, alice_rows, bob_rows) in [
            (ALICE, false, true),
            (BOB, true, false),
            ("anonymous", true, true),
        ] {
            expect(subject, &format!("grants:{SHARED}|{ALICE}"), alice_rows);
            expect(subject, &format!("grants:{SHARED}|{BOB}"), bob_rows);
            expect(subject, &format!("grants:{PRIVATE}|{ALICE}"), false);
            expect(subject, "fences:alice", alice_rows);
            expect(subject, "fences:bob", bob_rows);
            expect(subject, "badges:alice", alice_rows);
            expect(subject, "badges:bob", bob_rows);
        }
        for (subject, alice_rows, bob_rows) in [
            (ALICE, false, true),
            (BOB, true, false),
            ("anonymous", false, false),
        ] {
            expect(subject, "notes:by_alice", alice_rows);
            expect(subject, "notes:by_bob", bob_rows);
            expect(subject, "notes:hidden", false);
            expect(subject, "walls:alice", alice_rows);
            expect(subject, "walls:bob", bob_rows);
            expect(subject, "memos:alice", alice_rows);
            expect(subject, "memos:bob", bob_rows);
        }
        assert_agrees(&case, &run);
    }
}
