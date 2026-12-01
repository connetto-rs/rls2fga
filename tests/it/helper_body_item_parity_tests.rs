//! Declared helpers reading a set from an item of their body's `WITH`, compared against
//! `PostgreSQL` 18, with both tuple loaders.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use rls2fga::types::ActionStatement;

use crate::helper_body_item_tests::{VISIBLE, VISIBLE_ITEMS, VISIBLE_PAIRS};
use crate::support;
use crate::support::parity::{assert_agrees, assert_postgres, ParityCase, Principal};

fn case(name: &str, schema: &str, rows: &str, loading_from_rows: bool) -> ParityCase {
    let mut case = ParityCase::reading(
        &format!("{name}{}", if loading_from_rows { "-rows" } else { "" }),
        schema,
        &[rows],
        vec![
            Principal::with_setting("u1", "app", "app.user_id", "u1"),
            Principal::with_setting("u2", "app", "app.user_id", "u2"),
            Principal::as_role("anonymous", "app"),
        ],
    )
    .with_settings([support::deployment::caller("app.user_id")])
    .with_registry(r#"{ "public.visible": { "kind": "declared_helper" } }"#);
    case.loading_from_rows = loading_from_rows;
    case
}

/// Checks that `u1` reads `o1` and `d1`, `u2` reads `o2` and `d2`, a caller leaving
/// `app.user_id` unset reads none, and each of `also` reads its object or not, each
/// object spelled by `object`.
async fn agrees_on_each_organization(
    schema: &str,
    rows: &str,
    object: fn(&str) -> String,
    also: &[(&str, &str, bool)],
) {
    let cluster = support::parity::Cluster::start().await;
    for loading_from_rows in [false, true] {
        let case = case("helper-body-item", schema, rows, loading_from_rows);
        let run = support::parity::run_before(&cluster, &case, Duration::from_secs(180)).await;
        let expect = |subject: &str, id: &str, allowed| {
            assert_postgres(
                &case,
                &run,
                subject,
                &object(id),
                ActionStatement::Select,
                allowed,
            );
        };
        for (subject, organization, other) in [("u1", 1, 2), ("u2", 2, 1)] {
            for kind in ["o", "d"] {
                expect(subject, &format!("{kind}{organization}"), true);
                expect(subject, &format!("{kind}{other}"), false);
            }
        }
        for id in ["o1", "d1", "o2", "d2"] {
            expect("anonymous", id, false);
        }
        for (subject, id, allowed) in also {
            expect(subject, id, *allowed);
        }
        assert_agrees(&case, &run);
    }
}

#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn an_item_of_the_body_agrees_with_postgres() {
    agrees_on_each_organization(
        VISIBLE,
        "INSERT INTO resources VALUES
           ('o1', 'o1', 'organization', 'u1'), ('d1', 'o1', 'document', NULL),
           ('o2', 'o2', 'organization', 'u2'), ('d2', 'o2', 'document', NULL)",
        |id| format!("resources:{id}"),
        &[],
    )
    .await;
}

#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn an_item_of_pairs_agrees_with_postgres() {
    agrees_on_each_organization(
        VISIBLE_PAIRS,
        "INSERT INTO resources VALUES
           ('n', 'o1', 'n', 'o1', 'organization', 'u1'), ('n', 'd1', 'n', 'o1', 'document', NULL),
           ('n', 'o2', 'n', 'o2', 'organization', 'u2'), ('n', 'd2', 'n', 'o2', 'document', NULL)",
        |id| format!("resources:n|{id}"),
        &[],
    )
    .await;
}

#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn two_items_of_one_helper_agree_with_postgres() {
    agrees_on_each_organization(
        VISIBLE_ITEMS,
        "INSERT INTO resources VALUES
           ('o1', 'o1', 'organization', 'u1'), ('d1', 'o1', 'document', NULL),
           ('o2', 'o2', 'organization', 'u2'), ('d2', 'o2', 'document', NULL),
           ('d3', 'o2', 'document', 'u1')",
        |id| format!("resources:{id}"),
        &[
            ("u1", "d3", true),
            ("u2", "d3", true),
            ("anonymous", "d3", false),
        ],
    )
    .await;
}
