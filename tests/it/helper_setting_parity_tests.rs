//! Declared helpers returning what a set the request carries holds, compared against
//! `PostgreSQL` 18 with both tuple loaders.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use rls2fga::parser::sql_parser::SessionSetting;
use rls2fga::types::ActionStatement;

use crate::helper_setting_tests::{
    COLLIDING_SETTING, LABELLED_HELPERS, LABELLED_SETTINGS, PRESENTED_FOLDERS, PRESENTED_LINKS,
    PRESENTED_TEAMS,
};
use crate::support;
use crate::support::deployment::{delimited_set, text_row_set};
use crate::support::parity::{assert_agrees, assert_postgres, Cluster, ParityCase, Principal};

const DEADLINE: Duration = Duration::from_mins(3);

const READER: &str = "CREATE ROLE app_reader LOGIN;
     GRANT SELECT ON ALL TABLES IN SCHEMA public TO app_reader;
     GRANT USAGE ON SCHEMA authz TO app_reader;
     REVOKE EXECUTE ON ALL FUNCTIONS IN SCHEMA authz FROM PUBLIC;
     GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA authz TO app_reader";

fn presenting(subject: &str, settings: &[(&str, &str)]) -> Principal {
    let mut principal = Principal::as_role(subject, "app_reader");
    principal.session.extend(
        settings
            .iter()
            .map(|(name, value)| ((*name).to_string(), (*value).to_string())),
    );
    principal
}

fn registry(helpers: &[&str]) -> String {
    let entries: Vec<String> = helpers
        .iter()
        .map(|helper| format!("\"{helper}\": {{ \"kind\": \"declared_helper\" }}"))
        .collect();
    format!("{{{}}}", entries.join(", "))
}

fn case(
    name: &str,
    (schema, seed): (&str, &str),
    principals: Vec<Principal>,
    (settings, helpers): (Vec<SessionSetting>, &[&str]),
    loading_from_rows: bool,
) -> ParityCase {
    let mut case = ParityCase::reading(
        &format!("{name}{}", if loading_from_rows { "-rows" } else { "" }),
        schema,
        &[seed, READER],
        principals,
    )
    .with_settings(core::iter::once(support::deployment::caller("app.user_id")).chain(settings))
    .with_registry(&registry(helpers));
    case.loading_from_rows = loading_from_rows;
    case
}

#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn a_set_the_request_carries_returned_by_a_helper_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    for loading_from_rows in [false, true] {
        let case = case(
            "helper-setting-folders",
            (
                PRESENTED_FOLDERS,
                "INSERT INTO folders VALUES ('F1', NULL), ('F2', 'F1'), ('F3', 'F2'), ('F4', NULL);
                 INSERT INTO folder_grants VALUES ('F4', 'bob');
                 INSERT INTO docs VALUES ('d1', 'F1'), ('d2', 'F2'), ('d3', 'F3'), ('d4', 'F4')",
            ),
            vec![
                Principal::as_role("anonymous", "app_reader"),
                presenting("bob", &[("app.user_id", "bob")]),
                presenting("empty", &[("app.folder_ids", "")]),
                presenting("middle", &[("app.folder_ids", "F2")]),
                presenting(
                    "hiding",
                    &[("app.folder_ids", "F1"), ("app.hidden_ids", "d1,d2,d4")],
                ),
                presenting(
                    "several",
                    &[("app.user_id", "bob"), ("app.folder_ids", "F3,F4,nowhere")],
                ),
            ],
            (
                vec![
                    delimited_set("app.folder_ids", ",").may_be_unset(),
                    delimited_set("app.hidden_ids", ",").may_be_unset(),
                ],
                crate::helper_setting_tests::PRESENTED_FOLDER_HELPERS,
            ),
            loading_from_rows,
        );
        let run = support::parity::run_before(&cluster, &case, DEADLINE).await;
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
        expect("anonymous", "folders:F1", false);
        expect("bob", "folders:F4", true);
        expect("bob", "folders:F1", false);
        expect("empty", "docs:d1", false);
        expect("middle", "folders:F2", true);
        expect("middle", "folders:F3", false);
        expect("middle", "docs:d2", true);
        expect("middle", "docs:d3", true);
        expect("middle", "docs:d1", false);
        expect("hiding", "docs:d1", true);
        expect("hiding", "docs:d2", false);
        expect("hiding", "docs:d3", true);
        expect("several", "folders:F3", true);
        expect("several", "docs:d4", true);
        assert_agrees(&case, &run);
    }
}

#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn a_set_of_rows_returned_by_a_helper_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    for loading_from_rows in [false, true] {
        let case = case(
            "helper-setting-links",
            (
                PRESENTED_LINKS,
                "INSERT INTO links VALUES ('n1', 'l1', 'reader'), ('n1', 'l2', 'writer'),
                   ('n2', 'l1', 'reader'), ('n2', 'l3', 'reader')",
            ),
            vec![
                Principal::as_role("anonymous", "app_reader"),
                presenting(
                    "holder",
                    &[(
                        "app.link_ids",
                        r#"[{"namespace_id": "n1", "id": "l1"}, {"namespace_id": "n2"}]"#,
                    )],
                ),
                presenting(
                    "reader",
                    &[(
                        "app.presented_link_roles",
                        r#"[{"id": "l3", "role": "reader"}, {"id": "l2", "role": "writer"},
                            {"id": "l1", "role": "contributor"}]"#,
                    )],
                ),
            ],
            (
                vec![
                    text_row_set("app.link_ids", &["namespace_id", "id"]).may_be_unset(),
                    text_row_set("app.presented_link_roles", &["id", "role"]).may_be_unset(),
                ],
                &["authz.link_ids", "authz.link_roles"],
            ),
            loading_from_rows,
        );
        let run = support::parity::run_before(&cluster, &case, DEADLINE).await;
        assert_agrees(&case, &run);
    }
}

#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn a_walk_from_a_set_of_rows_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    for loading_from_rows in [false, true] {
        let case = case(
            "helper-setting-teams",
            (
                PRESENTED_TEAMS,
                "INSERT INTO teams VALUES ('n', 'a'), ('n', 'b'), ('n', 'c'), ('m', 'a');
                 INSERT INTO team_parents VALUES ('n', 'a', 'n', 'b'), ('n', 'b', 'n', 'c');
                 INSERT INTO resources VALUES ('r1'), ('r2'), ('r3'), ('r4');
                 INSERT INTO grants VALUES ('r1', 'n', 'a'), ('r2', 'n', 'b'), ('r3', 'n', 'c'),
                   ('r4', 'm', 'a');
                 INSERT INTO team_notes VALUES ('t1', 'n', 'a'), ('t2', 'n', 'b'), ('t3', 'n', 'c'),
                   ('t4', 'm', 'a')",
            ),
            vec![
                Principal::as_role("anonymous", "app_reader"),
                presenting(
                    "lowest",
                    &[("app.team_ids", r#"[{"namespace_id": "n", "id": "a"}]"#)],
                ),
                presenting(
                    "middle",
                    &[(
                        "app.team_ids",
                        r#"[{"namespace_id": "n", "id": "b"}, {"namespace_id": "m", "id": "z"}]"#,
                    )],
                ),
                presenting(
                    "other",
                    &[("app.team_ids", r#"[{"namespace_id": "m", "id": "a"}]"#)],
                ),
            ],
            (
                vec![text_row_set("app.team_ids", &["namespace_id", "id"]).may_be_unset()],
                crate::helper_setting_tests::TEAM_HELPERS,
            ),
            loading_from_rows,
        );
        let run = support::parity::run_before(&cluster, &case, DEADLINE).await;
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
        expect("lowest", "resources:r1", true);
        expect("lowest", "resources:r3", true);
        expect("lowest", "resources:r4", false);
        expect("middle", "resources:r1", false);
        expect("middle", "resources:r2", true);
        expect("other", "resources:r4", true);
        expect("other", "resources:r1", false);
        expect("lowest", "team_notes:t1", true);
        expect("lowest", "team_notes:t3", true);
        expect("middle", "team_notes:t1", false);
        expect("middle", "team_notes:t3", true);
        assert_agrees(&case, &run);
    }
}

#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn a_set_of_rows_read_at_a_label_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    for loading_from_rows in [false, true] {
        let case = case(
            "helper-setting-labels",
            (
                LABELLED_SETTINGS,
                "INSERT INTO counted VALUES ('c1'), ('c2'), ('c3');
                 INSERT INTO flagged VALUES ('f1'), ('f2');
                 INSERT INTO pinned VALUES ('p1'), ('p2');
                 INSERT INTO resources VALUES ('n1', 'r1'), ('n1', 'r2'), ('n1', 'r3'), ('n2', 'r1');
                 INSERT INTO grants VALUES ('n1', 'r1', 'bob', 'reader'), ('n1', 'r2', 'bob', 'writer'),
                   ('n1', 'r3', 'carol', 'reader'), ('n2', 'r1', 'carol', 'reader');
                 INSERT INTO owned_docs VALUES ('d1', 'bob'), ('d2', 'bob'), ('d3', 'carol');
                 INSERT INTO doc_roles VALUES ('d1', 'bob', 'reader'), ('d2', 'bob', 'writer'),
                   ('d3', 'bob', 'reader')",
            ),
            vec![
                Principal::as_role("anonymous", "app_reader"),
                presenting(
                    "counter",
                    &[(
                        "app.counts",
                        r#"[{"id": "c1", "n": 1}, {"id": "c2", "n": 2}, {"id": "c3", "n": "1"}]"#,
                    )],
                ),
                presenting(
                    "flagger",
                    &[(
                        "app.flags",
                        r#"[{"id": "f1", "flag": true}, {"id": "f2", "flag": false}]"#,
                    )],
                ),
                presenting("pinner", &[("app.pins", "p2")]),
                presenting(
                    "bob",
                    &[
                        ("app.user_id", "bob"),
                        (
                            "app.shares",
                            r#"[{"namespace_id": "n1", "id": "r2", "role": "reader"},
                                {"namespace_id": "n2", "id": "r1", "role": "writer"}]"#,
                        ),
                        ("app.doc_roles", r#"[{"id": "d2", "role": "reader"}]"#),
                    ],
                ),
                presenting(
                    "impostor",
                    &[
                        ("app.user_id", "dave"),
                        (
                            COLLIDING_SETTING,
                            r#"[{"namespace_id": "n1", "id": "r3"}]"#,
                        ),
                    ],
                ),
            ],
            (
                crate::helper_setting_tests::labelled_settings(),
                LABELLED_HELPERS,
            ),
            loading_from_rows,
        );
        let run = support::parity::run_before(&cluster, &case, DEADLINE).await;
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
        expect("counter", "counted:c1", true);
        expect("counter", "counted:c2", false);
        expect("counter", "counted:c3", true);
        expect("flagger", "flagged:f1", true);
        expect("flagger", "flagged:f2", false);
        expect("pinner", "pinned:p2", true);
        expect("pinner", "pinned:p1", false);
        expect("bob", "owned_docs:d1", true);
        expect("bob", "owned_docs:d2", true);
        expect("bob", "owned_docs:d3", false);
        assert_agrees(&case, &run);
    }
}
