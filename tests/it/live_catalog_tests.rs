//! Every fixture translated with the deployment and registry it is configured for, which
//! runs the live catalog differential on it where `RLS2FGA_LIVE_CATALOG` names servers.

use rls2fga::translator::TranslatorBuilder;

use crate::support::{self, deployment};

#[test]
fn every_fixture_plans_with_its_configured_translator() {
    let refused: Vec<String> = support::fixture_names()
        .into_iter()
        .filter_map(|fixture| {
            let translator = TranslatorBuilder::new(deployment::fixture_deployment(&fixture))
                .with_registry(support::try_load_fixture_registry(&fixture))
                .build();
            support::parse_fixture_db(&fixture)
                .translate(&translator)
                .err()
                .map(|error| format!("{fixture}\n{error:#?}"))
        })
        .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n\n"));
}
