//! A literal compared with an enum column is read as the column's type, so `PostgreSQL`
//! answers it alike whether the policy casts it to that type or leaves it bare.

use crate::support::footgun::{relation_definition, translation};

fn schema(command: &str, clause: &str) -> String {
    let clause = match command {
        "INSERT" => format!("WITH CHECK ({clause})"),
        _ => format!("USING ({clause})"),
    };
    format!(
        "CREATE SCHEMA authz;\n\
         CREATE TYPE authz.membership_state AS ENUM ('active', 'deactivated', 'invited');\n\
         CREATE TABLE public.memberships(id UUID PRIMARY KEY, owner_id TEXT NOT NULL, \
         state authz.membership_state NOT NULL);\n\
         ALTER TABLE memberships ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY memberships_guard ON memberships FOR {command} \
         {clause};\n"
    )
}

/// Every spelling of a typed literal translates as the bare literal does, on either side
/// of the comparison, in a list, and in a new row's check.
#[test]
fn a_literal_typed_as_its_enum_column_translates_as_the_bare_literal() {
    let owned = "owner_id = current_setting('app.user_id', true)";
    for (command, bare, typed) in [
        (
            "SELECT",
            "state = 'active'",
            "state = 'active'::authz.membership_state",
        ),
        (
            "SELECT",
            "state = 'active'",
            "state = CAST('active' AS authz.membership_state)",
        ),
        (
            "SELECT",
            "state = 'active'",
            "state = authz.membership_state 'active'",
        ),
        (
            "SELECT",
            "state = 'active'",
            "'active'::authz.membership_state = state",
        ),
        (
            "SELECT",
            "state IN ('active', 'invited')",
            "state IN ('active'::authz.membership_state, 'invited'::authz.membership_state)",
        ),
        (
            "INSERT",
            "state = 'active'",
            "state = 'active'::authz.membership_state",
        ),
    ] {
        let expected = translation(&schema(command, &format!("{owned} AND {bare}")));
        let relation = if command == "INSERT" {
            "can_insert"
        } else {
            "can_select"
        };
        let granted = relation_definition(&expected.0, "memberships", relation);
        assert!(
            granted
                .as_deref()
                .is_some_and(|body| body.contains("where")),
            "`{bare}` must translate to a gate, got {granted:?}:\n{}",
            expected.0
        );
        assert_eq!(
            translation(&schema(command, &format!("{owned} AND {typed}"))),
            expected,
            "`{typed}` must translate as `{bare}`"
        );
    }
}
