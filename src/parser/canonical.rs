//! Catalog-proved residual expressions in their executable scope.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use core::ops::ControlFlow;
use sql_traits::prelude::*;
use sql_traits::utils::identifier_resolution::stored_identifier;
use sqlparser::{
    ast::{Expr, Ident, Query, SetExpr, Visit, Visitor},
    dialect::PostgreSqlDialect,
};
use sqlparser_canonicalize::{
    CallCoercions, CanonicalizeError, Canonicalizer, Conversion, MembershipCoercions,
    OperatorCoercions, PatternCoercions, QuantifiedCoercions, RangeCoercions, SemanticContext,
};

pub(crate) fn canonical_expression<Database: DatabaseLike>(
    expression: &Expr,
    table: &Database::Table,
    database: &Database,
) -> Result<String, CanonicalizeError> {
    let proofs = SemanticProofs::for_expression(
        expression,
        &ExpressionScope::Table(table),
        database,
        IdentifierCase::AsWritten,
    )
    .map_err(|error| CanonicalizeError::Unsupported(error.to_string()))?;
    let mut references = ReferenceNames {
        expression,
        table,
        database,
        context: None,
        factors: Vec::new(),
        query_boundaries: Vec::new(),
        columns: Vec::new(),
    };
    if let ControlFlow::Break(error) = expression.visit(&mut references) {
        return Err(error);
    }
    references
        .columns
        .sort_unstable_by_key(|(address, _)| *address);
    let context = OutputReferences {
        proofs: proofs.view(),
        columns: references.columns,
    };
    Canonicalizer::new(&PostgreSqlDialect {}).normalize_with_context(&context)
}

struct ReferenceNames<'expression, 'database, Database: DatabaseLike> {
    expression: &'expression Expr,
    table: &'database Database::Table,
    database: &'database Database,
    context: Option<ExpressionContext<'expression, 'database, Database>>,
    factors: Vec<usize>,
    query_boundaries: Vec<usize>,
    columns: Vec<(usize, [Ident; 2])>,
}

impl<Database: DatabaseLike> Visitor for ReferenceNames<'_, '_, Database> {
    type Break = CanonicalizeError;

    fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<Self::Break> {
        if self.context.is_none() {
            match ExpressionContext::for_expression(
                self.expression,
                &ExpressionScope::Table(self.table),
                self.database,
                IdentifierCase::AsWritten,
            ) {
                Ok(context) => self.context = Some(context),
                Err(error) => {
                    return ControlFlow::Break(CanonicalizeError::Unsupported(error.to_string()));
                }
            }
        }
        self.query_boundaries.push(self.factors.len());
        if let SetExpr::Select(select) = query.body.as_ref() {
            for table in &select.from {
                self.factors
                    .push(core::ptr::from_ref(&table.relation).addr());
                self.factors.extend(
                    table
                        .joins
                        .iter()
                        .map(|join| core::ptr::from_ref(&join.relation).addr()),
                );
            }
        }
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _: &Query) -> ControlFlow<Self::Break> {
        let Some(boundary) = self.query_boundaries.pop() else {
            return ControlFlow::Break(CanonicalizeError::Unsupported(
                "query exit has no matching entry".to_string(),
            ));
        };
        self.factors.truncate(boundary);
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expression: &Expr) -> ControlFlow<Self::Break> {
        if !matches!(
            expression,
            Expr::Identifier(_) | Expr::CompoundIdentifier(_)
        ) {
            return ControlFlow::Continue(());
        }
        let (Some(context), Some(boundary)) = (&self.context, self.query_boundaries.last()) else {
            return ControlFlow::Continue(());
        };
        let binding = match context.reference(expression) {
            Ok(Some((_, binding))) => binding,
            Ok(None) => return ControlFlow::Continue(()),
            Err(error) => {
                return ControlFlow::Break(CanonicalizeError::Unsupported(error.to_string()));
            }
        };
        let (Some(entry), Some(relation), Some(column)) =
            (binding.entry(), binding.relation(), binding.exposed())
        else {
            return ControlFlow::Continue(());
        };
        if self
            .factors
            .iter()
            .skip(*boundary)
            .any(|factor| *factor == core::ptr::from_ref(entry.factor()).addr())
        {
            let stored = |(name, quoted)| {
                Ident::with_quote('"', stored_identifier(name, quoted).into_owned())
            };
            self.columns.push((
                core::ptr::from_ref(expression).addr(),
                [stored(relation), stored(column)],
            ));
        }
        ControlFlow::Continue(())
    }
}

struct OutputReferences<'proofs> {
    proofs: SemanticProofView<'proofs>,
    columns: Vec<(usize, [Ident; 2])>,
}

impl SemanticContext for OutputReferences<'_> {
    fn expression(&self) -> &Expr {
        self.proofs.expression()
    }

    fn column_reference(&self, occurrence: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        let upstream = self.proofs.column_reference(occurrence)?;
        Ok(self
            .columns
            .binary_search_by_key(&core::ptr::from_ref(occurrence).addr(), |(address, _)| {
                *address
            })
            .ok()
            .and_then(|position| self.columns.get(position))
            .map(|(_, columns)| columns.as_slice())
            .or(upstream))
    }

    fn operator_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<OperatorCoercions<'_>>, CanonicalizeError> {
        self.proofs.operator_coercions(occurrence)
    }

    fn membership_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<MembershipCoercions<'_>>, CanonicalizeError> {
        self.proofs.membership_coercions(occurrence)
    }

    fn pattern_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<PatternCoercions<'_>>, CanonicalizeError> {
        self.proofs.pattern_coercions(occurrence)
    }

    fn range_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<RangeCoercions<'_>>, CanonicalizeError> {
        self.proofs.range_coercions(occurrence)
    }

    fn quantified_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<QuantifiedCoercions<'_>>, CanonicalizeError> {
        self.proofs.quantified_coercions(occurrence)
    }

    fn call_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<CallCoercions<'_>>, CanonicalizeError> {
        self.proofs.call_coercions(occurrence)
    }

    fn literal_cast(&self, occurrence: &Expr) -> Result<Option<&Expr>, CanonicalizeError> {
        self.proofs.literal_cast(occurrence)
    }

    fn identity_cast(&self, occurrence: &Expr) -> Result<bool, CanonicalizeError> {
        self.proofs.identity_cast(occurrence)
    }

    fn constructor_cast(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<&[Option<Conversion<'_>>]>, CanonicalizeError> {
        self.proofs.constructor_cast(occurrence)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sqlparser::parser::Parser;

    #[test]
    fn catalog_scalar_subquery_references_have_one_executable_spelling() {
        let database = ParserDB::parse::<PostgreSqlDialect>(
            r#"CREATE TABLE paper_shares (weight INT, "Weight" TEXT);"#,
        )
        .unwrap();
        let table = database
            .table_by_target(
                TargetName::new("paper_shares", false),
                IdentifierCase::AsWritten,
            )
            .unwrap()
            .unwrap();
        let canonical = |source| {
            let expression = Parser::new(&PostgreSqlDialect {})
                .try_with_sql(source)
                .unwrap()
                .parse_expr()
                .unwrap();
            canonical_expression(&expression, table, &database).unwrap()
        };
        assert_eq!(
            canonical("weight > (SELECT avg(weight) FROM paper_shares)"),
            canonical(
                "CAST(weight AS NUMERIC) > (SELECT avg(paper_shares.weight) AS avg FROM paper_shares)"
            ),
        );
    }

    #[test]
    fn shadowing_query_aliases_preserve_correlated_column_bindings() {
        let database = ParserDB::parse::<PostgreSqlDialect>(
            "CREATE TABLE paper_shares (weight INT); CREATE TABLE other_rows (id INT);",
        )
        .unwrap();
        let table = database
            .table_by_target(
                TargetName::new("paper_shares", false),
                IdentifierCase::AsWritten,
            )
            .unwrap()
            .unwrap();
        let parse = |source| {
            Parser::new(&PostgreSqlDialect {})
                .try_with_sql(source)
                .unwrap()
                .parse_expr()
                .unwrap()
        };
        let original = parse(
            "weight > (SELECT max(id) FROM other_rows AS paper_shares WHERE id < weight)
             AND weight < (SELECT max(weight) FROM paper_shares)",
        );
        let rendered = parse(&canonical_expression(&original, table, &database).unwrap());
        let bindings = |expression: &Expr| {
            let context = ExpressionContext::for_expression(
                expression,
                &ExpressionScope::Table(table),
                &database,
                IdentifierCase::AsWritten,
            )
            .unwrap();
            let mut bindings = Vec::new();
            let walked = sqlparser::ast::visit_expressions(expression, |occurrence| {
                if matches!(
                    occurrence,
                    Expr::Identifier(_) | Expr::CompoundIdentifier(_)
                ) {
                    let Some((ColumnDefinition::Base { table, column, .. }, binding)) =
                        context.reference(occurrence).unwrap()
                    else {
                        panic!("column reference must retain its binding");
                    };
                    bindings.push((
                        table.stored_table_name().into_owned(),
                        column.column_name().to_owned(),
                        binding.entry().map(|entry| entry.ordinal()),
                    ));
                }
                ControlFlow::<()>::Continue(())
            });
            assert!(walked.is_continue());
            bindings
        };
        assert_eq!(bindings(&original), bindings(&rendered));
    }
}
