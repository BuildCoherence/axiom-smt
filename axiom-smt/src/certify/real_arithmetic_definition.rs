//! A real `ite` read as an opaque column. The node itself is the column, so
//! every admitted clause is valid over the original signature: a Farkas
//! conflict over it is a linear tautology for any column value, and the four
//! defining inequalities `(not c) or d <= a`, `(not c) or d >= a`,
//! `c or d <= b`, `c or d >= b` are the `ite`'s defining equalities, the
//! term-ite removal every SMT preprocessor uses.

use super::{
    Canonical, RealArithmeticContext, RealArithmeticRefusal, RealRelation, RealSource, SatClause,
    SatLiteral,
};
use crate::certify::real_eval::{RealNode, RealNodeKind, RealSort};

impl RealArithmeticContext {
    /// A real `ite` of three arguments with a Boolean condition that is not
    /// a literal and two different branches: the `ite`s the forms do not fold.
    pub(super) fn definitional(node: &RealNode, earlier: &[RealNode]) -> bool {
        node.kind == RealNodeKind::Itte
            && node.sort == RealSort::Real
            && node.args.len() == 3
            && node.args[1] != node.args[2]
            && usize::try_from(node.args[0])
                .ok()
                .and_then(|at| earlier.get(at))
                .is_some_and(|condition| {
                    condition.sort == RealSort::Boolean
                        && !matches!(condition.kind, RealNodeKind::BoolLiteral(_))
                })
    }

    fn definition_node(&self, ite: u32) -> Result<&RealNode, RealArithmeticRefusal> {
        let at = usize::try_from(ite).map_err(|_| RealArithmeticRefusal::SourceOutOfTable(ite))?;
        let node = self
            .nodes
            .get(at)
            .ok_or(RealArithmeticRefusal::SourceOutOfTable(ite))?;
        if !self.admitted(ite) {
            return Err(RealArithmeticRefusal::SourceUnreachable(ite));
        }
        if !Self::definitional(node, &self.nodes[..at]) {
            return Err(RealArithmeticRefusal::UnsupportedSource(ite));
        }
        Ok(node)
    }

    /// The row of one defining inequality: the column against the branch
    /// the flag selects, both forms read from the node table.
    pub(super) fn definition_canonical(
        &self,
        ite: u32,
        branch: bool,
        relation: RealRelation,
    ) -> Result<Canonical, RealArithmeticRefusal> {
        if !matches!(
            relation,
            RealRelation::LessEqual | RealRelation::GreaterEqual
        ) {
            return Err(RealArithmeticRefusal::UnsupportedSource(ite));
        }
        let node = self.definition_node(ite)?;
        let form = |at: u32| {
            usize::try_from(at)
                .ok()
                .and_then(|at| self.forms.get(at))
                .and_then(Option::as_ref)
                .ok_or(RealArithmeticRefusal::UnsupportedSource(at))
        };
        let selected = node.args[if branch { 1 } else { 2 }];
        Ok(Self::canonical(form(ite)?, relation, form(selected)?))
    }

    /// One defining clause: `c` the literal of the condition node, `e` bound
    /// here to its definitional source, the clause exactly `[not c, e]` for
    /// the true branch and `[c, e]` for the false branch.
    pub(super) fn check_definition(
        &mut self,
        node: u32,
        branch: bool,
        relation: RealRelation,
        condition: SatLiteral,
        bound: SatLiteral,
        clause: &SatClause,
    ) -> Result<SatClause, RealArithmeticRefusal> {
        let condition_node = self
            .definition_node(node)
            .map_err(|_| RealArithmeticRefusal::BooleanStepMismatch)?
            .args[0];
        if !self.boolean_matches(condition_node, condition) || condition.variable == bound.variable
        {
            return Err(RealArithmeticRefusal::BooleanStepMismatch);
        }
        let expected = [
            if branch {
                Self::invert(condition)
            } else {
                condition
            },
            bound,
        ];
        if clause.as_ref() != expected {
            return Err(RealArithmeticRefusal::BooleanStepMismatch);
        }
        let source = RealSource::Definition {
            ite: node,
            branch,
            relation,
        };
        self.bind_atom(source, bound)?;
        Ok(clause.clone())
    }
}
