use super::{
    Clause, RealArithmeticContext, RealArithmeticRefusal, RealBooleanStep, RealSort, SatClause,
    SatLiteral,
};
use crate::certify::real_eval::RealNodeKind;

impl RealArithmeticContext {
    pub(super) fn invert(literal: SatLiteral) -> SatLiteral {
        SatLiteral {
            positive: !literal.positive,
            ..literal
        }
    }

    fn expected_gate(
        kind: RealNodeKind,
        output: SatLiteral,
        args: &[SatLiteral],
        control: &crate::check_control::CheckControl,
    ) -> Result<Vec<SatClause>, RealArithmeticRefusal> {
        let neg = Self::invert;
        let clauses: Vec<Vec<SatLiteral>> = match kind {
            RealNodeKind::BoolLiteral(value) if args.is_empty() => {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                vec![vec![if value { output } else { neg(output) }]]
            }
            RealNodeKind::Variable(_) if args.is_empty() => {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                Vec::new()
            }
            RealNodeKind::Not if args.len() == 1 => {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                Vec::new()
            }
            RealNodeKind::And => {
                let mut clauses: Vec<_> = Vec::new();
                for &arg in args {
                    control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                    clauses.push(vec![neg(output), arg]);
                }
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                clauses.push(
                    std::iter::once(output)
                        .chain(args.iter().copied().map(neg))
                        .collect(),
                );
                clauses
            }
            RealNodeKind::Or => {
                let mut clauses: Vec<_> = Vec::new();
                for &arg in args {
                    control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                    clauses.push(vec![output, neg(arg)]);
                }
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                clauses.push(
                    std::iter::once(neg(output))
                        .chain(args.iter().copied())
                        .collect(),
                );
                clauses
            }
            RealNodeKind::Implies if args.len() == 2 => {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                let (a, b) = (args[0], args[1]);
                vec![
                    vec![output, a],
                    vec![output, neg(b)],
                    vec![neg(output), neg(a), b],
                ]
            }
            RealNodeKind::Xor | RealNodeKind::Distinct if args.len() == 2 => {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                let (a, b) = (args[0], args[1]);
                vec![
                    vec![neg(output), a, b],
                    vec![neg(output), neg(a), neg(b)],
                    vec![output, neg(a), b],
                    vec![output, a, neg(b)],
                ]
            }
            RealNodeKind::Equal if args.len() == 2 => {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                let (a, b) = (args[0], args[1]);
                vec![
                    vec![neg(output), a, neg(b)],
                    vec![neg(output), neg(a), b],
                    vec![output, a, b],
                    vec![output, neg(a), neg(b)],
                ]
            }
            RealNodeKind::Itte if args.len() == 3 => {
                control.poll().map_err(RealArithmeticRefusal::Stopped)?;
                let (c, t, e) = (args[0], args[1], args[2]);
                vec![
                    vec![neg(c), neg(output), t],
                    vec![neg(c), output, neg(t)],
                    vec![c, neg(output), e],
                    vec![c, output, neg(e)],
                ]
            }
            _ => return Err(RealArithmeticRefusal::BooleanStepMismatch),
        };
        Ok(clauses.into_iter().map(Vec::into_boxed_slice).collect())
    }

    pub(crate) fn check_boolean_step(
        &mut self,
        step: &RealBooleanStep,
    ) -> Result<Box<[Clause]>, RealArithmeticRefusal> {
        self.control
            .poll()
            .map_err(RealArithmeticRefusal::Stopped)?;
        let actual = match step {
            RealBooleanStep::Gate {
                node,
                output,
                arguments,
                clauses,
            } => {
                let source = self
                    .nodes
                    .get(
                        usize::try_from(*node)
                            .map_err(|_| RealArithmeticRefusal::SourceOutOfTable(*node))?,
                    )
                    .ok_or(RealArithmeticRefusal::SourceOutOfTable(*node))?;
                if !self.admitted(*node)
                    || source.sort != RealSort::Boolean
                    || source.args.len() != arguments.len()
                {
                    return Err(RealArithmeticRefusal::BooleanStepMismatch);
                }
                for (&argument_node, &argument) in source.args.iter().zip(arguments.iter()) {
                    self.control
                        .poll()
                        .map_err(RealArithmeticRefusal::Stopped)?;
                    if !self.boolean_matches(argument_node, argument)
                        || self.nodes[usize::try_from(argument_node).expect("arguments checked")]
                            .sort
                            != RealSort::Boolean
                    {
                        return Err(RealArithmeticRefusal::BooleanStepMismatch);
                    }
                }
                if source.kind == RealNodeKind::Not {
                    if arguments.len() != 1 || *output != Self::invert(arguments[0]) {
                        return Err(RealArithmeticRefusal::BooleanStepMismatch);
                    }
                } else {
                    if self.bindings.contains_key(&output.variable) {
                        return Err(RealArithmeticRefusal::BooleanBinding);
                    }
                    for argument in arguments.iter() {
                        self.control
                            .poll()
                            .map_err(RealArithmeticRefusal::Stopped)?;
                        if argument.variable == output.variable {
                            return Err(RealArithmeticRefusal::BooleanBinding);
                        }
                    }
                    if self
                        .boolean_bindings
                        .get(&output.variable)
                        .is_some_and(|held| held.iter().any(|&old| old != (*node, output.positive)))
                    {
                        return Err(RealArithmeticRefusal::BooleanBinding);
                    }
                }
                let expected = Self::expected_gate(source.kind, *output, arguments, &self.control)?;
                if expected.as_slice() != clauses.as_ref() {
                    return Err(RealArithmeticRefusal::BooleanStepMismatch);
                }
                self.record_boolean(*node, *output);
                clauses.to_vec()
            }
            RealBooleanStep::Assertion {
                position,
                literal,
                clause,
            }
            | RealBooleanStep::Assumption {
                position,
                literal,
                clause,
            }
            | RealBooleanStep::Lemma {
                position,
                literal,
                clause,
            } => {
                let roots = match step {
                    RealBooleanStep::Assertion { .. } => &self.roots.assertions,
                    RealBooleanStep::Assumption { .. } => &self.roots.assumptions,
                    _ => &self.lemmas,
                };
                let root = roots
                    .get(*position)
                    .ok_or(RealArithmeticRefusal::RootMismatch)?;
                if root.position != *position
                    || !self.boolean_matches(root.node, *literal)
                    || clause.as_ref() != [*literal]
                {
                    return Err(RealArithmeticRefusal::RootMismatch);
                }
                if matches!(step, RealBooleanStep::Lemma { .. }) {
                    let node = root.node;
                    self.earn_lemma(node)?;
                }
                vec![clause.clone()]
            }
            RealBooleanStep::Definition {
                node,
                branch,
                relation,
                condition,
                bound,
                clause,
            } => {
                vec![self.check_definition(*node, *branch, *relation, *condition, *bound, clause)?]
            }
        };
        Ok(actual
            .into_iter()
            .map(|clause| {
                clause
                    .iter()
                    .map(|literal| super::Literal {
                        atom: super::AtomRef::SatVariable(literal.variable),
                        positive: literal.positive,
                    })
                    .collect()
            })
            .collect())
    }
}
