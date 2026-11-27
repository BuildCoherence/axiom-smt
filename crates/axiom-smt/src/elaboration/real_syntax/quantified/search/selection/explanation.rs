use super::*;

pub(in super::super) fn truth(
    transport: &Transport,
    formula: &Formula,
    model: &Counterexample,
    control: &CheckControl,
    depth: usize,
) -> Option<bool> {
    poll(control, depth).ok()?;
    let value = |name: String| match model.value(&name)? {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    };
    match formula {
        Formula::Atom(atom) => return value(format!("q{}", atom.0)),
        Formula::Witness { symbol, .. } => return value(format!("k{symbol}")),
        Formula::Ground {
            operator: Operator::BoolConst(value),
            ..
        } => return Some(*value),
        Formula::Ground {
            operator: Operator::Apply(declaration),
            ..
        } => {
            if let Some(Meaning::Variable(id, _)) = transport.meanings.get(declaration) {
                return value(format!("v{id}"));
            }
        }
        _ => {}
    }
    let Formula::Ground { arguments, .. } = formula else {
        return None;
    };
    let child = |index| truth(transport, &arguments[index], model, control, depth + 1);
    match operation(transport, formula)? {
        Op::True => Some(true),
        Op::False => Some(false),
        Op::Not if arguments.len() == 1 => Some(!child(0)?),
        op @ (Op::And | Op::Or) => {
            let conjunction = op == Op::And;
            let mut unknown = false;
            for argument in arguments {
                match truth(transport, argument, model, control, depth + 1) {
                    Some(value) if value != conjunction => return Some(value),
                    None => unknown = true,
                    _ => {}
                }
            }
            (!unknown).then_some(conjunction)
        }
        Op::Implies if arguments.len() >= 2 => {
            let mut unknown = false;
            for i in 0..arguments.len() {
                match child(i) {
                    Some(value) if value == (i + 1 == arguments.len()) => return Some(true),
                    None => unknown = true,
                    _ => {}
                }
            }
            (!unknown).then_some(false)
        }
        Op::Xor => {
            let mut parity = false;
            for i in 0..arguments.len() {
                parity ^= child(i)?;
            }
            Some(parity)
        }
        Op::Ite if arguments.len() == 3 => child(if child(0)? { 1 } else { 2 }),
        op @ (Op::Equal | Op::Distinct) if arguments.len() >= 2 => {
            let values = collected((0..arguments.len()).map(child), control).ok()?;
            if values[0].is_some() {
                for i in 0..arguments.len() {
                    let left = values[i]?;
                    for value in &values[i + 1..] {
                        poll(control, depth).ok()?;
                        if (left == (*value)?) != (op == Op::Equal) {
                            return Some(false);
                        }
                    }
                }
            } else {
                let values = collected(
                    arguments.iter().map(|argument| {
                        number(argument, transport, Some(model), control, depth + 1)
                    }),
                    control,
                )
                .ok()?;
                for i in 0..values.len() {
                    let left = values[i].as_ref()?;
                    for value in &values[i + 1..] {
                        poll(control, depth).ok()?;
                        if (left == value.as_ref()?) != (op == Op::Equal) {
                            return Some(false);
                        }
                    }
                }
            }
            Some(true)
        }
        op @ (Op::Lt | Op::Leq | Op::Gt | Op::Geq) => {
            for pair in arguments.windows(2) {
                let left = number(&pair[0], transport, Some(model), control, depth + 1)?;
                let right = number(&pair[1], transport, Some(model), control, depth + 1)?;
                let satisfied = match op {
                    Op::Lt => left < right,
                    Op::Leq => left <= right,
                    Op::Gt => left > right,
                    _ => left >= right,
                };
                if !satisfied {
                    return Some(false);
                }
            }
            Some(true)
        }
        _ => None,
    }
}

pub(in super::super) fn units(
    transport: &Transport,
    roots: &[Formula],
    atoms: usize,
    control: &CheckControl,
) -> Result<Option<Counterexample>, String> {
    let mut assignments = collected(std::iter::repeat_n(None, atoms), control)?;
    let mut todo = collected(roots.iter(), control)?;
    while let Some(formula) = todo.pop() {
        poll(control, 0)?;
        let assignment = match formula {
            Formula::Atom(atom) => Some((atom.0 as usize, true)),
            Formula::Ground { arguments, .. } => match operation(transport, formula) {
                Some(Op::And) => {
                    reserve(&mut todo, arguments.len(), control)?;
                    todo.extend(arguments);
                    None
                }
                Some(Op::Not) => match arguments.as_ref() {
                    [Formula::Atom(atom)] => Some((atom.0 as usize, false)),
                    _ => None,
                },
                Some(Op::Equal) => match arguments.as_ref() {
                    [Formula::Atom(atom), Formula::Ground {
                        operator: Operator::BoolConst(value),
                        ..
                    }]
                    | [Formula::Ground {
                        operator: Operator::BoolConst(value),
                        ..
                    }, Formula::Atom(atom)] => Some((atom.0 as usize, *value)),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        if let Some((atom, value)) = assignment {
            let slot = assignments.get_mut(atom).ok_or("unbound quantifier atom")?;
            if slot.is_some_and(|old| old != value) {
                return Ok(None);
            }
            *slot = Some(value);
        }
    }
    let mut constants = Vec::new();
    for (atom, value) in assignments.into_iter().enumerate() {
        if let Some(value) = value {
            reserve(&mut constants, 1, control)?;
            constants.push((format!("q{atom}"), "Bool", value.to_string()));
        }
    }
    Ok((!constants.is_empty()).then(|| Counterexample {
        model: ScriptModel::from_constants(constants),
        names: None,
        literals: Vec::new(),
    }))
}

fn comparison(transport: &Transport, formula: &Formula) -> bool {
    operation(transport, formula).is_some_and(|op| {
        matches!(
            op,
            Op::Lt | Op::Leq | Op::Gt | Op::Geq | Op::Equal | Op::Distinct
        )
    })
}

fn push(
    transport: &Transport,
    formula: &Formula,
    positive: bool,
    result: &mut Vec<Formula>,
    control: &CheckControl,
) -> Result<(), String> {
    let formula = formula.copy_with(control).map_err(|e| format!("{e:?}"))?;
    reserve(result, 1, control)?;
    result.push(if positive {
        formula
    } else {
        Formula::Ground {
            operator: Operator::Not,
            sort: transport.session.bool_sort(),
            arguments: collected([formula], control)?.into(),
        }
    });
    Ok(())
}

fn all(
    transport: &Transport,
    formula: &Formula,
    model: &Counterexample,
    result: &mut Vec<Formula>,
    control: &CheckControl,
) -> Result<(), String> {
    let mut todo = collected([formula], control)?;
    while let Some(formula) = todo.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if comparison(transport, formula) {
            push(
                transport,
                formula,
                truth(transport, formula, model, control, 0).unwrap_or(true),
                result,
                control,
            )?;
        }
        match formula {
            Formula::Ground { arguments, .. } => {
                reserve(&mut todo, arguments.len(), control)?;
                todo.extend(arguments);
            }
            Formula::Forall { body, .. } => {
                reserve(&mut todo, 1, control)?;
                todo.push(body);
            }
            _ => {}
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn explain(
    transport: &Transport,
    formula: &Formula,
    desired: bool,
    model: &Counterexample,
    result: &mut Vec<Formula>,
    control: &CheckControl,
    depth: usize,
) -> Result<(), String> {
    poll(control, depth)?;
    let Formula::Ground { arguments, .. } = formula else {
        return all(transport, formula, model, result, control);
    };
    let op = operation(transport, formula);
    match op {
        Some(Op::Not) if arguments.len() == 1 => explain(
            transport,
            &arguments[0],
            !desired,
            model,
            result,
            control,
            depth + 1,
        ),
        Some(op @ (Op::And | Op::Or)) => {
            if desired == (op == Op::And) {
                for argument in arguments {
                    explain(
                        transport,
                        argument,
                        desired,
                        model,
                        result,
                        control,
                        depth + 1,
                    )?;
                }
                Ok(())
            } else if let Some(argument) = arguments.iter().find(|argument| {
                truth(transport, argument, model, control, depth + 1) == Some(desired)
            }) {
                explain(
                    transport,
                    argument,
                    desired,
                    model,
                    result,
                    control,
                    depth + 1,
                )
            } else {
                all(transport, formula, model, result, control)
            }
        }
        Some(Op::Implies) if arguments.len() >= 2 => {
            if desired {
                if let Some((index, argument)) =
                    arguments.iter().enumerate().find(|(i, argument)| {
                        truth(transport, argument, model, control, depth + 1)
                            == Some(*i + 1 == arguments.len())
                    })
                {
                    explain(
                        transport,
                        argument,
                        index + 1 == arguments.len(),
                        model,
                        result,
                        control,
                        depth + 1,
                    )
                } else {
                    all(transport, formula, model, result, control)
                }
            } else {
                for (index, argument) in arguments.iter().enumerate() {
                    explain(
                        transport,
                        argument,
                        index + 1 != arguments.len(),
                        model,
                        result,
                        control,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
        }
        Some(Op::Ite) if arguments.len() == 3 => {
            if let Some(condition) = truth(transport, &arguments[0], model, control, depth + 1) {
                explain(
                    transport,
                    &arguments[0],
                    condition,
                    model,
                    result,
                    control,
                    depth + 1,
                )?;
                explain(
                    transport,
                    &arguments[if condition { 1 } else { 2 }],
                    desired,
                    model,
                    result,
                    control,
                    depth + 1,
                )
            } else {
                all(transport, formula, model, result, control)
            }
        }
        Some(Op::Xor | Op::Equal | Op::Distinct)
            if arguments.iter().all(|argument| {
                truth(transport, argument, model, control, depth + 1).is_some()
            }) =>
        {
            for argument in arguments {
                let value = truth(transport, argument, model, control, depth + 1)
                    .ok_or("missing Boolean selection value")?;
                explain(
                    transport,
                    argument,
                    value,
                    model,
                    result,
                    control,
                    depth + 1,
                )?;
            }
            Ok(())
        }
        _ if comparison(transport, formula) => push(transport, formula, desired, result, control),
        _ => all(transport, formula, model, result, control),
    }
}

pub(super) fn literals(
    transport: &Transport,
    formula: &Formula,
    desired: bool,
    model: &Counterexample,
    control: &CheckControl,
) -> Result<Vec<Formula>, String> {
    let mut result = Vec::new();
    explain(transport, formula, desired, model, &mut result, control, 0)?;
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;

    fn fixture(body: &str) -> (Transport, Formula, Counterexample, Rc<CheckControl>) {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let source = format!("(set-logic QF_LRA)(declare-const a Real)(declare-const b Real)(declare-const p Bool)(declare-const r Bool)(assert {body})");
        let transport = Transport::capture(&source, false, &control).unwrap();
        let lowering = Lowering::of_query(&transport.snapshot).unwrap();
        let formula = lowering.roots()[0].clone();
        let model = Counterexample {
            model: ScriptModel::from_constants(vec![
                ("v0".into(), "Real", "2.0".into()),
                ("v1".into(), "Real", "5.0".into()),
                ("v2".into(), "Bool", "true".into()),
                ("v3".into(), "Bool", "false".into()),
                ("q0".into(), "Bool", "true".into()),
            ]),
            names: None,
            literals: Vec::new(),
        };
        (transport, formula, model, control)
    }

    #[test]
    fn nary_division_does_not_imply_a_false_equality() {
        let (transport, formula, model, control) = fixture("(= (/ 8.0 2.0 2.0) 4.0)");
        assert_eq!(truth(&transport, &formula, &model, &control, 0), None);
    }

    #[test]
    fn sufficient_cubes_preserve_boolean_polarity_and_selected_branches() {
        for (body, desired, expected) in [
            ("(and (< a b) (> a b))", false, vec!["(not (> v0 v1))"]),
            ("(or (< a b) (> a b))", true, vec!["(< v0 v1)"]),
            (
                "(or (> a b) (= a b))",
                false,
                vec!["(not (> v0 v1))", "(not (= v0 v1))"],
            ),
            (
                "(and (< a b) (not (> a b)))",
                true,
                vec!["(< v0 v1)", "(not (> v0 v1))"],
            ),
            ("(=> (> a b) (= a b))", true, vec!["(not (> v0 v1))"]),
            (
                "(=> (< a b) (> a b))",
                false,
                vec!["(< v0 v1)", "(not (> v0 v1))"],
            ),
            (
                "(xor (< a b) (> a b))",
                true,
                vec!["(< v0 v1)", "(not (> v0 v1))"],
            ),
            (
                "(= (< a b) (not (> a b)))",
                true,
                vec!["(< v0 v1)", "(not (> v0 v1))"],
            ),
            (
                "(distinct (< a b) (> a b))",
                true,
                vec!["(< v0 v1)", "(not (> v0 v1))"],
            ),
            (
                "(ite (< a b) (>= b a) (> a b))",
                true,
                vec!["(< v0 v1)", "(>= v1 v0)"],
            ),
            ("(or p (< a b))", true, vec![]),
            ("(and p (or r (> a b)))", false, vec!["(not (> v0 v1))"]),
            ("(distinct a b 7)", true, vec!["(distinct v0 v1 7.0)"]),
            ("(< a b 7)", true, vec!["(< v0 v1 7.0)"]),
        ] {
            let (transport, formula, model, control) = fixture(body);
            assert_eq!(
                truth(&transport, &formula, &model, &control, 0),
                Some(desired),
                "{body}"
            );
            let literals = literals(&transport, &formula, desired, &model, &control).unwrap();
            let printed = literals
                .iter()
                .map(|formula| term(&transport, formula, 0, &mut Vec::new(), &control).unwrap())
                .collect::<Vec<_>>();
            assert_eq!(printed, expected, "{body}");
        }
    }

    #[test]
    fn active_quantified_atoms_hide_irrelevant_skolem_comparisons() {
        let (transport, formula, model, control) = fixture("(< a b)");
        let root = Formula::Ground {
            operator: Operator::Or,
            sort: transport.session.bool_sort(),
            arguments: vec![Formula::Atom(AtomId(0)), formula.clone()].into(),
        };
        assert!(literals(&transport, &root, true, &model, &control)
            .unwrap()
            .is_empty());
        let model = Counterexample {
            model: ScriptModel::from_constants(vec![
                ("q0".into(), "Bool", "false".into()),
                ("v0".into(), "Real", "2.0".into()),
                ("v1".into(), "Real", "5.0".into()),
            ]),
            names: None,
            literals: Vec::new(),
        };
        assert_eq!(
            literals(&transport, &root, true, &model, &control).unwrap(),
            vec![formula]
        );
    }

    #[test]
    fn asserted_units_keep_quantifier_assignments_and_ignore_unforced_branches() {
        let (transport, formula, _, control) = fixture("(< a b)");
        let boolean = transport.session.bool_sort();
        let node = |operator, arguments: Vec<Formula>| Formula::Ground {
            operator,
            sort: boolean,
            arguments: arguments.into(),
        };
        let literal = |value| node(Operator::BoolConst(value), Vec::new());
        let q0 = Formula::Atom(AtomId(0));
        let q1 = Formula::Atom(AtomId(1));
        let conjunction = node(
            Operator::And,
            vec![
                q0.clone(),
                node(Operator::Equal, vec![q1.clone(), literal(false)]),
            ],
        );
        let model = units(&transport, &[conjunction], 2, &control)
            .unwrap()
            .unwrap();
        assert_eq!(model.value("q0"), Some("true"));
        assert_eq!(model.value("q1"), Some("false"));
        let skolem = node(Operator::Or, vec![q0.clone(), formula]);
        assert_eq!(truth(&transport, &skolem, &model, &control, 0), Some(true));
        assert!(units(
            &transport,
            &[node(Operator::Or, vec![q0.clone(), q1])],
            2,
            &control
        )
        .unwrap()
        .is_none());
        assert!(units(
            &transport,
            &[q0.clone(), node(Operator::Not, vec![q0.clone()])],
            2,
            &control
        )
        .unwrap()
        .is_none());
        let model = units(
            &transport,
            &[node(Operator::Equal, vec![literal(true), q0.clone()])],
            2,
            &control,
        )
        .unwrap()
        .unwrap();
        assert_eq!(model.value("q0"), Some("true"));
        let model = units(&transport, &[node(Operator::Not, vec![q0])], 2, &control)
            .unwrap()
            .unwrap();
        assert_eq!(model.value("q0"), Some("false"));
        assert!(units(&transport, &[Formula::Atom(AtomId(2))], 2, &control).is_err());
    }

    #[test]
    fn unknown_values_keep_the_existing_comparison_traversal() {
        let (transport, formula, _, control) = fixture("(or (< a b) (> a b))");
        let model = Counterexample {
            model: ScriptModel::from_constants(Vec::new()),
            names: None,
            literals: Vec::new(),
        };
        assert_eq!(truth(&transport, &formula, &model, &control, 0), None);
        assert_eq!(
            literals(&transport, &formula, true, &model, &control)
                .unwrap()
                .len(),
            2
        );
        let token = crate::query::CancellationToken::new();
        token.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        assert!(literals(&transport, &formula, true, &model, &stopped).is_err());
    }
}
