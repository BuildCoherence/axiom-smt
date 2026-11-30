use super::*;

fn unused(body: &Formula, binders: usize, control: &CheckControl) -> Result<bool, String> {
    let mut todo = collected([(body, 0usize)], control)?;
    while let Some((formula, cutoff)) = todo.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        match formula {
            Formula::Bound { index, .. }
                if (*index as usize) >= cutoff && (*index as usize) - cutoff < binders =>
            {
                return Ok(false);
            }
            Formula::Ground { arguments, .. } => {
                reserve(&mut todo, arguments.len(), control)?;
                todo.extend(arguments.iter().map(|argument| (argument, cutoff)));
            }
            Formula::Forall { binders, body } => {
                reserve(&mut todo, 1, control)?;
                todo.push((body, cutoff + binders.len()));
            }
            _ => {}
        }
    }
    Ok(true)
}

pub(super) fn instantiate(
    transport: &mut Transport,
    lowering: &mut Lowering,
    next: &mut usize,
    control: &CheckControl,
) -> Result<(), String> {
    while *next < lowering.atom_count() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let atom = *next;
        *next += 1;
        let entry = &lowering.atoms()[atom];
        if !unused(&entry.body, entry.binders.len(), control)? {
            continue;
        }
        let mut tuple = Vec::new();
        reserve(&mut tuple, entry.binders.len(), control)?;
        for &sort in &entry.binders {
            control.poll().map_err(|e| format!("{e:?}"))?;
            tuple.push(if transport.ty(sort)? == Ty::Boolean {
                Formula::Ground {
                    operator: Operator::BoolConst(false),
                    sort,
                    arguments: Box::new([]),
                }
            } else {
                transport.number(Rational::new(), sort)?
            });
        }
        match lowering.instantiate_with(AtomId(atom as u32), &tuple, INSTANCE_LIMIT, control) {
            Ok(()) => {}
            Err(Incomplete::Budget | Incomplete::Lemmas) => break,
            Err(error) => return Err(format!("{error:?}")),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn control() -> Rc<CheckControl> {
        Rc::new(CheckControl::new(&CheckLimits::default()))
    }

    #[test]
    fn nested_indices_distinguish_unused_and_outer_binders() {
        let transport =
            Transport::capture("(set-logic QF_LRA)(assert true)", false, &control()).unwrap();
        let sort = transport.real_sort;
        for (index, expected) in [(0, true), (1, false), (2, true)] {
            let formula = Formula::Forall {
                binders: vec![sort].into(),
                body: Box::new(Formula::Bound { index, sort }),
            };
            assert_eq!(unused(&formula, 1, &control()).unwrap(), expected);
        }
    }

    #[test]
    fn unused_instances_replay_against_original_quantifiers() {
        for integer in [false, true] {
            let sort = if integer { "Int" } else { "Real" };
            let logic = if integer { "QF_LIA" } else { "QF_LRA" };
            let source = format!(
                "(set-logic {logic})(assert (forall ((x {sort})) (exists ((y {sort})) false)))"
            );
            let control = control();
            let receipt = check(&source, integer, control).unwrap().unwrap();
            assert!(receipt.matches(&source));
        }
    }

    #[test]
    fn unused_prefixes_close_beyond_the_fallback_round_limit() {
        for integer in [false, true] {
            let sort = if integer { "Int" } else { "Real" };
            let logic = if integer { "QF_LIA" } else { "QF_LRA" };
            let mut body = String::from("false");
            for index in 0..ROUND_LIMIT * 2 {
                let quantifier = if index % 2 == 0 { "forall" } else { "exists" };
                body = format!("({quantifier} ((x{index} {sort})) {body})");
            }
            let source = format!("(set-logic {logic})(assert {body})");
            let receipt = check(&source, integer, control()).unwrap().unwrap();
            assert!(receipt.matches(&source));
        }
    }

    #[test]
    fn unused_outer_binders_do_not_erase_inner_counterexamples() {
        let source = "(set-logic QF_LRA)(assert (forall ((x Real)) (forall ((y Real)) (> y 0))))";
        let control = control();
        let receipt = check(source, false, control).unwrap().unwrap();
        assert!(receipt.matches(source));
        assert!(checker::sat::check(
            source,
            false,
            ScriptModel::from_constants(Vec::new()),
            self::control()
        )
        .is_none());
    }

    #[test]
    fn an_exhausted_proposal_budget_still_decides_the_committed_ground_prefix() {
        let source = "(set-logic QF_LIA)(declare-const a Int)(assert (forall ((x Int)) (= a 0)))(assert (forall ((y Int)) (= a 1)))(assert false)";
        let control = control();
        let mut transport = Transport::capture(source, true, &control).unwrap();
        let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
        lowering.limit_lemmas(3);
        lowering.skolemize_all(&control).unwrap();
        assert_eq!(lowering.lemmas().len(), 2);
        instantiate(&mut transport, &mut lowering, &mut 0, &control).unwrap();
        assert_eq!(lowering.lemmas().len(), 3);
        assert!(finish(&transport, &lowering, true, &control).unwrap().0);
        let steps = lowering
            .certificate_with(&transport.snapshot, checker::NODE_BUDGET as u64, &control)
            .unwrap();
        assert!(checker::check(&transport, steps, control)
            .unwrap()
            .unwrap()
            .refutes(&transport.snapshot));
    }

    #[test]
    fn unused_scan_polls_cancellation() {
        let token = crate::query::CancellationToken::new();
        token.cancel();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..Default::default()
        });
        let body = Formula::Atom(AtomId(0));
        assert!(unused(&body, 1, &control).is_err());
    }
}
