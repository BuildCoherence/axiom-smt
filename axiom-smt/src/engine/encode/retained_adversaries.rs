#[test]
fn retained_direction_upgrade_nested_and_replay_valuations() {
    type Oracle = fn(bool, bool, bool) -> bool;
    let cases: &[(&str, Oracle)] = &[
        ("(and p q r)", |p, q, r| p && q && r),
        ("(or p q r)", |p, q, r| p || q || r),
        ("(=> p q r)", |p, q, r| !p || !q || r),
        ("(ite p q r)", |p, q, r| if p { q } else { r }),
        ("(not p)", |p, _, _| !p),
        ("(= p q r)", |p, q, r| p == q && q == r),
        ("(distinct p q)", |p, q, _| p != q),
        ("(distinct p q r)", |_, _, _| false),
        ("(xor p q r)", |p, q, r| p ^ q ^ r),
        ("(xor p q r p)", |_, q, r| q ^ r),
        ("(= p q r p)", |p, q, r| p == q && q == r),
        ("(and p (or q r))", |p, q, r| p && (q || r)),
        ("(or p (and q r))", |p, q, r| p || (q && r)),
        ("(ite (and p q) (not r) (or q r))", |p, q, r| {
            if p && q {
                !r
            } else {
                q || r
            }
        }),
        ("(=> (or p q) (and q r) (not p))", |p, q, r| !(p && q && r)),
        ("(and (or p q) (not (or p q)) r)", |_, _, _| false),
        ("(ite p q q)", |_, q, _| q),
        ("(ite true (and p q) r)", |p, q, _| p && q),
        ("(xor (and p q) (or q r) (not p))", |p, q, r| {
            (p && q) ^ (q || r) ^ !p
        }),
        ("(= (and p q) (or q r) (not p))", |p, q, r| {
            (p && q) == (q || r) && (q || r) != p
        }),
    ];
    for &(formula, oracle) in cases {
        for negative in [false, true] {
            let root = if negative {
                format!("(=> {formula} z)")
            } else {
                format!("(or z {formula})")
            };
            let (mut session, first, control) = prepared_script(&format!(
                "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const z Bool)(declare-fun g (Bool) Bool)(declare-fun h (Bool Bool Bool) Bool)(assert {root})(assert (h p q r))(check-sat)"));
            let mut owner = RetainedEngine::new(DisabledCertificateSink);
            retained_prepare(&mut owner, &first, &control);
            let dag = Dag::build(&first, &control).unwrap();
            let mut view = Encoder::<DisabledCertificateSink, &mut RetainedEngine>::view(
                &first, &dag, &mut owner,
            )
            .ok()
            .unwrap();
            view.encode_delta(&control).unwrap();
            drop(view);
            let (snapshot, control) =
                append_prepared(&mut session, &format!("(assert (g {formula}))(check-sat)"));
            let active = retained_prepare(&mut owner, &snapshot, &control);
            for replay in 0..3 {
                if replay == 1 {
                    owner.solver.remove_encoding_clauses_for_test(None);
                    for gate in &mut owner.gates {
                        gate.directions = BOTH;
                        gate.coverage = [None; 2];
                    }
                }
                let dag = Dag::build(&snapshot, &control).unwrap();
                let mut view = Encoder::<DisabledCertificateSink, &mut RetainedEngine>::view(
                    &snapshot, &dag, &mut owner,
                )
                .ok()
                .unwrap();
                view.encode_delta(&control).unwrap_or_else(|e| {
                    panic!("{formula}, negative {negative}, replay {replay}: {e:?}")
                });
                let g = (0..dag.len() as u32).find(|&id| matches!(dag.node(id).operator,Operator::Apply(d) if snapshot.declaration(d).unwrap().name=="g")).unwrap();
                let output = view.lit(dag.args(g)[0]);
                let inputs = ["p", "q", "r", "z"]
                    .map(|name| retained_literal(&dag, &snapshot, view.engine, name));
                for valuation in 0..8 {
                    let [p, q, r] = [0, 1, 2].map(|bit| valuation & (1 << bit) != 0);
                    let expected = oracle(p, q, r);
                    let mut pins = active.clone();
                    pins.extend(inputs.into_iter().zip([p, q, r, true]).map(|(lit, value)| {
                        if value {
                            lit
                        } else {
                            !lit
                        }
                    }));
                    pins.push(if expected { output } else { !output });
                    assert_eq!(
                        view.solver.solve(&pins, &mut || false),
                        SolveResult::Sat,
                        "{formula}, negative {negative}, replay {replay}, value {valuation}"
                    );
                    *pins.last_mut().unwrap() = if expected { !output } else { output };
                    assert_eq!(
                        view.solver.solve(&pins, &mut || false),
                        SolveResult::Unsat,
                        "{formula}, negative {negative}, replay {replay}, value {valuation}"
                    );
                }
                assert_eq!(view.solver.solve(&active, &mut || false), SolveResult::Sat);
                let values = view.ground_values();
                let mut candidate = view.into_candidate(&snapshot, values).unwrap();
                candidate.reconstruct(&snapshot).unwrap();
            }
        }
    }
}

#[test]
fn retained_invalid_transitive_recipe_rejects_before_parent_publication() {
    for corrupt_operand in [false, true] {
        let (_session,snapshot,control)=prepared_script("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-fun g (Bool) Bool)(assert (g (and p (or q r))))(check-sat)");
        let mut owner = RetainedEngine::new(DisabledCertificateSink);
        retained_prepare(&mut owner, &snapshot, &control);
        let dag = Dag::build(&snapshot, &control).unwrap();
        let mut view = Encoder::<DisabledCertificateSink, &mut RetainedEngine>::view(
            &snapshot, &dag, &mut owner,
        )
        .ok()
        .unwrap();
        view.encode_delta(&control).unwrap();
        let parent = (0..dag.len() as u32)
            .find(|&id| dag.node(id).operator == Operator::And)
            .unwrap();
        let child = (0..dag.len() as u32)
            .find(|&id| dag.node(id).operator == Operator::Or)
            .unwrap();
        let parent_key = dag.ir_id(parent);
        let child_key = dag.ir_id(child);
        for key in [parent_key, child_key] {
            let recipe = view.engine.recipes.get_mut(&key).unwrap();
            recipe.current_directions = 0;
            recipe.coverage = None;
            recipe.coverage_recipe = None;
        }
        if corrupt_operand {
            let gate = view.engine.projections[&child_key].gates.0;
            view.engine.gates[gate].operands[0] = !view.engine.gates[gate].operands[0];
        } else {
            view.engine
                .recipes
                .get_mut(&child_key)
                .unwrap()
                .prerequisites = Box::new([]);
        }
        let root = view.local_artifact;
        assert!(matches!(
            view.ensure_projection(parent_key, BOTH, root, &control),
            Err(EncodeAbort::Projection)
        ));
        assert!(view.engine.recipes[&parent_key].coverage.is_none());
    }
}

#[test]
fn retained_signed_direction_loss_valuations() {
    type Oracle = fn(bool, bool, bool) -> bool;
    let cases: &[(&str, Oracle)] = &[
        ("(or p q r)", |p, q, r| p || q || r),
        ("(=> p q r)", |p, q, r| !p || !q || r),
        ("(not (and p q))", |p, q, _| !(p && q)),
    ];
    for &(formula, oracle) in cases {
        for negative in [false, true] {
            let branch = if negative {
                format!("(not {formula})")
            } else {
                formula.to_owned()
            };
            let (_session,snapshot,control)=prepared_script(&format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const z Bool)(declare-fun h (Bool Bool Bool) Bool)(assert (ite z true {branch}))(assert (h p q r))(check-sat)"));
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut owner = RetainedEngine::new(DisabledCertificateSink);
            let active = retained_prepare(&mut owner, &snapshot, &control);
            for replay in 0..2 {
                if replay == 1 {
                    owner.solver.remove_encoding_clauses_for_test(None);
                }
                let mut view = Encoder::<DisabledCertificateSink, &mut RetainedEngine>::view(
                    &snapshot, &dag, &mut owner,
                )
                .ok()
                .unwrap();
                view.encode_delta(&control).unwrap();
                let branch_id = dag.args(dag.assertions[0])[2];
                let formula_id = if negative {
                    dag.args(branch_id)[0]
                } else {
                    branch_id
                };
                let output = view.lit(formula_id);
                let inputs = ["p", "q", "r", "z"]
                    .map(|name| retained_literal(&dag, &snapshot, view.engine, name));
                for valuation in 0..8 {
                    let [p, q, r] = [0, 1, 2].map(|bit| valuation & (1 << bit) != 0);
                    let expected = oracle(p, q, r);
                    let mut pins = active.clone();
                    pins.extend(inputs.into_iter().zip([p, q, r, true]).map(|(lit, value)| {
                        if value {
                            lit
                        } else {
                            !lit
                        }
                    }));
                    pins.push(if expected { output } else { !output });
                    assert_eq!(
                        view.solver.solve(&pins, &mut || false),
                        SolveResult::Sat,
                        "{formula}, negative {negative}, replay {replay}, value {valuation}"
                    );
                    if expected == negative {
                        *pins.last_mut().unwrap() = if expected { !output } else { output };
                        assert_eq!(
                            view.solver.solve(&pins, &mut || false),
                            SolveResult::Unsat,
                            "{formula}, negative {negative}, replay {replay}, value {valuation}"
                        );
                    }
                }
            }
        }
    }
}
