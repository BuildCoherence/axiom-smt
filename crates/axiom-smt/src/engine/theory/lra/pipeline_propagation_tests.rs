use super::*;
use crate::certify::lra_farkas::LraFarkasRefusal;
use crate::engine::lit::LBool;
use crate::engine::theory::{Theory, TheoryCtx, TheoryRequests, TheoryWitnessEvidence};
use crate::query::CheckLimits;

type Problem = crate::engine::lra::atoms::loop_tests::Problem;

fn fixture(line: &str, enabled: bool) -> (Problem, Prepared<Lemma>, Rc<CheckControl>) {
    fixture_with_integer(line, enabled, false)
}

fn fixture_with_integer(
    line: &str,
    enabled: bool,
    integer: bool,
) -> (Problem, Prepared<Lemma>, Rc<CheckControl>) {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(line);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = if integer {
        super::super::integer_join::input(&problem, &control, true, 16)
            .unwrap_or_else(|_| panic!("integer input must lower"))
    } else {
        super::super::tests::node_input(&problem)
    };
    let mut sources = input.boolean_nodes.clone();
    sources.extend(checked::source_nodes(&input, &control).unwrap());
    let assertions: Vec<_> = problem
        .assertions
        .iter()
        .map(|&at| input.boolean_nodes[at])
        .collect();
    let constants: Vec<_> = input
        .variables
        .iter()
        .enumerate()
        .map(|(at, &node)| DeclaredConstant {
            name: format!("x{at}"),
            node,
            sort: input.real,
        })
        .collect();
    let (prepared, encoded) = prepare_with_mode(
        Encoding::Problem(&problem),
        input,
        &constants,
        OriginalRoots {
            assertions: &assertions,
            assumptions: &[],
            sources: &sources,
            lemmas: &[],
        },
        control.clone(),
        100_000,
        Lemma,
        runtime::Search::LeastFill(None),
        enabled,
    )
    .unwrap();
    assert!(encoded.is_ok());
    (problem, prepared, control)
}

fn evidence(
    line: &str,
    sources: &[usize],
    target_index: usize,
) -> (Prepared<Lemma>, RealArithmeticEvidence, Vec<Lit>) {
    evidence_with_integer(line, sources, target_index, false)
}

fn evidence_with_integer(
    line: &str,
    sources: &[usize],
    target_index: usize,
    integer: bool,
) -> (Prepared<Lemma>, RealArithmeticEvidence, Vec<Lit>) {
    let (_, mut prepared, _) = fixture_with_integer(line, false, integer);
    let plugin = prepared
        .solver
        .theory_mut()
        .arithmetic_mut(super::super::ARITHMETIC);
    let target = plugin.prepared[&plugin.input.atoms[target_index].0];
    let mut premises = Vec::new();
    let mut physical = vec![plugin.physical(target)];
    for &at in sources {
        let local = plugin.prepared[&plugin.input.atoms[at].0];
        plugin.solver.assert(local).unwrap();
        physical.push(!plugin.physical(local));
        let bound = (0..plugin.solver.table().bound_count())
            .map(|tag| plugin.solver.table().bound(tag as u32).unwrap())
            .find(|bound| bound.literal == local)
            .unwrap();
        premises.push((bound.tag, rational(1)));
    }
    let negative = (0..plugin.solver.table().bound_count())
        .map(|tag| plugin.solver.table().bound(tag as u32).unwrap())
        .find(|bound| bound.literal == target.complement())
        .unwrap();
    premises.push((negative.tag, rational(1)));
    let mut checked = plugin.checked.take().unwrap();
    let evidence = checked
        .propagation(plugin, target, &premises, &physical)
        .unwrap();
    plugin.checked = Some(checked);
    (prepared, evidence, physical)
}

fn check(
    prepared: &mut Prepared<Lemma>,
    evidence: &RealArithmeticEvidence,
    clause: &[Lit],
) -> Result<(), RealArithmeticRefusal> {
    prepared.solver.with_artifacts_and_certificate(|_, sink| {
        sink.drain().unwrap();
        sink.mode.0.check(evidence, &checked::clause(clause))
    })
}

#[test]
fn checked_bound_propagation_rejects_invalid_implications() {
    let cases = [
        ("weak\tbound\t2\tL:1,0:0:0,0:3;l:1,0:0:0,0:3\ta,0;a,1\t0,1\tsat", vec![0], 1),
        ("row\tbound\t2\tL:1,0:0:0,0:2;L:0,1:0:0,0:3;l:1,1:0:0,0:5\ta,0;a,1;a,2\t0,1,2\tsat", vec![0,1], 2),
        ("negative\tbound\t2\tL:-2,0:0:0,0:-6;g:1,0:0:0,0:3\ta,0;a,1\t0,1\tsat", vec![0], 1),
        ("negative_row\tbound\t2\tL:1,0:0:0,0:2;G:0,1:0:0,0:3;l:1,-1:0:0,0:-1\ta,0;a,1;a,2\t0,1,2\tsat", vec![0,1], 2),
    ];
    for (line, sources, target) in cases {
        let (mut prepared, evidence, clause) = evidence(line, &sources, target);
        assert_eq!(
            check(&mut prepared, &evidence, &clause),
            Err(RealArithmeticRefusal::Farkas(
                LraFarkasRefusal::RightSideZeroNoStrict
            ))
        );
    }
    let (mut prepared, evidence, clause) = evidence(
        "loose\tbound\t2\tL:1,0:0:0,0:4;l:1,0:0:0,0:3\ta,0;a,1\t0,1\tsat",
        &[0],
        1,
    );
    assert!(matches!(
        check(&mut prepared, &evidence, &clause),
        Err(RealArithmeticRefusal::Farkas(
            LraFarkasRefusal::RightSidePositive { .. }
        ))
    ));
}

#[test]
fn checked_bound_propagation_accepts_delta_negative_rows_and_constants() {
    let cases = [
        ("strict\tbound\t2\tl:1,0:0:0,0:3;L:1,0:0:0,0:3\ta,0;a,1\t0,1\tsat", vec![0], 1),
        ("delta\tbound\t2\tl:1,0:0:0,0:2;L:0,1:0:0,0:3;l:1,1:0:0,0:5\ta,0;a,1;a,2\t0,1,2\tsat", vec![0,1], 2),
        ("negative\tbound\t2\tl:-2,0:0:0,0:-6;G:1,0:0:0,0:3\ta,0;a,1\t0,1\tsat", vec![0], 1),
        ("negative_row\tbound\t2\tl:1,0:0:0,0:2;G:0,1:0:0,0:3;l:1,-1:0:0,0:-1\ta,0;a,1;a,2\t0,1,2\tsat", vec![0,1], 2),
        ("constant\tbound\t2\tL:0,0:0:0,0:0\ta,0\t0,0\tsat", vec![], 0),
    ];
    for (line, sources, target) in cases {
        let (mut prepared, evidence, clause) = evidence(line, &sources, target);
        assert_eq!(check(&mut prepared, &evidence, &clause), Ok(()));
    }
}

#[test]
fn checked_bound_propagation_refuses_wrong_weights_and_polarities() {
    let (mut prepared, mut evidence, clause) = evidence(
        "weighted\tbound\t2\tl:1,0:0:0,0:2;L:1,0:0:0,0:3\ta,0;a,1\t0,1\tsat",
        &[0],
        1,
    );
    assert_eq!(check(&mut prepared, &evidence, &clause), Ok(()));
    let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
        unreachable!()
    };
    premises[0].multiplier = rational(2);
    assert!(matches!(
        check(&mut prepared, &evidence, &clause),
        Err(RealArithmeticRefusal::Farkas(
            LraFarkasRefusal::ResidualCoefficient { .. }
        ))
    ));
    let mut wrong = clause.clone();
    wrong[0] = !wrong[0];
    assert_eq!(
        check(&mut prepared, &evidence, &wrong),
        Err(RealArithmeticRefusal::ClauseMismatch)
    );
}

const PROPAGATING: &str =
    "propagate\tbound\t2\tl:1,0:0:0,0:3;L:1,0:0:0,0:3;L:0,1:0:0,0:0\ta,0;a,1;a,2;|,1,2\t0,3\tsat";

#[test]
fn checked_bound_propagation_requires_explicit_route_opt_in() {
    for enabled in [false, true] {
        let (problem, mut prepared, control) = fixture(PROPAGATING, enabled);
        let raw = prepared.solver.solve(&[], &mut || false);
        assert_eq!(raw, SolveResult::Sat);
        let propagations = prepared.solver.stats().theory_propagations;
        if enabled {
            assert!(propagations > 0);
        } else {
            assert_eq!(propagations, 0);
        }
        let run = read_result(
            &mut prepared,
            Encoding::Problem(&problem),
            control,
            &[],
            raw,
            None,
            None,
            Phase::Solve,
            false,
        )
        .unwrap();
        assert_eq!(run.answer.logical_status(), Some(SolveResult::Sat));
        assert_eq!(run.stats.unique_conflicts, run.costs[2]);
    }
}

#[test]
fn false_bound_target_keeps_its_checked_propagation_reason() {
    let (_, mut prepared, _) = fixture(PROPAGATING, true);
    let hub = prepared.solver.theory_mut();
    let plugin = hub.arithmetic(super::super::ARITHMETIC);
    let source = plugin.physical(plugin.prepared[&plugin.input.atoms[0].0]);
    let target = plugin.physical(plugin.prepared[&plugin.input.atoms[1].0]);
    let mut values = vec![LBool::Undef; 64];
    values[source.index()] = LBool::True;
    values[(!source).index()] = LBool::False;
    values[target.index()] = LBool::False;
    values[(!target).index()] = LBool::True;
    let mut requests = TheoryRequests::default();
    let mut cx = TheoryCtx::for_search(&values, 0, &mut requests, &[], 32);
    hub.assert_lits(&[source], &mut cx);
    assert!(requests.propagations.contains(&target));
    let mut antecedents = Vec::new();
    hub.explain(target, &mut antecedents);
    assert_eq!(antecedents, vec![source]);
    let clause = vec![target, !source];
    let record = hub.theory_witness_record(&clause).unwrap();
    prepared.solver.with_artifacts_and_certificate(|_, sink| {
        assert_eq!(sink.check_theory_witness_record(&record, &clause), Ok(()));
    });
}

#[test]
fn unchecked_real_constructors_leave_bound_propagation_disabled() {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(PROPAGATING);
    let input = super::super::tests::node_input(&problem);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let hub = runtime::controlled_hub(input, control, 100_000).unwrap();
    assert!(hub
        .arithmetic(super::super::ARITHMETIC)
        .propagation
        .is_none());
}

#[test]
fn checked_bound_propagation_keeps_root_reason_across_repeated_solves() {
    let (_, mut prepared, _) = fixture(PROPAGATING, true);
    let plugin = prepared
        .solver
        .theory()
        .arithmetic(super::super::ARITHMETIC);
    let premise = plugin.physical(plugin.prepared[&plugin.input.atoms[0].0]);
    let assumption = plugin.physical(plugin.prepared[&plugin.input.atoms[2].0]);
    for literal in [assumption, !assumption, assumption] {
        assert_eq!(
            prepared.solver.solve(&[literal], &mut || false),
            SolveResult::Sat
        );
        let plugin = prepared
            .solver
            .theory_mut()
            .arithmetic_mut(super::super::ARITHMETIC);
        let mut reason = Vec::new();
        crate::engine::theory::plugin::TheoryPlugin::explain(
            plugin,
            super::super::ExplanationKey(1 << 30),
            &mut reason,
        );
        assert_eq!(reason, vec![premise]);
    }
}

#[test]
fn checked_bound_propagation_survives_the_old_lifetime_cap_without_stale_witnesses() {
    let (_, mut prepared, _) = fixture(PROPAGATING, true);
    let plugin = prepared
        .solver
        .theory()
        .arithmetic(super::super::ARITHMETIC);
    let source = plugin.physical(plugin.prepared[&plugin.input.atoms[0].0]);
    let target = plugin.physical(plugin.prepared[&plugin.input.atoms[1].0]);
    let mut values = vec![LBool::Undef; 64];
    values[source.index()] = LBool::True;
    values[(!source).index()] = LBool::False;
    let clause = [target, !source];
    let mut first_binding: Option<Rc<crate::engine::theory::causal::Binding>> = None;
    for round in 0..=65_536 {
        let hub = prepared.solver.theory_mut();
        hub.push_level();
        let mut requests = TheoryRequests::default();
        let mut cx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 32);
        hub.assert_lits(&[source], &mut cx);
        assert!(requests.propagations.contains(&target), "round {round}");
        let mut antecedents = Vec::new();
        hub.explain(target, &mut antecedents);
        assert_eq!(antecedents, vec![source]);
        let record = hub.theory_witness_record(&clause).unwrap();
        let TheoryWitnessEvidence::ArithmeticPropagation { binding, .. } = &record.evidence else {
            unreachable!()
        };
        if let Some(first) = first_binding.as_ref() {
            assert!(!Rc::ptr_eq(first, binding));
            assert!(hub
                .arithmetic(super::super::ARITHMETIC)
                .propagation
                .as_ref()
                .unwrap()
                .witness(super::super::ARITHMETIC, first.clone(), &clause)
                .is_none());
        } else {
            first_binding = Some(binding.clone());
        }
        hub.pop_levels(1);
        if round == 0 || round == 65_536 {
            prepared.solver.with_artifacts_and_certificate(|_, sink| {
                assert_eq!(sink.check_theory_witness_record(&record, &clause), Ok(()));
                let mut forged = record.clone();
                let TheoryWitnessEvidence::ArithmeticPropagation { evidence, .. } =
                    &mut forged.evidence
                else {
                    unreachable!()
                };
                let RealArithmeticEvidence::Conflict { premises, .. } = evidence.as_mut() else {
                    unreachable!()
                };
                premises[0].multiplier = rational(2);
                assert!(sink.check_theory_witness_record(&forged, &clause).is_err());
            });
        }
    }
}

#[test]
fn checked_bound_propagation_accepts_integer_rounding() {
    let (problem, mut prepared, control) = fixture_with_integer(PROPAGATING, false, true);
    let plugin = prepared
        .solver
        .theory_mut()
        .arithmetic_mut(super::super::ARITHMETIC);
    assert!(plugin.propagation.is_some());
    let raw = prepared.solver.solve(&[], &mut || false);
    assert_eq!(raw, SolveResult::Sat);
    assert!(prepared.solver.stats().theory_propagations > 0);
    let run = read_result(
        &mut prepared,
        Encoding::Problem(&problem),
        control,
        &[],
        raw,
        None,
        None,
        Phase::Solve,
        false,
    )
    .unwrap();
    assert_eq!(run.answer.logical_status(), Some(SolveResult::Sat));
}

#[test]
fn integer_bound_implication_rejects_forged_certificates() {
    let (mut prepared, evidence, clause) = evidence_with_integer(
        "integer\tbound\t2\tl:2,0:0:0,0:7;L:1,0:0:0,0:4\ta,0;a,1\t0,1\tsat",
        &[0],
        1,
        true,
    );
    assert_eq!(check(&mut prepared, &evidence, &clause), Ok(()));
    for mutation in 0..4 {
        let mut forged = evidence.clone();
        let RealArithmeticEvidence::Conflict {
            premises, bounds, ..
        } = &mut forged
        else {
            unreachable!()
        };
        match mutation {
            0 => premises[0].multiplier = rational(2),
            1 => *premises = premises[1..].into(),
            2 => bounds[0].value = rational(2),
            _ => bounds[0].literal = bounds[1].literal,
        }
        assert!(check(&mut prepared, &forged, &clause).is_err());
    }
    let mut wrong_clause = clause.clone();
    wrong_clause[0] = !wrong_clause[0];
    assert!(check(&mut prepared, &evidence, &wrong_clause).is_err());
}

#[test]
fn checked_bound_propagation_preserves_a_satisfiable_exact_endpoint() {
    let line = "endpoint\tbound\t2\tE:1,0:0:0,0:3;l:1,0:0:0,0:3;g:1,0:0:0,0:10\ta,0;a,1;a,2;n,1;|,3,2\t0,4\tsat";
    let (problem, mut prepared, control) = fixture(line, true);
    let raw = prepared.solver.solve(&[], &mut || false);
    assert_eq!(raw, SolveResult::Sat);
    let run = read_result(
        &mut prepared,
        Encoding::Problem(&problem),
        control,
        &[],
        raw,
        None,
        None,
        Phase::Solve,
        false,
    )
    .unwrap();
    assert_eq!(run.answer.logical_status(), Some(SolveResult::Sat));
}

#[cfg(feature = "certify")]
#[test]
fn checked_difference_generated_path_rejects_corrupted_certificate() {
    let _recomputes = crate::engine::recompute_switch::set_off_for_test(true);
    let (_, mut prepared, control) = fixture(
        "path\tgraph\t3\tl:1,-1,0:0:0,0,0:2;L:0,1,-1:0:0,0,0:3;l:1,0,-1:0:0,0,0:5\ta,0;a,1;a,2\t0,1\tsat",
        true,
    );
    let plugin = prepared
        .solver
        .theory_mut()
        .arithmetic_mut(super::super::ARITHMETIC);
    assert!(plugin.solver.uses_difference());
    for index in [0, 1] {
        let literal = plugin.prepared[&plugin.input.atoms[index].0];
        plugin.solver.assert(literal).unwrap();
    }
    assert_eq!(plugin.solver.check(&control, 1).unwrap(), Check::Feasible);
    let target = plugin.prepared[&plugin.input.atoms[2].0];
    let mut remaining = usize::MAX;
    let (_, conflict) = plugin
        .solver
        .path_propagation_conflicts(&control, &mut remaining)
        .unwrap()
        .into_iter()
        .find(|(literal, _)| *literal == target)
        .unwrap();
    let physical = [
        plugin.physical(target),
        !plugin.physical(plugin.prepared[&plugin.input.atoms[0].0]),
        !plugin.physical(plugin.prepared[&plugin.input.atoms[1].0]),
    ];
    let mut checked = plugin.checked.take().unwrap();
    let mut evidence = checked
        .propagation(plugin, target, &conflict.premises, &physical)
        .unwrap();
    plugin.checked = Some(checked);
    assert_eq!(check(&mut prepared, &evidence, &physical), Ok(()));
    let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
        unreachable!()
    };
    premises[0].multiplier = rational(2);
    assert!(matches!(
        check(&mut prepared, &evidence, &physical),
        Err(RealArithmeticRefusal::Farkas(_))
    ));
    let mut wrong = physical;
    wrong[0] = !wrong[0];
    assert_eq!(
        check(&mut prepared, &evidence, &wrong),
        Err(RealArithmeticRefusal::ClauseMismatch)
    );
}
