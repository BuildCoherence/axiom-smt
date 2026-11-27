use super::*;

#[test]
fn ground_readout_allocation_failure_stops_for_memory() {
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    let export = super::super::reconstruct::GroundExport {
        roots: Vec::new(),
        disequalities: Vec::new(),
        undefined: Vec::new(),
    };
    let result = crate::engine::sat::tests::refusing_allocations_from(1, || export.boxed(&control));
    assert_eq!(
        result.unwrap_err(),
        control
            .exhaust(crate::check_control::ResourceKind::Memory)
            .unwrap_err()
    );
}

#[test]
fn missing_theory_value_supplies_no_quantified_readout() {
    let (_session, snapshot, control) = tests::prepared_script(
        "(set-logic QF_UF)
        (declare-sort U 0)(declare-fun a () U)(declare-fun p (U) Bool)
        (assert (p a))(check-sat)",
    );
    let dag = Dag::build(&snapshot, &control).unwrap();
    let encoder = Encoder::new(&snapshot, &dag);
    assert!(encoder
        .ground_export(&snapshot, &control)
        .unwrap()
        .is_none());
}

#[test]
fn ordinary_entries_keep_model_readout_private_and_counters_complete() {
    let (_session, snapshot, control) = tests::prepared_script(
        "(set-logic QF_UF)
        (declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun f (U) U)(declare-fun p (U) Bool)
        (assert (= (f a) b))(assert (p b))(check-sat)",
    );
    let mut plain_stats = EngineStats::default();
    let plain = solve(&snapshot, &control, &mut plain_stats);
    let mut checked_stats = EngineStats::default();
    let checked = solve_checked(&snapshot, &control, &mut checked_stats)
        .0
        .without_certificate()
        .unwrap();
    let mut full_stats = EngineStats::default();
    let full = solve_fully_checked(&snapshot, &control, &mut full_stats)
        .0
        .without_certificate()
        .unwrap();
    let mut values = None;
    for answer in [plain, checked, full] {
        let EngineAnswer::Sat(mut candidate) = answer else {
            panic!("ground query is satisfiable");
        };
        assert!(candidate.ground_export.is_none());
        candidate.reconstruct(&snapshot).unwrap();
        let current = candidate.into_parts().0;
        if let Some(previous) = &values {
            assert_eq!(previous, &current);
        } else {
            values = Some(current);
        }
    }
    let mut guided_stats = EngineStats::default();
    let EngineAnswer::Sat(mut guided) =
        solve_for_quantified_ground(&snapshot, &control, &mut guided_stats)
    else {
        panic!("ground query is satisfiable");
    };
    assert!(guided.ground_export.is_some());
    guided.reconstruct(&snapshot).unwrap();
    assert_eq!(values.unwrap(), guided.into_parts().0);
    assert!(plain_stats.dag_nodes > 0);
    assert_eq!(plain_stats.dag_nodes, guided_stats.dag_nodes);
    assert_eq!(plain_stats.vars, guided_stats.vars);
    assert_eq!(plain_stats.clauses, guided_stats.clauses);
    assert_eq!(plain_stats.sat.decisions, guided_stats.sat.decisions);
    assert_eq!(plain_stats.sat.propagations, guided_stats.sat.propagations);
    assert_eq!(
        (
            plain_stats.euf.merges,
            plain_stats.euf.congruences,
            plain_stats.euf.propagations,
            plain_stats.euf.conflicts,
            plain_stats.euf.explanations
        ),
        (
            guided_stats.euf.merges,
            guided_stats.euf.congruences,
            guided_stats.euf.propagations,
            guided_stats.euf.conflicts,
            guided_stats.euf.explanations
        )
    );
}
