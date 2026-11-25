use super::*;

#[test]
fn cone_construction_can_stop_after_it_has_started() {
    let payload = BitBlast {
        wires: vec![BitWire::Input; 2],
        identities: vec![0, 1],
        var_of: vec![0, 1],
        roots: Vec::new(),
        clauses: Default::default(),
        num_vars: 2,
    };
    let mut polls = 0;
    let cone = cone_solver(&payload, &[], &[vec![Var(0).pos(), Var(1).pos()]], || {
        polls += 1;
        polls == 2
    });
    assert!(cone.is_none());
    assert_eq!(polls, 2);
    let control = CheckControl::new(&crate::query::CheckLimits::default());
    assert!(first_core(&payload, &[], &[(0, Var(0).pos())], &control, None).is_none());
    let stopped = CheckControl::new(&crate::query::CheckLimits {
        timeout: Some(Duration::ZERO),
        ..crate::query::CheckLimits::default()
    });
    assert!(first_core(&payload, &[], &[(0, Var(0).pos())], &stopped, None).is_none());
}

#[test]
fn alternative_hints_replace_the_first_only_when_strictly_smaller() {
    let first = RootHint {
        core: vec![1, 3],
        minimal: false,
    };
    for alternative in [
        None,
        Some(RootHint {
            core: vec![0, 2],
            minimal: true,
        }),
        Some(RootHint {
            core: vec![0, 2, 4],
            minimal: true,
        }),
    ] {
        assert_eq!(smaller_hint(first.clone(), alternative), first);
    }
    let shorter = RootHint {
        core: vec![2],
        minimal: true,
    };
    assert_eq!(smaller_hint(first, Some(shorter.clone())), shorter);
}

fn lits(count: u32) -> Vec<Lit> {
    (0..count).map(|var| Var(var).pos()).collect()
}

/// Runs `trim` over `first` with `answer` deciding each probe; returns the kept selectors, the
/// minimality flag, the probes made and the selectors settled as necessary.
fn trimmed(
    first: Vec<Lit>,
    mut answer: impl FnMut(&[Lit]) -> Probe,
    mut out_of_time: impl FnMut() -> bool,
) -> (Vec<Lit>, bool, u32, Vec<Lit>) {
    let mut probes = 0;
    let mut settled = Vec::new();
    let (kept, minimal) = trim(
        first,
        |_: &mut (), assumptions| {
            probes += 1;
            answer(assumptions)
        },
        |_, lit| settled.push(lit),
        &mut out_of_time,
        &mut (),
    );
    (kept, minimal, probes, settled)
}

#[test]
fn an_unsat_probe_keeps_only_the_failed_assumptions_still_untested() {
    let [a, b, c, d] = lits(4)[..] else {
        unreachable!()
    };
    // Any assumption set holding `a` and `b` is refuted by those two alone.
    let refute = |set: &[Lit]| {
        if set.contains(&a) && set.contains(&b) {
            Probe::Unsat(vec![a, b])
        } else {
            Probe::Sat
        }
    };
    let (kept, minimal, probes, _) = trimmed(vec![a, b, c, d], refute, || false);
    assert_eq!((kept, minimal), (vec![b, a], true));
    // Dropping `d` refutes with `a` and `b` only, so `c` is never probed: three probes in all.
    assert_eq!(probes, 3);
}

#[test]
fn a_sat_probe_settles_the_selector_as_necessary() {
    let [a, b, c] = lits(3)[..] else {
        unreachable!()
    };
    let (kept, minimal, _, settled) = trimmed(vec![a, b, c], |_| Probe::Sat, || false);
    assert_eq!((kept, minimal), (vec![c, b, a], true));
    assert_eq!(settled, vec![c, b, a]);
}

#[test]
fn an_undecided_probe_keeps_the_selector_and_the_core_is_not_minimal() {
    let [a, b] = lits(2)[..] else { unreachable!() };
    let answer = |set: &[Lit]| {
        if set.contains(&b) {
            Probe::Sat
        } else {
            Probe::Undecided
        }
    };
    let (kept, minimal, _, settled) = trimmed(vec![a, b], answer, || false);
    assert_eq!((kept, minimal), (vec![b, a], false));
    assert_eq!(settled, vec![a]);
}

#[test]
fn trimming_out_of_time_keeps_every_untested_selector() {
    let [a, b, c] = lits(3)[..] else {
        unreachable!()
    };
    let mut clock = 0;
    let (kept, minimal, probes, _) = trimmed(
        vec![a, b, c],
        |_| Probe::Sat,
        || {
            clock += 1;
            clock > 1
        },
    );
    assert_eq!((kept, minimal, probes), (vec![c, b, a], false, 1));
}
