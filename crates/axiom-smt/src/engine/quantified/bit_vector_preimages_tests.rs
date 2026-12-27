use super::*;
use crate::check_control::StopReason;
use crate::engine::quantified::bit_vector::tests::run;

const THREE_BINDERS: &str = "(declare-const t (_ BitVec 8))
    (assert (= (bvsub t #x00) t))
    (assert (exists ((w (_ BitVec 8))) (= w #x03)))
    (assert (forall ((a (_ BitVec 8)) (delta (_ BitVec 8)) (b (_ BitVec 8)))
        (not (= (bvlshr (bvadd a b) delta) #x09))))";

fn prepared(source: &str) -> (QuerySnapshot, Lowering, Instances) {
    let (mut session, _) = run(source);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut lowering = Lowering::of_query(&snapshot).unwrap();
    lowering.skolemize_all(&control).unwrap();
    let mut instances = Instances::default();
    instances.capture(&snapshot, &lowering, &control).unwrap();
    (snapshot, lowering, instances)
}

fn checked(snapshot: &QuerySnapshot, lowering: &Lowering) {
    let control = CheckControl::new(&CheckLimits::default());
    let mut checker = QuantifiedChecker::new(snapshot);
    for step in lowering
        .certificate_with(snapshot, EVALUATION_NODES as u64, &control)
        .unwrap()
    {
        checker
            .step(step, &InstanceBudget::default(), &control)
            .unwrap();
    }
}

fn tuple_values(snapshot: &QuerySnapshot, lowering: &Lowering, tuple: &[Formula]) -> Vec<Integer> {
    let witnesses: HashMap<_, _> = lowering
        .witness_sorts()
        .iter()
        .enumerate()
        .map(|(symbol, sort)| {
            (
                symbol as u32,
                Value::Word(Word::from_u64(snapshot.bit_vector_width(*sort).unwrap(), 3)),
            )
        })
        .collect();
    tuple
        .iter()
        .map(|term| {
            let Some(Value::Word(word)) = closed_value(
                snapshot,
                term,
                &HashMap::new(),
                &witnesses,
                &CheckControl::new(&CheckLimits::default()),
                0,
            ) else {
                panic!("a proposed word must evaluate");
            };
            integer(&word)
        })
        .collect()
}

fn ordinary_zero_instance(
    snapshot: &mut QuerySnapshot,
    lowering: &mut Lowering,
    atom: usize,
    control: &CheckControl,
) {
    let mut tuple = Vec::new();
    for sort in lowering.atoms[atom].binders.iter() {
        let width = snapshot.bit_vector_width(*sort).unwrap();
        tuple.push(literal(snapshot, *sort, &Value::Word(Word::from_u64(width, 0))).unwrap());
    }
    lowering
        .instantiate_with(AtomId(atom as u32), &tuple, LEMMAS, control)
        .unwrap();
    checked(snapshot, lowering);
}

#[test]
fn checked_three_binder_tuples_keep_the_middle_shift_slot() {
    let (mut snapshot, mut lowering, mut instances) = prepared(THREE_BINDERS);
    let target = lowering
        .atoms
        .iter()
        .position(|atom| atom.binders.len() == 3)
        .unwrap();
    instances
        .extend_word_paths(
            &mut snapshot,
            &mut lowering,
            LEMMAS,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
    let tuples: Vec<_> = lowering
        .sources
        .iter()
        .filter(|source| !source.skolem && source.atom == AtomId(target as u32))
        .map(|source| tuple_values(&snapshot, &lowering, &source.tuple))
        .collect();
    assert_eq!(tuples[0], [3, 0, 3]);
    assert!(tuples.contains(&vec![Integer::from(6), Integer::from(0), Integer::from(3)]));
    assert!(tuples.contains(&vec![Integer::from(3), Integer::from(0), Integer::from(6)]));
    checked(&snapshot, &lowering);
}

#[test]
fn projected_word_binders_feed_later_arithmetic_preimages() {
    let (mut snapshot, mut lowering, mut instances) = prepared(
        "(assert (forall ((a (_ BitVec 8)) (b (_ BitVec 8)))
            (not (and (= a (bvor #xff a)) (= (bvand #xff a) a)
                      (= (bvadd a b) #x01)))))",
    );
    let target = lowering
        .atoms
        .iter()
        .position(|atom| atom.binders.len() == 2)
        .unwrap();
    instances
        .extend_word_paths(
            &mut snapshot,
            &mut lowering,
            LEMMAS,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap();
    let tuples: Vec<_> = lowering
        .sources
        .iter()
        .filter(|source| !source.skolem && source.atom == AtomId(target as u32))
        .map(|source| tuple_values(&snapshot, &lowering, &source.tuple))
        .collect();
    assert!(
        tuples.contains(&vec![Integer::from(255), Integer::from(2)]),
        "{tuples:?}"
    );
    checked(&snapshot, &lowering);
}

#[test]
fn symbolic_shift_distance_refutes_masked_preimage_exclusion() {
    for binders in [
        "(x (_ BitVec 8)) (s (_ BitVec 8))",
        "(s (_ BitVec 8)) (x (_ BitVec 8))",
    ] {
        let (mut session, _) = run(&format!(
            "(declare-const lo (_ BitVec 8))
             (declare-const t (_ BitVec 8))
             (assert (exists ((k (_ BitVec 8)))
                 (and (= (bvor (bvshl lo k) t) t)
                      (= (bvshl (bvlshr t k) k) t))))
             (assert (forall ({binders})
                 (not (and (= x (bvor lo x)) (= x (bvand x #xff)) (= (bvshl x s) t)))))"
        ));
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(
            matches!(
                solve_inner(&snapshot, &control, None, PROPOSALS_PER_ATOM, false),
                Ok(Outcome::Unsat(_))
            ),
            "{binders}"
        );
    }
}

#[test]
fn masked_shift_distance_can_have_required_nonzero_bits() {
    for binders in [
        "(x (_ BitVec 8)) (k (_ BitVec 8))",
        "(k (_ BitVec 8)) (x (_ BitVec 8))",
    ] {
        let (mut session, _) = run(&format!(
            "(declare-const lo (_ BitVec 8))
             (declare-const hi (_ BitVec 8))
             (assert (= (bvor hi (bvnot lo)) #xff))
             (assert (bvult hi #x08))
             (assert (distinct lo #x00))
             (assert (exists ((s (_ BitVec 8))) (= s #x00)))
             (assert (forall ({binders})
                 (not (and (= k (bvor lo k)) (= (bvand hi k) k) (= (bvashr x k) #xff)))))"
        ));
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(
            matches!(
                solve_inner(&snapshot, &control, None, PROPOSALS_PER_ATOM, false),
                Ok(Outcome::Unsat(_))
            ),
            "{binders}"
        );
    }
}

#[test]
fn signed_comparison_projects_the_other_binder_through_fixed_bits() {
    for relation in ["(bvslt x y)", "(bvsgt y x)"] {
        let (mut session, _) = run(&format!(
            "(declare-const mask (_ BitVec 16))
             (assert (distinct mask #x7fff))
             (assert (forall ((x (_ BitVec 16)) (y (_ BitVec 16)))
                (not (and (= x (bvor mask x)) (= x (bvand x mask)) {relation}))))"
        ));
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            solve_inner(&snapshot, &control, None, PROPOSALS_PER_ATOM, false),
            Ok(Outcome::Unsat(_))
        ));
    }
}

#[test]
fn word_path_work_exhaustion_preserves_ordinary_instantiation() {
    let (mut snapshot, mut lowering, mut instances) = prepared(THREE_BINDERS);
    let before = (lowering.sources.len(), lowering.lemmas.len());
    instances.work = EVALUATION_NODES - 1;
    let control = CheckControl::new(&CheckLimits::default());
    instances
        .extend_word_paths(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    assert_eq!((lowering.sources.len(), lowering.lemmas.len()), before);
    assert_eq!(instances.work, EVALUATION_NODES);
    assert_eq!(control.poll(), Ok(()));
    ordinary_zero_instance(&mut snapshot, &mut lowering, 1, &control);
    assert_eq!(lowering.sources.len(), before.0 + 1);
}

#[test]
fn mixed_widths_and_nested_quantifiers_keep_ordinary_lowering_usable() {
    for source in [
        "(assert (forall ((a (_ BitVec 8)) (delta (_ BitVec 4)))
            (not (= (bvlshr a ((_ zero_extend 4) delta)) #x09))))",
        "(assert (forall ((a (_ BitVec 8)) (delta (_ BitVec 8)))
            (and (= (bvlshr a delta) a)
                 (forall ((b (_ BitVec 8))) (= b a)))))",
    ] {
        let (mut snapshot, mut lowering, mut instances) = prepared(source);
        let before = (lowering.sources.len(), lowering.lemmas.len());
        let control = CheckControl::new(&CheckLimits::default());
        instances
            .extend_word_paths(&mut snapshot, &mut lowering, LEMMAS, &control)
            .unwrap();
        assert_eq!((lowering.sources.len(), lowering.lemmas.len()), before);
        assert_eq!(control.poll(), Ok(()));
        ordinary_zero_instance(&mut snapshot, &mut lowering, 0, &control);
        assert_eq!(lowering.sources.len(), before.0 + 1);
    }
}

#[test]
fn word_path_proposals_are_capped_and_repeated_calls_add_no_duplicates() {
    let mut source = String::from(
        "(declare-const t (_ BitVec 8))(assert (= (bvsub t #x00) t))
         (assert (exists (",
    );
    for index in 0..40 {
        source.push_str(&format!(" (w{index} (_ BitVec 8))"));
    }
    source.push_str(") (and");
    for index in 0..40 {
        source.push_str(&format!(" (= w{index} (_ bv{index} 8))"));
    }
    source.push_str(
        ")))(assert (forall ((a (_ BitVec 8)) (delta (_ BitVec 8)) (b (_ BitVec 8)))
            (not (= (bvlshr (bvadd a b) delta) #x09))))",
    );
    let (mut snapshot, mut lowering, mut instances) = prepared(&source);
    let before = lowering.sources.len();
    let control = CheckControl::new(&CheckLimits::default());
    instances
        .extend_word_paths(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    let count = lowering.sources.len() - before;
    assert!(count > 0);
    assert!(count <= PROPOSALS_PER_ATOM);
    assert!(instances.work < EVALUATION_NODES);
    checked(&snapshot, &lowering);
    let before = (lowering.sources.len(), lowering.lemmas.len());
    let work = instances.work;
    instances
        .extend_word_paths(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    assert_eq!((lowering.sources.len(), lowering.lemmas.len()), before);
    assert_eq!(instances.work, work);
    let mut fresh = Instances::default();
    fresh.capture(&snapshot, &lowering, &control).unwrap();
    fresh
        .extend_word_paths(&mut snapshot, &mut lowering, LEMMAS, &control)
        .unwrap();
    assert_eq!((lowering.sources.len(), lowering.lemmas.len()), before);
    checked(&snapshot, &lowering);
}

#[test]
fn stopped_word_paths_commit_no_new_instance_prefix() {
    let (mut snapshot, mut lowering, mut instances) = prepared(THREE_BINDERS);
    let before = (lowering.sources.len(), lowering.lemmas.len());
    let token = crate::query::CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    });
    token.cancel();
    assert_eq!(
        instances.extend_word_paths(&mut snapshot, &mut lowering, LEMMAS, &stopped),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    );
    assert_eq!((lowering.sources.len(), lowering.lemmas.len()), before);

    let (mut snapshot, mut lowering, mut instances) = prepared(THREE_BINDERS);
    let before = (lowering.sources.len(), lowering.lemmas.len());
    let control = CheckControl::new(&CheckLimits::default());
    let result = crate::check_control::test_allocations::refusing_allocations_from(1, || {
        instances.extend_word_paths(&mut snapshot, &mut lowering, LEMMAS, &control)
    });
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert_eq!(result, Err(Incomplete::Stopped(reason)));
    assert_eq!((lowering.sources.len(), lowering.lemmas.len()), before);
    assert_eq!(control.poll(), Err(reason));
}
