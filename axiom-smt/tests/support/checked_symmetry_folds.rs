pub const CASES: &[(&str, &str, &[&str])] = &[
    (
        "mixed-7602",
        include_str!("../fixtures/checked-symmetry-folds/mixed-7602.smt2"),
        &["unsat"; 4],
    ),
    (
        "eq-heavy-7606",
        include_str!("../fixtures/checked-symmetry-folds/eq-heavy-7606.smt2"),
        &["unsat"],
    ),
    (
        "eq-heavy-7606-original",
        include_str!("../fixtures/checked-symmetry-folds/eq-heavy-7606-original.smt2"),
        &["unsat"],
    ),
    (
        "medium-7608",
        include_str!("../fixtures/checked-symmetry-folds/medium-7608.smt2"),
        &["unsat"],
    ),
    (
        "medium-7608-original",
        include_str!("../fixtures/checked-symmetry-folds/medium-7608-original.smt2"),
        &["unsat"],
    ),
    (
        "folded-arguments-keep-sat-and-scopes",
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)
        (declare-const x U)(declare-fun p (U) Bool)(declare-fun g (Bool) U)(declare-const q Bool)
        (assert (or (= x a) (= x b)))
        (assert (= (g (p a)) x))(assert (= (g (= (p b) true)) x))(check-sat)
        (push 1)(assert (= (g (not (p a))) a))(assert (= (g (= false (p b))) b))
        (assert (not (= (g (not (p x))) x)))(check-sat)
        (pop 1)(assert (and (p a) q))(assert (or (p b) false))(check-sat)
        (push 1)(assert (not (p x)))(check-sat)
        (pop 1)(assert (not (not (= (g (or q (not q))) x))))(check-sat)",
        &["sat", "unsat", "sat", "unsat", "sat"],
    ),
];
