/// Small scripts covering each encoding path, with answers agreed by Yices2 and Z3.
#[allow(
    dead_code,
    reason = "Shared fixtures also compile as a standalone integration-test crate."
)]
pub(crate) const CASES: &[(&str, &str, &str)] = &[
    ("bool-arg-pigeon", "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (distinct (f true) (f false) (f p)))", "unsat"),
    ("bool-arg-equality", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U Bool) Bool)(assert (f a (= a b)))", "sat"),
    ("bool-arg-equality-forced", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun g (Bool) U)(assert (= a b))(assert (not (= (g (= a b)) (g true))))", "unsat"),
    ("bool-arg-formula", "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (not (= (f (and p q)) (f (and q p)))))", "unsat"),
    ("bool-arg-formula-sat", "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (not (= (f (and p q)) (f (or p q)))))", "sat"),
    ("bool-arg-literal-alias", "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(assert (= (f (= true p)) (f p)))", "sat"),
    ("bool-arg-forced", "(declare-sort U 0)(declare-fun f (Bool) U)(declare-const p Bool)(declare-const q Bool)(assert (not (= (f (and p q)) (f (or p q)))))(assert (= p q))", "unsat"),
    ("ite-uf", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c Bool)(assert (not (= (ite c a b) a)))(assert (not (= (ite c a b) b)))", "unsat"),
    ("ite-uf-sat", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c Bool)(assert (= (ite c a b) a))(assert (not (= a b)))", "sat"),
    ("ite-bool", "(declare-const c Bool)(declare-const p Bool)(declare-const q Bool)(assert (ite c p q))(assert (not p))(assert (not q))", "unsat"),
    ("distinct-bool3", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (distinct p q r))", "unsat"),
    ("distinct-bool2", "(declare-const p Bool)(declare-const q Bool)(assert (distinct p q))(assert p)", "sat"),
    ("xor-chain", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor p q r))(assert (not p))(assert (not q))(assert (not r))", "unsat"),
    ("xor-chain-sat", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (xor p q r))(assert p)(assert q)", "sat"),
    ("implies-chain", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q r))(assert p)(assert q)(assert (not r))", "unsat"),
    ("implies-chain-sat", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (=> p q r))(assert (not r))", "sat"),
    ("bool-eq-chain", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (= p q r))(assert p)(assert (not r))", "unsat"),
    ("uf-eq-chain", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b c))(assert (not (= a c)))", "unsat"),
    ("not-eq-chain", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (not (= a b c)))(assert (= a b))(assert (= b c))", "unsat"),
    ("not-distinct", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (not (distinct a b c)))(assert (distinct a b))(assert (distinct b c))", "sat"),
    ("not-distinct-sat", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(assert (not (distinct a b c)))(assert (distinct a b))", "sat"),
    ("congruence", "(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const b U)(assert (= a b))(assert (not (= (f a) (f b))))", "unsat"),
    ("congruence2", "(declare-sort U 0)(declare-fun f (U U) U)(declare-const a U)(declare-const b U)(declare-const c U)(assert (= a b))(assert (= (f a c) c))(assert (not (= (f b c) c)))", "unsat"),
    ("predicate", "(declare-sort U 0)(declare-fun p (U) Bool)(declare-const a U)(declare-const b U)(assert (= a b))(assert (p a))(assert (not (p b)))", "unsat"),
    ("predicate-sat", "(declare-sort U 0)(declare-fun p (U) Bool)(declare-const a U)(declare-const b U)(assert (p a))(assert (not (p b)))", "sat"),
    ("diamond", "(declare-sort U 0)(declare-const x0 U)(declare-const x1 U)(declare-const x2 U)(declare-const y0 U)(declare-const y1 U)(declare-const z0 U)(declare-const z1 U)(assert (or (and (= x0 y0) (= y0 x1)) (and (= x0 z0) (= z0 x1))))(assert (or (and (= x1 y1) (= y1 x2)) (and (= x1 z1) (= z1 x2))))(assert (not (= x0 x2)))", "unsat"),
    ("bool-uf-result", "(declare-sort U 0)(declare-fun g (U) Bool)(declare-fun f (Bool) U)(declare-const a U)(assert (not (= (f (g a)) (f (g a)))))", "unsat"),
    ("bool-uf-nested", "(declare-sort U 0)(declare-fun g (U) Bool)(declare-fun f (Bool) U)(declare-const a U)(declare-const b U)(assert (= a b))(assert (not (= (f (g a)) (f (g b)))))", "unsat"),
    ("bool-uf-nested-sat", "(declare-sort U 0)(declare-fun g (U) Bool)(declare-fun f (Bool) U)(declare-const a U)(declare-const b U)(assert (not (= (f (g a)) (f (g b)))))", "sat"),
    ("ite-cond-formula", "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-const q Bool)(assert (= (ite (or p q) a b) b))(assert p)(assert (not (= a b)))", "unsat"),
    ("let-share", "(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(assert (let ((x (f a))) (and (= x a) (not (= (f x) a)))))", "unsat"),
    ("two-sorts", "(declare-sort U 0)(declare-sort V 0)(declare-fun f (U) V)(declare-const a U)(declare-const b U)(assert (not (= (f a) (f b))))(assert (= a b))", "unsat"),
    ("bool-eq-uf", "(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)(declare-const p Bool)(assert (= p (= (f a) a)))(assert p)(assert (not (= (f (f a)) a)))", "unsat"),
    ("false-assert", "(assert false)", "unsat"),
    ("true-assert", "(assert true)", "sat"),
    ("nested-not", "(declare-const p Bool)(assert (not (not (not p))))(assert p)", "unsat"),
    ("or-flatten", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (or p q) r))(assert (not p))(assert (not q))(assert (not r))", "unsat"),
    ("and-neg", "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (not (and (and p q) r)))(assert p)(assert q)(assert r)", "unsat"),
];

pub(crate) const SYMMETRY_SAT: &str = "(set-logic QF_UF)
(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)
(declare-const x U)(declare-const y U)(declare-const p Bool)(assert p)
(assert (or (= x a) (= x b) (= x c)))
(assert (or (= x a) (= x b) (= x c)))
(assert (or (= y a) (= y b) (= y c)))
(assert (not (= x y)))(check-sat-assuming (p p))";

pub(crate) const SYMMETRY_UNSAT: &str = "(set-logic QF_UF)
(declare-sort U 0)(declare-const a U)(declare-const b U)
(declare-const x U)(declare-const y U)(declare-const z U)
(declare-const p Bool)(assert p)
(assert (or (= x a) (= x b)))
(assert (or (= y a) (= y b)))
(assert (or (= z a) (= z b)))
(assert (not (= x y)))(assert (not (= y z)))(assert (not (= x z)))
(check-sat-assuming (p))";

pub(crate) const SYMMETRY_SYNTHETIC_UNSAT: &str = "(set-logic QF_UF)
(declare-sort U 0)
(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)
(declare-fun f (U) U)
(assert (distinct a b c))
(assert (or (= x a) (= x b) (= x c)))
(assert (or (= (f a) b) (= (f a) c)))
(assert (or (= (f b) a) (= (f b) c)))
(assert (or (= (f c) a) (= (f c) b)))
(assert (= (f (f a)) a))
(assert (= (f (f b)) b))
(assert (= (f (f c)) c))
(check-sat)";

pub(crate) const SYMMETRY_CASES: &[(&str, &str, &str)] = &[
    (
        "symmetry-multistep-duplicates-assumptions",
        SYMMETRY_SAT,
        "sat",
    ),
    ("symmetry-pigeonhole", SYMMETRY_UNSAT, "unsat"),
    ("symmetry-involution", SYMMETRY_SYNTHETIC_UNSAT, "unsat"),
];
