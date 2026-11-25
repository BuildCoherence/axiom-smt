use std::path::Path;

use super::tests::expect;

const PAIRS: usize = 2_500;
const FAMILIES: usize = 20;
const SEED: u64 = 0x529a_0417_c0de_51ed;

pub(super) struct Case {
    pub(super) name: String,
    pub(super) expected: &'static str,
    pub(super) source: String,
}

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }
}

fn problem(family: usize, ground: &str) -> (String, String, String) {
    let nat = "(declare-datatype N ((z) (s (p N))))";
    let xy = "(declare-const x N)(declare-const y N)";
    let triple = "(declare-const x E)(declare-const y E)(declare-const w E)";
    let enum_decl = format!("{nat}(declare-datatype E ((a) (b)))");
    match family {
        0 => (nat.into(), format!("(assert (distinct z (s {ground})))"), format!("(assert (= z (s {ground})))")),
        1 => (nat.into(), format!("{xy}(assert (= (s x) (s y)))(assert (= x y))"), format!("{xy}(assert (= (s x) (s y)))(assert (distinct x y))")),
        2 => (nat.into(), format!("(assert (= (p (s {ground})) {ground}))"), format!("(assert (distinct (p (s {ground})) {ground}))")),
        3 => (nat.into(), format!("(assert (= (p z) {ground}))"), format!("{xy}(assert (= x y))(assert (distinct (p x) (p y)))")),
        4 => (nat.into(), format!("(assert ((_ is s) (s {ground})))"), format!("(assert ((_ is z) (s {ground})))")),
        5 => (nat.into(), "(declare-const x N)(assert (not ((_ is z) x)))(assert ((_ is s) x))".into(), "(declare-const x N)(assert ((_ is z) x))(assert ((_ is s) x))".into()),
        6 => (nat.into(), "(declare-const x N)(assert (not ((_ is z) x)))".into(), "(declare-const x N)(assert (not ((_ is z) x)))(assert (not ((_ is s) x)))".into()),
        7 => (nat.into(), "(declare-const x N)(assert ((_ is s) x))(assert (= x (s (p x))))".into(), "(declare-const x N)(assert ((_ is s) x))(assert (distinct x (s (p x))))".into()),
        8 => (nat.into(), format!("(declare-const x N)(assert (= x (s {ground})))"), "(declare-const x N)(assert (= x (s x)))".into()),
        9 => (enum_decl, "(declare-const x E)(declare-const y E)(assert (distinct x y))".into(), format!("{triple}(assert (distinct x y w))")),
        10 => (format!("{enum_decl}(declare-datatype R ((r (f E))))"), "(declare-const x R)(declare-const y R)(assert (distinct x y))".into(), "(declare-const x R)(declare-const y R)(declare-const w R)(assert (distinct x y w))".into()),
        11 => (format!("{nat}(declare-datatype D ((a) (b) (c (tail D))))"), "(declare-const x D)(declare-const y D)(assert (distinct x y))(assert (not ((_ is c) x)))(assert (not ((_ is c) y)))".into(), "(declare-const x D)(declare-const y D)(declare-const w D)(assert (distinct x y w))(assert (not ((_ is c) x)))(assert (not ((_ is c) y)))(assert (not ((_ is c) w)))".into()),
        12 => (format!("{nat}(declare-datatype R ((r (f Bool))))"), "(assert (distinct (r true) (r false)))".into(), "(declare-const x R)(declare-const y R)(declare-const w R)(assert (distinct x y w))".into()),
        13 => (format!("{nat}(declare-datatypes ((A 0)(B 0)) (((az)(ac (ab B))) ((bz)(bc (ba A)))))"), "(declare-const x A)(declare-const y B)(assert (= x (ac bz)))(assert (= y (bc az)))".into(), "(declare-const x A)(declare-const y B)(assert (= x (ac y)))(assert (= y (bc x)))".into()),
        14 => (format!("{nat}(declare-fun f (N) N)"), format!("{xy}(assert (= x y))(assert (= (f x) (f y)))"), format!("{xy}(assert (= x y))(assert (distinct (f x) (f y)))")),
        15 => (nat.into(), format!("(declare-const flag Bool)(assert (not flag))(assert (let ((v (ite flag (s {ground}) z))) (= v z)))"), format!("(declare-const flag Bool)(assert flag)(assert (let ((v (ite flag (s {ground}) z))) (= v z)))")),
        16 => (nat.into(), "(declare-const x N)(assert (= x z))(assert (= x (p x)))".into(), format!("(declare-const x N)(assert (= x (s {ground})))(assert (= x (p x)))")),
        17 => (nat.into(), format!("{xy}(declare-const w N)(assert (distinct x y w))"), format!("{xy}(declare-const w N)(assert (= x y))(assert (= y w))(assert (distinct x w))")),
        18 => (format!("{nat}(declare-datatype P ((pair (first N) (second N))))"), format!("(assert (= (first (pair {ground} z)) {ground}))(assert (= (second (pair {ground} z)) z))"), format!("(assert (= (first (pair {ground} z)) z))")),
        19 => (nat.into(), format!("(declare-const x N)(assert (or (and (= x z) (= x (s z))) (= x (s {ground}))))"), format!("(declare-const x N)(assert (or (and (= x z) (= x (s z))) (= x (s {ground}))))(assert (distinct x (s {ground})))")),
        _ => unreachable!(),
    }
}

pub(super) fn cases() -> Vec<Case> {
    let mut random = Random(SEED);
    let mut cases = Vec::with_capacity(PAIRS * 2);
    for pair in 0..PAIRS {
        let salt = random.next();
        let depth = usize::try_from(random.next() % 17 + 1).expect("bounded depth");
        let mut ground = String::from("z");
        for _ in 0..depth {
            ground = format!("(s {ground})");
        }
        let (declarations, sat, unsat) = problem(pair % FAMILIES, &ground);
        for (expected, body) in [("sat", sat), ("unsat", unsat)] {
            let source = format!(
                "; seed {SEED:#x}, pair {pair}, salt {salt:#x}\n(set-logic QF_UFDT)\n(set-info :status {expected})\n{declarations}\n(declare-const witness N)\n(assert (= witness {ground}))\n{body}\n(check-sat)\n"
            );
            cases.push(Case {
                name: format!("generated-{pair:04}-{expected}"),
                expected,
                source,
            });
        }
    }
    cases
}

fn export(cases: &[Case], directory: &Path) {
    assert!(directory.is_absolute());
    std::fs::create_dir_all(directory).unwrap();
    let mut manifest = String::new();
    for case in cases {
        let path = directory.join(format!("{}.smt2", case.name));
        std::fs::write(&path, &case.source).unwrap();
        manifest.push_str(&format!("{}\t{}\n", path.display(), case.expected));
    }
    std::fs::write(directory.join("cases.tsv"), manifest).unwrap();
}

#[test]
fn seeded_generated_cases() {
    let cases = cases();
    assert_eq!(cases.len(), PAIRS * 2);
    if let Some(directory) = std::env::var_os("DATATYPE_GENERATED_DIR") {
        export(&cases, Path::new(&directory));
    }
    let mut evaluated = 0;
    let mut pending = 0;
    let mut checked = 0;
    for case in cases {
        let run = expect(&case.source, case.expected);
        if case.expected == "sat" {
            if run.model_evaluated {
                evaluated += 1;
            } else {
                pending += 1;
            }
        }
        checked += run.checked_steps;
    }
    println!("generated {}: sat {PAIRS}, models evaluated {evaluated}, model not yet evaluated {pending}, unsat {PAIRS}, checked steps {checked}", PAIRS * 2);
}

#[test]
fn generated_seed_is_reproducible_and_balanced() {
    let first = cases();
    let second = cases();
    assert!(first
        .iter()
        .zip(&second)
        .all(|(left, right)| left.name == right.name
            && left.source == right.source
            && left.expected == right.expected));
    assert_eq!(
        first.iter().filter(|case| case.expected == "sat").count(),
        PAIRS
    );
    assert_eq!(
        first.iter().filter(|case| case.expected == "unsat").count(),
        PAIRS
    );
}
