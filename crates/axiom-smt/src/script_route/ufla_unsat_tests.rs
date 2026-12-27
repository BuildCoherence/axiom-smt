use std::rc::Rc;

use super::admission::{admit_round, Terms};
use super::term::{self, Id, Node, Script, Sort};
use super::*;
use crate::certify::ufla::{admit, derive, LemmaRecord, LemmaRefusal, Witnesses};
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome, SExpr};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

/// The driver after reading `source` (commands after `set-logic`) for `logic`.
fn driver(logic: &str, source: &str) -> Driver {
    let mut driver = Driver::new(logic).unwrap();
    let control = control();
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        driver.command(form, &control).unwrap();
    }
    driver
}

/// The commands of `source` as parsed.
fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn script(source: &str) -> Script {
    let commands = forms(source);
    let commands: Vec<&SExpr> = commands.iter().collect();
    term::read(&commands, true).unwrap()
}

/// The node of the term `text` over the script's declarations, read in the script's graph.
fn node(script: &mut Script, declarations: &str, text: &str) -> Id {
    let source = format!("{declarations}(assert (= {text} {text}))");
    let commands = forms(&source);
    let commands: Vec<&SExpr> = commands.iter().collect();
    let read = term::read(&commands, true).unwrap();
    // Rebuild the term in `script`'s graph by structure.
    fn copy(from: &Script, id: Id, to: &mut Script) -> Id {
        let sort = from.arena.sort(id).clone();
        match from.arena.node(id).clone() {
            Node::App(head, args) => {
                let args = args.iter().map(|&a| copy(from, a, to)).collect();
                to.arena.intern(Node::App(head, args), sort)
            }
            other => to.arena.intern(other, sort),
        }
    }
    let &last = read.roots.last().unwrap();
    let Node::App(_, args) = read.arena.node(last).clone() else {
        unreachable!("an equality")
    };
    copy(&read, args[0], script)
}

const SCALAR: &str = "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
                      (declare-fun w () Real)(declare-fun f (Real Real) Real)\
                      (declare-fun g (Real Real) Real)(declare-fun p (Real) Bool)";

fn terms(script: &mut Script) -> Terms<'_> {
    Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    }
}

/// The golden congruence clause `(=> (and premises) conclusion)`, written by hand.
fn golden(script: &mut Script, premises: &[(Id, Id)], conclusion: Id) -> Id {
    let atoms: Vec<Id> = premises
        .iter()
        .map(|&(a, b)| {
            let (a, b) = if a <= b { (a, b) } else { (b, a) };
            script
                .arena
                .intern(Node::App("=".into(), vec![a, b]), Sort::Bool)
        })
        .collect();
    let premise = match atoms.len() {
        0 => return conclusion,
        1 => atoms[0],
        _ => script
            .arena
            .intern(Node::App("and".into(), atoms), Sort::Bool),
    };
    script.arena.intern(
        Node::App("=>".into(), vec![premise, conclusion]),
        Sort::Bool,
    )
}

fn equal(script: &mut Script, a: Id, b: Id) -> Id {
    let (a, b) = if a <= b { (a, b) } else { (b, a) };
    script
        .arena
        .intern(Node::App("=".into(), vec![a, b]), Sort::Bool)
}

#[test]
fn a_congruence_refutation_is_unsat_only_at_the_required_level() {
    let source = "(declare-fun x () Real)(declare-fun y () Real)(declare-fun f (Real) Real)\
                  (assert (= (- x y) 0.0))(assert (not (= (f x) (f y))))";
    // A checked refutation earns Lemma evidence in either build.
    let mut lemma = driver("QF_UFLRA", source);
    let decision = lemma
        .check_at(control(), UnsatEvidenceLevel::Lemma)
        .unwrap();
    assert_eq!(decision, Decision::Unsat, "{:?}", lemma.reason());
    assert_eq!(lemma.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
    // The Trusted switch publishes the solver's refutation of the same admitted round.
    let mut trusted = driver("QF_UFLRA", source);
    let decision = trusted
        .check_at(control(), UnsatEvidenceLevel::Trusted)
        .unwrap();
    assert_eq!(decision, Decision::Unsat, "{:?}", trusted.reason());
    let earned = if cfg!(feature = "certify") {
        UnsatEvidenceLevel::Lemma
    } else {
        UnsatEvidenceLevel::Trusted
    };
    assert_eq!(trusted.unsat_level(), Some(earned));
    // A command read after the check withdraws its level.
    let control = control();
    let mut reader = FormReader::new("test");
    reader.feed(b"(declare-fun u () Real)").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        trusted.command(form, &control).unwrap();
    }
    assert_eq!(trusted.unsat_level(), None);
}

#[test]
fn scalar_remainder_conflicts_in_large_array_traces_are_local_to_the_query() {
    let mut source = String::from(
        "(declare-const a (Array Int Int))(declare-const i Int)(declare-const j Int)(declare-const t Int)
         (assert (= (select (store a i 0) i) 0))
         (assert (>= i j))(assert (<= i j))
         (assert (<= (mod (+ i 5) 13) 0))",
    );
    for k in 0..1024 {
        source.push_str(&format!("(assert (>= (+ t {k}) t))"));
    }
    for (k, expected) in [(5, Decision::Unsat), (6, Decision::Sat)] {
        let mut solver = driver(
            "QF_ANIA",
            &format!("{source}(assert (= i 8))(assert (not (= 0 (mod (+ j {k}) 13))))"),
        );
        let answer = solver
            .check_at(control(), UnsatEvidenceLevel::Lemma)
            .unwrap();
        assert_eq!(answer, expected, "{:?}", solver.reason());
    }
}

#[test]
fn guarded_array_read_checks_the_winning_write() {
    let mut source = String::from(
        "(declare-const a (Array Int Int))(declare-const b (Array Int Int))
         (declare-const i Int)(declare-const j Int)
         (assert (>= i 1))(assert (<= i 1))
         (assert (or (= (mod i 3) 0) (= j (+ i 1))))
         (assert (or (= i 4) (= b (store (store a j 7) 1 3))))",
    );
    for upper in 3..75 {
        source.push_str(&format!("(assert (<= j {upper}))"));
    }
    for (value, expected) in [(7, Decision::Unsat), (3, Decision::Sat)] {
        let mut solver = driver(
            "QF_ANIA",
            &format!("{source}(assert (not (= (select b 2) {value})))"),
        );
        let result = solver
            .check_at(control(), UnsatEvidenceLevel::Lemma)
            .unwrap();
        assert_eq!(result, expected, "{:?}", solver.reason());
        if expected == Decision::Unsat {
            assert_eq!(solver.unsat_level(), Some(UnsatEvidenceLevel::Lemma));
        }
    }
}

#[test]
fn boolean_and_multi_position_congruence_refute_at_the_trusted_switch() {
    for source in [
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun p (Real) Bool)\
         (assert (= x y))(assert (p x))(assert (not (p y)))",
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
         (declare-fun w () Real)(declare-fun f (Real Real) Real)\
         (assert (= x y))(assert (= z (+ w 0.0)))(assert (> (f x z) (f y w)))",
    ] {
        let mut driver = driver("QF_UFLRA", source);
        let decision = driver
            .check_at(control(), UnsatEvidenceLevel::Trusted)
            .unwrap();
        assert_eq!(decision, Decision::Unsat, "{source}: {:?}", driver.reason());
    }
    // A congruence the arguments do not force stays satisfiable and judged.
    let mut driver = driver(
        "QF_UFLRA",
        "(declare-fun x () Real)(declare-fun y () Real)(declare-fun z () Real)\
         (declare-fun w () Real)(declare-fun f (Real Real) Real)\
         (assert (= x y))(assert (> (f x z) (f y w)))",
    );
    let decision = driver
        .check_at(control(), UnsatEvidenceLevel::Trusted)
        .unwrap();
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn congruence_all_positions() {
    let mut s = script(SCALAR);
    let (fxz, fyw) = (
        node(&mut s, SCALAR, "(f x z)"),
        node(&mut s, SCALAR, "(f y w)"),
    );
    let [x, y, z, w] = ["x", "y", "z", "w"].map(|n| node(&mut s, SCALAR, n));
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: fyw,
    };
    let conclusion = equal(&mut s, fxz, fyw);
    let expected = golden(&mut s, &[(x, y), (z, w)], conclusion);
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Ok(vec![expected])
    );
    // The producer's clause without the second premise, beside the same record.
    let weakened = golden(&mut s, &[(x, y)], conclusion);
    assert_eq!(
        admit(&mut terms(&mut s), &[record], &[weakened]),
        Err(LemmaRefusal::Clause(0))
    );
    assert_eq!(admit(&mut terms(&mut s), &[record], &[expected]), Ok(()));
}

#[test]
fn congruence_position_pairing() {
    let mut s = script(SCALAR);
    let (fxz, fyw) = (
        node(&mut s, SCALAR, "(f x z)"),
        node(&mut s, SCALAR, "(f y w)"),
    );
    let [x, y, z, w] = ["x", "y", "z", "w"].map(|n| node(&mut s, SCALAR, n));
    let conclusion = equal(&mut s, fxz, fyw);
    let crossed = golden(&mut s, &[(x, w), (z, y)], conclusion);
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: fyw,
    };
    assert_eq!(
        admit(&mut terms(&mut s), &[record], &[crossed]),
        Err(LemmaRefusal::Clause(0))
    );
}

#[test]
fn congruence_decl_and_arity() {
    let mut s = script(SCALAR);
    let (fxz, gxz) = (
        node(&mut s, SCALAR, "(f x z)"),
        node(&mut s, SCALAR, "(g x z)"),
    );
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: gxz,
    };
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Err(LemmaRefusal::Declaration)
    );
    // A malformed application of f to one argument: the arities differ.
    let x = node(&mut s, SCALAR, "x");
    let short = s.arena.intern(Node::App("f".into(), vec![x]), Sort::Real);
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: short,
    };
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Err(LemmaRefusal::Arity)
    );
    // A term that applies no declared function, and one application named twice.
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: x,
    };
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Err(LemmaRefusal::NotAnApplication(x))
    );
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: fxz,
    };
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Err(LemmaRefusal::Identical)
    );
}

#[test]
fn bool_argument_refused() {
    let mut s = script(SCALAR);
    let px = node(&mut s, SCALAR, "(p x)");
    let z = node(&mut s, SCALAR, "z");
    let over_bool = s
        .arena
        .intern(Node::App("f".into(), vec![px, z]), Sort::Real);
    let fxz = node(&mut s, SCALAR, "(f x z)");
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: over_bool,
    };
    assert!(matches!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Err(LemmaRefusal::BooleanArgument(_))
    ));
}

#[test]
fn boolean_congruence_two_clauses() {
    let mut s = script(SCALAR);
    let (px, py) = (node(&mut s, SCALAR, "(p x)"), node(&mut s, SCALAR, "(p y)"));
    let [x, y] = ["x", "y"].map(|n| node(&mut s, SCALAR, n));
    let record = LemmaRecord::Congruence {
        first: px,
        second: py,
    };
    let forward = s
        .arena
        .intern(Node::App("=>".into(), vec![px, py]), Sort::Bool);
    let backward = s
        .arena
        .intern(Node::App("=>".into(), vec![py, px]), Sort::Bool);
    let first = golden(&mut s, &[(x, y)], forward);
    let second = golden(&mut s, &[(x, y)], backward);
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Ok(vec![first, second])
    );
    assert_eq!(
        admit(&mut terms(&mut s), &[record], &[first]),
        Err(LemmaRefusal::Count {
            expected: 2,
            actual: 1
        })
    );
    assert_eq!(
        admit(&mut terms(&mut s), &[record], &[second, first]),
        Err(LemmaRefusal::Clause(0))
    );
}

#[test]
fn lemma_source_missing_record_and_duplicate_row() {
    let mut s = script(SCALAR);
    let (fxz, fyw) = (
        node(&mut s, SCALAR, "(f x z)"),
        node(&mut s, SCALAR, "(f y w)"),
    );
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: fyw,
    };
    let clause = derive(&mut terms(&mut s), &mut Witnesses::default(), record).unwrap()[0];
    let stray = node(&mut s, SCALAR, "(> x y)");
    for lemmas in [vec![clause, stray], vec![clause, clause]] {
        assert!(matches!(
            admit(&mut terms(&mut s), &[record], &lemmas),
            Err(LemmaRefusal::Count { .. })
        ));
    }
    assert_eq!(
        admit(&mut terms(&mut s), &[record], &[stray]),
        Err(LemmaRefusal::Clause(0))
    );
    assert!(matches!(
        admit(&mut terms(&mut s), &[], &[stray]),
        Err(LemmaRefusal::Count { .. })
    ));
}

/// The declarations of `s` under the generated names, printed by hand, followed by `body`.
fn abstract_text(s: &Script, body: &str) -> String {
    let mut text = String::new();
    for (name, sort) in &s.constants {
        let id = s.arena.lookup(&Node::Var(name.clone())).unwrap();
        text.push_str(&format!("(declare-fun v{id} () {})", sort.text()));
    }
    text.push_str(body);
    text
}

const ROOTS: &str = "(declare-fun x () Real)(declare-fun y () Real)(declare-fun f (Real) Real)\
                     (assert (= (- x y) 0.0))(assert (> (f x) (* 2.0 (f y))))";

/// The script of `ROOTS` with its two applications and the congruence lemma over them.
fn round() -> (Script, Id, Id, Id) {
    let mut s = script(ROOTS);
    let fx = node(&mut s, ROOTS, "(f x)");
    let fy = node(&mut s, ROOTS, "(f y)");
    let record = LemmaRecord::Congruence {
        first: fx,
        second: fy,
    };
    let lemma = derive(&mut terms(&mut s), &mut Witnesses::default(), record).unwrap()[0];
    (s, fx, fy, lemma)
}

fn printed(s: &Script, fx: Id, fy: Id, root: &str, lemma: &str) -> String {
    let x = s.arena.lookup(&Node::Var("x".into())).unwrap();
    let y = s.arena.lookup(&Node::Var("y".into())).unwrap();
    let body = format!(
        "(declare-fun a{fx} () Real)(declare-fun a{fy} () Real)\
         (assert (= (- v{x} v{y}) 0.0)){root}{lemma}"
    )
    .replace("FX", &format!("a{fx}"))
    .replace("FY", &format!("a{fy}"))
    .replace("VX", &format!("v{x}"))
    .replace("VY", &format!("v{y}"));
    abstract_text(s, &body)
}

#[test]
fn a_faithful_round_is_admitted() {
    let (s, fx, fy, lemma) = round();
    let text = printed(
        &s,
        fx,
        fy,
        "(assert (> FX (* 2.0 FY)))",
        "(assert (=> (= VX VY) (= FX FY)))",
    );
    assert_eq!(admit_round(&s, &forms(&text), &[lemma], true), Ok(()));
}

#[test]
fn root_exact_coefficient() {
    let (s, fx, fy, lemma) = round();
    for root in [
        "(assert (> FX (* 3.0 FY)))",
        "(assert (> FY (* 2.0 FX)))",
        "(assert (>= FX (* 2.0 FY)))",
    ] {
        let text = printed(&s, fx, fy, root, "(assert (=> (= VX VY) (= FX FY)))");
        assert!(
            admit_round(&s, &forms(&text), &[lemma], true).is_err(),
            "{root}"
        );
    }
}

#[test]
fn root_observed_term_symbol_swap() {
    let (s, fx, fy, lemma) = round();
    // The two application constants exchanged in the lemma, and declared at each other's sort.
    let text = printed(
        &s,
        fx,
        fy,
        "(assert (> FX (* 2.0 FY)))",
        "(assert (=> (= VX VY) (= FY FX)))",
    );
    assert!(admit_round(&s, &forms(&text), &[lemma], true).is_err());
}

#[test]
fn lemma_cannot_be_original() {
    let (s, fx, fy, lemma) = round();
    let text = printed(
        &s,
        fx,
        fy,
        "(assert (> FX (* 2.0 FY)))",
        "(assert (=> (= VX VY) (= FX FY)))",
    );
    // The lemma read as a third original root: no lemma is admitted in its place.
    assert!(admit_round(&s, &forms(&text), &[], true).is_err());
    // The lemma alone in place of an original root.
    let text = printed(&s, fx, fy, "", "(assert (=> (= VX VY) (= FX FY)))");
    assert!(admit_round(&s, &forms(&text), &[lemma], true).is_err());
}

#[test]
fn generated_name_input_collision() {
    let (s, fx, fy, lemma) = round();
    let faithful = printed(
        &s,
        fx,
        fy,
        "(assert (> FX (* 2.0 FY)))",
        "(assert (=> (= VX VY) (= FX FY)))",
    );
    let x = s.arena.lookup(&Node::Var("x".into())).unwrap();
    for altered in [
        // An input name in place of its generated constant.
        faithful.replace(
            &format!("(declare-fun v{x} () Real)"),
            "(declare-fun x () Real)",
        ),
        // One generated name declared twice.
        format!("(declare-fun a{fx} () Real){faithful}"),
        // A generated name with a leading zero.
        faithful.replace(&format!("a{fx}"), &format!("a0{fx}")),
        // An application constant declared at another sort.
        faithful.replace(
            &format!("(declare-fun a{fx} () Real)"),
            &format!("(declare-fun a{fx} () Bool)"),
        ),
    ] {
        assert!(
            admit_round(&s, &forms(&altered), &[lemma], true).is_err(),
            "{altered}"
        );
    }
}

#[test]
fn shared_definitions_are_walked_against_their_node() {
    let (s, fx, fy, lemma) = round();
    let x = s.arena.lookup(&Node::Var("x".into())).unwrap();
    let y = s.arena.lookup(&Node::Var("y".into())).unwrap();
    let difference = s.arena.lookup(&Node::App("-".into(), vec![x, y])).unwrap();
    let body = format!(
        "(declare-fun a{fx} () Real)(declare-fun a{fy} () Real)\
         (define-fun d{difference} () Real (- v{x} v{y}))\
         (assert (= d{difference} 0.0))(assert (> a{fx} (* 2.0 a{fy})))\
         (assert (=> (= v{x} v{y}) (= a{fx} a{fy})))"
    );
    let text = abstract_text(&s, &body);
    assert_eq!(admit_round(&s, &forms(&text), &[lemma], true), Ok(()));
    let altered = text.replace(&format!("(- v{x} v{y}))"), &format!("(- v{y} v{x}))"));
    assert!(admit_round(&s, &forms(&altered), &[lemma], true).is_err());
}

const ARRAYS: &str = "(declare-fun a () (Array Int Int))(declare-fun b () (Array Int Int))\
                      (declare-fun c () (Array Int Int))(declare-fun i () Int)(declare-fun j () Int)\
                      (declare-fun k () Int)(declare-fun v () Int)(declare-fun w () Int)\
                      (declare-fun n () (Array Int (Array Int Int)))\
                      (declare-fun m () (Array Int (Array Int Int)))";

/// The integer-lane script of `ARRAYS` and the node of each term of `texts` in its graph.
fn arrays<const N: usize>(texts: [&str; N]) -> (Script, [Id; N]) {
    let asserts: String = texts
        .iter()
        .map(|t| format!("(assert (= {t} {t}))"))
        .collect();
    let commands = forms(&format!("{ARRAYS}{asserts}"));
    let commands: Vec<&SExpr> = commands.iter().collect();
    let s = term::read(&commands, false).unwrap();
    let ids = std::array::from_fn(|index| {
        let Node::App(_, args) = s.arena.node(s.roots[index]) else {
            unreachable!("an equality")
        };
        args[0]
    });
    (s, ids)
}

fn var(s: &Script, name: &str) -> Id {
    s.arena.lookup(&Node::Var(name.into())).unwrap()
}

fn not(s: &mut Script, term: Id) -> Id {
    s.arena
        .intern(Node::App("not".into(), vec![term]), Sort::Bool)
}

fn select(s: &mut Script, array: Id, index: Id) -> Id {
    let element = s.arena.sort(array).element().cloned().unwrap();
    s.arena
        .intern(Node::App("select".into(), vec![array, index]), element)
}

#[test]
fn row_hit_requires_equal_index() {
    let (mut s, [read]) = arrays(["(select (store a i v) j)"]);
    let [i, j, k, v, w] = ["i", "j", "k", "v", "w"].map(|n| var(&s, n));
    let record = LemmaRecord::RowHit { read };
    let conclusion = equal(&mut s, read, v);
    let expected = golden(&mut s, &[(i, j)], conclusion);
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Ok(vec![expected])
    );
    let other_element = equal(&mut s, read, w);
    for forged in [
        // The index premise dropped.
        conclusion,
        // Another store element.
        golden(&mut s, &[(i, j)], other_element),
        // An unrelated index in the premise.
        golden(&mut s, &[(i, k)], conclusion),
    ] {
        assert_eq!(
            admit(&mut terms(&mut s), &[record], &[forged]),
            Err(LemmaRefusal::Clause(0))
        );
    }
    let (mut s, [plain]) = arrays(["(select a j)"]);
    assert_eq!(
        derive(
            &mut terms(&mut s),
            &mut Witnesses::default(),
            LemmaRecord::RowHit { read: plain }
        ),
        Err(LemmaRefusal::NotAReadOverWrite(plain))
    );
}

#[test]
fn row_miss_positive_index_equality() {
    let (mut s, [read, same_key]) =
        arrays(["(select (store a i v) j)", "(select (store a i v) i)"]);
    let [a, b, i, j, k] = ["a", "b", "i", "j", "k"].map(|n| var(&s, n));
    let record = LemmaRecord::RowMiss { read };
    let below = select(&mut s, a, j);
    let conclusion = equal(&mut s, read, below);
    let same = equal(&mut s, i, j);
    let differ = not(&mut s, same);
    let expected = s
        .arena
        .intern(Node::App("=>".into(), vec![differ, conclusion]), Sort::Bool);
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Ok(vec![expected])
    );
    let other_base = select(&mut s, b, j);
    let other_base = equal(&mut s, read, other_base);
    let other_index = select(&mut s, a, k);
    let other_index = equal(&mut s, read, other_index);
    for forged in [
        // The index premise with its polarity flipped.
        golden(&mut s, &[(i, j)], conclusion),
        // Another base, and another index on the base.
        s.arena
            .intern(Node::App("=>".into(), vec![differ, other_base]), Sort::Bool),
        s.arena.intern(
            Node::App("=>".into(), vec![differ, other_index]),
            Sort::Bool,
        ),
    ] {
        assert_eq!(
            admit(&mut terms(&mut s), &[record], &[forged]),
            Err(LemmaRefusal::Clause(0))
        );
    }
    assert_eq!(
        derive(
            &mut terms(&mut s),
            &mut Witnesses::default(),
            LemmaRecord::RowMiss { read: same_key }
        ),
        Err(LemmaRefusal::Identical)
    );
}

#[test]
fn read_congruence_own_array_premise() {
    let (mut s, [first, second, third]) = arrays(["(select a i)", "(select b j)", "(select a j)"]);
    let [a, b, c, i, j] = ["a", "b", "c", "i", "j"].map(|n| var(&s, n));
    let record = LemmaRecord::ReadCongruence { first, second };
    let conclusion = equal(&mut s, first, second);
    let expected = golden(&mut s, &[(i, j), (a, b)], conclusion);
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Ok(vec![expected])
    );
    for forged in [
        // The array premise dropped.
        golden(&mut s, &[(i, j)], conclusion),
        // Another pair's array equality.
        golden(&mut s, &[(i, j), (a, c)], conclusion),
    ] {
        assert_eq!(
            admit(&mut terms(&mut s), &[record], &[forged]),
            Err(LemmaRefusal::Clause(0))
        );
    }
    // One array on both sides: only the index premise.
    let conclusion = equal(&mut s, first, third);
    let expected = golden(&mut s, &[(i, j)], conclusion);
    let record = LemmaRecord::ReadCongruence {
        first,
        second: third,
    };
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Ok(vec![expected])
    );
}

/// The extensionality clause of `left` and `right` at witness `number`, written by hand.
fn extensional(s: &mut Script, left: Id, right: Id, number: u32) -> Id {
    let witness = s.arena.intern(Node::Fresh(number), Sort::Int);
    let (a, b) = if left <= right {
        (left, right)
    } else {
        (right, left)
    };
    let (at_a, at_b) = (select(s, a, witness), select(s, b, witness));
    let agree = equal(s, at_a, at_b);
    let equal_arrays = equal(s, a, b);
    s.arena.intern(
        Node::App("=>".into(), vec![agree, equal_arrays]),
        Sort::Bool,
    )
}

#[test]
fn witness_two_pairs_one_round() {
    let (mut s, []) = arrays([]);
    let [a, b, c] = ["a", "b", "c"].map(|n| var(&s, n));
    let records = [
        LemmaRecord::Extensionality { left: a, right: b },
        LemmaRecord::Extensionality { left: c, right: a },
    ];
    let first = extensional(&mut s, a, b, 0);
    let second = extensional(&mut s, a, c, 1);
    assert_eq!(
        admit(&mut terms(&mut s), &records, &[first, second]),
        Ok(())
    );
    // The second pair on the first pair's witness.
    let shared = extensional(&mut s, a, c, 0);
    assert_eq!(
        admit(&mut terms(&mut s), &records, &[first, shared]),
        Err(LemmaRefusal::Clause(1))
    );
    // The same pair in either order keeps one witness.
    let mut witnesses = Witnesses::default();
    let ab = derive(&mut terms(&mut s), &mut witnesses, records[0]).unwrap();
    let ba = derive(
        &mut terms(&mut s),
        &mut witnesses,
        LemmaRecord::Extensionality { left: b, right: a },
    )
    .unwrap();
    assert_eq!(ab, ba);
}

#[test]
fn nested_witness_pair_injective() {
    let (mut s, []) = arrays([]);
    let [n, m] = ["n", "m"].map(|name| var(&s, name));
    let outer = extensional(&mut s, n, m, 0);
    let w0 = s.arena.intern(Node::Fresh(0), Sort::Int);
    let (child_n, child_m) = (select(&mut s, n, w0), select(&mut s, m, w0));
    let records = [
        LemmaRecord::Extensionality { left: n, right: m },
        LemmaRecord::Extensionality {
            left: child_n,
            right: child_m,
        },
    ];
    // The child pair holds the parent's witness in its terms and has its own.
    let child = extensional(&mut s, child_n, child_m, 1);
    assert_eq!(admit(&mut terms(&mut s), &records, &[outer, child]), Ok(()));
    let reused = extensional(&mut s, child_n, child_m, 0);
    assert_eq!(
        admit(&mut terms(&mut s), &records, &[outer, reused]),
        Err(LemmaRefusal::Clause(1))
    );
}

#[test]
fn witness_own_symbol_in_own_pair() {
    let (mut s, []) = arrays([]);
    let [n, m] = ["n", "m"].map(|name| var(&s, name));
    let w0 = s.arena.intern(Node::Fresh(0), Sort::Int);
    let (child_n, child_m) = (select(&mut s, n, w0), select(&mut s, m, w0));
    // The child pair first: its terms hold witness 0, the number it would take.
    let record = LemmaRecord::Extensionality {
        left: child_n,
        right: child_m,
    };
    assert_eq!(
        derive(&mut terms(&mut s), &mut Witnesses::default(), record),
        Err(LemmaRefusal::Witness)
    );
}

#[test]
fn witness_forward_reference() {
    let (mut s, []) = arrays([]);
    let [a, b, n, m] = ["a", "b", "n", "m"].map(|name| var(&s, name));
    let w5 = s.arena.intern(Node::Fresh(5), Sort::Int);
    let (child_n, child_m) = (select(&mut s, n, w5), select(&mut s, m, w5));
    let mut witnesses = Witnesses::default();
    assert_eq!(witnesses.number(&terms(&mut s), a, b), Ok(0));
    assert_eq!(
        witnesses.number(&terms(&mut s), child_n, child_m),
        Err(LemmaRefusal::Witness)
    );
    assert_eq!(witnesses.audit(&terms(&mut s)), Ok(()));
    let records = [
        LemmaRecord::Extensionality { left: a, right: b },
        LemmaRecord::Extensionality {
            left: child_n,
            right: child_m,
        },
    ];
    let first = extensional(&mut s, a, b, 0);
    let second = extensional(&mut s, child_n, child_m, 1);
    assert_eq!(
        admit(&mut terms(&mut s), &records, &[first, second]),
        Err(LemmaRefusal::Witness)
    );
}

/// `(=> (and premises) conclusion)` over premise atoms written by hand.
fn clause_over(s: &mut Script, premises: Vec<Id>, conclusion: Id) -> Id {
    let premise = s
        .arena
        .intern(Node::App("and".into(), premises), Sort::Bool);
    s.arena.intern(
        Node::App("=>".into(), vec![premise, conclusion]),
        Sort::Bool,
    )
}

fn relation(s: &mut Script, head: &str, a: Id, b: Id) -> Id {
    s.arena
        .intern(Node::App(head.into(), vec![a, b]), Sort::Bool)
}

#[test]
fn lemma_relations_and_keys_are_exact() {
    let mut s = script(SCALAR);
    let (fxz, fyw) = (
        node(&mut s, SCALAR, "(f x z)"),
        node(&mut s, SCALAR, "(f y w)"),
    );
    let [x, y, z, w] = ["x", "y", "z", "w"].map(|n| node(&mut s, SCALAR, n));
    let record = LemmaRecord::Congruence {
        first: fxz,
        second: fyw,
    };
    let (xy, zw, conclusion) = (
        equal(&mut s, x, y),
        equal(&mut s, z, w),
        equal(&mut s, fxz, fyw),
    );
    let le = relation(&mut s, "<=", x, y);
    let lt = relation(&mut s, "<", x, y);
    let weak_conclusion = relation(&mut s, "<=", fxz, fyw);
    for forged in [
        // A premise equality replaced by `<=`, then by `<`.
        clause_over(&mut s, vec![le, zw], conclusion),
        clause_over(&mut s, vec![lt, zw], conclusion),
        // The conclusion equality replaced by `<=`.
        clause_over(&mut s, vec![xy, zw], weak_conclusion),
    ] {
        assert_eq!(
            admit(&mut terms(&mut s), &[record], &[forged]),
            Err(LemmaRefusal::Clause(0))
        );
    }
    // The application of f to 2x keeps its scale: its premise is not x = y.
    let f2x = node(&mut s, SCALAR, "(f (* 2.0 x) z)");
    let two_x = node(&mut s, SCALAR, "(* 2.0 x)");
    let record = LemmaRecord::Congruence {
        first: f2x,
        second: fyw,
    };
    let conclusion = equal(&mut s, f2x, fyw);
    let expected = golden(&mut s, &[(two_x, y), (z, w)], conclusion);
    let merged = golden(&mut s, &[(x, y), (z, w)], conclusion);
    assert_eq!(admit(&mut terms(&mut s), &[record], &[expected]), Ok(()));
    assert_eq!(
        admit(&mut terms(&mut s), &[record], &[merged]),
        Err(LemmaRefusal::Clause(0))
    );
    // The application of f to (z, x) keeps its argument positions.
    let fzx = node(&mut s, SCALAR, "(f z x)");
    let record = LemmaRecord::Congruence {
        first: fzx,
        second: fyw,
    };
    let conclusion = equal(&mut s, fzx, fyw);
    let expected = golden(&mut s, &[(z, y), (x, w)], conclusion);
    let permuted = golden(&mut s, &[(x, y), (z, w)], conclusion);
    assert_eq!(admit(&mut terms(&mut s), &[record], &[expected]), Ok(()));
    assert_eq!(
        admit(&mut terms(&mut s), &[record], &[permuted]),
        Err(LemmaRefusal::Clause(0))
    );
}

thread_local! {
    /// The rounds the tamper reached on this test's thread.
    static TAMPERED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn tampered() -> usize {
    TAMPERED.with(std::cell::Cell::get)
}

fn count_round() {
    TAMPERED.with(|n| n.set(n.get() + 1));
}

fn count_only(_: &mut Script, _: &mut String, _: &mut [Id]) {
    count_round();
}

/// Scales the first printed `(* 2.0 …)` by a quarter: the round no longer prints its roots.
fn quarter_a_coefficient(_: &mut Script, text: &mut String, _: &mut [Id]) {
    count_round();
    assert!(text.contains("(* 2.0 "), "{text}");
    *text = text.replacen("(* 2.0 ", "(* 0.5 ", 1);
}

/// The end of the balanced form that opens at byte `start` of `text`.
fn form_end(text: &str, start: usize) -> usize {
    let mut depth = 0usize;
    for (offset, byte) in text.bytes().enumerate().skip(start) {
        match byte {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return offset + 1;
                }
            }
            _ => {}
        }
    }
    unreachable!("a balanced form")
}

/// Drops the premise of the first lemma `(=> premise conclusion)`, in the lemma list and in the
/// printed assertion of that lemma, so the printed round still walks against the graph.
fn drop_a_premise(script: &mut Script, text: &mut String, lemmas: &mut [Id]) {
    let Some(k) = lemmas
        .iter()
        .position(|&l| matches!(script.arena.node(l), Node::App(head, _) if head == "=>"))
    else {
        return;
    };
    count_round();
    let Node::App(_, parts) = script.arena.node(lemmas[k]).clone() else {
        unreachable!("an implication")
    };
    lemmas[k] = parts[1];
    let start = text
        .match_indices("(assert ")
        .nth(script.roots.len() + k)
        .expect("the lemma's assertion")
        .0;
    let end = form_end(text, start);
    let inner = "(assert ".len();
    let implication = &text[start + inner..end - 1];
    assert!(implication.starts_with("(=> "), "{implication}");
    let premise_start = "(=> ".len();
    let premise_end = if implication.as_bytes()[premise_start] == b'(' {
        form_end(implication, premise_start)
    } else {
        implication[premise_start..].find(' ').unwrap() + premise_start
    };
    let conclusion = implication[premise_end + 1..implication.len() - 1].to_owned();
    text.replace_range(start..end, &format!("(assert {conclusion})"));
}

/// Checks `source` at the Trusted level with `tamper` on every refinement round.
fn tampered_check(source: &str, tamper: refine::tamper::Tamper) -> (Decision, Driver) {
    let mut driver = driver("QF_UFLRA", source);
    refine::tamper::set(Some(tamper));
    let decision = driver.check_at(control(), UnsatEvidenceLevel::Trusted);
    refine::tamper::set(None);
    (decision.unwrap(), driver)
}

#[test]
fn a_perturbed_coefficient_is_not_admitted() {
    // Sat as written; the perturbed round (0.5x > 1 and x < 1) is refuted.
    let source = "(declare-fun x () Real)(declare-fun f (Real) Real)\
                  (assert (> (* 2.0 x) 1.0))(assert (< x 1.0))(assert (= (f x) x))";
    let (decision, driver) = tampered_check(source, quarter_a_coefficient);
    assert!(tampered() > 0);
    assert_eq!(decision, Decision::Unknown);
    let reason = driver.reason().unwrap();
    assert!(reason.starts_with("round not admitted"), "{reason}");
}

#[test]
fn a_dropped_premise_is_not_admitted() {
    // Sat as written (x = 0, y = 1): the first candidate puts x and y at 0, so the second round
    // carries x = y => f(x) = f(y); without its premise that round is refuted.
    let source = "(declare-fun x () Real)(declare-fun y () Real)(declare-fun f (Real) Real)\
                  (assert (>= x 0.0))(assert (<= x 0.0))(assert (>= y 0.0))(assert (<= y 1.0))\
                  (assert (= (f x) 1.0))(assert (= (f y) 2.0))";
    let (decision, driver) = tampered_check(source, drop_a_premise);
    assert!(
        tampered() > 0,
        "no round carried a lemma: {:?}",
        driver.reason()
    );
    assert_eq!(decision, Decision::Unknown);
    let reason = driver.reason().unwrap();
    assert!(reason.starts_with("lemmas not admitted"), "{reason}");
}

#[test]
fn native_integer_round_admission_refuses_an_altered_coefficient() {
    fn alter(_: &mut Script, text: &mut String, _: &mut [Id]) {
        count_round();
        assert!(text.contains("(* 2 "), "{text}");
        *text = text.replacen("(* 2 ", "(* 1 ", 1);
    }
    let source = "(declare-fun x () Int)(declare-fun f (Int) Int)\
        (assert (> (* 2 x) 1))(assert (< x 2))\
        (assert (= (mod x 2) 1))(assert (= (f x) x))";
    for required in [UnsatEvidenceLevel::Trusted, UnsatEvidenceLevel::Lemma] {
        let mut driver = driver("QF_UFLIA", source);
        assert_eq!(driver.check_at(control(), required).unwrap(), Decision::Sat);
        refine::tamper::set(Some(alter));
        let decision = driver.check_at(control(), required);
        refine::tamper::set(None);
        assert!(tampered() > 0);
        assert_eq!(decision.unwrap(), Decision::Unknown);
        assert!(driver.reason().unwrap().starts_with("round not admitted"));
    }
}

#[test]
fn native_integer_round_admission_refuses_an_altered_lemma_list() {
    let source = "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)\
        (assert (>= x 0))(assert (<= x 0))(assert (>= y 0))(assert (<= y 1))\
        (assert (= (mod x 2) 0))(assert (= (f x) 1))(assert (= (f y) 2))";
    for required in [UnsatEvidenceLevel::Trusted, UnsatEvidenceLevel::Lemma] {
        let mut driver = driver("QF_UFLIA", source);
        assert_eq!(driver.check_at(control(), required).unwrap(), Decision::Sat);
        refine::tamper::set(Some(drop_a_premise));
        let decision = driver.check_at(control(), required);
        refine::tamper::set(None);
        assert!(tampered() > 0);
        assert_eq!(decision.unwrap(), Decision::Unknown);
        assert!(driver.reason().unwrap().starts_with("lemmas not admitted"));
    }
}

#[test]
fn only_a_refinement_round_reaches_the_tamper() {
    // This integer script finishes in the relaxation, before a native refinement round.
    let source = "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)\
                  (assert (>= x 0))(assert (<= x 0))(assert (>= y 0))(assert (<= y 1))\
                  (assert (= (f x) 1))(assert (= (f y) 2))";
    let mut integer = driver("QF_UFLIA", source);
    refine::tamper::set(Some(count_only));
    let decision = integer.check_at(control(), UnsatEvidenceLevel::Trusted);
    refine::tamper::set(None);
    assert_eq!(decision.unwrap(), Decision::Sat, "{:?}", integer.reason());
    assert_eq!(tampered(), 0);
    // The Real lane's rounds do.
    let real = source.replace("Int", "Real").replace(" 0)", " 0.0)");
    let real = real.replace(" 1)", " 1.0)").replace(" 2)", " 2.0)");
    let (decision, driver) = tampered_check(&real, count_only);
    assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
    assert!(tampered() > 0);
}

#[test]
fn walked_definitions_constants_and_names() {
    let (s, fx, fy, lemma) = round();
    let x = s.arena.lookup(&Node::Var("x".into())).unwrap();
    let y = s.arena.lookup(&Node::Var("y".into())).unwrap();
    let difference = s.arena.lookup(&Node::App("-".into(), vec![x, y])).unwrap();
    let scaled = s
        .arena
        .lookup(&Node::App(
            "*".into(),
            vec![
                s.arena
                    .lookup(&Node::Number(rug::Rational::from(2)))
                    .unwrap(),
                fy,
            ],
        ))
        .unwrap();
    let body = format!(
        "(declare-fun a{fx} () Real)(declare-fun a{fy} () Real)\
         (define-fun d{difference} () Real (- v{x} v{y}))\
         (assert (= d{difference} 0.0))(assert (> a{fx} (* 2.0 a{fy})))\
         (assert (=> (= v{x} v{y}) (= a{fx} a{fy})))"
    );
    let text = abstract_text(&s, &body);
    assert_eq!(admit_round(&s, &forms(&text), &[lemma], true), Ok(()));
    for altered in [
        // A definition printed for another node.
        text.replace(&format!("d{difference}"), &format!("d{scaled}")),
        // A definition for an abstracted node.
        text.replace(&format!("d{difference}"), &format!("d{fx}")),
        // A definition of another sort.
        text.replace(
            &format!("(define-fun d{difference} () Real"),
            &format!("(define-fun d{difference} () Bool"),
        ),
    ] {
        assert!(
            admit_round(&s, &forms(&altered), &[lemma], true).is_err(),
            "{altered}"
        );
    }
    // The two constants' names exchanged in a root.
    let faithful = printed(
        &s,
        fx,
        fy,
        "(assert (> FX (* 2.0 FY)))",
        "(assert (=> (= VX VY) (= FX FY)))",
    );
    assert_eq!(admit_round(&s, &forms(&faithful), &[lemma], true), Ok(()));
    let swapped = faithful.replace(&format!("(- v{x} v{y})"), &format!("(- v{y} v{x})"));
    assert!(admit_round(&s, &forms(&swapped), &[lemma], true).is_err());
    // A Boolean constant printed as the other.
    let source = "(declare-fun x () Real)(assert (or false (> x 0.0)))";
    let s = script(source);
    let x = s.arena.lookup(&Node::Var("x".into())).unwrap();
    let text = abstract_text(&s, &format!("(assert (or false (> v{x} 0.0)))"));
    assert_eq!(admit_round(&s, &forms(&text), &[], true), Ok(()));
    let swapped = text.replace("false", "true");
    assert!(admit_round(&s, &forms(&swapped), &[], true).is_err());
}
