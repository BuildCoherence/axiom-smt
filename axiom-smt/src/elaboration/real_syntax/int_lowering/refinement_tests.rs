use std::rc::Rc;

use super::super::lowering::pipe::{read_integer, Parsed};
use super::super::lowering::{bind_integer_refinement, Unbound};
use super::super::RealSyntaxLogic;
use super::*;
use crate::certify::UnsatEvidenceLevel;
use crate::engine::theory::lra::problem::{Node, Problem};
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{ReadOutcome, SExpr, SExprReader};

const DECLARATIONS: &str = "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const a Int)(declare-const b Int)(declare-const p Bool)(declare-const q Bool)";
const CONGRUENCE: &str = "(=> (= x y) (= a b))";

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("test");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    forms
}

struct Fixture {
    parsed: Parsed,
    prepared: pipe::Prepared,
    lemmas: Vec<Vec<SExpr>>,
    problem: Problem,
    sources: Vec<RowSource>,
}

impl Fixture {
    fn new(roots: &str, lemmas: &[&str]) -> Self {
        let bytes = format!("{DECLARATIONS}{roots}(check-sat)");
        let lemmas: Vec<_> = lemmas.iter().map(|text| forms(text)).collect();
        let control = control();
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: usize::MAX,
        };
        let prepared = refinement::prepare(
            bytes.as_bytes(),
            RealSyntaxLogic::QfLia,
            &lemmas,
            &mut meter,
        )
        .unwrap();
        let parsed = read_integer(&mut bytes.as_bytes(), &control, RealSyntaxLogic::QfLia).unwrap();
        let problem = backend::problem(&prepared.lowered, &mut meter).unwrap();
        let sources = backend::sources(&prepared.lowered);
        Self {
            parsed,
            prepared,
            lemmas,
            problem,
            sources,
        }
    }

    fn bind(&self) -> Result<(), Unbound> {
        bind_integer_refinement(
            &self.parsed,
            &self.lemmas,
            &self.prepared.lowered,
            &self.prepared.originals.symbols,
            &self.problem,
            &self.sources,
            &control(),
        )
        .map(|_| ())
    }

    fn lemma_position(&self) -> usize {
        self.sources
            .iter()
            .position(|source| matches!(source, RowSource::Lemma { .. }))
            .unwrap()
    }
}

#[test]
fn integer_partition_binds_roots_and_exact_derived_lemmas() {
    let fixture = Fixture::new("(assert (= x y))(assert (distinct a b))", &[CONGRUENCE]);
    assert_eq!(fixture.bind(), Ok(()));
    assert_eq!(fixture.prepared.originals.roots.len(), 2);
    assert_eq!(fixture.prepared.lowered.original_roots.len(), 2);
}

#[test]
fn integer_lemma_lowering_rejects_changed_coefficient_and_dropped_premise() {
    for actual in [
        "(=> (= (* 2 x) y) (= a b))",
        "(= a b)",
        "(=> (<= x y) (= a b))",
        "(=> (< x y) (= a b))",
        "(=> (= x y) (<= a b))",
    ] {
        let mut fixture = Fixture::new("(assert (= x y))", &[actual]);
        fixture.lemmas = vec![forms(CONGRUENCE)];
        assert!(fixture.bind().is_err(), "{actual}");
    }
}

#[test]
fn integer_partition_requires_every_root_and_clause_once() {
    for which in 0..9 {
        let mut f = Fixture::new("(assert (= x y))", &[CONGRUENCE]);
        let at = f.lemma_position();
        match which {
            0 => {
                f.problem.assertions.remove(at);
                f.sources.remove(at);
            }
            1 => {
                f.problem.assertions.push(f.problem.assertions[at]);
                f.sources.push(f.sources[at]);
            }
            2 => {
                f.sources[at] = RowSource::Lemma {
                    record: 1,
                    clause: 0,
                }
            }
            3 => {
                f.sources[at] = RowSource::Lemma {
                    record: 0,
                    clause: 1,
                }
            }
            4 => f.sources[at] = RowSource::Root(0),
            5 => {
                f.problem.assertions.remove(0);
                f.sources.remove(0);
            }
            6 => {
                f.sources.pop();
            }
            7 => f.problem.assertions[at] = f.problem.nodes.len(),
            8 => f.sources.push(RowSource::Definition),
            _ => unreachable!(),
        }
        assert!(f.bind().is_err(), "alteration {which}");
    }
}

#[test]
fn integer_boolean_congruence_requires_both_clauses() {
    let mut f = Fixture::new(
        "(assert (= x y))(assert p)",
        &["(=> (and (= x y) p) q)(=> (and (= x y) q) p)"],
    );
    assert_eq!(f.bind(), Ok(()));
    let at = f
        .sources
        .iter()
        .position(|s| {
            *s == RowSource::Lemma {
                record: 0,
                clause: 1,
            }
        })
        .unwrap();
    f.problem.assertions.remove(at);
    f.sources.remove(at);
    assert!(f.bind().is_err());
}

#[test]
fn integer_root_count_indices_and_formula_are_exact() {
    for alteration in 0..3 {
        let mut f = Fixture::new("(assert (= x y))", &[CONGRUENCE]);
        match alteration {
            0 => f.parsed.forms.clear(),
            1 => f.sources[0] = RowSource::Root(1),
            2 => f.parsed.forms = forms("(= (+ x 1) y)"),
            _ => unreachable!(),
        }
        assert!(f.bind().is_err());
    }
}

#[test]
fn integer_definition_multiset_and_source_authority_are_exact() {
    for alteration in 0..5 {
        let mut f = Fixture::new("(assert p)", &["(=> (= (div x 3) y) (= a b))"]);
        assert_eq!(f.bind(), Ok(()));
        let d = f
            .sources
            .iter()
            .position(|s| *s == RowSource::Definition)
            .unwrap();
        let l = f.lemma_position();
        match alteration {
            0 => {
                f.problem.assertions.remove(d);
                f.sources.remove(d);
            }
            1 => {
                f.problem.assertions.push(f.problem.assertions[d]);
                f.sources.push(RowSource::Definition);
            }
            2 => f.sources.swap(d, l),
            3 => f.sources[l] = RowSource::Definition,
            4 => {
                let r = f
                    .sources
                    .iter()
                    .position(|s| matches!(s, RowSource::Root(_)))
                    .unwrap();
                f.sources.swap(r, l);
            }
            _ => unreachable!(),
        }
        assert!(f.bind().is_err(), "alteration {alteration}");
    }
}

#[test]
fn integer_claims_include_lemma_only_div_mod_ite_and_abs() {
    for leaf in ["(div x 3)", "(mod x 3)", "(ite p x y)", "(abs x)"] {
        let lemma = format!("(=> (= {leaf} y) (= a b))");
        let f = Fixture::new("(assert true)", &[&lemma]);
        assert_eq!(f.bind(), Ok(()), "{leaf}");
        assert!(!f.prepared.lowered.claims.is_empty());
    }
}

#[test]
fn lemma_only_mod_ite_abs_require_definitions_and_their_own_columns() {
    for leaf in ["(mod x 3)", "(ite p x y)", "(abs x)"] {
        let lemma = format!("(=> (= {leaf} y) (= a b))");
        for missing in [true, false] {
            let mut f = Fixture::new("(assert true)", &[&lemma]);
            assert_eq!(f.bind(), Ok(()));
            let at = f
                .sources
                .iter()
                .position(|s| *s == RowSource::Definition)
                .unwrap();
            if missing {
                f.problem.assertions.remove(at);
                f.sources.remove(at);
            } else {
                let mut node = f.problem.assertions[at];
                while let Node::Implies(_, child) = f.problem.nodes[node] {
                    node = child;
                }
                let Node::Atom(atom) = f.problem.nodes[node] else {
                    panic!("a definition atom")
                };
                let expression = &mut f.problem.atoms[atom].left;
                let variable = &mut expression.terms[0].0;
                *variable = (*variable + 1) % f.prepared.lowered.input.integer_variables;
            }
            assert!(f.bind().is_err(), "{leaf}, missing={missing}");
        }
    }
}

#[test]
fn integer_term_claim_key_identity_and_sort_are_checked() {
    for alteration in 0..4 {
        let mut f = Fixture::new("(assert true)", &[CONGRUENCE]);
        let symbol = f
            .prepared
            .originals
            .symbols
            .iter()
            .position(|s| s.name == "x")
            .unwrap();
        let variable = f
            .prepared
            .lowered
            .claims
            .iter()
            .position(|c| matches!(c, Claim::Symbol(s) if *s as usize == symbol))
            .unwrap();
        match alteration {
            0 => {
                let y = f
                    .prepared
                    .originals
                    .symbols
                    .iter()
                    .position(|s| s.name == "y")
                    .unwrap();
                f.prepared.lowered.claims[variable] = Claim::Symbol(y as u32);
            }
            1 => {
                let x = f.parsed.environment.symbol_by_name["x"];
                f.parsed.environment.symbols[x].result_sort = super::super::RealSyntaxSort::Real;
            }
            2 => f.prepared.lowered.claims[variable] = Claim::Symbol(u32::MAX),
            3 => {
                let x = f.parsed.environment.symbol_by_name["x"];
                f.parsed.environment.symbols[x]
                    .arg_sorts
                    .push(super::super::RealSyntaxSort::Integer);
            }
            _ => unreachable!(),
        }
        assert!(f.bind().is_err(), "alteration {alteration}");
    }
}

#[test]
fn integer_atom_proxy_is_one() {
    let mut f = Fixture::new("(assert p)", &["(=> p q)"]);
    assert_eq!(f.bind(), Ok(()));
    let at = f
        .sources
        .iter()
        .position(|s| *s == RowSource::Root(0))
        .unwrap();
    let Node::Atom(atom) = f.problem.nodes[f.problem.assertions[at]] else {
        panic!("proxy atom")
    };
    f.problem.atoms[atom].right.constant = q(0);
    assert!(f.bind().is_err());
}

#[test]
fn integer_claims_refuse_conditions_outside_the_problem_and_wrong_columns() {
    for alteration in 0..2 {
        let mut f = Fixture::new("(assert true)", &["(=> (= (ite p x y) a) (= a b))"]);
        let claim = f
            .prepared
            .lowered
            .claims
            .iter_mut()
            .find(|c| matches!(c, Claim::Ite(..)))
            .unwrap();
        let Claim::Ite(condition, then, _) = claim else {
            unreachable!()
        };
        if alteration == 0 {
            *condition = f.problem.nodes.len();
        } else {
            then.terms[0].0 = f.problem.variables;
        }
        assert!(f.bind().is_err());
    }
}

#[test]
fn integer_refinement_refuses_unsupported_lemma_leaves() {
    for leaf in [
        "(* x y)",
        "(div x y)",
        "(div x 0)",
        "(to_real x)",
        "unknown",
        "x",
    ] {
        let bytes = format!("{DECLARATIONS}(assert true)(check-sat)");
        let text = if leaf == "x" {
            "x".into()
        } else {
            format!("(= {leaf} a)")
        };
        let c = control();
        let mut meter = Meter {
            control: &c,
            used: 0,
            bound: usize::MAX,
            bits: usize::MAX,
        };
        assert!(
            refinement::prepare(
                bytes.as_bytes(),
                RealSyntaxLogic::QfLia,
                &[forms(&text)],
                &mut meter
            )
            .is_err(),
            "{leaf}"
        );
    }
}

#[test]
fn integer_refinement_checked_dispatch_and_trusted_policy() {
    for required in [UnsatEvidenceLevel::Trusted, UnsatEvidenceLevel::Lemma] {
        let bytes = format!("{DECLARATIONS}(assert (= x y))(assert (distinct a b))(check-sat)");
        let (row, level) = pipe::run_refinement(
            &mut bytes.as_bytes(),
            RealSyntaxLogic::QfLia,
            &[forms(CONGRUENCE)],
            control(),
            required,
        );
        assert_eq!(
            row.outcome,
            Outcome::Unsat,
            "{required:?}: {:?}",
            row.outcome
        );
        assert!(level.unwrap().satisfies(required));
    }
}

#[test]
fn integer_refinement_sat_control_and_stop_do_not_earn_unsat() {
    let bytes = format!("{DECLARATIONS}(assert (= x y))(assert (= a b))(check-sat)");
    let (row, level) = pipe::run_refinement(
        &mut bytes.as_bytes(),
        RealSyntaxLogic::QfLia,
        &[forms(CONGRUENCE)],
        control(),
        UnsatEvidenceLevel::Lemma,
    );
    assert_eq!(row.outcome, Outcome::CheckedSat);
    assert!(row.model.is_some());
    assert_eq!(level, None);
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let c = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    }));
    let (row, level) = pipe::run_refinement(
        &mut bytes.as_bytes(),
        RealSyntaxLogic::QfLia,
        &[forms(CONGRUENCE)],
        c,
        UnsatEvidenceLevel::Lemma,
    );
    assert!(!matches!(row.outcome, Outcome::Unsat | Outcome::CheckedSat));
    assert_eq!(level, None);
}

#[test]
fn integer_refinement_refuses_budget_and_reader_failure() {
    let bytes = format!("{DECLARATIONS}(assert true)(check-sat)");
    let c = control();
    let mut meter = Meter {
        control: &c,
        used: 0,
        bound: 0,
        bits: usize::MAX,
    };
    assert!(matches!(
        refinement::prepare(
            bytes.as_bytes(),
            RealSyntaxLogic::QfLia,
            &[forms(CONGRUENCE)],
            &mut meter
        ),
        Err(Failure::Incomplete { .. })
    ));
    let mut meter = Meter {
        control: &c,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(refinement::prepare(b"(", RealSyntaxLogic::QfLia, &[], &mut meter).is_err());
}

#[test]
#[ignore]
fn definition_prefix_growth() {
    let count: usize = std::env::var("SETUP_SCALE_SIZE").unwrap().parse().unwrap();
    let mut bytes = String::from("(set-logic QF_LIA)(declare-const x Int)");
    for index in 0..count {
        use std::fmt::Write;
        write!(&mut bytes, "(define-fun d{index} () Int {index})").unwrap();
    }
    for _ in 0..count {
        bytes.push_str("(assert (>= x 0))");
    }
    bytes.push_str("(check-sat)");
    for _ in 0..2 {
        let control = control();
        let mut meter = Meter {
            control: &control,
            used: 0,
            bound: usize::MAX,
            bits: usize::MAX,
        };
        let expanded = std::env::var("SETUP_SCALE_EXPANDED").as_deref() == Ok("1");
        let prepared = refinement::prepare_mode(
            bytes.as_bytes(),
            RealSyntaxLogic::QfLia,
            &[],
            &mut meter,
            expanded,
        )
        .unwrap();
        assert_eq!(prepared.originals.roots.len(), count);
        std::hint::black_box(prepared);
    }
}
