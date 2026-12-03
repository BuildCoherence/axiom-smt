use super::*;
use crate::check_control::CheckControl;
use crate::engine::fp::front;
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprReader};
use std::hash::{Hash, Hasher};

#[test]
fn unpack_normalization_matches_single_bit_steps_for_all_small_inputs() {
    let blast = Blast::default();
    let mut disagreements = Vec::new();
    for (ordinal, (exponent, precision)) in [(2, 2), (3, 3), (3, 5), (4, 7)].into_iter().enumerate()
    {
        let format = Format::new(exponent, precision).unwrap();
        let value = blast.variable(ordinal, Sort::Float(format));
        for width in [10, 13, 18] {
            let raw = blast.ext(value, format.width() - 2, precision - 1);
            let normal = blast.nonzero(raw);
            let mut exp = blast.sub(
                blast.ite(normal, blast.resize(raw, width), blast.literal(1, width)),
                blast.signed(format.bias(), width),
            );
            let mut sig = blast.cat(blast.as_bit(normal), blast.ext(value, precision - 2, 0));
            for _ in 0..precision - 1 {
                let shift = blast.and(blast.not(blast.bit(sig, precision - 1)), blast.nonzero(sig));
                sig = blast.ite(
                    shift,
                    blast.op(Op::Shl, &[sig, blast.literal(1, precision)]),
                    sig,
                );
                exp = blast.ite(shift, blast.sub(exp, blast.literal(1, width)), exp);
            }
            let actual = blast.unpack_with_width(format, value, width);
            disagreements.push(blast.not(blast.eq(sig, actual.sig)));
            disagreements.push(blast.not(blast.eq(exp, actual.exp)));
        }
    }
    let root = blast.op(Op::Or, &disagreements);
    let limits = CheckLimits::default();
    let (mut session, _) = blast.lower(&[root], &CheckControl::new(&limits)).unwrap();
    assert_eq!(
        session.check(&[], limits).unwrap(),
        crate::session::CheckStatus::Unsat
    );
}

fn commands(script: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("fp-preparation");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        if front::list(&form)
            .ok()
            .and_then(|xs| xs.first())
            .and_then(front::atom)
            .is_some_and(|head| {
                matches!(
                    head,
                    "declare-const" | "declare-fun" | "define-sort" | "define-fun" | "assert"
                )
            })
        {
            forms.push(form);
        }
    }
    forms
}

fn compare(script: &str, real: bool) {
    let forms = commands(script);
    let refs = forms.iter().collect::<Vec<_>>();
    let limits = CheckLimits::default();
    let candidate = if real {
        front::Input::read_reals(&refs, &CheckControl::new(&limits))
    } else {
        front::Input::read(&refs, &CheckControl::new(&limits))
    };
    let reference = if real {
        front::Input::read_without_call_cache(&refs, &CheckControl::new(&limits), true)
    } else {
        front::Input::read_without_call_cache(&refs, &CheckControl::new(&limits), false)
    };
    if !real {
        let reference =
            front::Input::read_without_call_cache(&refs, &CheckControl::new(&limits), false);
        let aliases = front::read_with_nullary_aliases(&refs, &CheckControl::new(&limits));
        match (reference, aliases) {
            (Ok(reference), Ok(aliases)) => {
                assert_eq!(reference.constants, aliases.constants);
                assert_eq!(reference.roots, aliases.roots);
                assert_eq!(
                    *reference.blast.nodes.borrow(),
                    *aliases.blast.nodes.borrow()
                );
                assert_eq!(
                    *reference.blast.requirements.borrow(),
                    *aliases.blast.requirements.borrow()
                );
            }
            (Err(reference), Err(aliases)) => assert_eq!(reference, aliases),
            _ => panic!("nullary aliases changed the reader outcome"),
        }
    }
    match (candidate, reference) {
        (Ok(candidate), Ok(reference)) => {
            assert_eq!(candidate.constants, reference.constants);
            assert_eq!(candidate.roots, reference.roots);
            assert_eq!(
                *candidate.blast.nodes.borrow(),
                *reference.blast.nodes.borrow()
            );
            assert_eq!(
                *candidate.blast.cache.borrow(),
                *reference.blast.cache.borrow()
            );
            assert_eq!(
                *candidate.blast.requirements.borrow(),
                *reference.blast.requirements.borrow()
            );
            assert_eq!(
                *candidate.blast.known_reals.borrow(),
                *reference.blast.known_reals.borrow()
            );
        }
        (Err(candidate), Err(reference)) => assert_eq!(candidate, reference),
        (candidate, reference) => panic!(
            "reader outcomes differ: candidate {}, reference {}",
            candidate.is_ok(),
            reference.is_ok()
        ),
    }
}

fn chain(size: usize, operation: &str) -> String {
    let mut script = "(declare-const x (_ FloatingPoint 3 4))
        (define-fun f0 () (_ FloatingPoint 3 4) x)\n"
        .to_owned();
    for index in 1..=size {
        script.push_str(&format!(
            "(define-fun f{index} () (_ FloatingPoint 3 4) ({operation} RNE f{} f{}))\n",
            index - 1,
            index - 1
        ));
    }
    script.push_str(&format!("(assert (= f{size} f{size}))"));
    script
}

#[test]
fn cached_nullary_calls_reject_rebinding_theory_constants() {
    for (symbol, sort, other) in [
        ("RNE", "RoundingMode", "RTZ"),
        ("RNA", "RoundingMode", "RTZ"),
        ("RTP", "RoundingMode", "RTZ"),
        ("RTN", "RoundingMode", "RTZ"),
        ("RTZ", "RoundingMode", "RNE"),
        ("roundNearestTiesToEven", "RoundingMode", "RTZ"),
        ("roundNearestTiesToAway", "RoundingMode", "RTZ"),
        ("roundTowardPositive", "RoundingMode", "RTZ"),
        ("roundTowardNegative", "RoundingMode", "RTZ"),
        ("roundTowardZero", "RoundingMode", "RNE"),
        ("true", "Bool", "false"),
        ("false", "Bool", "true"),
    ] {
        let script = format!("(define-fun r () {sort} {symbol})(declare-const {symbol} {sort})(assert (= r {other}))");
        compare(&script, false);
        let forms = commands(&script);
        assert_eq!(
            front::Input::read(
                &forms.iter().collect::<Vec<_>>(),
                &CheckControl::new(&CheckLimits::default())
            )
            .err(),
            Some(format!("duplicate symbol {symbol}"))
        );
    }
}

#[test]
fn repeated_fp_calls_match_uncached_graphs() {
    for operation in ["fp.add", "fp.sub", "fp.mul", "fp.div"] {
        for size in 1..=7 {
            compare(&chain(size, operation), false);
        }
    }
}

#[test]
fn calls_match_uncached_graphs_and_errors() {
    for bits in 0..4 {
        compare(
            &format!(
                "(define-fun a ((x Bool) (y Bool)) Bool (and x (not y)))
            (define-fun b ((x Bool) (y Bool)) Bool (or x y))
            (assert (a {} {})) (assert (b {} {})) (assert (a {} {}))",
                bits & 1 != 0,
                bits & 2 != 0,
                bits & 2 != 0,
                bits & 1 != 0,
                bits & 1 != 0,
                bits & 2 != 0
            ),
            false,
        );
    }
    for script in [
        "(define-fun a () Bool (a))",
        "(define-fun a () Bool #b0)",
        "(define-fun a ((x Bool)) Bool x) (assert (a #b0))",
        "(define-fun a ((x Bool)) Bool x) (assert (a))",
        "(declare-const x Bool) (define-fun a () Bool x) (declare-const x Bool)",
    ] {
        compare(script, false);
    }
}

#[test]
fn real_calls_match_uncached_requirements_and_globals() {
    for binding in ["", "(assert (= x 2.0))"] {
        compare(
            &format!(
                "(declare-const x Real) (define-fun a () Real (/ 1.0 x))
            {binding} (assert (= a a))"
            ),
            true,
        );
    }
}

fn digest(blast: &Blast, constants: &[(String, Sort, Id)], roots: &[Id]) -> (usize, u64) {
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    blast.nodes.borrow().hash(&mut hash);
    constants.hash(&mut hash);
    roots.hash(&mut hash);
    blast.requirements.borrow().hash(&mut hash);
    let mut known = blast
        .known_reals
        .borrow()
        .iter()
        .map(|(id, value)| (id.index, value.to_string()))
        .collect::<Vec<_>>();
    known.sort();
    known.hash(&mut hash);
    (blast.nodes.borrow().len(), hash.finish())
}

fn benchmark(reference: u8) {
    let file = std::env::var("FP_PREPARATION_FILE").unwrap();
    let script = std::fs::read_to_string(file).unwrap();
    let mut forms = commands(&script);
    if let Ok(prefix) = std::env::var("FP_PREPARATION_PREFIX") {
        forms.truncate(prefix.parse().unwrap());
    }
    let refs = forms.iter().collect::<Vec<_>>();
    let limits = CheckLimits::default();
    let mut outputs = Vec::new();
    for _ in 0..2 {
        let control = CheckControl::new(&limits);
        let output = if reference == 2 {
            front::read_with_nullary_aliases(&refs, &control)
                .map(|input| digest(&input.blast, &input.constants, &input.roots))
        } else if reference == 1 {
            front::Input::read_without_call_cache(&refs, &control, false)
                .map(|input| digest(&input.blast, &input.constants, &input.roots))
        } else {
            front::Input::read(&refs, &control)
                .map(|input| digest(&input.blast, &input.constants, &input.roots))
        };
        outputs.push(output);
    }
    std::fs::write(
        std::env::var("FP_PREPARATION_OUTPUT").unwrap(),
        format!("{outputs:?}\n"),
    )
    .unwrap();
}

#[test]
#[ignore = "Instruction measurement with an explicit input file."]
fn fp_preparation_reference() {
    benchmark(1);
}

#[test]
#[ignore = "Instruction measurement with an explicit input file."]
fn fp_preparation_candidate() {
    benchmark(0);
}

#[test]
#[ignore = "Instruction measurement with an explicit input file."]
fn fp_preparation_factored_reference() {
    benchmark(2);
}

fn compile_first_checks(script: &str, checked: bool) -> Vec<(usize, usize, usize, String)> {
    use crate::engine::aig::AigBudget;
    use crate::engine::bv_compose::{self, census, ComposeLimits};
    use crate::engine::bv_query;

    let forms = commands(script);
    let refs = forms.iter().collect::<Vec<_>>();
    let limits = CheckLimits::default();
    let mut outputs = Vec::new();
    for _ in 0..2 {
        let control = CheckControl::new(&limits);
        let input = front::Input::read(&refs, &control).unwrap();
        let (mut session, _terms) = input.blast.lower(&input.roots, &control).unwrap();
        let snapshot = session.prepare_query(&[], limits.clone()).unwrap();
        let lowered = bv_query::lower(&snapshot, &control).unwrap();
        let budget = AigBudget::CONTROLLED;
        census::start();
        let (variables, clauses, phase) = if checked {
            census::survey::first_check(&lowered.problem, &budget, &control).unwrap();
            let counters = census::take();
            (
                counters.variables as usize,
                counters.clauses,
                counters.phase.to_owned(),
            )
        } else {
            let compiled = bv_compose::compile_bv_with_limits(
                &lowered.problem,
                &budget,
                &ComposeLimits::for_budget(&budget),
                &control,
            )
            .unwrap();
            census::take();
            (
                compiled.payload.num_vars as usize,
                compiled.payload.clauses.len(),
                "compile_complete".to_owned(),
            )
        };
        outputs.push((lowered.problem.nodes().len(), variables, clauses, phase));
    }
    outputs
}

#[test]
fn fp_compilation_measurement_checks_both_passes_without_search() {
    let script = "(declare-const x (_ FloatingPoint 3 4))
        (assert (fp.isNaN (fp.add RNE x x)))";
    let compiled = compile_first_checks(script, false);
    let checked = compile_first_checks(script, true);
    assert_eq!(compiled[0], compiled[1]);
    assert_eq!(checked[0], checked[1]);
    assert!(compiled[0].0 > 0 && compiled[0].1 > 0 && compiled[0].2 > 0);
    assert_eq!(compiled[0].3, "compile_complete");
    assert_eq!(checked[0].3, "first_check_complete");
    assert_eq!(
        (compiled[0].0, compiled[0].1, compiled[0].2),
        (checked[0].0, checked[0].1, checked[0].2)
    );
}

#[test]
#[ignore = "Instruction measurement with an explicit input file."]
fn fp_compile_first_check() {
    let script = std::fs::read_to_string(std::env::var("FP_COMPILE_INPUT").unwrap()).unwrap();
    let checked = match std::env::var("FP_COMPILE_MODE").unwrap().as_str() {
        "compile" => false,
        "first-check" => true,
        mode => panic!("unknown compile mode {mode}"),
    };
    let outputs = compile_first_checks(&script, checked);
    std::fs::write(
        std::env::var("FP_COMPILE_OUTPUT").unwrap(),
        format!("{outputs:?}\n"),
    )
    .unwrap();
}
