use super::*;

#[test]
fn quant_corpus_boolean_literals_and_boolean_function_rows() {
    let file = directory().join("interpretations/n01-swap-differs/model.tsv");
    let source = "sort\tU\tu0\nsym\tc0\tU\t\nsym\tq\tBool\tBool\nfact\tc0\tu0\nfact\tq\tfalse\tfalse\nfact\tq\ttrue\ttrue\n";
    let model = Model::parse(&file, source).unwrap();
    let context = Context::new(&model).unwrap();
    for formula in [
        "(forall ((b Bool)) (= b (q b)))",
        "(forall ((b Bool)) (= b (ite b true false)))",
    ] {
        let obligation = Obligation {
            file: directory().join("interpretations/n01-swap-differs/obligations.tsv"),
            line: 1,
            id: "boolean-rows".to_owned(),
            formula: formula.to_owned(),
            expected: true,
        };
        assert!(
            matches!(
                context.evaluate(&obligation, false).unwrap(),
                Ok(EvaluationOutcome::Satisfied(_))
            ),
            "{formula}"
        );
        assert!(
            matches!(
                context.evaluate(&obligation, true).unwrap(),
                Ok(EvaluationOutcome::False { .. })
            ),
            "{formula}"
        );
    }
}

fn sample() -> Input {
    read()
        .unwrap()
        .into_iter()
        .find(|input| input.obligations[0].id == "n01-swap-differs.o0")
        .unwrap()
}

fn report(comparison: &Comparison) {
    for disagreement in &comparison.disagreements {
        eprintln!(
            "DISAGREED id={} formula={} expected={} ours={}",
            disagreement.id, disagreement.formula, disagreement.expected, disagreement.ours
        );
    }
    for refusal in &comparison.refused {
        eprintln!("REFUSED {refusal}");
    }
    for undecided in &comparison.indeterminate {
        eprintln!("INCOMPLETE_OR_STOPPED {undecided}");
    }
}

#[test]
fn quant_corpus_models_match_two_references() {
    let started = std::time::Instant::now();
    let inputs = read().unwrap_or_else(|error| panic!("{error}"));
    let mut comparison = Comparison::default();
    let count = inputs
        .iter()
        .map(|input| input.obligations.len())
        .sum::<usize>();
    for input in &inputs {
        comparison.check(&input.model, &input.obligations);
    }
    let elapsed = started.elapsed().as_secs_f64();
    report(&comparison);
    eprintln!("corpus: interpretations={} obligations={} EVALUATED={} AGREED={} DISAGREED={} refused={} incomplete_or_stopped={} negations_flip={}/{} elapsed_seconds={elapsed:.6}", inputs.len(), count, comparison.evaluated, comparison.agreed, comparison.disagreements.len(), comparison.refused.len(), comparison.indeterminate.len(), comparison.negations, count);
    assert_eq!(inputs.len(), 120);
    assert_eq!(count, 960);
    assert_eq!(comparison.evaluated, 960);
    assert_eq!(comparison.agreed, 960);
    assert!(comparison.disagreements.is_empty(), "{comparison:?}");
    assert!(comparison.refused.is_empty(), "{comparison:?}");
    assert!(comparison.indeterminate.is_empty(), "{comparison:?}");
    assert_eq!(comparison.negations, 960);
}

fn assert_refusal(error: Refusal, kind: RefusalKind, file: &Path, line: usize) {
    assert_eq!(error.kind, kind, "{error}");
    assert_eq!(error.file, file);
    assert_eq!(error.line, line);
    assert!(error
        .to_string()
        .contains(&format!("{}:{line}:", file.display())));
}

#[test]
fn quant_corpus_unknown_line_kind_names_file_and_line() {
    let input = sample();
    let source = fs::read_to_string(&input.model.file).unwrap();
    let bad = format!("{source}unknown\tU\n");
    assert_refusal(
        Model::parse(&input.model.file, &bad).unwrap_err(),
        RefusalKind::UnknownLineKind,
        &input.model.file,
        source.lines().count() + 1,
    );
}

fn formula_error(formula: &str) -> (Refusal, Obligation) {
    let input = sample();
    let mut obligation = input.obligations[0].clone();
    obligation.formula = formula.to_owned();
    let context = Context::new(&input.model).unwrap();
    let error = context.evaluate(&obligation, false).unwrap_err();
    (error, obligation)
}

#[test]
fn quant_corpus_unknown_construct_names_file_and_line() {
    let (error, obligation) = formula_error("(lambda ((x U)) (p0 x))");
    assert!(error.detail.contains("lambda"));
    assert_refusal(
        error,
        RefusalKind::UnknownConstruct,
        &obligation.file,
        obligation.line,
    );
}

#[test]
fn quant_corpus_undeclared_symbol_names_file_and_line() {
    let (error, obligation) = formula_error("(p0 missing)");
    assert!(error.detail.contains("missing"));
    assert_refusal(
        error,
        RefusalKind::UnknownSymbol,
        &obligation.file,
        obligation.line,
    );
}

#[test]
fn quant_corpus_fact_outside_sort_names_file_and_line() {
    let input = sample();
    let source = fs::read_to_string(&input.model.file).unwrap();
    let before = "fact\tp0\tu0\ttrue";
    let line = source.lines().position(|text| text == before).unwrap() + 1;
    let bad = source.replace(before, "fact\tp0\tu0\tu0");
    assert_refusal(
        Model::parse(&input.model.file, &bad).unwrap_err(),
        RefusalKind::OutsideSort,
        &input.model.file,
        line,
    );
}

#[test]
fn quant_corpus_missing_table_row_names_file_and_line() {
    let input = sample();
    let source = fs::read_to_string(&input.model.file).unwrap();
    let bad = source
        .lines()
        .filter(|line| *line != "fact\tp0\tu0\ttrue")
        .collect::<Vec<_>>()
        .join("\n");
    let line = input
        .model
        .symbols
        .iter()
        .find(|symbol| symbol.name == "p0")
        .unwrap()
        .line;
    assert_refusal(
        Model::parse(&input.model.file, &bad).unwrap_err(),
        RefusalKind::MissingRow,
        &input.model.file,
        line,
    );
}

#[test]
fn quant_corpus_duplicate_table_row_names_file_and_line() {
    let input = sample();
    let source = fs::read_to_string(&input.model.file).unwrap();
    let bad = format!("{source}fact\tp0\tu0\ttrue\n");
    assert_refusal(
        Model::parse(&input.model.file, &bad).unwrap_err(),
        RefusalKind::DuplicateRow,
        &input.model.file,
        source.lines().count() + 1,
    );
}

#[test]
fn quant_corpus_digests_and_line_counts_are_checked() {
    let file = directory().join("manifest.tsv");
    let source = fs::read_to_string(&file).unwrap();
    let mut entries = manifest(&file, &source).unwrap();
    entries[0].digest = "0".repeat(64);
    let error = checked_sources(&entries).unwrap_err();
    assert_refusal(error, RefusalKind::DigestMismatch, &entries[0].path, 0);
    let mut entries = manifest(&file, &source).unwrap();
    entries[0].lines += 1;
    let error = checked_sources(&entries).unwrap_err();
    assert_refusal(error, RefusalKind::CountMismatch, &entries[0].path, 0);
}

#[test]
fn quant_corpus_manifest_requires_exact_pairs_and_counts() {
    let file = directory().join("manifest.tsv");
    let source = fs::read_to_string(&file).unwrap();
    let bad = source
        .lines()
        .take(source.lines().count() - 1)
        .collect::<Vec<_>>()
        .join("\n");
    assert_refusal(
        manifest(&file, &bad).err().unwrap(),
        RefusalKind::CountMismatch,
        &file,
        1,
    );
    let bad = source.replace("# obligations: 960", "# obligations: 959");
    assert_refusal(
        manifest(&file, &bad).err().unwrap(),
        RefusalKind::InvalidFormat,
        &file,
        4,
    );
}

fn disagreeing_ids(comparison: &Comparison) -> Vec<&str> {
    comparison
        .disagreements
        .iter()
        .map(|row| row.id.as_str())
        .collect()
}

#[test]
fn quant_corpus_changed_fact_and_expected_truth_report_exact_obligations() {
    let input = sample();
    let mut changed_model = input.model.clone();
    let row = changed_model
        .rows
        .get_mut(&("p0".to_owned(), vec!["u0".to_owned()]))
        .unwrap();
    assert_eq!(*row, PinnedValue::Bool(true));
    *row = PinnedValue::Bool(false);
    let mut changed_obligations = input.obligations.clone();
    assert!(changed_obligations[5].expected);
    changed_obligations[5].expected = false;
    for (model, obligations, expected) in [
        (
            &changed_model,
            input.obligations.as_slice(),
            vec!["n01-swap-differs.o1", "n01-swap-differs.o4"],
        ),
        (
            &input.model,
            changed_obligations.as_slice(),
            vec!["n01-swap-differs.o5"],
        ),
        (
            &changed_model,
            changed_obligations.as_slice(),
            vec![
                "n01-swap-differs.o1",
                "n01-swap-differs.o4",
                "n01-swap-differs.o5",
            ],
        ),
    ] {
        let mut comparison = Comparison::default();
        comparison.check(model, obligations);
        report(&comparison);
        assert_eq!(disagreeing_ids(&comparison), expected);
        assert_eq!(comparison.evaluated, 8);
        assert_eq!(comparison.agreed, 8 - expected.len());
        assert_eq!(comparison.negations, 8);
        assert!(comparison.refused.is_empty());
        assert!(comparison.indeterminate.is_empty());
        for disagreement in &comparison.disagreements {
            let obligation = obligations
                .iter()
                .find(|row| row.id == disagreement.id)
                .unwrap();
            assert_eq!(disagreement.formula, obligation.formula);
            assert_eq!(disagreement.expected, obligation.expected);
            assert_ne!(disagreement.ours, disagreement.expected);
        }
    }
}

#[test]
fn quant_corpus_let_closures_preserve_outer_binders_and_parallel_values() {
    let input = sample();
    let context = Context::new(&input.model).unwrap();
    for formula in [
        "(forall ((x U)) (let ((saved x)) (exists ((x U)) (not (= saved x)))))",
        "(let ((x u0)) (let ((x u1) (saved x)) (= saved u0)))",
        "(let ((b (forall ((x U)) (p0 x)))) (not b))",
    ] {
        let mut obligation = input.obligations[0].clone();
        obligation.formula = formula.to_owned();
        assert!(
            matches!(
                context.evaluate(&obligation, false).unwrap(),
                Ok(EvaluationOutcome::Satisfied(_))
            ),
            "{formula}"
        );
        assert!(
            matches!(
                context.evaluate(&obligation, true).unwrap(),
                Ok(EvaluationOutcome::False { .. })
            ),
            "{formula}"
        );
    }
}

#[test]
fn quant_corpus_outer_binder_is_restored_after_quantified_sibling() {
    let input = sample();
    let context = Context::new(&input.model).unwrap();
    let mut obligation = input.obligations[0].clone();
    obligation.formula = "(forall ((x U)) (= (forall ((y U)) (= y y)) (= x x)))".to_owned();
    assert!(matches!(
        context.evaluate(&obligation, false).unwrap(),
        Ok(EvaluationOutcome::Satisfied(_))
    ));
    assert!(matches!(
        context.evaluate(&obligation, true).unwrap(),
        Ok(EvaluationOutcome::False { .. })
    ));
}
