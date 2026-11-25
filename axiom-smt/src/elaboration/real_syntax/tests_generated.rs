use super::model::*;
use crate::check_control::CheckControl;
use crate::exact::ExactRational;
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprReader, Syntax};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::sync::Arc;

const TERMS: &str = include_str!("../../../tests/fixtures/int-text/terms.tsv");
fn form(text: &str) -> SExpr {
    let mut r = SExprReader::new("generated.smt2");
    r.feed(text.as_bytes()).unwrap();
    r.finish();
    match r.next_form().unwrap() {
        ReadOutcome::Item(s) => s,
        _ => panic!("term"),
    }
}
fn environment(logic: RealSyntaxLogic) -> (RealSyntaxEnvironment, String) {
    let mut e = RealSyntaxEnvironment::new(logic);
    let mut header = String::new();
    for n in ["x", "y", "z", "a", "quoted name", "prepared_value_1"] {
        e.add_symbol(Arc::from(n), vec![], RealSyntaxSort::Integer);
        header.push_str(&format!(
            "(declare-const {} Int)\n",
            super::printing::quote(n)
        ));
    }
    for n in ["b", "c", "d"] {
        e.add_symbol(Arc::from(n), vec![], RealSyntaxSort::Boolean);
        header.push_str(&format!("(declare-const {n} Bool)\n"));
    }
    if logic.has_uf() {
        let s = e.add_sort(Arc::from("S"));
        header.push_str("(declare-sort S 0)\n");
        for n in ["p", "q"] {
            e.add_symbol(Arc::from(n), vec![], RealSyntaxSort::Uninterpreted(s));
            header.push_str(&format!("(declare-const {n} S)\n"));
        }
        e.add_symbol(
            Arc::from("f"),
            vec![RealSyntaxSort::Integer],
            RealSyntaxSort::Integer,
        );
        e.add_symbol(
            Arc::from("u"),
            vec![RealSyntaxSort::Boolean, RealSyntaxSort::Integer],
            RealSyntaxSort::Boolean,
        );
        header.push_str("(declare-fun f (Int) Int)\n(declare-fun u (Bool Int) Bool)\n");
    }
    let mut defs = vec![("k", vec![], "3"), ("h", vec!["p", "q"], "(- p q)")];
    if !logic.is_integer_difference() {
        defs.push(("m", vec!["p", "q"], "(* p q)"));
        defs.push(("ddiv", vec!["p", "q"], "(div p q)"));
    }
    for (name, args, body) in defs {
        let params = args
            .iter()
            .map(|n| (Arc::from(*n), RealSyntaxSort::Integer))
            .collect();
        e.add_definition(Arc::from(name), params, RealSyntaxSort::Integer, form(body));
        let params = args
            .iter()
            .map(|n| format!("({n} Int)"))
            .collect::<Vec<_>>()
            .join(" ");
        header.push_str(&format!("(define-fun {name} ({params}) Int {body})\n"));
    }
    (e, header)
}
fn logic(name: &str) -> RealSyntaxLogic {
    match name {
        "QF_LIA" => RealSyntaxLogic::QfLia,
        "QF_IDL" => RealSyntaxLogic::QfIdl,
        "QF_UFLIA" => RealSyntaxLogic::QfUflia,
        "QF_UFIDL" => RealSyntaxLogic::QfUfidl,
        _ => panic!("logic"),
    }
}
fn numeric(value: &ExactRational) -> String {
    assert_eq!(value.denominator(), crate::exact::ExactInteger::from(1));
    let n = value.numerator();
    if n.sign() < 0 {
        format!("(- {})", n.abs())
    } else {
        n.to_string()
    }
}
#[test]
fn integer_generated_fixture_is_pinned_and_prepares() {
    let mut counts = BTreeMap::new();
    let mut families = HashSet::new();
    let mut terms = HashSet::new();
    for (index, line) in TERMS.lines().enumerate() {
        let row: Vec<_> = line.split('\t').collect();
        assert_eq!(row.len(), 5);
        assert_eq!(row[0].parse::<usize>().unwrap(), index);
        *counts.entry(row[1]).or_insert(0) += 1;
        families.insert(row[4]);
        assert!(terms.insert(row[2]), "distinct generated source terms");
        let (e, _) = environment(logic(row[1]));
        let s = form(row[2]);
        let syntax = Syntax::from_tree(&s);
        match super::prepare::prepare(
            syntax.root(),
            &e,
            &CheckControl::new(&CheckLimits::default()),
            100000,
        ) {
            RealSyntaxOutcome::Prepared(_) => {}
            RealSyntaxOutcome::Error(error) => panic!("row {index}: {error:?}"),
            _ => panic!("stopped row {index}"),
        }
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            ("QF_LIA", 1000),
            ("QF_UFLIA", 500),
            ("QF_IDL", 250),
            ("QF_UFIDL", 250)
        ])
    );
    assert!(families.len() >= 35);
}
#[test]
#[ignore = "generated solver evidence selected by environment"]
fn integer_generated_evidence() {
    let output = std::env::var("ARITHMETIC_OUTPUT").expect("ARITHMETIC_OUTPUT");
    let output = std::path::Path::new(&output);
    fs::create_dir_all(output).unwrap();
    let mut manifest = String::new();
    for line in TERMS.lines() {
        let row: Vec<_> = line.split('\t').collect();
        let id = row[0];
        let (env, header) = environment(logic(row[1]));
        let s = form(row[2]);
        let syntax = Syntax::from_tree(&s);
        let graph = match super::prepare::prepare(
            syntax.root(),
            &env,
            &CheckControl::new(&CheckLimits::default()),
            100000,
        ) {
            RealSyntaxOutcome::Prepared(graph) => graph,
            RealSyntaxOutcome::Error(error) => panic!("row {id}: {error:?}"),
            _ => panic!("stopped {id}"),
        };
        let translated = row[4] == "translated-divisibility";
        let (definitions, names) = super::printing::definitions(&graph, &env, translated);
        let printed = super::printing::term(&graph, graph.root, &env, &names, &[], translated);
        let native = super::printing::term(&graph, graph.root, &env, &names, &[], false);
        fs::write(output.join(format!("{id}.native.txt")), native + "\n").unwrap();
        let mut disagreements = vec![format!("(distinct {} {printed})", row[3])];
        let mut caches = 0;
        for (node_id, node) in graph.nodes.iter().enumerate() {
            if let Some(value) = node.constant() {
                let node_print =
                    super::printing::term(&graph, node_id, &env, &names, &[], translated);
                disagreements.push(format!("(distinct {node_print} {})", numeric(&value)));
                caches += 1;
            }
        }
        let assertion = if disagreements.len() == 1 {
            disagreements.pop().unwrap()
        } else {
            format!("(or {})", disagreements.join(" "))
        };
        let script = format!(
            "(set-logic {})\n{header}{definitions}(assert {assertion})\n(check-sat)\n",
            row[1]
        );
        fs::write(output.join(format!("{id}.smt2")), script).unwrap();
        manifest.push_str(&format!(
            "{{\"id\":{id},\"logic\":{},\"family\":{},\"oracle\":{},\"cache_checks\":{caches}}}\n",
            super::file_driver::quote_json(row[1]),
            super::file_driver::quote_json(row[4]),
            super::file_driver::quote_json(if translated { "translated" } else { "native" })
        ));
    }
    fs::write(output.join("manifest.jsonl"), manifest).unwrap();
}
