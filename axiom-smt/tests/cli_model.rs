use std::collections::{HashMap, HashSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Command, Stdio};

use axiom_smt::query::{CancellationToken, CheckLimits};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, TokenKind};
use axiom_smt::session::{CheckStatus, ModelAccessError, Session};
use axiom_smt::term::Operator;

const BINARY: &str = env!("CARGO_BIN_EXE_axiom-smt");

#[path = "support/qf_uf.rs"]
mod qf_uf;

#[allow(
    dead_code,
    reason = "Shared CLI support includes helpers used by other integration suites."
)]
mod support;

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("model-test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return forms,
            ReadOutcome::NeedMore => panic!("finished reader needs input"),
        }
    }
}

fn list(form: &SExpr) -> &[SExpr] {
    match &form.kind {
        SExprKind::List(items) => items,
        _ => panic!("expected list: {form:?}"),
    }
}

fn atom(form: &SExpr) -> &str {
    match &form.kind {
        SExprKind::Atom(token) => &token.text,
        _ => panic!("expected atom: {form:?}"),
    }
}

fn render(form: &SExpr) -> String {
    match &form.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::QuotedSymbol => {
            format!("|{}|", token.text)
        }
        SExprKind::Atom(token) => token.text.clone(),
        SExprKind::List(items) => format!(
            "({})",
            items.iter().map(render).collect::<Vec<_>>().join(" ")
        ),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Value {
    Bool(bool),
    Abstract(String, String),
}

struct Definition {
    parameters: Vec<(String, String)>,
    result: String,
    body: SExpr,
}

struct Model {
    definitions: HashMap<String, Definition>,
}

impl Model {
    fn parse(form: &SExpr) -> Self {
        let mut definitions = HashMap::new();
        for entry in list(form) {
            let fields = list(entry);
            assert_eq!(fields.len(), 5);
            assert_eq!(atom(&fields[0]), "define-fun");
            let name = atom(&fields[1]).to_owned();
            let parameters = list(&fields[2])
                .iter()
                .map(|parameter| {
                    let pair = list(parameter);
                    assert_eq!(pair.len(), 2);
                    (atom(&pair[0]).to_owned(), atom(&pair[1]).to_owned())
                })
                .collect();
            assert!(definitions
                .insert(
                    name,
                    Definition {
                        parameters,
                        result: atom(&fields[3]).to_owned(),
                        body: fields[4].clone(),
                    },
                )
                .is_none());
        }
        Self { definitions }
    }

    fn eval(&self, form: &SExpr, environment: &HashMap<String, Value>) -> Value {
        match &form.kind {
            SExprKind::Atom(token) => match token.text.as_str() {
                "true" => Value::Bool(true),
                "false" => Value::Bool(false),
                name => environment
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| self.apply(name, &[])),
            },
            SExprKind::List(items) => {
                let name = atom(&items[0]);
                if name == "as" {
                    assert_eq!(items.len(), 3);
                    assert!(atom(&items[1]).starts_with('@'));
                    return Value::Abstract(atom(&items[1]).to_owned(), atom(&items[2]).to_owned());
                }
                let values = items[1..]
                    .iter()
                    .map(|item| self.eval(item, environment))
                    .collect::<Vec<_>>();
                match name {
                    "=" => Value::Bool(values.windows(2).all(|pair| pair[0] == pair[1])),
                    "distinct" => Value::Bool(
                        values
                            .iter()
                            .enumerate()
                            .all(|(index, value)| !values[..index].contains(value)),
                    ),
                    "and" => Value::Bool(values.iter().all(|value| *value == Value::Bool(true))),
                    "or" => Value::Bool(values.contains(&Value::Bool(true))),
                    "not" => Value::Bool(values == [Value::Bool(false)]),
                    "ite" => {
                        assert_eq!(values.len(), 3);
                        if values[0] == Value::Bool(true) {
                            values[1].clone()
                        } else {
                            assert_eq!(values[0], Value::Bool(false));
                            values[2].clone()
                        }
                    }
                    _ => self.apply(name, &values),
                }
            }
        }
    }

    fn apply(&self, name: &str, arguments: &[Value]) -> Value {
        let definition = &self.definitions[name];
        assert_eq!(definition.parameters.len(), arguments.len(), "{name}");
        let mut environment = HashMap::new();
        for ((parameter, sort), value) in definition.parameters.iter().zip(arguments) {
            assert_eq!(value_sort(value), sort);
            environment.insert(parameter.clone(), value.clone());
        }
        let result = self.eval(&definition.body, &environment);
        assert_eq!(value_sort(&result), &definition.result);
        result
    }
}

fn value_sort(value: &Value) -> &str {
    match value {
        Value::Bool(_) => "Bool",
        Value::Abstract(_, sort) => sort,
    }
}

fn assert_original_transition_model(model: &Model, transition: &qf_uf::Transition, values: &SExpr) {
    let constants = [
        ("a", "U"),
        ("b", "U"),
        ("c", "U"),
        ("x", "U"),
        ("d", "V"),
        ("e", "V"),
        ("y", "V"),
        ("z", "V"),
        ("u0", "W"),
        ("u1", "W"),
        ("guard", "Bool"),
        ("aux", "Bool"),
    ];
    assert_eq!(model.definitions.len(), constants.len() + 2);
    for (name, sort) in constants {
        assert_eq!(value_sort(&model.apply(name, &[])), sort);
    }
    for (name, argument, result) in [("h", "Bool", "W"), ("unused", "U", "V")] {
        let definition = &model.definitions[name];
        assert_eq!(definition.parameters.len(), 1);
        assert_eq!(definition.parameters[0].1, argument);
        assert_eq!(definition.result, result);
    }
    for boolean in [false, true] {
        assert_eq!(value_sort(&model.apply("h", &[Value::Bool(boolean)])), "W");
    }
    for name in ["a", "b", "c", "x"] {
        assert_eq!(
            value_sort(&model.apply("unused", &[model.apply(name, &[])])),
            "V"
        );
    }
    let empty = HashMap::new();
    for source in transition.assertions.iter().chain(transition.assumptions) {
        let expression = if *source == "chosen" {
            "(= x c)"
        } else if *source == "(not chosen)" {
            "(not (= x c))"
        } else {
            source
        };
        assert_eq!(
            model.eval(&forms(expression)[0], &empty),
            Value::Bool(true),
            "{source}"
        );
    }
    let terms = qf_uf::MODEL_TERMS;
    let requested = forms(&format!("({terms})"));
    assert_eq!(list(values).len(), list(&requested[0]).len());
    for (pair, term) in list(values).iter().zip(list(&requested[0])) {
        let pair = list(pair);
        assert_eq!(pair.len(), 2);
        assert_eq!(render(&pair[0]), render(term));
        assert_eq!(model.eval(&pair[1], &empty), model.eval(term, &empty));
    }
}

#[test]
fn preprocessed_model_satisfies_original_query_after_each_transition() {
    #[cfg(not(feature = "proofs"))]
    let modes = [&[][..]];
    #[cfg(feature = "proofs")]
    let modes = [&[][..], &["--proofs"][..]];
    let terms = qf_uf::MODEL_TERMS;
    for args in modes {
        let transitions = qf_uf::transitions();
        let mut script = "(set-option :produce-models true)".to_owned();
        for transition in &transitions {
            script.push_str(
                &transition
                    .mutation
                    .replace("(reset)", "(reset)(set-option :produce-models true)"),
            );
            script.push_str(&transition.check());
            script.push_str("(get-info :all-statistics)");
            if transition.status == "sat" {
                script.push_str(&format!("(get-model)(get-value ({terms}))"));
            }
        }
        let output = support::transcript(&script, args);
        let output_forms = forms(std::str::from_utf8(&output.stdout).unwrap());
        let mut output_forms = output_forms.iter();
        for (index, transition) in transitions.iter().enumerate() {
            assert_eq!(
                atom(output_forms.next().unwrap()),
                transition.status,
                "{index}"
            );
            let stats = render(output_forms.next().unwrap());
            if args.is_empty() {
                qf_uf::assert_passes(&stats, transition);
            } else {
                assert!(!stats.contains(":symmetry-clauses"));
                assert!(!stats.contains(":learned-equalities"));
            }
            if transition.status == "sat" {
                let model = Model::parse(output_forms.next().unwrap());
                assert_original_transition_model(&model, transition, output_forms.next().unwrap());
                let fresh = support::transcript(
                    &format!(
                        "(set-option :produce-models true){}{}(get-model)(get-value ({terms}))",
                        transition.fresh_script(),
                        transition.check()
                    ),
                    args,
                );
                assert!(fresh.status.success(), "{index}: {fresh:?}");
                let fresh_forms = forms(std::str::from_utf8(&fresh.stdout).unwrap());
                assert_eq!(atom(&fresh_forms[0]), transition.status);
                assert_eq!(fresh_forms.len(), 3);
                assert_original_transition_model(
                    &Model::parse(&fresh_forms[1]),
                    transition,
                    &fresh_forms[2],
                );
            }
        }
        assert!(output_forms.next().is_none());
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
    }
}

#[test]
fn serialized_model_is_total_and_satisfies_original_inputs() {
    let script = r#"
        (set-option :produce-models true)
        (declare-sort |U weird| 0)
        (declare-const |a name| |U weird|)
        (declare-const b |U weird|)
        (declare-const h Bool)
        (declare-fun f (|U weird| Bool) |U weird|)
        (declare-fun p (|U weird|) Bool)
        (declare-fun q (Bool) Bool)
        (assert (distinct |a name| b))
        (assert (= (f |a name| true) b))
        (assert (p b))
        (check-sat-assuming (h))
        (get-model)
        (get-value (|a name| b h
          (f |a name| true) (f |a name| false) (f b true) (f b false)
          (p |a name|) (p b) (q true) (q false)))
    "#;
    let output = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut child = output;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let output_forms = forms(std::str::from_utf8(&output.stdout).unwrap());
    assert_eq!(output_forms.len(), 3);
    assert_eq!(atom(&output_forms[0]), "sat");
    let model = Model::parse(&output_forms[1]);
    assert_eq!(model.definitions.len(), 6);
    for name in ["a name", "b", "h", "f", "p", "q"] {
        assert!(model.definitions.contains_key(name));
    }
    let empty = HashMap::new();
    for assertion in [
        "(distinct |a name| b)",
        "(= (f |a name| true) b)",
        "(p b)",
        "h",
    ] {
        assert_eq!(model.eval(&forms(assertion)[0], &empty), Value::Bool(true));
    }
    let a = model.apply("a name", &[]);
    let b = model.apply("b", &[]);
    assert_ne!(a, b);
    for argument in [&a, &b] {
        for boolean in [Value::Bool(false), Value::Bool(true)] {
            assert_eq!(
                value_sort(&model.apply("f", &[argument.clone(), boolean])),
                "U weird"
            );
        }
        assert_eq!(
            value_sort(&model.apply("p", std::slice::from_ref(argument))),
            "Bool"
        );
    }
    for boolean in [Value::Bool(false), Value::Bool(true)] {
        assert_eq!(value_sort(&model.apply("q", &[boolean])), "Bool");
    }
    let requested = [
        "|a name|",
        "b",
        "h",
        "(f |a name| true)",
        "(f |a name| false)",
        "(f b true)",
        "(f b false)",
        "(p |a name|)",
        "(p b)",
        "(q true)",
        "(q false)",
    ];
    assert_eq!(list(&output_forms[2]).len(), requested.len());
    for (pair, expected) in list(&output_forms[2]).iter().zip(requested) {
        let parts = list(pair);
        assert_eq!(parts.len(), 2);
        assert_eq!(render(&parts[0]), expected);
        assert_eq!(model.eval(&parts[0], &empty), model.eval(&parts[1], &empty));
    }
}

#[test]
fn cli_get_model_emits_one_complete_total_user_model() {
    let script = b"(set-option :produce-models true)(declare-sort U 0)(declare-sort Unused 0)(declare-sort Empty 0)(declare-const a U)(declare-const b U)(declare-const unused-c Unused)(declare-const unused-b Bool)(declare-fun unused-f (Unused Bool) Unused)(declare-fun unused-p (Unused Bool) Bool)(declare-fun unused-q (Bool) Bool)(assert (distinct a b))(check-sat)(get-model)(get-model)";
    let mut child = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(script).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let responses = forms(std::str::from_utf8(&output.stdout).unwrap());
    assert_eq!(responses.len(), 3);
    assert_eq!(atom(&responses[0]), "sat");
    assert_eq!(render(&responses[1]), render(&responses[2]));
    let names = [
        "a", "b", "unused-c", "unused-b", "unused-f", "unused-p", "unused-q",
    ];
    let model = Model::parse(&responses[1]);
    assert_eq!(model.definitions.len(), names.len());
    for name in names {
        assert!(model.definitions.contains_key(name));
        assert_eq!(
            std::str::from_utf8(&output.stdout)
                .unwrap()
                .matches(&format!("(define-fun |{name}| "))
                .count(),
            2
        );
    }
    assert_ne!(model.apply("a", &[]), model.apply("b", &[]));
    let constant = model.apply("unused-c", &[]);
    assert_eq!(value_sort(&constant), "Unused");
    assert_eq!(value_sort(&model.apply("unused-b", &[])), "Bool");
    for boolean in [Value::Bool(false), Value::Bool(true)] {
        assert_eq!(
            value_sort(&model.apply("unused-f", &[constant.clone(), boolean.clone()])),
            "Unused"
        );
        assert_eq!(
            value_sort(&model.apply("unused-p", &[constant.clone(), boolean.clone()])),
            "Bool"
        );
        assert_eq!(value_sort(&model.apply("unused-q", &[boolean])), "Bool");
    }
}

fn next_line(reader: &mut impl BufRead) -> String {
    let mut line = String::new();
    assert!(reader.read_line(&mut line).unwrap() > 0);
    line
}

fn abstract_values(form: &SExpr, values: &mut HashSet<String>) {
    let SExprKind::List(items) = &form.kind else {
        return;
    };
    if items.len() == 3
        && matches!(&items[0].kind, SExprKind::Atom(token) if token.text == "as")
        && matches!(&items[1].kind, SExprKind::Atom(token) if token.text.starts_with('@'))
    {
        values.insert(render(form));
        return;
    }
    for item in items {
        abstract_values(item, values);
    }
}

#[test]
fn returned_values_read_back_without_replacing_model_and_invalid_uses_recover() {
    let mut child = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    write!(input, "(set-option :produce-models true)(declare-sort U 0)(declare-sort V 0)(declare-const a U)(declare-const b U)(declare-const c V)(declare-fun f (U) U)(declare-fun p (U) Bool)(assert (distinct a b))(check-sat)(get-model)(get-value (a b c))").unwrap();
    input.flush().unwrap();
    assert_eq!(next_line(&mut output), "sat\n");
    let mut model_text = String::new();
    loop {
        let line = next_line(&mut output);
        model_text.push_str(&line);
        if line.trim() == ")" {
            break;
        }
    }
    let mut emitted = HashSet::new();
    abstract_values(&forms(&model_text)[0], &mut emitted);
    assert_eq!(emitted.len(), 3);
    let first = next_line(&mut output);
    let value = render(&list(&list(&forms(&first)[0])[0])[1]);
    assert!(value.starts_with("(as @m"));
    let other_sort = render(&list(&list(&forms(&first)[0])[2])[1]);
    assert!(other_sort.ends_with("|V|)"));
    abstract_values(&forms(&first)[0], &mut emitted);
    assert_eq!(emitted.len(), 3);
    for abstract_value in emitted {
        writeln!(input, "(get-value ({abstract_value}))").unwrap();
        input.flush().unwrap();
        let response = forms(&next_line(&mut output));
        let result = &list(&list(&response[0])[0])[1];
        assert_eq!(render(result), abstract_value);
    }
    write!(
        input,
        "(get-value ((f (f {value})) (p {value}) (ite true {value} (f {value}))))\n(get-value ((f (f a)) (p a) (ite true a (f a))))\n"
    )
    .unwrap();
    input.flush().unwrap();
    let readback = forms(&next_line(&mut output));
    let native = forms(&next_line(&mut output));
    for (left, right) in list(&readback[0]).iter().zip(list(&native[0])) {
        assert_eq!(render(&list(left)[1]), render(&list(right)[1]));
    }
    let wrong_sort = value.replace("|U|", "Bool");
    let forged = value.replacen("@m", "@fake", 1);
    write!(input, "(get-value ({wrong_sort}))\n(get-value ({forged}))\n(get-value (a {forged}))\n(get-value ((p {other_sort})))\n(get-value ((ite true {value} false)))\n(assert (= a {value}))\n(check-sat-assuming ({value}))\n(get-value (a b c))\n").unwrap();
    input.flush().unwrap();
    for _ in 0..7 {
        assert!(next_line(&mut output).starts_with("(error "));
    }
    assert_eq!(next_line(&mut output), first);
    write!(
        input,
        "(check-sat)\n(get-value ({value}))\n(get-value (a b c))\n"
    )
    .unwrap();
    input.flush().unwrap();
    assert_eq!(next_line(&mut output), "sat\n");
    assert!(next_line(&mut output).starts_with("(error "));
    assert_ne!(next_line(&mut output), first);
    drop(input);
    let mut rest = String::new();
    output.read_to_string(&mut rest).unwrap();
    assert!(rest.is_empty());
    assert!(!child.wait().unwrap().success());
}

#[test]
fn defined_variadic_core_matches_native_and_bound_name_application_is_rejected() {
    let mut child = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    write!(input, "(set-option :produce-models true)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(define-fun eq3 ((x U)) Bool (= x a a))(define-fun imp3 ((x U)) Bool (=> (= x a) true false))(define-fun xor3 ((x U)) Bool (xor (= x a) true false))(define-fun and3 ((x U)) Bool (and (= x a) true true))(define-fun or3 ((x U)) Bool (or (= x a) false false))(assert (distinct a b))(check-sat)(get-value (a b))").unwrap();
    input.flush().unwrap();
    assert_eq!(next_line(&mut output), "sat\n");
    let first = next_line(&mut output);
    let first_form = forms(&first);
    let a_value = render(&list(&list(&first_form[0])[0])[1]);
    let b_value = render(&list(&list(&first_form[0])[1])[1]);
    let names = ["eq3", "imp3", "xor3", "and3", "or3"];
    let readback_terms = names
        .iter()
        .flat_map(|name| [format!("({name} {a_value})"), format!("({name} {b_value})")])
        .collect::<Vec<_>>();
    let native_terms = names
        .iter()
        .flat_map(|name| [format!("({name} a)"), format!("({name} b)")])
        .collect::<Vec<_>>();
    writeln!(input, "(get-value ({}))", readback_terms.join(" ")).unwrap();
    writeln!(input, "(get-value ({}))", native_terms.join(" ")).unwrap();
    input.flush().unwrap();
    let readback = forms(&next_line(&mut output));
    let native = forms(&next_line(&mut output));
    let readback_pairs = list(&readback[0]);
    let native_pairs = list(&native[0]);
    assert_eq!(readback_pairs.len(), names.len() * 2);
    for (readback, native) in readback_pairs.iter().zip(native_pairs) {
        assert_eq!(render(&list(readback)[1]), render(&list(native)[1]));
    }
    assert_eq!(render(&list(&native_pairs[3])[1]), "true");
    writeln!(input, "(get-value ((let ((f a)) (f {a_value}))))").unwrap();
    writeln!(input, "(get-value (a b))").unwrap();
    input.flush().unwrap();
    assert!(next_line(&mut output).starts_with("(error "));
    assert_eq!(next_line(&mut output), first);
    drop(input);
    let mut rest = String::new();
    output.read_to_string(&mut rest).unwrap();
    assert!(rest.is_empty());
    assert!(!child.wait().unwrap().success());
}

#[test]
fn readback_definition_expansion_obeys_native_node_budget() {
    let mut child = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    write!(input, "(set-option :produce-models true)(declare-sort U 0)(declare-const a U)(define-fun g0 ((x U)) Bool (= x a))").unwrap();
    for index in 1..=18 {
        write!(
            input,
            "(define-fun g{index} ((x U)) Bool (and (g{} x) (g{} x)))",
            index - 1,
            index - 1
        )
        .unwrap();
    }
    write!(input, "(check-sat)(get-value (a))").unwrap();
    input.flush().unwrap();
    assert_eq!(next_line(&mut output), "sat\n");
    let first = next_line(&mut output);
    let value = render(&list(&list(&forms(&first)[0])[0])[1]);
    writeln!(input, "(get-value ((g18 a)))").unwrap();
    writeln!(input, "(get-value ((g18 {value})))").unwrap();
    writeln!(input, "(get-value (a))").unwrap();
    input.flush().unwrap();
    assert!(next_line(&mut output).starts_with("(error "));
    assert!(next_line(&mut output).starts_with("(error "));
    assert_eq!(next_line(&mut output), first);
    drop(input);
    let mut rest = String::new();
    output.read_to_string(&mut rest).unwrap();
    assert!(rest.is_empty());
    assert!(!child.wait().unwrap().success());
}

#[test]
fn model_option_defaults_start_only_and_resets() {
    let script = b"(get-option :produce-models)(get-model)(set-option :produce-models true)(get-option :produce-models)(declare-const p Bool)(set-option :produce-models false)(get-option :produce-models)(get-model)(check-sat)(get-value (p p))(reset)(get-option :produce-models)(get-model)";
    let mut child = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(script).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(!output.status.success());
    let lines = String::from_utf8(output.stdout).unwrap();
    let lines = lines.lines().collect::<Vec<_>>();
    assert_eq!(lines[0], "false");
    assert!(lines[1].starts_with("(error "));
    assert_eq!(lines[2], "true");
    assert!(lines[3].starts_with("(error "));
    assert_eq!(lines[4], "true");
    assert!(lines[5].starts_with("(error "));
    assert_eq!(lines[6], "sat");
    assert!(lines[7].starts_with("((p "));
    assert_eq!(list(&forms(lines[7])[0]).len(), 2);
    assert_eq!(lines[8], "false");
    assert!(lines[9].starts_with("(error "));
}

#[test]
fn unsat_has_no_model_even_with_production_enabled() {
    let mut child = Command::new(BINARY)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(b"(set-option :produce-models true)(assert false)(check-sat)(get-model)(get-value (false))")
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(!output.status.success());
    let lines = String::from_utf8(output.stdout).unwrap();
    let lines = lines.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 3);
    assert_eq!(lines[0], "unsat");
    assert!(lines[1].starts_with("(error "));
    assert!(lines[2].starts_with("(error "));
}

#[test]
fn model_value_let_bindings_shadow_builtin_names() {
    let mut session = Session::new();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    let handle = session.current_model_handle().unwrap();
    for name in [
        "true", "false", "not", "and", "0", "1.25", "#x01", ":named", "let", "x",
    ] {
        let source = format!("(let ((|{name}| false)) |{name}|)");
        assert_eq!(
            session.get_value_readback(handle, &forms(&source)[0]),
            Ok(String::from("false")),
            "{name}"
        );
    }
}

#[test]
fn native_handle_is_stable_on_readback_and_rejects_stale_values() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let a = session.declare("a", &[], u).unwrap();
    let f = session.declare("f", &[u], u).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let handle = session.current_model_handle().unwrap();
    let a_term = session.construct(Operator::Apply(a), &[]).unwrap();
    let value = session
        .serialize_value(handle, session.get_value(handle, a_term).unwrap())
        .unwrap();
    let expression = forms(&format!("(f (f {value}))")).remove(0);
    let result = session.get_value_readback(handle, &expression).unwrap();
    let f_a = session.construct(Operator::Apply(f), &[a_term]).unwrap();
    let f_f_a = session.construct(Operator::Apply(f), &[f_a]).unwrap();
    let native = session
        .serialize_value(handle, session.get_value(handle, f_f_a).unwrap())
        .unwrap();
    assert_eq!(result, native);
    assert_eq!(session.current_model_handle(), Some(handle));
    let stats = session.stats();
    let forged = forms("(as @forged U)").remove(0);
    assert_eq!(
        session.get_value_readback(handle, &forged),
        Err(ModelAccessError::UnknownAbstractValue)
    );
    let wrong_sort = forms(&value.replace("|U|", "Bool")).remove(0);
    assert_eq!(
        session.get_value_readback(handle, &wrong_sort),
        Err(ModelAccessError::WrongValueSort)
    );
    let invalid_ite = forms(&format!("(ite true {value} false)")).remove(0);
    assert_eq!(
        session.get_value_readback(handle, &invalid_ite),
        Err(ModelAccessError::InvalidValueTerm)
    );
    let mut foreign = Session::new();
    let foreign_sort = foreign.declare_sort("U").unwrap();
    let foreign_const = foreign.declare("c", &[], foreign_sort).unwrap();
    assert_eq!(
        foreign.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let foreign_handle = foreign.current_model_handle().unwrap();
    let foreign_term = foreign
        .construct(Operator::Apply(foreign_const), &[])
        .unwrap();
    let foreign_value = foreign.get_value(foreign_handle, foreign_term).unwrap();
    let foreign_bool = foreign.bool_const(true).unwrap();
    let foreign_bool = foreign.get_value(foreign_handle, foreign_bool).unwrap();
    assert_eq!(
        session.serialize_model(foreign_handle),
        Err(ModelAccessError::ForeignModel)
    );
    for foreign_value in [foreign_value, foreign_bool] {
        assert_eq!(
            session.serialize_value(handle, foreign_value),
            Err(ModelAccessError::UnknownAbstractValue)
        );
    }
    assert_eq!(session.stats(), stats);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(
        session.get_value_readback(session.current_model_handle().unwrap(), &forms(&value)[0]),
        Err(ModelAccessError::UnknownAbstractValue)
    );
    assert_eq!(
        session.get_value_readback(handle, &forms(&value)[0]),
        Err(ModelAccessError::StaleModel)
    );

    session.push(1).unwrap();
    let scoped = session.declare("scoped", &[], u).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let scoped_handle = session.current_model_handle().unwrap();
    let scoped_term = session.construct(Operator::Apply(scoped), &[]).unwrap();
    let scoped_value = session
        .serialize_value(
            scoped_handle,
            session.get_value(scoped_handle, scoped_term).unwrap(),
        )
        .unwrap();
    session.pop(1).unwrap();
    assert_eq!(
        session.get_value_readback(scoped_handle, &forms(&scoped_value)[0]),
        Err(ModelAccessError::StaleModel)
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(
        session.get_value_readback(
            session.current_model_handle().unwrap(),
            &forms(&scoped_value)[0]
        ),
        Err(ModelAccessError::UnknownAbstractValue)
    );
    session.reset().unwrap();
    assert_eq!(
        session.get_value_readback(scoped_handle, &forms(&scoped_value)[0]),
        Err(ModelAccessError::StaleModel)
    );
    let new_sort = session.declare_sort("U").unwrap();
    session.declare("a", &[], new_sort).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(
        session.get_value_readback(
            session.current_model_handle().unwrap(),
            &forms(&scoped_value)[0]
        ),
        Err(ModelAccessError::UnknownAbstractValue)
    );
}

#[test]
fn unknown_check_retires_the_previous_model() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let a = session.declare("a", &[], u).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let handle = session.current_model_handle().unwrap();
    let term = session.construct(Operator::Apply(a), &[]).unwrap();
    let value = session
        .serialize_value(handle, session.get_value(handle, term).unwrap())
        .unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let result = session
        .check(
            &[],
            CheckLimits {
                timeout: None,
                cancellation: Some(cancellation),
            },
        )
        .unwrap();
    assert!(matches!(result, CheckStatus::Unknown(_)));
    assert_eq!(session.current_model_handle(), None);
    assert_eq!(
        session.get_value_readback(handle, &forms(&value)[0]),
        Err(ModelAccessError::StaleModel)
    );
}
