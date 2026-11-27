use super::*;
/// The source spelling of a core operator; `Symbol`/`DefinedFunction` use the env name.
fn operator_text(operator: RealSyntaxOperator) -> &'static str {
    match operator {
        RealSyntaxOperator::IntegerDiv => "div",
        RealSyntaxOperator::Mod => "mod",
        RealSyntaxOperator::Abs => "abs",
        RealSyntaxOperator::Divisible => "divisible",
        RealSyntaxOperator::True => "true",
        RealSyntaxOperator::False => "false",
        RealSyntaxOperator::Not => "not",
        RealSyntaxOperator::And => "and",
        RealSyntaxOperator::Or => "or",
        RealSyntaxOperator::Xor => "xor",
        RealSyntaxOperator::Implies => "=>",
        RealSyntaxOperator::Equal => "=",
        RealSyntaxOperator::Distinct => "distinct",
        RealSyntaxOperator::Ite => "ite",
        RealSyntaxOperator::Add => "+",
        RealSyntaxOperator::Sub => "-",
        RealSyntaxOperator::Mul => "*",
        RealSyntaxOperator::Div => "/",
        RealSyntaxOperator::Lt => "<",
        RealSyntaxOperator::Leq => "<=",
        RealSyntaxOperator::Gt => ">",
        RealSyntaxOperator::Geq => ">=",
        RealSyntaxOperator::Symbol(_) | RealSyntaxOperator::DefinedFunction(_) => "",
    }
}

/// The head of an application: a core operator spelling, or a declared/defined name.
fn head_name(operator: RealSyntaxOperator, env: &RealSyntaxEnvironment) -> String {
    match operator {
        RealSyntaxOperator::Symbol(id) => env.symbols[id].name.to_string(),
        RealSyntaxOperator::DefinedFunction(id) => env.definitions[id].name.to_string(),
        _ => operator_text(operator).to_string(),
    }
}

/// A node's term, using let names for its shared children; arguments are placeholders.
fn print_term(
    graph: &PreparedRealSyntaxGraph,
    env: &RealSyntaxEnvironment,
    names: &[Option<String>],
    id: usize,
) -> String {
    match &graph.nodes[id] {
        PreparedRealSyntaxNode::IntegerLiteral { spelling, .. } => spelling.to_string(),
        PreparedRealSyntaxNode::IndexedApplication {
            index, children, ..
        } => format!(
            "((_ divisible {index}) {})",
            print_ref(graph, env, names, children[0])
        ),
        PreparedRealSyntaxNode::Annotated { children, .. } => {
            print_ref(graph, env, names, children[0])
        }
        PreparedRealSyntaxNode::Literal { spelling, .. } => spelling.to_string(),
        PreparedRealSyntaxNode::Application {
            operator, children, ..
        } => {
            let head = head_name(*operator, env);
            if children.is_empty() {
                head
            } else {
                let parts: Vec<String> = std::iter::once(head)
                    .chain(
                        children
                            .iter()
                            .map(|child| print_ref(graph, env, names, *child)),
                    )
                    .collect();
                format!("({})", parts.join(" "))
            }
        }
        PreparedRealSyntaxNode::Argument { index, .. } => format!("#arg{index}"),
        PreparedRealSyntaxNode::Bound { .. } | PreparedRealSyntaxNode::Quantifier { .. } => {
            panic!("quantified graph in quantifier-free printer")
        }
    }
}

/// A node as a reference: its let name if shared, else its term.
fn print_ref(
    graph: &PreparedRealSyntaxGraph,
    env: &RealSyntaxEnvironment,
    names: &[Option<String>],
    id: usize,
) -> String {
    match &names[id] {
        Some(name) => name.clone(),
        None => print_term(graph, env, names, id),
    }
}

fn order_shared(
    node: usize,
    nodes: &[PreparedRealSyntaxNode],
    names: &[Option<String>],
    state: &mut [usize],
    order: &mut Vec<usize>,
) {
    if state[node] != 0 {
        return;
    }
    state[node] = 1;
    for child in nodes[node].children() {
        if state[*child] == 0 {
            order_shared(*child, nodes, names, state, order);
        }
    }
    state[node] = 2;
    if names[node].is_some() {
        order.push(node);
    }
}

/// Print a prepared graph to SMT-LIB text; shared nodes once, bound by nested lets.
fn print_graph(graph: &PreparedRealSyntaxGraph, env: &RealSyntaxEnvironment) -> String {
    let n = graph.nodes.len();
    let mut ref_counts = vec![0usize; n];
    ref_counts[graph.root] += 1;
    for node in &graph.nodes {
        if let PreparedRealSyntaxNode::Application { children, .. } = node {
            for child in children {
                ref_counts[*child] += 1;
            }
        }
    }
    let mut reachable = vec![false; n];
    let mut stack = vec![graph.root];
    while let Some(node) = stack.pop() {
        if reachable[node] {
            continue;
        }
        reachable[node] = true;
        for child in graph.nodes[node].children() {
            if !reachable[*child] {
                stack.push(*child);
            }
        }
    }
    let mut names: Vec<Option<String>> = vec![None; n];
    for id in 0..n {
        if ref_counts[id] > 1 && reachable[id] {
            names[id] = Some(format!("t{id}"));
        }
    }
    let mut state = vec![0usize; n];
    let mut order = Vec::new();
    order_shared(graph.root, &graph.nodes, &names, &mut state, &mut order);
    let mut result = print_ref(graph, env, &names, graph.root);
    for id in order.iter().rev() {
        let name = &names[*id].as_ref().expect("ordered nodes are named");
        let body = print_term(graph, env, &names, *id);
        result = format!("(let (({name} {body})) {result})");
    }
    result
}

#[test]
fn print_graph_keeps_identity_and_binds_shared_nodes_once() {
    let env = env_lra();
    // A shared term bound by let: the sum is one node, referenced twice.
    let graph = ok(&env, "(let ((a (+ x y))) (+ a a))");
    let text = print_graph(&graph, &env);
    assert!(text.contains("let"), "{text}");
    assert!(text.contains("(+ x y)"), "{text}");
    // Re-preparing the printed text yields the same two-sum structure.
    let reparsed = ok(&env, &text);
    let sums = reparsed
        .nodes
        .iter()
        .filter(|node| {
            matches!(
                node,
                PreparedRealSyntaxNode::Application {
                    operator: RealSyntaxOperator::Add,
                    ..
                }
            )
        })
        .count();
    assert_eq!(sums, 2, "{text}");
    // A non-shared term prints with no let and the literal bare.
    let graph = ok(&env, "(+ x 1.5)");
    let text = print_graph(&graph, &env);
    assert_eq!(text, "(+ x 1.5)", "{text}");
    // A chain keeps its operands in order.
    let graph = ok(&env, "(< x y z)");
    let text = print_graph(&graph, &env);
    assert_eq!(text, "(< x y z)", "{text}");
}
#[test]
fn a_stop_and_a_budget_are_never_errors_and_never_partial() {
    let env = env_lra();
    let outcome = prep_with(
        &env,
        "(+ 1 2 3)",
        &CheckControl::new(&CheckLimits::default()),
        2,
    );
    assert!(matches!(
        outcome,
        RealSyntaxOutcome::Incomplete { bound: 2 }
    ));
    let outcome = prep_with(
        &env,
        "(+ 1 2 3)",
        &CheckControl::new(&CheckLimits::default()),
        100,
    );
    assert!(matches!(outcome, RealSyntaxOutcome::Prepared(_)));
    let stopped = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        || Duration::from_secs(100),
    );
    let outcome = prep_with(&env, "(+ 1 2 3)", &stopped, 100);
    assert!(
        matches!(outcome, RealSyntaxOutcome::Stopped(StopReason::TimedOut)),
        "the clock must stop preparation without an error or partial graph"
    );
}

fn env_gen() -> RealSyntaxEnvironment {
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
    for name in ["x", "y", "z"] {
        env.add_symbol(Arc::from(name), Vec::new(), RealSyntaxSort::Real);
    }
    for name in ["b", "c", "d"] {
        env.add_symbol(Arc::from(name), Vec::new(), RealSyntaxSort::Boolean);
    }
    for name in ["k1", "k2", "k3"] {
        env.add_symbol(Arc::from(name), Vec::new(), RealSyntaxSort::Real);
    }
    env.add_symbol(
        Arc::from("f"),
        vec![RealSyntaxSort::Real],
        RealSyntaxSort::Real,
    );
    env.add_symbol(
        Arc::from("g"),
        vec![RealSyntaxSort::Boolean, RealSyntaxSort::Real],
        RealSyntaxSort::Boolean,
    );
    // `h` is a defined function with two Real parameters.
    let h_body = form("(* 2 (- a b))");
    env.add_definition(
        Arc::from("h"),
        vec![
            (Arc::from("a"), RealSyntaxSort::Real),
            (Arc::from("b"), RealSyntaxSort::Real),
        ],
        RealSyntaxSort::Real,
        h_body,
    );
    env
}

/// Read every `<id>.smt2` in `RT_GEN_IN`, prepare its assert term, print it to
/// `RT_GEN_OUT/<id>.txt`. Env-gated and ignored: run from the test harness.
#[test]
#[ignore]
fn generated_terms_driver() {
    let Some(in_dir) = std::env::var("RT_GEN_IN").ok() else {
        return;
    };
    let Some(out_dir) = std::env::var("RT_GEN_OUT").ok() else {
        return;
    };
    std::fs::create_dir_all(&out_dir).unwrap();
    let env = env_gen();
    let mut entries: Vec<std::fs::DirEntry> = std::fs::read_dir(&in_dir)
        .unwrap()
        .filter_map(std::result::Result::ok)
        .filter(|e| e.file_name().to_string_lossy().ends_with(".smt2"))
        .collect();
    entries.sort_by_key(|e| e.file_name());
    let mut printed = 0usize;
    let mut refused = 0usize;
    for entry in entries {
        let name = entry.file_name().to_string_lossy().to_string();
        let text = std::fs::read_to_string(entry.path()).unwrap();
        // Extract the assert term: the last `(assert <term>)` before `(check-sat)`.
        let Some(assert_start) = text.rfind("(assert ") else {
            continue;
        };
        let Some(assert_end) = text[assert_start..].find(")\n(check-sat)") else {
            continue;
        };
        let inner = &text[assert_start + 8..assert_start + assert_end];
        let outcome = prep(&env, inner);
        let out_path = std::path::Path::new(&out_dir).join(name.replace(".smt2", ".txt"));
        match outcome {
            RealSyntaxOutcome::Prepared(graph) => {
                let printed_text = print_graph(&graph, &env);
                std::fs::write(&out_path, printed_text + "\n").unwrap();
                printed += 1;
            }
            other => {
                let _ = &other;
                std::fs::write(&out_path, "REFUSED\n").unwrap();
                refused += 1;
            }
        }
    }
    println!("generated-terms: {printed} printed, {refused} refused");
}

/// The term inside the single ``(assert <term>)`` line of a generated fixture file.
fn assert_term(text: &str) -> Option<&str> {
    let line = text.lines().find(|l| l.starts_with("(assert "))?;
    Some(&line["(assert ".len()..line.len() - 1])
}

#[test]
fn generated_terms_fixture_pins_counts_and_rows() {
    let dir =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/real-text/generated");
    let manifest =
        std::fs::read_to_string(dir.join("manifest.tsv")).expect("the generated fixture manifest");
    let rows: Vec<(usize, String)> = manifest
        .lines()
        .map(|l| {
            let mut p = l.split('\t');
            let id: usize = p.next().expect("id").parse().expect("id parses");
            let category = p.next().expect("category").to_string();
            (id, category)
        })
        .collect();
    assert_eq!(rows.len(), 1500, "the fixture pins 1500 rows");

    let expected: Vec<(&str, usize)> = vec![
        ("real_arith", 380),
        ("cmp", 240),
        ("bool_ops", 200),
        ("ite", 150),
        ("let_simple", 150),
        ("let_seq", 120),
        ("defined_func", 130),
        ("long_decimal", 110),
        ("unary_minus", 20),
    ];
    let mut counts: std::collections::HashMap<&str, usize> =
        expected.iter().map(|(c, _)| (*c, 0usize)).collect();
    let env = env_gen();
    for (id, category) in &rows {
        let path = dir.join(format!("{id}.smt2"));
        let text =
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("row {id} missing: {e}"));
        let term = assert_term(&text).unwrap_or_else(|| panic!("row {id} has no assert term"));
        match prep(&env, term) {
            RealSyntaxOutcome::Prepared(_) => {}
            RealSyntaxOutcome::Error(e) => panic!("row {id} ({category}) refused: {term}: {e:?}"),
            RealSyntaxOutcome::Stopped(r) => panic!("row {id} stopped: {r:?}"),
            RealSyntaxOutcome::Incomplete { .. } => panic!("row {id} incomplete"),
        }
        *counts
            .get_mut(category.as_str())
            .unwrap_or_else(|| panic!("row {id}: unknown category {category}")) += 1;
    }
    for (category, n) in &expected {
        assert_eq!(counts[*category], *n, "category {category} pins {n} rows");
    }
    // Spot-checked rows pin representative content per category.
    let spot: Vec<(&str, &str)> = vec![
        ("0", "(- y)"),
        ("1120", "(let ((k2 (/ 0.0001 2)) (k1 k2)) k1)"),
        ("1370", "0.5111111111111111111111"),
        ("1480", "(- (* 999999.1 z))"),
    ];
    for (id, term) in spot {
        let text = std::fs::read_to_string(dir.join(format!("{id}.smt2"))).unwrap();
        assert_eq!(assert_term(&text), Some(term), "row {id} content");
    }
}

#[test]
fn a_unary_minus_keeps_one_operand_and_is_not_a_subtraction_of_the_next() {
    let env = env_lra();
    let graph = ok(&env, "(+ (- x) 1)");
    let root = &graph.nodes[graph.root];
    // The whole term is a two-argument addition.
    let PreparedRealSyntaxNode::Application {
        operator: RealSyntaxOperator::Add,
        children,
        ..
    } = root
    else {
        panic!("(+ (- x) 1) must prepare as an addition");
    };
    assert_eq!(children.len(), 2, "the sum has two summands");
    // The first summand is the unary minus of ``x``: a ``Sub`` with exactly one
    // child. A reader that folds a unary minus into a binary subtraction that
    // consumes the following summand would give it two children here.
    let minus = &graph.nodes[children[0]];
    let PreparedRealSyntaxNode::Application {
        operator: RealSyntaxOperator::Sub,
        children: minus_children,
        ..
    } = minus
    else {
        panic!("the first summand must be the unary minus");
    };
    assert_eq!(
        minus_children.len(),
        1,
        "a unary minus keeps its single operand; it is not a subtraction from the next operand"
    );
    // The second summand is the literal one.
    assert_eq!(
        graph.nodes[children[1]].constant(),
        Some(exact_rational(1, 1)),
        "the sum's second operand is untouched"
    );
}
