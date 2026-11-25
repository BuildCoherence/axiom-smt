use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;

use super::*;
use crate::query::CheckLimits;
use crate::reader::{Node as ReaderNode, SExprKind, TokenKind};

#[derive(Debug)]
enum Failure {
    Unsupported(String),
    Mismatch(String),
}

#[derive(Clone, Debug, PartialEq)]
enum Expression {
    Number(Rational, Ty),
    Variable(String, Ty),
    Bound(usize, Ty),
    Application(Op, Ty, Vec<Expression>),
    IndexedApplication(Op, rug::Integer, Ty, Vec<Expression>),
    Quantifier(bool, Vec<Ty>, Box<Expression>),
}

impl Expression {
    fn shifted(&self, amount: usize, cutoff: usize) -> Result<Self, String> {
        Ok(match self {
            Self::Bound(index, ty) if *index >= cutoff => Self::Bound(
                index.checked_add(amount).ok_or("bound index overflow")?,
                *ty,
            ),
            Self::Application(op, ty, args) => Self::Application(
                *op,
                *ty,
                args.iter()
                    .map(|arg| arg.shifted(amount, cutoff))
                    .collect::<Result<_, _>>()?,
            ),
            Self::IndexedApplication(op, index, ty, args) => Self::IndexedApplication(
                *op,
                index.clone(),
                *ty,
                args.iter()
                    .map(|arg| arg.shifted(amount, cutoff))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Quantifier(universal, binders, body) => Self::Quantifier(
                *universal,
                binders.clone(),
                Box::new(body.shifted(amount, cutoff + binders.len())?),
            ),
            other => other.clone(),
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn prepared(
    graph: &PreparedRealSyntaxGraph,
    id: usize,
    parameters: &[Expression],
    binder_depth: usize,
    names: &dyn Fn(usize) -> Result<String, String>,
    control: &CheckControl,
    depth: usize,
) -> Result<Expression, String> {
    tick(control, depth)?;
    match graph
        .nodes
        .get(id)
        .ok_or("missing prepared arithmetic node")?
    {
        Node::Literal { value, .. } => Ok(Expression::Number(value.to_rug(), Ty::Real)),
        Node::IntegerLiteral { value, .. } => Ok(Expression::Number(
            Rational::from(value.to_rug()),
            Ty::Integer,
        )),
        Node::Bound { index, sort } => Ok(Expression::Bound(*index, *sort)),
        Node::Argument { index, .. } => parameters
            .get(*index)
            .ok_or("open arithmetic definition")?
            .shifted(binder_depth, 0),
        Node::Quantifier {
            universal,
            binders,
            children,
        } => {
            let [body] = children.as_slice() else {
                return Err("arithmetic quantifier body".into());
            };
            let body = prepared(
                graph,
                *body,
                parameters,
                binder_depth + binders.len(),
                names,
                control,
                depth + 1,
            )?;
            Ok(Expression::Quantifier(
                *universal,
                binders.iter().map(|(_, ty)| *ty).collect(),
                Box::new(body),
            ))
        }
        Node::Annotated { children, .. } => {
            let [body] = children.as_slice() else {
                return Err("arithmetic annotation body".into());
            };
            prepared(
                graph,
                *body,
                parameters,
                binder_depth,
                names,
                control,
                depth + 1,
            )
        }
        Node::IndexedApplication {
            operator,
            index,
            children,
            sort,
            ..
        } => {
            let args = children
                .iter()
                .map(|&child| {
                    prepared(
                        graph,
                        child,
                        parameters,
                        binder_depth,
                        names,
                        control,
                        depth + 1,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Expression::IndexedApplication(
                *operator,
                index.to_rug(),
                *sort,
                args,
            ))
        }
        Node::Application {
            operator,
            sort,
            children,
            ..
        } => {
            let args = children
                .iter()
                .map(|&child| {
                    prepared(
                        graph,
                        child,
                        parameters,
                        binder_depth,
                        names,
                        control,
                        depth + 1,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            match *operator {
                Op::Symbol(index) if args.is_empty() => {
                    Ok(Expression::Variable(names(index)?, *sort))
                }
                Op::DefinedFunction(index) => {
                    let definition = graph
                        .definitions
                        .get(index)
                        .ok_or("missing arithmetic definition")?;
                    prepared(graph, definition.body, &args, 0, names, control, depth + 1)
                }
                op => Ok(Expression::Application(op, *sort, args)),
            }
        }
    }
}

fn print_form(node: ReaderNode<'_>) -> String {
    enum Step<'a> {
        Form(ReaderNode<'a>),
        Close,
    }
    let mut text = String::new();
    let mut pending = vec![Step::Form(node)];
    while let Some(step) = pending.pop() {
        match step {
            Step::Close => text.push_str(") "),
            Step::Form(node) => match node.kind() {
                NodeKind::Atom(token) => {
                    match token.kind() {
                        TokenKind::QuotedSymbol => {
                            text.push('|');
                            text.push_str(token.text());
                            text.push('|');
                        }
                        TokenKind::String => {
                            text.push('"');
                            text.push_str(&token.text().replace('"', "\"\""));
                            text.push('"');
                        }
                        _ => text.push_str(token.text()),
                    }
                    text.push(' ');
                }
                NodeKind::List(items) => {
                    text.push('(');
                    pending.push(Step::Close);
                    let children: Vec<_> = items.iter().collect();
                    pending.extend(children.into_iter().rev().map(Step::Form));
                }
            },
        }
    }
    text
}

fn source_text(source: &str) -> Result<(String, bool), Failure> {
    let mut reader = SExprReader::new("arithmetic round trip");
    reader
        .feed(source.as_bytes())
        .map_err(|error| Failure::Mismatch(format!("source reader: {error:?}")))?;
    reader.finish();
    let mut forms = Vec::new();
    let mut integer = None;
    loop {
        match reader
            .next_form()
            .map_err(|error| Failure::Mismatch(format!("source form: {error:?}")))?
        {
            ReadOutcome::Item(form) => {
                let SExprKind::List(items) = &form.kind else {
                    return Err(Failure::Mismatch("source command".into()));
                };
                let Some(head) = items.first() else {
                    return Err(Failure::Mismatch("empty source command".into()));
                };
                let SExprKind::Atom(head) = &head.kind else {
                    return Err(Failure::Mismatch("source command head".into()));
                };
                match head.text.as_str() {
                    "set-logic" => {
                        let Some(logic) = items.get(1) else {
                            return Err(Failure::Mismatch("source logic".into()));
                        };
                        let SExprKind::Atom(logic) = &logic.kind else {
                            return Err(Failure::Mismatch("source logic atom".into()));
                        };
                        integer = Some(match logic.text.as_str() {
                            "LIA" | "QF_LIA" => true,
                            "LRA" | "QF_LRA" => false,
                            other => return Err(Failure::Mismatch(format!("logic {other}"))),
                        });
                    }
                    "declare-const" | "declare-fun" | "define-fun" | "assert" => forms.push(form),
                    "set-info" | "set-option" | "check-sat" | "get-model" | "get-unsat-core"
                    | "get-info" | "exit" | "echo" => {}
                    other => return Err(Failure::Mismatch(format!("command {other}"))),
                }
            }
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => return Err(Failure::Mismatch("incomplete source".into())),
        }
    }
    let integer = integer.ok_or_else(|| Failure::Mismatch("missing logic".into()))?;
    let mut result = format!(
        "(set-logic {})\n",
        if integer { "QF_LIA" } else { "QF_LRA" }
    );
    for form in forms {
        result.push_str(&print_form(Syntax::from_tree(&form).root()));
        result.push('\n');
    }
    Ok((result, integer))
}

fn expressions(
    source: &str,
    integer: bool,
    original_names: bool,
    control: &CheckControl,
) -> Result<Vec<Expression>, Failure> {
    let logic = if integer {
        RealSyntaxLogic::QfLia
    } else {
        RealSyntaxLogic::QfLra
    };
    let parsed = pipe::read_integer(&mut source.as_bytes(), control, logic)
        .map_err(|error| Failure::Mismatch(format!("capture reader: {error:?}")))?;
    parsed
        .forms()
        .iter()
        .map(|form| {
            let syntax = Syntax::from_tree(form);
            let graph =
                match prepare_quantified(syntax.root(), parsed.environment(), control, NODE_BUDGET)
                {
                    RealSyntaxOutcome::Prepared(graph) => graph,
                    RealSyntaxOutcome::Error(error) => {
                        return Err(Failure::Unsupported(format!(
                            "typed capture: {:?}",
                            error.kind
                        )))
                    }
                    RealSyntaxOutcome::Stopped(reason) => {
                        return Err(Failure::Mismatch(format!(
                            "typed capture stopped: {reason:?}"
                        )))
                    }
                    RealSyntaxOutcome::Incomplete { bound } => {
                        return Err(Failure::Mismatch(format!("typed capture budget: {bound}")))
                    }
                };
            prepared(
                &graph,
                graph.root,
                &[],
                0,
                &|index| {
                    if original_names {
                        Ok(format!("s{index}"))
                    } else {
                        parsed
                            .environment()
                            .symbols
                            .get(index)
                            .map(|symbol| symbol.name.to_string())
                            .ok_or_else(|| "round trip variable".into())
                    }
                },
                control,
                0,
            )
            .map_err(Failure::Mismatch)
        })
        .collect()
}

fn decimal(value: &Rational, ty: Ty) -> Result<String, Failure> {
    if ty == Ty::Integer {
        if *value.denom() != 1 {
            return Err(Failure::Mismatch("fractional integer literal".into()));
        }
        return Ok(value.numer().to_string());
    }
    if ty != Ty::Real {
        return Err(Failure::Mismatch("nonnumeric literal".into()));
    }
    let mut denominator = value.denom().clone();
    let mut twos = 0usize;
    while denominator.is_even() {
        denominator /= 2;
        twos += 1;
    }
    let mut fives = 0usize;
    while denominator.is_divisible_u(5) {
        denominator /= 5;
        fives += 1;
    }
    if denominator != 1 {
        return Err(Failure::Mismatch("nondecimal literal value".into()));
    }
    let places = twos.max(fives).max(1);
    let mut scale = rug::Integer::from(1);
    for _ in 0..places {
        scale *= 10;
    }
    let mut scaled = value.numer().clone();
    scaled *= scale;
    scaled /= value.denom();
    let negative = scaled < 0;
    let mut digits = scaled.abs().to_string();
    if digits.len() <= places {
        digits = format!("{}{}", "0".repeat(places + 1 - digits.len()), digits);
    }
    let at = digits.len() - places;
    digits.insert(at, '.');
    if negative {
        digits.insert(0, '-');
    }
    Ok(digits)
}

fn print_expression(
    expression: &Expression,
    bound: &mut Vec<(String, Ty)>,
    variables: &mut BTreeMap<String, Ty>,
    counter: &mut usize,
) -> Result<String, Failure> {
    match expression {
        Expression::Number(value, ty) => decimal(value, *ty),
        Expression::Variable(name, ty) => {
            if variables
                .insert(name.clone(), *ty)
                .is_some_and(|old| old != *ty)
            {
                return Err(Failure::Mismatch("variable sort collision".into()));
            }
            Ok(name.clone())
        }
        Expression::Bound(index, ty) => {
            let (name, expected) = bound
                .len()
                .checked_sub(index + 1)
                .and_then(|at| bound.get(at))
                .ok_or_else(|| Failure::Mismatch("open round trip variable".into()))?;
            if expected != ty {
                return Err(Failure::Mismatch("round trip bound sort".into()));
            }
            Ok(name.clone())
        }
        Expression::Application(op, _, args) => {
            let head = match op {
                Op::IntegerDiv => "div",
                Op::Mod => "mod",
                op => spelling(*op).map_err(Failure::Mismatch)?,
            };
            if args.is_empty() {
                return Ok(head.to_string());
            }
            let args = args
                .iter()
                .map(|arg| print_expression(arg, bound, variables, counter))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!("({head} {})", args.join(" ")))
        }
        Expression::IndexedApplication(op, index, _, args) => {
            let head = match op {
                Op::Divisible => "divisible",
                _ => {
                    return Err(Failure::Mismatch(
                        "unknown indexed arithmetic operator".into(),
                    ))
                }
            };
            let args = args
                .iter()
                .map(|arg| print_expression(arg, bound, variables, counter))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(format!("((_ {head} {index}) {})", args.join(" ")))
        }
        Expression::Quantifier(universal, binders, body) => {
            let mut printed_binders = Vec::with_capacity(binders.len());
            for &ty in binders {
                let name = format!("b{counter}");
                *counter += 1;
                printed_binders.push(format!(
                    "({name} {})",
                    sort_name(ty).map_err(Failure::Mismatch)?
                ));
                bound.push((name, ty));
            }
            let body = print_expression(body, bound, variables, counter)?;
            bound.truncate(bound.len() - binders.len());
            Ok(format!(
                "({} ({}) {body})",
                if *universal { "forall" } else { "exists" },
                printed_binders.join(" ")
            ))
        }
    }
}

fn roundtrip(source: &str) -> Result<usize, Failure> {
    let control = CheckControl::new(&CheckLimits::default());
    let (source, integer) = source_text(source)?;
    let expected = expressions(&source, integer, true, &control)?;
    let mut variables = BTreeMap::new();
    let mut counter = 0;
    let assertions = expected
        .iter()
        .map(|expression| {
            print_expression(expression, &mut Vec::new(), &mut variables, &mut counter)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut printed = format!(
        "(set-logic {})\n",
        if integer { "QF_LIA" } else { "QF_LRA" }
    );
    for (name, ty) in variables {
        printed.push_str(&format!(
            "(declare-const {name} {})\n",
            sort_name(ty).map_err(Failure::Mismatch)?
        ));
    }
    for assertion in assertions {
        printed.push_str(&format!("(assert {assertion})\n"));
    }
    let actual = expressions(&printed, integer, false, &control)
        .map_err(|error| Failure::Mismatch(format!("printed capture: {error:?}")))?;
    if actual != expected {
        return Err(Failure::Mismatch(
            "operator, arity, sort or binding changed".into(),
        ));
    }
    Ok(actual.len())
}

#[test]
fn quantified_arithmetic_roundtrip_preserves_lexical_scope() {
    for source in [
        "(set-logic LIA)(define-fun p ((a Int)) Bool (forall ((b Int)) (= a b)))(assert (forall ((x Int)) (p x)))",
        "(set-logic LIA)(assert (forall ((x Int)) (let ((a x)) (forall ((y Int)) (= a x)))))",
        "(set-logic LIA)(assert (forall ((x Int)) (=> (< 0 x 2) (= (- x 1 2) (- x)))))",
        "(set-logic LIA)(assert (forall ((p Bool)) (exists ((q Bool)) (or p q))))",
        "(set-logic LRA)(declare-const r Real)(assert (forall ((x Real)) (= (+ x 0.125 r) (- x 2.50))))",
        "(set-logic LRA)(declare-const |r:0| Real)(assert (forall ((|v0:1| Real)) (= |v0:1| |r:0|)))",
    ] {
        assert!(roundtrip(source).is_ok(), "{source}: {:?}", roundtrip(source));
    }
}

#[test]
fn quantified_arithmetic_source_printer_preserves_tokens_without_recursive_nesting() {
    let source = "(echo \"a\"\"b\" |v0:1|)";
    let mut reader = SExprReader::new("quoted source");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("source form");
    };
    let printed = print_form(Syntax::from_tree(&form).root());
    let mut reader = SExprReader::new("printed source");
    reader.feed(printed.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("printed form");
    };
    let SExprKind::List(items) = &form.kind else {
        panic!("printed list");
    };
    for (item, kind, text) in [
        (&items[1], TokenKind::String, "a\"b"),
        (&items[2], TokenKind::QuotedSymbol, "v0:1"),
    ] {
        let SExprKind::Atom(token) = &item.kind else {
            panic!("printed token");
        };
        assert_eq!(token.kind, kind);
        assert_eq!(token.text, text);
    }
    let depth = 4096;
    let source = format!("{}x{}", "(".repeat(depth), ")".repeat(depth));
    let mut reader = SExprReader::new("nested source");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("nested form");
    };
    let printed = print_form(Syntax::from_tree(&form).root());
    assert_eq!(printed.bytes().filter(|&byte| byte == b'(').count(), depth);
    assert_eq!(printed.bytes().filter(|&byte| byte == b')').count(), depth);
}

#[test]
fn quantified_arithmetic_roundtrip_preserves_integer_division() {
    for op in ["div", "mod"] {
        let source = format!("(set-logic LIA)(assert (forall ((x Int)) (= ({op} x 2) 0)))");
        assert!(
            roundtrip(&source).is_ok(),
            "{source}: {:?}",
            roundtrip(&source)
        );
    }
    let source = "(set-logic LIA)(assert (forall ((x Int)) ((_ divisible 3) x)))";
    assert!(roundtrip(source).is_ok(), "{:?}", roundtrip(source));
}

#[test]
fn quantified_arithmetic_roundtrip_preserves_wide_binder_blocks() {
    let binders = (0..600)
        .map(|index| format!("(x{index} Real)"))
        .collect::<Vec<_>>()
        .join(" ");
    let source = format!("(set-logic LRA)(assert (exists ({binders}) (= x599 x0)))");
    assert!(roundtrip(&source).is_ok(), "{:?}", roundtrip(&source));
}

#[test]
#[ignore]
fn quantified_arithmetic_selection_roundtrip() {
    let manifest =
        std::env::var("LA_QUANT_INPUTS").expect("LA_QUANT_INPUTS names an absolute input manifest");
    assert!(Path::new(&manifest).is_absolute());
    let inputs = std::fs::read_to_string(&manifest).unwrap();
    let mut passed = 0usize;
    let mut unsupported = 0usize;
    let mut failed = 0usize;
    for path in inputs.lines().filter(|line| !line.trim().is_empty()) {
        assert!(
            Path::new(path).is_absolute(),
            "input path must be absolute: {path}"
        );
        println!("ROUNDTRIP_BEGIN\t{path:?}");
        std::io::stdout().flush().unwrap();
        match std::fs::read_to_string(path)
            .map_err(|error| Failure::Mismatch(format!("file read: {error}")))
            .and_then(|source| roundtrip(&source))
        {
            Ok(assertions) => {
                passed += 1;
                println!("ROUNDTRIP\t{path:?}\tpassed\tassertions={assertions}");
            }
            Err(Failure::Unsupported(reason)) => {
                unsupported += 1;
                println!("ROUNDTRIP\t{path:?}\tunsupported\t{reason:?}");
            }
            Err(Failure::Mismatch(reason)) => {
                failed += 1;
                println!("ROUNDTRIP\t{path:?}\tfailed\t{reason:?}");
            }
        }
    }
    println!(
        "ROUNDTRIP_TOTAL\tfiles={}\tpassed={passed}\tunsupported={unsupported}\tfailed={failed}",
        passed + unsupported + failed
    );
    assert_eq!(failed, 0);
}
