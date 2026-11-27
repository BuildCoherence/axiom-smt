use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::reader::{ReadOutcome, SExprReader};
use crate::term::quantified::{OriginalFormulaRef, OriginalKind, OriginalNodeId};
use crate::term::{BitVectorOperator as O, SortDescriptor};
use std::io::BufRead;

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Key {
    Ground(Term),
    Syntax(OriginalNodeId),
}

impl From<OriginalFormulaRef> for Key {
    fn from(root: OriginalFormulaRef) -> Self {
        match root {
            OriginalFormulaRef::Ground(term) => Self::Ground(term),
            OriginalFormulaRef::Syntax(id) => Self::Syntax(id),
        }
    }
}

struct Printer<'a> {
    snapshot: &'a QuerySnapshot,
    declarations: HashMap<Declaration, usize>,
    next: usize,
}

#[derive(Default)]
struct PrintedScope {
    known: HashMap<Key, String>,
    definitions: Vec<String>,
}

impl PrintedScope {
    fn finish(&self, root: OriginalFormulaRef) -> String {
        let mut output = self.definitions.join("");
        output.push_str(&self.known[&Key::from(root)]);
        output.extend(std::iter::repeat_n(')', self.definitions.len()));
        output
    }
}

enum Frame {
    Visit(usize, OriginalFormulaRef, usize),
    Ground(usize, OriginalFormulaRef, String, Vec<OriginalFormulaRef>),
    Quantifier(usize, OriginalFormulaRef, String, usize, OriginalFormulaRef),
}

impl Printer<'_> {
    fn sort(&self, sort: Sort) -> String {
        if let Some(captured) = self
            .snapshot
            .captured_arrays()
            .iter()
            .find(|captured| captured.roles.array == sort)
        {
            return format!(
                "(Array {} {})",
                Self::scalar_sort(&captured.index),
                Self::scalar_sort(&captured.element)
            );
        }
        if sort == self.snapshot.bool_sort() {
            "Bool".into()
        } else {
            format!(
                "(_ BitVec {})",
                self.snapshot.bit_vector_width(sort).unwrap()
            )
        }
    }

    fn scalar_sort(descriptor: &SortDescriptor) -> String {
        match descriptor {
            SortDescriptor::Boolean => "Bool".into(),
            SortDescriptor::BitVector(width) => format!("(_ BitVec {width})"),
            _ => panic!("a scalar array component"),
        }
    }

    fn scope(&mut self, root: OriginalFormulaRef, depth: usize) -> String {
        let mut scopes = vec![PrintedScope::default()];
        let mut pending = vec![Frame::Visit(0, root, depth)];
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Visit(scope, node, depth) => {
                    if scopes[scope].known.contains_key(&Key::from(node)) {
                        continue;
                    }
                    let (kind, children, binders) = self.info(node);
                    let leaf = match kind {
                        OriginalKind::Bound(index) => {
                            Some(format!("|v{}|", depth - index as usize - 1))
                        }
                        OriginalKind::Ground(Operator::BoolConst(value)) => Some(value.to_string()),
                        OriginalKind::Ground(Operator::Apply(declaration))
                            if children.is_empty() =>
                        {
                            Some(format!("|d{}|", self.declarations[&declaration]))
                        }
                        OriginalKind::Ground(Operator::BitVector(handle)) => {
                            let descriptor = self.snapshot.bit_vector_descriptor(handle).unwrap();
                            descriptor.literal.as_ref().map(|literal| {
                                format!("(_ bv{literal} {})", descriptor.width.unwrap())
                            })
                        }
                        _ => None,
                    };
                    if let Some(value) = leaf {
                        scopes[scope].known.insert(Key::from(node), value);
                        continue;
                    }
                    match kind {
                        OriginalKind::Forall | OriginalKind::Exists => {
                            let binders_text = binders
                                .iter()
                                .enumerate()
                                .map(|(index, &sort)| {
                                    format!("(|v{}| {})", depth + index, self.sort(sort))
                                })
                                .collect::<Vec<_>>()
                                .join(" ");
                            let head = if kind == OriginalKind::Forall {
                                "forall"
                            } else {
                                "exists"
                            };
                            let inner = scopes.len();
                            scopes.push(PrintedScope::default());
                            pending.push(Frame::Quantifier(
                                scope,
                                node,
                                format!("({head} ({binders_text}) "),
                                inner,
                                children[0],
                            ));
                            pending.push(Frame::Visit(inner, children[0], depth + binders.len()));
                        }
                        OriginalKind::Ground(operator) => {
                            let head = self.head(operator);
                            pending.push(Frame::Ground(scope, node, head, children.clone()));
                            pending.extend(
                                children
                                    .into_iter()
                                    .rev()
                                    .map(|child| Frame::Visit(scope, child, depth)),
                            );
                        }
                        OriginalKind::Bound(_) => unreachable!(),
                    }
                }
                Frame::Ground(scope, node, head, children) => {
                    let arguments = children
                        .iter()
                        .map(|&child| scopes[scope].known[&Key::from(child)].as_str())
                        .collect::<Vec<_>>()
                        .join(" ");
                    self.bind(&mut scopes[scope], node, format!("({head} {arguments})"));
                }
                Frame::Quantifier(scope, node, prefix, inner, body) => {
                    let expression = format!("{prefix}{})", scopes[inner].finish(body));
                    self.bind(&mut scopes[scope], node, expression);
                }
            }
        }
        scopes[0].finish(root)
    }

    fn info(&self, root: OriginalFormulaRef) -> (OriginalKind, Vec<OriginalFormulaRef>, Vec<Sort>) {
        match root {
            OriginalFormulaRef::Ground(term) => {
                let term = self.snapshot.term(term).unwrap();
                (
                    OriginalKind::Ground(term.operator),
                    term.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Ground)
                        .collect::<Vec<_>>(),
                    Vec::new(),
                )
            }
            OriginalFormulaRef::Syntax(id) => {
                let view = self.snapshot.original_view().unwrap();
                let node = view.node(id).unwrap();
                (
                    node.kind,
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Syntax)
                        .collect(),
                    node.binders.to_vec(),
                )
            }
        }
    }

    fn head(&self, operator: Operator) -> String {
        match operator {
            Operator::BitVector(handle) => {
                let descriptor = self.snapshot.bit_vector_descriptor(handle).unwrap();
                let operator = descriptor.operator.unwrap();
                match operator {
                    O::Extract(high, low) => format!("(_ extract {high} {low})"),
                    O::Repeat(count)
                    | O::ZeroExtend(count)
                    | O::SignExtend(count)
                    | O::RotateLeft(count)
                    | O::RotateRight(count) => format!("(_ {} {count})", operator.name()),
                    _ => operator.name().into(),
                }
            }
            Operator::Equal => "=".into(),
            Operator::Distinct => "distinct".into(),
            Operator::Not => "not".into(),
            Operator::And => "and".into(),
            Operator::Or => "or".into(),
            Operator::Implies => "=>".into(),
            Operator::Xor => "xor".into(),
            Operator::Ite => "ite".into(),
            Operator::Apply(declaration) => self
                .snapshot
                .captured_arrays()
                .iter()
                .find_map(|captured| {
                    if captured.roles.select == declaration {
                        Some("select".into())
                    } else if captured.roles.store == declaration {
                        Some("store".into())
                    } else {
                        None
                    }
                })
                .unwrap_or_else(|| format!("|d{}|", self.declarations[&declaration])),
            Operator::BoolConst(_) => unreachable!(),
        }
    }

    fn bind(&mut self, scope: &mut PrintedScope, root: OriginalFormulaRef, expression: String) {
        let name = format!("|t{}|", self.next);
        self.next += 1;
        scope
            .definitions
            .push(format!("(let (({name} {expression})) "));
        scope.known.insert(Key::from(root), name);
    }
}

fn printed(snapshot: &QuerySnapshot) -> String {
    let declarations: Vec<_> = snapshot
        .live_declarations()
        .filter(|(declaration, _)| {
            !snapshot.captured_arrays().iter().any(|captured| {
                captured.roles.select == *declaration || captured.roles.store == *declaration
            })
        })
        .collect();
    let mut printer = Printer {
        snapshot,
        declarations: declarations
            .iter()
            .enumerate()
            .map(|(index, (declaration, _))| (*declaration, index))
            .collect(),
        next: 0,
    };
    let logic = match snapshot.config().logic {
        Logic::UfBv => "UFBV",
        Logic::Aufbv => "AUFBV",
        Logic::QfUfBv if snapshot.is_quantified() => "UFBV",
        Logic::QfAufbv if snapshot.is_quantified() => "AUFBV",
        Logic::QfUfBv => "QF_UFBV",
        Logic::QfAbv => "QF_ABV",
        Logic::QfAufbv => "QF_AUFBV",
        _ => "BV",
    };
    let mut output = format!("(set-logic {logic})");
    for (index, (_, declaration)) in declarations.into_iter().enumerate() {
        let arguments = declaration
            .arguments
            .iter()
            .map(|&sort| printer.sort(sort))
            .collect::<Vec<_>>()
            .join(" ");
        output.push_str(&format!(
            "(declare-fun |d{index}| ({arguments}) {})",
            printer.sort(declaration.result)
        ));
    }
    let roots: Vec<_> = if snapshot.is_quantified() {
        snapshot
            .original_view()
            .unwrap()
            .assertions()
            .map(|assertion| assertion.root)
            .collect()
    } else {
        snapshot
            .assertions()
            .iter()
            .map(|assertion| OriginalFormulaRef::Ground(assertion.term))
            .collect()
    };
    for root in roots {
        output.push_str(&format!("(assert {})", printer.scope(root, 0)));
    }
    output.push_str("(check-sat-assuming (");
    for assumption in snapshot.assumptions() {
        let atom = snapshot.term(assumption.atom).unwrap();
        let Operator::Apply(declaration) = atom.operator else {
            panic!("a propositional assumption")
        };
        let name = format!("|d{}|", printer.declarations[&declaration]);
        if assumption.negated {
            output.push_str(&format!("(not {name}) "));
        } else {
            output.push_str(&format!("{name} "));
        }
    }
    output.push_str("))");
    output
}

fn visit_captures(source: &str, mut visit: impl FnMut(QuerySnapshot)) -> usize {
    let mut session = private_session();
    session.set_logic(Logic::Bv).unwrap();
    let mut reader = SExprReader::new("bit-vector-round-trip");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut count = 0;
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        match outcome.kind {
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                session.set_logic(logic).unwrap();
            }
            CommandOutcomeKind::Request(CommandRequest::Check(check)) => {
                count += 1;
                visit(check.snapshot().unwrap().clone());
            }
            _ => {}
        }
    }
    count
}

fn round_trip(source: &str) -> usize {
    visit_captures(source, |snapshot| {
        let first = printed(&snapshot);
        assert_eq!(
            visit_captures(&first, |second| assert_eq!(first, printed(&second))),
            1
        );
    })
}

#[test]
fn quantified_capture_printer_preserves_bv_desugaring_and_binder_shifts() {
    let source = "(set-logic BV)(define-sort Word () (_ BitVec 4))
        (declare-const c Word)(declare-const p Bool)
        (define-fun f ((a Word)) Word (bvadd a #x1 #x2))
        (define-fun q ((a Word)) Bool (forall ((x Word))
            (let ((saved a)) (exists ((y Word)) (= (bvsub y x) saved)))))
        (assert (q c))
        (assert (forall ((x Word)) (let ((y (f x)))
            (exists ((z Word)) (= (bvadd y z #x3) ((_ rotate_left 5) x) c)))))
        (assert (forall ((x Word)) (= ((_ extract 3 0) ((_ zero_extend 4) x)) x)))
        (check-sat)(check-sat-assuming (p (not p)))";
    assert_eq!(round_trip(source), 2);
}

#[test]
fn quantified_capture_printer_preserves_uf_signatures_and_shadowed_symbols() {
    let source = "(set-logic UFBV)
        (declare-const |d0| (_ BitVec 3))(declare-const |v0| Bool)
        (declare-fun |with spaces| ((_ BitVec 3) Bool) (_ BitVec 5))
        (declare-fun |t0| ((_ BitVec 5)) Bool)
        (assert (forall ((|v0| (_ BitVec 3)))
            (let ((saved |v0|) (|v0| (|with spaces| |v0| true)))
                (exists ((|v0| (_ BitVec 5)))
                    (and (|t0| |v0|) (= |v0| (|with spaces| saved false)))))))
        (check-sat)(check-sat-assuming (|v0| (not |v0|)))";
    assert_eq!(
        visit_captures(source, |snapshot| {
            let signatures: Vec<_> = snapshot
                .live_declarations()
                .filter(|(_, declaration)| !declaration.arguments.is_empty())
                .map(|(_, declaration)| {
                    (
                        declaration.arguments.len(),
                        snapshot.bit_vector_width(declaration.result),
                    )
                })
                .collect();
            assert_eq!(signatures, [(2, Some(5)), (1, None)]);
            assert!(snapshot.captured_arrays().is_empty());
            let first = printed(&snapshot);
            assert_eq!(
                visit_captures(&first, |second| assert_eq!(first, printed(&second))),
                1
            );
        }),
        2
    );
}

#[test]
fn quantified_capture_printer_preserves_array_roles_and_scalar_binders() {
    let source = "(set-logic AUFBV)
        (define-sort Index () (_ BitVec 3))(define-sort Value () (_ BitVec 5))
        (declare-const |an array| (Array Index Value))
        (declare-const |boolean index| (Array Bool Index))
        (declare-fun |array reader| ((Array Index Value) Index) Value)
        (declare-fun |array maker| (Index) (Array Index Value))
        (assert (forall ((|an array| Index))
            (let ((saved |an array|) (|an array| (|array maker| |an array|)))
                (exists ((saved Value))
                    (= (select (store |an array| #b000 saved) #b000)
                       (|array reader| |an array| #b000))))))
        (assert (forall ((p Bool))
            (= (select |boolean index| p) (select |boolean index| (not (not p))))))
        (assert (forall ((i Index))
            (= (store |an array| i (select |an array| i)) |an array|)))
        (check-sat)";
    assert_eq!(
        visit_captures(source, |snapshot| {
            assert_eq!(snapshot.captured_arrays().len(), 2);
            let boolean_index = snapshot
                .captured_arrays()
                .iter()
                .find(|captured| captured.index == SortDescriptor::Boolean)
                .unwrap();
            assert_eq!(
                boolean_index.element,
                SortDescriptor::BitVector(std::num::NonZeroU32::new(3).unwrap())
            );
            let first = printed(&snapshot);
            assert_eq!(
                visit_captures(&first, |second| assert_eq!(first, printed(&second))),
                1
            );
        }),
        1
    );
}

#[test]
#[ignore = "reads absolute corpus paths from standard input"]
fn quantified_bv_selection_capture_round_trips() {
    let mut files = 0;
    let mut checks = 0;
    for path in std::io::stdin().lock().lines() {
        let path = path.unwrap();
        assert!(std::path::Path::new(&path).is_absolute());
        let source = std::fs::read_to_string(&path).unwrap();
        checks += round_trip(&source);
        files += 1;
        println!("round-trip {files} {checks} {path}");
    }
    assert!(files > 0);
    println!("round-trip total files={files} checks={checks}");
}

#[test]
fn a_deep_captured_bv_formula_prints_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut session = private_session();
            let mut value = session.bit_vector_literal("0", 4).unwrap();
            let zero = value;
            for _ in 0..1500 {
                value = session.bit_vector_apply(O::NotBits, &[value]).unwrap();
            }
            let equal = session.construct(Operator::Equal, &[value, zero]).unwrap();
            session.assert(equal, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            assert_eq!(round_trip(&printed(&snapshot)), 1);
        })
        .unwrap()
        .join()
        .unwrap();
}
