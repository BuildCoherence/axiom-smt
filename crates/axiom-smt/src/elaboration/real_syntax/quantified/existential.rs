use std::rc::Rc;

use super::{numeral, sort_name, spelling, Node, Op, Ty, NODE_BUDGET};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::lowering::pipe;
use crate::elaboration::real_syntax::script::{ArithmeticScript, ScriptAnswer, ScriptModel};
use crate::elaboration::real_syntax::{
    prepare_quantified, PreparedRealSyntaxGraph, RealSyntaxLogic, RealSyntaxOutcome,
};
use crate::reader::{ReadOutcome, SExprKind, SExprReader, Syntax};

pub(crate) fn check(source: &str, logic: &str, control: Rc<CheckControl>) -> Option<ScriptModel> {
    let dialect = dialect(logic)?;
    let parsed = pipe::read_integer(&mut source.as_bytes(), &control, dialect).ok()?;
    let env = parsed.environment();
    if env
        .symbols
        .iter()
        .any(|symbol| !symbol.arg_sorts.is_empty())
    {
        return None;
    }
    let graphs = parsed
        .forms()
        .iter()
        .map(|form| {
            let syntax = Syntax::from_tree(form);
            match prepare_quantified(syntax.root(), env, &control, NODE_BUDGET) {
                RealSyntaxOutcome::Prepared(graph) => Some(graph),
                _ => None,
            }
        })
        .collect::<Option<Vec<_>>>()?;
    let names = env
        .symbols
        .iter()
        .map(|symbol| symbol.name.to_string())
        .collect::<Vec<_>>();
    let mut candidate = Render::new(&control);
    let assertions = candidate.assertions(&graphs)?;
    if candidate.witnesses.is_empty() {
        return None;
    }
    let mut ground = format!("(set-logic {logic})\n");
    for (id, symbol) in env.symbols.iter().enumerate() {
        ground.push_str(&format!(
            "(declare-const v{id} {})\n",
            sort_name(symbol.result_sort).ok()?
        ));
    }
    for (id, sort) in candidate.witnesses.iter().enumerate() {
        ground.push_str(&format!(
            "(declare-const k{id} {})\n",
            sort_name(*sort).ok()?
        ));
    }
    ground.push_str(&assertions);
    let mut script = ArithmeticScript::new(ground_logic(dialect))?;
    let mut reader = SExprReader::new("existential-ground.smt2");
    reader.feed(ground.as_bytes()).ok()?;
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().ok()? {
        if let SExprKind::List(children) = &form.kind {
            if matches!(children.first().map(|node| &node.kind), Some(SExprKind::Atom(token)) if token.text == "set-logic")
            {
                continue;
            }
        }
        let syntax = Syntax::from_tree(&form);
        script.command(syntax.root());
    }
    let (answer, model) = script.check_model(Rc::clone(&control));
    if answer != ScriptAnswer::Sat {
        return None;
    }
    let model = model?;
    if !super::checker::existential::judge(source, dialect, &model, &control) {
        return None;
    }
    model.renamed_constants(&names)
}

fn dialect(logic: &str) -> Option<RealSyntaxLogic> {
    Some(match logic {
        "QF_LIA" => RealSyntaxLogic::QfLia,
        "QF_LRA" => RealSyntaxLogic::QfLra,
        "QF_NIA" => RealSyntaxLogic::QfNia,
        "QF_NRA" => RealSyntaxLogic::QfNra,
        "QF_UFLIA" => RealSyntaxLogic::QfUflia,
        "QF_UFLRA" => RealSyntaxLogic::QfUflra,
        "QF_UFIDL" => RealSyntaxLogic::QfUfidl,
        _ => return None,
    })
}

pub(super) fn ground_logic(logic: RealSyntaxLogic) -> &'static str {
    match logic {
        RealSyntaxLogic::QfNia => "QF_NIA",
        RealSyntaxLogic::QfNra => "QF_NRA",
        other if other.is_integer() => "QF_LIA",
        _ => "QF_LRA",
    }
}

struct Render<'a> {
    control: &'a CheckControl,
    witnesses: Vec<Ty>,
    bodies: Vec<String>,
    work: usize,
}

impl<'a> Render<'a> {
    fn new(control: &'a CheckControl) -> Self {
        Self {
            control,
            witnesses: Vec::new(),
            bodies: Vec::new(),
            work: 0,
        }
    }

    fn assertions(&mut self, graphs: &[PreparedRealSyntaxGraph]) -> Option<String> {
        let mut source = String::new();
        for graph in graphs {
            let root = self.term(graph, graph.root, &[], &[], Some(true), 0)?;
            source.push_str(&format!("(assert {root})\n"));
        }
        Some(source)
    }

    #[allow(clippy::too_many_arguments)]
    fn term(
        &mut self,
        graph: &PreparedRealSyntaxGraph,
        id: usize,
        bound: &[String],
        arguments: &[String],
        polarity: Option<bool>,
        depth: usize,
    ) -> Option<String> {
        self.control.poll().ok()?;
        self.work += 1;
        if self.work > NODE_BUDGET || depth > super::MAX_DEPTH {
            return None;
        }
        let text = match graph.nodes.get(id)? {
            Node::Literal { value, .. } => numeral(&value.to_rug(), true),
            Node::IntegerLiteral { value, .. } => {
                numeral(&rug::Rational::from(value.to_rug()), false)
            }
            Node::Argument { index, .. } => arguments.get(*index)?.clone(),
            Node::Bound { index, .. } => bound.get(bound.len().checked_sub(index + 1)?)?.clone(),
            Node::Annotated { children, .. } => self.term(
                graph,
                *children.first()?,
                bound,
                arguments,
                polarity,
                depth + 1,
            )?,
            Node::Quantifier {
                universal,
                binders,
                children,
            } => {
                let positive = polarity?;
                if *universal == positive {
                    return None;
                }
                let mut scope = bound.to_vec();
                for (_, sort) in binders {
                    sort_name(*sort).ok()?;
                    let id = self.witnesses.len();
                    self.witnesses.push(*sort);
                    scope.push(format!("k{id}"));
                }
                let body = self.term(
                    graph,
                    *children.first()?,
                    &scope,
                    arguments,
                    polarity,
                    depth + 1,
                )?;
                self.bodies.push(if positive {
                    body.clone()
                } else {
                    format!("(not {body})")
                });
                body
            }
            Node::Application {
                operator, children, ..
            } => {
                if let Op::DefinedFunction(id) = operator {
                    let args = children
                        .iter()
                        .map(|&child| self.term(graph, child, bound, arguments, None, depth + 1))
                        .collect::<Option<Vec<_>>>()?;
                    let definition = graph.definitions.get(*id)?;
                    return self.term(graph, definition.body, &[], &args, polarity, depth + 1);
                }
                if let Op::Symbol(id) = operator {
                    if !children.is_empty() {
                        return None;
                    }
                    return Some(format!("v{id}"));
                }
                if matches!(operator, Op::True | Op::False) {
                    return Some((operator == &Op::True).to_string());
                }
                let head = match operator {
                    Op::Not => "not",
                    Op::And => "and",
                    Op::Or => "or",
                    Op::Implies => "=>",
                    Op::Xor => "xor",
                    Op::Equal => "=",
                    Op::Distinct => "distinct",
                    Op::Ite => "ite",
                    other => spelling(*other).ok()?,
                };
                let args = children
                    .iter()
                    .enumerate()
                    .map(|(index, &child)| {
                        let child_polarity = match operator {
                            Op::Not => polarity.map(|p| !p),
                            Op::And | Op::Or => polarity,
                            Op::Implies if index + 1 != children.len() => polarity.map(|p| !p),
                            Op::Implies => polarity,
                            Op::Ite if index != 0 => polarity,
                            _ => None,
                        };
                        self.term(graph, child, bound, arguments, child_polarity, depth + 1)
                    })
                    .collect::<Option<Vec<_>>>()?;
                format!("({head} {})", args.join(" "))
            }
            Node::IndexedApplication { .. } => return None,
        };
        self.work = self.work.checked_add(text.len())?;
        (self.work <= NODE_BUDGET).then_some(text)
    }
}
