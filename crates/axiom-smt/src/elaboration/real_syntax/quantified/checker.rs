use std::collections::HashMap;
use std::rc::Rc;

use rug::Rational;

use super::{Meaning, Transport};
use crate::certify::quantified::{
    ClaimNode, GroundQuery, InstanceBudget, QuantifiedChecker, QuantifiedStep, StreamOutcome,
};
use crate::certify::{CheckBinding, UnsatEvidenceLevel};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::lowering::pipe;
use crate::elaboration::real_syntax::script::{ArithmeticScript, ScriptAnswer, ScriptModel};
use crate::elaboration::real_syntax::{
    prepare_quantified, PreparedRealSyntaxGraph, PreparedRealSyntaxNode as Node, RealSyntaxLogic,
    RealSyntaxOperator as Op, RealSyntaxOutcome, RealSyntaxSort as Ty,
};
use crate::query::quantified::OriginalQueryView;
use crate::query::QuerySnapshot;
use crate::reader::{NodeKind, ReadOutcome, SExprReader, Syntax};
use crate::term::quantified::{OriginalFormulaRef, OriginalKind, OriginalNodeId};
use crate::term::{Declaration, Operator, Term};

mod adapter;
pub(crate) mod elimination;
pub(super) mod existential;
pub(super) mod frobenius;
pub(crate) mod sat;
mod source;

pub(super) const NODE_BUDGET: usize = 1_000_000;
const _: () = assert!(NODE_BUDGET as u64 <= InstanceBudget::DEFAULT_NODES);
const MAX_DEPTH: usize = 512;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Expression {
    Number(Rational, Ty),
    Variable(String, Ty),
    Bound(usize, Ty),
    Application(Op, Ty, Vec<Expression>),
    Function(usize, Ty, Vec<Expression>),
    Quantifier(bool, Ty, Box<Expression>),
}

impl Expression {
    fn bind_functions(&self, declarations: &HashMap<usize, usize>) -> Result<Self, String> {
        Ok(match self {
            Self::Number(..) | Self::Variable(..) | Self::Bound(..) => self.clone(),
            Self::Application(op, sort, arguments) => Self::Application(
                *op,
                *sort,
                arguments
                    .iter()
                    .map(|arg| arg.bind_functions(declarations))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Function(id, sort, arguments) => Self::Function(
                *declarations.get(id).ok_or("unbound source function")?,
                *sort,
                arguments
                    .iter()
                    .map(|arg| arg.bind_functions(declarations))
                    .collect::<Result<_, _>>()?,
            ),
            Self::Quantifier(universal, sort, body) => Self::Quantifier(
                *universal,
                *sort,
                Box::new(body.bind_functions(declarations)?),
            ),
        })
    }

    fn sort(&self) -> Ty {
        match self {
            Self::Number(_, ty)
            | Self::Variable(_, ty)
            | Self::Bound(_, ty)
            | Self::Application(_, ty, _)
            | Self::Function(_, ty, _) => *ty,
            Self::Quantifier(..) => Ty::Boolean,
        }
    }

    fn shifted(
        &self,
        amount: usize,
        cutoff: usize,
        control: &CheckControl,
        remaining: &mut usize,
        depth: usize,
    ) -> Result<Self, String> {
        tick(control, depth)?;
        let words = match self {
            Self::Number(value, _) => (value.numer().significant_bits() as usize
                + value.denom().significant_bits() as usize)
                .div_ceil(usize::BITS as usize)
                .max(1),
            Self::Variable(name, _) => name.len().div_ceil(std::mem::size_of::<usize>()).max(1),
            _ => 0,
        };
        let cost = words.checked_add(1).ok_or("source copy size")?;
        *remaining = remaining
            .checked_sub(cost)
            .ok_or("source expansion budget")?;
        control.account_work(cost);
        tick(control, depth)?;
        Ok(match self {
            Self::Bound(index, ty) if *index >= cutoff => Self::Bound(
                index.checked_add(amount).ok_or("bound index overflow")?,
                *ty,
            ),
            Self::Application(_, ty, args) | Self::Function(_, ty, args) => {
                let mut copied = Vec::new();
                copied
                    .try_reserve(args.len())
                    .map_err(|_| "source copy allocation")?;
                for arg in args {
                    copied.push(arg.shifted(amount, cutoff, control, remaining, depth + 1)?);
                }
                match self {
                    Self::Application(op, ..) => Self::Application(*op, *ty, copied),
                    Self::Function(id, ..) => Self::Function(*id, *ty, copied),
                    _ => unreachable!(),
                }
            }
            Self::Quantifier(universal, ty, body) => Self::Quantifier(
                *universal,
                *ty,
                Box::new(body.shifted(
                    amount,
                    cutoff.checked_add(1).ok_or("bound cutoff overflow")?,
                    control,
                    remaining,
                    depth + 1,
                )?),
            ),
            other => other.clone(),
        })
    }

    fn print(&self) -> Result<String, String> {
        Ok(match self {
            Self::Number(value, ty) => numeral(value, *ty)?,
            Self::Variable(name, _) => name.clone(),
            Self::Application(op, _, args) => {
                let head = spelling(*op)?;
                if args.is_empty() {
                    head.into()
                } else {
                    let args = args
                        .iter()
                        .map(Self::print)
                        .collect::<Result<Vec<_>, _>>()?;
                    format!("({head} {})", args.join(" "))
                }
            }
            Self::Function(..) => return Err("unpurified ground function".into()),
            Self::Bound(..) | Self::Quantifier(..) => return Err("open ground expression".into()),
        })
    }

    fn spelled(&self) -> Result<Self, String> {
        Ok(match self {
            Self::Number(value, ty) => {
                number(value.clone(), *ty)?;
                let magnitude = Rational::from(value.numer().clone().abs());
                let mut result = Self::Number(magnitude, *ty);
                if *value.denom() != 1 {
                    result = application(
                        Op::Div,
                        *ty,
                        vec![
                            result,
                            Self::Number(Rational::from(value.denom().clone()), *ty),
                        ],
                    )?;
                }
                if value < &0 {
                    result = application(Op::Sub, *ty, vec![result])?;
                }
                result
            }
            Self::Application(op, ty, args) => Self::Application(
                *op,
                *ty,
                args.iter().map(Self::spelled).collect::<Result<_, _>>()?,
            ),
            Self::Variable(..) => self.clone(),
            Self::Function(..) => return Err("unpurified ground function".into()),
            Self::Bound(..) | Self::Quantifier(..) => return Err("open ground spelling".into()),
        })
    }
}

pub(crate) struct CompositeReceipt {
    binding: CheckBinding,
    source: String,
}

impl CompositeReceipt {
    pub(crate) fn refutes(&self, snapshot: &QuerySnapshot) -> bool {
        snapshot.original_view().is_ok()
            && CheckBinding::for_snapshot(snapshot)
                .is_ok_and(|binding| self.binding.same_check(&binding))
            && !self.source.is_empty()
    }
}

fn tick(control: &CheckControl, depth: usize) -> Result<(), String> {
    control.poll().map_err(|error| format!("{error:?}"))?;
    if depth > MAX_DEPTH {
        return Err("arithmetic checker depth".into());
    }
    Ok(())
}

fn numeric(ty: Ty) -> bool {
    matches!(ty, Ty::Integer | Ty::Real)
}

fn number(value: Rational, ty: Ty) -> Result<Expression, String> {
    if !numeric(ty) || (ty == Ty::Integer && *value.denom() != 1) {
        return Err("ill-sorted arithmetic numeral".into());
    }
    Ok(Expression::Number(value, ty))
}

fn application(op: Op, ty: Ty, args: Vec<Expression>) -> Result<Expression, String> {
    let same = |wanted| args.iter().all(|arg| arg.sort() == wanted);
    let homogeneous = args.first().is_some_and(|first| same(first.sort()));
    let valid = match op {
        Op::True | Op::False => args.is_empty() && ty == Ty::Boolean,
        Op::Not => args.len() == 1 && ty == Ty::Boolean && same(Ty::Boolean),
        Op::And | Op::Or => ty == Ty::Boolean && same(Ty::Boolean),
        Op::Xor | Op::Implies => args.len() >= 2 && ty == Ty::Boolean && same(Ty::Boolean),
        Op::Equal | Op::Distinct => args.len() >= 2 && ty == Ty::Boolean && homogeneous,
        Op::Ite => {
            args.len() == 3
                && args[0].sort() == Ty::Boolean
                && args[1].sort() == ty
                && args[2].sort() == ty
        }
        Op::Add | Op::Mul => args.len() >= 2 && numeric(ty) && same(ty),
        Op::Sub => !args.is_empty() && numeric(ty) && same(ty),
        Op::Abs => args.len() == 1 && numeric(ty) && same(ty),
        Op::Div => args.len() == 2 && ty == Ty::Real && same(Ty::Real),
        Op::Lt | Op::Leq | Op::Gt | Op::Geq => {
            args.len() >= 2 && ty == Ty::Boolean && homogeneous && numeric(args[0].sort())
        }
        Op::IntegerDiv | Op::Mod | Op::Divisible | Op::Symbol(_) | Op::DefinedFunction(_) => false,
    };
    if !valid {
        return Err("arithmetic operator signature".into());
    }
    Ok(Expression::Application(op, ty, args))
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
        Node::Literal { value, .. } => number(value.to_rug(), Ty::Real),
        Node::IntegerLiteral { value, .. } => number(Rational::from(value.to_rug()), Ty::Integer),
        Node::Bound { index, sort } => Ok(Expression::Bound(*index, *sort)),
        Node::Argument { index, sort } => {
            let parameter = parameters.get(*index).ok_or("open arithmetic definition")?;
            if parameter.sort() != *sort {
                return Err("arithmetic definition parameter sort".into());
            }
            parameter.shifted(
                binder_depth,
                0,
                control,
                &mut NODE_BUDGET.clone(),
                depth + 1,
            )
        }
        Node::Quantifier {
            universal,
            binders,
            children,
        } => {
            let [body] = children.as_slice() else {
                return Err("arithmetic quantifier body".into());
            };
            let mut body = prepared(
                graph,
                *body,
                parameters,
                binder_depth + binders.len(),
                names,
                control,
                depth + 1,
            )?;
            if body.sort() != Ty::Boolean {
                return Err("arithmetic quantifier result".into());
            }
            for (_, ty) in binders.iter().rev() {
                body = Expression::Quantifier(*universal, *ty, Box::new(body));
            }
            Ok(body)
        }
        Node::Annotated { children, sort, .. } => {
            let [child] = children.as_slice() else {
                return Err("arithmetic annotation body".into());
            };
            let result = prepared(
                graph,
                *child,
                parameters,
                binder_depth,
                names,
                control,
                depth + 1,
            )?;
            if result.sort() != *sort {
                return Err("arithmetic annotation sort".into());
            }
            Ok(result)
        }
        Node::IndexedApplication { .. } => Err("indexed arithmetic expression".into()),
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
                Op::Symbol(index) => Ok(Expression::Function(index, *sort, args)),
                Op::DefinedFunction(index) => {
                    let definition = graph
                        .definitions
                        .get(index)
                        .ok_or("missing arithmetic definition")?;
                    if definition.params.len() != args.len() || definition.result_sort != *sort {
                        return Err("arithmetic definition signature".into());
                    }
                    let result =
                        prepared(graph, definition.body, &args, 0, names, control, depth + 1)?;
                    if result.sort() != *sort {
                        return Err("arithmetic definition result".into());
                    }
                    Ok(result)
                }
                op => elimination::application(op, *sort, args),
            }
        }
    }
}

fn core(op: Operator) -> Result<Op, String> {
    Ok(match op {
        Operator::BoolConst(true) => Op::True,
        Operator::BoolConst(false) => Op::False,
        Operator::Equal => Op::Equal,
        Operator::Distinct => Op::Distinct,
        Operator::Not => Op::Not,
        Operator::And => Op::And,
        Operator::Or => Op::Or,
        Operator::Implies => Op::Implies,
        Operator::Xor => Op::Xor,
        Operator::Ite => Op::Ite,
        Operator::Apply(_) | Operator::BitVector(_) => {
            return Err("unsupported arithmetic core operator".into())
        }
    })
}

fn interpreted(
    transport: &Transport,
    declaration: Declaration,
    ty: Ty,
    args: Vec<Expression>,
) -> Result<Expression, String> {
    match transport
        .meanings
        .get(&declaration)
        .ok_or("unregistered arithmetic declaration")?
    {
        Meaning::Number(value, declared) => {
            if *declared != ty || !args.is_empty() {
                return Err("arithmetic numeral signature".into());
            }
            number(value.clone(), ty)
        }
        Meaning::Variable(symbol, declared) => {
            let source = transport
                .parsed
                .environment()
                .symbols
                .get(*symbol)
                .ok_or("unknown arithmetic source symbol")?;
            if *declared != ty
                || source.result_sort != ty
                || !source.arg_sorts.is_empty()
                || !args.is_empty()
            {
                return Err("arithmetic variable signature".into());
            }
            Ok(Expression::Variable(format!("s{symbol}"), ty))
        }
        Meaning::Function(symbol, signature, result) => {
            let source = transport
                .parsed
                .environment()
                .symbols
                .get(*symbol)
                .ok_or("unknown UF source declaration")?;
            if *result != ty
                || source.result_sort != ty
                || source.arg_sorts != *signature
                || signature.len() != args.len()
                || signature.contains(&Ty::Boolean)
                || !signature
                    .iter()
                    .zip(&args)
                    .all(|(&sort, arg)| sort == arg.sort())
            {
                return Err("UF transport signature".into());
            }
            Ok(Expression::Function(declaration.index(), ty, args))
        }
        Meaning::Operation(op, signature, result) => {
            if *result != ty
                || signature.len() != args.len()
                || !signature
                    .iter()
                    .zip(&args)
                    .all(|(sort, arg)| *sort == arg.sort())
            {
                return Err("arithmetic transport signature".into());
            }
            if transport.parsed.environment().logic == RealSyntaxLogic::QfNia {
                elimination::application(*op, ty, args)
            } else {
                application(*op, ty, args)
            }
        }
    }
}

fn original(
    transport: &Transport,
    view: &OriginalQueryView<'_>,
    id: OriginalNodeId,
    control: &CheckControl,
    depth: usize,
) -> Result<Expression, String> {
    tick(control, depth)?;
    let node = view.node(id).map_err(|error| format!("{error:?}"))?;
    let ty = transport.ty(node.sort)?;
    match node.kind {
        OriginalKind::Bound(index) => Ok(Expression::Bound(index as usize, ty)),
        OriginalKind::Forall | OriginalKind::Exists => {
            let [body] = node.arguments else {
                return Err("transport quantifier body".into());
            };
            let mut body = original(transport, view, *body, control, depth + 1)?;
            if ty != Ty::Boolean || body.sort() != Ty::Boolean {
                return Err("transport quantifier sort".into());
            }
            for &sort in node.binders.iter().rev() {
                body = Expression::Quantifier(
                    matches!(node.kind, OriginalKind::Forall),
                    transport.ty(sort)?,
                    Box::new(body),
                );
            }
            Ok(body)
        }
        OriginalKind::Ground(operator) => {
            let args = node
                .arguments
                .iter()
                .map(|&arg| original(transport, view, arg, control, depth + 1))
                .collect::<Result<Vec<_>, _>>()?;
            match operator {
                Operator::Apply(declaration) => interpreted(transport, declaration, ty, args),
                operator => application(core(operator)?, ty, args),
            }
        }
    }
}

fn transport_term(
    transport: &Transport,
    term: Term,
    control: &CheckControl,
    depth: usize,
) -> Result<Expression, String> {
    tick(control, depth)?;
    let node = transport
        .snapshot
        .term(term)
        .ok_or("missing transport term")?;
    let ty = transport.ty(node.sort)?;
    let args = node
        .arguments
        .iter()
        .map(|&arg| transport_term(transport, arg, control, depth + 1))
        .collect::<Result<Vec<_>, _>>()?;
    match node.operator {
        Operator::Apply(declaration) => interpreted(transport, declaration, ty, args),
        operator => application(core(operator)?, ty, args),
    }
}

fn closed_claim_sort(
    transport: &Transport,
    claim: &ClaimNode,
    control: &CheckControl,
    depth: usize,
) -> Result<Ty, String> {
    tick(control, depth)?;
    match claim {
        ClaimNode::Ground {
            operator,
            sort,
            arguments,
        } => {
            let ty = transport.ty(*sort)?;
            let arguments = arguments
                .iter()
                .map(|argument| {
                    closed_claim_sort(transport, argument, control, depth + 1)
                        .map(|ty| Expression::Variable(String::new(), ty))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let expression = match operator {
                Operator::Apply(declaration) => {
                    interpreted(transport, *declaration, ty, arguments)?
                }
                operator => application(core(*operator)?, ty, arguments)?,
            };
            Ok(expression.sort())
        }
        ClaimNode::Fresh {
            sort, arguments, ..
        } => {
            for argument in arguments {
                closed_claim_sort(transport, argument, control, depth + 1)?;
            }
            transport.ty(*sort)
        }
        ClaimNode::Bound { .. } | ClaimNode::Forall { .. } | ClaimNode::Exists { .. } => {
            Err("unsupported arithmetic substitution term".into())
        }
    }
}

fn bind_vectors(
    transport: &Transport,
    step: &QuantifiedStep,
    control: &CheckControl,
) -> Result<(), String> {
    let vector = match step {
        QuantifiedStep::UniversalInstance(claim) => &claim.vector,
        QuantifiedStep::PatternInstance(claim) => &claim.instance.vector,
        QuantifiedStep::InstanceLemma(claim) | QuantifiedStep::SkolemLemma(claim) => &claim.vector,
        QuantifiedStep::SkolemWitness(_)
        | QuantifiedStep::Contradiction { .. }
        | QuantifiedStep::Original(_)
        | QuantifiedStep::Assumption(_)
        | QuantifiedStep::Later { .. } => return Ok(()),
    };
    for entry in vector {
        closed_claim_sort(transport, entry, control, 0)?;
    }
    Ok(())
}

fn bind_originals(transport: &Transport, control: &CheckControl) -> Result<(), String> {
    let mut functions = HashMap::new();
    for (&declaration, meaning) in &transport.meanings {
        if let Meaning::Function(source, _, _) = meaning {
            if functions.insert(*source, declaration.index()).is_some() {
                return Err("source function identity collision".into());
            }
        }
    }
    let view = transport
        .snapshot
        .original_view()
        .map_err(|error| format!("{error:?}"))?;
    if view.assertions().len() != transport.graphs.len()
        || transport.parsed.forms().len() != transport.graphs.len()
        || view.assumptions().len() != 0
    {
        return Err("arithmetic original root count".into());
    }
    for ((root, graph), form) in view
        .assertions()
        .zip(&transport.graphs)
        .zip(transport.parsed.forms())
    {
        let expected = prepared(
            graph,
            graph.root,
            &[],
            0,
            &|index| Ok(format!("s{index}")),
            control,
            0,
        )?
        .bind_functions(&functions)?;
        let source = source::read(
            form,
            transport.parsed.environment(),
            &|index| Ok(format!("s{index}")),
            control,
        )?
        .bind_functions(&functions)?;
        if expected != source {
            return Err("arithmetic original source mismatch".into());
        }
        let actual = match root.root {
            OriginalFormulaRef::Syntax(id) => original(transport, &view, id, control, 0)?,
            OriginalFormulaRef::Ground(term) => transport_term(transport, term, control, 0)?,
        };
        if expected != actual {
            return Err("arithmetic original transport mismatch".into());
        }
    }
    Ok(())
}

#[derive(Default)]
struct GroundNames {
    terms: HashMap<Term, (String, Ty)>,
    declarations: HashMap<String, Ty>,
}

impl GroundNames {
    fn variable(&mut self, term: Term, ty: Ty) -> Result<Expression, String> {
        if let Some((name, sort)) = self.terms.get(&term) {
            if *sort != ty {
                return Err("ground term sort collision".into());
            }
            return Ok(Expression::Variable(name.clone(), ty));
        }
        let name = format!("g{}", self.terms.len());
        if self.declarations.insert(name.clone(), ty).is_some() {
            return Err("ground name collision".into());
        }
        self.terms.insert(term, (name.clone(), ty));
        Ok(Expression::Variable(name, ty))
    }
}

fn ground_term(
    transport: &Transport,
    query: &GroundQuery,
    term: Term,
    declarations: &mut GroundNames,
    control: &CheckControl,
    depth: usize,
) -> Result<Expression, String> {
    tick(control, depth)?;
    let node = query
        .snapshot()
        .term(term)
        .ok_or("missing checked ground term")?;
    let source_sort = query
        .original_sort(node.sort)
        .ok_or("unmapped checked ground sort")?;
    let ty = transport.ty(source_sort)?;
    let args = node
        .arguments
        .iter()
        .map(|&arg| ground_term(transport, query, arg, declarations, control, depth + 1))
        .collect::<Result<Vec<_>, _>>()?;
    let Operator::Apply(mapped) = node.operator else {
        return application(core(node.operator)?, ty, args);
    };
    if let Some(declaration) = query.original_declaration(mapped) {
        let result = interpreted(transport, declaration, ty, args)?;
        if matches!(result, Expression::Variable(..)) {
            return declarations.variable(term, ty);
        }
        return Ok(result);
    }
    let declaration = query
        .snapshot()
        .declaration(mapped)
        .ok_or("missing checked ground declaration")?;
    if !declaration.arguments.is_empty() || !args.is_empty() {
        return Err("nonconstant arithmetic witness".into());
    }
    declarations.variable(term, ty)
}

fn spelling(op: Op) -> Result<&'static str, String> {
    Ok(match op {
        Op::True => "true",
        Op::False => "false",
        Op::Not => "not",
        Op::And => "and",
        Op::Or => "or",
        Op::Xor => "xor",
        Op::Implies => "=>",
        Op::Equal => "=",
        Op::Distinct => "distinct",
        Op::Ite => "ite",
        Op::Add => "+",
        Op::Sub => "-",
        Op::Mul => "*",
        Op::Div => "/",
        Op::IntegerDiv => "div",
        Op::Mod => "mod",
        Op::Abs => "abs",
        Op::Lt => "<",
        Op::Leq => "<=",
        Op::Gt => ">",
        Op::Geq => ">=",
        Op::Divisible | Op::Symbol(_) | Op::DefinedFunction(_) => {
            return Err("unsupported arithmetic printer operator".into())
        }
    })
}

fn numeral(value: &Rational, ty: Ty) -> Result<String, String> {
    number(value.clone(), ty)?;
    let numerator = value.numer().clone().abs();
    let positive = if ty == Ty::Real {
        if *value.denom() == 1 {
            format!("{numerator}.0")
        } else {
            format!("(/ {numerator}.0 {}.0)", value.denom())
        }
    } else {
        numerator.to_string()
    };
    Ok(if value < &0 {
        format!("(- {positive})")
    } else {
        positive
    })
}

fn sort_name(ty: Ty) -> Result<&'static str, String> {
    match ty {
        Ty::Integer => Ok("Int"),
        Ty::Real => Ok("Real"),
        Ty::Boolean => Ok("Bool"),
        _ => Err("unsupported arithmetic ground sort".into()),
    }
}

fn bind_ground(
    source: &str,
    integer: bool,
    expected: &[Expression],
    control: &CheckControl,
) -> Result<(), String> {
    let logic = if integer {
        RealSyntaxLogic::QfNia
    } else {
        RealSyntaxLogic::QfNra
    };
    let parsed = pipe::read_integer(&mut source.as_bytes(), control, logic)
        .map_err(|error| format!("ground binding reader: {error:?}"))?;
    if parsed.forms().len() != expected.len() {
        return Err("ground binding root count".into());
    }
    for (form, expected) in parsed.forms().iter().zip(expected) {
        let actual = source::read_elimination(
            form,
            parsed.environment(),
            &|index| {
                parsed
                    .environment()
                    .symbols
                    .get(index)
                    .map(|symbol| symbol.name.to_string())
                    .ok_or_else(|| "ground binding symbol".into())
            },
            control,
        )?;
        if actual != expected.spelled()? {
            return Err("ground binding expression mismatch".into());
        }
    }
    Ok(())
}

fn checked_query<'s>(
    transport: &'s Transport,
    steps: Vec<QuantifiedStep>,
    control: &CheckControl,
) -> Result<(QuantifiedChecker<'s>, GroundQuery), String> {
    bind_originals(transport, control)?;
    let mut checker = QuantifiedChecker::new(&transport.snapshot);
    let budget = InstanceBudget {
        nodes: NODE_BUDGET as u64,
    };
    let mut facts = Vec::new();
    for step in steps {
        bind_vectors(transport, &step, control)?;
        facts.extend(
            checker
                .step(step, &budget, control)
                .map_err(|error| format!("{error:?}"))?,
        );
    }
    let query = checker
        .ground_query(&facts, &budget, control)
        .map_err(|error| format!("{error:?}"))?;
    Ok((checker, query))
}

pub(super) struct Candidate {
    pub(super) source: String,
    names: HashMap<String, String>,
    terms: HashMap<super::Formula, String>,
    refinement: Option<Box<adapter::Refinement>>,
}

impl Candidate {
    pub(super) fn requires_refinement(&self) -> bool {
        self.refinement.is_some()
    }

    pub(super) fn refine(
        &mut self,
        model: &ScriptModel,
        control: &CheckControl,
    ) -> Result<bool, String> {
        let Some(refinement) = &mut self.refinement else {
            return Ok(false);
        };
        if !refinement.extend(model, control)? {
            return Ok(false);
        }
        self.source = refinement.prepare(control)?.source;
        Ok(true)
    }

    pub(super) fn terms(&self) -> impl Iterator<Item = &super::Formula> {
        self.terms.keys()
    }

    pub(super) fn value<'a>(&self, name: &str, model: &'a ScriptModel) -> Option<&'a str> {
        let name = name
            .strip_prefix('v')
            .map(|id| format!("s{id}"))
            .unwrap_or_else(|| name.into());
        self.names.get(&name).and_then(|name| model.value(name))
    }

    pub(super) fn term_value<'a>(
        &self,
        term: &super::Formula,
        model: &'a ScriptModel,
    ) -> Option<&'a str> {
        self.terms.get(term).and_then(|name| model.value(name))
    }
}

pub(super) fn candidate(
    transport: &Transport,
    roots: &[super::Formula],
    probes: &[super::Formula],
    control: &CheckControl,
) -> Result<Candidate, String> {
    fn expression(
        transport: &Transport,
        formula: &super::Formula,
        terms: &mut HashMap<super::Formula, Expression>,
        control: &CheckControl,
        depth: usize,
    ) -> Result<Expression, String> {
        use super::Formula;
        tick(control, depth)?;
        if let Some(value) = terms.get(formula) {
            return Ok(value.clone());
        }
        let value = match formula {
            Formula::Ground {
                operator,
                sort,
                arguments,
            } => {
                let ty = transport.ty(*sort)?;
                let args = arguments
                    .iter()
                    .map(|arg| expression(transport, arg, terms, control, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                match operator {
                    Operator::Apply(declaration) => interpreted(transport, *declaration, ty, args)?,
                    operator => application(core(*operator)?, ty, args)?,
                }
            }
            Formula::Witness { symbol, sort } => {
                Expression::Variable(format!("k{symbol}"), transport.ty(*sort)?)
            }
            Formula::Atom(atom) => Expression::Variable(format!("q{}", atom.0), Ty::Boolean),
            Formula::Bound { .. } | Formula::Forall { .. } => {
                return Err("open candidate term".into())
            }
        };
        terms.insert(formula.clone(), value.clone());
        Ok(value)
    }
    let mut terms = HashMap::new();
    let roots = roots
        .iter()
        .map(|root| expression(transport, root, &mut terms, control, 0))
        .collect::<Result<Vec<_>, _>>()?;
    let probes = probes
        .iter()
        .map(|term| expression(transport, term, &mut terms, control, 0))
        .collect::<Result<Vec<_>, _>>()?;
    let (prepared, refinement) = adapter::prepare_refining(
        &roots,
        &probes,
        transport.parsed.environment().logic.is_integer(),
        control,
    )?;
    let names = prepared
        .values
        .iter()
        .filter_map(|(expression, name)| match expression {
            Expression::Variable(source, _) => Some((source.clone(), name.clone())),
            _ => None,
        })
        .collect();
    let terms = terms
        .into_iter()
        .filter_map(|(term, expression)| {
            prepared
                .values
                .get(&expression)
                .map(|name| (term, name.clone()))
        })
        .collect();
    Ok(Candidate {
        source: prepared.source,
        names,
        terms,
        refinement: refinement.map(Box::new),
    })
}

#[cfg(test)]
fn prepare_uf(
    transport: &Transport,
    steps: Vec<QuantifiedStep>,
    control: &CheckControl,
) -> Result<String, String> {
    let (checker, query) = checked_query(transport, steps, control)?;
    let mut declarations = GroundNames::default();
    let roots = query
        .snapshot()
        .assertions()
        .iter()
        .map(|assertion| {
            ground_term(
                transport,
                &query,
                assertion.term,
                &mut declarations,
                control,
                0,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (prepared, _) = adapter::prepare_refining(
        &roots,
        &[],
        transport.parsed.environment().logic.is_integer(),
        control,
    )?;
    prepared.bind(control)?;
    let source = prepared.source;
    if matches!(
        checker.finish(),
        StreamOutcome::Rejected | StreamOutcome::Stale
    ) {
        return Err("retired arithmetic certificate stream".into());
    }
    Ok(source)
}

pub(crate) fn check(
    transport: &Transport,
    steps: Vec<QuantifiedStep>,
    control: Rc<CheckControl>,
) -> Result<Option<CompositeReceipt>, String> {
    let (checker, query) = checked_query(transport, steps, &control)?;
    let mut declarations = GroundNames::default();
    let roots = query
        .snapshot()
        .assertions()
        .iter()
        .map(|assertion| {
            ground_term(
                transport,
                &query,
                assertion.term,
                &mut declarations,
                &control,
                0,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let integer = transport.parsed.environment().logic.is_integer();
    let mut refinement = None;
    let mut source = if transport.parsed.environment().logic.has_uf() {
        let (prepared, pending) = adapter::prepare_refining(&roots, &[], integer, &control)?;
        refinement = pending;
        #[cfg(test)]
        let prepared = faults::plant(prepared, integer, &control);
        prepared.bind(&control)?;
        prepared.source
    } else {
        if declarations
            .declarations
            .values()
            .any(|&ty| ty == if integer { Ty::Real } else { Ty::Integer })
        {
            return Err("mixed arithmetic ground route".into());
        }
        let logic = super::existential::ground_logic(transport.parsed.environment().logic);
        let mut source = format!("(set-logic {logic})\n");
        let mut declarations: Vec<_> = declarations.declarations.into_iter().collect();
        declarations.sort_by(|left, right| left.0.cmp(&right.0));
        for (name, ty) in declarations {
            source.push_str(&format!("(declare-const {name} {})\n", sort_name(ty)?));
        }
        for root in &roots {
            source.push_str(&format!("(assert {})\n", root.print()?));
        }
        source.push_str("(check-sat)\n");
        bind_ground(&source, integer, &roots, &control)?;
        source
    };
    let (answer, level) = loop {
        let (answer, model, level) = decide_ground(&source, integer, Rc::clone(&control))?;
        #[cfg(test)]
        let level = faults::evidence(level);
        if answer == ScriptAnswer::Sat {
            if let (Some(refinement), Some(model)) = (&mut refinement, &model) {
                if refinement.extend(model, &control)? {
                    let prepared = refinement.prepare(&control)?;
                    #[cfg(test)]
                    let prepared = faults::plant(prepared, integer, &control);
                    prepared.bind(&control)?;
                    source = prepared.source;
                    continue;
                }
            }
        }
        break (answer, level);
    };
    tick(&control, 0)?;
    if matches!(
        checker.finish(),
        StreamOutcome::Rejected | StreamOutcome::Stale
    ) {
        return Err("retired arithmetic certificate stream".into());
    }
    if !checked_ground_answer(&answer, level) {
        return Ok(None);
    }
    Ok(Some(CompositeReceipt {
        binding: CheckBinding::for_snapshot(&transport.snapshot)
            .map_err(|error| format!("{error:?}"))?,
        source,
    }))
}

fn decide_ground(
    source: &str,
    integer: bool,
    control: Rc<CheckControl>,
) -> Result<
    (
        ScriptAnswer,
        Option<ScriptModel>,
        Option<UnsatEvidenceLevel>,
    ),
    String,
> {
    let (script, logic) = super::ground_script(source, integer, &control)?;
    if matches!(logic, RealSyntaxLogic::QfNia | RealSyntaxLogic::QfNra) {
        let decided = script.linear_ground().check_refinement(
            &[],
            UnsatEvidenceLevel::Lemma,
            Rc::clone(&control),
        );
        if matches!(decided.0, ScriptAnswer::Sat | ScriptAnswer::Unsat) {
            return Ok(decided);
        }
    }
    if matches!(logic, RealSyntaxLogic::QfNia | RealSyntaxLogic::QfNra) {
        use crate::elaboration::real_syntax::{
            lowering::NonlinearSource, nonlinear_abstraction, nonlinear_bounded,
        };
        let accepted = nonlinear_bounded::read_originals(source, logic, &control)
            .and_then(|originals| {
                let mut binding =
                    NonlinearSource::read(source, logic, &originals.symbols, &control).ok()?;
                binding.matches(&originals, &control).ok()?;
                control.account_work(binding.originals.nodes.len());
                control.poll().ok()?;
                let canonical = binding.originals.clone();
                nonlinear_abstraction::refute_interval(&mut binding, &canonical, &control)
                    .then_some(())
            })
            .is_some();
        return Ok(if accepted {
            (ScriptAnswer::Unsat, None, Some(UnsatEvidenceLevel::Lemma))
        } else {
            (
                ScriptAnswer::Unknown("nonlinear ground certificate incomplete".into()),
                None,
                None,
            )
        });
    }
    Ok(script.check_refinement(&[], UnsatEvidenceLevel::Lemma, control))
}

fn checked_ground_answer(answer: &ScriptAnswer, level: Option<UnsatEvidenceLevel>) -> bool {
    *answer == ScriptAnswer::Unsat && level == Some(UnsatEvidenceLevel::Lemma)
}

#[cfg(test)]
mod faults {
    use super::*;
    use std::cell::Cell;

    #[derive(Clone, Copy, Default)]
    pub(super) enum Fault {
        #[default]
        None,
        Extra,
        Altered,
        Foreign,
        CodeArithmetic,
        CodeNumeral,
        Declaration,
        Trusted,
        Missing,
    }

    thread_local! { static FAULT: Cell<Fault> = const { Cell::new(Fault::None) }; }

    pub(super) struct Guard(Fault);
    impl Guard {
        pub(super) fn new(fault: Fault) -> Self {
            Self(FAULT.replace(fault))
        }
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            FAULT.set(self.0);
        }
    }

    pub(super) fn plant(
        mut prepared: adapter::Prepared,
        integer: bool,
        control: &CheckControl,
    ) -> adapter::Prepared {
        match FAULT.get() {
            Fault::Extra => prepared.source.push_str("(assert false)\n"),
            Fault::Altered => {
                let root = prepared
                    .source
                    .lines()
                    .find(|line| line.starts_with("(assert "))
                    .unwrap()
                    .to_owned();
                prepared.source = prepared.source.replacen(&root, "(assert false)", 1);
            }
            Fault::Foreign => {
                let sort = if integer { Ty::Integer } else { Ty::Real };
                let root = application(
                    Op::Equal,
                    Ty::Boolean,
                    vec![
                        Expression::Variable("foreign".into(), sort),
                        number(Rational::from(7), sort).unwrap(),
                    ],
                )
                .unwrap();
                let other = adapter::prepare(&[root], integer, control).unwrap();
                let clause = other
                    .lines()
                    .find(|line| line.starts_with("(assert "))
                    .unwrap();
                prepared.source.push_str(clause);
                prepared.source.push('\n');
            }
            Fault::CodeArithmetic | Fault::CodeNumeral => {
                let code = prepared
                    .values
                    .iter()
                    .find_map(|(expression, name)| {
                        matches!(expression.sort(), Ty::Uninterpreted(_)).then_some(name)
                    })
                    .unwrap();
                let one = if integer { "1" } else { "1.0" };
                let three = if integer { "3" } else { "3.0" };
                let clause = if matches!(FAULT.get(), Fault::CodeArithmetic) {
                    format!("(assert (= (+ {code} {one}) {code}))\n")
                } else {
                    format!("(assert (= {code} {three}))\n")
                };
                prepared.source.push_str(&clause);
            }
            Fault::Declaration => prepared.source.push_str("(declare-const alien Bool)\n"),
            Fault::None | Fault::Trusted | Fault::Missing => {}
        }
        prepared
    }

    pub(super) fn evidence(level: Option<UnsatEvidenceLevel>) -> Option<UnsatEvidenceLevel> {
        match FAULT.get() {
            Fault::Trusted => Some(UnsatEvidenceLevel::Trusted),
            Fault::Missing => None,
            _ => level,
        }
    }
}

#[cfg(test)]
mod uf_tests {
    use super::*;
    use crate::engine::quantified::Lowering;
    use crate::query::CheckLimits;

    #[test]
    fn uf_capture_and_ground_preparation_preserve_source_signatures() {
        let control = CheckControl::new(&CheckLimits::default());
        for (logic, numeric, integer) in [
            ("QF_UFLIA", "Int", true),
            ("QF_UFIDL", "Int", true),
            ("QF_UFLRA", "Real", false),
        ] {
            let source = format!(
                "(set-logic {logic})(declare-sort U 0)(declare-sort V 0)
                (declare-fun f (U {numeric}) V)(declare-const a U)
                (assert (forall ((x U) (y {numeric})) (= (f x y) (f x y))))"
            );
            let mut transport = Transport::capture(&source, integer, &control).unwrap();
            let first = transport.sort(Ty::Uninterpreted(0)).unwrap();
            let second = transport.sort(Ty::Uninterpreted(1)).unwrap();
            assert_ne!(first, second);
            assert_ne!(first, transport.integer_sort);
            assert_ne!(second, transport.real_sort);
            assert_eq!(transport.ty(first).unwrap(), Ty::Uninterpreted(0));
            bind_originals(&transport, &control).unwrap();
            let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
            lowering.saturate(1, 256, &control).unwrap();
            prepare_uf(
                &transport,
                lowering.certificate(&transport.snapshot).unwrap(),
                &control,
            )
            .unwrap();
            let (&declaration, _) = transport
                .meanings
                .iter()
                .find(|(_, meaning)| matches!(meaning, Meaning::Function(..)))
                .unwrap();
            transport.meanings.insert(
                declaration,
                Meaning::Function(0, vec![Ty::Integer], Ty::Uninterpreted(1)),
            );
            assert!(bind_originals(&transport, &control).is_err());
        }
    }

    #[test]
    fn user_sorts_never_receive_numeric_substitution_terms() {
        let control = CheckControl::new(&CheckLimits::default());
        let mut transport = Transport::capture(
            "(set-logic QF_UFLIA)(declare-sort U 0)(assert (forall ((x U)) (= x x)))",
            true,
            &control,
        )
        .unwrap();
        let sort = transport.sort(Ty::Uninterpreted(0)).unwrap();
        assert!(transport.number(Rational::from(0), sort).is_err());
        assert!(number(Rational::from(0), Ty::Uninterpreted(0)).is_err());
        assert!(Transport::capture("(set-logic QF_UFLIA)(declare-fun f (Bool) Int)(assert (forall ((x Bool)) (= (f x) 0)))", true, &control).is_err());
    }

    #[test]
    #[ignore]
    fn quantified_uf_alternating_selection_checks_source_and_witness_binding() {
        let manifest = std::env::var("LA_QUANT_UF_INPUTS").expect("absolute input manifest");
        assert!(std::path::Path::new(&manifest).is_absolute());
        let mut checked = 0;
        let mut bound = 0;
        let mut budget_refused = 0;
        for path in std::fs::read_to_string(manifest).unwrap().lines() {
            assert!(std::path::Path::new(path).is_absolute());
            let raw = std::fs::read_to_string(path).unwrap();
            let (logic, integer) = [("UFLIA", true), ("UFLRA", false), ("UFIDL", true)]
                .into_iter()
                .find(|(logic, _)| raw.contains(&format!("(set-logic {logic})")))
                .expect("UF arithmetic logic");
            let source = raw.replacen(
                &format!("(set-logic {logic})"),
                &format!("(set-logic QF_{logic})"),
                1,
            );
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let transport = Transport::capture(&source, integer, &control)
                .unwrap_or_else(|e| panic!("{path}: {e}"));
            let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
            lowering.limit_lemmas(super::super::INSTANCE_LIMIT);
            match lowering.saturate(1, 256, &control) {
                Ok(()) | Err(crate::engine::quantified::Incomplete::Budget) => {}
                Err(error) => panic!("{path}: {error:?}"),
            }
            let steps = || lowering.certificate(&transport.snapshot).unwrap();
            checked_query(&transport, steps(), &control).unwrap_or_else(|e| panic!("{path}: {e}"));
            match prepare_uf(&transport, steps(), &control) {
                Ok(_) => bound += 1,
                Err(error) if error == "congruence work budget" => {
                    assert!(matches!(
                        check(&transport, steps(), Rc::clone(&control)),
                        Err(error) if error == "congruence work budget"
                    ));
                    budget_refused += 1;
                }
                Err(error) => panic!("{path}: {error}"),
            }
            checked += 1;
        }
        assert!(checked > 0);
        println!("checked {checked} source captures and scoped witness streams; bound {bound} ground adapters; {budget_refused} congruence budget refusals without receipts");
    }
}

#[cfg(test)]
mod receipt_tests {
    use super::*;
    use crate::engine::quantified::Lowering;
    use crate::query::CheckLimits;

    #[test]
    fn ground_names_refuse_reuse_even_at_the_same_sort() {
        let mut session = crate::session::Session::new();
        let sort = session.bool_sort();
        let declaration = session.declare("a", &[], sort).unwrap();
        let term = session.apply(declaration, &[]).unwrap();
        let mut names = GroundNames::default();
        names.declarations.insert("g0".into(), Ty::Boolean);
        assert!(names.variable(term, Ty::Boolean).is_err());
        let mut names = GroundNames::default();
        let first = names.variable(term, Ty::Boolean).unwrap();
        assert_eq!(first, names.variable(term, Ty::Boolean).unwrap());
        assert!(names.variable(term, Ty::Integer).is_err());
    }

    #[test]
    fn uf_ground_refutation_issues_only_a_capture_bound_composite_receipt() {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let source = "(set-logic QF_UFLIA)(declare-fun f (Int) Int)(assert (forall ((x Int)) (> (f x) (f x))))";
        let transport = Transport::capture(source, true, &control).unwrap();
        let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
        lowering.saturate(2, 256, &control).unwrap();
        let steps = lowering.certificate(&transport.snapshot).unwrap();
        let receipt = check(&transport, steps, control.clone()).unwrap().unwrap();
        assert!(receipt.refutes(&transport.snapshot));
        let other = Transport::capture(source, true, &control).unwrap();
        assert!(!receipt.refutes(&other.snapshot));
    }

    #[test]
    fn uf_arithmetic_refinement_cannot_publish_a_status_or_model() {
        for logic in ["UFLIA", "UFLRA", "UFIDL"] {
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let mut script = ArithmeticScript::new(logic).unwrap();
            let mut reader = SExprReader::new("unanswered");
            reader.feed(b"(assert false)").unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("missing assertion")
            };
            script.command(Syntax::from_tree(&form).root());
            let (answer, model, evidence) =
                script.check_refinement(&[], UnsatEvidenceLevel::Lemma, control);
            assert!(matches!(answer, ScriptAnswer::Unknown(_)));
            assert!(model.is_none());
            assert!(evidence.is_none());
        }
    }

    #[test]
    fn closed_candidates_require_an_unaltered_counterquery_receipt() {
        for fault in [faults::Fault::Trusted, faults::Fault::Missing] {
            let _guard = faults::Guard::new(fault);
            let mut script = ArithmeticScript::new("LRA").unwrap();
            let mut reader = SExprReader::new("closed evidence");
            reader
                .feed(b"(assert (forall ((x Real)) (exists ((y Real)) (> y x))))")
                .unwrap();
            reader.finish();
            let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
                panic!("missing assertion")
            };
            script.command(Syntax::from_tree(&form).root());
            let result = script.check_for_core(Rc::new(CheckControl::new(&CheckLimits::default())));
            assert!(matches!(result.answer, ScriptAnswer::Unknown(_)));
            assert!(!result.is_checked_unsat());
            assert!(result.model.is_none());
        }
    }

    #[test]
    fn uf_composite_faults_return_unknown_in_every_build() {
        for logic in ["UFLIA", "UFLRA", "UFIDL"] {
            let numeric = if logic == "UFLRA" { "Real" } else { "Int" };
            let source = format!("(declare-sort U 0)(declare-fun f (U) {numeric})(assert (exists ((x U)) (> (f x) (f x))))");
            let run = || {
                let mut script = ArithmeticScript::new(logic).unwrap();
                let mut reader = SExprReader::new("UF evidence");
                reader.feed(source.as_bytes()).unwrap();
                reader.finish();
                while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                    script.command(Syntax::from_tree(&form).root());
                }
                script.check_for_core(Rc::new(CheckControl::new(&CheckLimits::default())))
            };
            assert_eq!(run().answer, ScriptAnswer::Unsat);
            for fault in [
                faults::Fault::Extra,
                faults::Fault::Altered,
                faults::Fault::Foreign,
                faults::Fault::CodeArithmetic,
                faults::Fault::CodeNumeral,
                faults::Fault::Declaration,
                faults::Fault::Trusted,
                faults::Fault::Missing,
            ] {
                let _guard = faults::Guard::new(fault);
                let result = run();
                assert!(matches!(result.answer, ScriptAnswer::Unknown(_)));
                assert!(!result.is_checked_unsat());
                assert!(result.model.is_none());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::quantified::Lowering;
    use crate::query::CheckLimits;

    fn control() -> Rc<CheckControl> {
        Rc::new(CheckControl::new(&CheckLimits::default()))
    }

    fn steps(transport: &Transport) -> Vec<QuantifiedStep> {
        let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
        lowering.saturate(2, 256, &control()).unwrap();
        lowering.certificate(&transport.snapshot).unwrap()
    }

    #[test]
    fn quantified_arithmetic_receipt_requires_this_capture() {
        for (source, integer) in [
            (
                "(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))",
                true,
            ),
            (
                "(set-logic QF_LRA)(assert (forall ((x Real)) (> x 0.0)))",
                false,
            ),
        ] {
            let transport = Transport::capture(source, integer, &control()).unwrap();
            let receipt = check(&transport, steps(&transport), control())
                .unwrap()
                .unwrap();
            assert!(receipt.refutes(&transport.snapshot));
            let sibling = Transport::capture(source, integer, &control()).unwrap();
            assert!(!receipt.refutes(&sibling.snapshot));
        }
    }

    #[test]
    fn arithmetic_numerals_keep_values_and_sorts() {
        assert!(number(Rational::from((5, 2)), Ty::Integer).is_err());
        assert_ne!(
            number(Rational::from(2), Ty::Integer).unwrap(),
            number(Rational::from(3), Ty::Integer).unwrap()
        );
        assert_ne!(
            number(Rational::from(2), Ty::Integer).unwrap(),
            number(Rational::from(2), Ty::Real).unwrap()
        );
        for ty in [Ty::Integer, Ty::Real] {
            let value = number(Rational::from(-2), ty).unwrap();
            let source = format!(
                "(set-logic {})(assert (= {} {}))",
                if ty == Ty::Integer {
                    "QF_LIA"
                } else {
                    "QF_LRA"
                },
                value.print().unwrap(),
                value.print().unwrap()
            );
            let root = application(Op::Equal, Ty::Boolean, vec![value.clone(), value]).unwrap();
            bind_ground(&source, ty == Ty::Integer, &[root], &control()).unwrap();
        }
        let half = number(Rational::from((-1, 2)), Ty::Real).unwrap();
        let root = application(Op::Equal, Ty::Boolean, vec![half.clone(), half.clone()]).unwrap();
        bind_ground(
            &format!(
                "(set-logic QF_LRA)(assert (= {} {}))",
                half.print().unwrap(),
                half.print().unwrap()
            ),
            false,
            &[root],
            &control(),
        )
        .unwrap();
    }

    #[test]
    fn ground_binding_rejects_changed_values_sort_and_arity() {
        let x = Expression::Variable("g0".into(), Ty::Integer);
        let root = application(
            Op::Lt,
            Ty::Boolean,
            vec![
                number(Rational::from(0), Ty::Integer).unwrap(),
                x,
                number(Rational::from(2), Ty::Integer).unwrap(),
            ],
        )
        .unwrap();
        let expected = [root];
        let source = "(set-logic QF_LIA)(declare-const g0 Int)(assert (< 0 g0 2))";
        bind_ground(source, true, &expected, &control()).unwrap();
        for altered in [
            source.replace("g0 2", "g0 3"),
            source.replace("g0 Int", "g0 Real"),
            source.replace("0 g0 2", "g0 2"),
        ] {
            assert!(bind_ground(&altered, true, &expected, &control()).is_err());
        }
        assert!(application(
            Op::IntegerDiv,
            Ty::Integer,
            vec![
                number(Rational::from(-5), Ty::Integer).unwrap(),
                number(Rational::from(2), Ty::Integer).unwrap()
            ]
        )
        .is_err());
        assert!(application(Op::Mod, Ty::Integer, Vec::new()).is_err());
        assert!(application(Op::Div, Ty::Integer, Vec::new()).is_err());
    }

    #[test]
    fn altered_original_and_instance_have_no_receipt() {
        let transport = Transport::capture(
            "(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))",
            true,
            &control(),
        )
        .unwrap();
        let falsehood = || ClaimNode::Ground {
            operator: Operator::BoolConst(false),
            sort: transport.snapshot.bool_sort(),
            arguments: Box::new([]),
        };
        let mut original = steps(&transport);
        let QuantifiedStep::Original(claim) = &mut original[0] else {
            panic!("original premise");
        };
        claim.claimed = falsehood();
        assert!(check(&transport, original, control()).is_err());
        let mut instance = steps(&transport);
        let claim = instance
            .iter_mut()
            .find_map(|step| match step {
                QuantifiedStep::InstanceLemma(claim) => Some(claim),
                _ => None,
            })
            .unwrap();
        claim.clause = falsehood();
        assert!(check(&transport, instance, control()).is_err());
    }

    #[test]
    fn source_binding_rejects_altered_transport_meaning() {
        let mut transport = Transport::capture(
            "(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))",
            true,
            &control(),
        )
        .unwrap();
        let meaning = transport
            .meanings
            .values_mut()
            .find(|meaning| matches!(meaning, Meaning::Number(..)))
            .unwrap();
        *meaning = Meaning::Number(Rational::from(7), Ty::Integer);
        assert!(bind_originals(&transport, &control()).is_err());
    }

    #[test]
    fn source_binding_keeps_macro_lifting_and_comparison_chains() {
        for source in [
            "(set-logic QF_LIA)(assert (forall ((x Int)) (=> (< 0 x 2) (= x 1))))",
            "(set-logic QF_LIA)(define-fun p ((a Int)) Bool (forall ((b Int)) (> (+ a b) a)))(assert (forall ((x Int)) (p x)))",
        ] {
            let transport = Transport::capture(source, true, &control()).unwrap();
            bind_originals(&transport, &control()).unwrap();
        }
    }

    #[test]
    fn trusted_ground_answers_and_stops_issue_no_composite_receipt() {
        assert!(!checked_ground_answer(
            &ScriptAnswer::Unsat,
            Some(UnsatEvidenceLevel::Trusted)
        ));
        assert!(!checked_ground_answer(&ScriptAnswer::Unsat, None));
        assert!(!checked_ground_answer(
            &ScriptAnswer::Sat,
            Some(UnsatEvidenceLevel::Lemma)
        ));
        assert!(checked_ground_answer(
            &ScriptAnswer::Unsat,
            Some(UnsatEvidenceLevel::Lemma)
        ));
        let transport = Transport::capture(
            "(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))",
            true,
            &control(),
        )
        .unwrap();
        let certificate = steps(&transport);
        let cancellation = crate::query::CancellationToken::new();
        let stopped = Rc::new(CheckControl::new(&CheckLimits {
            cancellation: Some(cancellation.clone()),
            ..CheckLimits::default()
        }));
        cancellation.cancel();
        assert!(check(&transport, certificate, stopped).is_err());
    }

    #[test]
    fn reused_arithmetic_skolem_is_refused_as_not_fresh() {
        let transport = Transport::capture("(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))(assert (forall ((y Int)) (< y 1)))", true, &control()).unwrap();
        let mut certificate = steps(&transport);
        let mut skolems = certificate.iter_mut().filter_map(|step| {
            if let QuantifiedStep::SkolemLemma(claim) = step {
                Some(claim)
            } else {
                None
            }
        });
        let first = skolems.next().unwrap().vector[0].clone();
        skolems.next().unwrap().vector[0] = first;
        let error = check(&transport, certificate, control()).err().unwrap();
        assert!(error.contains("NotFresh"), "{error}");
    }

    #[test]
    fn unused_integer_binders_still_validate_their_substitution_values() {
        let mut transport = Transport::capture(
            "(set-logic QF_LIA)(assert (forall ((x Int)) false))",
            true,
            &control(),
        )
        .unwrap();
        let declaration = transport
            .session
            .declare("fraction", &[], transport.integer_sort)
            .unwrap();
        transport.meanings.insert(
            declaration,
            Meaning::Number(Rational::from((5, 2)), Ty::Integer),
        );
        transport.snapshot = transport
            .session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
        lowering.skolemize_all(&control()).unwrap();
        lowering
            .instantiate(
                crate::engine::quantified::AtomId(0),
                &[crate::engine::quantified::Formula::Ground {
                    operator: Operator::Apply(declaration),
                    sort: transport.integer_sort,
                    arguments: Box::new([]),
                }],
                256,
            )
            .unwrap();
        let certificate = lowering.certificate(&transport.snapshot).unwrap();
        let error = check(&transport, certificate, control()).err().unwrap();
        assert!(error.contains("ill-sorted arithmetic numeral"), "{error}");
    }

    #[test]
    fn fractional_integer_instance_is_rejected_after_structural_substitution() {
        let mut transport = Transport::capture(
            "(set-logic QF_LIA)(assert (forall ((x Int)) (> x 0)))",
            true,
            &control(),
        )
        .unwrap();
        let declaration = transport
            .session
            .declare("fraction", &[], transport.integer_sort)
            .unwrap();
        transport.meanings.insert(
            declaration,
            Meaning::Number(Rational::from((5, 2)), Ty::Integer),
        );
        transport.snapshot = transport
            .session
            .prepare_query(&[], CheckLimits::default())
            .unwrap();
        let greater = transport
            .meanings
            .iter()
            .find_map(|(&d, m)| matches!(m, Meaning::Operation(Op::Gt, _, _)).then_some(d))
            .unwrap();
        let zero = transport
            .meanings
            .iter()
            .find_map(|(&d, m)| {
                matches!(m, Meaning::Number(n, Ty::Integer) if n == &0).then_some(d)
            })
            .unwrap();
        let number = |d| ClaimNode::Ground {
            operator: Operator::Apply(d),
            sort: transport.integer_sort,
            arguments: Box::new([]),
        };
        let mut certificate = steps(&transport);
        let claim = certificate
            .iter_mut()
            .find_map(|step| {
                if let QuantifiedStep::InstanceLemma(c) = step {
                    Some(c)
                } else {
                    None
                }
            })
            .unwrap();
        claim.vector = vec![number(declaration)].into();
        let negation = ClaimNode::Ground {
            operator: Operator::Not,
            sort: transport.snapshot.bool_sort(),
            arguments: vec![claim.quantified.clone()].into(),
        };
        let instance = ClaimNode::Ground {
            operator: Operator::Apply(greater),
            sort: transport.snapshot.bool_sort(),
            arguments: vec![number(declaration), number(zero)].into(),
        };
        claim.clause = ClaimNode::Ground {
            operator: Operator::Or,
            sort: transport.snapshot.bool_sort(),
            arguments: vec![negation, instance].into(),
        };
        let error = check(&transport, certificate, control()).err().unwrap();
        assert!(error.contains("ill-sorted arithmetic numeral"), "{error}");
    }
}

#[cfg(test)]
#[path = "roundtrip.rs"]
mod roundtrip;

#[cfg(test)]
#[path = "checker/source_tests.rs"]
mod source_tests;
