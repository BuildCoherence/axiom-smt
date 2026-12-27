use std::collections::HashMap;

use rug::Rational;

use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::lowering::pipe::{self, Parsed};
use crate::elaboration::real_syntax::{
    prepare_quantified, PreparedRealSyntaxGraph, PreparedRealSyntaxNode as Node, RealSyntaxLogic,
    RealSyntaxOperator as Op, RealSyntaxOutcome, RealSyntaxSort as Ty,
};
use crate::engine::quantified::{Formula, MAX_DEPTH};
use crate::query::{CheckLimits, Logic, QuerySnapshot, SessionConfig};
use crate::reader::{NodeKind, ReadOutcome, SExprReader, Syntax, TokenKind};
use crate::session::Session;
use crate::term::quantified::QuantifiedOperator;
use crate::term::{Declaration, Operator, Sort, Term};

const NODE_BUDGET: usize = 1_000_000;
pub(super) const INSTANCE_LIMIT: usize = 4096;

pub(crate) mod checker;
pub(crate) mod existential;
mod search;
#[cfg(test)]
pub(crate) use search::check;
#[cfg(any(test, feature = "certify"))]
pub(crate) use search::Accepted;
pub(crate) use search::{check_with_model, has_binders, has_quantifiers};

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Meaning {
    Number(Rational, Ty),
    Variable(usize, Ty),
    Function(usize, Vec<Ty>, Ty),
    Operation(Op, Vec<Ty>, Ty),
}

pub(crate) struct Transport {
    pub(crate) session: Session,
    pub(crate) snapshot: QuerySnapshot,
    pub(crate) graphs: Vec<PreparedRealSyntaxGraph>,
    pub(crate) parsed: Parsed,
    pub(crate) meanings: HashMap<Declaration, Meaning>,
    pub(crate) integer_sort: Sort,
    pub(crate) real_sort: Sort,
    user_sorts: Vec<Sort>,
    symbols: HashMap<String, Declaration>,
}

impl Transport {
    pub(crate) fn capture(
        source: &str,
        integer: bool,
        control: &CheckControl,
    ) -> Result<Self, String> {
        let logic = if integer {
            RealSyntaxLogic::QfNia
        } else {
            RealSyntaxLogic::QfNra
        };
        let parsed = pipe::read_integer(&mut source.as_bytes(), control, logic)
            .map_err(|e| format!("quantified reader: {e:?}"))?;
        let dialect = parsed.environment().logic;
        if dialect.is_integer() != integer
            || !matches!(
                dialect,
                RealSyntaxLogic::QfLia
                    | RealSyntaxLogic::QfNia
                    | RealSyntaxLogic::QfNra
                    | RealSyntaxLogic::QfLra
                    | RealSyntaxLogic::QfUflia
                    | RealSyntaxLogic::QfUflra
                    | RealSyntaxLogic::QfUfidl
            )
        {
            return Err("quantified arithmetic dialect".into());
        }
        if parsed
            .environment()
            .symbols
            .iter()
            .any(|symbol| symbol.arg_sorts.contains(&Ty::Boolean))
        {
            return Err("Boolean UF argument".into());
        }
        let mut graphs = Vec::new();
        for form in parsed.forms() {
            let syntax = Syntax::from_tree(form);
            match prepare_quantified(syntax.root(), parsed.environment(), control, NODE_BUDGET) {
                RealSyntaxOutcome::Prepared(graph) => {
                    if graph.nodes[graph.root].sort() != Ty::Boolean {
                        return Err("non-Boolean quantified assertion".into());
                    }
                    graphs.push(graph);
                }
                _ => return Err("quantified arithmetic preparation".into()),
            }
        }
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::Uf,
            ..SessionConfig::default()
        })
        .map_err(|e| format!("{e:?}"))?;
        let integer_sort = session
            .declare_sort("integer")
            .map_err(|e| format!("{e:?}"))?;
        let real_sort = session.declare_sort("real").map_err(|e| format!("{e:?}"))?;
        let user_sorts = (0..parsed.environment().sorts.len())
            .map(|id| {
                session
                    .declare_sort(format!("u{id}"))
                    .map_err(|e| format!("{e:?}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let snapshot = session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|e| format!("{e:?}"))?;
        let mut transport = Self {
            session,
            snapshot,
            graphs: Vec::new(),
            parsed,
            meanings: HashMap::new(),
            integer_sort,
            real_sort,
            user_sorts,
            symbols: HashMap::new(),
        };
        for graph in &graphs {
            let root = transport.term(graph, graph.root, &[], 0, 0, control)?;
            transport
                .session
                .assert(root, None)
                .map_err(|e| format!("{e:?}"))?;
        }
        transport.snapshot = transport
            .session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|e| format!("{e:?}"))?;
        transport.graphs = graphs;
        Ok(transport)
    }

    pub(crate) fn sort(&self, ty: Ty) -> Result<Sort, String> {
        match ty {
            Ty::Boolean => Ok(self.session.bool_sort()),
            Ty::Integer => Ok(self.integer_sort),
            Ty::Real => Ok(self.real_sort),
            Ty::Uninterpreted(id) => self
                .user_sorts
                .get(id)
                .copied()
                .ok_or_else(|| "unknown source sort".into()),
        }
    }

    pub(crate) fn ty(&self, sort: Sort) -> Result<Ty, String> {
        if sort == self.session.bool_sort() {
            Ok(Ty::Boolean)
        } else if sort == self.integer_sort {
            Ok(Ty::Integer)
        } else if sort == self.real_sort {
            Ok(Ty::Real)
        } else if let Some(id) = self
            .user_sorts
            .iter()
            .position(|&candidate| candidate == sort)
        {
            Ok(Ty::Uninterpreted(id))
        } else {
            Err("foreign arithmetic sort".into())
        }
    }

    fn declaration(&mut self, meaning: Meaning) -> Result<Declaration, String> {
        let key = format!("{meaning:?}");
        let declaration = match self.symbols.get(&key) {
            Some(&declaration) => declaration,
            None => {
                let (signature, result) = match &meaning {
                    Meaning::Number(_, sort) | Meaning::Variable(_, sort) => (Vec::new(), *sort),
                    Meaning::Operation(_, signature, result)
                    | Meaning::Function(_, signature, result) => (signature.clone(), *result),
                };
                let signature = signature
                    .into_iter()
                    .map(|ty| self.sort(ty))
                    .collect::<Result<Vec<_>, _>>()?;
                let result = self.sort(result)?;
                let declaration = self
                    .session
                    .declare(format!("a{}", self.meanings.len()), &signature, result)
                    .map_err(|e| format!("{e:?}"))?;
                self.meanings.insert(declaration, meaning);
                self.symbols.insert(key, declaration);
                declaration
            }
        };
        Ok(declaration)
    }

    fn application(&mut self, meaning: Meaning, arguments: &[Term]) -> Result<Term, String> {
        let declaration = self.declaration(meaning)?;
        self.session
            .apply(declaration, arguments)
            .map_err(|e| format!("{e:?}"))
    }

    #[allow(clippy::too_many_arguments)]
    fn term(
        &mut self,
        graph: &PreparedRealSyntaxGraph,
        id: usize,
        parameters: &[Term],
        bound_depth: usize,
        depth: usize,
        control: &CheckControl,
    ) -> Result<Term, String> {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if depth > MAX_DEPTH {
            return Err("quantified term depth".into());
        }
        match graph.nodes.get(id).ok_or("missing arithmetic node")? {
            Node::Literal { value, .. } => {
                self.application(Meaning::Number(value.to_rug(), Ty::Real), &[])
            }
            Node::IntegerLiteral { value, .. } => self.application(
                Meaning::Number(Rational::from(value.to_rug()), Ty::Integer),
                &[],
            ),
            Node::Bound { index, sort } => {
                let sort = self.sort(*sort)?;
                self.session
                    .bound_variable(
                        u32::try_from(*index).map_err(|_| "bound index overflow")?,
                        sort,
                    )
                    .map_err(|e| format!("{e:?}"))
            }
            Node::Quantifier {
                universal,
                binders,
                children,
            } => {
                let [body] = children.as_slice() else {
                    return Err("quantifier body".into());
                };
                let mut term = self.term(
                    graph,
                    *body,
                    parameters,
                    bound_depth + binders.len(),
                    depth + 1,
                    control,
                )?;
                for (_, ty) in binders.iter().rev() {
                    let sort = self.sort(*ty)?;
                    term = if *universal {
                        self.session.forall(sort, term)
                    } else {
                        self.session.exists(sort, term)
                    }
                    .map_err(|e| format!("{e:?}"))?;
                }
                Ok(term)
            }
            Node::Argument { index, .. } => {
                let term = *parameters.get(*index).ok_or("open arithmetic macro")?;
                self.lift(term, bound_depth, 0, depth + 1)
            }
            Node::Annotated { children, .. } => {
                let [body] = children.as_slice() else {
                    return Err("arithmetic annotation".into());
                };
                self.term(graph, *body, parameters, bound_depth, depth + 1, control)
            }
            Node::IndexedApplication { .. } => Err("indexed quantified arithmetic".into()),
            Node::Application {
                operator,
                children,
                sort,
                ..
            } => {
                if *operator == Op::Divisible
                    || (matches!(operator, Op::IntegerDiv | Op::Mod)
                        && self.parsed.environment().logic != RealSyntaxLogic::QfNia)
                {
                    return Err("quantified integer division".into());
                }
                let args = children
                    .iter()
                    .map(|&i| self.term(graph, i, parameters, bound_depth, depth + 1, control))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Op::DefinedFunction(index) = operator {
                    let definition = graph
                        .definitions
                        .get(*index)
                        .ok_or("missing arithmetic macro")?;
                    return self.term(graph, definition.body, &args, 0, depth + 1, control);
                }
                if let Op::Symbol(index) = operator {
                    let symbol = self
                        .parsed
                        .environment()
                        .symbols
                        .get(*index)
                        .ok_or("unknown source function")?;
                    if symbol.result_sort != *sort
                        || symbol.arg_sorts.len() != children.len()
                        || !symbol
                            .arg_sorts
                            .iter()
                            .zip(children)
                            .all(|(&expected, &id)| graph.nodes[id].sort() == expected)
                    {
                        return Err("quantified UF signature".into());
                    }
                    let meaning = if args.is_empty() {
                        Meaning::Variable(*index, *sort)
                    } else {
                        Meaning::Function(*index, symbol.arg_sorts.clone(), *sort)
                    };
                    return self.application(meaning, &args);
                }
                if let Some(operator) = core(*operator) {
                    return self
                        .session
                        .construct(operator, &args)
                        .map_err(|e| format!("{e:?}"));
                }
                let signature = children.iter().map(|&i| graph.nodes[i].sort()).collect();
                self.application(Meaning::Operation(*operator, signature, *sort), &args)
            }
        }
    }

    fn lift(
        &mut self,
        term: Term,
        amount: usize,
        cutoff: usize,
        depth: usize,
    ) -> Result<Term, String> {
        if amount == 0 {
            return Ok(term);
        }
        if depth > MAX_DEPTH {
            return Err("arithmetic macro depth".into());
        }
        let node = self.session.term(term).map_err(|e| format!("{e:?}"))?;
        let operator = node.operator;
        let args = node.arguments().collect::<Vec<_>>();
        let special = match operator {
            Operator::Apply(d) => self.session.quantified_operator(d),
            _ => None,
        };
        if let Some(QuantifiedOperator::Bound { index, sort }) = special {
            let index = index as usize;
            let index = if index >= cutoff {
                index.checked_add(amount).ok_or("bound index overflow")?
            } else {
                index
            };
            return self
                .session
                .bound_variable(
                    u32::try_from(index).map_err(|_| "bound index overflow")?,
                    sort,
                )
                .map_err(|e| format!("{e:?}"));
        }
        let inner = cutoff
            + usize::from(matches!(
                special,
                Some(QuantifiedOperator::Forall(_) | QuantifiedOperator::Exists(_))
            ));
        let args = args
            .into_iter()
            .map(|t| self.lift(t, amount, inner, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        match operator {
            Operator::Apply(d) => self.session.apply(d, &args),
            op => self.session.construct(op, &args),
        }
        .map_err(|e| format!("{e:?}"))
    }

    fn number(&mut self, value: Rational, sort: Sort) -> Result<Formula, String> {
        let ty = self.ty(sort)?;
        if !matches!(ty, Ty::Integer | Ty::Real) || (ty == Ty::Integer && *value.denom() != 1) {
            return Err("ill-sorted arithmetic instance".into());
        }
        let term = self.application(Meaning::Number(value, ty), &[])?;
        let node = self.session.term(term).map_err(|e| format!("{e:?}"))?;
        Ok(Formula::Ground {
            operator: node.operator,
            sort,
            arguments: Box::new([]),
        })
    }
}

pub(crate) fn core(operator: Op) -> Option<Operator> {
    Some(match operator {
        Op::True => Operator::BoolConst(true),
        Op::False => Operator::BoolConst(false),
        Op::Not => Operator::Not,
        Op::And => Operator::And,
        Op::Or => Operator::Or,
        Op::Xor => Operator::Xor,
        Op::Implies => Operator::Implies,
        Op::Equal => Operator::Equal,
        Op::Distinct => Operator::Distinct,
        Op::Ite => Operator::Ite,
        _ => return None,
    })
}

pub(crate) fn spelling(operator: Op) -> Result<&'static str, String> {
    Ok(match operator {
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
        _ => return Err("non-arithmetic transport operation".into()),
    })
}

pub(crate) fn numeral(value: &Rational, real: bool) -> String {
    let numerator = value.numer().clone().abs();
    let magnitude = if real {
        if *value.denom() == 1 {
            format!("{numerator}.0")
        } else {
            format!("(/ {numerator}.0 {}.0)", value.denom())
        }
    } else {
        numerator.to_string()
    };
    if value < &0 {
        format!("(- {magnitude})")
    } else {
        magnitude
    }
}

pub(crate) fn sort_name(ty: Ty) -> Result<&'static str, String> {
    match ty {
        Ty::Boolean => Ok("Bool"),
        Ty::Integer => Ok("Int"),
        Ty::Real => Ok("Real"),
        _ => Err("uninterpreted arithmetic sort".into()),
    }
}

fn ground_script(
    source: &str,
    integer: bool,
    control: &CheckControl,
) -> Result<(super::script::ArithmeticScript, RealSyntaxLogic), String> {
    use super::script::ArithmeticScript;
    let fallback = if integer { "QF_LIA" } else { "QF_LRA" };
    let mut dialect = if integer {
        RealSyntaxLogic::QfLia
    } else {
        RealSyntaxLogic::QfLra
    };
    let mut reader = SExprReader::new("arithmetic-ground.smt2");
    reader
        .feed(source.as_bytes())
        .map_err(|e| format!("{e:?}"))?;
    reader.finish();
    let mut script = None;
    loop {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let form = match reader.next_form().map_err(|e| format!("{e:?}"))? {
            ReadOutcome::Item(form) => form,
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => return Err("unfinished arithmetic query".into()),
        };
        let syntax = Syntax::from_tree(&form);
        let NodeKind::List(items) = syntax.root().kind() else {
            return Err("arithmetic ground command".into());
        };
        let Some(head) = items.first() else {
            return Err("empty arithmetic ground command".into());
        };
        let NodeKind::Atom(head) = head.kind() else {
            return Err("arithmetic ground command head".into());
        };
        if head.kind() == TokenKind::QuotedSymbol {
            return Err("quoted arithmetic ground command".into());
        }
        if head.text() == "set-logic" {
            if script.is_some() || items.len() != 2 {
                return Err("late arithmetic ground logic".into());
            }
            let name = items.iter().nth(1).ok_or("arithmetic ground logic")?;
            let NodeKind::Atom(name) = name.kind() else {
                return Err("arithmetic ground logic name".into());
            };
            if name.kind() == TokenKind::QuotedSymbol
                || !matches!(
                    (integer, name.text()),
                    (true, "QF_LIA" | "QF_NIA") | (false, "QF_LRA" | "QF_NRA")
                )
            {
                return Err("arithmetic ground logic family".into());
            }
            script = ArithmeticScript::new(name.text());
            dialect = match name.text() {
                "QF_NIA" => RealSyntaxLogic::QfNia,
                "QF_NRA" => RealSyntaxLogic::QfNra,
                "QF_LIA" => RealSyntaxLogic::QfLia,
                "QF_LRA" => RealSyntaxLogic::QfLra,
                _ => return Err("arithmetic ground logic family".into()),
            };
        } else {
            let script = script.get_or_insert_with(|| ArithmeticScript::new(fallback).unwrap());
            match head.text() {
                "declare-const" | "assert" => script.command(syntax.root()),
                "check-sat" => {}
                _ => return Err("unsupported arithmetic ground command".into()),
            }
        }
    }
    Ok((
        script.unwrap_or_else(|| ArithmeticScript::new(fallback).unwrap()),
        dialect,
    ))
}
