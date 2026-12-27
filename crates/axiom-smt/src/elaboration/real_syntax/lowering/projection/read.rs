//! Read conjunctions of alternatives, simplifying constant comparisons before
//! deciding which variables occur in more than one group.

use super::linear::{Form, Relation, Row};
use super::Budget;
use crate::certify::real_eval::{RealNode, RealNodeKind as Kind};
use crate::engine::theory::lra::original::OriginalProblem;

enum Expr {
    Linear(Form),
    Atom(Row),
    Truth(bool),
    All(Vec<usize>),
    Any(Vec<usize>),
}

impl Expr {
    fn linear(&self) -> Option<&Form> {
        if let Self::Linear(p) = self {
            Some(p)
        } else {
            None
        }
    }
    fn read(
        node: &RealNode,
        args: &[usize],
        exprs: &[Expr],
        budget: &mut Budget<'_>,
    ) -> Option<Self> {
        let mut forms = args.iter().map(|&id| exprs[id].linear());
        let form = match node.kind {
            Kind::Variable(x) => Form {
                terms: [(x, 1)].into(),
                offset: 0,
            },
            Kind::RealNumeral => {
                let n = node.constant.as_ref()?;
                if n.denominator() != &1 {
                    return None;
                }
                Form {
                    offset: n.numerator().to_i64()?,
                    ..Form::default()
                }
            }
            Kind::Add | Kind::Sub | Kind::UnaryMinus | Kind::Mul => {
                let mut a = forms.next()??.clone();
                if node.kind == Kind::UnaryMinus {
                    a.scale(-1)?;
                }
                for b in forms {
                    let b = b?;
                    budget.spend(a.terms.len() + b.terms.len())?;
                    match node.kind {
                        Kind::Add => a.add(b, 1)?,
                        Kind::Sub => a.add(b, -1)?,
                        Kind::Mul if b.terms.is_empty() => a.scale(b.offset)?,
                        Kind::Mul if a.terms.is_empty() => {
                            let c = a.offset;
                            a = b.clone();
                            a.scale(c)?;
                        }
                        _ => return None,
                    }
                }
                a
            }
            Kind::Equal
            | Kind::LessThan
            | Kind::LessEqual
            | Kind::GreaterThan
            | Kind::GreaterEqual => {
                let [x, y] = *args else { return None };
                let mut diff = exprs[x].linear()?.clone();
                diff.add(exprs[y].linear()?, -1)?;
                if matches!(node.kind, Kind::GreaterThan | Kind::GreaterEqual) {
                    diff.scale(-1)?;
                }
                let op = match node.kind {
                    Kind::Equal => Relation::Eq,
                    Kind::LessThan | Kind::GreaterThan => Relation::Lt,
                    _ => Relation::Le,
                };
                let row = Row(op, diff);
                return Some(if row.1.terms.is_empty() {
                    Self::Truth(row.holds(&[]))
                } else {
                    Self::Atom(row)
                });
            }
            Kind::BoolLiteral(b) => return Some(Self::Truth(b)),
            _ => return None,
        };
        Some(Self::Linear(form))
    }
}

pub(super) fn groups(
    problem: &OriginalProblem,
    budget: &mut Budget<'_>,
) -> Option<Vec<Vec<Vec<Row>>>> {
    let mut ids = Vec::<usize>::new();
    let mut exprs = Vec::new();
    for node in problem.nodes() {
        budget.spend(node.args.len() + 1)?;
        let mut args = node
            .args
            .iter()
            .map(|&i| ids[i as usize])
            .collect::<Vec<_>>();
        let expr = if matches!(node.kind, Kind::And | Kind::Or) {
            let and = node.kind == Kind::And;
            args.retain(|&id| !matches!(exprs[id],Expr::Truth(t) if t==and));
            if args.is_empty() {
                Expr::Truth(and)
            } else if args.iter().any(|&id| matches!(exprs[id], Expr::Truth(_))) {
                Expr::Truth(!and)
            } else if args.len() == 1 {
                ids.push(args[0]);
                continue;
            } else if and {
                Expr::All(args)
            } else {
                Expr::Any(args)
            }
        } else {
            Expr::read(node, &args, &exprs, budget)?
        };
        match &expr {
            Expr::Linear(p) | Expr::Atom(Row(_, p)) => budget.spend(p.terms.len())?,
            _ => {}
        }
        ids.push(exprs.len());
        exprs.push(expr);
    }

    let mut stack = problem
        .roots()
        .assertions
        .iter()
        .map(|r| ids[r.node as usize])
        .collect::<Vec<_>>();
    let mut groups = Vec::new();
    let mut seen = vec![false; exprs.len()];
    while let Some(i) = stack.pop() {
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        match &exprs[i] {
            Expr::Truth(true) => continue,
            Expr::All(children) => stack.extend(children),
            Expr::Atom(row) => groups.push(vec![vec![row.clone()]]),
            Expr::Any(alts) => {
                let mut group = Vec::new();
                for &alt in alts {
                    let children = match &exprs[alt] {
                        Expr::All(children) => children.as_slice(),
                        _ => std::slice::from_ref(&alt),
                    };
                    let mut branch = Vec::new();
                    for &j in children {
                        let Expr::Atom(row) = &exprs[j] else {
                            return None;
                        };
                        budget.spend(1 + row.1.terms.len())?;
                        branch.push(row.clone());
                    }
                    group.push(branch);
                }
                groups.push(group);
            }
            _ => return None,
        }
    }
    Some(groups)
}
