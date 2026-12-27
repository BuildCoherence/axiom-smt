//! A sufficient model check for positively nested word quantifiers.
//! Choose the nearest enclosing variable of the right sort as an
//! existential witness. Universals become distinct arbitrary constants.
//! This strengthens the formula through And and Or only. Every other
//! subtree must rebuild exactly without any further quantifiers.

use super::*;

#[derive(Default)]
struct Projection {
    fresh: usize,
    witnessed: bool,
}

impl Projection {
    fn strengthen(
        &mut self,
        r: &mut Rebuild<'_>,
        root: OriginalFormulaRef,
        depth: usize,
    ) -> Result<Term, Failure> {
        r.control.poll().map_err(Failure::Stopped)?;
        if depth > 32 || r.nodes >= r.budget {
            return Err(Failure::Budget);
        }
        let OriginalFormulaRef::Syntax(id) = root else {
            return r.formula(root, depth);
        };
        let view = r.snapshot.original_view().map_err(Failure::Originals)?;
        let node = view.node(id).map_err(Failure::Originals)?;
        if node.sort != r.snapshot.bool_sort() {
            return Err(Failure::Invalid);
        }
        r.nodes += 1;
        match node.kind {
            OriginalKind::Ground(op @ (Operator::And | Operator::Or)) => {
                let mut terms = vector(node.arguments.len(), r.control)?;
                for &child in node.arguments {
                    terms.push(self.strengthen(r, OriginalFormulaRef::Syntax(child), depth + 1)?);
                }
                r.session
                    .construct(op, &terms)
                    .map_err(|_| Failure::Invalid)
            }
            OriginalKind::Forall | OriginalKind::Exists => {
                let &[body] = node.arguments else {
                    return Err(Failure::Invalid);
                };
                let start = r.environment.len();
                if node.binders.is_empty() || node.binders.len() > 32 {
                    return Err(Failure::Unsupported);
                }
                r.cache.clear();
                for &sort in node.binders {
                    r.control.poll().map_err(Failure::Stopped)?;
                    let term = if node.kind == OriginalKind::Exists {
                        let index = r.environment[..start]
                            .iter()
                            .rposition(|&s| s == sort)
                            .ok_or(Failure::Unsupported)?;
                        self.witnessed = true;
                        r.bound_terms.as_ref().ok_or(Failure::Invalid)?[index]
                    } else {
                        let mapped = r.mapped_sort(sort)?;
                        let d = r
                            .session
                            .declare(format!("universal_{}", self.fresh), &[], mapped)
                            .map_err(|_| Failure::Invalid)?;
                        self.fresh += 1;
                        r.session.apply(d, &[]).map_err(|_| Failure::Invalid)?
                    };
                    r.environment
                        .try_reserve(1)
                        .map_err(|_| memory(r.control))?;
                    r.environment.push(sort);
                    let bindings = r.bound_terms.as_mut().ok_or(Failure::Invalid)?;
                    bindings.try_reserve(1).map_err(|_| memory(r.control))?;
                    bindings.push(term);
                }
                let term = self.strengthen(r, OriginalFormulaRef::Syntax(body), depth + 1)?;
                r.environment.truncate(start);
                r.bound_terms
                    .as_mut()
                    .ok_or(Failure::Invalid)?
                    .truncate(start);
                r.cache.clear();
                Ok(term)
            }
            _ => r.formula(root, depth),
        }
    }
}

pub(crate) fn validate_projections(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
    control: &CheckControl,
    budget: &mut usize,
) -> Result<Option<Evaluation>, Failure> {
    if !matches!(snapshot.config().logic, Logic::Bv | Logic::QfBv)
        || !interpretation.functions.is_empty()
        || !interpretation.arrays.is_empty()
    {
        return Ok(None);
    }
    checked_interpretation(snapshot, interpretation)?;
    let mut r = builder(
        snapshot,
        interpretation,
        control,
        (*budget).min(128),
        Logic::QfBv,
    )?;
    let mut strategy = Projection::default();
    let view = snapshot.original_view().map_err(Failure::Originals)?;
    let mut roots = Vec::new();
    for root in view
        .assertions()
        .map(|a| a.root)
        .chain(view.assumptions().map(|a| a.root))
    {
        let before = r.nodes;
        let strengthened = strategy.strengthen(&mut r, root, 0);
        *budget = budget.saturating_sub(r.nodes - before);
        match strengthened {
            Ok(term) => {
                roots.try_reserve(1).map_err(|_| memory(control))?;
                roots.push(term);
            }
            Err(Failure::Unsupported | Failure::Budget) => return Ok(None),
            Err(error) => return Err(error),
        }
    }
    if !strategy.witnessed {
        return Ok(None);
    }
    let private = counterexample_query(&mut r, &roots)?;
    let probe = control.within_work(1 << 22);
    let receipt = crate::session::CheckedQuantifiedBvGround::check(&private, &probe);
    control.propagate_stop(&probe).map_err(Failure::Stopped)?;
    let Some(receipt) = receipt else {
        control.poll().map_err(Failure::Stopped)?;
        return Ok(None);
    };
    if !receipt.matches(&private) {
        return Err(Failure::Invalid);
    }
    snapshot.original_view().map_err(Failure::Originals)?;
    control.poll().map_err(Failure::Stopped)?;
    Ok(Some(Evaluation {
        roots: vec![true; roots.len()],
        assignments: 0,
    }))
}
