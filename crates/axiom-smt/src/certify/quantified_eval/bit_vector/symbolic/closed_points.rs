use super::*;
use crate::check_control::ResourceKind;

struct Prefix {
    body: OriginalFormulaRef,
    depth: usize,
    binders: Vec<(Sort, bool)>,
}

fn memory(control: &CheckControl) -> Failure {
    Failure::Stopped(control.exhaust(ResourceKind::Memory).unwrap_err())
}

fn prefix(
    snapshot: &QuerySnapshot,
    root: OriginalFormulaRef,
    control: &CheckControl,
    remaining: &mut usize,
) -> Result<Option<Prefix>, Failure> {
    let view = snapshot.original_view().map_err(Failure::Originals)?;
    let mut result = Prefix {
        body: root,
        depth: 0,
        binders: Vec::new(),
    };
    let mut existential = false;
    let mut universal = false;
    while let OriginalFormulaRef::Syntax(id) = result.body {
        control.poll().map_err(Failure::Stopped)?;
        let node = view.node(id).map_err(Failure::Originals)?;
        if !matches!(node.kind, OriginalKind::Exists | OriginalKind::Forall) {
            break;
        }
        if result.depth >= MAX_DEPTH || *remaining == 0 {
            return Err(Failure::Budget);
        }
        *remaining -= 1;
        if node.sort != snapshot.bool_sort() || node.binders.is_empty() {
            return Err(Failure::Invalid);
        }
        let &[body] = node.arguments else {
            return Err(Failure::Invalid);
        };
        let is_exists = node.kind == OriginalKind::Exists;
        if is_exists && universal {
            return Ok(None);
        }
        existential |= is_exists;
        universal |= !is_exists;
        result
            .binders
            .try_reserve(node.binders.len())
            .map_err(|_| memory(control))?;
        for &binder in node.binders {
            sort(snapshot, binder)?;
            result.binders.push((binder, is_exists));
        }
        result.body = OriginalFormulaRef::Syntax(body);
        result.depth += 1;
    }
    if existential && !universal {
        return Ok(None);
    }
    Ok(Some(result))
}

pub(super) fn validate(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
    control: &CheckControl,
    remaining_nodes: &mut usize,
) -> Result<Option<Evaluation>, Failure> {
    control.poll().map_err(Failure::Stopped)?;
    if !matches!(snapshot.config().logic, Logic::Bv | Logic::QfBv)
        || snapshot.live_declarations().next().is_some()
        || !interpretation.arrays.is_empty()
        || !interpretation.functions.is_empty()
    {
        return Ok(None);
    }
    checked_interpretation(snapshot, interpretation)?;
    let originals = snapshot.original_view().map_err(Failure::Originals)?;
    let roots: Vec<_> = originals
        .assertions()
        .map(|assertion| assertion.root)
        .chain(originals.assumptions().map(|assumption| assumption.root))
        .collect();
    let mut has_exists = false;
    for root in &roots {
        control.poll().map_err(Failure::Stopped)?;
        if let OriginalFormulaRef::Syntax(id) = root {
            has_exists |=
                originals.node(*id).map_err(Failure::Originals)?.kind == OriginalKind::Exists;
        }
    }
    if !has_exists {
        return Ok(None);
    }
    let mut prefixes = Vec::new();
    prefixes
        .try_reserve_exact(roots.len())
        .map_err(|_| memory(control))?;
    for &root in &roots {
        let Some(prefix) = prefix(snapshot, root, control, remaining_nodes)? else {
            return Ok(None);
        };
        prefixes.push(prefix);
    }
    for point in [true, false] {
        control.poll().map_err(Failure::Stopped)?;
        let mut rebuild = Rebuild {
            snapshot,
            interpretation,
            control,
            session: Session::try_with_config(SessionConfig {
                logic: Logic::QfBv,
                ..Default::default()
            })
            .map_err(|_| Failure::Unsupported)?,
            environment: Vec::new(),
            bound_terms: Some(Vec::new()),
            global_declarations: None,
            cache: HashMap::new(),
            last_height: 0,
            nodes: 0,
            budget: *remaining_nodes,
        };
        let mut next_name = 0usize;
        let attempt = (|| {
            let mut terms = Vec::new();
            terms
                .try_reserve_exact(prefixes.len())
                .map_err(|_| memory(control))?;
            for prefix in &prefixes {
                rebuild.cache.clear();
                rebuild.environment.clear();
                rebuild
                    .environment
                    .try_reserve(prefix.binders.len())
                    .map_err(|_| memory(control))?;
                let mut bound_terms = Vec::new();
                bound_terms
                    .try_reserve_exact(prefix.binders.len())
                    .map_err(|_| memory(control))?;
                for &(binder, is_exists) in &prefix.binders {
                    control.poll().map_err(Failure::Stopped)?;
                    let mapped = rebuild.mapped_sort(binder)?;
                    let value = if is_exists {
                        match sort(snapshot, binder)? {
                            BvSort::Boolean => rebuild.session.bool_const(point),
                            BvSort::BitVec { width } => rebuild
                                .session
                                .bit_vector_literal(if point { "1" } else { "0" }, width),
                        }
                        .map_err(|_| Failure::Invalid)?
                    } else {
                        let declaration = rebuild
                            .session
                            .declare(format!("closed_point_{next_name}"), &[], mapped)
                            .map_err(|_| Failure::Invalid)?;
                        next_name = next_name.checked_add(1).ok_or(Failure::Budget)?;
                        rebuild
                            .session
                            .apply(declaration, &[])
                            .map_err(|_| Failure::Invalid)?
                    };
                    rebuild.environment.push(binder);
                    bound_terms.push(value);
                }
                rebuild.bound_terms = Some(bound_terms);
                terms.push(rebuild.formula(prefix.body, prefix.depth)?);
            }
            let conjunction = match terms.as_slice() {
                [] => rebuild.session.bool_const(true),
                [only] => Ok(*only),
                _ => rebuild.session.construct(Operator::And, &terms),
            }
            .map_err(|_| Failure::Invalid)?;
            let negation = rebuild
                .session
                .construct(Operator::Not, &[conjunction])
                .map_err(|_| Failure::Invalid)?;
            rebuild
                .session
                .assert(negation, None)
                .map_err(|_| Failure::Invalid)?;
            let private = rebuild
                .session
                .prepare_query(&[], CheckLimits::default())
                .map_err(|_| Failure::Invalid)?;
            let Some(receipt) = crate::session::CheckedQuantifiedBvGround::check(&private, control)
            else {
                control.poll().map_err(Failure::Stopped)?;
                return Ok(false);
            };
            if !receipt.matches(&private) {
                return Err(Failure::Invalid);
            }
            Ok(true)
        })();
        *remaining_nodes = remaining_nodes.saturating_sub(rebuild.nodes);
        match attempt {
            Ok(true) => {
                snapshot.original_view().map_err(Failure::Originals)?;
                control.poll().map_err(Failure::Stopped)?;
                return Ok(Some(Evaluation {
                    roots: vec![true; roots.len()],
                    assignments: 0,
                }));
            }
            Ok(false) => {}
            Err(Failure::Unsupported) => return Ok(None),
            Err(error) => return Err(error),
        }
    }
    Ok(None)
}
