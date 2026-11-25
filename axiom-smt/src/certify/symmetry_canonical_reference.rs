use super::*;

pub(super) fn canonicalize<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    root: TermRef,
    members: &[TermRef],
    images: &[TermRef],
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    arena: &mut QfUfOrbitCanonicalArenaV1,
    memo: &mut HashMap<TermRef, usize>,
    scratch: &mut QfUfOrbitCanonicalScratchV1<I>,
) -> Result<usize, CertificateError> {
    if let Some(&id) = memo.get(&root) {
        return Ok(id);
    }
    if arena.orbit.is_none() {
        let mut orbit = HashSet::with_capacity_and_hasher(members.len(), Default::default());
        for data in members.iter().filter_map(|&member| term(member)) {
            if let (Operator::Apply(declaration), 0) = (data.operator, data.arguments.len()) {
                let identity = arena.intern(QfUfOrbitCanonicalTermV1::Apply(
                    declaration.index(),
                    Vec::new(),
                ));
                orbit.insert(arena.typed(identity, data.sort)?);
            }
        }
        arena.orbit = Some(orbit);
    }
    scratch.pending.clear();
    scratch.frontier_arguments.clear();
    scratch.pending.push((root, None));
    while let Some((current, expanded)) = scratch.pending.pop() {
        if memo.contains_key(&current) {
            continue;
        }
        let (data, frontier) = if let Some(data) = expanded {
            data
        } else {
            if let Some(image) = image_of(current, members, images) {
                let data = term(image).ok_or(CertificateError::InvalidSymmetryWitness)?;
                let Operator::Apply(declaration) = data.operator else {
                    return Err(CertificateError::InvalidSymmetryWitness);
                };
                if data.arguments.len() != 0 {
                    return Err(CertificateError::InvalidSymmetryWitness);
                }
                let identity = arena.intern(QfUfOrbitCanonicalTermV1::Apply(
                    declaration.index(),
                    Vec::new(),
                ));
                memo.insert(current, arena.typed(identity, data.sort)?);
                continue;
            }
            let data = term(current).ok_or(CertificateError::InvalidSymmetryWitness)?;
            if !matches!(data.operator, Operator::Apply(_) | Operator::Ite)
                && *arena.boolean_sort.get_or_insert(data.sort) != data.sort
            {
                return Err(CertificateError::InvalidSymmetryWitness);
            }
            let frontier = if matches!(data.operator, Operator::And | Operator::Or) {
                Some(associative_leaves(current, data.operator, term, scratch)?)
            } else {
                None
            };
            scratch
                .pending
                .push((current, Some((data.clone(), frontier))));
            let mut push = |argument| {
                if !memo.contains_key(&argument) {
                    scratch.pending.push((argument, None));
                }
            };
            match frontier {
                Some(start) => scratch.frontier_arguments[start..]
                    .iter()
                    .rev()
                    .copied()
                    .for_each(push),
                None => data.arguments.rev().for_each(&mut push),
            }
            continue;
        };
        let resolve = |argument| {
            memo.get(&argument)
                .copied()
                .ok_or(CertificateError::InvalidSymmetryWitness)
        };
        let arguments = match frontier {
            Some(start) => {
                let arguments = scratch.frontier_arguments[start..]
                    .iter()
                    .copied()
                    .map(resolve)
                    .collect::<Result<Vec<_>, _>>()?;
                scratch.frontier_arguments.truncate(start);
                arguments
            }
            None => data.arguments.map(resolve).collect::<Result<Vec<_>, _>>()?,
        };
        let well_sorted = match data.operator {
            Operator::Equal | Operator::Distinct => arguments
                .windows(2)
                .all(|pair| arena.sorts[pair[0]] == arena.sorts[pair[1]]),
            Operator::Not | Operator::And | Operator::Or => arguments
                .iter()
                .all(|&argument| arena.sorts[argument] == Some(data.sort)),
            _ => true,
        };
        if !well_sorted {
            return Err(CertificateError::InvalidSymmetryWitness);
        }
        let canonical = match data.operator {
            Operator::BitVector(_) => {
                return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1)
            }
            Operator::BoolConst(value) if arguments.is_empty() => {
                arena.intern(QfUfOrbitCanonicalTermV1::Bool(value))
            }
            Operator::Apply(declaration) => {
                let constant = arguments.is_empty();
                let identity = arena.intern(QfUfOrbitCanonicalTermV1::Apply(
                    declaration.index(),
                    arguments,
                ));
                // A copy of a member under another term would stay where a permutation moves
                // the member.
                if constant
                    && arena
                        .orbit
                        .as_ref()
                        .is_some_and(|orbit| orbit.contains(&identity))
                {
                    return Err(CertificateError::InvalidSymmetryWitness);
                }
                identity
            }
            Operator::Equal if arguments.len() == 2 => arena.equality(arguments[0], arguments[1]),
            Operator::Distinct if arguments.len() == 2 => {
                let equality = arena.equality(arguments[0], arguments[1]);
                arena.negation(equality)
            }
            Operator::Distinct if arguments.len() > 2 => {
                // Only two truth values exist, so three Boolean arguments cannot be pairwise
                // distinct.
                let pigeonholed = arena.sorts[arguments[0]] == Some(data.sort);
                let mut arguments = arguments;
                arguments.sort_unstable();
                arena.intern(
                    if pigeonholed || arguments.windows(2).any(|pair| pair[0] == pair[1]) {
                        QfUfOrbitCanonicalTermV1::Bool(false)
                    } else {
                        QfUfOrbitCanonicalTermV1::Distinct(arguments)
                    },
                )
            }
            Operator::Not if arguments.len() == 1 => arena.negation(arguments[0]),
            Operator::And if !arguments.is_empty() => {
                let id = arena.associative(QfUfOrbitCanonicalOperatorV1::And, arguments)?;
                memo.insert(current, arena.typed(id, data.sort)?);
                continue;
            }
            Operator::Or if !arguments.is_empty() => {
                let id = arena.associative(QfUfOrbitCanonicalOperatorV1::Or, arguments)?;
                memo.insert(current, arena.typed(id, data.sort)?);
                continue;
            }
            Operator::BoolConst(_)
            | Operator::Equal
            | Operator::Distinct
            | Operator::Not
            | Operator::And
            | Operator::Or
            | Operator::Implies
            | Operator::Xor
            | Operator::Ite => return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1),
        };
        memo.insert(current, arena.typed(canonical, data.sort)?);
    }
    memo.get(&root)
        .copied()
        .ok_or(CertificateError::InvalidSymmetryWitness)
}

fn associative_leaves<I: Clone + DoubleEndedIterator<Item = TermRef> + ExactSizeIterator>(
    root: TermRef,
    operator: Operator,
    term: &impl Fn(TermRef) -> Option<OrbitTerm<I>>,
    scratch: &mut QfUfOrbitCanonicalScratchV1<I>,
) -> Result<usize, CertificateError> {
    let seen = &mut scratch.frontier_seen;
    for visited in scratch.frontier_visited.drain(..) {
        seen.remove(&visited);
    }
    let pending = &mut scratch.frontier_pending;
    pending.clear();
    pending.push(root);
    let start = scratch.frontier_arguments.len();
    while let Some(current) = pending.pop() {
        if !seen.insert(current) {
            continue;
        }
        scratch.frontier_visited.push(current);
        let data = term(current).ok_or(CertificateError::InvalidSymmetryWitness)?;
        if data.operator == operator {
            if data.arguments.len() < 2 {
                return Err(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1);
            }
            pending.extend(data.arguments);
        } else {
            scratch.frontier_arguments.push(current);
        }
    }
    Ok(start)
}

type QfUfOrbitCanonicalPendingV1<I> = (TermRef, Option<(OrbitTerm<I>, Option<usize>)>);

pub(super) struct QfUfOrbitCanonicalScratchV1<I> {
    pending: Vec<QfUfOrbitCanonicalPendingV1<I>>,
    frontier_arguments: Vec<TermRef>,
    frontier_pending: Vec<TermRef>,
    frontier_seen: HashSet<TermRef>,
    frontier_visited: Vec<TermRef>,
}

impl<I> Default for QfUfOrbitCanonicalScratchV1<I> {
    fn default() -> Self {
        Self {
            pending: Vec::new(),
            frontier_arguments: Vec::new(),
            frontier_pending: Vec::new(),
            frontier_seen: HashSet::default(),
            frontier_visited: Vec::new(),
        }
    }
}
