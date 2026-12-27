//! Bounded positive membership evidence over the evaluator's own word and regex.

use std::mem::size_of;

use super::{check_stop, MembershipRun, Meter, Node, Re, RegexBudget, RegexError};
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::exact::ExactInteger;

// One relation row occupies one machine word below this length.
const EXACT_LENGTH: usize = u64::BITS as usize - 1;
// Bounds proof storage independently of a caller's unbounded work allowance.
const MAX_ENTRIES: usize = 1 << 20;

#[derive(Clone, Debug)]
pub(super) enum Entry {
    Empty,
    Leaf,
    Exact,
    Union(usize),
    Concat(Vec<usize>),
    Repeat(Vec<usize>),
    Inter,
}

#[derive(Clone, Debug)]
pub(super) struct Witness {
    pub(super) entries: Vec<Entry>,
}

#[derive(Clone, Copy, Default)]
struct Facts {
    nullable: bool,
    minimum: usize,
}

fn exhausted() -> RegexError {
    super::RegexError::Incomplete {
        operation: super::RegexOperation::Membership,
        bound: super::RegexBound::MemoEntries,
    }
}

fn digits(n: &ExactInteger) -> Result<usize, RegexError> {
    usize::try_from(n.significant_bits().div_ceil(8))
        .ok()
        .and_then(|n| n.checked_mul(3))
        .map(|n| n.max(1))
        .ok_or_else(exhausted)
}

fn arity(node: &Node) -> usize {
    match node {
        Node::Concat(children) | Node::Union(children) | Node::Inter(children) => children.len(),
        Node::None | Node::All | Node::AllChar | Node::Range(_, _) | Node::ToRe(_) => 0,
        Node::Diff(_, _) => 2,
        _ => 1,
    }
}

fn charge_counts(node: &Node, meter: &mut Meter) -> Result<(), RegexError> {
    let units = match node {
        Node::Pow(_, n) => digits(n)?,
        Node::Loop(_, lo, hi) => digits(lo)?.checked_add(digits(hi)?).ok_or_else(exhausted)?,
        _ => 0,
    };
    // Covers comparisons, conversion, subtraction and count-payload temporaries.
    meter.charge(units.checked_mul(8).ok_or_else(exhausted)?)
}

fn charge_table(re: &Re, meter: &mut Meter, control: &CheckControl) -> Result<(), RegexError> {
    meter.charge(re.nodes.len())?;
    for node in &re.nodes {
        check_stop(control)?;
        meter.charge(
            arity(node)
                .checked_mul(4 * size_of::<u32>() + 8)
                .ok_or_else(exhausted)?,
        )?;
        charge_counts(node, meter)?;
    }
    Ok(())
}

fn facts(
    re: &Re,
    root: u32,
    length: usize,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<(Vec<Facts>, usize), RegexError> {
    if usize::try_from(root).map_or(true, |n| n >= re.nodes.len()) {
        return Err(RegexError::Invalid(super::RegexInvalid::ChildNotLower));
    }
    let slots = re.nodes.len();
    meter.charge(
        slots
            .checked_mul(size_of::<Facts>() + 4 * size_of::<usize>() + 1)
            .ok_or_else(exhausted)?,
    )?;
    charge_table(re, meter, control)?;
    let order = re.reachable(root, control)?;
    let mut out = vec![Facts::default(); slots];
    let cap = length.checked_add(1).ok_or_else(exhausted)?;
    for &id in &order {
        check_stop(control)?;
        let node = &re.nodes[id as usize];
        meter.charge(1 + arity(node))?;
        let get = |id: &u32| out[*id as usize];
        let value = match node {
            Node::None => Facts {
                nullable: false,
                minimum: cap,
            },
            Node::All => Facts {
                nullable: true,
                minimum: 0,
            },
            Node::AllChar => Facts {
                nullable: false,
                minimum: 1,
            },
            Node::Range(_, _) => Facts {
                nullable: false,
                minimum: 1,
            },
            Node::ToRe(word) => Facts {
                nullable: word.is_empty(),
                minimum: word.len().min(cap),
            },
            Node::Union(children) => Facts {
                nullable: children.iter().any(|c| get(c).nullable),
                minimum: children.iter().map(|c| get(c).minimum).min().unwrap_or(cap),
            },
            Node::Inter(children) => Facts {
                nullable: children.iter().all(|c| get(c).nullable),
                minimum: children.iter().map(|c| get(c).minimum).max().unwrap_or(0),
            },
            Node::Concat(children) => Facts {
                nullable: children.iter().all(|c| get(c).nullable),
                minimum: children
                    .iter()
                    .fold(0usize, |n, c| n.saturating_add(get(c).minimum).min(cap)),
            },
            Node::Comp(child) => Facts {
                nullable: !get(child).nullable,
                minimum: usize::from(get(child).nullable),
            },
            Node::Diff(a, b) => Facts {
                nullable: get(a).nullable && !get(b).nullable,
                minimum: get(a).minimum,
            },
            Node::Star(_) | Node::Opt(_) => Facts {
                nullable: true,
                minimum: 0,
            },
            Node::Plus(child) => get(child),
            Node::Pow(child, count) => {
                meter.charge(digits(count)?)?;
                let base = get(child);
                Facts {
                    nullable: !count.is_negative()
                        && (*count == ExactInteger::from(0) || base.nullable),
                    minimum: if base.minimum == 0 {
                        0
                    } else {
                        count
                            .as_small()
                            .and_then(|n| usize::try_from(n).ok())
                            .map_or(cap, |n| n.saturating_mul(base.minimum).min(cap))
                    },
                }
            }
            Node::Loop(child, lo, hi) => {
                meter.charge(digits(lo)?.checked_add(digits(hi)?).ok_or_else(exhausted)?)?;
                let base = get(child);
                let valid = !hi.is_negative() && lo <= hi;
                Facts {
                    nullable: valid && (lo <= &ExactInteger::from(0) || base.nullable),
                    minimum: if !valid {
                        cap
                    } else if lo.is_negative() || base.minimum == 0 {
                        0
                    } else {
                        lo.as_small()
                            .and_then(|n| usize::try_from(n).ok())
                            .map_or(cap, |n| n.saturating_mul(base.minimum).min(cap))
                    },
                }
            }
        };
        out[id as usize] = value;
    }
    Ok((out, order.len()))
}

fn exact(
    re: &Re,
    root: u32,
    word: &Word,
    span: std::ops::Range<usize>,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<bool, RegexError> {
    if root as usize >= re.nodes.len() {
        return Err(RegexError::Invalid(super::RegexInvalid::ChildNotLower));
    }
    // Discovery, parent counters and relation slots use the root's index prefix.
    meter.charge(
        (root as usize + 1)
            .checked_mul(size_of::<[usize; 8]>())
            .ok_or_else(exhausted)?,
    )?;
    let mut seen = vec![false; root as usize + 1];
    let mut pending = vec![root];
    seen[root as usize] = true;
    let mut work = 0usize;
    while let Some(id) = pending.pop() {
        check_stop(control)?;
        let node = &re.nodes[id as usize];
        meter.charge(1)?;
        meter.charge(
            arity(node)
                .checked_mul(4 * size_of::<u32>() + 8)
                .ok_or_else(exhausted)?,
        )?;
        charge_counts(node, meter)?;
        work = work
            .checked_add(re.node_work(id, span.len()).ok_or_else(exhausted)?)
            .ok_or_else(exhausted)?;
        let mut visit = |child: u32| -> Result<(), RegexError> {
            check_stop(control)?;
            if child >= id {
                return Err(RegexError::Invalid(super::RegexInvalid::ChildNotLower));
            }
            if !seen[child as usize] {
                seen[child as usize] = true;
                pending.push(child);
            }
            Ok(())
        };
        match node {
            Node::Concat(children) | Node::Union(children) | Node::Inter(children) => {
                for &child in children {
                    visit(child)?;
                }
            }
            Node::Diff(a, b) => {
                visit(*a)?;
                visit(*b)?;
            }
            Node::Star(child)
            | Node::Plus(child)
            | Node::Opt(child)
            | Node::Comp(child)
            | Node::Pow(child, _)
            | Node::Loop(child, _, _) => visit(*child)?,
            _ => {}
        }
    }
    let whole = span.start == 0 && span.end == word.len();
    let copying = if whole {
        0
    } else {
        span.len()
            .checked_mul(size_of::<u32>())
            .ok_or_else(exhausted)?
    };
    meter.charge(work.checked_add(copying).ok_or_else(exhausted)?)?;
    if whole {
        re.membership(root, word, &RegexBudget::new(work), control)
    } else {
        let subword = Word::from(&word.points()[span]);
        re.membership(root, &subword, &RegexBudget::new(work), control)
    }
}

fn exact_if_fits(
    re: &Re,
    root: u32,
    word: &Word,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<Option<bool>, RegexError> {
    if root as usize >= re.nodes.len() {
        return Err(RegexError::Invalid(super::RegexInvalid::ChildNotLower));
    }
    if re
        .node_work(root, word.len())
        .is_none_or(|work| work > meter.left)
    {
        return Ok(None);
    }
    match exact(re, root, word, 0..word.len(), meter, control) {
        Ok(member) => Ok(Some(member)),
        Err(RegexError::Incomplete { .. }) => Ok(None),
        Err(error) => Err(error),
    }
}

#[derive(Clone, Copy)]
struct BuildOptions {
    limit: usize,
    exact_length: usize,
}
impl BuildOptions {
    fn new(limit: usize) -> Self {
        Self {
            limit,
            exact_length: EXACT_LENGTH,
        }
    }
}

fn entry_size(entry: &Entry) -> Result<usize, RegexError> {
    let cuts = match entry {
        Entry::Concat(cuts) | Entry::Repeat(cuts) => cuts.capacity(),
        _ => 0,
    };
    size_of::<Entry>()
        .checked_add(cuts.checked_mul(size_of::<usize>()).ok_or_else(exhausted)?)
        .and_then(|n| n.checked_add(1))
        .ok_or_else(exhausted)
}

fn entry_limit(length: usize, nodes: usize) -> Result<usize, RegexError> {
    length
        .checked_add(1)
        .and_then(|n| n.checked_mul(nodes))
        .and_then(|n| n.checked_mul(2))
        .map(|n| n.min(MAX_ENTRIES))
        .ok_or_else(exhausted)
}

fn push_tasks(
    pending: &mut Vec<(u32, usize, usize)>,
    tasks: impl IntoIterator<Item = (u32, usize, usize)>,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<(), RegexError> {
    for task in tasks {
        check_stop(control)?;
        meter.charge(2 * size_of::<(u32, usize, usize)>() + 1)?;
        pending.push(task);
    }
    Ok(())
}

fn room(used: usize, pending: usize, children: usize, cuts: usize, limit: usize) -> bool {
    used.checked_add(1)
        .and_then(|n| n.checked_add(pending))
        .and_then(|n| n.checked_add(children))
        .and_then(|n| n.checked_add(cuts))
        .is_some_and(|n| n <= limit)
}

// The builder uses equal-width pieces for a long counted repeat. If
// assigning it all the slack would fail that check, try a short Boolean
// expression whose minimum is only a lower bound. Its assigned slice is
// checked exactly.
fn elastic_child(
    re: &Re,
    children: &[u32],
    properties: &[Facts],
    slack: usize,
    exact_length: usize,
) -> Option<usize> {
    let (index, &longest) = children
        .iter()
        .enumerate()
        .max_by_key(|(_, c)| properties[**c as usize].minimum)?;
    let width = properties[longest as usize].minimum + slack;
    if slack == 0 || width <= exact_length {
        return Some(index);
    }
    let count = match &re.nodes[longest as usize] {
        Node::Pow(_, n) | Node::Loop(_, n, _) => n.as_small().and_then(|n| usize::try_from(n).ok()),
        _ => None,
    };
    if count.is_some_and(|k| k > 1 && !width.is_multiple_of(k)) {
        return children.iter().position(|&child| {
            properties[child as usize].minimum + slack <= exact_length
                && matches!(
                    re.nodes[child as usize],
                    Node::Inter(_) | Node::Diff(..) | Node::Comp(_)
                )
        });
    }
    Some(index)
}

fn build(
    re: &Re,
    root: u32,
    word: &Word,
    properties: &[Facts],
    options: BuildOptions,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<Option<Witness>, RegexError> {
    let limit = options.limit;
    meter.charge(4 * size_of::<(u32, usize, usize)>())?;
    let mut pending = Vec::new();
    push_tasks(&mut pending, [(root, 0, word.len())], meter, control)?;
    meter.charge(4 * size_of::<Entry>())?;
    let mut entries = Vec::new();
    let mut used = 0usize;
    while let Some((id, start, end)) = pending.pop() {
        check_stop(control)?;
        if used >= limit {
            return Ok(None);
        }
        let node = &re.nodes[id as usize];
        charge_counts(node, meter)?;
        meter.charge(
            arity(node)
                .checked_mul(4)
                .and_then(|n| n.checked_add(1))
                .ok_or_else(exhausted)?,
        )?;
        let span = end - start;
        let entry = if span == 0 {
            if !properties[id as usize].nullable {
                return Ok(None);
            }
            Entry::Empty
        } else if span <= options.exact_length
            && !matches!(
                node,
                Node::ToRe(_) | Node::All | Node::AllChar | Node::Range(_, _)
            )
        {
            if !exact(re, id, word, start..end, meter, control)? {
                return Ok(None);
            }
            Entry::Exact
        } else {
            match node {
                Node::None => return Ok(None),
                Node::All | Node::AllChar | Node::Range(_, _) | Node::ToRe(_) => Entry::Leaf,
                Node::Comp(_) | Node::Diff(_, _) => return Ok(None),
                Node::Union(children) => {
                    if !room(used, pending.len(), 1, 0, limit) {
                        return Ok(None);
                    }
                    let Some((arm, &child)) = children
                        .iter()
                        .enumerate()
                        .min_by_key(|(_, c)| properties[**c as usize].minimum)
                    else {
                        return Ok(None);
                    };
                    push_tasks(&mut pending, [(child, start, end)], meter, control)?;
                    Entry::Union(arm)
                }
                Node::Inter(children) => {
                    if !room(used, pending.len(), children.len(), 0, limit) {
                        return Ok(None);
                    }
                    push_tasks(
                        &mut pending,
                        children.iter().rev().map(|&c| (c, start, end)),
                        meter,
                        control,
                    )?;
                    Entry::Inter
                }
                Node::Concat(children) => {
                    if !room(
                        used,
                        pending.len(),
                        children.len(),
                        children.len().checked_add(1).ok_or_else(exhausted)?,
                        limit,
                    ) {
                        return Ok(None);
                    }
                    let sum = children.iter().try_fold(0usize, |n, c| {
                        n.checked_add(properties[*c as usize].minimum)
                    });
                    let Some(sum) = sum.filter(|&n| n <= span) else {
                        return Ok(None);
                    };
                    let Some(elastic) =
                        elastic_child(re, children, properties, span - sum, options.exact_length)
                    else {
                        return Ok(None);
                    };
                    meter.charge(
                        (children.len() + 1)
                            .checked_mul(2 * size_of::<usize>())
                            .ok_or_else(exhausted)?,
                    )?;
                    let mut cuts = vec![start];
                    let mut at = start;
                    for (index, &child) in children.iter().enumerate() {
                        check_stop(control)?;
                        at += properties[child as usize].minimum
                            + if index == elastic { span - sum } else { 0 };
                        cuts.push(at);
                    }
                    push_tasks(
                        &mut pending,
                        children
                            .iter()
                            .zip(cuts.windows(2))
                            .rev()
                            .map(|(&c, w)| (c, w[0], w[1])),
                        meter,
                        control,
                    )?;
                    Entry::Concat(cuts)
                }
                Node::Star(child)
                | Node::Plus(child)
                | Node::Opt(child)
                | Node::Pow(child, _)
                | Node::Loop(child, _, _) => {
                    let count = match node {
                        Node::Pow(_, n) | Node::Loop(_, n, _)
                            if !n.is_negative() && *n != ExactInteger::from(0) =>
                        {
                            n.as_small()
                                .and_then(|n| usize::try_from(n).ok())
                                .unwrap_or(1)
                        }
                        Node::Opt(_) => 1,
                        _ => span / properties[*child as usize].minimum.max(1),
                    }
                    .max(1);
                    if count > span
                        || count > limit.saturating_sub(used)
                        || !span.is_multiple_of(count)
                    {
                        return Ok(None);
                    }
                    meter.charge(
                        (count + 1)
                            .checked_mul(size_of::<usize>())
                            .ok_or_else(exhausted)?,
                    )?;
                    if !room(
                        used,
                        pending.len(),
                        count,
                        count.checked_add(1).ok_or_else(exhausted)?,
                        limit,
                    ) {
                        return Ok(None);
                    }
                    let width = span / count;
                    let mut cuts = Vec::with_capacity(count + 1);
                    for n in 0..=count {
                        check_stop(control)?;
                        cuts.push(start + n * width);
                    }
                    push_tasks(
                        &mut pending,
                        cuts.windows(2).rev().map(|w| (*child, w[0], w[1])),
                        meter,
                        control,
                    )?;
                    Entry::Repeat(cuts)
                }
            }
        };
        used = used
            .checked_add(match &entry {
                Entry::Concat(c) | Entry::Repeat(c) => 1 + c.len(),
                _ => 1,
            })
            .ok_or_else(exhausted)?;
        if used > limit {
            return Ok(None);
        }
        meter.charge(entry_size(&entry)?.checked_mul(2).ok_or_else(exhausted)?)?;
        entries.push(entry);
    }
    Ok(Some(Witness { entries }))
}

fn verify(
    re: &Re,
    root: u32,
    word: &Word,
    witness: &Witness,
    meter: &mut Meter,
    control: &CheckControl,
) -> Result<bool, RegexError> {
    let (properties, nodes) = facts(re, root, word.len(), meter, control)?;
    let limit = entry_limit(word.len(), nodes)?;
    meter.charge(
        witness
            .entries
            .capacity()
            .checked_mul(size_of::<Entry>())
            .ok_or_else(exhausted)?,
    )?;
    let mut total = 0usize;
    for entry in &witness.entries {
        check_stop(control)?;
        meter.charge(entry_size(entry)?)?;
        total = total
            .checked_add(match entry {
                Entry::Concat(c) | Entry::Repeat(c) => 1 + c.len(),
                _ => 1,
            })
            .ok_or_else(exhausted)?;
        if total > limit {
            return Ok(false);
        }
    }
    meter.charge(4 * size_of::<(u32, usize, usize)>())?;
    let mut pending = Vec::new();
    push_tasks(&mut pending, [(root, 0, word.len())], meter, control)?;
    for (position, entry) in witness.entries.iter().enumerate() {
        check_stop(control)?;
        let Some((id, start, end)) = pending.pop() else {
            return Ok(false);
        };
        let Some(points) = word.points().get(start..end) else {
            return Ok(false);
        };
        let node = &re.nodes[id as usize];
        charge_counts(node, meter)?;
        if points.is_empty() {
            if !matches!(entry, Entry::Empty) || !properties[id as usize].nullable {
                return Ok(false);
            }
            continue;
        }
        let children = match (node, entry) {
            (Node::Inter(c) | Node::Concat(c), _) => c.len(),
            (Node::Union(_), Entry::Union(_)) => 1,
            (_, Entry::Repeat(cuts)) => cuts.len().saturating_sub(1),
            _ => 0,
        };
        if !matches!(entry, Entry::Exact)
            && pending
                .len()
                .checked_add(children)
                .is_none_or(|n| n > witness.entries.len() - position - 1)
        {
            return Ok(false);
        }
        match (node, entry) {
            (_, Entry::Exact) => {
                if !exact(re, id, word, start..end, meter, control)? {
                    return Ok(false);
                }
            }
            (Node::All, Entry::Leaf) => {}
            (Node::AllChar, Entry::Leaf) if points.len() == 1 => {}
            (Node::Range(lo, hi), Entry::Leaf)
                if points.len() == 1
                    && lo.len() == 1
                    && hi.len() == 1
                    && lo.points()[0] <= points[0]
                    && points[0] <= hi.points()[0] => {}
            (Node::ToRe(literal), Entry::Leaf) => {
                meter.charge(literal.len().checked_add(1).ok_or_else(exhausted)?)?;
                if literal.points() != points {
                    return Ok(false);
                }
            }
            (Node::Union(children), Entry::Union(arm)) => {
                let Some(&child) = children.get(*arm) else {
                    return Ok(false);
                };
                push_tasks(&mut pending, [(child, start, end)], meter, control)?;
            }
            (Node::Inter(children), Entry::Inter) => {
                push_tasks(
                    &mut pending,
                    children.iter().rev().map(|&c| (c, start, end)),
                    meter,
                    control,
                )?;
            }
            (Node::Concat(children), Entry::Concat(cuts)) => {
                if cuts.len() != children.len() + 1
                    || cuts.first() != Some(&start)
                    || cuts.last() != Some(&end)
                    || cuts.windows(2).any(|w| w[0] > w[1])
                {
                    return Ok(false);
                }
                push_tasks(
                    &mut pending,
                    children
                        .iter()
                        .zip(cuts.windows(2))
                        .rev()
                        .map(|(&c, w)| (c, w[0], w[1])),
                    meter,
                    control,
                )?;
            }
            (
                Node::Star(child)
                | Node::Plus(child)
                | Node::Opt(child)
                | Node::Pow(child, _)
                | Node::Loop(child, _, _),
                Entry::Repeat(cuts),
            ) => {
                if cuts.len() < 2
                    || cuts.first() != Some(&start)
                    || cuts.last() != Some(&end)
                    || cuts.windows(2).any(|w| w[0] >= w[1])
                {
                    return Ok(false);
                }
                match node {
                    Node::Pow(_, n) => meter.charge(digits(n)?)?,
                    Node::Loop(_, lo, hi) => {
                        meter.charge(digits(lo)?.checked_add(digits(hi)?).ok_or_else(exhausted)?)?
                    }
                    _ => {}
                }
                let count = i64::try_from(cuts.len() - 1)
                    .map(ExactInteger::from)
                    .map_err(|_| exhausted())?;
                let valid = match node {
                    Node::Star(_) | Node::Plus(_) => true,
                    Node::Opt(_) => count == ExactInteger::from(1),
                    Node::Pow(_, n) => {
                        !n.is_negative()
                            && &count <= n
                            && (&count == n || properties[*child as usize].nullable)
                    }
                    Node::Loop(_, lo, hi) => {
                        !hi.is_negative()
                            && lo <= hi
                            && &count <= hi
                            && (&count >= lo || properties[*child as usize].nullable)
                    }
                    _ => false,
                };
                if !valid {
                    return Ok(false);
                }
                push_tasks(
                    &mut pending,
                    cuts.windows(2).rev().map(|w| (*child, w[0], w[1])),
                    meter,
                    control,
                )?;
            }
            _ => return Ok(false),
        }
    }
    Ok(pending.is_empty())
}

impl Re {
    #[cfg(test)]
    pub(crate) fn produced_witness_verifies(
        &self,
        root: u32,
        word: &Word,
        control: &CheckControl,
    ) -> Result<bool, RegexError> {
        let mut meter = Meter { left: usize::MAX };
        let (properties, nodes) = facts(self, root, word.len(), &mut meter, control)?;
        let limit = entry_limit(word.len(), nodes)?;
        match build(
            self,
            root,
            word,
            &properties,
            BuildOptions::new(limit),
            &mut meter,
            control,
        )? {
            Some(witness) => verify(self, root, word, &witness, &mut meter, control),
            None => Ok(false),
        }
    }

    #[cfg(test)]
    pub(crate) fn structural_witness_result(
        &self,
        root: u32,
        word: &Word,
        exact_length: usize,
        control: &CheckControl,
    ) -> Result<(bool, [bool; 4]), RegexError> {
        let mut meter = Meter { left: usize::MAX };
        let (properties, nodes) = facts(self, root, word.len(), &mut meter, control)?;
        let options = BuildOptions {
            limit: entry_limit(word.len(), nodes)?,
            exact_length,
        };
        let Some(witness) = build(self, root, word, &properties, options, &mut meter, control)?
        else {
            return Ok((false, [false; 4]));
        };
        let mut kinds = [false; 4];
        for entry in &witness.entries {
            match entry {
                Entry::Concat(_) => kinds[0] = true,
                Entry::Repeat(_) => kinds[1] = true,
                Entry::Union(_) => kinds[2] = true,
                Entry::Inter => kinds[3] = true,
                _ => {}
            }
        }
        Ok((
            verify(self, root, word, &witness, &mut meter, control)?,
            kinds,
        ))
    }

    pub(crate) fn membership_with_evidence(
        &self,
        root: u32,
        word: &Word,
        budget: RegexBudget,
        control: &CheckControl,
    ) -> Result<MembershipRun, RegexError> {
        check_stop(control)?;
        let mut meter = Meter {
            left: budget.max_entries,
        };
        let member = if let Some(member) = exact_if_fits(self, root, word, &mut meter, control)? {
            member
        } else {
            let (properties, nodes) = facts(self, root, word.len(), &mut meter, control)?;
            let limit = entry_limit(word.len(), nodes)?;
            let evidence = build(
                self,
                root,
                word,
                &properties,
                BuildOptions::new(limit),
                &mut meter,
                control,
            )?;
            match evidence {
                Some(witness) if verify(self, root, word, &witness, &mut meter, control)? => true,
                _ => exact(self, root, word, 0..word.len(), &mut meter, control)?,
            }
        };
        Ok(MembershipRun {
            member,
            work: budget.max_entries - meter.left,
            held: 0,
        })
    }
}

#[cfg(test)]
#[path = "regex_membership_witness_tests.rs"]
mod tests;
