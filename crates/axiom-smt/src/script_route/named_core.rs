use std::collections::HashMap;
use std::rc::Rc;
use std::time::{Duration, Instant};

use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::reader::{SExpr, SExprKind, TokenKind};

const PROBE_WORK_MULTIPLE: u32 = 2;
// A propagation-decided anchor can take less than a scheduler quantum. Give its fresh
// replay useful time; the caller's remaining pass deadline still takes precedence.
#[allow(clippy::disallowed_methods, reason = "L B343")]
const MIN_PROBE_TIME: Duration = Duration::from_millis(100);

pub fn probe_budget(elapsed: Duration) -> Duration {
    elapsed
        .saturating_mul(PROBE_WORK_MULTIPLE)
        .max(MIN_PROBE_TIME)
}

pub(super) struct Names {
    pub entries: Vec<(usize, String)>,
    pub protected: Vec<bool>,
    pub shrinkable: bool,
}

fn atom(form: &SExpr) -> Option<(&str, TokenKind)> {
    match &form.kind {
        SExprKind::Atom(token) => Some((&token.text, token.kind)),
        SExprKind::List(_) => None,
    }
}

pub(super) fn is_assert(form: &SExpr) -> bool {
    matches!(&form.kind, SExprKind::List(items)
        if items.first().and_then(atom).is_some_and(|(head, _)| head == "assert"))
}

fn assertion_name(form: &SExpr) -> Option<String> {
    let SExprKind::List(items) = &form.kind else {
        return None;
    };
    let [head, body] = items.as_slice() else {
        return None;
    };
    let SExprKind::List(annotated) = &body.kind else {
        return None;
    };
    if atom(head)?.0 != "assert" || atom(annotated.first()?)?.0 != "!" {
        return None;
    }
    annotated.get(2..)?.windows(2).find_map(|pair| {
        if atom(&pair[0])? != (":named", TokenKind::Keyword) {
            return None;
        }
        match atom(&pair[1])? {
            (name, TokenKind::SimpleSymbol) => Some(name.to_owned()),
            (name, TokenKind::QuotedSymbol) => Some(format!("|{name}|")),
            _ => None,
        }
    })
}

pub(super) fn names(forms: &[SExpr]) -> Names {
    let entries: Vec<_> = forms
        .iter()
        .enumerate()
        .filter_map(|(at, form)| assertion_name(form).map(|name| (at, name)))
        .collect();
    let mut result = Names {
        protected: vec![false; entries.len()],
        entries,
        shrinkable: true,
    };
    let owners: HashMap<_, _> = result
        .entries
        .iter()
        .enumerate()
        .map(|(ordinal, (at, _))| (*at, ordinal))
        .collect();
    let mut bindings = HashMap::new();
    let mut binding_tokens = std::collections::HashSet::new();
    for (at, form) in forms.iter().enumerate() {
        let mut pending = vec![(form, false)];
        while let Some((node, scoped)) = pending.pop() {
            let SExprKind::List(items) = &node.kind else {
                continue;
            };
            let scoped = scoped
                || atom(items.first().unwrap_or(node)).is_some_and(|(head, _)| {
                    matches!(head, "let" | "forall" | "exists" | "lambda")
                });
            if atom(items.first().unwrap_or(node)).is_some_and(|(head, _)| head == "!") {
                for pair in items.get(2..).unwrap_or_default().windows(2) {
                    if atom(&pair[0]) != Some((":named", TokenKind::Keyword)) {
                        continue;
                    }
                    if scoped {
                        result.shrinkable = false;
                    }
                    let Some((name, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)) =
                        atom(&pair[1])
                    else {
                        result.shrinkable = false;
                        continue;
                    };
                    let Some(&owner) = owners.get(&at) else {
                        result.shrinkable = false;
                        continue;
                    };
                    if bindings.insert(name, owner).is_some() {
                        result.shrinkable = false;
                    }
                    binding_tokens.insert(std::ptr::from_ref(&pair[1]));
                }
            }
            pending.extend(items.iter().map(|item| (item, scoped)));
        }
    }
    for form in forms {
        if let SExprKind::List(items) = &form.kind {
            if atom(items.first().unwrap_or(form)).is_some_and(|(head, _)| {
                matches!(
                    head,
                    "declare-fun" | "declare-const" | "define-fun" | "declare-sort"
                )
            }) && items
                .get(1)
                .and_then(atom)
                .is_some_and(|(name, _)| bindings.contains_key(name))
            {
                result.shrinkable = false;
            }
        }
        let mut pending = vec![form];
        while let Some(node) = pending.pop() {
            match &node.kind {
                SExprKind::List(items) => pending.extend(items),
                SExprKind::Atom(token)
                    if matches!(
                        token.kind,
                        TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
                    ) && !binding_tokens.contains(&std::ptr::from_ref(node)) =>
                {
                    if let Some(&owner) = bindings.get(token.text.as_str()) {
                        result.protected[owner] = true;
                    }
                }
                SExprKind::Atom(_) => {}
            }
        }
    }
    result
}

pub(super) fn selected<'a>(forms: &'a [SExpr], names: &Names, kept: &[bool]) -> Vec<&'a SExpr> {
    let mut next = names.entries.iter().enumerate().peekable();
    forms
        .iter()
        .enumerate()
        .filter_map(|(at, form)| {
            if let Some((ordinal, _)) = next.next_if(|(_, (index, _))| *index == at) {
                (kept[ordinal] || names.protected[ordinal]).then_some(form)
            } else {
                Some(form)
            }
        })
        .collect()
}

pub(super) fn seed(forms: &[SExpr], names: &Names, positions: Option<&[usize]>) -> Vec<bool> {
    let Some(positions) = positions else {
        return vec![true; names.entries.len()];
    };
    let mut source_to_named = Vec::new();
    let mut next = names.entries.iter().enumerate().peekable();
    for (at, form) in forms.iter().enumerate() {
        if is_assert(form) {
            source_to_named.push(
                next.next_if(|(_, (index, _))| *index == at)
                    .map(|(ordinal, _)| ordinal),
            );
        }
    }
    let mut kept = names.protected.clone();
    for &position in positions {
        match source_to_named.get(position) {
            Some(Some(ordinal)) => kept[*ordinal] = true,
            Some(None) => {}
            None => return vec![true; names.entries.len()],
        }
    }
    kept
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Probe {
    CheckedUnsat,
    Sat,
    Inconclusive,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ProbePhase {
    Seed,
    Deletion,
    Final,
}

pub(super) fn release(
    names: &Names,
    first: Vec<bool>,
    limits: &CheckLimits,
    runtime: Option<crate::__runtime::RuntimeResources>,
    mut probe: impl FnMut(&[bool], Rc<CheckControl>, ProbePhase) -> Probe,
) -> Option<Vec<bool>> {
    if !names.shrinkable {
        return None;
    }
    #[allow(clippy::disallowed_methods, reason = "R B344")]
    let started = Instant::now();
    let pass = limits.timeout.map(|budget| budget / 2);
    let control = |budget: Option<std::time::Duration>| {
        Rc::new(CheckControl::with_runtime(
            &CheckLimits {
                timeout: budget,
                ..limits.clone()
            },
            runtime.clone(),
        ))
    };
    #[allow(clippy::disallowed_methods, reason = "R B346")]
    let remaining = || pass.map(|budget| budget.saturating_sub(started.elapsed()));
    let mut kept = first;
    for (ordinal, protected) in names.protected.iter().enumerate() {
        kept[ordinal] |= protected;
    }
    if kept.iter().any(|kept| !kept)
        && probe(&kept, control(remaining()), ProbePhase::Seed) != Probe::CheckedUnsat
    {
        kept.fill(true);
    }
    let pending: Vec<_> = (0..kept.len())
        .filter(|&at| kept[at] && !names.protected[at])
        .collect();
    let mut chunk = (pending.len() / 2).max(1);
    let mut next = 0;
    while next < pending.len() {
        let budget = control(remaining());
        if budget.poll().is_err() {
            break;
        }
        let end = (next + chunk).min(pending.len());
        let dropped = &pending[next..end];
        for &at in dropped {
            kept[at] = false;
        }
        match probe(&kept, budget, ProbePhase::Deletion) {
            Probe::CheckedUnsat => {
                chunk = chunk.saturating_mul(2);
            }
            Probe::Sat | Probe::Inconclusive => {
                for &at in dropped {
                    kept[at] = true;
                }
                if dropped.len() > 1 {
                    chunk = dropped.len() / 2;
                    continue;
                }
            }
        }
        next = end;
    }
    if kept.iter().all(|&kept| kept) {
        return None;
    }
    #[allow(clippy::disallowed_methods, reason = "R B347")]
    let rest = limits
        .timeout
        .map(|budget| budget.saturating_sub(started.elapsed()));
    (probe(&kept, control(rest), ProbePhase::Final) == Probe::CheckedUnsat).then_some(kept)
}

#[cfg(test)]
#[path = "named_core_tests.rs"]
mod tests;
