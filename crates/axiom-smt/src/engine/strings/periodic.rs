use super::super::form::Form;
use super::super::script::Lowered;
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::regular_language::CodePoint;

#[path = "periodic_cert.rs"]
mod cert;

const WORK: usize = 262_144;
const NODES: usize = 16_384;

pub(super) fn refute(lowered: &Lowered, control: &CheckControl) -> Option<cert::Checked> {
    let local = control.within_work(WORK);
    let result = discover(lowered, &local);
    control.propagate_stop(&local).ok()?;
    result
}

fn discover(lowered: &Lowered, control: &CheckControl) -> Option<cert::Checked> {
    let mut pending: Vec<_> = lowered
        .assertions
        .iter()
        .enumerate()
        .map(|(index, form)| (form, vec![index]))
        .collect();
    let mut powers = FxHashMap::<Vec<CodePoint>, Vec<Vec<usize>>>::default();
    let mut conflicts = Vec::new();
    let mut nodes = 0;
    while let Some((form, path)) = pending.pop() {
        control.poll().ok()?;
        nodes += 1;
        if nodes > NODES || path.len() > super::super::script::MAX_NESTING {
            return None;
        }
        match (form.head(), form.args()) {
            (Some("and"), Some(args)) => {
                for (index, child) in args.iter().enumerate() {
                    let mut path = path.clone();
                    path.push(index);
                    pending.push((child, path));
                }
            }
            (Some("str.in_re"), Some([Form::Sym(_), regex])) => {
                if let (Some("re.*"), Some([base])) = (regex.head(), regex.args()) {
                    if let (Some("str.to_re"), Some([Form::Str(word)])) = (base.head(), base.args())
                    {
                        if !word.is_empty() {
                            powers.entry(word.clone()).or_default().push(path);
                        }
                    }
                }
            }
            (Some("not" | "distinct"), _) => conflicts.push(path),
            _ => {}
        }
    }
    for conflict in conflicts {
        for memberships in powers.values() {
            control.poll().ok()?;
            let proof = cert::Proof {
                conflict: conflict.clone(),
                memberships: memberships.clone(),
            };
            if let Some(checked) = cert::check(lowered, &proof, control) {
                return Some(checked);
            }
        }
    }
    None
}

#[cfg(test)]
#[path = "periodic_tests.rs"]
mod tests;
