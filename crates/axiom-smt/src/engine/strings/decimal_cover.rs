//! Propose a small subset of decimal constraints for independent exhaustive
//! checking. The proposal supplies assertion indices only. It cannot restrict
//! the lengths or the character classes visited by the checker.
use super::super::script;
use super::{CheckControl, Form, Lowered};
#[path = "decimal_cover_check.rs"]
mod check;
#[cfg(test)]
#[path = "decimal_cover_tests.rs"]
mod tests;

pub(super) fn refute(lowered: &Lowered, control: &CheckControl) -> Option<check::Checked> {
    if !(1..=2).contains(&lowered.declarations.len()) || lowered.assertions.len() > 128 {
        return None;
    }
    let mut indices = Vec::new();
    let mut nodes = 0usize;
    let mut conversion = false;
    let mut position = false;
    for (i, form) in lowered.assertions.iter().enumerate() {
        control.poll().ok()?;
        let start = nodes;
        let mut pending = vec![form];
        while let Some(item) = pending.pop() {
            nodes += 1;
            if nodes > 16384 {
                return None;
            }
            match item.head() {
                Some("str.to_int") => conversion = true,
                Some("str.at" | "str.substr") => position = true,
                _ => {}
            }
            if let Some(args) = item.args() {
                pending.extend(args);
            }
        }
        if script::nesting(form) > 32 {
            continue;
        }
        indices.push((nodes - start, i));
    }
    if !conversion || !position {
        return None;
    }
    indices.sort_unstable();
    let proof = indices.into_iter().map(|(_, i)| i).collect::<Vec<_>>();
    let local = control.within_work(1_000_000);
    let result = check::verify(lowered, &proof, &local);
    control.propagate_stop(&local).ok()?;
    result
}
