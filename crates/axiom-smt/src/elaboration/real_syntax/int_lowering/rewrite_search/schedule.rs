use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};

pub(super) const INITIAL_WORK: usize = 1 << 16;

/// The preparation slice past which the race stops alternating: the
/// original's work grows dearer per unit as its search deepens, so its doubled
/// slices come to outlast a preparation that would finish in a few seconds.
const COMMITTED_WORK: usize = 1 << 20;

/// The time the rewritten arm's committed turn may spend preparing.
#[allow(
    clippy::disallowed_methods,
    reason = "L: fixed finite-ite preparation ceiling; parent deadlines and work limits still apply"
)]
const PREPARATION_TIME: Duration = Duration::from_secs(8);

#[derive(Debug, Eq, PartialEq)]
pub(super) enum Slice<T> {
    Complete(T),
    Refused,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum Winner<A, B> {
    Rewritten(A),
    Original(B),
    Refused,
}

#[cfg(test)]
pub(super) fn race<A, B>(
    parent: &Rc<CheckControl>,
    rewritten: impl FnMut(Rc<CheckControl>) -> Slice<A>,
    original: impl FnMut(Rc<CheckControl>) -> Slice<B>,
) -> Result<Winner<A, B>, StopReason> {
    race_with_slice(parent, rewritten, original, INITIAL_WORK)
}

fn next_slice(work: usize) -> usize {
    work.saturating_mul(2).max(1)
}

#[cfg(test)]
pub(super) fn race_with_slice<A, B>(
    parent: &Rc<CheckControl>,
    mut rewritten: impl FnMut(Rc<CheckControl>) -> Slice<A>,
    original: impl FnMut(Rc<CheckControl>) -> Slice<B>,
    work: usize,
) -> Result<Winner<A, B>, StopReason> {
    race_with_stage_slices(parent, |_, search| rewritten(search), original, work, work)
}

pub(super) fn race_with_stage_slices<A, B>(
    parent: &Rc<CheckControl>,
    mut rewritten: impl FnMut(Rc<CheckControl>, Rc<CheckControl>) -> Slice<A>,
    mut original: impl FnMut(Rc<CheckControl>) -> Slice<B>,
    mut preparation_work: usize,
    mut search_work: usize,
) -> Result<Winner<A, B>, StopReason> {
    loop {
        parent.poll()?;
        if preparation_work > COMMITTED_WORK {
            return committed(parent, rewritten, original);
        }
        let preparation = Rc::new(parent.within_work(preparation_work));
        let search = Rc::new(parent.within_work(search_work));
        let result = rewritten(preparation.clone(), search.clone());
        parent.poll()?;
        parent.propagate_stop(&preparation)?;
        parent.propagate_stop(&search)?;
        match result {
            Slice::Complete(answer) => return Ok(Winner::Rewritten(answer)),
            Slice::Refused if preparation.work_stopped() || search.work_stopped() => {}
            Slice::Refused => {
                parent.poll()?;
                let result = original(parent.clone());
                parent.poll()?;
                return match result {
                    Slice::Complete(answer) => Ok(Winner::Original(answer)),
                    Slice::Refused => Ok(Winner::Refused),
                };
            }
        }
        preparation_work = next_slice(preparation_work);
        parent.poll()?;
        let child = Rc::new(parent.within_work(preparation_work));
        let result = original(child.clone());
        parent.poll()?;
        parent.propagate_stop(&child)?;
        match result {
            Slice::Complete(answer) => return Ok(Winner::Original(answer)),
            Slice::Refused if child.work_stopped() => {}
            Slice::Refused => {
                parent.poll()?;
                let result = rewritten(parent.clone(), parent.clone());
                parent.poll()?;
                return match result {
                    Slice::Complete(answer) => Ok(Winner::Rewritten(answer)),
                    Slice::Refused => Ok(Winner::Refused),
                };
            }
        }
        preparation_work = next_slice(preparation_work);
        search_work = next_slice(next_slice(search_work));
    }
}

/// The rewritten arm's last turn: it prepares within `PREPARATION_TIME` and
/// searches with the parent's whole budget; the original takes over only if
/// the rewritten arm refuses.
fn committed<A, B>(
    parent: &Rc<CheckControl>,
    mut rewritten: impl FnMut(Rc<CheckControl>, Rc<CheckControl>) -> Slice<A>,
    mut original: impl FnMut(Rc<CheckControl>) -> Slice<B>,
) -> Result<Winner<A, B>, StopReason> {
    let preparation = Rc::new(parent.within(PREPARATION_TIME));
    let result = rewritten(preparation.clone(), parent.clone());
    parent.poll()?;
    parent.propagate_stop(&preparation)?;
    if let Slice::Complete(answer) = result {
        return Ok(Winner::Rewritten(answer));
    }
    let result = original(parent.clone());
    parent.poll()?;
    Ok(match result {
        Slice::Complete(answer) => Winner::Original(answer),
        Slice::Refused => Winner::Refused,
    })
}

#[cfg(test)]
#[path = "schedule_tests.rs"]
mod tests;
