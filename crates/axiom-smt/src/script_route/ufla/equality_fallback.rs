use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::reader::{SExpr, Syntax};

use super::super::{equality, Decision, ScriptDriver};

#[cfg(test)]
thread_local! {
    static CALLS: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
pub(super) fn count_calls<T>(run: impl FnOnce() -> T) -> (T, usize) {
    CALLS.with(|calls| {
        assert!(calls.replace(Some(0)).is_none());
        let result = run();
        (
            result,
            calls.replace(None).expect("call observation is active"),
        )
    })
}

pub(super) fn refuted(logic: &str, levels: &[Vec<SExpr>], control: &Rc<CheckControl>) -> bool {
    #[cfg(test)]
    CALLS.with(|calls| {
        if let Some(count) = calls.get() {
            calls.set(Some(count + 1));
        }
    });
    if control.poll().is_err() {
        return false;
    }
    let Some(mut driver) = equality::Driver::new(logic) else {
        return false;
    };
    for (index, level) in levels.iter().enumerate() {
        if index != 0 && !matches!(driver.push(Some(1)), Some(Ok(()))) {
            return false;
        }
        for command in level {
            if driver
                .command(Syntax::from_tree(command).root(), control)
                .is_err()
            {
                return false;
            }
        }
    }
    matches!(driver.check(control.clone()), Ok(Decision::Unsat)) && control.poll().is_ok()
}

#[cfg(test)]
mod tests;
