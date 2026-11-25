use super::CheckControl;
use std::cell::Cell;
use std::rc::Rc;

const PROPAGATION_SHARE_NUMERATOR: u128 = 2;
const PROPAGATION_SHARE_DENOMINATOR: u128 = 5;

#[derive(Default)]
pub(crate) struct DifferenceSession {
    checks: u64,
    useful: u64,
    calls: u64,
}

pub(super) struct Observation {
    enabled: bool,
    useful: Cell<bool>,
}

impl DifferenceSession {
    pub(crate) fn begin(&self, mut control: Rc<CheckControl>) -> Rc<CheckControl> {
        let calls = self.calls.saturating_add(1);
        let share = u128::from(calls)
            .saturating_mul(u128::from(self.useful) + 1)
            .saturating_mul(PROPAGATION_SHARE_DENOMINATOR);
        let enabled = share > u128::from(self.checks) * PROPAGATION_SHARE_NUMERATOR;
        Rc::get_mut(&mut control)
            .expect("fresh check control")
            .difference = Some(Rc::new(Observation {
            enabled,
            useful: Cell::new(false),
        }));
        control
    }

    pub(crate) fn finish(&mut self, control: &CheckControl) {
        let observation = control
            .difference
            .as_ref()
            .expect("difference search observation");
        self.checks = self.checks.saturating_add(1);
        self.calls = if observation.enabled {
            1
        } else {
            self.calls.saturating_add(1)
        };
        if observation.useful.get() {
            self.useful = self.useful.saturating_add(1);
        }
    }
}

impl CheckControl {
    pub(crate) fn difference_search_enabled(&self) -> bool {
        self.difference
            .as_ref()
            .is_none_or(|observation| observation.enabled)
    }

    pub(crate) fn difference_succeeded(&self) {
        if let Some(observation) = &self.difference {
            observation.useful.set(true);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;

    fn begin(session: &DifferenceSession) -> Rc<CheckControl> {
        session.begin(Rc::new(CheckControl::new(&CheckLimits::default())))
    }

    #[test]
    fn unproductive_checks_back_off_and_probe_again() {
        let mut session = DifferenceSession::default();
        let mut enabled = Vec::new();
        for _ in 0..15 {
            let control = begin(&session);
            enabled.push(control.difference_search_enabled());
            session.finish(&control);
        }
        assert_eq!(
            enabled,
            [
                true, true, true, true, true, false, true, false, false, true, false, false, false,
                false, true
            ]
        );
    }

    #[test]
    fn useful_checks_keep_difference_search_enabled() {
        let mut session = DifferenceSession::default();
        for _ in 0..100 {
            let control = begin(&session);
            assert!(control.difference_search_enabled());
            control.difference_succeeded();
            session.finish(&control);
        }
        assert_eq!((session.checks, session.useful), (100, 100));
    }

    #[test]
    fn child_controls_share_the_frozen_choice_and_observation() {
        let mut session = DifferenceSession::default();
        let control = begin(&session);
        let child = control.within_work(1);
        let (_, captured) = child.capture_control();
        captured.difference_succeeded();
        session.finish(&control);
        assert_eq!(session.useful, 1);
        assert!(child.difference_search_enabled());
        assert!(captured.difference_search_enabled());
        assert!(begin(&session).difference_search_enabled());
    }

    #[test]
    fn abandoned_checks_do_not_change_history_and_sessions_are_independent() {
        let mut session = DifferenceSession::default();
        let abandoned = begin(&session);
        abandoned.difference_succeeded();
        assert_eq!((session.checks, session.useful, session.calls), (0, 0, 0));
        for _ in 0..5 {
            let control = begin(&session);
            session.finish(&control);
        }
        assert!(!begin(&session).difference_search_enabled());
        assert!(begin(&DifferenceSession::default()).difference_search_enabled());
        assert!(CheckControl::new(&CheckLimits::default()).difference_search_enabled());
        session = DifferenceSession::default();
        assert!(begin(&session).difference_search_enabled());
    }

    #[test]
    fn counters_saturate_without_changing_the_large_product_comparison() {
        let mut session = DifferenceSession {
            checks: u64::MAX,
            useful: u64::MAX,
            calls: u64::MAX,
        };
        let control = begin(&session);
        assert!(control.difference_search_enabled());
        control.difference_succeeded();
        session.finish(&control);
        assert_eq!(
            (session.checks, session.useful, session.calls),
            (u64::MAX, u64::MAX, 1)
        );
    }
}
