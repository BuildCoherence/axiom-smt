use crate::check_control::{CheckControl, StopReason};

const WORK_POLL_INTERVAL: usize = 64;

pub(in crate::engine::theory) struct WorkPoll<'a> {
    control: &'a CheckControl,
    remaining: usize,
}

impl<'a> WorkPoll<'a> {
    pub(in crate::engine::theory) fn new(control: &'a CheckControl) -> Result<Self, StopReason> {
        control.poll()?;
        Ok(Self {
            control,
            remaining: WORK_POLL_INTERVAL,
        })
    }

    pub(in crate::engine::theory) fn tick(&mut self) -> Result<(), StopReason> {
        self.remaining -= 1;
        if self.remaining == 0 {
            self.remaining = WORK_POLL_INTERVAL;
            self.control.poll()?;
        }
        Ok(())
    }

    pub(in crate::engine::theory) fn advance(
        &mut self,
        mut count: usize,
    ) -> Result<(), StopReason> {
        while count >= self.remaining {
            count -= self.remaining;
            self.remaining = WORK_POLL_INTERVAL;
            self.control.poll()?;
        }
        self.remaining -= count;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::{CancellationToken, CheckLimits};

    #[test]
    fn batched_work_preserves_poll_boundaries_and_remainder() {
        for prefix in [0, 1, 63, 64, 65, 127, 128] {
            for count in [0, 1, 63, 64, 65, 127, 128, 257] {
                for budget in [1, 2, 3, 16] {
                    let limits = CheckLimits::default();
                    let reference_control = CheckControl::new(&limits).within_work(budget);
                    let cached_control = CheckControl::new(&limits).within_work(budget);
                    let mut reference = WorkPoll::new(&reference_control).unwrap();
                    let mut cached = WorkPoll::new(&cached_control).unwrap();
                    let expected = (0..prefix).try_for_each(|_| reference.tick());
                    assert_eq!(cached.advance(prefix), expected);
                    assert_eq!(cached.remaining, reference.remaining);
                    let expected = (0..count).try_for_each(|_| reference.tick());
                    assert_eq!(cached.advance(count), expected);
                    assert_eq!(cached.remaining, reference.remaining);
                    for _ in 0..129 {
                        assert_eq!(cached.tick(), reference.tick());
                        assert_eq!(cached.remaining, reference.remaining);
                    }
                }
            }
        }
        let token = CancellationToken::new();
        let limits = CheckLimits {
            cancellation: Some(token.clone()),
            timeout: None,
        };
        let control = CheckControl::new(&limits);
        let mut work = WorkPoll::new(&control).unwrap();
        work.advance(63).unwrap();
        token.cancel();
        assert_eq!(work.advance(0), Ok(()));
        assert_eq!(work.advance(1), Err(StopReason::Cancelled));
        assert_eq!(work.remaining, WORK_POLL_INTERVAL);
    }
}
