use std::cell::Cell;
use std::collections::HashMap;
use std::hash::{BuildHasher, Hash};

use crate::check_control::{CheckControl, ResourceKind, StopReason};

pub(crate) const POLL_INTERVAL: usize = 256;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum WorkError {
    BudgetExceeded { limit: usize },
    Stopped(StopReason),
}

impl WorkError {
    pub(crate) fn stop(self, control: &CheckControl) -> StopReason {
        match self {
            Self::Stopped(reason) => reason,
            Self::BudgetExceeded { .. } => control
                .exhaust(ResourceKind::Steps)
                .expect_err("work exhaustion stops the check"),
        }
    }
}

pub(crate) struct Work<'a> {
    control: &'a CheckControl,
    limit: usize,
    spent: usize,
    peak: Cell<Option<usize>>,
}

#[derive(Clone, Copy)]
pub(super) struct Cost {
    steps: usize,
    peak: usize,
}

impl<'a> Work<'a> {
    pub(crate) fn new(control: &'a CheckControl, limit: usize) -> Result<Self, WorkError> {
        control.poll().map_err(WorkError::Stopped)?;
        Ok(Self {
            control,
            limit,
            spent: 0,
            peak: Cell::new(None),
        })
    }

    #[cfg(test)]
    pub(crate) fn spent(&self) -> usize {
        self.spent
    }

    pub(crate) fn reserve(&self, count: usize) -> Result<(), WorkError> {
        if count > self.limit - self.spent {
            return Err(WorkError::BudgetExceeded { limit: self.limit });
        }
        if let Some(peak) = self.peak.get() {
            self.peak.set(Some(peak.max(self.spent + count)));
        }
        Ok(())
    }

    pub(super) fn measure<T>(
        &mut self,
        compute: impl FnOnce(&mut Self) -> Result<T, WorkError>,
    ) -> Result<(T, Cost), WorkError> {
        let start = self.spent;
        let outer = self.peak.replace(Some(start));
        let result = compute(self);
        let peak = self.peak.replace(outer).expect("active work measurement");
        if let Some(outer) = outer {
            self.peak.set(Some(outer.max(peak)));
        }
        let cost = Cost {
            steps: self.spent - start,
            peak: peak - start,
        };
        assert!(cost.steps <= cost.peak);
        Ok((result?, cost))
    }

    pub(super) fn charge(&mut self, cost: Cost) -> Result<(), WorkError> {
        assert!(cost.steps <= cost.peak);
        self.reserve(cost.peak)?;
        self.poll()?;
        self.spent += cost.steps;
        Ok(())
    }

    pub(crate) fn step(&mut self) -> Result<(), WorkError> {
        self.reserve(1)?;
        if self.spent.is_multiple_of(POLL_INTERVAL) {
            self.poll()?;
        }
        self.spent += 1;
        Ok(())
    }

    pub(crate) fn poll(&self) -> Result<(), WorkError> {
        self.control.poll().map_err(WorkError::Stopped)
    }

    pub(crate) fn vector<T>(&self, capacity: usize) -> Result<Vec<T>, WorkError> {
        self.reserve(capacity)?;
        self.poll()?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(capacity)
            .map_err(|_| self.memory_error())?;
        Ok(values)
    }

    pub(crate) fn filled<T: Clone>(&self, len: usize, value: T) -> Result<Vec<T>, WorkError> {
        let mut values = self.vector(len)?;
        for index in 0..len {
            if index.is_multiple_of(POLL_INTERVAL) {
                self.poll()?;
            }
            values.push(value.clone());
        }
        Ok(values)
    }

    pub(crate) fn grow<T>(&self, values: &mut Vec<T>, additional: usize) -> Result<(), WorkError> {
        if additional > values.capacity() - values.len() {
            self.poll()?;
            values
                .try_reserve(additional)
                .map_err(|_| self.memory_error())?;
        }
        Ok(())
    }

    pub(crate) fn map<K: Eq + Hash, V, S: BuildHasher>(
        &self,
        values: &mut HashMap<K, V, S>,
        additional: usize,
    ) -> Result<(), WorkError> {
        if additional > values.capacity() - values.len() {
            self.poll()?;
            values
                .try_reserve(additional)
                .map_err(|_| self.memory_error())?;
        }
        Ok(())
    }

    pub(crate) fn memory_error(&self) -> WorkError {
        WorkError::Stopped(
            self.control
                .exhaust(ResourceKind::Memory)
                .expect_err("allocation exhaustion stops its check"),
        )
    }

    pub(crate) fn copy<T: Clone>(&mut self, values: &[T]) -> Result<Vec<T>, WorkError> {
        let mut result = self.vector(values.len())?;
        for value in values {
            self.step()?;
            result.push(value.clone());
        }
        Ok(result)
    }
}

#[cfg(test)]
#[path = "bitblast_work_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "bitblast_work_cost_tests.rs"]
mod cost_tests;
