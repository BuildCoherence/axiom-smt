use std::collections::BTreeMap;

use rug::Integer;

use crate::term::floating_point::Sort;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Array {
    pub(super) index: u32,
    pub(super) element: u32,
    pub(super) default: Integer,
    pub(super) rows: BTreeMap<Integer, Integer>,
}

impl Array {
    pub(super) fn sort(&self) -> Sort {
        Sort::Array(self.index, self.element)
    }

    pub(super) fn select(&self, index: &Integer) -> &Integer {
        self.rows.get(index).unwrap_or(&self.default)
    }

    pub(super) fn equal(&self, other: &Self) -> bool {
        if self.sort() != other.sort()
            || self
                .rows
                .keys()
                .chain(other.rows.keys())
                .any(|i| self.select(i) != other.select(i))
        {
            return false;
        }
        if self.default == other.default {
            return true;
        }
        let covered = self.rows.len()
            + other
                .rows
                .keys()
                .filter(|i| !self.rows.contains_key(*i))
                .count();
        1u128
            .checked_shl(self.index)
            .is_some_and(|domain| covered as u128 == domain)
    }

    pub(super) fn text(&self) -> String {
        let mut text = "(store ".repeat(self.rows.len());
        text.push_str(&format!(
            "((as const {}) (_ bv{} {}))",
            self.sort().text(),
            self.default,
            self.element
        ));
        for (index, value) in &self.rows {
            text.push_str(&format!(
                " (_ bv{index} {}) (_ bv{value} {}))",
                self.index, self.element
            ));
        }
        text
    }
}
