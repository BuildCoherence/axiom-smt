use std::collections::BTreeMap;

use rug::Integer;

use crate::term::floating_point::Sort;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Array {
    pub(super) index: u32,
    pub(super) element: Sort,
    pub(super) default: Integer,
    pub(super) rows: BTreeMap<Integer, Integer>,
}

impl Array {
    pub(super) fn pack(element: Sort, value: &super::Value) -> Result<Integer, String> {
        use super::Value;
        if value.sort() != element {
            return Err("original array element sort".into());
        }
        match value {
            Value::Boolean(value) => Ok(Integer::from(u8::from(*value))),
            Value::Bits(_, value) => Ok(value.clone()),
            Value::Float(format, bits) => {
                let value = super::Float {
                    format: *format,
                    bits: *bits,
                };
                Ok(Integer::from(if value.nan() {
                    (((1u128 << format.exponent) - 1) << (format.precision - 1)) | 1
                } else {
                    *bits
                }))
            }
            _ => Err("unsupported original array element".into()),
        }
    }

    pub(super) fn value(&self, bits: &Integer) -> super::Value {
        match self.element {
            Sort::Bool => super::Value::Boolean(bits != &0),
            Sort::Bits(width) => super::Value::Bits(width, bits.clone()),
            Sort::Float(format) => {
                super::Value::Float(format, bits.to_u128().expect("bounded FP array value"))
            }
            _ => unreachable!("scalar array element"),
        }
    }

    pub(crate) fn decode(mut self, sort: Sort) -> Result<Self, String> {
        let (index, element) = sort.array_parts().ok_or("original array sort")?;
        if self.index != index || self.element.packed_width() != element.packed_width() {
            return Err("packed array model sort".into());
        }
        self.element = element;
        self.default = Self::pack(element, &self.value(&self.default))?;
        self.rows = self
            .rows
            .iter()
            .map(|(i, v)| Ok((i.clone(), Self::pack(element, &self.value(v))?)))
            .collect::<Result<_, String>>()?;
        Ok(self)
    }

    pub(super) fn sort(&self) -> Sort {
        Sort::array(self.index, self.element).expect("scalar array element")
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
            "((as const {}) {})",
            self.sort().text(),
            self.value(&self.default).text()
        ));
        for (index, value) in &self.rows {
            text.push_str(&format!(
                " (_ bv{index} {}) {})",
                self.index,
                self.value(value).text()
            ));
        }
        text
    }
}
