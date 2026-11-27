use super::*;
use crate::elaboration::bv_syntax::Sort as PreparedSort;
use crate::engine::hash::FxHashMap;
use num_bigint::BigUint;

/// An interned bit-vector operation owned by one context generation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct BitVectorOperation(pub(super) Handle);

impl BitVectorOperation {
    pub(crate) fn identity_key(self) -> (u64, u64, u32) {
        (self.0.context, self.0.generation, self.0.index)
    }

    pub(crate) fn from_identity_key((context, generation, index): (u64, u64, u32)) -> Self {
        Self(Handle {
            context,
            generation,
            index,
        })
    }
}

#[cold]
#[cfg(all(test, feature = "proofs"))]
pub(super) fn operation_key(operation: BitVectorOperation) -> OperatorKey {
    OperatorKey::BitVector(operation.0.index)
}

#[cold]
pub(super) fn hash_operation_index<H: Hasher>(index: u32, state: &mut H) {
    index.hash(state);
}

/// Exact operator or literal metadata retained independently of a term view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BitVectorDescriptor {
    pub operator: Option<BitVectorOperator>,
    pub literal: Option<String>,
    pub arguments: Vec<Sort>,
    pub result: Sort,
    pub width: Option<u32>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Descriptor {
    pub(super) operator: Option<BitVectorOperator>,
    pub(super) literal: Option<BigUint>,
    pub(super) arguments: Vec<Sort>,
    pub(super) result: Sort,
}

#[derive(Default)]
pub(super) struct Store {
    pub(super) entries: Vec<Descriptor>,
    ids: FxHashMap<Descriptor, u32>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Checkpoint {
    sorts: usize,
    operations: usize,
}

impl Context {
    pub(crate) fn bit_vector_sorts(&self) -> impl Iterator<Item = Sort> + '_ {
        self.sorts
            .iter()
            .enumerate()
            .filter(|(_, descriptor)| matches!(descriptor, SortDescriptor::BitVector(_)))
            .map(|(index, _)| Sort(self.handle(index as u32)))
    }

    pub(crate) fn bit_vector_checkpoint(&self) -> Checkpoint {
        Checkpoint {
            sorts: self.sorts.len(),
            operations: self.bit_vectors.entries.len(),
        }
    }

    pub(crate) fn rollback_bit_vectors(&mut self, checkpoint: Checkpoint) {
        while self.bit_vectors.entries.len() > checkpoint.operations {
            let descriptor = self
                .bit_vectors
                .entries
                .pop()
                .expect("uncommitted descriptor");
            self.bit_vectors.ids.remove(&descriptor);
        }
        self.sorts.truncate(checkpoint.sorts);
    }

    /// Interns a positive exact width without allocating one element per bit.
    pub fn bit_vector_sort(&mut self, width: u32) -> Result<Sort, TermError> {
        let width = std::num::NonZeroU32::new(width).ok_or(TermError::InvalidBitVector)?;
        let plan = self.plan_bit_vector_sort(width)?;
        self.reserve_bit_vector_sort(plan)?;
        Ok(self.commit_bit_vector_sort(plan))
    }

    /// Returns the exact width of a bit-vector sort, or None for another sort.
    pub fn bit_vector_width(&self, sort: Sort) -> Result<Option<u32>, TermError> {
        Ok(match self.sort_descriptor(sort)? {
            SortDescriptor::BitVector(width) => Some(width.get()),
            _ => None,
        })
    }

    fn prepared_bv_sort(&self, sort: Sort) -> Result<PreparedSort, TermError> {
        match self.sort_descriptor(sort)? {
            SortDescriptor::Boolean => Ok(PreparedSort::Bool),
            SortDescriptor::BitVector(width) => Ok(PreparedSort::BitVector(*width)),
            _ => Err(TermError::InvalidBitVector),
        }
    }

    fn intern_bv_descriptor(
        &mut self,
        descriptor: Descriptor,
    ) -> Result<BitVectorOperation, TermError> {
        let index = if let Some(&index) = self.bit_vectors.ids.get(&descriptor) {
            index
        } else {
            let index = Self::next_id(
                self.bit_vectors.entries.len(),
                self.limits.terms,
                IdentityKind::Term,
            )?;
            self.bit_vectors.entries.push(descriptor.clone());
            self.bit_vectors.ids.insert(descriptor, index);
            index
        };
        Ok(BitVectorOperation(self.handle(index)))
    }

    /// Constructs an exact unsigned decimal literal that fits its positive width.
    pub fn bit_vector_literal(&mut self, decimal: &str, width: u32) -> Result<Term, TermError> {
        if decimal.is_empty() || !decimal.bytes().all(|byte| byte.is_ascii_digit()) || width == 0 {
            return Err(TermError::InvalidBitVector);
        }
        let value =
            BigUint::parse_bytes(decimal.as_bytes(), 10).ok_or(TermError::InvalidBitVector)?;
        if value.bits() > u64::from(width) {
            return Err(TermError::InvalidBitVector);
        }
        let result = self.bit_vector_sort(width)?;
        let operation = self.intern_bv_descriptor(Descriptor {
            operator: None,
            literal: Some(value),
            arguments: Vec::new(),
            result,
        })?;
        self.construct(Operator::BitVector(operation), &[])
    }

    /// Constructs a typed bit-vector operator using the shared syntax sort rules.
    pub fn bit_vector_apply(
        &mut self,
        operator: BitVectorOperator,
        arguments: &[Term],
    ) -> Result<Term, TermError> {
        let (minimum, maximum) = operator.arity();
        if arguments.len() < minimum || maximum.is_some_and(|maximum| arguments.len() > maximum) {
            return Err(TermError::Arity {
                expected: maximum
                    .filter(|maximum| *maximum == minimum)
                    .map_or(Arity::AtLeast(minimum), Arity::Exact),
                actual: arguments.len(),
            });
        }
        if operator == BitVectorOperator::Equal && arguments.len() > 2 {
            self.with_argument_ids(arguments, |context, ids| {
                context.result_sort(OperatorKey::Equal, ids)
            })?;
            let mut pairs = Vec::new();
            for pair in arguments.windows(2) {
                pairs.push(self.construct(Operator::Equal, pair)?);
            }
            return self.construct(Operator::And, &pairs);
        }
        let sorts = arguments
            .iter()
            .map(|&term| self.term_sort(term))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(ground) = crate::elaboration::bv_syntax::public::ground_operator(operator) {
            // The core constructor checks sorts outside the bit-vector vocabulary.
            if sorts
                .iter()
                .any(|&sort| self.prepared_bv_sort(sort).is_err())
            {
                return self.construct(ground, arguments);
            }
        }
        let prepared = sorts
            .iter()
            .map(|&sort| self.prepared_bv_sort(sort))
            .collect::<Result<Vec<_>, _>>()?;
        if operator.left_associative() {
            let mut result = prepared[0];
            for &next in &prepared[1..] {
                result = operator
                    .result(&[result, next])
                    .map_err(|_| TermError::InvalidBitVector)?;
            }
        } else {
            operator
                .result(&prepared)
                .map_err(|_| TermError::InvalidBitVector)?;
        }
        if operator == BitVectorOperator::Implies && arguments.len() > 2 {
            let mut term = *arguments.last().expect("implication result");
            for &left in arguments[..arguments.len() - 1].iter().rev() {
                term = self.construct(Operator::Implies, &[left, term])?;
            }
            return Ok(term);
        }
        if operator.left_associative() && arguments.len() > 2 {
            let mut term = arguments[0];
            for &next in &arguments[1..] {
                term = self.bit_vector_apply(operator, &[term, next])?;
            }
            return Ok(term);
        }
        if let Some(operator) = crate::elaboration::bv_syntax::public::ground_operator(operator) {
            return self.construct(operator, arguments);
        }
        let operation = self.bit_vector_operation(operator, &sorts)?;
        self.construct(Operator::BitVector(operation), arguments)
    }

    pub(crate) fn bit_vector_operation(
        &mut self,
        operator: BitVectorOperator,
        sorts: &[Sort],
    ) -> Result<BitVectorOperation, TermError> {
        let (minimum, maximum) = operator.arity();
        if sorts.len() < minimum
            || maximum.is_some_and(|maximum| sorts.len() > maximum)
            || (operator.left_associative() && sorts.len() != 2)
        {
            return Err(TermError::InvalidBitVector);
        }
        let prepared = sorts
            .iter()
            .map(|&sort| self.prepared_bv_sort(sort))
            .collect::<Result<Vec<_>, _>>()?;
        let result = operator
            .result(&prepared)
            .map_err(|_| TermError::InvalidBitVector)?;
        let result = match result {
            PreparedSort::Bool => self.bool_sort(),
            PreparedSort::BitVector(width) => self.bit_vector_sort(width.get())?,
            PreparedSort::Array(_) | PreparedSort::Uninterpreted(_) => {
                return Err(TermError::InvalidBitVector)
            }
        };
        self.intern_bv_descriptor(Descriptor {
            operator: Some(operator),
            literal: None,
            arguments: sorts.to_vec(),
            result,
        })
    }

    /// Returns exact metadata for an authenticated bit-vector operation.
    pub fn bit_vector_descriptor(
        &self,
        operation: BitVectorOperation,
    ) -> Result<BitVectorDescriptor, TermError> {
        let index = self.check(
            operation.0,
            self.bit_vectors.entries.len(),
            IdentityKind::Term,
        )?;
        let descriptor = &self.bit_vectors.entries[index as usize];
        Ok(BitVectorDescriptor {
            operator: descriptor.operator,
            literal: descriptor.literal.as_ref().map(ToString::to_string),
            arguments: descriptor.arguments.clone(),
            result: descriptor.result,
            width: self.bit_vector_width(descriptor.result)?,
        })
    }
}
