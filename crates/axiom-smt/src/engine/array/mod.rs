pub(crate) mod admit;
#[allow(
    dead_code,
    reason = "Dormant array model lift ahead of independent evaluation."
)]
pub(crate) mod lift;
#[allow(
    dead_code,
    reason = "Dormant array reduction ahead of its query consumer."
)]
pub(crate) mod reduce;
mod refine;
mod signature;

use crate::check_control::{CheckControl, StopReason};
use crate::term::{Declaration, Sort, Term, TermError};

#[cfg(test)]
use admit::admit;

/// Caps eager instances before merging; comfortably exceeds the library's 21,841 merged lemmas.
pub(crate) const DEFAULT_LEMMA_BOUND: u64 = 1_000_000;
pub(crate) const DEFAULT_NODE_BOUND: u64 = 1_000_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ArrayRoles {
    pub(crate) array: Sort,
    pub(crate) index: Sort,
    pub(crate) element: Sort,
    pub(crate) select: Declaration,
    pub(crate) store: Declaration,
    pub(crate) constant_array: Option<Declaration>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ArrayBudget {
    pub(crate) lemmas: u64,
    /// Unique reachable terms; shared paths spend no additional nodes.
    pub(crate) nodes: u64,
}

impl Default for ArrayBudget {
    fn default() -> Self {
        Self {
            lemmas: DEFAULT_LEMMA_BOUND,
            nodes: DEFAULT_NODE_BOUND,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArrayBound {
    Nodes,
    Lemmas,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArrayOperation {
    Admission,
    InstanceCount,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SignatureMismatch {
    ArraySort,
    DuplicateArraySort,
    SharedSymbol,
    Select,
    Store,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArrayRefusal {
    NestedArray {
        array: Sort,
        nested: Sort,
    },
    InterpretedSort {
        array: Sort,
        sort: Sort,
    },
    ConstantArray {
        symbol: Declaration,
    },
    Function {
        symbol: Declaration,
    },
    Signature {
        array: Sort,
        mismatch: SignatureMismatch,
    },
    InvalidHandle(TermError),
    Incomplete {
        bound: ArrayBound,
        operation: ArrayOperation,
    },
    Stopped(StopReason),
}

impl From<TermError> for ArrayRefusal {
    fn from(error: TermError) -> Self {
        Self::InvalidHandle(error)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SelectApplication {
    pub(crate) term: Term,
    pub(crate) array: Term,
    pub(crate) index: Term,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct StoreApplication {
    pub(crate) term: Term,
    pub(crate) array: Term,
    pub(crate) index: Term,
    pub(crate) element: Term,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ArrayPair {
    pub(crate) left: Term,
    pub(crate) right: Term,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ArrayShape {
    pub(crate) roles: ArrayRoles,
    pub(crate) terms: Vec<Term>,
    pub(crate) selects: Vec<SelectApplication>,
    pub(crate) stores: Vec<StoreApplication>,
    pub(crate) pairs: Vec<ArrayPair>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IndexSet {
    pub(crate) sort: Sort,
    pub(crate) terms: Vec<Term>,
    pub(crate) witnesses: u64,
}

/// All vectors follow increasing context identity keys, including normalized unordered pairs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AdmittedShape {
    pub(crate) roots: Vec<Term>,
    pub(crate) arrays: Vec<ArrayShape>,
    pub(crate) indices: Vec<IndexSet>,
    pub(crate) instances: u64,
    pub(crate) nodes: u64,
}

type SortKey = (u64, u64, u32);
type TermKey = (u64, u64, u64, u32);
type SymbolKey = (u64, u64, u32);

fn poll(control: &CheckControl) -> Result<(), ArrayRefusal> {
    control.poll().map_err(ArrayRefusal::Stopped)
}

fn checked_total(
    total: Option<u64>,
    limit: u64,
    bound: ArrayBound,
    operation: ArrayOperation,
) -> Result<u64, ArrayRefusal> {
    match total {
        Some(total) if total <= limit => Ok(total),
        _ => Err(ArrayRefusal::Incomplete { bound, operation }),
    }
}

#[cfg(test)]
mod admission_table_tests;
#[cfg(test)]
mod admit_tests;
#[cfg(test)]
mod budget_tests;
#[cfg(test)]
mod chain_tests;
#[cfg(test)]
mod count_contract_tests;
#[cfg(test)]
mod elaboration_reference_tests;
#[cfg(test)]
mod evaluator_seam_tests;
#[cfg(test)]
mod matcher_agreement_tests;
#[cfg(test)]
mod matcher_oracle_tests;
#[cfg(test)]
mod matcher_plant_tests;
#[cfg(test)]
mod model_check_tests;
#[cfg(test)]
mod reduce_control_tests;
#[cfg(test)]
mod reduce_growth_tests;
#[cfg(test)]
mod reduce_model_tests;
#[cfg(test)]
mod reduce_tests;
#[cfg(test)]
mod reduction_table_tests;
#[cfg(test)]
mod reference_table;
#[cfg(test)]
mod reference_table_tests;
#[cfg(test)]
mod signature_tests;
#[cfg(test)]
mod test_support;
