use crate::certify::bv_eval::uf::zero_value;
use crate::certify::bv_eval::{BvSort, Value};

use super::Error;

pub(super) fn zero(sort: BvSort) -> Result<Value, Error> {
    zero_value(sort).map_err(|_| Error::InvalidModelValue(sort))
}

#[cfg(test)]
mod readback;
#[cfg(test)]
mod serialize;

#[cfg(test)]
pub(crate) use serialize::serialize_model;
