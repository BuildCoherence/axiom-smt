use super::*;
use crate::certify::schema::FreshTermId;
use std::cell::Cell;

fn argument(index: u32) -> TermRef {
    TermRef::Fresh(FreshTermId::new(index))
}

#[test]
fn resolving_operands_uses_one_capacity_and_preserves_order() {
    for length in [0, 1, 5, 17, 65, 513] {
        let result = resolve_current((0..length).map(argument), |term| {
            let TermRef::Fresh(term) = term else {
                unreachable!()
            };
            Ok(term.index() as usize)
        })
        .unwrap();
        assert_eq!(result, (0..length as usize).collect::<Vec<_>>());
        assert_eq!(result.capacity(), length as usize);
    }
}

#[test]
fn resolving_operands_stops_at_the_first_error() {
    let reads = Cell::new(0);
    assert_eq!(
        resolve_current((0..17).map(argument), |_| {
            reads.set(reads.get() + 1);
            if reads.get() == 3 {
                Err(CertificateError::InvalidSymmetryWitness)
            } else if reads.get() == 4 {
                Err(CertificateError::UnknownTerm)
            } else {
                Ok(reads.get())
            }
        }),
        Err(CertificateError::InvalidSymmetryWitness)
    );
    assert_eq!(reads.get(), 3);
}
