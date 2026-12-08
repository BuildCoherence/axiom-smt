use std::num::NonZeroU32;

use num_bigint::BigUint;

use crate::check_control::{CheckControl, ResourceKind, StopReason};
#[cfg(test)]
use crate::query::Logic;
use crate::query::QuerySnapshot;
use crate::term::{BitVectorOperator, Declaration, Operator, Sort, Term};

use super::aig::AigBudget;
use super::hash::FxHashMap;
use super::ir::{BvComparison, BvError, BvKind, BvOverflow, BvProblem, IrArena, IrError, IrId};

pub(crate) const MAX_BV_WIDTH: u32 = 4096;

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Unsupported {
    Width { width: u32, limit: u32 },
    Sort(Sort),
    Operator(Operator),
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Invalid {
    Ir(IrError),
    Bv(BvError),
    Logic,
    MissingDescriptor,
    DescriptorMismatch,
    MissingDeclaration,
    Literal,
    Root,
    IdentitySpace,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Error {
    Stopped(StopReason),
    Unsupported(Unsupported),
    Invalid(Invalid),
}

impl From<IrError> for Error {
    fn from(error: IrError) -> Self {
        Self::Invalid(Invalid::Ir(error))
    }
}

impl From<BvError> for Error {
    fn from(error: BvError) -> Self {
        Self::Invalid(Invalid::Bv(error))
    }
}

pub(crate) struct LoweredQuery {
    pub(crate) problem: BvProblem,
    pub(crate) terms: Vec<(Term, IrId)>,
}

fn operator(
    arena: &mut IrArena,
    operator: BitVectorOperator,
    sort: Sort,
    arguments: &[IrId],
) -> Result<IrId, Error> {
    #[cfg(test)]
    let operator = tests::binding::lowering_operator(operator);

    use BitVectorOperator as P;
    use BvComparison as C;
    use BvOverflow as O;

    let (minimum, maximum) = operator.arity();
    if arguments.len() < minimum || maximum.is_some_and(|maximum| arguments.len() > maximum) {
        return Err(Error::Invalid(Invalid::DescriptorMismatch));
    }
    let unary = arguments[0];
    let binary = || {
        arguments
            .get(1)
            .copied()
            .ok_or(Error::Invalid(Invalid::DescriptorMismatch))
    };
    Ok(match operator {
        P::Not | P::And | P::Or | P::Xor | P::Implies | P::Equal | P::Distinct | P::Ite => {
            let ground = crate::elaboration::bv_syntax::public::ground_operator(operator)
                .ok_or(Error::Invalid(Invalid::DescriptorMismatch))?;
            arena.intern_ground(ground, sort, arguments)?
        }
        P::Negate => arena.intern_bv_negate(unary)?,
        P::NotBits => arena.intern_bv_not(unary)?,
        P::AndBits => arena.intern_bv_and(unary, binary()?)?,
        P::OrBits => arena.intern_bv_or(unary, binary()?)?,
        P::XorBits => arena.intern_bv_xor(unary, binary()?)?,
        P::Nand => arena.intern_bv_nand(unary, binary()?)?,
        P::Nor => arena.intern_bv_nor(unary, binary()?)?,
        P::Xnor => arena.intern_bv_xnor(unary, binary()?)?,
        P::Add => arena.intern_bv_add(unary, binary()?)?,
        P::Subtract => arena.intern_bv_subtract(unary, binary()?)?,
        P::Multiply => arena.intern_bv_multiply(unary, binary()?)?,
        P::Udiv => arena.intern_bv_udiv(unary, binary()?)?,
        P::Urem => arena.intern_bv_urem(unary, binary()?)?,
        P::Sdiv => arena.intern_bv_sdiv(unary, binary()?)?,
        P::Srem => arena.intern_bv_srem(unary, binary()?)?,
        P::Smod => arena.intern_bv_smod(unary, binary()?)?,
        P::Shl => arena.intern_bv_shl(unary, binary()?)?,
        P::Lshr => arena.intern_bv_lshr(unary, binary()?)?,
        P::Ashr => arena.intern_bv_ashr(unary, binary()?)?,
        P::RotateLeft(count) => arena.intern_bv_rotate_left(unary, count)?,
        P::RotateRight(count) => arena.intern_bv_rotate_right(unary, count)?,
        P::Comp
        | P::Concat
        | P::Extract(..)
        | P::Repeat(_)
        | P::ZeroExtend(_)
        | P::SignExtend(_) => {
            let kind = match operator {
                P::Comp => BvKind::Comp,
                P::Concat => BvKind::Concat,
                P::Extract(high, low) => BvKind::Extract(high, low),
                P::Repeat(count) => BvKind::Repeat(count),
                P::ZeroExtend(count) => BvKind::ZeroExtend(count),
                P::SignExtend(count) => BvKind::SignExtend(count),
                _ => unreachable!(),
            };
            arena.intern_bv_captured_shape(kind, sort, arguments)?
        }
        P::Ult | P::Ule | P::Ugt | P::Uge | P::Slt | P::Sle | P::Sgt | P::Sge => {
            let comparison = match operator {
                P::Ult => C::Ult,
                P::Ule => C::Ule,
                P::Ugt => C::Ugt,
                P::Uge => C::Uge,
                P::Slt => C::Slt,
                P::Sle => C::Sle,
                P::Sgt => C::Sgt,
                P::Sge => C::Sge,
                _ => unreachable!(),
            };
            arena.intern_bv_compare(comparison, unary, binary()?)?
        }
        P::Nego | P::Uaddo | P::Saddo | P::Usubo | P::Ssubo | P::Umulo | P::Smulo | P::Sdivo => {
            let overflow = match operator {
                P::Nego => O::Nego,
                P::Uaddo => O::Uaddo,
                P::Saddo => O::Saddo,
                P::Usubo => O::Usubo,
                P::Ssubo => O::Ssubo,
                P::Umulo => O::Umulo,
                P::Smulo => O::Smulo,
                P::Sdivo => O::Sdivo,
                _ => unreachable!(),
            };
            arena.intern_bv_overflow(overflow, arguments)?
        }
    })
}

fn register_sort(snapshot: &QuerySnapshot, arena: &mut IrArena, sort: Sort) -> Result<(), Error> {
    if sort == snapshot.bool_sort() {
        return Ok(());
    }
    let width = snapshot
        .bit_vector_width(sort)
        .ok_or(Error::Unsupported(Unsupported::Sort(sort)))?;
    arena.register_captured_bv_sort(
        sort,
        NonZeroU32::new(width).ok_or(Error::Invalid(Invalid::DescriptorMismatch))?,
    )?;
    Ok(())
}

fn reserve<T>(values: &mut Vec<T>, count: usize, control: &CheckControl) -> Result<(), Error> {
    control.poll().map_err(Error::Stopped)?;
    values.try_reserve_exact(count).map_err(|_| {
        Error::Stopped(
            control
                .exhaust(ResourceKind::Memory)
                .expect_err("allocation failure exhausts memory"),
        )
    })
}

fn resource_error(error: Error, control: &CheckControl) -> Error {
    match error {
        Error::Invalid(
            Invalid::Ir(IrError::IdExhausted)
            | Invalid::Bv(BvError::Ir(IrError::IdExhausted))
            | Invalid::IdentitySpace,
        ) => Error::Stopped(
            control
                .exhaust(ResourceKind::IdentityCapacity)
                .expect_err("query capacity exhaustion stops the check"),
        ),
        error => error,
    }
}

pub(crate) fn lower(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<LoweredQuery, Error> {
    lower_inner(snapshot, control).map_err(|error| resource_error(error, control))
}

/// Where captured sorts and declarations land: the snapshot's own identities, or a private context.
trait Target {
    fn bool_sort(&self) -> Sort;
    fn declare(
        &mut self,
        declaration: Declaration,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<(), Error>;
    fn sort(&mut self, arena: &mut IrArena, sort: Sort) -> Result<Sort, Error>;
    fn declaration(&self, declaration: Declaration, arguments: usize)
        -> Result<Declaration, Error>;
    /// Whether a live captured sort other than Bool and the bit-vector sorts lowers.
    fn admits(&self, _sort: Sort) -> bool {
        false
    }
}

/// The QF_BV target keeps captured identities and refuses functions with arguments.
struct Captured<'a>(&'a QuerySnapshot);

impl Target for Captured<'_> {
    fn bool_sort(&self) -> Sort {
        self.0.bool_sort()
    }

    fn declare(
        &mut self,
        declaration: Declaration,
        arguments: &[Sort],
        _: Sort,
    ) -> Result<(), Error> {
        if arguments.is_empty() {
            Ok(())
        } else {
            Err(Error::Unsupported(Unsupported::Operator(Operator::Apply(
                declaration,
            ))))
        }
    }

    fn sort(&mut self, arena: &mut IrArena, sort: Sort) -> Result<Sort, Error> {
        register_sort(self.0, arena, sort)?;
        Ok(sort)
    }

    fn declaration(
        &self,
        declaration: Declaration,
        arguments: usize,
    ) -> Result<Declaration, Error> {
        if arguments == 0 {
            Ok(declaration)
        } else {
            Err(Error::Unsupported(Unsupported::Operator(Operator::Apply(
                declaration,
            ))))
        }
    }
}

fn lower_inner(snapshot: &QuerySnapshot, control: &CheckControl) -> Result<LoweredQuery, Error> {
    let (mut arena, terms, roots) = lower_terms(snapshot, control, &mut Captured(snapshot))?;
    let problem =
        arena.freeze_bv_problem_controlled(&roots, || control.poll().map_err(Error::Stopped))?;
    control.poll().map_err(Error::Stopped)?;
    Ok(LoweredQuery { problem, terms })
}

type LoweredTerms = (IrArena, Vec<(Term, IrId)>, Vec<IrId>);

fn lower_terms(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    target: &mut impl Target,
) -> Result<LoweredTerms, Error> {
    control.poll().map_err(Error::Stopped)?;
    if !snapshot.config().logic.is_bit_vector() {
        return Err(Error::Invalid(Invalid::Logic));
    }
    if let Some((sort, _)) = snapshot
        .live_sorts()
        .find(|&(sort, _)| !target.admits(sort))
    {
        return Err(Error::Unsupported(Unsupported::Sort(sort)));
    }
    let table = snapshot.term_table();
    let count = table.query_len();
    if u32::try_from(count).is_err() {
        return Err(Error::Stopped(
            control
                .exhaust(ResourceKind::IdentityCapacity)
                .expect_err("query indices exhaust identity capacity"),
        ));
    }
    let mut arena = IrArena::try_new(target.bool_sort())?;
    for (declaration, signature) in snapshot.live_declarations() {
        control.poll().map_err(Error::Stopped)?;
        target.declare(declaration, &signature.arguments, signature.result)?;
        for &sort in signature.arguments.iter().chain([&signature.result]) {
            target.sort(&mut arena, sort)?;
        }
    }
    let mut terms = Vec::new();
    reserve(&mut terms, count, control)?;
    // Each product by its operands in written order. Multiplication commutes, so a product
    // written in the other order of an earlier one is that node; both binding checks accept
    // either captured order. Other products keep their written order, which their circuits'
    // shapes follow.
    let mut products = FxHashMap::<(IrId, IrId), IrId>::default();
    for index in 0..count {
        control.poll().map_err(Error::Stopped)?;
        let index = u32::try_from(index).map_err(|_| Error::Invalid(Invalid::IdentitySpace))?;
        let node = table.node(index);
        let sort = target.sort(&mut arena, node.sort)?;
        // A word wider than the AIG's variable space can never be bit-blasted.
        if let Some(width) = snapshot.bit_vector_width(node.sort) {
            let limit = u32::try_from(AigBudget::CONTROLLED.max_vars).unwrap_or(u32::MAX);
            if width > limit {
                return Err(Error::Unsupported(Unsupported::Width { width, limit }));
            }
        }
        let mut arguments = Vec::new();
        reserve(&mut arguments, table.args(index).len(), control)?;
        for &argument in table.args(index) {
            control.poll().map_err(Error::Stopped)?;
            let &(_, id) = terms
                .get(argument as usize)
                .ok_or(Error::Invalid(Invalid::DescriptorMismatch))?;
            arguments.push(id);
        }
        #[cfg(test)]
        tests::binding::lowering_arguments(&mut arguments);
        let id = match node.operator {
            Operator::Apply(declaration) => {
                let signature = snapshot
                    .declaration(declaration)
                    .ok_or(Error::Invalid(Invalid::MissingDeclaration))?;
                let target_declaration = target.declaration(declaration, arguments.len())?;
                if signature.arguments.len() != arguments.len() || signature.result != node.sort {
                    return Err(Error::Invalid(Invalid::DescriptorMismatch));
                }
                let mut argument_sorts = Vec::new();
                reserve(&mut argument_sorts, arguments.len(), control)?;
                for (&argument, &expected) in arguments.iter().zip(&signature.arguments) {
                    let expected = target.sort(&mut arena, expected)?;
                    if arena.view(argument)?.sort != expected {
                        return Err(Error::Invalid(Invalid::DescriptorMismatch));
                    }
                    argument_sorts.push(expected);
                }
                arena.intern_application(target_declaration, &argument_sorts, sort, &arguments)?
            }
            Operator::BitVector(operation) => {
                let descriptor = snapshot
                    .bit_vector_descriptor(operation)
                    .ok_or(Error::Invalid(Invalid::MissingDescriptor))?;
                if descriptor.result != node.sort
                    || descriptor.width != snapshot.bit_vector_width(node.sort)
                    || descriptor.arguments.len() != arguments.len()
                {
                    return Err(Error::Invalid(Invalid::DescriptorMismatch));
                }
                for (&argument, &expected) in arguments.iter().zip(&descriptor.arguments) {
                    if arena.view(argument)?.sort != target.sort(&mut arena, expected)? {
                        return Err(Error::Invalid(Invalid::DescriptorMismatch));
                    }
                }
                match (descriptor.operator, descriptor.literal.as_deref()) {
                    (Some(BitVectorOperator::Multiply), None) if arguments.len() == 2 => {
                        let (left, right) = (arguments[0], arguments[1]);
                        match products.get(&(right, left)) {
                            Some(&product) => product,
                            None => {
                                let product = operator(
                                    &mut arena,
                                    BitVectorOperator::Multiply,
                                    sort,
                                    &arguments,
                                )?;
                                products.try_reserve(1).map_err(|_| {
                                    Error::Stopped(
                                        control
                                            .exhaust(ResourceKind::Memory)
                                            .expect_err("allocation failure exhausts memory"),
                                    )
                                })?;
                                products.insert((left, right), product);
                                product
                            }
                        }
                    }
                    (Some(operation), None) => operator(&mut arena, operation, sort, &arguments)?,
                    (None, Some(decimal)) if arguments.is_empty() => {
                        let width = descriptor
                            .width
                            .ok_or(Error::Invalid(Invalid::DescriptorMismatch))?;
                        let value = BigUint::parse_bytes(decimal.as_bytes(), 10)
                            .ok_or(Error::Invalid(Invalid::Literal))?;
                        if value.bits() > u64::from(width) {
                            return Err(Error::Invalid(Invalid::Literal));
                        }
                        let mut bits = Vec::new();
                        reserve(&mut bits, width as usize, control)?;
                        for bit in 0..width {
                            control.poll().map_err(Error::Stopped)?;
                            bits.push(value.bit(u64::from(bit)));
                        }
                        arena.intern_bv_constant(sort, &bits)?
                    }
                    _ => return Err(Error::Invalid(Invalid::DescriptorMismatch)),
                }
            }
            Operator::Equal
                if arguments
                    .first()
                    .is_some_and(|&id| arena.bv_width(id).is_ok()) =>
            {
                if arguments.len() != 2 {
                    return Err(Error::Invalid(Invalid::DescriptorMismatch));
                }
                arena.intern_bv_equal(arguments[0], arguments[1])?
            }
            Operator::Distinct
                if arguments
                    .first()
                    .is_some_and(|&id| arena.bv_width(id).is_ok()) =>
            {
                arena.intern_bv_distinct(&arguments)?
            }
            ground => arena.intern_ground(ground, sort, &arguments)?,
        };
        if arena.view(id)?.sort != sort {
            return Err(Error::Invalid(Invalid::DescriptorMismatch));
        }
        terms.push((node.term, id));
    }
    let root_count = snapshot
        .assertions()
        .len()
        .checked_add(snapshot.assumptions().len())
        .ok_or_else(|| {
            Error::Stopped(
                control
                    .exhaust(ResourceKind::Memory)
                    .expect_err("root capacity exhausts memory"),
            )
        })?;
    let mut roots = Vec::new();
    reserve(&mut roots, root_count, control)?;
    for term in snapshot
        .assertions()
        .iter()
        .map(|assertion| assertion.term)
        .chain(
            snapshot
                .assumptions()
                .iter()
                .map(|assumption| assumption.term),
        )
    {
        control.poll().map_err(Error::Stopped)?;
        let index = table.find(term).ok_or(Error::Invalid(Invalid::Root))?;
        let &(_, id) = terms
            .get(index as usize)
            .ok_or(Error::Invalid(Invalid::Root))?;
        roots.push(id);
    }
    control.poll().map_err(Error::Stopped)?;
    Ok((arena, terms, roots))
}

mod private;

pub(crate) use private::{check_binding_arrays, lower_private_arrays, BindingError, CapturedArray};

#[cfg(test)]
#[path = "bv_query/tests.rs"]
mod tests;
