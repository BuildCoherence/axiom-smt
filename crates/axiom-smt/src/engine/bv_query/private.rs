//! QF_UFBV lowering into a private context, and the check that binds every lowered node back to
//! the captured term it came from before any refutation of the lowered query counts.

use std::collections::{HashMap, HashSet};

use super::*;
use crate::certify::uf_bv::ArrayRole;
use crate::check_control::StopReason;
use crate::engine::array::ArrayRoles;
use crate::engine::ir::IrKind;
use crate::term::{Context, SortDescriptor};

/// A captured query lowered into its own context; the session's context is never extended.
pub(crate) struct PrivateQuery {
    pub(crate) context: Context,
    pub(crate) arena: IrArena,
    pub(crate) terms: Vec<(Term, IrId)>,
    pub(crate) roots: Vec<IrId>,
    /// Each live captured declaration, in scope order, with its private declaration.
    pub(crate) declarations: Vec<(Declaration, Declaration)>,
    /// Each live captured array sort's roles with their private image.
    pub(crate) arrays: Vec<(CapturedArray, ArrayRole)>,
}

/// A live array sort's roles with the descriptors of its index and element sorts, read from the
/// session at capture (an index sort no term uses has no captured descriptor of its own).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CapturedArray {
    pub(crate) roles: ArrayRoles,
    pub(crate) index: SortDescriptor,
    pub(crate) element: SortDescriptor,
}

struct Private<'a> {
    snapshot: &'a QuerySnapshot,
    roles: &'a [CapturedArray],
    context: Context,
    sorts: HashMap<Sort, Sort>,
    images: HashMap<Declaration, Declaration>,
    declarations: Vec<(Declaration, Declaration)>,
}

/// The captured descriptor of a Boolean or bit-vector sort; any other sort is outside the route.
fn captured_descriptor(snapshot: &QuerySnapshot, sort: Sort) -> Result<SortDescriptor, Error> {
    if sort == snapshot.bool_sort() {
        return Ok(SortDescriptor::Boolean);
    }
    match snapshot.sort_descriptor(sort) {
        Some(descriptor @ (SortDescriptor::Boolean | SortDescriptor::BitVector(_))) => {
            Ok(descriptor.clone())
        }
        _ => Err(Error::Unsupported(Unsupported::Sort(sort))),
    }
}

/// The roles of a captured array sort whose index and element sorts are Boolean or bit-vector;
/// any other array sort (nested, or over an uninterpreted sort) is outside the route.
fn captured_role(roles: &[CapturedArray], sort: Sort) -> Option<CapturedArray> {
    let scalar = |descriptor: &SortDescriptor| {
        matches!(
            descriptor,
            SortDescriptor::Boolean | SortDescriptor::BitVector(_)
        )
    };
    roles
        .iter()
        .find(|captured| {
            captured.roles.array == sort && scalar(&captured.index) && scalar(&captured.element)
        })
        .cloned()
}

impl Private<'_> {
    /// The private Boolean or bit-vector sort of a captured descriptor.
    fn private_scalar(
        &mut self,
        arena: &mut IrArena,
        descriptor: &SortDescriptor,
    ) -> Result<Sort, Error> {
        match descriptor {
            SortDescriptor::Boolean => Ok(self.context.bool_sort()),
            SortDescriptor::BitVector(width) if width.get() <= MAX_BV_WIDTH => {
                let sort = self
                    .context
                    .bit_vector_sort(width.get())
                    .map_err(|_| Error::Invalid(Invalid::IdentitySpace))?;
                arena.register_captured_bv_sort(sort, *width)?;
                Ok(sort)
            }
            SortDescriptor::BitVector(width) => Err(Error::Unsupported(Unsupported::Width {
                width: width.get(),
                limit: MAX_BV_WIDTH,
            })),
            _ => Err(Error::Invalid(Invalid::DescriptorMismatch)),
        }
    }

    fn private_sort(&mut self, sort: Sort) -> Result<Sort, Error> {
        if let Some(&private) = self.sorts.get(&sort) {
            return Ok(private);
        }
        if captured_role(self.roles, sort).is_some() {
            let name = self
                .snapshot
                .sort(sort)
                .and_then(|description| description.name.clone())
                .ok_or(Error::Invalid(Invalid::DescriptorMismatch))?;
            let private = self
                .context
                .fresh_sort(name)
                .map_err(|_| Error::Invalid(Invalid::IdentitySpace))?;
            self.sorts.insert(sort, private);
            return Ok(private);
        }
        let private = match captured_descriptor(self.snapshot, sort)? {
            SortDescriptor::BitVector(width) if width.get() > MAX_BV_WIDTH => {
                return Err(Error::Unsupported(Unsupported::Width {
                    width: width.get(),
                    limit: MAX_BV_WIDTH,
                }))
            }
            SortDescriptor::BitVector(width) => self
                .context
                .bit_vector_sort(width.get())
                .map_err(|_| Error::Invalid(Invalid::IdentitySpace))?,
            SortDescriptor::Boolean => self.context.bool_sort(),
            _ => return Err(Error::Unsupported(Unsupported::Sort(sort))),
        };
        self.sorts.insert(sort, private);
        Ok(private)
    }
}

impl Target for Private<'_> {
    fn bool_sort(&self) -> Sort {
        self.context.bool_sort()
    }

    fn declare(
        &mut self,
        declaration: Declaration,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<(), Error> {
        let name = &self
            .snapshot
            .declaration(declaration)
            .ok_or(Error::Invalid(Invalid::MissingDeclaration))?
            .name;
        let arguments = arguments
            .iter()
            .map(|&sort| self.private_sort(sort))
            .collect::<Result<Vec<_>, _>>()?;
        let result = self.private_sort(result)?;
        let private = self
            .context
            .declare(name, &arguments, result)
            .map_err(|_| Error::Invalid(Invalid::IdentitySpace))?;
        if self.images.insert(declaration, private).is_some() {
            return Err(Error::Invalid(Invalid::DescriptorMismatch));
        }
        self.declarations.push((declaration, private));
        Ok(())
    }

    fn sort(&mut self, arena: &mut IrArena, sort: Sort) -> Result<Sort, Error> {
        let private = self.private_sort(sort)?;
        if captured_role(self.roles, sort).is_some() {
            return Ok(private);
        }
        if let SortDescriptor::BitVector(width) = captured_descriptor(self.snapshot, sort)? {
            arena.register_captured_bv_sort(private, width)?;
        }
        Ok(private)
    }

    fn declaration(&self, declaration: Declaration, _: usize) -> Result<Declaration, Error> {
        self.images
            .get(&declaration)
            .copied()
            .ok_or(Error::Invalid(Invalid::MissingDeclaration))
    }

    fn admits(&self, sort: Sort) -> bool {
        captured_role(self.roles, sort).is_some()
    }
}

/// Lowers a QF_UFBV capture into a private context; an uninterpreted sort is refused before translation.
#[cfg(test)]
pub(crate) fn lower_private(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<PrivateQuery, Error> {
    lower_private_arrays(snapshot, &[], control)
}

/// [`lower_private`] for a capture whose array sorts have these live roles.
pub(crate) fn lower_private_arrays(
    snapshot: &QuerySnapshot,
    roles: &[CapturedArray],
    control: &CheckControl,
) -> Result<PrivateQuery, Error> {
    let mut target = Private {
        snapshot,
        roles,
        context: Context::new(),
        sorts: HashMap::new(),
        images: HashMap::new(),
        declarations: Vec::new(),
    };
    let (mut arena, terms, roots) = lower_terms(snapshot, control, &mut target)
        .map_err(|error| resource_error(error, control))?;
    let mut arrays = Vec::new();
    for captured in roles {
        let Some(&sort) = target.sorts.get(&captured.roles.array) else {
            continue;
        };
        let index = target.private_scalar(&mut arena, &captured.index)?;
        let element = target.private_scalar(&mut arena, &captured.element)?;
        // A role the query does not apply has a private declaration of its own.
        let mut role =
            |declaration: Declaration, name: &str, arguments: &[Sort], result: Sort| match target
                .images
                .get(&declaration)
            {
                Some(&image) => Ok(image),
                None => target
                    .context
                    .declare(name, arguments, result)
                    .map_err(|_| Error::Invalid(Invalid::IdentitySpace)),
            };
        let select = role(captured.roles.select, "@select", &[sort, index], element)?;
        let store = role(
            captured.roles.store,
            "@store",
            &[sort, index, element],
            sort,
        )?;
        arrays.push((
            captured.clone(),
            ArrayRole {
                sort,
                index,
                element,
                select,
                store,
            },
        ));
    }
    Ok(PrivateQuery {
        context: target.context,
        arena,
        terms,
        roots,
        declarations: target.declarations,
        arrays,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BindingError {
    Stopped(StopReason),
    /// The declaration map is not one live captured declaration to one private declaration of
    /// the same name and sorts.
    Declarations,
    /// The lowered node at this captured index differs from its captured term.
    Node(u32),
    Roots,
}

impl From<StopReason> for BindingError {
    fn from(reason: StopReason) -> Self {
        Self::Stopped(reason)
    }
}

/// The private sort has the captured sort's descriptor; an array sort is the private image of its
/// roles row, whose index and element sorts have the captured row's descriptors.
fn same_sort(
    snapshot: &QuerySnapshot,
    query: &PrivateQuery,
    captured: Sort,
    private: Sort,
) -> Result<bool, BindingError> {
    if let Some((roles, image)) = query
        .arrays
        .iter()
        .find(|(roles, _)| roles.roles.array == captured)
    {
        let descriptor = |sort| query.context.sort_descriptor(sort).ok().cloned();
        return Ok(image.sort == private
            && descriptor(image.index) == Some(roles.index.clone())
            && descriptor(image.element) == Some(roles.element.clone()));
    }
    let captured =
        captured_descriptor(snapshot, captured).map_err(|_| BindingError::Declarations)?;
    Ok(query
        .context
        .sort_descriptor(private)
        .is_ok_and(|private| *private == captured))
}

fn check_declarations(
    snapshot: &QuerySnapshot,
    query: &PrivateQuery,
    control: &CheckControl,
) -> Result<HashMap<Declaration, Declaration>, BindingError> {
    if snapshot.live_declarations().len() != query.declarations.len() {
        return Err(BindingError::Declarations);
    }
    let mut images = HashMap::new();
    let mut privates = HashSet::new();
    for ((live, signature), &(captured, private)) in
        snapshot.live_declarations().zip(&query.declarations)
    {
        control.poll()?;
        let view = query
            .context
            .declaration(private)
            .map_err(|_| BindingError::Declarations)?;
        if live != captured
            || !privates.insert(private)
            || view.name != signature.name
            || view.arguments.len() != signature.arguments.len()
            || !same_sort(snapshot, query, signature.result, view.result)?
        {
            return Err(BindingError::Declarations);
        }
        for (&captured, &private) in signature.arguments.iter().zip(view.arguments) {
            if !same_sort(snapshot, query, captured, private)? {
                return Err(BindingError::Declarations);
            }
        }
        images.insert(captured, private);
    }
    Ok(images)
}

/// The private roles are exactly the images of the live captured roles: one row per captured
/// array sort, its select and store the images of the captured ones, no two rows sharing a sort.
fn check_arrays(
    snapshot: &QuerySnapshot,
    roles: &[CapturedArray],
    query: &PrivateQuery,
    images: &HashMap<Declaration, Declaration>,
) -> Result<(), BindingError> {
    let live = roles
        .iter()
        .filter(|captured| {
            snapshot
                .live_sorts()
                .any(|(sort, _)| sort == captured.roles.array)
        })
        .count();
    let used: HashSet<Declaration> = images.values().copied().collect();
    // A role the query applies is the image of the captured one; any other is fresh.
    let image_of = |captured: Declaration, private: Declaration| match images.get(&captured) {
        Some(&image) => image == private,
        None => !used.contains(&private),
    };
    let mut sorts = HashSet::new();
    let mut declarations = HashSet::new();
    if live != query.arrays.len() {
        return Err(BindingError::Declarations);
    }
    for (captured, image) in &query.arrays {
        let signature = |declaration| query.context.declaration(declaration).ok();
        let select = signature(image.select).ok_or(BindingError::Declarations)?;
        let store = signature(image.store).ok_or(BindingError::Declarations)?;
        if !roles.contains(captured)
            || !image_of(captured.roles.select, image.select)
            || !image_of(captured.roles.store, image.store)
            || !declarations.insert(image.select)
            || !declarations.insert(image.store)
            || select.arguments != [image.sort, image.index]
            || select.result != image.element
            || store.arguments != [image.sort, image.index, image.element]
            || store.result != image.sort
            || !sorts.insert(image.sort)
            || !same_sort(snapshot, query, captured.roles.array, image.sort)?
        {
            return Err(BindingError::Declarations);
        }
    }
    Ok(())
}

/// Each lowered node has its captured term's sort descriptor, its translated kind and the images
/// of its captured children in order; the roots are the assertions' then the assumptions' images.
#[cfg(test)]
pub(crate) fn check_binding(
    snapshot: &QuerySnapshot,
    query: &mut PrivateQuery,
    control: &CheckControl,
) -> Result<(), BindingError> {
    check_binding_arrays(snapshot, &[], query, control)
}

/// [`check_binding`] for a capture whose array sorts have these live roles.
pub(crate) fn check_binding_arrays(
    snapshot: &QuerySnapshot,
    roles: &[CapturedArray],
    query: &mut PrivateQuery,
    control: &CheckControl,
) -> Result<(), BindingError> {
    let images = check_declarations(snapshot, query, control)?;
    check_arrays(snapshot, roles, query, &images)?;
    let table = snapshot.term_table();
    if query.terms.len() != table.query_len() {
        return Err(BindingError::Node(0));
    }
    for index in 0..query.terms.len() {
        control.poll()?;
        let position = u32::try_from(index).map_err(|_| BindingError::Node(u32::MAX))?;
        let mismatch = BindingError::Node(position);
        let node = table.node(position);
        let (term, id) = query.terms[index];
        let view = query.arena.view(id).map_err(|_| mismatch)?;
        let sort = view.sort;
        let kind = view.kind;
        let mut children: Vec<IrId> = view.arguments().collect();
        let mut expected: Vec<IrId> = table
            .args(position)
            .iter()
            .map(|&child| query.terms.get(child as usize).map(|&(_, id)| id))
            .collect::<Option<_>>()
            .ok_or(mismatch)?;
        if kind == IrKind::BitVector(BvKind::Multiply) {
            // Multiplication commutes; the lowering keeps one operand order.
            children.sort_unstable();
            expected.sort_unstable();
        }
        if term != node.term
            || children != expected
            || !same_sort(snapshot, query, node.sort, sort)?
            || snapshot.bit_vector_width(node.sort)
                != query.arena.bv_width(id).ok().map(NonZeroU32::get)
        {
            return Err(mismatch);
        }
        let matches = match node.operator {
            Operator::Apply(declaration) => {
                kind == IrKind::Ground(Operator::Apply(*images.get(&declaration).ok_or(mismatch)?))
            }
            Operator::BitVector(operation) => {
                let descriptor = snapshot.bit_vector_descriptor(operation).ok_or(mismatch)?;
                match (descriptor.operator, descriptor.literal.as_deref()) {
                    (Some(operation), None) => {
                        crate::engine::bv_binding::matches_operator(operation, kind)
                    }
                    (None, Some(decimal)) => {
                        let value = BigUint::parse_bytes(decimal.as_bytes(), 10).ok_or(mismatch)?;
                        query.arena.bv_constant_bits(id).is_ok_and(|bits| {
                            u64::try_from(bits.len()).is_ok_and(|width| value.bits() <= width)
                                && bits.iter().enumerate().all(|(bit, &set)| {
                                    u64::try_from(bit).is_ok_and(|bit| value.bit(bit) == set)
                                })
                        })
                    }
                    _ => false,
                }
            }
            operator => kind == IrKind::Ground(operator),
        };
        if !matches {
            return Err(mismatch);
        }
    }
    let mut roots = Vec::new();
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
        control.poll()?;
        let index = table.find(term).ok_or(BindingError::Roots)?;
        roots.push(
            query
                .terms
                .get(index as usize)
                .ok_or(BindingError::Roots)?
                .1,
        );
    }
    if roots != query.roots {
        return Err(BindingError::Roots);
    }
    Ok(())
}
