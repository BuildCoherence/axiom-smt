use std::collections::{BTreeMap, BTreeSet};

use crate::check_control::CheckControl;
use crate::term::{Context, Declaration};

use super::{poll, ArrayRefusal, ArrayRoles, SignatureMismatch, SortKey, SymbolKey};

#[derive(Clone, Copy)]
pub(super) enum Role {
    Select,
    Store,
}

pub(super) struct Signature {
    pub(super) arrays: BTreeMap<SortKey, ArrayRoles>,
    pub(super) symbols: BTreeMap<SymbolKey, (SortKey, Role)>,
}

impl Signature {
    pub(super) fn validate(
        context: &Context,
        table: &[ArrayRoles],
        live_declarations: Option<&[Declaration]>,
        control: &CheckControl,
    ) -> Result<Self, ArrayRefusal> {
        poll(control)?;
        let mut live = BTreeSet::new();
        for &declaration in live_declarations.into_iter().flatten() {
            poll(control)?;
            live.insert(declaration.identity_key());
        }
        let mut arrays = BTreeMap::new();
        for &roles in table {
            poll(control)?;
            if let Some(symbol) = roles.constant_array {
                context.declaration(symbol)?;
                return Err(ArrayRefusal::ConstantArray { symbol });
            }
            if context.sort_name(roles.array)?.is_none() {
                return Err(ArrayRefusal::Signature {
                    array: roles.array,
                    mismatch: SignatureMismatch::ArraySort,
                });
            }
            if arrays.insert(roles.array.identity_key(), roles).is_some() {
                return Err(ArrayRefusal::Signature {
                    array: roles.array,
                    mismatch: SignatureMismatch::DuplicateArraySort,
                });
            }
        }
        let mut symbols = BTreeMap::new();
        let mut used = BTreeSet::new();
        for (&key, &roles) in &arrays {
            poll(control)?;
            for sort in [roles.index, roles.element] {
                poll(control)?;
                if arrays.contains_key(&sort.identity_key()) {
                    return Err(ArrayRefusal::NestedArray {
                        array: roles.array,
                        nested: sort,
                    });
                }
                if context.sort_name(sort)?.is_none() {
                    return Err(ArrayRefusal::InterpretedSort {
                        array: roles.array,
                        sort,
                    });
                }
            }
            for (symbol, role) in [(roles.select, Role::Select), (roles.store, Role::Store)] {
                poll(control)?;
                if !used.insert(symbol.identity_key()) {
                    return Err(ArrayRefusal::Signature {
                        array: roles.array,
                        mismatch: SignatureMismatch::SharedSymbol,
                    });
                }
                let declaration = context.declaration(symbol)?;
                let (arguments, result, mismatch) = match role {
                    Role::Select => (
                        vec![roles.array, roles.index],
                        roles.element,
                        SignatureMismatch::Select,
                    ),
                    Role::Store => (
                        vec![roles.array, roles.index, roles.element],
                        roles.array,
                        SignatureMismatch::Store,
                    ),
                };
                if declaration.arguments != arguments
                    || declaration.result != result
                    || live_declarations.is_some() && !live.contains(&symbol.identity_key())
                {
                    return Err(ArrayRefusal::Signature {
                        array: roles.array,
                        mismatch,
                    });
                }
                symbols.insert(symbol.identity_key(), (key, role));
            }
        }
        // QF_AX declarations are constants except for the explicitly assigned array operators.
        let declaration_count = live_declarations.map_or_else(
            || context.storage_stats().live_declarations,
            <[Declaration]>::len,
        );
        for index in 0..declaration_count {
            poll(control)?;
            let symbol = live_declarations.map_or_else(
                || context.declaration_at(index as u32),
                |declarations| declarations[index],
            );
            if !context.declaration(symbol)?.arguments.is_empty()
                && !symbols.contains_key(&symbol.identity_key())
            {
                return Err(ArrayRefusal::Function { symbol });
            }
        }
        Ok(Self { arrays, symbols })
    }
}
