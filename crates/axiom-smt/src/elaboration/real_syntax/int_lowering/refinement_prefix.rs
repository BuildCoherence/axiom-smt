use std::rc::Rc;

use super::super::super::{PreparedRealSyntaxGraph, RealSyntaxEnvironment};
use super::super::{original::Originals, Failure, Meter};
use crate::reader::{SExpr, SExprKind};

pub(in super::super) struct ReadPrefix {
    pub(in super::super) environment: Rc<RealSyntaxEnvironment>,
    pub(super) definitions: Rc<PreparedRealSyntaxGraph>,
    pub(super) originals: Originals,
    pub(super) count: usize,
    pub(super) work: usize,
    forms: Vec<SExpr>,
    bits: usize,
    bound: usize,
}

impl ReadPrefix {
    pub(super) fn matches(
        &self,
        environment: &RealSyntaxEnvironment,
        forms: &[SExpr],
        meter: &Meter<'_>,
    ) -> Result<bool, Failure> {
        meter.control.poll().map_err(Failure::Stopped)?;
        if self.bits != meter.bits
            || self.bound != meter.bound
            || self.forms.len() != forms.len()
            || !same_environment(&self.environment, environment, meter)?
        {
            return Ok(false);
        }
        for (previous, current) in self.forms.iter().zip(forms) {
            if !same_form(previous, current, &self.environment, environment, meter)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn originals_in(
        &self,
        environment: &RealSyntaxEnvironment,
        meter: &Meter<'_>,
    ) -> Result<Originals, Failure> {
        let mut originals = clone_originals(&self.originals, meter)?;
        originals.symbol_ids.clear();
        for (&source, &symbol) in &self.originals.symbol_ids {
            meter.control.poll().map_err(Failure::Stopped)?;
            let name = &self.environment.symbols[source].name;
            let current = environment
                .symbol_by_name
                .get(name)
                .ok_or_else(|| Failure::Defect("retained original symbol is absent".into()))?;
            originals.symbol_ids.insert(*current, symbol);
        }
        Ok(originals)
    }

    pub(super) fn capture(
        environment: Rc<RealSyntaxEnvironment>,
        definitions: Rc<PreparedRealSyntaxGraph>,
        forms: &[SExpr],
        originals: &Originals,
        count: usize,
        work: usize,
        meter: &Meter<'_>,
    ) -> Result<Option<Self>, Failure> {
        let retained_context = environment
            .symbols
            .len()
            .saturating_add(environment.sorts.len())
            .saturating_add(definitions.nodes.len());
        if retained_context > originals.nodes.len().saturating_mul(2) {
            return Ok(None);
        }
        let mut retained_forms = Vec::with_capacity(forms.len());
        for form in forms {
            meter.control.poll().map_err(Failure::Stopped)?;
            retained_forms.push(form.clone());
        }
        Ok(Some(Self {
            environment,
            definitions,
            originals: clone_originals(originals, meter)?,
            count,
            work,
            forms: retained_forms,
            bits: meter.bits,
            bound: meter.bound,
        }))
    }
}

pub(super) fn clone_originals(
    originals: &Originals,
    meter: &Meter<'_>,
) -> Result<Originals, Failure> {
    let mut result = Originals::new();
    for node in &originals.nodes {
        meter.control.poll().map_err(Failure::Stopped)?;
        result.nodes.push(node.clone());
    }
    for root in &originals.roots {
        meter.control.poll().map_err(Failure::Stopped)?;
        result.roots.push(*root);
    }
    for symbol in &originals.symbols {
        meter.control.poll().map_err(Failure::Stopped)?;
        result.symbols.push(symbol.clone());
    }
    for (&source, &symbol) in &originals.symbol_ids {
        meter.control.poll().map_err(Failure::Stopped)?;
        result.symbol_ids.insert(source, symbol);
    }
    Ok(result)
}

fn same_environment(
    previous: &RealSyntaxEnvironment,
    current: &RealSyntaxEnvironment,
    meter: &Meter<'_>,
) -> Result<bool, Failure> {
    if previous.logic != current.logic
        || previous.validation_only != current.validation_only
        || previous.quantified_annotations != current.quantified_annotations
        || previous.sorts != current.sorts
        || previous.definitions.len() != current.definitions.len()
        || previous.sort_by_name != current.sort_by_name
        || previous.definition_by_name != current.definition_by_name
    {
        return Ok(false);
    }
    for (old, new) in previous.definitions.iter().zip(&current.definitions) {
        meter.control.poll().map_err(Failure::Stopped)?;
        if old.name != new.name
            || old.params != new.params
            || old.result_sort != new.result_sort
            || !same_form(&old.body, &new.body, previous, current, meter)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_form(
    left: &SExpr,
    right: &SExpr,
    previous: &RealSyntaxEnvironment,
    current: &RealSyntaxEnvironment,
    meter: &Meter<'_>,
) -> Result<bool, Failure> {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        meter.control.poll().map_err(Failure::Stopped)?;
        match (&left.kind, &right.kind) {
            (SExprKind::Atom(left), SExprKind::Atom(right))
                if left.kind == right.kind && left.text == right.text =>
            {
                let old = previous.symbol_by_name.get(left.text.as_str());
                let new = current.symbol_by_name.get(right.text.as_str());
                match (old, new) {
                    (None, None) => {}
                    (Some(&old), Some(&new)) => {
                        let old = &previous.symbols[old];
                        let new = &current.symbols[new];
                        if old.arg_sorts != new.arg_sorts || old.result_sort != new.result_sort {
                            return Ok(false);
                        }
                    }
                    _ => return Ok(false),
                }
            }
            (SExprKind::List(left), SExprKind::List(right)) if left.len() == right.len() => {
                pending.extend(left.iter().zip(right));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}
