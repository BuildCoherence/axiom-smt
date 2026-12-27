//! A decision-only FP witness with unused declarations. The scalar model
//! extends to unused free sorts by choosing singletons, to products by
//! taking Cartesian products, and to unused functions by constant maps.
//! Definitions retain their meaning. Every assertion must be replayed.
use super::{input, source, CheckControl, Rc, SExpr};
use crate::certify::fp::{self, atom, items, symbol, Environment, Value};
use crate::term::floating_point::Sort;
use std::collections::HashMap;

pub(in crate::script_route) fn satisfies(
    levels: &[Vec<SExpr>],
    parent: &CheckControl,
) -> Option<()> {
    let control = &parent.within_work(1 << 18);
    let mut products = 0;
    for command in levels.iter().flatten() {
        control.poll().ok()?;
        let (head, args) = items(command).ok()?.split_first()?;
        match (atom(head)?, args) {
            ("declare-datatype", [_, body]) => {
                if items(body).ok()?.len() != 1 {
                    return None;
                }
                products += 1;
            }
            ("declare-datatypes", [_, bodies]) => {
                for body in items(bodies).ok()? {
                    control.poll().ok()?;
                    if items(body).ok()?.len() != 1 {
                        return None;
                    }
                    products += 1;
                }
            }
            _ => {}
        }
    }
    if products == 0 {
        return None;
    }
    let logic = "QF_UFFPDTNIRA";
    let source = source::capture(Rc::new(()), 0, logic, levels, control).ok()?;
    input::check(&source, logic, levels, control).ok()?;
    // The readers register a whole datatype block before its fields.
    // Require a strict order so every product denotes a nonempty sort.
    for &id in &source.constructors {
        control.poll().ok()?;
        let signature = source.declarations.get(id)?;
        let source::Sort::Declared(result) = signature.result else {
            return None;
        };
        for field in &signature.arguments {
            control.poll().ok()?;
            match field {
                source::Sort::Declared(index) if *index < result => {}
                source::Sort::Bool
                | source::Sort::Int
                | source::Sort::Real
                | source::Sort::Float(..)
                | source::Sort::BitVec(_)
                | source::Sort::RoundingMode => {}
                _ => return None,
            }
        }
    }
    let (commands, quantified) = input::Family::Float
        .commands(&source, levels, control)
        .ok()??;
    if quantified
        || commands
            .iter()
            .filter(|cmd| {
                items(cmd).ok().and_then(|xs| xs.first()).and_then(atom) == Some("assert")
            })
            .count()
            != source.assertions.len()
    {
        return None;
    }
    let mut variables = Vec::new();
    for command in &commands {
        control.poll().ok()?;
        let (head, args) = items(command).ok()?.split_first()?;
        match (atom(head)?, args) {
            ("declare-fun", [name, _, sort]) | ("declare-const", [name, sort]) => {
                let Sort::Float(f) = Environment::default().read_sort(sort).ok()? else {
                    return None;
                };
                variables.push((symbol(name).ok()?.to_owned(), f));
            }
            ("define-fun" | "assert", _) => {}
            _ => return None,
        }
    }
    let [(a, f), (b, g)] = variables.as_slice() else {
        return None;
    };
    if f != g {
        return None;
    }
    // A finite quotient near the upper limit can overflow when multiplied
    // back by the divisor. Try small exact divisors in both argument orders.
    for n in 0..=32 {
        let (maximum, small) = match (f.exponent, f.precision) {
            (8, 24) => (f32::MAX.to_bits() as u128, (n as f32).to_bits() as u128),
            (11, 53) => (f64::MAX.to_bits() as u128, (n as f64).to_bits() as u128),
            _ => return None,
        };
        for (x, y) in [(maximum, small), (small, maximum)] {
            control.poll().ok()?;
            let printed = fp::printed_model(HashMap::from([
                (a.clone(), Value::Float(*f, x)),
                (b.clone(), Value::Float(*f, y)),
            ]));
            if fp::judge(&commands, &printed, control).is_ok() {
                return control.poll().ok();
            }
        }
    }
    None
}
