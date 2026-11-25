//! Candidate-only reduction of integer coefficients modulo a positive constant.
//! The original commands judge every proposed model; trial refutations are discarded.

use std::collections::HashMap;
use std::rc::Rc;
use std::time::Duration;

use rug::Rational;

use super::model::Model;
use super::refine::{self, Outcome};
use super::term::{Arena, Id, Node, Script, Sort};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::reader::SExpr;

fn residue(number: &Rational, modulus: &Rational) -> Rational {
    number.clone() - (number.clone() / modulus).floor() * modulus
}

fn number(arena: &mut Arena, value: Rational) -> Id {
    arena.intern(Node::Number(value), Sort::Int)
}

fn integer_literal(arena: &Arena, id: Id, blocked: &[String]) -> Option<Rational> {
    match arena.node(id) {
        Node::Number(value) if *value.denom() == 1 => Some(value.clone()),
        Node::App(head, args)
            if head == "-" && args.len() == 1 && !blocked.iter().any(|name| name == "-") =>
        {
            integer_literal(arena, args[0], blocked).map(|value| -value)
        }
        _ => None,
    }
}

fn congruent(
    arena: &mut Arena,
    top: Id,
    modulus: &Rational,
    memo: &mut HashMap<(Id, Rational), Id>,
    blocked: &[String],
    control: &CheckControl,
) -> Option<Id> {
    control.poll().ok()?;
    let key = (top, modulus.clone());
    if let Some(&id) = memo.get(&key) {
        return Some(id);
    }
    let id = match arena.node(top).clone() {
        Node::Number(value) if *value.denom() == 1 => number(arena, residue(&value, modulus)),
        Node::App(head, args)
            if !blocked.iter().any(|name| name == head.as_str())
                && matches!(head.as_str(), "+" | "-") =>
        {
            let args = args
                .into_iter()
                .map(|a| congruent(arena, a, modulus, memo, blocked, control))
                .collect::<Option<Vec<_>>>()?;
            if head == "+" {
                let args: Vec<_> = args
                    .into_iter()
                    .filter(|&a| !matches!(arena.node(a), Node::Number(n) if *n==0))
                    .collect();
                match args.as_slice() {
                    [] => number(arena, Rational::new()),
                    [a] => *a,
                    _ => arena.app(&head, args, Sort::Int),
                }
            } else {
                arena.app(&head, args, Sort::Int)
            }
        }
        Node::App(head, args)
            if head == "*" && !blocked.iter().any(|name| name == head.as_str()) =>
        {
            let mut coefficient = Rational::from(1);
            let mut factors = Vec::new();
            for a in args {
                if let Some(value) = integer_literal(arena, a, blocked) {
                    coefficient *= value;
                    coefficient = residue(&coefficient, modulus);
                } else {
                    factors.push(a);
                }
            }
            if coefficient == 0 {
                number(arena, coefficient)
            } else {
                if coefficient != 1 || factors.is_empty() {
                    factors.push(number(arena, coefficient));
                }
                if factors.len() == 1 {
                    factors[0]
                } else {
                    arena.app("*", factors, Sort::Int)
                }
            }
        }
        Node::App(head, args)
            if head == "mod"
                && !blocked.iter().any(|name| name == head.as_str())
                && args.len() == 2 =>
        {
            if matches!(arena.node(args[1]), Node::Number(m) if m==modulus) {
                congruent(arena, args[0], modulus, memo, blocked, control)?
            } else {
                top
            }
        }
        _ => top,
    };
    memo.insert(key, id);
    Some(id)
}

fn normalized(script: &Script, control: &CheckControl) -> Option<Script> {
    let mut trial = script.clone();
    let blocked: Vec<_> = script.functions.keys().cloned().collect();
    let mut map = Vec::with_capacity(script.arena.len());
    let mut memo = HashMap::new();
    for old in 0..script.arena.len() {
        control.poll().ok()?;
        let id = old as Id;
        let next = match script.arena.node(id).clone() {
            Node::App(head, args) => {
                let args: Vec<_> = args.into_iter().map(|a| map[a as usize]).collect();
                let mut next = trial.arena.intern(
                    Node::App(head.clone(), args.clone()),
                    script.arena.sort(id).clone(),
                );
                if head == "mod"
                    && !blocked.iter().any(|name| name == head.as_str())
                    && args.len() == 2
                    && *script.arena.sort(id) == Sort::Int
                {
                    if let Node::Number(modulus) = trial.arena.node(args[1]).clone() {
                        if modulus > 0 && *modulus.denom() == 1 {
                            let numerator = congruent(
                                &mut trial.arena,
                                args[0],
                                &modulus,
                                &mut memo,
                                &blocked,
                                control,
                            )?;
                            next = if let Node::Number(value) = trial.arena.node(numerator).clone()
                            {
                                number(&mut trial.arena, residue(&value, &modulus))
                            } else {
                                trial.arena.app("mod", vec![numerator, args[1]], Sort::Int)
                            };
                        }
                    }
                }
                next
            }
            _ => id,
        };
        map.push(next);
    }
    trial.roots = script.roots.iter().map(|&a| map[a as usize]).collect();
    (trial.roots != script.roots).then_some(trial)
}

pub(super) fn candidate(
    commands: &[&SExpr],
    script: &Script,
    real: bool,
    nonlinear: bool,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
) -> Option<Model> {
    if real || !nonlinear {
        return None;
    }
    checked_candidate(commands, script, real, nonlinear, required, control)
}

#[allow(
    clippy::disallowed_methods,
    reason = "Fixed 20 s trial cap; replacement requires a limit-agnostic budget."
)]
fn checked_candidate(
    commands: &[&SExpr],
    script: &Script,
    real: bool,
    nonlinear: bool,
    required: UnsatEvidenceLevel,
    control: &Rc<CheckControl>,
) -> Option<Model> {
    let mut trial = normalized(script, control)?;
    let budget = control.remaining().map_or(Duration::from_secs(20), |left| {
        (left / 4).min(Duration::from_secs(20))
    });
    let bounded = Rc::new(control.within(budget));
    match refine::solve(&mut trial, real, nonlinear, required, &bounded) {
        Outcome::Sat(model) => {
            let printed = super::model::print(script, &model).ok()?;
            super::judge::judge(commands, &printed).ok()?;
            Some(model)
        }
        Outcome::Unsat(_) | Outcome::Unknown(_) => None,
    }
}

#[cfg(test)]
#[path = "modulo_model_tests.rs"]
mod tests;
