//! Syntax-composed candidate words; only the original evaluator can publish them.

use super::form::Form;
use super::script::Lowered;
use super::stab::{Membership, System};
use super::stab_lazy::{checked_membership_word, MembershipDecision};
use super::stab_reader::read_expr;
use super::RegExpr;
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::NfaBudget;
use crate::regular_language::CodePoint;

// Match the evaluator's four-MiB word ceiling; bound intermediate copying too.
const WORD_BOUND: usize = 1 << 20;
const COPY_BOUND: usize = 1 << 22;
const LEAF_BUDGET: NfaBudget = NfaBudget::new(4096, 65_536, 1 << 20);

enum Task<'a> {
    Visit(&'a RegExpr),
    Concat,
    Repeat(u32),
}

fn counted(expression: &RegExpr) -> bool {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        match expression {
            RegExpr::Pow { exponent, .. } if *exponent > 1 => return true,
            RegExpr::Loop { lower, .. } if *lower > 1 => return true,
            RegExpr::Concat { e0, e1 }
            | RegExpr::Union { e0, e1 }
            | RegExpr::Inter { e0, e1 }
            | RegExpr::Diff { e0, e1 } => pending.extend([e0.as_ref(), e1.as_ref()]),
            RegExpr::Comp(e)
            | RegExpr::Star(e)
            | RegExpr::Plus(e)
            | RegExpr::Opt(e)
            | RegExpr::Pow { base: e, .. }
            | RegExpr::Loop { base: e, .. } => pending.push(e),
            _ => {}
        }
    }
    false
}

fn word(expression: &RegExpr, control: &CheckControl) -> Option<Vec<CodePoint>> {
    let mut tasks = vec![Task::Visit(expression)];
    let mut words: Vec<Vec<CodePoint>> = Vec::new();
    let mut copying = COPY_BOUND;
    while let Some(task) = tasks.pop() {
        control.poll().ok()?;
        match task {
            Task::Visit(expression) => match expression {
                RegExpr::None => return None,
                RegExpr::All | RegExpr::Star(_) | RegExpr::Opt(_) => words.push(Vec::new()),
                RegExpr::AllChar => words.push(vec![CodePoint::new(0)?]),
                RegExpr::Range { lo, hi } => {
                    if lo > hi {
                        return None;
                    }
                    words.push(vec![*lo]);
                }
                RegExpr::ToRe { word } => {
                    copying = copying.checked_sub(word.len())?;
                    if word.len() > WORD_BOUND {
                        return None;
                    }
                    words.push(word.clone());
                }
                RegExpr::Concat { e0, e1 } => {
                    tasks.extend([Task::Concat, Task::Visit(e1), Task::Visit(e0)])
                }
                RegExpr::Plus(base) => tasks.push(Task::Visit(base)),
                RegExpr::Pow { exponent, base } => {
                    if *exponent == 0 {
                        words.push(Vec::new());
                    } else {
                        tasks.extend([Task::Repeat(*exponent), Task::Visit(base)]);
                    }
                }
                RegExpr::Loop { lower, upper, base } => {
                    if lower > upper {
                        return None;
                    }
                    if *lower == 0 {
                        words.push(Vec::new());
                    } else {
                        tasks.extend([Task::Repeat(*lower), Task::Visit(base)]);
                    }
                }
                _ => {
                    if counted(expression) {
                        return None;
                    }
                    let system = System {
                        nvars: 1,
                        equations: Vec::new(),
                        memberships: vec![Membership {
                            idx: 0,
                            var: 0,
                            expr: expression.clone(),
                            positive: true,
                        }],
                    };
                    let MembershipDecision::Word(found) =
                        checked_membership_word(&system, 0, LEAF_BUDGET, control).ok()?
                    else {
                        return None;
                    };
                    copying = copying.checked_sub(found.len())?;
                    if found.len() > WORD_BOUND {
                        return None;
                    }
                    words.push(found);
                }
            },
            Task::Concat => {
                let right = words.pop()?;
                let mut left = words.pop()?;
                let length = left.len().checked_add(right.len())?;
                if length > WORD_BOUND {
                    return None;
                }
                copying = copying.checked_sub(length)?;
                left.extend(right);
                words.push(left);
            }
            Task::Repeat(count) => {
                let base = words.pop()?;
                let count = usize::try_from(count).ok()?;
                let length = base.len().checked_mul(count)?;
                if length > WORD_BOUND {
                    return None;
                }
                copying = copying.checked_sub(length)?;
                let mut repeated = Vec::with_capacity(length);
                if !base.is_empty() {
                    for _ in 0..count {
                        control.poll().ok()?;
                        repeated.extend_from_slice(&base);
                    }
                }
                words.push(repeated);
            }
        }
    }
    words.pop()
}

fn concatenation(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    words: &[Option<Vec<CodePoint>>],
    control: &CheckControl,
) -> Option<Vec<CodePoint>> {
    let mut pending = vec![form];
    let mut result = Vec::new();
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        let part = match form {
            Form::Str(part) => part.as_slice(),
            Form::Sym(name) => words.get(*names.get(name.as_str())?)?.as_ref()?.as_slice(),
            Form::List(_) if form.head() == Some("str.++") => {
                pending.extend(form.args()?.iter().rev());
                continue;
            }
            _ => return None,
        };
        if result.len().checked_add(part.len())? > WORD_BOUND {
            return None;
        }
        result.extend_from_slice(part);
    }
    Some(result)
}

pub(super) fn model(lowered: &Lowered, control: &CheckControl) -> Option<Vec<Vec<CodePoint>>> {
    if lowered
        .declarations
        .iter()
        .any(|d| d.sort.sym_text() != Some("String"))
    {
        return None;
    }
    if let Some(words) = diverse_model(lowered, control) {
        return Some(words);
    }
    let mut pending: Vec<&Form> = lowered.assertions.iter().collect();
    let mut atoms = Vec::new();
    let mut indexed = false;
    let mut syntax = pending.clone();
    while let Some(form) = syntax.pop() {
        control.poll().ok()?;
        if matches!(form.sym_text(), Some("re.loop" | "re.^")) {
            indexed = true;
        }
        if let Form::List(items) = form {
            syntax.extend(items);
        }
    }
    if !indexed {
        return None;
    }
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        if form.head() == Some("and") {
            pending.extend(form.args()?);
        } else {
            atoms.push(form);
        }
    }
    let names: FxHashMap<&str, usize> = lowered
        .declarations
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    let mut words = vec![None; names.len()];
    for form in &atoms {
        if let (Some("str.in_re"), Some([Form::Sym(name), expression])) = (form.head(), form.args())
        {
            let variable = *names.get(name.as_str())?;
            if words[variable].is_none() {
                words[variable] = Some(word(&read_expr(expression, 0).ok()?, control)?);
            }
        }
    }
    for _ in 0..=names.len() {
        let mut changed = false;
        for form in &atoms {
            if let (Some("="), Some([left, right])) = (form.head(), form.args()) {
                for (target, source) in [(left, right), (right, left)] {
                    if let Form::Sym(name) = target {
                        let Some(&variable) = names.get(name.as_str()) else {
                            continue;
                        };
                        if words[variable].is_none() {
                            if let Some(value) = concatenation(source, &names, &words, control) {
                                words[variable] = Some(value);
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    words.into_iter().collect()
}

fn diverse_model(lowered: &Lowered, control: &CheckControl) -> Option<Vec<Vec<CodePoint>>> {
    use super::driver::LENGTH_BUDGETS;
    use super::length::{
        fixed::{fixed_words, FixedInput},
        length_model,
        lowered::script_of,
        IntegerPolicy, LengthCache,
    };
    use std::rc::Rc;
    if lowered.declarations.len() != 2 {
        return None;
    }
    let names: Vec<_> = lowered
        .declarations
        .iter()
        .map(|d| d.name.as_str())
        .collect();
    let mut pending: Vec<_> = lowered.assertions.iter().collect();
    let mut assertions = Vec::new();
    let mut unequal = None;
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        if form.head() == Some("and") {
            pending.extend(form.args()?);
            continue;
        }
        let equation = match (form.head(), form.args()) {
            (Some("not"), Some([equation])) if equation.head() == Some("=") => Some(equation),
            (Some("distinct"), _) => Some(form),
            _ => None,
        };
        if let Some(equation) = equation {
            if let Some([Form::Sym(a), Form::Sym(b)]) = equation.args() {
                if a != b && names.contains(&a.as_str()) && names.contains(&b.as_str()) {
                    unequal = Some(names.iter().position(|&name| name == b)?);
                    continue;
                }
            }
        }
        assertions.push(form.clone());
    }
    let variable = unequal?;
    let local = Rc::new(control.within_work(COPY_BOUND));
    let projected = Lowered {
        originals: None,
        reglan: None,
        declarations: lowered.declarations.clone(),
        assertions,
    };
    let script = script_of(&projected).ok()?;
    let mut model = length_model(
        &script.script,
        &LENGTH_BUDGETS,
        &local,
        &mut LengthCache::default(),
        IntegerPolicy::LeastFill,
    )
    .ok()?;
    let lengths: Vec<u64> = model
        .values
        .get(..lowered.declarations.len())?
        .iter()
        .map(|value| u64::try_from(value.as_small()?).ok())
        .collect::<Option<_>>()?;
    let equations = [];
    let words = {
        let input = FixedInput {
            lengths: &lengths,
            automata: &model.automata,
            constrained: &[true, true],
            equations: &equations,
            fresh: &[],
        };
        fixed_words(&input, &LENGTH_BUDGETS, &local).ok()?
    };
    if words[0] != words[1] {
        control.propagate_stop(&local).ok()?;
        return (!local.work_exhausted()).then_some(words);
    }
    let literal = super::Builder::new(LEAF_BUDGET)
        .build(
            &RegExpr::ToRe {
                word: words[variable].clone(),
            },
            &local,
        )
        .ok()?;
    model.automata[variable] = crate::engine::nfa::boolean::difference(
        &model.automata[variable],
        literal.nfa(),
        &LEAF_BUDGET,
        &local,
    )
    .ok()?
    .into_nfa();
    let input = FixedInput {
        lengths: &lengths,
        automata: &model.automata,
        constrained: &[true, true],
        equations: &equations,
        fresh: &[],
    };
    let words = fixed_words(&input, &LENGTH_BUDGETS, &local).ok()?;
    control.propagate_stop(&local).ok()?;
    (!local.work_exhausted()).then_some(words)
}
