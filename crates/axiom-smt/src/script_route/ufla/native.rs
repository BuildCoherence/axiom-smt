use super::*;
use crate::certify::integer_refutation::IntegerReceipt;

#[path = "native_seed.rs"]
mod seed;

pub(in super::super) struct NativeRefutation {
    binding: Rc<()>,
    receipt: IntegerReceipt,
    support: Vec<usize>,
}

impl NativeRefutation {
    pub(in super::super) fn current(&self, control: &CheckControl) -> bool {
        self.receipt.verifies(&self.binding, control)
    }

    pub(in super::super) fn support(&self) -> &[usize] {
        &self.support
    }
}

fn integer(script: &Script, id: Id) -> Option<Rational> {
    match script.arena.node(id) {
        Node::Number(value) if value.denom() == &1 => Some(value.clone()),
        Node::App(name, args) if name == "-" => {
            let [argument] = args.as_slice() else {
                return None;
            };
            match script.arena.node(*argument) {
                Node::Number(value) if value.denom() == &1 => Some(-value.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

fn ground(script: &Script, id: Id) -> bool {
    if *script.arena.sort(id) != Sort::Int {
        return false;
    }
    match script.arena.node(id) {
        Node::Number(_) => integer(script, id).is_some(),
        Node::Var(_) => true,
        Node::App(name, _) if name == "-" => integer(script, id).is_some(),
        Node::App(name, args) => script
            .functions
            .get(name.as_str())
            .is_some_and(|signature| {
                signature.result == Sort::Int
                    && signature.arguments.len() == args.len()
                    && signature.arguments.iter().all(|sort| *sort == Sort::Int)
                    && args.iter().all(|&arg| integer(script, arg).is_some())
            }),
        _ => false,
    }
}

fn singleton(script: &Script, id: Id) -> Option<Id> {
    let Node::App(name, args) = script.arena.node(id) else {
        return None;
    };
    let [left, right] = args.as_slice() else {
        return None;
    };
    if name != "=" || !ground(script, *left) || !ground(script, *right) {
        return None;
    }
    if integer(script, *right).is_some() {
        Some(*left)
    } else if integer(script, *left).is_some() {
        Some(*right)
    } else {
        None
    }
}

fn admitted(script: &Script, control: &CheckControl) -> Result<bool, String> {
    let mut pending = script.roots.clone();
    while let Some(id) = pending.pop() {
        control
            .poll()
            .map_err(|reason| format!("stopped: {reason:?}"))?;
        match script.arena.node(id) {
            Node::Bool(_) => {}
            Node::App(name, args) if name == "and" => pending.extend(args),
            Node::App(name, _) if name == "=" => {
                if singleton(script, id).is_none() {
                    return Ok(false);
                }
            }
            Node::App(name, args) if name == "distinct" && args.len() == 2 => {
                if !args.iter().all(|&id| ground(script, id)) {
                    return Ok(false);
                }
            }
            Node::App(name, args) if name == "not" && args.len() == 1 => {
                let Node::App(equal, terms) = script.arena.node(args[0]) else {
                    return Ok(false);
                };
                if equal != "=" || terms.len() != 2 || !terms.iter().all(|&id| ground(script, id)) {
                    return Ok(false);
                }
            }
            Node::App(name, args) if name == "or" => {
                let mut term = None;
                for &arg in args {
                    if matches!(script.arena.node(arg), Node::Bool(false)) {
                        continue;
                    }
                    let Some(next) = singleton(script, arg) else {
                        return Ok(false);
                    };
                    if term.is_some_and(|term| term != next) {
                        return Ok(false);
                    }
                    term = Some(next);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

pub(in super::super) fn refute(
    script: &Script,
    control: &Rc<CheckControl>,
) -> Result<Option<NativeRefutation>, String> {
    if !admitted(script, control)? {
        return Ok(None);
    }
    refute_core(script, control)
}

pub(in super::super) fn refute_core(
    script: &Script,
    control: &Rc<CheckControl>,
) -> Result<Option<NativeRefutation>, String> {
    if let Some(positions) = seed::select(script, control)? {
        if positions.len() < script.roots.len() {
            if let Some(refutation) = NativeRefutation::check_seed(script, &positions, control)? {
                return Ok(Some(refutation));
            }
        }
    }
    let abstraction = Abstraction::new(script, &script.roots);
    let text = abstraction.print(script, &script.roots, false)?;
    NativeRefutation::check_abstraction(script, &text, control)
}

impl NativeRefutation {
    fn check_seed(
        script: &Script,
        positions: &[usize],
        control: &Rc<CheckControl>,
    ) -> Result<Option<Self>, String> {
        let mut selected = script.clone();
        selected.roots.clear();
        let mut previous = None;
        for &position in positions {
            control
                .poll()
                .map_err(|reason| format!("stopped: {reason:?}"))?;
            if previous.is_some_and(|previous| previous >= position) {
                return Err("unordered original seed occurrences".into());
            }
            let root = script
                .roots
                .get(position)
                .ok_or("foreign original seed occurrence")?;
            selected.roots.push(*root);
            previous = Some(position);
        }
        if !admitted(&selected, control)? {
            return Ok(None);
        }
        let abstraction = Abstraction::new(&selected, &selected.roots);
        let text = abstraction.print(&selected, &selected.roots, false)?;
        let Some(mut refutation) = Self::check_abstraction(&selected, &text, control)? else {
            return Ok(None);
        };
        let mut support = Vec::with_capacity(refutation.support.len());
        for &position in &refutation.support {
            control
                .poll()
                .map_err(|reason| format!("stopped: {reason:?}"))?;
            support.push(
                *positions
                    .get(position)
                    .ok_or("foreign selected occurrence support")?,
            );
        }
        refutation.support = support;
        if !refutation.current(control) {
            return Err("missing current selected Full receipt".into());
        }
        Ok(Some(refutation))
    }

    pub(in super::super) fn check_abstraction(
        script: &Script,
        text: &str,
        control: &Rc<CheckControl>,
    ) -> Result<Option<Self>, String> {
        let mut arithmetic = ArithmeticScript::new("QF_LIA").expect("integer lane");
        let mut reader = FormReader::new("integer abstraction");
        reader
            .feed(text.as_bytes())
            .map_err(|reason| format!("abstraction: {reason:?}"))?;
        reader.finish();
        let mut forms = Vec::new();
        while let ReadOutcome::Item(form) = reader
            .next_form()
            .map_err(|reason| format!("abstraction: {reason:?}"))?
        {
            forms.push(form.to_sexpr());
            arithmetic.command(form);
        }
        admit_round(script, &forms, &[], false)?;
        let binding = Rc::new(());
        let (answer, receipt, support) = arithmetic.check_full(control.clone(), binding.clone());
        control
            .poll()
            .map_err(|reason| format!("stopped: {reason:?}"))?;
        match answer {
            ScriptAnswer::Unsat => {
                let receipt = receipt
                    .filter(|receipt| receipt.verifies(&binding, control))
                    .ok_or("missing current Full integer receipt")?;
                let support = support.ok_or("missing original occurrence support")?;
                if support
                    .iter()
                    .any(|&position| position >= script.roots.len())
                {
                    return Err("foreign original occurrence support".into());
                }
                Ok(Some(NativeRefutation {
                    binding,
                    receipt,
                    support,
                }))
            }
            ScriptAnswer::Sat | ScriptAnswer::Unknown(_) => Ok(None),
            ScriptAnswer::Defect(reason) => Err(format!("integer checking: {reason}")),
        }
    }
}

#[cfg(test)]
#[path = "native_seed_tests.rs"]
mod seed_tests;
