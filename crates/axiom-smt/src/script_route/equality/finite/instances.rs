//! A checked contradiction of ground instances refutes universal axioms.
//! No cardinality or coverage assumption is made about the sampled terms.

use super::*;
mod witness;

#[derive(Default)]
struct Samples<'a> {
    terms: HashMap<&'a str, Vec<SExpr>>,
    selectors: Vec<(&'a str, &'a SExpr, &'a str)>,
}

impl<'a> Samples<'a> {
    fn datatype(&mut self, sort: &'a SExpr, body: &'a SExpr) -> Option<()> {
        let input = atom(sort)?;
        for constructor in list(body)? {
            let (name, fields) = list(constructor)?.split_first()?;
            if fields.is_empty() {
                self.terms.entry(input).or_default().push(name.clone());
            }
            for field in fields {
                let [selector, output] = list(field)? else {
                    return None;
                };
                self.selectors.push((input, selector, atom(output)?));
            }
        }
        Some(())
    }

    fn project(&mut self, control: &CheckControl) -> Option<()> {
        // Take just one selector step, including across recursive fields.
        let mut added = Vec::new();
        for &(input, selector, output) in &self.selectors {
            for value in self.terms.get(input).into_iter().flatten() {
                control.poll().ok()?;
                if added.len() >= 128 {
                    return None;
                }
                added.push((
                    output,
                    group(selector, vec![selector.clone(), value.clone()]),
                ));
            }
        }
        for (sort, value) in added {
            self.terms.entry(sort).or_default().push(value);
        }
        Some(())
    }

    fn ground_equalities(&mut self, term: &SExpr) -> Option<()> {
        let mut pending = vec![term];
        let mut nodes = 0;
        let mut equalities = Vec::new();
        while let Some(expr) = pending.pop() {
            nodes += 1;
            if nodes > 32 {
                return Some(());
            }
            if let Some(items) = list(expr) {
                match atom(items.first()?) {
                    Some("forall" | "exists" | "let" | "!" | "match") => return Some(()),
                    Some("=") => equalities.push(expr),
                    _ => {}
                }
                pending.extend(items);
            }
        }
        if !equalities.is_empty() {
            self.terms
                .entry("Bool")
                .or_default()
                .extend(equalities.into_iter().cloned());
        }
        Some(())
    }
}

fn attempt_instances(levels: &[Vec<SExpr>], control: Rc<CheckControl>) -> Option<()> {
    let mut pending = levels.iter().flatten().collect::<Vec<_>>();
    let mut left = MAX_NODES;
    let mut exists = false;
    let mut fresh = true;
    while let Some(expr) = pending.pop() {
        control.poll().ok()?;
        left = left.checked_sub(1)?;
        match &expr.kind {
            SExprKind::List(xs) => pending.extend(xs),
            SExprKind::Atom(t) if t.kind == TokenKind::QuotedSymbol => return None,
            SExprKind::Atom(t) => {
                exists |= t.text == "exists";
                fresh &= !t.text.starts_with(PREFIX);
            }
        }
    }
    let mut driver = crate::script_route::driver("QF_UFDT")?;
    let mut samples = Samples::default();
    let mut assertions = Vec::new();
    let mut quantified = false;
    for command in levels.iter().flatten() {
        control.poll().ok()?;
        let (op, args) = list(command)?.split_first()?;
        match (atom(op)?, args) {
            ("declare-sort", [_, _]) => {}
            ("declare-fun", [name, params, sort]) => {
                if list(params)?.is_empty() {
                    samples
                        .terms
                        .entry(atom(sort)?)
                        .or_default()
                        .push(name.clone());
                }
            }
            ("declare-const", [name, sort]) => {
                samples
                    .terms
                    .entry(atom(sort)?)
                    .or_default()
                    .push(name.clone());
            }
            ("declare-datatype", [name, body]) => samples.datatype(name, body)?,
            ("declare-datatypes", [names, bodies]) => {
                for (decl, body) in list(names)?.iter().zip(list(bodies)?) {
                    let [name, arity] = list(decl)? else {
                        return None;
                    };
                    if atom(arity)? != "0" {
                        return None;
                    }
                    samples.datatype(name, body)?;
                }
            }
            ("assert", [term]) => {
                if list(term).and_then(|xs| xs.first()).and_then(atom) == Some("forall") {
                    quantified = true;
                } else {
                    samples.ground_equalities(term)?;
                }
                assertions.push((op, term));
                continue;
            }
            _ => return None,
        }
        driver
            .command(Syntax::from_tree(command).root(), &control)
            .ok()?;
    }
    if !quantified || samples.selectors.is_empty() {
        return None;
    }
    if exists {
        if !fresh {
            return None;
        }
        for form in witness::ground(&assertions, &samples, &control)? {
            driver
                .command(Syntax::from_tree(&form).root(), &control)
                .ok()?;
        }
        return matches!(driver.check(control).ok()?, Decision::Unsat).then_some(());
    }
    samples.project(&control)?;
    let mut expansion = Expansion {
        domains: samples.terms,
        bindings: Vec::new(),
        left: MAX_NODES,
        control: &control,
    };
    for (op, term) in assertions {
        let body = expansion.term(term, 0, Scope::UniversalPrefix)?;
        let form = group(op, vec![op.clone(), body]);
        driver
            .command(Syntax::from_tree(&form).root(), &control)
            .ok()?;
    }
    matches!(driver.check(control).ok()?, Decision::Unsat).then_some(())
}

pub(in crate::script_route::equality) fn refutes(
    levels: &[Vec<SExpr>],
    parent: &CheckControl,
) -> Option<()> {
    let control = Rc::new(parent.within_work(1 << 22));
    let result = attempt_instances(levels, Rc::clone(&control));
    parent.propagate_stop(&control).ok()?;
    parent.poll().ok()?;
    result
}
