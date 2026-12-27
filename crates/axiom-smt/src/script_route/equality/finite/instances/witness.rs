//! Instantiate unary universals on witnesses, one layer at a time.
//! In any source model a positive existential can choose a fresh constant
//! satisfying its body whenever true (arbitrary otherwise). Each ground
//! instance makes its own choices, even for the same source existential.
//! This extends the model to every generated assertion. Only a checked
//! contradiction in this weaker problem transfers back to the source.

use super::*;

struct Grounding<'a> {
    control: &'a CheckControl,
    left: usize,
    bindings: Vec<(&'a str, SExpr)>,
    witnesses: Vec<(&'a str, SExpr)>,
    forms: Vec<SExpr>,
}

fn binder(e: &SExpr) -> Option<(&str, &SExpr)> {
    let [var] = list(e)? else { return None };
    let [name, sort] = list(var)? else {
        return None;
    };
    Some((atom(name)?, sort))
}

impl<'a> Grounding<'a> {
    fn term(&mut self, e: &'a SExpr, positive: Option<bool>, depth: usize) -> Option<SExpr> {
        self.control.poll().ok()?;
        self.left = self.left.checked_sub(1)?;
        if depth > 64 {
            return None;
        }
        if let Some(name) = atom(e) {
            let bound = self.bindings.iter().rev().find(|(n, _)| *n == name);
            return Some(bound.map_or(e, |(_, value)| value).clone());
        }
        let (head, args) = list(e)?.split_first()?;
        let op = atom(head);
        match op {
            Some("exists") if positive == Some(true) => {
                let [vars, body] = args else { return None };
                let (name, sort) = binder(vars)?;
                let ty = atom(sort)?;
                let k = symbol(head, &format!("{PREFIX}w{}", self.witnesses.len()));
                self.forms.push(group(
                    e,
                    vec![symbol(head, "declare-const"), k.clone(), sort.clone()],
                ));
                self.witnesses.push((ty, k.clone()));
                self.bindings.push((name, k));
                let result = self.term(body, positive, depth + 1);
                self.bindings.pop();
                return result;
            }
            Some("exists" | "forall" | "let" | "match" | "!" | "as" | "_") => return None,
            None => {
                let [under, test, ctor] = list(head)? else {
                    return None;
                };
                if atom(under)? != "_" || atom(test)? != "is" || atom(ctor).is_none() {
                    return None;
                }
            }
            _ => {}
        }
        let mut children = vec![head.clone()];
        for (i, arg) in args.iter().enumerate() {
            let polarity = match op {
                Some("and" | "or") => positive,
                Some("not") if args.len() == 1 => positive.map(|p| !p),
                Some("=>") if args.len() == 2 => positive.map(|p| if i == 0 { !p } else { p }),
                Some("ite") if args.len() == 3 && i != 0 => positive,
                _ => None,
            };
            children.push(self.term(arg, polarity, depth + 1)?);
        }
        Some(group(e, children))
    }

    fn assert(&mut self, body: &'a SExpr) -> Option<()> {
        let term = self.term(body, Some(true), 0)?;
        self.forms
            .push(group(body, vec![symbol(body, "assert"), term]));
        Some(())
    }
}

pub(super) fn ground<'a>(
    assertions: &[(&'a SExpr, &'a SExpr)],
    samples: &Samples<'a>,
    control: &'a CheckControl,
) -> Option<Vec<SExpr>> {
    let mut g = Grounding {
        control,
        left: MAX_NODES,
        bindings: Vec::new(),
        witnesses: Vec::new(),
        forms: Vec::new(),
    };
    let mut rules = Vec::new();
    for &(_, term) in assertions {
        control.poll().ok()?;
        if let Some([head, vars, body]) = list(term) {
            if atom(head) == Some("forall") {
                let (name, sort) = binder(vars)?;
                rules.push((atom(sort)?, name, body));
                continue;
            }
        }
        g.assert(term)?;
    }
    if g.witnesses.is_empty() {
        return None;
    }
    // Truncate the instance set, never an individual assertion.
    let mut start = 0;
    for _ in 0..3 {
        let stop = g.witnesses.len().min(96);
        if start == stop {
            break;
        }
        for i in start..stop {
            let (sort, value) = g.witnesses[i].clone();
            for &(input, var, body) in &rules {
                control.poll().ok()?;
                if sort == input {
                    g.bindings.push((var, value.clone()));
                    g.assert(body)?;
                    g.bindings.pop();
                }
            }
        }
        start = stop;
    }
    // A separate axiom may constrain global constants even when no
    // generated witness had its input sort.
    for (sort, var, body) in rules {
        control.poll().ok()?;
        if !g.witnesses[..start].iter().any(|(s, _)| *s == sort) {
            if let Some(value) = samples.terms.get(sort).and_then(|v| v.first()) {
                g.bindings.push((var, value.clone()));
                g.assert(body)?;
                g.bindings.pop();
            }
        }
    }
    Some(g.forms)
}
