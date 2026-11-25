use std::collections::{BTreeMap, BTreeSet};

use super::form::Form;
use super::script::{Declined, Lowered, MAX_EXPANDED_NODES, MAX_NESTING};
use super::source::Originals;
use crate::check_control::CheckControl;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Context {
    pub(super) originals: Originals,
    pub(super) values: BTreeMap<String, Form>,
}

struct Definitions<'a> {
    sorts: BTreeMap<&'a str, &'a str>,
    equations: BTreeMap<&'a str, Vec<&'a Form>>,
    values: BTreeMap<String, Form>,
    visiting: BTreeSet<&'a str>,
    fuel: usize,
    control: &'a CheckControl,
}

fn copy_value(
    value: &Form,
    control: &CheckControl,
    fuel: &mut usize,
    depth: usize,
) -> Result<Form, Declined> {
    control.poll().map_err(Declined::Stopped)?;
    if depth.saturating_add(super::script::nesting(value)) > MAX_NESTING {
        return Err("regular-language substitution depth bound".into());
    }
    *fuel = fuel
        .checked_sub(super::script::size(value))
        .ok_or("regular-language substitution work bound")?;
    Ok(value.clone())
}

impl Definitions<'_> {
    fn value(&mut self, name: &str, depth: usize) -> Result<Form, Declined> {
        self.charge(depth)?;
        if let Some(value) = self.values.get(name) {
            return copy_value(value, self.control, &mut self.fuel, depth);
        }
        let (&key, equations) = self
            .equations
            .get_key_value(name)
            .ok_or("a regular-language constant without a definition")?;
        if !self.visiting.insert(key) {
            return Err("cyclic regular-language definitions".into());
        }
        let equations = equations.clone();
        let mut chosen = None;
        for rhs in equations {
            let value = self.expand(rhs, depth + 1)?;
            if self.sorts[name] == "RegLan" {
                super::binding::regex(&value, self.control, 0)?;
            } else if !matches!(value, Form::Str(_)) {
                return Err("a string pin without a literal".into());
            }
            if chosen.is_none() {
                chosen = Some(value);
            }
        }
        self.visiting.remove(key);
        let value = chosen.ok_or("an empty regular-language definition")?;
        let cached = copy_value(&value, self.control, &mut self.fuel, depth)?;
        self.values.insert(name.to_owned(), cached);
        Ok(value)
    }

    fn charge(&mut self, depth: usize) -> Result<(), Declined> {
        self.control.poll().map_err(Declined::Stopped)?;
        self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or("regular-language substitution work bound")?;
        if depth > MAX_NESTING {
            return Err("regular-language substitution depth bound".into());
        }
        Ok(())
    }

    fn expand(&mut self, form: &Form, depth: usize) -> Result<Form, Declined> {
        self.charge(depth)?;
        match form {
            Form::Sym(name) if self.sorts.contains_key(name.as_str()) => {
                self.value(name, depth + 1)
            }
            Form::List(items) => {
                let (head, args) = items
                    .split_first()
                    .ok_or("an empty regular-language term")?;
                if head
                    .sym_text()
                    .is_some_and(|name| self.sorts.contains_key(name))
                {
                    return Err("a declared constant applied as an operator".into());
                }
                let mut result = vec![copy_value(head, self.control, &mut self.fuel, depth + 1)?];
                for arg in args {
                    result.push(self.expand(arg, depth + 1)?);
                }
                Ok(Form::List(result))
            }
            _ => Ok(form.clone()),
        }
    }
}

fn conjuncts<'a>(form: &'a Form, atoms: &mut Vec<&'a Form>) {
    if let (Some("and"), Some(args)) = (form.head(), form.args()) {
        for arg in args {
            conjuncts(arg, atoms);
        }
    } else {
        atoms.push(form);
    }
}

fn substitute(
    form: &Form,
    values: &BTreeMap<String, Form>,
    control: &CheckControl,
    fuel: &mut usize,
    depth: usize,
) -> Result<Form, Declined> {
    control.poll().map_err(Declined::Stopped)?;
    *fuel = fuel
        .checked_sub(1)
        .ok_or("regular-language substitution work bound")?;
    if depth > MAX_NESTING {
        return Err("regular-language substitution depth bound".into());
    }
    match form {
        Form::Sym(name) => match values.get(name) {
            Some(value) => copy_value(value, control, fuel, depth),
            None => Ok(form.clone()),
        },
        Form::List(items) => {
            let (head, args) = items.split_first().ok_or("an empty application")?;
            if head
                .sym_text()
                .is_some_and(|name| values.contains_key(name))
            {
                return Err("a declared constant applied as an operator".into());
            }
            let mut result = vec![copy_value(head, control, fuel, depth + 1)?];
            for arg in args {
                result.push(substitute(arg, values, control, fuel, depth + 1)?);
            }
            Ok(Form::List(result))
        }
        _ => Ok(form.clone()),
    }
}

fn contains_name(
    form: &Form,
    names: &BTreeSet<&str>,
    control: &CheckControl,
) -> Result<bool, Declined> {
    let mut pending = vec![form];
    while let Some(node) = pending.pop() {
        control.poll().map_err(Declined::Stopped)?;
        match node {
            Form::Sym(name) if names.contains(name.as_str()) => return Ok(true),
            Form::List(items) => pending.extend(items),
            _ => {}
        }
    }
    Ok(false)
}

fn relation_result<T>(result: Result<T, Declined>) -> Result<Option<T>, Declined> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(Declined::Outside(_)) => Ok(None),
        Err(reason @ Declined::Stopped(_)) => Err(reason),
    }
}

fn relation(
    form: &Form,
    names: &BTreeSet<&str>,
    control: &CheckControl,
) -> Result<Option<bool>, Declined> {
    if let (Some("not"), Some([arg])) = (form.head(), form.args()) {
        return relation(arg, names, control).map(|value| value.map(|v| !v));
    }
    if contains_name(form, names, control)? {
        return Ok(None);
    }
    if let (Some("str.in_re"), Some([word, regex])) = (form.head(), form.args()) {
        let Ok(word) = super::binding::literal(word) else {
            return Ok(None);
        };
        let Some(root) = relation_result(super::binding::regex(regex, control, 0))? else {
            return Ok(None);
        };
        return relation_result(
            super::stab_validate::membership_independent(
                &root,
                &word,
                super::driver::STAB_BUDGET,
                control,
            )
            .map_err(|error| match error {
                crate::engine::nfa::NfaError::Stopped(reason) => Declined::Stopped(reason),
                other => {
                    Declined::Outside(format!("closed regular-language membership: {other:?}"))
                }
            }),
        );
    }
    let (Some(op @ ("=" | "distinct")), Some(args)) = (form.head(), form.args()) else {
        return Ok(None);
    };
    if args.len() < 2 {
        return Ok(None);
    }
    let Some(roots) = relation_result(
        args.iter()
            .map(|arg| super::binding::regex(arg, control, 0))
            .collect::<Result<Vec<_>, _>>(),
    )?
    else {
        return Ok(None);
    };
    let mut truth = true;
    for (i, left) in roots.iter().enumerate() {
        let others = if op == "=" {
            &roots[i + 1..(i + 2).min(roots.len())]
        } else {
            &roots[i + 1..]
        };
        for right in others {
            let Some(equal) =
                relation_result(super::reglan_relation::compare(left, right, control))?
            else {
                return Ok(None);
            };
            truth &= if op == "=" { equal } else { !equal };
        }
    }
    Ok(Some(truth))
}

pub(super) fn reduce(
    lowered: &Lowered,
    control: &CheckControl,
) -> Result<Option<Lowered>, Declined> {
    let originals = lowered
        .originals
        .as_ref()
        .ok_or("missing regular-language originals")?;
    let mut atoms = Vec::new();
    for assertion in &lowered.assertions {
        conjuncts(assertion, &mut atoms);
    }
    let has_languages = lowered
        .declarations
        .iter()
        .any(|d| d.sort.sym_text() == Some("RegLan"));
    let declared: BTreeSet<_> = lowered
        .declarations
        .iter()
        .map(|d| d.name.as_str())
        .collect();
    let mut has_relations = false;
    if !has_languages {
        for atom in &atoms {
            let body = match (atom.head(), atom.args()) {
                (Some("not"), Some([body])) => body,
                _ => *atom,
            };
            if contains_name(body, &declared, control)? {
                continue;
            }
            let candidates = match (body.head(), body.args()) {
                (Some("str.in_re"), Some([word, regex]))
                    if super::binding::literal(word).is_ok() =>
                {
                    std::slice::from_ref(regex)
                }
                (Some("=" | "distinct"), Some(args)) => args,
                _ => &[],
            };
            for candidate in candidates {
                if relation_result(super::binding::regex(candidate, control, 0))?.is_some() {
                    has_relations = true;
                    break;
                }
            }
            if has_relations {
                break;
            }
        }
    }
    if !has_languages && !has_relations {
        return Ok(None);
    }
    originals.matches(lowered, control)?;
    let sorts: BTreeMap<_, _> = lowered
        .declarations
        .iter()
        .map(|d| (d.name.as_str(), d.sort.sym_text().unwrap_or("")))
        .collect();
    let mut equations: BTreeMap<&str, Vec<&Form>> = BTreeMap::new();
    for atom in &atoms {
        let (Some("="), Some(args)) = (atom.head(), atom.args()) else {
            continue;
        };
        if args.len() < 2 {
            continue;
        }
        let defined = args.iter().position(|arg| {
            arg.sym_text()
                .is_some_and(|name| sorts.get(name) == Some(&"RegLan"))
        });
        for (i, arg) in args.iter().enumerate() {
            let Some(name) = arg.sym_text() else { continue };
            match sorts.get(name).copied() {
                Some("RegLan") if defined == Some(i) => {
                    for (j, rhs) in args.iter().enumerate() {
                        if i != j {
                            equations.entry(name).or_default().push(rhs);
                        }
                    }
                }
                Some("String") if args.len() == 2 => {
                    let rhs = &args[1 - i];
                    if matches!(rhs, Form::Str(_)) {
                        equations.entry(name).or_default().push(rhs);
                    }
                }
                _ => {}
            }
        }
    }
    let names: Vec<_> = lowered
        .declarations
        .iter()
        .filter(|d| d.sort.sym_text() == Some("RegLan"))
        .map(|d| d.name.as_str())
        .collect();
    let mut definitions = Definitions {
        sorts,
        equations,
        values: BTreeMap::new(),
        visiting: BTreeSet::new(),
        fuel: MAX_EXPANDED_NODES,
        control,
    };
    for name in &names {
        definitions.value(name, 0)?;
    }
    let mut changed = !names.is_empty();
    let mut assertions = Vec::new();
    for atom in atoms {
        let expanded = substitute(atom, &definitions.values, control, &mut definitions.fuel, 0)?;
        match relation(&expanded, &declared, control)? {
            Some(true) => {
                changed = true;
            }
            Some(false) => {
                changed = true;
                assertions.push(Form::Sym("false".into()));
            }
            None => assertions.push(expanded),
        }
    }
    if !changed {
        return Ok(None);
    }
    let declarations = lowered
        .declarations
        .iter()
        .filter(|d| d.sort.sym_text() != Some("RegLan"))
        .cloned()
        .collect::<Vec<_>>();
    let context = Context {
        originals: originals.clone(),
        values: definitions.values,
    };
    Ok(Some(Lowered {
        originals: Some(Originals {
            declarations: declarations.clone(),
            assertion_definitions: vec![0; assertions.len()],
            assertions: assertions.clone(),
            definitions: Vec::new(),
        }),
        declarations,
        assertions,
        reglan: Some(Box::new(context)),
    }))
}

pub(super) fn verify(lowered: &Lowered, control: &CheckControl) -> Result<(), Declined> {
    let Some(context) = &lowered.reglan else {
        return Ok(());
    };
    let source = context.originals.expanded(control)?;
    let expected = reduce(&source, control)?.ok_or("a missing regular-language reduction")?;
    if expected.declarations != lowered.declarations
        || expected.assertions != lowered.assertions
        || expected.reglan != lowered.reglan
    {
        return Err("regular-language reduction binding mismatch".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;

    fn value() -> Form {
        Form::List(vec![
            Form::Sym("re.++".into()),
            Form::List(vec![Form::Sym("str.to_re".into()), Form::Str(Vec::new())]),
            Form::Sym("re.allchar".into()),
        ])
    }

    #[test]
    fn regular_language_cached_values_charge_size_and_nesting() {
        let control = CheckControl::new(&CheckLimits::default());
        for (fuel, depth) in [(2, 0), (MAX_EXPANDED_NODES, MAX_NESTING - 1)] {
            let mut definitions = Definitions {
                sorts: BTreeMap::new(),
                equations: BTreeMap::new(),
                values: BTreeMap::from([("R".into(), value())]),
                visiting: BTreeSet::new(),
                fuel,
                control: &control,
            };
            assert!(definitions.value("R", depth).is_err());
        }
    }

    #[test]
    fn regular_language_substitutions_charge_size_and_nesting() {
        let control = CheckControl::new(&CheckLimits::default());
        let values = BTreeMap::from([("R".into(), value())]);
        for (mut fuel, depth) in [(2, 0), (MAX_EXPANDED_NODES, MAX_NESTING - 1)] {
            assert!(
                substitute(&Form::Sym("R".into()), &values, &control, &mut fuel, depth,).is_err()
            );
        }
    }

    #[test]
    fn regular_language_unresolved_relations_keep_the_atom() {
        let control = CheckControl::new(&CheckLimits::default());
        for body in [
            "(assert (str.in_re \"a\" (re.++ R re.allchar)))",
            "(assert (str.in_re \"a\" (unread-regex)))",
            "(assert (= re.none (unread-regex)))",
        ] {
            let lowered = super::super::script::lower_script(body, &control).unwrap();
            assert_eq!(
                relation(&lowered.assertions[0], &BTreeSet::from(["R"]), &control),
                Ok(None),
                "{body}"
            );
        }
    }

    #[test]
    fn regular_language_incomplete_comparisons_keep_stops_distinct() {
        assert_eq!(
            relation_result::<bool>(Err(Declined::Outside("incomplete comparison".into()))),
            Ok(None)
        );
        let stopped = Declined::Stopped(crate::check_control::StopReason::Cancelled);
        assert_eq!(relation_result::<bool>(Err(stopped.clone())), Err(stopped));
    }

    #[test]
    fn regular_language_reduction_retains_unread_atoms() {
        let control = CheckControl::new(&CheckLimits::default());
        let lowered = super::super::script::lower_script(
            "(assert (= re.none re.none))(assert (str.in_re \"a\" (unread-regex)))",
            &control,
        )
        .unwrap();
        let reduced = reduce(&lowered, &control).unwrap().unwrap();
        assert_eq!(reduced.assertions, vec![lowered.assertions[1].clone()]);
    }
}
