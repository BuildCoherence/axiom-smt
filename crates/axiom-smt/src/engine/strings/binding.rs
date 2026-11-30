use super::form::Form;
use super::script::{Declined, Lowered, MAX_NESTING};
use super::stab::{Piece, System};
use super::stab_reader::Problem;
use super::RegExpr;
use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

pub(super) fn problem(
    lowered: &Lowered,
    problem: &Problem,
    control: &CheckControl,
) -> Result<(), Declined> {
    let mut atoms = Vec::new();
    for assertion in &lowered.assertions {
        conjuncts(assertion, &mut atoms, control)?;
    }
    match problem {
        Problem::Equations(system) => system_matches(lowered, &atoms, system, control),
        Problem::Letters(system) => {
            if lowered.declarations != system.declarations
                || atoms.iter().copied().ne(system.assertions.iter())
            {
                return Err("letter refutation source mismatch".into());
            }
            Ok(())
        }
    }
}

pub(super) fn checked_rewrite(
    lowered: &Lowered,
    checked: &super::stab_cert::Checked,
    control: &CheckControl,
) -> Result<(), Declined> {
    match checked.rewrite() {
        Some(rewrite) => rewrite_memberships(lowered, rewrite, checked.memberships(), control),
        None => {
            let mut atoms = Vec::new();
            for assertion in &lowered.assertions {
                conjuncts(assertion, &mut atoms, control)?;
            }
            let declarations: FxHashMap<_, _> = lowered
                .declarations
                .iter()
                .zip(0u32..)
                .filter(|(declaration, _)| declaration.sort.sym_text() == Some("String"))
                .map(|(declaration, index)| (declaration.name.as_str(), index))
                .collect();
            let mut seen = vec![false; atoms.len()];
            let mut variable_binding = None;
            let mut equivalent = FxHashSet::default();
            if checked.memberships().is_empty() {
                return Err("empty bound membership context".into());
            }
            for membership in checked.memberships() {
                let index = membership.idx as usize;
                let slot = seen
                    .get_mut(index)
                    .ok_or("unbound checked membership index")?;
                if std::mem::replace(slot, true) {
                    return Err("repeated checked membership index".into());
                }
                let (name, _, _) = membership_input(atoms[index])?;
                if !declarations.contains_key(name) {
                    return Err("undeclared checked membership variable".into());
                }
                if variable_binding.is_none() {
                    equivalent = aliases(&atoms, &declarations, name, control)?;
                }
                if !equivalent.contains(name)
                    || variable_binding.is_some_and(|variable| variable != membership.var)
                {
                    return Err("inconsistent checked membership variable binding".into());
                }
                variable_binding = Some(membership.var);
                let names = [(name, membership.var)].into_iter().collect();
                membership_matches(atoms[index], &names, membership, control)?;
            }
            Ok(())
        }
    }
}

fn aliases<'a>(
    atoms: &[&'a Form],
    declarations: &FxHashMap<&str, u32>,
    name: &'a str,
    control: &CheckControl,
) -> Result<FxHashSet<&'a str>, Declined> {
    let mut edges: FxHashMap<&str, Vec<&str>> = FxHashMap::default();
    for atom in atoms {
        control.poll().map_err(Declined::Stopped)?;
        if let (Some("="), Some([Form::Sym(left), Form::Sym(right)])) = (atom.head(), atom.args()) {
            if declarations.contains_key(left.as_str()) && declarations.contains_key(right.as_str())
            {
                edges.entry(left).or_default().push(right);
                edges.entry(right).or_default().push(left);
            }
        }
    }
    let mut reached = FxHashSet::default();
    let mut pending = vec![name];
    while let Some(name) = pending.pop() {
        control.poll().map_err(Declined::Stopped)?;
        if reached.insert(name) {
            if let Some(neighbours) = edges.get(name) {
                pending.extend(neighbours.iter().copied());
            }
        }
    }
    Ok(reached)
}

pub(super) fn conjunctive_subset(
    lowered: &Lowered,
    control: &CheckControl,
) -> Result<Lowered, Declined> {
    let declarations: Vec<_> = lowered
        .declarations
        .iter()
        .filter(|declaration| declaration.sort.sym_text() == Some("String"))
        .cloned()
        .collect();
    let names: FxHashMap<_, _> = declarations
        .iter()
        .zip(0u32..)
        .map(|(declaration, index)| (declaration.name.as_str(), index))
        .collect();
    let mut atoms = Vec::new();
    for assertion in &lowered.assertions {
        conjuncts(assertion, &mut atoms, control)?;
    }
    let mut assertions = Vec::new();
    for atom in atoms {
        control.poll().map_err(Declined::Stopped)?;
        if let Ok((variable, value)) = variable_equation(atom) {
            if variable
                .sym_text()
                .is_some_and(|name| names.contains_key(name))
            {
                if let Ok(word) = literal(value) {
                    assertions.push(Form::List(vec![
                        Form::Sym("str.in_re".into()),
                        variable.clone(),
                        Form::List(vec![Form::Sym("str.to_re".into()), Form::Str(word)]),
                    ]));
                    continue;
                }
            }
        }
        let equation = matches!((atom.head(), atom.args()), (Some("="), Some([left, right]))
            if pieces(left, &names).is_ok() && pieces(right, &names).is_ok());
        let membership = membership_input(atom).is_ok_and(|(name, _, _)| names.contains_key(name));
        if equation || membership {
            assertions.push(atom.clone());
        }
    }
    Ok(Lowered {
        declarations,
        assertions,
        originals: None,
        reglan: None,
    })
}

pub(super) fn rewrite_memberships(
    lowered: &Lowered,
    rewrite: &super::stab_letter_cert::LetterRewrite,
    memberships: &[super::stab::Membership],
    control: &CheckControl,
) -> Result<(), Declined> {
    let mut atoms = Vec::new();
    for assertion in &lowered.assertions {
        conjuncts(assertion, &mut atoms, control)?;
    }
    let names: FxHashMap<&str, u32> = lowered
        .declarations
        .iter()
        .zip(0u32..)
        .filter(|(declaration, _)| declaration.sort.sym_text() == Some("String"))
        .map(|(declaration, index)| (declaration.name.as_str(), index))
        .collect();
    let variable = |form: &Form| {
        form.sym_text()
            .and_then(|name| names.get(name))
            .copied()
            .ok_or_else(|| Declined::Outside("unbound letter variable".into()))
    };
    let atom = |index: u32| {
        atoms
            .get(index as usize)
            .copied()
            .ok_or_else(|| Declined::Outside("unbound letter assertion index".into()))
    };
    if !names.values().any(|index| *index == rewrite.source) || rewrite.chain.is_empty() {
        return Err("unbound letter source or chain".into());
    }
    let mut images = BTreeMap::new();
    let mut current = rewrite.source;
    for index in &rewrite.chain {
        control.poll().map_err(Declined::Stopped)?;
        let (output, term) = variable_equation(atom(*index)?)?;
        let (Some("str.replace_all"), Some([input, Form::Str(from), Form::Str(to)])) =
            (term.head(), term.args())
        else {
            return Err("unbound letter replacement operator".into());
        };
        let ([from], [to]) = (from.as_slice(), to.as_slice()) else {
            return Err("unbound letter replacement width".into());
        };
        if variable(input)? != current {
            return Err("unbound letter chain link".into());
        }
        current = variable(output)?;
        for image in images.values_mut() {
            if *image == *from {
                *image = *to;
            }
        }
        images.entry(*from).or_insert(*to);
    }
    let pin = |index, expected| -> Result<Vec<crate::regular_language::CodePoint>, Declined> {
        let (name, value) = variable_equation(atom(index)?)?;
        if variable(name)? != expected {
            return Err("unbound letter pin variable".into());
        }
        value
            .str_chars()
            .map(<[_]>::to_vec)
            .ok_or_else(|| "unbound letter pin value".into())
    };
    let target = pin(rewrite.pin, current)?;
    let containment = atom(rewrite.containment)?;
    let (Some("str.contains"), Some([subject, needle])) = (containment.head(), containment.args())
    else {
        return Err("unbound letter containment operator".into());
    };
    if variable(subject)? != rewrite.source {
        return Err("unbound letter containment variable".into());
    }
    let needle = match (needle, rewrite.needle_pin) {
        (Form::Str(word), None) => word.clone(),
        (Form::Sym(_), Some(index)) => pin(index, variable(needle)?)?,
        _ => return Err("unbound letter needle".into()),
    };
    let [inverse, containing] = memberships else {
        return Err("letter membership count mismatch".into());
    };
    for (index, membership) in memberships.iter().enumerate() {
        if membership.idx as usize != index || membership.var != inverse.var || !membership.positive
        {
            return Err("letter membership identity mismatch".into());
        }
    }
    if target.is_empty() {
        if inverse.expr != (RegExpr::ToRe { word: Vec::new() }) {
            return Err("empty letter inverse mismatch".into());
        }
    } else {
        let mut positions = Vec::new();
        let mut pending = vec![&inverse.expr];
        while let Some(expression) = pending.pop() {
            control.poll().map_err(Declined::Stopped)?;
            if let RegExpr::Concat { e0, e1 } = expression {
                pending.extend([e1.as_ref(), e0.as_ref()]);
            } else {
                positions.push(expression);
            }
        }
        if positions.len() != target.len() {
            return Err("letter inverse length mismatch".into());
        }
        for (position, letter) in positions.into_iter().zip(target) {
            let mut expected: Vec<_> = images
                .iter()
                .filter(|(_, image)| **image == letter)
                .map(|(point, _)| *point)
                .collect();
            if images.get(&letter).copied().unwrap_or(letter) == letter {
                expected.push(letter);
            }
            expected.sort_unstable();
            expected.dedup();
            if expected.is_empty() {
                if *position != RegExpr::None {
                    return Err("empty letter class mismatch".into());
                }
            } else {
                let mut supplied = Vec::new();
                let mut pending = vec![position];
                while let Some(expression) = pending.pop() {
                    control.poll().map_err(Declined::Stopped)?;
                    match expression {
                        RegExpr::Union { e0, e1 } => pending.extend([e1.as_ref(), e0.as_ref()]),
                        RegExpr::ToRe { word } if word.len() == 1 => supplied.push(word[0]),
                        _ => return Err("letter class constructor mismatch".into()),
                    }
                }
                if supplied != expected {
                    return Err("letter inverse image mismatch".into());
                }
            }
        }
    }
    let expected = RegExpr::Concat {
        e0: Box::new(RegExpr::All),
        e1: Box::new(RegExpr::Concat {
            e0: Box::new(RegExpr::ToRe { word: needle }),
            e1: Box::new(RegExpr::All),
        }),
    };
    if containing.expr != expected {
        return Err("letter containment language mismatch".into());
    }
    Ok(())
}

fn variable_equation(form: &Form) -> Result<(&Form, &Form), Declined> {
    match (form.head(), form.args()) {
        (Some("="), Some([variable @ Form::Sym(_), value]))
        | (Some("="), Some([value, variable @ Form::Sym(_)])) => Ok((variable, value)),
        _ => Err("unbound letter equation".into()),
    }
}

pub(super) fn conjuncts<'a>(
    form: &'a Form,
    atoms: &mut Vec<&'a Form>,
    control: &CheckControl,
) -> Result<(), Declined> {
    let mut pending = vec![form];
    while let Some(form) = pending.pop() {
        control.poll().map_err(Declined::Stopped)?;
        if let (Some("and"), Some(args)) = (form.head(), form.args()) {
            pending.extend(args.iter().rev());
        } else {
            atoms.push(form);
        }
    }
    Ok(())
}

fn system_matches(
    lowered: &Lowered,
    atoms: &[&Form],
    system: &System,
    control: &CheckControl,
) -> Result<(), Declined> {
    if usize::try_from(system.nvars).ok() != Some(lowered.declarations.len())
        || lowered
            .declarations
            .iter()
            .any(|d| d.sort.sym_text() != Some("String"))
        || system.equations.len() + system.memberships.len() != atoms.len()
    {
        return Err("string system declarations or assertion count mismatch".into());
    }
    let names: FxHashMap<&str, u32> = lowered
        .declarations
        .iter()
        .zip(0u32..)
        .map(|(d, i)| (d.name.as_str(), i))
        .collect();
    let mut seen = vec![false; atoms.len()];
    let mut original = |index: u32| -> Result<&Form, Declined> {
        control.poll().map_err(Declined::Stopped)?;
        let position = index as usize;
        let slot = seen
            .get_mut(position)
            .ok_or("string system assertion index mismatch")?;
        if std::mem::replace(slot, true) {
            return Err("repeated string system assertion index".into());
        }
        Ok(atoms[position])
    };
    for equation in &system.equations {
        let form = original(equation.idx)?;
        let (Some("="), Some([left, right])) = (form.head(), form.args()) else {
            return Err("string system equation mismatch".into());
        };
        if pieces(left, &names)? != equation.lhs || pieces(right, &names)? != equation.rhs {
            return Err("string system equation operand mismatch".into());
        }
    }
    for membership in &system.memberships {
        membership_matches(original(membership.idx)?, &names, membership, control)?;
    }
    Ok(())
}

fn membership_matches(
    form: &Form,
    names: &FxHashMap<&str, u32>,
    membership: &super::stab::Membership,
    control: &CheckControl,
) -> Result<(), Declined> {
    let (name, expression, positive) = membership_input(form)?;
    if names.get(name) != Some(&membership.var)
        || membership.positive != positive
        || regex(expression, control, 0)? != membership.expr
    {
        return Err("string system membership operand mismatch".into());
    }
    Ok(())
}

pub(super) fn membership_input(mut form: &Form) -> Result<(&str, &Form, bool), Declined> {
    let positive = if let (Some("not"), Some([inner])) = (form.head(), form.args()) {
        form = inner;
        false
    } else {
        true
    };
    match (form.head(), form.args()) {
        (Some("str.in_re"), Some([Form::Sym(name), expression])) => {
            Ok((name, expression, positive))
        }
        _ => Err("string system membership mismatch".into()),
    }
}

pub(super) fn pieces(form: &Form, names: &FxHashMap<&str, u32>) -> Result<Vec<Piece>, Declined> {
    let mut result = Vec::new();
    let mut pending = vec![form];
    while let Some(form) = pending.pop() {
        match form {
            Form::Str(word) if word.is_empty() => {}
            Form::Str(word) => result.push(Piece::Lit(word.clone())),
            Form::Sym(name) => result.push(Piece::Var(
                *names
                    .get(name.as_str())
                    .ok_or("unbound string system variable")?,
            )),
            Form::List(_) if form.head() == Some("str.++") => {
                pending.extend(form.args().ok_or("empty concatenation")?.iter().rev())
            }
            _ => return Err("unbound string system piece".into()),
        }
    }
    Ok(result)
}

pub(super) fn literal(form: &Form) -> Result<Vec<crate::regular_language::CodePoint>, Declined> {
    match form {
        Form::Str(word) => Ok(word.clone()),
        Form::List(_) if form.head() == Some("str.++") => {
            let mut word = Vec::new();
            for arg in form.args().ok_or("empty regex word")? {
                word.extend(literal(arg)?);
            }
            Ok(word)
        }
        _ => Err("nonliteral regex word".into()),
    }
}

pub(super) fn regex(
    form: &Form,
    control: &CheckControl,
    depth: usize,
) -> Result<RegExpr, Declined> {
    control.poll().map_err(Declined::Stopped)?;
    if depth > MAX_NESTING {
        return Err("regex binding depth bound".into());
    }
    let read = |form| regex(form, control, depth + 1).map(Box::new);
    let number = |form: &Form| {
        match form {
            Form::Num(s) => s.parse::<u32>().ok(),
            _ => None,
        }
        .ok_or_else(|| Declined::Outside("regex binding index".into()))
    };
    if let Form::Sym(name) = form {
        return match name.as_str() {
            "re.none" => Ok(RegExpr::None),
            "re.all" => Ok(RegExpr::All),
            "re.allchar" => Ok(RegExpr::AllChar),
            _ => Err("regex binding symbol".into()),
        };
    }
    let Form::List(items) = form else {
        return Err("regex binding form".into());
    };
    match items.as_slice() {
        [Form::Sym(op), word] if op == "str.to_re" => Ok(RegExpr::ToRe {
            word: literal(word)?,
        }),
        [Form::Sym(op), lo, hi] if op == "re.range" => {
            let (lo, hi) = (literal(lo)?, literal(hi)?);
            Ok(match (lo.as_slice(), hi.as_slice()) {
                ([lo], [hi]) => RegExpr::Range { lo: *lo, hi: *hi },
                _ => RegExpr::None,
            })
        }
        [Form::Sym(op), base] => {
            let base = read(base)?;
            match op.as_str() {
                "re.comp" => Ok(RegExpr::Comp(base)),
                "re.opt" => Ok(RegExpr::Opt(base)),
                "re.*" => Ok(RegExpr::Star(base)),
                "re.+" => Ok(RegExpr::Plus(base)),
                _ => Err("regex binding unary operator".into()),
            }
        }
        [Form::List(indexed), base] => match indexed.as_slice() {
            [mark, Form::Sym(op), n] if mark.reserved("_") && op == "re.^" => Ok(RegExpr::Pow {
                exponent: number(n)?,
                base: read(base)?,
            }),
            [mark, Form::Sym(op), lo, hi] if mark.reserved("_") && op == "re.loop" => {
                Ok(RegExpr::Loop {
                    lower: number(lo)?,
                    upper: number(hi)?,
                    base: read(base)?,
                })
            }
            _ => Err("regex binding indexed operator".into()),
        },
        [Form::Sym(op), first, second, tail @ ..] => {
            let mut left = regex(first, control, depth + 1)?;
            for right in std::iter::once(second).chain(tail) {
                let (e0, e1) = (Box::new(left), read(right)?);
                left = match op.as_str() {
                    "re.++" => RegExpr::Concat { e0, e1 },
                    "re.union" => RegExpr::Union { e0, e1 },
                    "re.inter" => RegExpr::Inter { e0, e1 },
                    "re.diff" => RegExpr::Diff { e0, e1 },
                    _ => return Err("regex binding binary operator".into()),
                };
            }
            Ok(left)
        }
        _ => Err("regex binding arity".into()),
    }
}
