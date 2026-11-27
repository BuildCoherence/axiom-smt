use std::collections::{HashMap, HashSet};

use super::{parts, reserved, theory_function, Work};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, TokenKind};
use crate::script_route::ufla::{
    sort::Aliases,
    term::{self, Sort},
};

struct Binding<'a> {
    functions: HashMap<String, (Vec<bool>, String)>,
    real: bool,
    work: Work<'a>,
}

fn symbol_kind(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
}

impl Binding<'_> {
    fn same(&mut self, original: &SExpr, lowered: &SExpr) -> Result<(), String> {
        let mut pending = vec![(original, lowered, 0)];
        while let Some((original, lowered, depth)) = pending.pop() {
            self.work.visit(depth)?;
            match (&original.kind, &lowered.kind) {
                (SExprKind::Atom(a), SExprKind::Atom(b))
                    if a.text == b.text
                        && (a.kind == b.kind || symbol_kind(a.kind) && symbol_kind(b.kind)) => {}
                (SExprKind::List(a), SExprKind::List(b)) if a.len() == b.len() => {
                    pending.extend(a.iter().zip(b).map(|(a, b)| (a, b, depth + 1)));
                }
                _ => return Err("Boolean argument binding changed preserved syntax".into()),
            }
        }
        Ok(())
    }

    fn numeric_sort(&mut self, lowered: &SExpr) -> Result<(), String> {
        self.work.visit(0)?;
        if !matches!(&lowered.kind, SExprKind::Atom(token) if symbol_kind(token.kind) && token.text == if self.real { "Real" } else { "Int" })
        {
            return Err("Boolean argument binding numeric sort".into());
        }
        Ok(())
    }

    fn code(&mut self, lowered: &SExpr, one: bool) -> Result<(), String> {
        self.work.visit(0)?;
        let (kind, expected) = match (self.real, one) {
            (false, false) => (TokenKind::Numeral, "0"),
            (false, true) => (TokenKind::Numeral, "1"),
            (true, false) => (TokenKind::Decimal, "0.0"),
            (true, true) => (TokenKind::Decimal, "1.0"),
        };
        if !matches!(&lowered.kind, SExprKind::Atom(token) if token.kind == kind && token.text == expected)
        {
            return Err("Boolean argument binding branch value".into());
        }
        Ok(())
    }

    fn term(
        &mut self,
        original: &SExpr,
        lowered: &SExpr,
        bound: &HashSet<String>,
        depth: usize,
    ) -> Result<(), String> {
        self.work.visit(depth)?;
        let SExprKind::List(before) = &original.kind else {
            return self.same(original, lowered);
        };
        let after = parts(lowered)?;
        if before.is_empty() || before.len() != after.len() {
            return Err("Boolean argument binding term shape".into());
        }
        let mapped = reserved(&before[0])
            .is_none()
            .then(|| term::atom(&before[0]).and_then(|name| self.functions.get(name)))
            .flatten();
        if let Some((_, name)) = mapped {
            if !matches!(&after[0].kind, SExprKind::Atom(token) if symbol_kind(token.kind) && token.text == *name)
            {
                return Err("binding function identity".into());
            }
        } else {
            self.same(&before[0], &after[0])?;
        }
        if reserved(&before[0]) == Some("let") {
            let [_, before_bindings, before_body] = before.as_slice() else {
                return Err("binding let shape".into());
            };
            let [_, after_bindings, after_body] = after else {
                return Err("binding let shape".into());
            };
            let (SExprKind::List(a), SExprKind::List(b)) =
                (&before_bindings.kind, &after_bindings.kind)
            else {
                return Err("binding let list".into());
            };
            if a.len() != b.len() {
                return Err("binding let length".into());
            }
            let mut scope = bound.clone();
            for (before, after) in a.iter().zip(b) {
                let [name, value] = parts(before)? else {
                    return Err("binding let pair".into());
                };
                let [other, target] = parts(after)? else {
                    return Err("binding let pair".into());
                };
                self.same(name, other)?;
                self.term(value, target, bound, depth + 1)?;
                scope.insert(term::atom(name).ok_or("binding let name")?.to_owned());
            }
            return self.term(before_body, after_body, &scope, depth + 1);
        }
        if reserved(&before[0]) == Some("!") {
            self.term(
                before.get(1).ok_or("binding annotation")?,
                &after[1],
                bound,
                depth + 1,
            )?;
            for (a, b) in before[2..].iter().zip(&after[2..]) {
                self.same(a, b)?;
            }
            return Ok(());
        }
        if reserved(&before[0])
            .is_some_and(|head| matches!(head, "forall" | "exists" | "match" | "par"))
        {
            return Err("unsupported Boolean argument binding form".into());
        }
        let name = term::atom(&before[0]);
        let positions = name
            .and_then(|name| self.functions.get(name))
            .map(|(positions, _)| positions.clone());
        if positions.is_some() && name.is_some_and(|name| bound.contains(name)) {
            return Err("binding shadowed function application".into());
        }
        if positions
            .as_ref()
            .is_some_and(|positions| positions.len() != before.len() - 1)
        {
            return Err("binding application arity".into());
        }
        for (i, (source, target)) in before[1..].iter().zip(&after[1..]).enumerate() {
            if positions.as_ref().is_some_and(|positions| positions[i]) {
                if bound.contains("ite") {
                    return Err("binding shadowed ite".into());
                }
                let [head, condition, one, zero] = parts(target)? else {
                    return Err("binding Boolean wrapper".into());
                };
                if !matches!(&head.kind, SExprKind::Atom(token) if token.kind == TokenKind::SimpleSymbol && token.text == "ite")
                {
                    return Err("binding Boolean wrapper operator".into());
                }
                self.code(one, true)?;
                self.code(zero, false)?;
                self.term(source, condition, bound, depth + 1)?;
            } else {
                self.term(source, target, bound, depth + 1)?;
            }
        }
        Ok(())
    }
}

pub(super) fn admit(
    original: &[&SExpr],
    lowered: &[SExpr],
    real: bool,
    control: &CheckControl,
) -> Result<(), String> {
    if original.len() != lowered.len() {
        return Err("Boolean argument binding command count".into());
    }
    let mut aliases = Aliases::default();
    let mut binding = Binding {
        functions: HashMap::new(),
        real,
        work: Work::new(control),
    };
    let mut source_names = HashSet::new();
    let mut pending = original.to_vec();
    while let Some(form) = pending.pop() {
        binding.work.visit(0)?;
        match &form.kind {
            SExprKind::Atom(token) => {
                source_names.insert(token.text.clone());
            }
            SExprKind::List(items) => pending.extend(items),
        }
    }
    let mut fresh = HashSet::new();
    for (source, target) in original.iter().zip(lowered) {
        binding.work.visit(0)?;
        let before = parts(source)?;
        let after = parts(target)?;
        if matches!(
            reserved(&before[0]),
            Some("declare-fun" | "declare-const" | "define-fun")
        ) && before
            .get(1)
            .and_then(term::atom)
            .is_some_and(|name| theory_function(name, real))
        {
            return Err("binding declaration shadows a theory function".into());
        }
        match reserved(&before[0]) {
            Some("define-sort") => {
                if let Some(reason) = aliases.define(before, real)? {
                    return Err(reason);
                }
                binding.same(source, target)?;
            }
            Some("declare-sort") => {
                aliases.declare(before)?;
                binding.same(source, target)?;
            }
            Some("declare-fun") => {
                let [head, name, arguments, result] = before else {
                    return Err("binding source declaration".into());
                };
                let [other_head, other_name, other_arguments, other_result] = after else {
                    return Err("binding target declaration".into());
                };
                binding.same(head, other_head)?;
                binding.same(result, other_result)?;
                let name = term::atom(name).ok_or("binding declaration name")?;
                let (SExprKind::List(a), SExprKind::List(b)) =
                    (&arguments.kind, &other_arguments.kind)
                else {
                    return Err("binding argument sorts".into());
                };
                if a.len() != b.len() {
                    return Err("binding declaration arity".into());
                }
                let mut positions = Vec::new();
                for (a, b) in a.iter().zip(b) {
                    let boolean = aliases.sort(a, real)? == Sort::Bool;
                    positions.push(boolean);
                    if boolean {
                        binding.numeric_sort(b)?;
                    } else {
                        binding.same(a, b)?;
                    }
                }
                let target = term::atom(other_name).ok_or("binding lowered name")?;
                if positions.contains(&true) {
                    if !matches!(&other_name.kind, SExprKind::Atom(token) if token.kind == TokenKind::QuotedSymbol)
                        || !target.starts_with("@bool!")
                        || source_names.contains(target)
                        || !fresh.insert(target.to_owned())
                    {
                        return Err("binding function freshness".into());
                    }
                } else {
                    binding.same(&before[1], other_name)?;
                }
                if binding
                    .functions
                    .insert(name.to_owned(), (positions, target.to_owned()))
                    .is_some()
                {
                    return Err("binding duplicate function".into());
                }
            }
            Some("assert") => {
                let [head, source] = before else {
                    return Err("binding assertion".into());
                };
                let [other, target] = after else {
                    return Err("binding assertion".into());
                };
                binding.same(head, other)?;
                binding.term(source, target, &HashSet::new(), 0)?;
            }
            Some("define-fun") => {
                if before.len() != 5 || after.len() != 5 {
                    return Err("binding definition".into());
                }
                for (a, b) in before[..4].iter().zip(&after[..4]) {
                    binding.same(a, b)?;
                }
                let SExprKind::List(parameters) = &before[2].kind else {
                    return Err("binding parameters".into());
                };
                let mut bound = HashSet::new();
                for parameter in parameters {
                    let [name, _] = parts(parameter)? else {
                        return Err("binding parameter".into());
                    };
                    bound.insert(term::atom(name).ok_or("binding parameter name")?.to_owned());
                }
                binding.term(&before[4], &after[4], &bound, 0)?;
            }
            _ => binding.same(source, target)?,
        }
    }
    Ok(())
}
