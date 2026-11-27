use std::collections::{HashMap, HashSet};
use std::io::{self, Write};

use super::{OwnedTerminal, Terminal};
use crate::conflict::{FinalDerivation, ProofNode, ProofRef, ResolutionTrace};
use crate::encoding::{ClauseId, DefinitionRule, Literal, TheoryAtom, Variable};
use crate::query::QuerySnapshot;
use crate::sat::SatClauseId;
use crate::term::{Operator, Term};
use crate::theory_clause::TheoryInference;

const MAX_PROOF_BYTES: u64 = 4_000_000_000;
const MAX_COMMAND_BYTES: usize = 16 * 1024 * 1024;

fn unsupported() -> io::Error {
    io::Error::new(
        io::ErrorKind::Unsupported,
        "proof shape is not yet exportable",
    )
}

fn unsupported_detail(detail: impl std::fmt::Display) -> io::Error {
    io::Error::new(
        io::ErrorKind::Unsupported,
        format!("unsupported proof shape: {detail}"),
    )
}

fn invalid() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        "retained UNSAT proof is invalid",
    )
}

fn name(text: &str) -> io::Result<String> {
    if text
        .chars()
        .any(|ch| ch == '|' || ch == '\\' || ch.is_control())
    {
        return Err(unsupported());
    }
    let mut chars = text.chars();
    let simple = chars
        .next()
        .is_some_and(|ch| ch.is_ascii_alphabetic() || "_?".contains(ch))
        && chars.all(|ch| ch.is_ascii_alphanumeric() || "_.$!@?~^+*=%<>/-".contains(ch))
        && !matches!(
            text,
            "true" | "false" | "not" | "and" | "or" | "=" | "distinct"
        );
    Ok(if simple {
        text.to_owned()
    } else {
        format!("|{text}|")
    })
}

fn proof_id(text: &str) -> io::Result<String> {
    name(text)
}

struct Terms<'a> {
    snapshot: &'a QuerySnapshot,
    oriented: HashMap<Term, bool>,
    names: HashMap<(Term, bool), Option<String>>,
    reserved: HashSet<String>,
    next_name: usize,
}

impl<'a> Terms<'a> {
    fn new(snapshot: &'a QuerySnapshot) -> Self {
        let reserved = snapshot
            .live_declarations()
            .map(|(_, declaration)| declaration.name.clone())
            .chain(
                snapshot
                    .live_definitions()
                    .map(|definition| definition.name.clone()),
            )
            .chain(
                snapshot
                    .live_sorts()
                    .filter_map(|(_, sort)| sort.name.clone()),
            )
            .chain(
                snapshot
                    .assertions()
                    .iter()
                    .filter_map(|assertion| assertion.original_name.clone()),
            )
            .collect();
        Self {
            snapshot,
            oriented: HashMap::new(),
            names: HashMap::new(),
            reserved,
            next_name: 0,
        }
    }

    fn orientation_changed(&mut self, term: Term) -> io::Result<bool> {
        if let Some(&changed) = self.oriented.get(&term) {
            return Ok(changed);
        }
        let mut pending = vec![(term, false)];
        while let Some((term, expanded)) = pending.pop() {
            if self.oriented.contains_key(&term) {
                continue;
            }
            let view = self.snapshot.term(term).ok_or_else(invalid)?;
            if expanded {
                let reversed = view.operator == Operator::Equal
                    && view.arguments.len() == 2
                    && view.arguments[0].identity_key() > view.arguments[1].identity_key();
                let changed = reversed || view.arguments.iter().any(|child| self.oriented[child]);
                self.oriented.insert(term, changed);
            } else {
                pending.push((term, true));
                pending.extend(view.arguments.iter().rev().map(|&child| (child, false)));
            }
        }
        Ok(self.oriented[&term])
    }

    fn fresh_name(&mut self) -> String {
        loop {
            let name = format!("@p_{}", self.next_name);
            self.next_name += 1;
            if !self.reserved.contains(&name) {
                return name;
            }
        }
    }

    // Render occurrences in command order; annotations become visible after their bodies.
    fn render(&mut self, term: Term, canonical_equalities: bool) -> io::Result<String> {
        enum Part {
            Term(Term),
            Text(&'static str),
            Bind((Term, bool), String),
        }
        let mut output = String::new();
        let mut pending = vec![Part::Term(term)];
        while let Some(part) = pending.pop() {
            if output.len() > MAX_COMMAND_BYTES {
                return Err(unsupported_detail("term exceeds Alethe command byte cap"));
            }
            match part {
                Part::Text(text) => output.push_str(text),
                Part::Bind(key, name) => {
                    output.push_str(" :named ");
                    output.push_str(&name);
                    output.push(')');
                    self.names.insert(key, Some(name));
                }
                Part::Term(term) => {
                    let oriented = canonical_equalities && self.orientation_changed(term)?;
                    let view = self.snapshot.term(term).ok_or_else(invalid)?;
                    if !view.arguments.is_empty() {
                        let key = (term, oriented);
                        match self.names.get(&key) {
                            Some(Some(name)) => {
                                output.push_str(name);
                                continue;
                            }
                            Some(None) => {
                                let name = self.fresh_name();
                                output.push_str("(! ");
                                pending.push(Part::Bind(key, name));
                            }
                            None => {
                                self.names.insert(key, None);
                            }
                        }
                    }
                    let view = self.snapshot.term(term).ok_or_else(invalid)?;
                    let head = match view.operator {
                        Operator::BoolConst(true) => "true".to_owned(),
                        Operator::BoolConst(false) => "false".to_owned(),
                        Operator::Apply(declaration) => name(
                            &self
                                .snapshot
                                .declaration(declaration)
                                .ok_or_else(invalid)?
                                .name,
                        )?,
                        Operator::Equal => "=".to_owned(),
                        Operator::Not => "not".to_owned(),
                        other => {
                            return Err(unsupported_detail(format!("term operator {other:?}")))
                        }
                    };
                    if view.arguments.is_empty() {
                        output.push_str(&head);
                    } else {
                        output.push('(');
                        output.push_str(&head);
                        pending.push(Part::Text(")"));
                        let reversed = canonical_equalities
                            && view.operator == Operator::Equal
                            && view.arguments.len() == 2
                            && view.arguments[0].identity_key() > view.arguments[1].identity_key();
                        for index in (0..view.arguments.len()).rev() {
                            let index = if reversed { 1 - index } else { index };
                            pending.push(Part::Term(view.arguments[index]));
                            pending.push(Part::Text(" "));
                        }
                    }
                }
            }
        }
        if output.len() > MAX_COMMAND_BYTES {
            return Err(unsupported_detail("term exceeds Alethe command byte cap"));
        }
        Ok(output)
    }
}

fn orientation_rule(terms: &mut Terms<'_>, term: Term) -> io::Result<&'static str> {
    let view = terms.snapshot.term(term).ok_or_else(invalid)?;
    let (equality, rule) = match view.operator {
        Operator::Equal => (term, "symm"),
        Operator::Not if view.arguments.len() == 1 => (view.arguments[0], "not_symm"),
        _ => return Err(unsupported_detail("nested assertion orientation")),
    };
    let equality = terms.snapshot.term(equality).ok_or_else(invalid)?;
    if equality.operator != Operator::Equal || equality.arguments.len() != 2 {
        return Err(unsupported_detail("nested assertion orientation"));
    }
    for &argument in &equality.arguments {
        if terms.orientation_changed(argument)? {
            return Err(unsupported_detail("nested assertion orientation"));
        }
    }
    Ok(rule)
}

fn literal(terms: &mut Terms<'_>, literal: Literal) -> io::Result<Option<String>> {
    let atom = match literal.variable {
        Variable::Selector(_) if literal.negated => return Ok(None),
        Variable::Selector(_) | Variable::DistinctPair { .. } => return Err(unsupported()),
        Variable::Definition(term) | Variable::Theory(TheoryAtom::BooleanApplication(term)) => {
            terms.render(term, true)?
        }
        Variable::Theory(TheoryAtom::Equality(left, right)) => {
            format!(
                "(= {} {})",
                terms.render(left, true)?,
                terms.render(right, true)?
            )
        }
    };
    Ok(Some(if literal.negated {
        format!("(not {atom})")
    } else {
        atom
    }))
}

fn clause(terms: &mut Terms<'_>, literals: &[Literal]) -> io::Result<String> {
    let mut body = String::from("(cl");
    for &entry in literals {
        if let Some(text) = literal(terms, entry)? {
            body.push(' ');
            body.push_str(&text);
            if body.len() > MAX_COMMAND_BYTES {
                return Err(unsupported_detail("clause exceeds Alethe command byte cap"));
            }
        }
    }
    body.push(')');
    Ok(body)
}

fn equality_atom(literal: Literal) -> Option<(Term, Term)> {
    match literal.variable {
        Variable::Theory(TheoryAtom::Equality(left, right)) => Some((left, right)),
        _ => None,
    }
}

fn application(
    snapshot: &QuerySnapshot,
    term: Term,
) -> Option<(crate::term::Declaration, &[Term])> {
    let view = snapshot.term(term)?;
    match view.operator {
        Operator::Apply(declaration) => Some((declaration, view.arguments.as_slice())),
        _ => None,
    }
}

fn direct_unary_congruence(
    snapshot: &QuerySnapshot,
    first: Term,
    second: Term,
    equality: Literal,
) -> bool {
    let Some((left, right)) = equality_atom(equality) else {
        return false;
    };
    if !equality.negated {
        return false;
    }
    let (Some((first_head, first_args)), Some((second_head, second_args))) =
        (application(snapshot, first), application(snapshot, second))
    else {
        return false;
    };
    first_head == second_head
        && first_args.len() == 1
        && second_args.len() == 1
        && first_args[0] != second_args[0]
        && ((first_args[0] == left && second_args[0] == right)
            || (first_args[0] == right && second_args[0] == left))
}

fn direct_predicate_congruence(snapshot: &QuerySnapshot, body: &[Literal]) -> bool {
    if body.len() != 3 {
        return false;
    }
    let mut equality = None;
    let mut predicates = Vec::new();
    for &entry in body {
        match entry.variable {
            Variable::Theory(TheoryAtom::Equality(_, _)) => {
                if equality.replace(entry).is_some() {
                    return false;
                }
            }
            Variable::Theory(TheoryAtom::BooleanApplication(term)) => {
                predicates.push((term, entry.negated));
            }
            _ => return false,
        }
    }
    let Some(equality) = equality else {
        return false;
    };
    predicates.len() == 2
        && predicates[0].1 != predicates[1].1
        && direct_unary_congruence(snapshot, predicates[0].0, predicates[1].0, equality)
}

fn direct_equality_congruence(
    snapshot: &QuerySnapshot,
    body: &[Literal],
    left: Term,
    right: Term,
) -> bool {
    if body.len() != 2 {
        return false;
    }
    let Some(conclusion) = body.iter().find(|literal| !literal.negated) else {
        return false;
    };
    if equality_atom(*conclusion) != Some((left, right)) {
        return false;
    }
    let Some(premise) = body.iter().find(|literal| literal.negated) else {
        return false;
    };
    direct_unary_congruence(snapshot, left, right, *premise)
}

struct Writer<'a, 'b, W: Write> {
    snapshot: &'a QuerySnapshot,
    terms: Terms<'a>,
    output: &'b mut W,
    bytes: u64,
    commands: HashMap<SatClauseId, String>,
    source_names: HashSet<String>,
    next_step: usize,
}

impl<W: Write> Writer<'_, '_, W> {
    fn append(&mut self, text: &str) -> io::Result<()> {
        if text.len() > MAX_COMMAND_BYTES {
            return Err(unsupported_detail("Alethe command byte cap"));
        }
        let next = self
            .bytes
            .checked_add(text.len() as u64)
            .ok_or_else(|| unsupported_detail("proof byte count overflow"))?;
        if next > MAX_PROOF_BYTES {
            return Err(unsupported_detail("proof exceeds 4,000,000,000 bytes"));
        }
        self.output.write_all(text.as_bytes())?;
        self.bytes = next;
        Ok(())
    }

    fn next_step_id(&mut self) -> String {
        loop {
            let id = format!("s{}", self.next_step);
            self.next_step += 1;
            if !self.source_names.contains(&id) {
                return id;
            }
        }
    }

    fn step(&mut self, body: &str, rule: &str) -> io::Result<String> {
        let id = self.next_step_id();
        self.append(&format!("(step {id} {body} :rule {rule})\n"))?;
        Ok(id)
    }

    fn equality(&mut self, left: Term, right: Term) -> io::Result<String> {
        Ok(format!(
            "(= {} {})",
            self.terms.render(left, true)?,
            self.terms.render(right, true)?
        ))
    }

    fn equality_conflict(&mut self, body: &[Literal]) -> io::Result<String> {
        if body.len() != 3 {
            return Err(unsupported_detail("nonternary equality conflict"));
        }
        let positive = body
            .iter()
            .copied()
            .find(|literal| !literal.negated)
            .ok_or_else(unsupported)?;
        let (left, right) = equality_atom(positive).ok_or_else(unsupported)?;
        let negatives = body
            .iter()
            .copied()
            .filter(|literal| literal.negated)
            .collect::<Vec<_>>();
        if negatives.len() != 2 {
            return Err(unsupported());
        }
        for (start, end) in [(left, right), (right, left)] {
            for first in 0..2 {
                let Some((a, b)) = equality_atom(negatives[first]) else {
                    continue;
                };
                let middle = if a == start {
                    b
                } else if b == start {
                    a
                } else {
                    continue;
                };
                let Some((argument_left, argument_right)) = equality_atom(negatives[1 - first])
                else {
                    continue;
                };
                let Some((middle_head, middle_args)) = application(self.snapshot, middle) else {
                    continue;
                };
                let Some((end_head, end_args)) = application(self.snapshot, end) else {
                    continue;
                };
                if middle_head != end_head || middle_args.len() != end_args.len() {
                    continue;
                }
                let differences = middle_args
                    .iter()
                    .zip(end_args)
                    .filter(|(one, two)| one != two)
                    .collect::<Vec<_>>();
                if differences.len() != 1
                    || !((*differences[0].0 == argument_left
                        && *differences[0].1 == argument_right)
                        || (*differences[0].0 == argument_right
                            && *differences[0].1 == argument_left))
                {
                    continue;
                }
                let mut reflexivity = Vec::new();
                for (&one, &two) in middle_args.iter().zip(end_args) {
                    if one == two {
                        let equality = self.equality(one, one)?;
                        reflexivity.push(self.step(&format!("(cl {equality})"), "eq_reflexive")?);
                    }
                }
                let mut congruence_premises = Vec::new();
                for (&one, &two) in middle_args.iter().zip(end_args) {
                    congruence_premises.push(if one == two {
                        format!("(not {})", self.equality(one, one)?)
                    } else {
                        literal(&mut self.terms, negatives[1 - first])?.ok_or_else(invalid)?
                    });
                }
                let middle_end = self.equality(middle, end)?;
                let congruence = self.step(
                    &format!("(cl {} {middle_end})", congruence_premises.join(" ")),
                    "eq_congruent",
                )?;
                let congruence = if reflexivity.is_empty() {
                    congruence
                } else {
                    let id = self.next_step_id();
                    let premises = std::iter::once(congruence)
                        .chain(reflexivity)
                        .collect::<Vec<_>>()
                        .join(" ");
                    let argument_clause =
                        literal(&mut self.terms, negatives[1 - first])?.ok_or_else(invalid)?;
                    let middle_end = self.equality(middle, end)?;
                    self.append(&format!(
                        "(step {id} (cl {argument_clause} {middle_end}) :rule resolution :premises ({premises}))\n"
                    ))?;
                    id
                };
                let first_clause =
                    literal(&mut self.terms, negatives[first])?.ok_or_else(invalid)?;
                let middle_end = self.equality(middle, end)?;
                let conclusion = literal(&mut self.terms, positive)?.ok_or_else(invalid)?;
                let transitivity = self.step(
                    &format!("(cl {first_clause} (not {middle_end}) {conclusion})"),
                    "eq_transitive",
                )?;
                let id = self.next_step_id();
                let body = clause(&mut self.terms, body)?;
                self.append(&format!(
                    "(step {id} {body} :rule resolution :premises ({congruence} {transitivity}))\n"
                ))?;
                return Ok(id);
            }
        }
        Err(unsupported_detail(
            "equality conflict needs a longer witness",
        ))
    }

    fn emit_node(&mut self, node: &ProofNode) -> io::Result<()> {
        let id = match node.id {
            SatClauseId::Source(ClauseId::AssertionRoot(assertion_id)) => {
                let source = self
                    .commands
                    .get(&SatClauseId::Source(ClauseId::AssertionRoot(assertion_id)))
                    .cloned()
                    .ok_or_else(invalid)?;
                let assertion = self
                    .snapshot
                    .assertions()
                    .iter()
                    .find(|assertion| assertion.id == assertion_id)
                    .ok_or_else(invalid)?;
                if !self.terms.orientation_changed(assertion.term)? {
                    source
                } else {
                    let rule = orientation_rule(&mut self.terms, assertion.term)?;
                    let canonical = self.terms.render(assertion.term, true)?;
                    let id = self.next_step_id();
                    self.append(&format!(
                        "(step {id} (cl {canonical}) :rule {rule} :premises ({source}))\n"
                    ))?;
                    id
                }
            }
            SatClauseId::Source(ClauseId::Definition {
                term,
                rule: DefinitionRule::Not,
                ..
            }) => {
                let view = self.snapshot.term(term).ok_or_else(invalid)?;
                let child = view.arguments.first().copied().ok_or_else(invalid)?;
                let first = self.terms.render(child, true)?;
                let second = self.terms.render(child, true)?;
                self.step(
                    &format!("(cl (not (not (not {first}))) {second})"),
                    "not_not",
                )?
            }
            SatClauseId::Source(ClauseId::Definition {
                rule: DefinitionRule::Constant,
                ..
            }) => {
                let body = clause(&mut self.terms, &node.clause)?;
                let rule = match body.as_str() {
                    "(cl true)" => "true",
                    "(cl (not false))" => "false",
                    _ => return Err(unsupported()),
                };
                self.step(&body, rule)?
            }
            SatClauseId::Source(other) => {
                return Err(unsupported_detail(format!("source clause {other:?}")))
            }
            SatClauseId::Learned(_) => self.emit_trace(node.trace.as_ref().ok_or_else(invalid)?)?,
            SatClauseId::DelayedTheory(_) => {
                let theory = node.theory.as_ref().ok_or_else(invalid)?;
                if matches!(theory.inference(), TheoryInference::EqualityConflict(_, _)) {
                    return self.equality_conflict(&node.clause).map(|id| {
                        self.commands.insert(node.id, id);
                    });
                }
                let rule = match theory.inference() {
                    TheoryInference::BooleanApplication(_, _)
                        if direct_predicate_congruence(self.snapshot, &node.clause) =>
                    {
                        "eq_congruent_pred"
                    }
                    TheoryInference::PositiveEquality(left, right)
                        if left == right
                            && node.clause.len() == 1
                            && !node.clause[0].negated
                            && equality_atom(node.clause[0]) == Some((left, right)) =>
                    {
                        "eq_reflexive"
                    }
                    TheoryInference::PositiveEquality(left, right)
                        if direct_equality_congruence(self.snapshot, &node.clause, left, right) =>
                    {
                        "eq_congruent"
                    }
                    other => {
                        return Err(unsupported_detail(format!(
                            "theory inference {other:?}, clause {}",
                            clause(&mut self.terms, &node.clause)?
                        )))
                    }
                };
                let body = if rule == "eq_congruent_pred" {
                    let mut ordered = node.clause.clone();
                    ordered.sort_by_key(|literal| match literal.variable {
                        Variable::Theory(TheoryAtom::Equality(_, _)) => 0,
                        _ if literal.negated => 1,
                        _ => 2,
                    });
                    clause(&mut self.terms, &ordered)?
                } else {
                    clause(&mut self.terms, &node.clause)?
                };
                self.step(&body, rule)?
            }
        };
        self.commands.insert(node.id, id);
        Ok(())
    }

    fn reference(&self, reference: ProofRef, steps: &[String]) -> io::Result<String> {
        match reference {
            ProofRef::Clause(id) => self.commands.get(&id).cloned().ok_or_else(invalid),
            ProofRef::Step(index) => steps.get(index).cloned().ok_or_else(invalid),
        }
    }

    fn emit_trace(&mut self, trace: &ResolutionTrace) -> io::Result<String> {
        let mut steps = Vec::new();
        for step in &trace.steps {
            if matches!(step.pivot, Variable::Selector(_)) {
                return Err(unsupported());
            }
            let left = self.reference(step.left, &steps)?;
            let right = self.reference(step.right, &steps)?;
            let id = self.next_step_id();
            let body = clause(&mut self.terms, &step.result)?;
            self.append(&format!(
                "(step {id} {body} :rule resolution :premises ({left} {right}))\n"
            ))?;
            steps.push(id);
        }
        self.reference(trace.conclusion, &steps)
    }
}

fn certificate(terminal: &OwnedTerminal, output: &mut impl Write) -> io::Result<()> {
    let original = terminal.check_original_unsat().map_err(|_| invalid())?;
    if !original.used_assumptions().is_empty() {
        return Err(unsupported_detail("temporary assumptions"));
    }
    let snapshot = original.snapshot();
    let mut writer = Writer {
        snapshot,
        terms: Terms::new(snapshot),
        output,
        bytes: 0,
        commands: HashMap::new(),
        source_names: snapshot
            .assertions()
            .iter()
            .filter_map(|assertion| assertion.original_name.clone())
            .collect(),
        next_step: 0,
    };
    let mut assumption_ids = HashSet::new();
    for (index, assertion) in snapshot.assertions().iter().enumerate() {
        if original.used_assertions().contains(&assertion.id) {
            let id = if let Some(name) = &assertion.original_name {
                name.clone()
            } else {
                let base = format!("a{index}");
                let mut suffix = 0;
                loop {
                    let candidate = if suffix == 0 {
                        base.clone()
                    } else {
                        format!("{base}_{suffix}")
                    };
                    if !writer.source_names.contains(&candidate)
                        && !assumption_ids.contains(&candidate)
                    {
                        break candidate;
                    }
                    suffix += 1;
                }
            };
            let rendered_id = proof_id(&id)?;
            if !assumption_ids.insert(id.clone()) {
                return Err(unsupported());
            }
            let body = writer.terms.render(assertion.term, false)?;
            writer.append(&format!("(assume {rendered_id} {body})\n"))?;
            writer.commands.insert(
                SatClauseId::Source(ClauseId::AssertionRoot(assertion.id)),
                rendered_id,
            );
        }
    }
    let mut pending = terminal
        .proofs
        .as_ref()
        .ok_or_else(invalid)?
        .iter()
        .map(|proof| (proof.node().as_ref(), false))
        .collect::<Vec<_>>();
    let mut visited = HashSet::new();
    while let Some((node, expanded)) = pending.pop() {
        if expanded {
            writer.emit_node(node)?;
        } else if visited.insert(node.id) {
            pending.push((node, true));
            pending.extend(node.parents.iter().map(|parent| (parent.as_ref(), false)));
        }
    }
    let (trace, conclusion) = match &terminal.terminal {
        Terminal::Root(root) => (root.proof.as_ref().ok_or_else(invalid)?, &root.learned),
        Terminal::Conditional {
            derivation: FinalDerivation::ReasonChain(chain),
            ..
        } => (
            chain.proof.as_ref().ok_or_else(invalid)?,
            &chain.final_clause,
        ),
        Terminal::Conditional { .. } => return Err(unsupported_detail("opposing assumptions")),
    };
    if !conclusion
        .iter()
        .all(|literal| matches!(literal.variable, Variable::Selector(_)) && literal.negated)
    {
        return Err(unsupported_detail("non-selector terminal conclusion"));
    }
    if trace.steps.is_empty() {
        return Err(unsupported_detail("zero-step terminal trace"));
    }
    if trace.conclusion != ProofRef::Step(trace.steps.len() - 1) {
        return Err(unsupported_detail("nonfinal terminal reference"));
    }
    let last = trace.steps.last().ok_or_else(invalid)?;
    if !last
        .result
        .iter()
        .all(|literal| matches!(literal.variable, Variable::Selector(_)) && literal.negated)
    {
        return Err(unsupported_detail("nonempty projected terminal clause"));
    }
    writer.emit_trace(trace)?;
    Ok(())
}

pub(super) fn write_alethe(terminal: &OwnedTerminal, output: &mut impl Write) -> io::Result<()> {
    certificate(terminal, output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;
    use crate::session::Session;

    fn retain_export(stem: &str, proof: &[u8], source: &str) {
        if let Some(directory) = std::env::var_os("AXIOM_SMT_PROOF_EXPORT_TEST_DIR") {
            let directory = std::path::PathBuf::from(directory);
            std::fs::create_dir_all(&directory).unwrap();
            std::fs::write(directory.join(format!("{stem}.alethe")), proof).unwrap();
            std::fs::write(directory.join(format!("{stem}.smt2")), source).unwrap();
        }
    }

    #[test]
    fn native_vec_export_shares_terms_across_retained_steps() {
        use crate::query::{ProofMode, SessionConfig};
        use crate::session::CheckStatus;

        let depth = 199;
        let mut session = Session::try_with_config(SessionConfig {
            proof_mode: ProofMode::Enabled,
            ..SessionConfig::default()
        })
        .unwrap();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let mut term = p;
        for _ in 0..depth {
            term = session.construct(Operator::Not, &[term]).unwrap();
        }
        session.assert(p, None).unwrap();
        session.assert(term, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Unsat
        );
        let mut output = Vec::new();
        session.write_current_unsat_proof(&mut output).unwrap();
        assert!(output.len() < depth * 400);
        assert!(std::str::from_utf8(&output).unwrap().contains(":named @p_"));
        let term = format!("{}p{}", "(not ".repeat(depth), ")".repeat(depth));
        retain_export(
            "native",
            &output,
            &format!("(set-logic QF_UF)(declare-const p Bool)(assert p)(assert {term})(check-sat)"),
        );
    }

    #[test]
    fn shared_term_names_preserve_source_orientation_and_input_symbols() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a_decl = session.declare("@p_0", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let equality = session.construct(Operator::Equal, &[b, a]).unwrap();
        let negation = session.construct(Operator::Not, &[equality]).unwrap();
        session.assert(negation, Some("@p_1".into())).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut terms = Terms::new(&snapshot);
        assert_eq!(terms.render(equality, false).unwrap(), "(= b |@p_0|)");
        assert_eq!(
            terms.render(equality, false).unwrap(),
            "(! (= b |@p_0|) :named @p_2)"
        );
        assert_eq!(terms.render(equality, false).unwrap(), "@p_2");
        assert_eq!(terms.render(equality, true).unwrap(), "(= |@p_0| b)");
        assert_eq!(
            terms.render(equality, true).unwrap(),
            "(! (= |@p_0| b) :named @p_3)"
        );
        assert_eq!(terms.render(equality, true).unwrap(), "@p_3");
        assert_eq!(orientation_rule(&mut terms, equality).unwrap(), "symm");
        assert_eq!(orientation_rule(&mut terms, negation).unwrap(), "not_symm");
        let nested = session
            .construct(Operator::Equal, &[negation, equality])
            .unwrap();
        session.assert(nested, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        assert!(orientation_rule(&mut Terms::new(&snapshot), nested).is_err());
    }

    #[test]
    fn repeated_dag_arguments_have_linear_rendered_size() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let a = session.declare("a", &[], sort).unwrap();
        let mut term = session.apply(a, &[]).unwrap();
        let f = session.declare("f", &[sort, sort], sort).unwrap();
        let depth = 200;
        for _ in 0..depth {
            term = session.apply(f, &[term, term]).unwrap();
        }
        let equality = session.construct(Operator::Equal, &[term, term]).unwrap();
        session.assert(equality, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut terms = Terms::new(&snapshot);
        let first = terms.render(term, false).unwrap();
        let second = terms.render(term, true).unwrap();
        let reference = terms.render(term, true).unwrap();
        assert!(first.len() + second.len() < depth * 100);
        assert!(first.contains(":named @p_"));
        assert!(second.contains(":named @p_"));
        assert!(reference.starts_with("@p_"));
        assert!(reference.len() < 16);
    }

    #[test]
    fn equality_conflict_shares_terms_in_helper_command_order() {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let terms = ["a", "b", "c", "x"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let [a, b, c, x] = terms;
        let g = session.declare("g", &[sort], sort).unwrap();
        let gc = session.apply(g, &[c]).unwrap();
        let f = session.declare("f", &[sort, sort], sort).unwrap();
        let fa = session.apply(f, &[a, gc]).unwrap();
        let fb = session.apply(f, &[b, gc]).unwrap();
        for pair in [[a, b], [x, fa], [x, fb]] {
            let equality = session.construct(Operator::Equal, &pair).unwrap();
            session.assert(equality, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut output = Vec::new();
        let mut writer = Writer {
            snapshot: &snapshot,
            terms: Terms::new(&snapshot),
            output: &mut output,
            bytes: 0,
            commands: HashMap::new(),
            source_names: HashSet::new(),
            next_step: 0,
        };
        writer
            .append("(assume a0 p)\n(assume a1 (not p))\n")
            .unwrap();
        let body =
            [(x, fa, true), (a, b, true), (x, fb, false)].map(|(left, right, negated)| Literal {
                variable: Variable::Theory(TheoryAtom::Equality(left, right)),
                negated,
            });
        writer.equality_conflict(&body).unwrap();
        writer
            .append("(step end (cl) :rule resolution :premises (a0 a1))\n")
            .unwrap();
        let text = std::str::from_utf8(&output).unwrap();
        assert!(text.contains(":rule eq_reflexive"));
        assert!(text.contains(":rule eq_congruent"));
        assert!(text.contains(":rule eq_transitive"));
        assert_eq!(text.matches(":named @p_").count(), 3);
        retain_export("equality-conflict", &output, "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)(declare-fun g (U) U)(declare-fun f (U U) U)(declare-const p Bool)(assert p)(assert (not p))(check-sat)");
    }

    #[test]
    fn depth_50000_shared_export_is_bounded_on_eight_mib_stack() {
        std::thread::Builder::new()
            .stack_size(8 * 1024 * 1024)
            .spawn(|| {
                let depth = 50_000;
                let mut session = Session::new();
                let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
                let p = session.apply(declaration, &[]).unwrap();
                let mut chain = vec![p];
                for _ in 0..depth {
                    chain.push(
                        session
                            .construct(Operator::Not, &[*chain.last().unwrap()])
                            .unwrap(),
                    );
                }
                session.assert(*chain.last().unwrap(), None).unwrap();
                let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
                let mut terms = Terms::new(&snapshot);
                let root = *chain.last().unwrap();
                let first = terms.render(root, false).unwrap();
                let second = terms.render(root, true).unwrap();
                assert!(first.len() + second.len() < depth * 100);
                assert!(terms.render(root, true).unwrap().starts_with("@p_"));

                let mut output = Vec::new();
                let mut writer = Writer {
                    snapshot: &snapshot,
                    terms: Terms::new(&snapshot),
                    output: &mut output,
                    bytes: 0,
                    commands: HashMap::new(),
                    source_names: HashSet::new(),
                    next_step: 0,
                };
                writer
                    .append("(assume a0 p)\n(assume a1 (not p))\n")
                    .unwrap();
                for &child in &chain {
                    let node = ProofNode {
                        id: SatClauseId::Source(ClauseId::Definition {
                            term: child,
                            rule: DefinitionRule::Not,
                            index: 0,
                        }),
                        clause: Vec::new(),
                        raw: None,
                        trace: None,
                        theory: None,
                        parents: Vec::new(),
                    };
                    if child != p {
                        writer.emit_node(&node).unwrap();
                    }
                }
                writer
                    .append("(step end (cl) :rule resolution :premises (a0 a1))\n")
                    .unwrap();
                assert!(output.len() < depth * 200);
                retain_export(
                    "deep",
                    &output,
                    "(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))(check-sat)",
                );
                eprintln!("depth={depth}, Vec export bytes={}", output.len());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn streaming_writer_rejects_first_byte_over_decimal_artifact_cap() {
        let mut session = Session::new();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut output = Vec::new();
        let mut writer = Writer {
            snapshot: &snapshot,
            terms: Terms::new(&snapshot),
            output: &mut output,
            bytes: MAX_PROOF_BYTES - 1,
            commands: HashMap::new(),
            source_names: HashSet::new(),
            next_step: 0,
        };
        writer.append("x").unwrap();
        assert_eq!(
            writer.append("y").unwrap_err().kind(),
            io::ErrorKind::Unsupported
        );
        assert_eq!(output, b"x");
    }
}
