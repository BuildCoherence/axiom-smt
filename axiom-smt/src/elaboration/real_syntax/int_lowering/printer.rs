use super::{Failure, Lowered, Meter};
use crate::engine::lra::atoms::loop_tests::Node;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::exact::ExactRational;

fn number(value: &ExactRational) -> String {
    if value.numerator().is_negative() {
        format!("(- {})", value.numerator().neg())
    } else {
        value.numerator().to_string()
    }
}

fn expression(value: &Expression, prefix: &str) -> String {
    let mut parts: Vec<String> = value
        .terms
        .iter()
        .map(|(id, c)| format!("(* {} {prefix}i{id})", number(c)))
        .collect();
    parts.push(number(&value.constant));
    if parts.len() == 1 {
        parts.pop().unwrap()
    } else {
        format!("(+ {})", parts.join(" "))
    }
}

pub(super) fn equivalence_script(
    original_prefix: &str,
    original_forms: &[String],
    prepared: &super::pipe::Prepared,
    meter: &mut Meter<'_>,
) -> Result<String, Failure> {
    let Lowered {
        input,
        integer_symbols,
        boolean_symbols,
        original_roots,
        ..
    } = &prepared.lowered;
    if original_roots.len() != original_forms.len() {
        return Err(Failure::Defect("equivalence original root count".into()));
    }
    let mut prefix = "aux_".to_string();
    while original_prefix.contains(&prefix) || original_forms.iter().any(|f| f.contains(&prefix)) {
        meter.take(1)?;
        prefix.push('x');
    }
    let problem = super::backend::problem(&prepared.lowered, meter)?;
    let mut script = format!("{original_prefix}\n");
    for variable in 0..problem.variables {
        meter.take(1)?;
        script.push_str(&format!("(declare-const {prefix}i{variable} Int)\n"));
    }
    for (symbol, variable) in integer_symbols {
        meter.take(1)?;
        let name = &prepared.originals.symbols[usize::try_from(*symbol).unwrap()].name;
        script.push_str(&format!(
            "(assert (= {prefix}i{variable} {}))\n",
            super::super::printing::quote(name)
        ));
    }
    for (symbol, variable) in boolean_symbols {
        meter.take(1)?;
        let name = &prepared.originals.symbols[usize::try_from(*symbol).unwrap()].name;
        let proxy = input.integer_variables + variable;
        script.push_str(&format!(
            "(assert (= (= {prefix}i{proxy} 1) {}))\n",
            super::super::printing::quote(name)
        ));
    }
    for (id, atom) in problem.atoms.iter().enumerate() {
        let (left, relation, right) = (&atom.left, atom.relation, &atom.right);
        meter.take(1)?;
        let relation = match relation {
            Relation::Less => "<",
            Relation::LessEqual => "<=",
            Relation::Greater => ">",
            Relation::GreaterEqual => ">=",
            Relation::Equal => "=",
            Relation::Distinct => "distinct",
        };
        script.push_str(&format!(
            "(define-fun {prefix}a{id} () Bool ({relation} {} {}))\n",
            expression(left, &prefix),
            expression(right, &prefix)
        ));
    }
    for (id, node) in problem.nodes.iter().enumerate() {
        meter.take(1)?;
        let child = |n| format!("{prefix}n{n}");
        let body = match node {
            Node::Atom(atom) => format!("{prefix}a{atom}"),
            Node::Not(a) => format!("(not {})", child(a)),
            Node::And(a, b) => format!("(and {} {})", child(a), child(b)),
            Node::Or(a, b) => format!("(or {} {})", child(a), child(b)),
            Node::Xor(a, b) => format!("(xor {} {})", child(a), child(b)),
            Node::Implies(a, b) => format!("(=> {} {})", child(a), child(b)),
        };
        script.push_str(&format!("(define-fun {prefix}n{id} () Bool {body})\n"));
    }
    let original_units: std::collections::HashSet<usize> = original_roots.iter().copied().collect();
    for root in &problem.assertions {
        meter.take(1)?;
        if !original_units.contains(root) {
            script.push_str(&format!("(assert {prefix}n{root})\n"));
        }
    }
    let disagreement: Vec<_> = original_forms
        .iter()
        .zip(original_roots)
        .map(|(form, root)| format!("(xor {form} {prefix}n{root})"))
        .collect();
    let disagreement = if disagreement.is_empty() {
        "false".into()
    } else if disagreement.len() == 1 {
        disagreement[0].clone()
    } else {
        format!("(or {})", disagreement.join(" "))
    };
    script.push_str(&format!("(assert {disagreement})\n(check-sat)\n"));
    Ok(script)
}
