use std::collections::HashMap;

use super::{symbol, Rational, SExpr, SExprKind, TokenKind, Value};

pub(super) struct Table {
    rows: HashMap<Vec<Value>, Value>,
    default: Value,
    arity: usize,
}

fn list(expression: &SExpr) -> Option<&[SExpr]> {
    match &expression.kind {
        SExprKind::List(items) => Some(items),
        _ => None,
    }
}

fn operator(expression: &SExpr, name: &str) -> bool {
    matches!(&expression.kind, SExprKind::Atom(token)
        if token.kind == TokenKind::SimpleSymbol && token.text == name)
}

pub(super) fn operator_name(name: &str) -> bool {
    matches!(name, "ite" | "=" | "and" | "-" | "/")
}

fn literal(expression: &SExpr) -> Option<Value> {
    use rug::ops::Pow;
    enum Task<'a> {
        Read(&'a SExpr),
        Negate,
        Divide,
    }
    let mut pending = vec![Task::Read(expression)];
    let mut values = Vec::new();
    while let Some(task) = pending.pop() {
        match task {
            Task::Read(expression) => match &expression.kind {
                SExprKind::Atom(token) => values.push(match token.kind {
                    TokenKind::Numeral => {
                        Value::Number(token.text.parse::<rug::Integer>().ok()?.into())
                    }
                    TokenKind::Decimal => {
                        let (whole, fraction) = token.text.split_once('.')?;
                        let numerator =
                            format!("{whole}{fraction}").parse::<rug::Integer>().ok()?;
                        let denominator =
                            rug::Integer::from(10).pow(u32::try_from(fraction.len()).ok()?);
                        Value::Number(Rational::from((numerator, denominator)))
                    }
                    TokenKind::SimpleSymbol if token.text == "true" => Value::Bool(true),
                    TokenKind::SimpleSymbol if token.text == "false" => Value::Bool(false),
                    _ => return None,
                }),
                SExprKind::List(items) => match items.as_slice() {
                    [head, value] if operator(head, "-") => {
                        pending.extend([Task::Negate, Task::Read(value)]);
                    }
                    [head, left, right] if operator(head, "/") => {
                        pending.extend([Task::Divide, Task::Read(right), Task::Read(left)]);
                    }
                    _ => return None,
                },
            },
            Task::Negate => {
                let Value::Number(value) = values.pop()? else {
                    return None;
                };
                values.push(Value::Number(-value));
            }
            Task::Divide => {
                let Value::Number(right) = values.pop()? else {
                    return None;
                };
                let Value::Number(left) = values.pop()? else {
                    return None;
                };
                if right == 0 {
                    return None;
                }
                values.push(Value::Number(left / right));
            }
        }
    }
    (values.len() == 1).then(|| values.remove(0))
}

fn typed(value: &Value, sort: &SExpr) -> bool {
    match (symbol(sort), value) {
        (Some("Int"), Value::Number(n)) => n.denom() == &1,
        (Some("Real"), Value::Number(_)) | (Some("Bool"), Value::Bool(_)) => true,
        _ => false,
    }
}

impl Table {
    pub(super) fn read(
        parameters: &[(String, SExpr)],
        result: &SExpr,
        mut body: &SExpr,
    ) -> Option<Self> {
        let mut positions = HashMap::new();
        for (index, (name, sort)) in parameters.iter().enumerate() {
            if matches!(name.as_str(), "true" | "false")
                || !matches!(symbol(sort), Some("Int" | "Real" | "Bool"))
                || positions.insert(name.as_str(), index).is_some()
            {
                return None;
            }
        }
        if parameters.is_empty() || !matches!(symbol(result), Some("Int" | "Real" | "Bool")) {
            return None;
        }
        let mut rows = HashMap::new();
        loop {
            let Some([head, condition, yes, no]) = list(body) else {
                break;
            };
            if !operator(head, "ite") {
                break;
            }
            let mut key = vec![None; parameters.len()];
            let conditions = match list(condition) {
                Some([head, rest @ ..]) if operator(head, "and") => rest,
                _ => std::slice::from_ref(condition),
            };
            for condition in conditions {
                let [head, left, right] = list(condition)? else {
                    return None;
                };
                if !operator(head, "=") {
                    return None;
                }
                let (position, constant) =
                    if let Some(position) = symbol(left).and_then(|name| positions.get(name)) {
                        (*position, right)
                    } else {
                        (*symbol(right).and_then(|name| positions.get(name))?, left)
                    };
                let value = literal(constant)?;
                if !typed(&value, &parameters[position].1) || key[position].replace(value).is_some()
                {
                    return None;
                }
            }
            let key = key.into_iter().collect::<Option<Vec<_>>>()?;
            let value = literal(yes)?;
            if !typed(&value, result) {
                return None;
            }
            rows.entry(key).or_insert(value);
            body = no;
        }
        let default = literal(body)?;
        if !typed(&default, result) {
            return None;
        }
        Some(Self {
            rows,
            default,
            arity: parameters.len(),
        })
    }

    pub(super) fn evaluate(&self, arguments: &[Value]) -> Option<Value> {
        if arguments.len() != self.arity
            || !arguments.iter().all(|value| match value {
                Value::Bool(_) => true,
                Value::Number(n) => n.denom() == &1 && n.numer().significant_bits() <= usize::BITS,
                _ => false,
            })
        {
            return None;
        }
        Some(self.rows.get(arguments).unwrap_or(&self.default).clone())
    }
}

#[cfg(test)]
mod tests {
    use crate::reader::{FormReader, ReadOutcome};

    fn check(source: &str, model: &str) -> Result<(), String> {
        let mut reader = FormReader::new("function-table test");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let mut forms = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            forms.push(form.to_sexpr());
        }
        super::super::judge(&forms.iter().collect::<Vec<_>>(), model)
    }

    #[test]
    fn original_assertions_use_ordered_arguments_defaults_and_first_matching_rows() {
        let model = "((define-fun f ((x Int) (p Bool)) Int\
            (ite (and (= x 0) (= p true)) 7\
             (ite (and (= true p) (= 0 x)) 99\
              (ite (and (= false p) (= 0 x)) 8\
               (ite (and (= x 1) (= p true)) 9 (- 3)))))))";
        let source = "(declare-fun f (Int Bool) Int)\
            (assert (= (f 0 true) 7))(assert (= (f 0 false) 8))\
            (assert (= (f 1 true) 9))(assert (= (f 2 false) (- 3)))";
        assert!(check(source, model).is_ok());
        assert!(check(&format!("{source}(assert (= (f 0 true) 99))"), model).is_err());
    }

    #[test]
    fn fractional_inputs_and_nonliteral_bodies_keep_the_general_interpreter() {
        assert!(check(
            "(declare-fun f (Real) Real)(assert (= (f (/ 1 2)) 5))",
            "((define-fun f ((x Real)) Real (ite (= x (/ 1 2)) 5 6)))"
        )
        .is_ok());
        assert!(check(
            "(declare-fun f (Int Int) Int)\
            (assert (= (f 0 2) 2))(assert (= (f 1 0) 1))",
            "((define-fun f ((x Int) (y Int)) Int (ite (= x 0) y 1)))"
        )
        .is_ok());
    }

    #[test]
    fn repeated_calls_cannot_hide_annotations_or_a_later_false_assertion() {
        let source = "(declare-fun f (Int) Int)(assert (= (f 0) 0))\
            (assert (! true :named p))(assert (= (f 0) 0))(assert p)";
        let model = "((define-fun f ((x Int)) Int (! 0 :named p)))";
        assert!(check(source, model).is_err());
        assert!(check(
            "(declare-fun f (Int) Int)(assert (= (f 0) 1))\
            (assert (= (f 0) 2))",
            "((define-fun f ((x Int)) Int (ite (= x 0) 1 0)))"
        )
        .is_err());
    }

    #[test]
    fn shadowed_operators_do_not_authorize_a_literal_table() {
        let model = "((define-fun f ((x Int)) Int (ite (= x 0) 7 8))\
            (define-fun = ((x Int) (y Int)) Bool false))";
        assert!(check("(declare-fun f (Int) Int)(assert (< (f 0) 8))", model).is_err());
        assert!(check(
            "(declare-datatype K ((|=| (left Int) (right Int))))\
            (declare-fun f (Int) Int)(assert (< (f 0) 8))",
            "((define-fun f ((x Int)) Int (ite (= x 0) 7 8)))"
        )
        .is_err());
        assert!(check(
            "(declare-fun f (Int) Bool)(assert (f 0))\
             (assert (or (! false :named true) (not false)))(assert (f 0))",
            "((define-fun f ((x Int)) Bool (ite (= x 0) true false)))"
        )
        .is_err());
        assert!(check(
            "(declare-fun f (Bool) Bool)(assert (f false))",
            "((define-fun f ((true Bool)) Bool (ite (= true false) true false)))"
        )
        .is_err());
    }
}
