//! Check quantified assertions directly against a printed array model.
//! A known value must hold for every valuation of the surrounding binders.
//! A write of an arbitrary value can still leave other locations known.

use super::{load, reserved, symbol, HashMap, Judge, Rational, Rc, SExpr, SExprKind, Value};
use crate::check_control::CheckControl;

#[derive(Clone)]
enum Partial {
    Known(Value),
    Write(Rc<(Partial, Rational, Partial)>),
    Any,
}

use Partial::*;

impl Partial {
    fn read(&self, index: &Rational) -> Option<Self> {
        let mut base = self;
        loop {
            match base {
                Known(Value::Array(a)) => return Some(Known(a.get(index))),
                Write(update) if update.1 == *index => return Some(update.2.clone()),
                Write(update) => base = &update.0,
                Any => return Some(Any),
                _ => return None,
            }
        }
    }
}

struct Replay<'a> {
    judge: Judge,
    scopes: Vec<HashMap<String, Partial>>,
    control: &'a CheckControl,
}

fn list(e: &SExpr) -> Option<&[SExpr]> {
    match &e.kind {
        SExprKind::List(v) if !v.is_empty() => Some(v),
        _ => None,
    }
}

impl Replay<'_> {
    fn eval(&mut self, term: &SExpr, depth: usize) -> Option<Partial> {
        self.control.poll().ok()?;
        if depth > 96 {
            return None;
        }
        let Some((head, args)) = list(term).and_then(|v| v.split_first()) else {
            if let Some(name) = symbol(term) {
                for frame in self.scopes.iter().rev() {
                    if let Some(v) = frame.get(name) {
                        return Some(v.clone());
                    }
                }
            }
            return self.judge.eval(term).ok().map(Known);
        };
        if let Some(op @ ("forall" | "exists" | "let")) = reserved(head) {
            let [bindings, body] = args else { return None };
            let mut frame = HashMap::new();
            for binding in list(bindings)? {
                let [key, expr] = list(binding)? else {
                    return None;
                };
                let v = if op == "let" {
                    self.eval(expr, depth + 1)?
                } else {
                    Any
                };
                if frame.insert(symbol(key)?.to_owned(), v).is_some() {
                    return None;
                }
            }
            self.scopes.push(frame);
            let result = self.eval(body, depth + 1)?;
            self.scopes.pop();
            // Both quantified sorts are inhabited. If the body is
            // constant in the bound variables, so is either quantifier.
            return match (op, &result) {
                ("let", _) | (_, Known(Value::Bool(_)) | Any) => Some(result),
                _ => None,
            };
        }
        let op = symbol(head)?;
        if self.judge.globals.contains_key(op) || self.scopes.iter().any(|s| s.contains_key(op)) {
            return None;
        }
        let args = args
            .iter()
            .map(|e| self.eval(e, depth + 1))
            .collect::<Option<Vec<_>>>()?;
        match (op, args.as_slice()) {
            ("select", [a, Known(Value::Number(i))]) => return a.read(i),
            ("store", [a, Known(Value::Number(i)), v])
                if !matches!((a, v), (Known(_), Known(_))) =>
            {
                return Some(Write(Rc::new((a.clone(), i.clone(), v.clone()))));
            }
            ("or" | "and", _) => {
                let decisive = op == "or";
                if args
                    .iter()
                    .any(|v| matches!(v, Known(Value::Bool(b)) if *b == decisive))
                {
                    return Some(Known(Value::Bool(decisive)));
                }
            }
            ("select", [_, _])
            | ("store", [_, _, _])
            | ("not", [_])
            | ("ite", [_, _, _])
            | ("-", [_, ..])
            | ("+" | "*" | "=" | "distinct" | "<" | ">" | "<=" | ">=", [_, _, ..]) => (),
            _ => return None,
        }
        let mut exact = Vec::with_capacity(args.len());
        for v in args {
            let Known(value) = v else { return Some(Any) };
            exact.push(value);
        }
        self.judge.apply(op, &exact).ok().map(Known)
    }
}

pub(in crate::script_route::ufla) fn check(
    commands: &[SExpr],
    printed: &str,
    control: &CheckControl,
) -> Option<()> {
    let mut declarations = Vec::new();
    let mut assertions = Vec::new();
    for command in commands {
        match list(command)? {
            [head, body] if reserved(head) == Some("assert") => assertions.push(body),
            [head, ..] if matches!(reserved(head), Some("declare-const" | "declare-fun")) => {
                declarations.push(command)
            }
            _ => return None,
        }
    }
    let mut replay = Replay {
        judge: load(&declarations, printed).ok()?,
        scopes: Vec::new(),
        control,
    };
    for assertion in assertions {
        if !matches!(replay.eval(assertion, 0)?, Known(Value::Bool(true))) {
            return None;
        }
    }
    control.poll().ok()
}
