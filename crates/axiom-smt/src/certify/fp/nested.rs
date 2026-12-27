//! Flattening of nested bit-vector arrays.
//!
//! An array from `I`-bit indices to arrays from `J`-bit indices denotes exactly one array from
//! `I+J`-bit indices, outer index high: `(select (select m i) j)` reads `(select m' (concat i j))`.
//! Flattening declares each nested constant at its flattened sort. A select of a nested array is
//! a row, kept as the flattened array it reads and its outer index; selects and stores on a row
//! address `(concat index j)`, and a store into a nested array must write back a row of that same
//! array at that same index, which then is the flattened array itself. Any other use of a row,
//! and any nested array outside constant declarations and assertions, refuses the script.
//!
//! Flattening maps the models of the original script one-to-one onto the models of the flattened
//! script, so a refutation of the flattened script refutes the original. A model of the flattened
//! script becomes an answer only after [`super::unflatten_model`] restates it over the nested
//! sorts and the original commands judge it.

use std::collections::{HashMap, HashSet};

use super::{atom, items, reserved, symbol, Environment};
use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, Token, TokenKind};
use crate::term::floating_point::Sort;

const MAX_DEPTH: usize = 512;

/// A script whose nested constants are declared at their flattened sorts.
pub(crate) struct Flattened {
    pub(crate) commands: Vec<SExpr>,
    /// Each nested constant with its original sort.
    pub(crate) nested: Vec<(String, Sort)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Shape {
    Other,
    /// A nested array, as its flattened image.
    Nested,
    /// A row: the keys of the nested array it was selected from and of its outer index.
    Row {
        root: u32,
        index: u32,
    },
}

#[derive(Clone)]
struct Local {
    expr: SExpr,
    shape: Shape,
    /// Terms with equal keys are syntactically equal once let bindings are expanded.
    key: u32,
    /// A row's outer index.
    outer: Option<SExpr>,
}

#[derive(Eq, Hash, PartialEq)]
enum Key {
    Atom(String),
    Node(Vec<u32>),
}

struct Flattener<'a> {
    nested: HashSet<String>,
    keys: HashMap<Key, u32>,
    used: HashSet<String>,
    control: &'a CheckControl,
}

fn node(template: &SExpr, text: &str, kind: TokenKind) -> SExpr {
    SExpr {
        span: template.span.clone(),
        kind: SExprKind::Atom(Token {
            text: text.into(),
            kind,
            span: template.span.clone(),
        }),
    }
}

fn list(template: &SExpr, children: Vec<SExpr>) -> SExpr {
    SExpr {
        span: template.span.clone(),
        kind: SExprKind::List(children),
    }
}

fn bit_vector_width(expr: &SExpr) -> Option<u32> {
    match items(expr).ok()? {
        [underscore, name, width] if reserved(underscore, "_") && atom(name) == Some("BitVec") => {
            match &width.kind {
                SExprKind::Atom(token) if token.kind == TokenKind::Numeral => {
                    token.text.parse().ok()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The outer and inner index widths and the element sort of a nested array sort expression.
fn nested_sort(expr: &SExpr) -> Option<(u32, u32, &SExpr)> {
    let [head, index, element] = items(expr).ok()? else {
        return None;
    };
    let [inner_head, inner_index, inner_element] = items(element).ok()? else {
        return None;
    };
    (atom(head) == Some("Array") && atom(inner_head) == Some("Array")).then_some(())?;
    Some((
        bit_vector_width(index)?,
        bit_vector_width(inner_index)?,
        inner_element,
    ))
}

/// Whether an expression contains an array sort whose element sort is an array sort.
pub(crate) fn mentions_nested(expr: &SExpr) -> bool {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        if let SExprKind::List(children) = &expr.kind {
            if let [head, _, element] = children.as_slice() {
                if atom(head) == Some("Array")
                    && matches!(items(element), Ok([inner, _, _]) if atom(inner) == Some("Array"))
                {
                    return true;
                }
            }
            pending.extend(children);
        }
    }
    false
}

fn flat_sort(template: &SExpr, width: u32, element: &SExpr) -> SExpr {
    list(
        template,
        vec![
            node(template, "Array", TokenKind::SimpleSymbol),
            list(
                template,
                vec![
                    node(template, "_", TokenKind::Reserved),
                    node(template, "BitVec", TokenKind::SimpleSymbol),
                    node(template, &width.to_string(), TokenKind::Numeral),
                ],
            ),
            element.clone(),
        ],
    )
}

/// Flattens the nested arrays of `commands`, or returns `None` when they mention none.
pub(crate) fn flatten(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Option<Flattened>, String> {
    if !commands.iter().any(|command| mentions_nested(command)) {
        return Ok(None);
    }
    let mut used = HashSet::new();
    let mut pending = commands.to_vec();
    while let Some(expr) = pending.pop() {
        match &expr.kind {
            SExprKind::Atom(token) => {
                used.insert(token.text.clone());
            }
            SExprKind::List(children) => pending.extend(children),
        }
    }
    let mut flattener = Flattener {
        nested: HashSet::new(),
        keys: HashMap::new(),
        used,
        control,
    };
    let mut nested = Vec::new();
    let mut result = Vec::with_capacity(commands.len());
    for command in commands {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(command)?;
        let head = xs.first().and_then(atom);
        let declared = match (head, xs.len()) {
            (Some("declare-const"), 3) => Some(&xs[2]),
            (Some("declare-fun"), 4) if items(&xs[2])?.is_empty() => Some(&xs[3]),
            _ => None,
        };
        if let Some((sort, (outer, inner, element))) =
            declared.and_then(|sort| Some((sort, nested_sort(sort)?)))
        {
            let original = Environment::default().read_sort(sort)?;
            if original.nested_parts().is_none() {
                return Err("unsupported nested array sort".into());
            }
            let name = symbol(&xs[1])?;
            flattener.nested.insert(name.into());
            nested.push((name.into(), original));
            let mut children = xs.to_vec();
            *children.last_mut().unwrap() = flat_sort(command, outer + inner, element);
            result.push(list(command, children));
            continue;
        }
        match (head, xs.len()) {
            (Some("assert"), 2) => {
                let term = flattener.term(&xs[1], &HashMap::new(), 0)?;
                if term.shape != Shape::Other {
                    return Err("an array-valued FP assertion".into());
                }
                result.push(list(command, vec![xs[0].clone(), term.expr]));
            }
            _ if mentions_nested(command) => {
                return Err("nested arrays outside constant declarations and assertions".into());
            }
            (Some("define-fun"), 5) => {
                let mut parameters = HashMap::new();
                for parameter in items(&xs[2])? {
                    let pair = items(parameter)?;
                    let name = symbol(pair.first().ok_or("FP parameter")?)?;
                    let local = flattener.leaf(&pair[0], Shape::Other);
                    parameters.insert(name.to_owned(), local);
                }
                let body = flattener.term(&xs[4], &parameters, 0)?;
                if body.shape != Shape::Other {
                    return Err("an array-valued FP definition".into());
                }
                let mut children = xs.to_vec();
                children[4] = body.expr;
                result.push(list(command, children));
            }
            _ => result.push((*command).clone()),
        }
    }
    Ok(Some(Flattened {
        commands: result,
        nested,
    }))
}

impl Flattener<'_> {
    fn key(&mut self, key: Key) -> u32 {
        let next = u32::try_from(self.keys.len()).unwrap_or(u32::MAX);
        *self.keys.entry(key).or_insert(next)
    }

    /// The key of a small expression taken as written, such as an indexed operator.
    fn written(&mut self, expr: &SExpr) -> u32 {
        match &expr.kind {
            SExprKind::Atom(token) => {
                self.key(Key::Atom(format!("{:?} {}", token.kind, token.text)))
            }
            SExprKind::List(children) => {
                let keys = children.iter().map(|child| self.written(child)).collect();
                self.key(Key::Node(keys))
            }
        }
    }

    fn leaf(&mut self, expr: &SExpr, shape: Shape) -> Local {
        Local {
            expr: expr.clone(),
            shape,
            key: self.written(expr),
            outer: None,
        }
    }

    fn fresh(&mut self, template: &SExpr) -> SExpr {
        let mut ordinal = self.used.len();
        loop {
            let name = format!("@fp-row{ordinal}");
            if self.used.insert(name.clone()) {
                return node(template, &name, TokenKind::QuotedSymbol);
            }
            ordinal += 1;
        }
    }

    fn concat(template: &SExpr, outer: &SExpr, inner: &SExpr) -> SExpr {
        list(
            template,
            vec![
                node(template, "concat", TokenKind::SimpleSymbol),
                outer.clone(),
                inner.clone(),
            ],
        )
    }

    fn term(
        &mut self,
        expr: &SExpr,
        locals: &HashMap<String, Local>,
        depth: usize,
    ) -> Result<Local, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if depth > MAX_DEPTH {
            return Err("nested array term depth".into());
        }
        let SExprKind::List(xs) = &expr.kind else {
            if let Some(local) = atom(expr).and_then(|name| locals.get(name)) {
                return Ok(local.clone());
            }
            let shape = if atom(expr).is_some_and(|name| self.nested.contains(name)) {
                Shape::Nested
            } else {
                Shape::Other
            };
            return Ok(self.leaf(expr, shape));
        };
        let Some(head) = xs.first() else {
            return Ok(self.leaf(expr, Shape::Other));
        };
        if reserved(head, "forall") || reserved(head, "exists") {
            return Err("nested arrays beside FP quantifiers".into());
        }
        if reserved(head, "let") && xs.len() == 3 {
            let mut inner = locals.clone();
            let mut bindings = Vec::new();
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("invalid FP let binding".into());
                }
                let value = self.term(&pair[1], locals, depth + 1)?;
                let local = if let (Shape::Row { .. }, Some(outer)) = (value.shape, value.outer) {
                    // A row binds its flattened array and outer index under fresh names.
                    let array = self.fresh(&pair[0]);
                    let index = self.fresh(&pair[0]);
                    bindings.push(list(binding, vec![array.clone(), value.expr]));
                    bindings.push(list(binding, vec![index.clone(), outer]));
                    Local {
                        expr: array,
                        shape: value.shape,
                        key: value.key,
                        outer: Some(index),
                    }
                } else {
                    bindings.push(list(binding, vec![pair[0].clone(), value.expr]));
                    Local {
                        expr: pair[0].clone(),
                        shape: value.shape,
                        key: value.key,
                        outer: None,
                    }
                };
                inner.insert(symbol(&pair[0])?.to_owned(), local);
            }
            let body = self.term(&xs[2], &inner, depth + 1)?;
            // A row's index may name this let's bindings, so it is read under the ones it names.
            let outer = body
                .outer
                .map(|outer| Self::under(expr, head, &xs[1], &bindings, outer));
            let bindings = list(&xs[1], bindings);
            return Ok(Local {
                expr: list(expr, vec![head.clone(), bindings, body.expr]),
                outer,
                ..body
            });
        }
        if reserved(head, "!") && xs.len() >= 2 {
            let inner = self.term(&xs[1], locals, depth + 1)?;
            if inner.shape != Shape::Other {
                return Err("an annotated nested array term".into());
            }
            let mut children = xs.to_vec();
            children[1] = inner.expr;
            return Ok(Local {
                expr: list(expr, children),
                ..inner
            });
        }
        if mentions_nested(head) {
            return Err("a nested array qualified identifier".into());
        }
        let mut keys = vec![self.written(head)];
        let mut arguments = Vec::with_capacity(xs.len() - 1);
        for child in &xs[1..] {
            let argument = self.term(child, locals, depth + 1)?;
            keys.push(argument.key);
            arguments.push(argument);
        }
        let key = self.key(Key::Node(keys));
        let rebuilt = |children: Vec<SExpr>| {
            list(
                expr,
                std::iter::once(head.clone()).chain(children).collect(),
            )
        };
        let (expr, shape, outer) = match (atom(head), arguments.as_slice()) {
            (Some("select"), [array, index])
                if array.shape == Shape::Nested && index.shape == Shape::Other =>
            {
                (
                    array.expr.clone(),
                    Shape::Row {
                        root: array.key,
                        index: index.key,
                    },
                    Some(index.expr.clone()),
                )
            }
            (Some("select"), [array, index]) if index.shape == Shape::Other => {
                match (array.shape, &array.outer) {
                    (Shape::Row { .. }, Some(outer)) => (
                        rebuilt(vec![
                            array.expr.clone(),
                            Self::concat(expr, outer, &index.expr),
                        ]),
                        Shape::Other,
                        None,
                    ),
                    _ => (Self::plain(expr, head, &arguments)?, Shape::Other, None),
                }
            }
            (Some("store"), [array, index, value])
                if array.shape == Shape::Nested && index.shape == Shape::Other =>
            {
                let row = Shape::Row {
                    root: array.key,
                    index: index.key,
                };
                if value.shape != row {
                    return Err("a nested array store of anything but its own updated row".into());
                }
                (value.expr.clone(), Shape::Nested, None)
            }
            (Some("store"), [array, index, value])
                if index.shape == Shape::Other && value.shape == Shape::Other =>
            {
                match (array.shape, &array.outer) {
                    (Shape::Row { .. }, Some(outer)) => (
                        rebuilt(vec![
                            array.expr.clone(),
                            Self::concat(expr, outer, &index.expr),
                            value.expr.clone(),
                        ]),
                        array.shape,
                        Some(outer.clone()),
                    ),
                    _ => (Self::plain(expr, head, &arguments)?, Shape::Other, None),
                }
            }
            (Some("ite"), [condition, then, otherwise])
                if condition.shape == Shape::Other
                    && then.shape != Shape::Other
                    && then.shape == otherwise.shape =>
            {
                let children = arguments.iter().map(|a| a.expr.clone()).collect();
                (rebuilt(children), then.shape, then.outer.clone())
            }
            (Some("=" | "distinct"), _) if arguments.iter().all(|a| a.shape == Shape::Nested) => {
                let children = arguments.iter().map(|a| a.expr.clone()).collect();
                (rebuilt(children), Shape::Other, None)
            }
            _ => (Self::plain(expr, head, &arguments)?, Shape::Other, None),
        };
        Ok(Local {
            expr,
            shape,
            key,
            outer,
        })
    }

    /// `outer` read under those of a let's `bindings` it names, outside that let. Each binding's
    /// value reads the enclosing scope, so an `outer` that is a bound name is that binding's value.
    /// Copying only these keeps a chain of lets around a row linear in size, where copying every
    /// binding doubled it at each let.
    fn under(
        template: &SExpr,
        head: &SExpr,
        list_template: &SExpr,
        bindings: &[SExpr],
        outer: SExpr,
    ) -> SExpr {
        fn bound(binding: &SExpr) -> Option<(&str, &SExpr)> {
            match &binding.kind {
                SExprKind::List(pair) if pair.len() == 2 => {
                    atom(&pair[0]).map(|name| (name, &pair[1]))
                }
                _ => None,
            }
        }
        if let Some(name) = atom(&outer) {
            if let Some((_, value)) = bindings
                .iter()
                .filter_map(bound)
                .find(|(bound, _)| *bound == name)
            {
                return value.clone();
            }
        }
        let mut names = HashSet::new();
        let mut pending = vec![&outer];
        while let Some(expr) = pending.pop() {
            match &expr.kind {
                SExprKind::Atom(_) => {
                    names.extend(atom(expr));
                }
                SExprKind::List(children) => pending.extend(children),
            }
        }
        let named: Vec<SExpr> = bindings
            .iter()
            .filter(|binding| bound(binding).is_none_or(|(name, _)| names.contains(name)))
            .cloned()
            .collect();
        if named.is_empty() {
            return outer;
        }
        list(
            template,
            vec![head.clone(), list(list_template, named), outer],
        )
    }

    /// An application none of whose arguments is a nested array or a row.
    fn plain(expr: &SExpr, head: &SExpr, arguments: &[Local]) -> Result<SExpr, String> {
        if arguments.iter().any(|a| a.shape != Shape::Other) {
            return Err("a nested array or row outside select, store, ite and equality".into());
        }
        let children = arguments.iter().map(|a| a.expr.clone());
        Ok(list(
            expr,
            std::iter::once(head.clone()).chain(children).collect(),
        ))
    }
}
