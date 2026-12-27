//! Filter a byte read by unary predicates over literal store chains.
//! Missing rows depend on the original array, so retain those candidates.
//! Only refute a scalar assertion when its entire support is covered.

use super::*;

type Id = usize;

enum Node<'a> {
    Constant(Value),
    Byte,
    Lookup(Id),
    Apply(&'a SExpr, Vec<Id>),
}

#[derive(Default)]
struct Filter<'a> {
    nodes: Vec<Node<'a>>,
    locals: HashMap<&'a str, Id>,
    input: Option<Leaf>,
    rows: HashMap<Integer, Value>,
    table: Option<(&'a str, u32, u32)>,
}

fn bits(term: &SExpr, ctl: &CheckControl) -> Option<(u32, Integer)> {
    if let Ok(xs) = items(term) {
        if !matches!(xs,[h,_,_] if reserved(h,"_"))
            || !xs.iter().all(|x| matches!(x.kind, SExprKind::Atom(_)))
        {
            return None;
        }
    }
    match Environment::default()
        .eval(term, &HashMap::new(), ctl)
        .ok()?
    {
        Value::Bits(w, n) => Some((w, n)),
        _ => None,
    }
}

impl<'a> Filter<'a> {
    fn store(&mut self, name: &'a str, mut rhs: &'a SExpr, analysis: &Analysis<'_>) -> Option<()> {
        let mut writes = Vec::new();
        while let Ok([head, base, key, val]) = items(rhs) {
            analysis.control.poll().ok()?;
            if atom(head)? != "store" {
                return None;
            }
            writes.push((bits(key, analysis.control)?, bits(val, analysis.control)?));
            rhs = base;
        }
        let base = symbol(rhs).ok()?;
        let (iw, ew) = match self.table {
            None => {
                let Sort::Array(i, w) = analysis.env.values.get(base)?.sort() else {
                    return None;
                };
                (i, w)
            }
            Some((last, i, w)) if last == base => (i, w),
            _ => return None,
        };
        for ((i, k), (w, v)) in writes.into_iter().rev() {
            if i != iw || w != ew {
                return None;
            }
            self.rows.insert(k, Value::Bits(w, v));
        }
        self.table = Some((name, iw, ew));
        Some(())
    }

    fn term(&mut self, t: &'a SExpr, a: &Analysis<'_>, depth: usize) -> Option<Id> {
        a.control.poll().ok()?;
        if depth > 32 || self.nodes.len() >= 128 {
            return None;
        }
        if let Some(id) = atom(t).and_then(|n| self.locals.get(n)) {
            return Some(*id);
        }
        let node = if let Some((w, k)) = bits(t, a.control) {
            Node::Constant(Value::Bits(w, k))
        } else {
            let (head, args) = items(t).ok()?.split_first()?;
            if atom(head) == Some("select") {
                let [array, index] = args else { return None };
                let name = symbol(array).ok()?;
                if self.table.is_some_and(|(n, _, _)| n == name) {
                    Node::Lookup(self.term(index, a, depth + 1)?)
                } else {
                    let (w, k) = bits(index, a.control)?;
                    if a.env.values.get(name)?.sort() != Sort::Array(w, 8) {
                        return None;
                    }
                    let leaf = Leaf::Read(name.into(), w, k, 8);
                    if self.input.as_ref().is_some_and(|x| x != &leaf) {
                        return None;
                    }
                    self.input = Some(leaf);
                    Node::Byte
                }
            } else {
                if args.len() > 3
                    || !matches!(
                        atom(head),
                        Some(
                            "not" | "=" | "bvadd" | "bvsub" | "bvmul" | "bvand" | "bvor" | "concat"
                        ) | None
                    )
                {
                    return None;
                }
                if atom(head).is_none() {
                    let op = items(head).ok()?;
                    if !op.iter().all(|x| matches!(x.kind, SExprKind::Atom(_)))
                        || !matches!(
                            op.get(1).and_then(atom),
                            Some("extract" | "sign_extend" | "zero_extend")
                        )
                    {
                        return None;
                    }
                }
                Node::Apply(
                    head,
                    args.iter()
                        .map(|x| self.term(x, a, depth + 1))
                        .collect::<Option<_>>()?,
                )
            }
        };
        self.nodes.push(node);
        Some(self.nodes.len() - 1)
    }

    fn read(mut t: &'a SExpr, a: &Analysis<'_>) -> Option<(Self, Id)> {
        let mut filter = Self::default();
        let mut names = HashSet::new();
        while let Ok([h, b, body]) = items(t) {
            a.control.poll().ok()?;
            if !reserved(h, "let") {
                break;
            }
            let [binding] = items(b).ok()? else {
                return None;
            };
            let [n, rhs] = items(binding).ok()? else {
                return None;
            };
            let name = symbol(n).ok()?;
            if a.symbols.contains_key(name) || !names.insert(name) {
                return None;
            }
            if matches!(items(rhs),Ok([op,_,_,_]) if atom(op)==Some("store")) {
                // No earlier lookup may observe a later overwrite.
                if filter.nodes.iter().any(|n| matches!(n, Node::Lookup(_))) {
                    return None;
                }
                filter.store(name, rhs, a)?;
            } else {
                let id = filter.term(rhs, a, 0)?;
                filter.locals.insert(name, id);
            }
            t = body;
        }
        filter.table?;
        let root = filter.term(t, a, 0)?;
        Some((filter, root))
    }

    fn evaluate(&self, byte: u8, root: Id, ctl: &CheckControl) -> Option<Value> {
        let mut values: Vec<Value> = Vec::new();
        for node in &self.nodes {
            ctl.poll().ok()?;
            values.push(match node {
                Node::Constant(v) => v.clone(),
                Node::Byte => Value::Bits(8, byte.into()),
                Node::Lookup(i) => {
                    let Value::Bits(w, k) = &values[*i] else {
                        return None;
                    };
                    if *w != self.table?.1 {
                        return None;
                    }
                    self.rows.get(k)?.clone()
                }
                Node::Apply(head, args) => {
                    let args = args.iter().map(|&i| values[i].clone()).collect();
                    constant_call(&Environment::default(), head, args, ctl).ok()?
                }
            });
        }
        Some(values.swap_remove(root))
    }
}

// Vary the last byte needed by the let chain fastest. Bindings before
// its first use are invariant throughout each trip through that domain.
fn prefix<'a>(
    a: &Analysis<'_>,
    mut term: &'a SExpr,
    vars: &mut [Leaf],
) -> Option<(Vec<(&'a str, &'a SExpr)>, &'a SExpr)> {
    let mut bindings = Vec::new();
    let mut scope = HashMap::new();
    let mut seen = HashSet::new();
    while let Ok([head, block, body]) = items(term) {
        if !reserved(head, "let") {
            break;
        }
        let [binding] = items(block).ok()? else { break };
        let [name, rhs] = items(binding).ok()? else {
            return None;
        };
        let name = symbol(name).ok()?;
        let value = a.expression(rhs, &scope, 0).ok()?;
        // An array alias copies every cell during evaluation, even
        // when a later select only contributes one read to the goal.
        if value.support.iter().any(|leaf| !vars.contains(leaf)) {
            break;
        }
        let Some(inner) = vars
            .iter()
            .position(|v| !seen.contains(v) && !value.support.contains(v))
        else {
            break;
        };
        vars.swap(0, inner);
        seen.extend(value.support.iter().cloned());
        scope.insert(name.to_owned(), value);
        bindings.push((name, rhs));
        term = body;
    }
    Some((bindings, term))
}

pub(super) fn conflict(mut a: Analysis<'_>, parent: &CheckControl) -> Option<()> {
    if !a.env.functions.is_empty()
        || !a
            .declarations
            .iter()
            .all(|(_, s)| matches!(s, Sort::Array(_, _)))
    {
        return None;
    }
    let control = parent.within_work(1 << 20);
    let mut domains: HashMap<Leaf, Vec<u8>> = HashMap::new();
    let mut pending = Vec::new();
    for &assertion in &a.assertions {
        control.poll().ok()?;
        if let Some((filter, id)) = Filter::read(assertion, &a) {
            let leaf = filter.input.clone()?;
            let bytes = domains.entry(leaf).or_insert_with(|| (0..=255).collect());
            bytes.retain(|&v| filter.evaluate(v, id, &control) != Some(Value::Boolean(false)));
        } else {
            pending.push(assertion);
        }
    }
    if domains.is_empty() {
        return None;
    }
    let mut goals = Vec::new();
    for term in pending {
        let expr = a.expression(term, &HashMap::new(), 0).ok()?;
        let vars = expr.support.iter().cloned().collect::<Vec<_>>();
        if !vars.iter().all(|x| domains.contains_key(x)) {
            continue;
        }
        if let [leaf @ Leaf::Read(n, _, k, _)] = vars.as_slice() {
            let bytes = domains.get_mut(leaf)?;
            bytes.retain(|&v| {
                let Some(Value::Array(array)) = a.env.values.get_mut(n) else {
                    return true;
                };
                array.rows.insert(k.clone(), v.into());
                !matches!(
                    a.env.eval(term, &HashMap::new(), &control),
                    Ok(Value::Boolean(false))
                )
            });
        } else if !vars.is_empty() {
            goals.push((term, vars));
        }
    }
    if domains.values().any(Vec::is_empty) {
        return control.poll().ok();
    }
    'goals: for (term, mut vars) in goals {
        let count = vars
            .iter()
            .try_fold(1usize, |n, k| n.checked_mul(domains[k].len()))?;
        if count > 16384 {
            continue;
        }
        let (bindings, body) = prefix(&a, term, &mut vars)?;
        let period = domains[&vars[0]].len();
        let mut locals = HashMap::new();
        for mut i in 0..count {
            control.poll().ok()?;
            let refresh = i % period == 0;
            for leaf in &vars {
                let Leaf::Read(n, _, k, _) = leaf else {
                    return None;
                };
                let Value::Array(array) = a.env.values.get_mut(n)? else {
                    return None;
                };
                let bytes = &domains[leaf];
                array.rows.insert(k.clone(), bytes[i % bytes.len()].into());
                i /= bytes.len();
            }
            if refresh {
                locals.clear();
                for &(name, rhs) in &bindings {
                    let value = a.env.eval(rhs, &locals, &control).ok()?;
                    locals.insert(name.to_owned(), value);
                }
            }
            if a.env.eval(body, &locals, &control).ok()? != Value::Boolean(false) {
                continue 'goals;
            }
        }
        return control.poll().ok();
    }
    None
}
