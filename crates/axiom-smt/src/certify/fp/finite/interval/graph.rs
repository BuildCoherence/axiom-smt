use super::*;
use crate::reader::TokenKind;
use crate::term::floating_point::rounding;

impl<'a> Graph<'a> {
    fn push(&mut self, expr: Expr<'a>, domain: Domain) -> Option<Id> {
        let id = self.nodes.len();
        if let (Expr::Input, Domain::Number(f, Some(Range(a, b)))) = (expr, domain) {
            if a == b {
                let prior = *self.literals.entry((f, a.bits)).or_insert(id);
                if prior != id {
                    return Some(prior);
                }
            }
        }
        if id >= 2048 {
            return None;
        }
        self.nodes.push(expr);
        self.domains.push(domain);
        Some(id)
    }

    fn cast(&mut self, input: Id, f: Format) -> Option<Id> {
        let Domain::Bits(width, cast) = self.domains[input] else {
            return None;
        };
        if width != f.width() {
            return None;
        }
        if let Some(id) = cast {
            return (self.domains[id].format()? == f).then_some(id);
        }
        let id = self.push(Expr::Input, Domain::Number(f, None))?;
        self.domains[input] = Domain::Bits(width, Some(id));
        self.inputs.push(id);
        Some(id)
    }

    fn not(&mut self, arg: Id) -> Option<Id> {
        if !matches!(self.domains[arg], Domain::Bool(_)) {
            return None;
        }
        self.push(Expr::Not(arg), Domain::Bool(None))
    }

    fn guard_value(
        &mut self,
        (cond, yes, no): (&'a SExpr, bool, bool),
        locals: &HashMap<&'a str, Id>,
        depth: usize,
        control: &CheckControl,
    ) -> Option<Id> {
        let i = self.term(cond, locals, depth + 1, control)?;
        if !matches!(self.domains[i], Domain::Bool(_)) {
            return None;
        }
        match (yes, no) {
            (true, false) => Some(i),
            (false, true) => self.not(i),
            _ => self.push(Expr::Input, Domain::Bool(Some(yes))),
        }
    }

    fn term(
        &mut self,
        term: &'a SExpr,
        locals: &HashMap<&'a str, Id>,
        depth: usize,
        control: &CheckControl,
    ) -> Option<Id> {
        control.poll().ok()?;
        if depth > 48 {
            return None;
        }
        if let Some(n) = atom(term) {
            if let Some(id) = locals.get(n).or_else(|| self.names.get(n)) {
                return Some(*id);
            }
            let domain = match n {
                "true" | "false" => Domain::Bool(Some(n == "true")),
                _ => Domain::Mode(Some(rounding(n)? as u8)),
            };
            return self.push(Expr::Input, domain);
        }
        let (head, args) = items(term).ok()?.split_first()?;
        if let Some(&(param, format, body)) = atom(head).and_then(|op| self.predicates.get(op)) {
            let [arg] = args else { return None };
            let x = self.term(arg, locals, depth + 1, control)?;
            if self.domains[x].format()? != format {
                return None;
            }
            // A definition sees the formal parameter, never a caller's let bindings.
            let id = self.term(body, &HashMap::from([(param, x)]), depth + 1, control)?;
            return matches!(self.domains[id], Domain::Bool(_)).then_some(id);
        }
        if reserved(head, "let") {
            let [bindings, body] = args else { return None };
            let mut scope = locals.clone();
            for binding in items(bindings).ok()? {
                let [name, rhs] = items(binding).ok()? else {
                    return None;
                };
                scope.insert(
                    symbol(name).ok()?,
                    self.term(rhs, locals, depth + 1, control)?,
                );
            }
            return self.term(body, &scope, depth + 1, control);
        }
        // Forget correlations between different words, but keep repeated
        // reads at the same constant address and identical concatenations.
        // This lets a cast in a bound constrain the same cast in the body.
        if let (Some("select"), [array, key]) = (atom(head), args) {
            let name = symbol(array).ok()?;
            let &(index, width) = self.arrays.get(name)?;
            let (w, value) = constant_bits(key, control)?;
            if w != index || locals.contains_key(name) {
                return None;
            }
            let key = (name, value);
            if let Some(&id) = self.reads.get(&key) {
                return Some(id);
            }
            let id = self.push(Expr::Input, Domain::Bits(width, None))?;
            self.reads.insert(key, id);
            return Some(id);
        }
        let literal = atom(head) == Some("fp");
        if literal || reserved(head, "_") {
            if literal
                && (args.len() != 3
                    || !args.iter().all(|x| {
                        matches!(&x.kind, SExprKind::Atom(t)
                            if matches!(t.kind, TokenKind::Binary | TokenKind::Hexadecimal))
                    }))
            {
                return None;
            }
            let Value::Float(format, bits) = Environment::default()
                .eval(term, &HashMap::new(), control)
                .ok()?
            else {
                return None;
            };
            let x = Float { format, bits };
            if x.nan() || !supported(format) {
                return None;
            }
            return self.push(Expr::Input, Domain::Number(format, Some(Range(x, x))));
        }
        if atom(head) == Some("=") {
            if let Some(test) = bit_test(args, control) {
                return self.guard_value(test, locals, depth, control);
            }
        }
        if atom(head).is_none() {
            let [under, op, e, p] = items(head).ok()? else {
                return None;
            };
            if !reserved(under, "_") || atom(op)? != "to_fp" {
                return None;
            }
            let f = Format::new(
                super::super::super::numeral(e).ok()?,
                super::super::super::numeral(p).ok()?,
            )
            .ok()?;
            if !supported(f) {
                return None;
            }
            if let [word] = args {
                if let Some((width, bits)) = constant_bits(word, control) {
                    if width != f.width() {
                        return None;
                    }
                    let x = Float {
                        format: f,
                        bits: bits.to_u128()?,
                    };
                    if x.nan() {
                        return None;
                    }
                    return self.push(Expr::Input, Domain::Number(f, Some(Range(x, x))));
                }
                let input = self.term(word, locals, depth + 1, control)?;
                return self.cast(input, f);
            }
            let [mode, argument] = args else { return None };
            let m = self.term(mode, locals, depth + 1, control)?;
            let rm = self.domains[m].mode()?;
            let literal = real_literal(argument, control)
                .map(Value::Real)
                .or_else(|| constant_bits(argument, control).map(|(w, v)| Value::Bits(w, v)));
            if let Some(value) = literal {
                let Value::Float(format, bits) = constant_call(
                    &Environment::default(),
                    head,
                    vec![Value::Rounding(rm), value],
                    control,
                )
                .ok()?
                else {
                    return None;
                };
                let x = Float { format, bits };
                if f != format || x.nan() {
                    return None;
                }
                return self.push(Expr::Input, Domain::Number(f, Some(Range(x, x))));
            }
            let x = self.term(argument, locals, depth + 1, control)?;
            if self.domains[x].format()? == f {
                return Some(x);
            }
            return self.push(Expr::Convert(f, rm, x), Domain::Number(f, None));
        }
        if matches!(atom(head), Some("and" | "or")) && args.len() >= 2 {
            // Negate Boolean results, never the floating-point comparisons:
            // unordered operands make reversed comparisons inequivalent.
            let disjunction = atom(head) == Some("or");
            let mut result = self.term(&args[0], locals, depth + 1, control)?;
            if disjunction {
                result = self.not(result)?;
            }
            for arg in &args[1..] {
                let next = self.term(arg, locals, depth + 1, control)?;
                if !matches!(self.domains[result], Domain::Bool(_))
                    || !matches!(self.domains[next], Domain::Bool(_))
                {
                    return None;
                }
                let next = if disjunction { self.not(next)? } else { next };
                result = self.push(Expr::And(result, next), Domain::Bool(None))?;
            }
            return if disjunction {
                self.not(result)
            } else {
                Some(result)
            };
        }
        if args.len() > 3 {
            return None;
        }
        let ids = args
            .iter()
            .map(|x| self.term(x, locals, depth + 1, control))
            .collect::<Option<Vec<_>>>()?;
        let boolean = Domain::Bool(None);
        let (expr, domain) = match (atom(head), ids.as_slice()) {
            (Some("concat"), &[x, y]) => {
                if let Some(&id) = self.concatenations.get(&(x, y)) {
                    return Some(id);
                }
                let (Domain::Bits(a, _), Domain::Bits(b, _)) = (self.domains[x], self.domains[y])
                else {
                    return None;
                };
                let width = a.checked_add(b).filter(|w| *w <= 128)?;
                let id = self.push(Expr::Input, Domain::Bits(width, None))?;
                self.concatenations.insert((x, y), id);
                return Some(id);
            }
            (Some("not"), [x]) => return self.not(*x),
            (Some("fp.abs"), &[x]) => (
                Expr::Abs(x),
                Domain::Number(self.domains[x].format()?, None),
            ),
            (Some("ite"), &[c, a, b]) if matches!(self.domains[c], Domain::Bool(_)) => {
                // Reinterpretation of a selected word selects the corresponding
                // float. This says nothing about equality of NaN payloads.
                if let (Domain::Bits(w, _), Domain::Bits(v, _)) = (self.domains[a], self.domains[b])
                {
                    let f = match (w, v) {
                        (32, 32) => Format::new(8, 24).ok()?,
                        (64, 64) => Format::new(11, 53).ok()?,
                        _ => return None,
                    };
                    let x = self.cast(a, f)?;
                    let y = self.cast(b, f)?;
                    let id = self.push(Expr::Choose(c, x, y), Domain::Number(f, None))?;
                    return self.push(Expr::Input, Domain::Bits(w, Some(id)));
                }
                let f = self.domains[a].format()?;
                if self.domains[b].format()? != f {
                    return None;
                }
                (Expr::Choose(c, a, b), Domain::Number(f, None))
            }
            (Some("fp.isNaN"), [x]) if self.domains[*x].format().is_some() => {
                (Expr::IsNan(*x), boolean)
            }
            (Some("=>"), [x, y])
                if matches!(self.domains[*x], Domain::Bool(_))
                    && matches!(self.domains[*y], Domain::Bool(_)) =>
            {
                let neg = self.not(*y)?;
                let both = self.push(Expr::And(*x, neg), boolean)?;
                return self.not(both);
            }
            (Some("=" | "fp.eq"), [x, y]) => {
                match (self.domains[*x], self.domains[*y]) {
                    (Domain::Bool(_), Domain::Bool(_)) if atom(head) == Some("=") => {}
                    (Domain::Mode(a), Domain::Mode(b)) if atom(head) == Some("=") => {
                        // Leave equality with an unfixed mode unconstrained.
                        return self.push(Expr::Input, Domain::Bool(a.zip(b).map(|(x, y)| x == y)));
                    }
                    (Domain::Number(f, _), Domain::Number(g, _)) if f == g => {}
                    _ => return None,
                }
                if atom(head) == Some("fp.eq") {
                    (Expr::FpEq(*x, *y), boolean)
                } else {
                    (Expr::Eq(*x, *y), boolean)
                }
            }
            (Some(op @ ("fp.lt" | "fp.leq" | "fp.gt" | "fp.geq")), [x, y]) => {
                if self.domains[*x].format()? != self.domains[*y].format()? {
                    return None;
                }
                let (a, b) = if matches!(op, "fp.lt" | "fp.leq") {
                    (*x, *y)
                } else {
                    (*y, *x)
                };
                (Expr::Le(a, b, matches!(op, "fp.lt" | "fp.gt")), boolean)
            }
            (Some("fp.sqrt"), [m, x]) if self.domains[*m].mode()? == 0 => (
                Expr::Sqrt(*x),
                Domain::Number(self.domains[*x].format()?, None),
            ),
            (Some("fp.neg"), [x]) => (
                Expr::Neg(*x),
                Domain::Number(self.domains[*x].format()?, None),
            ),
            (Some(op @ ("fp.add" | "fp.sub" | "fp.mul" | "fp.div")), [m, x, y]) => {
                let f = self.domains[*x].format()?;
                if f != self.domains[*y].format()? {
                    return None;
                }
                (
                    Expr::Binary(op, self.domains[*m].mode()?, *x, *y),
                    Domain::Number(f, None),
                )
            }
            _ => return None,
        };
        self.push(expr, domain)
    }

    fn zero_test(&mut self, word: Id) -> Option<Id> {
        if let Some(&id) = self.word_zeros.get(&word) {
            return Some(id);
        }
        let id = self.push(Expr::Input, Domain::Bool(None))?;
        self.word_zeros.insert(word, id);
        Some(id)
    }

    // Equal words agree on being zero. The converse fails, so this
    // relaxation applies only to unconditional equality assertions.
    fn word_guard(&mut self, root: &'a SExpr, control: &CheckControl) -> Option<Id> {
        let [eq, a, b] = items(root).ok()? else {
            return None;
        };
        if atom(eq)? != "=" {
            return None;
        }
        for (name, rhs) in [(a, b), (b, a)] {
            let Some(&word) = atom(name).and_then(|n| self.names.get(n)) else {
                continue;
            };
            let Domain::Bits(width, _) = self.domains[word] else {
                continue;
            };
            let test = self.zero_test(word)?;
            let other = if let Some(&id) = atom(rhs).and_then(|n| self.names.get(n)) {
                if !matches!(self.domains[id], Domain::Bits(w, _) if w == width) {
                    return None;
                }
                self.zero_test(id)?
            } else if let Some((w, value)) = constant_bits(rhs, control) {
                if w != width {
                    return None;
                }
                return if value == 0 {
                    Some(test)
                } else {
                    self.not(test)
                };
            } else {
                let [op, cond, t, f] = items(rhs).ok()? else {
                    return None;
                };
                let (wt, yes) = constant_bits(t, control)?;
                let (wf, no) = constant_bits(f, control)?;
                if atom(op)? != "ite" || wt != width || wf != width {
                    return None;
                }
                self.guard_value((cond, yes == 0, no == 0), &HashMap::new(), 0, control)?
            };
            return self.push(Expr::Eq(test, other), Domain::Bool(None));
        }
        None
    }

    pub(super) fn read(commands: &'a [&'a SExpr], control: &CheckControl) -> Option<Self> {
        let mut graph = Self::default();
        let modes = fixed_modes(commands, control)?;
        let env = Environment::default();
        let locals = HashMap::new();
        for command in commands {
            control.poll().ok()?;
            let (op, args) = items(command).ok()?.split_first()?;
            let (n, sort, body) = match (atom(op)?, args) {
                ("declare-const", [n, s]) => (n, s, None),
                ("declare-fun", [n, p, s]) if items(p).ok()?.is_empty() => (n, s, None),
                ("define-fun", [n, p, s, b]) if items(p).ok()?.is_empty() => (n, s, Some(b)),
                ("define-fun", [n, p, s, b]) if env.read_sort(s).ok()? == Sort::Bool => {
                    let [arg] = items(p).ok()? else { return None };
                    let [param, ty] = items(arg).ok()? else {
                        return None;
                    };
                    let Sort::Float(f) = env.read_sort(ty).ok()? else {
                        return None;
                    };
                    let name = symbol(n).ok()?;
                    if !supported(f)
                        || rounding(name).is_some()
                        || name.starts_with("fp.")
                        || matches!(
                            name,
                            "=" | "and"
                                | "or"
                                | "not"
                                | "ite"
                                | "let"
                                | "true"
                                | "false"
                                | "fp"
                                | "select"
                                | "concat"
                        )
                        || graph.names.contains_key(name)
                        || graph.arrays.contains_key(name)
                        || graph
                            .predicates
                            .insert(name, (symbol(param).ok()?, f, b))
                            .is_some()
                    {
                        return None;
                    }
                    continue;
                }
                ("assert", [b]) => {
                    let i = graph
                        .word_guard(b, control)
                        .or_else(|| graph.term(b, &locals, 0, control))?;
                    if !matches!(graph.domains[i], Domain::Bool(_)) {
                        return None;
                    }
                    graph.roots.push(i);
                    continue;
                }
                _ => return None,
            };
            let name = symbol(n).ok()?;
            if rounding(name).is_some()
                || graph.arrays.contains_key(name)
                || graph.predicates.contains_key(name)
            {
                return None;
            }
            let sort = env.read_sort(sort).ok()?;
            let id = if let Some(b) = body {
                let i = graph.term(b, &locals, 0, control)?;
                let actual = match graph.domains[i] {
                    Domain::Bool(_) => Sort::Bool,
                    Domain::Bits(width, _) => Sort::Bits(width),
                    Domain::Number(f, _) => Sort::Float(f),
                    Domain::Mode(_) => Sort::Rounding,
                };
                if actual != sort {
                    return None;
                }
                i
            } else {
                match sort {
                    Sort::Array(index, width) if !graph.names.contains_key(name) => {
                        graph.arrays.insert(name, (index, width));
                        continue;
                    }
                    Sort::Bool => graph.push(Expr::Input, Domain::Bool(None))?,
                    Sort::Bits(width @ (32 | 64)) => {
                        graph.push(Expr::Input, Domain::Bits(width, None))?
                    }
                    Sort::Rounding => {
                        graph.push(Expr::Input, Domain::Mode(modes.get(name).copied()))?
                    }
                    Sort::Float(f) if supported(f) => {
                        let id = graph.push(Expr::Input, Domain::Number(f, None))?;
                        graph.inputs.push(id);
                        id
                    }
                    _ => return None,
                }
            };
            if graph.names.insert(name, id).is_some() {
                return None;
            }
        }
        Some(graph)
    }
}

// Only unconditional assertions can bind a declared rounding mode.
// A declaration shadowing a built-in mode name disqualifies this graph.
fn fixed_modes<'a>(commands: &[&'a SExpr], control: &CheckControl) -> Option<HashMap<&'a str, u8>> {
    let mut modes = HashMap::new();
    for command in commands {
        control.poll().ok()?;
        let [head, assertion] = items(command).ok()? else {
            continue;
        };
        if atom(head) != Some("assert") {
            continue;
        }
        let Ok([eq, x, y]) = items(assertion) else {
            continue;
        };
        if atom(eq) != Some("=") {
            continue;
        }
        for (var, literal) in [(x, y), (y, x)] {
            if let (Some(name), Some(mode)) = (atom(var), atom(literal).and_then(rounding)) {
                modes.insert(name, mode as u8);
            }
        }
    }
    Some(modes)
}

fn constant_bits(expr: &SExpr, control: &CheckControl) -> Option<(u32, Integer)> {
    match &expr.kind {
        SExprKind::Atom(t) if matches!(t.kind, TokenKind::Binary | TokenKind::Hexadecimal) => {}
        SExprKind::List(xs) if matches!(xs.as_slice(),[under,_,_] if reserved(under,"_")) => {}
        _ => return None,
    }
    let Value::Bits(width, bits) = Environment::default()
        .eval(expr, &HashMap::new(), control)
        .ok()?
    else {
        return None;
    };
    Some((width, bits))
}

// Comparing a conditional of two bit-vector literals with a third literal
// gives a two-entry truth table over the original Boolean guard.
fn bit_test<'a>(args: &'a [SExpr], control: &CheckControl) -> Option<(&'a SExpr, bool, bool)> {
    let [x, y] = args else { return None };
    for (constant, branch) in [(x, y), (y, x)] {
        let Ok([op, cond, t, f]) = items(branch) else {
            continue;
        };
        if atom(op) != Some("ite") {
            continue;
        }
        let (w, k) = constant_bits(constant, control)?;
        let (wt, a) = constant_bits(t, control)?;
        let (wf, b) = constant_bits(f, control)?;
        if wt == w && wf == w {
            return Some((cond, k == a, k == b));
        }
    }
    None
}

fn real_literal(expr: &SExpr, control: &CheckControl) -> Option<rug::Rational> {
    let number = |x: &SExpr| matches!(&x.kind,SExprKind::Atom(t) if matches!(t.kind,TokenKind::Numeral | TokenKind::Decimal));
    if !(number(expr)
        || matches!(items(expr),Ok([op,x,y]) if atom(op)==Some("/") && number(x) && number(y)))
    {
        return None;
    }
    let Value::Real(value) = Environment::default()
        .eval(expr, &HashMap::new(), control)
        .ok()?
    else {
        return None;
    };
    Some(value)
}

fn supported(format: Format) -> bool {
    matches!((format.exponent, format.precision), (8, 24) | (11, 53))
}
