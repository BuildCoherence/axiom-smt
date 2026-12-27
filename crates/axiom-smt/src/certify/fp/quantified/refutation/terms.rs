use super::super::super::Function;
use super::*;

// Leave room for special values even when the input contains many compound terms.
const MAX_TERMS: usize = 12;

struct Collector<'a> {
    env: Environment,
    control: &'a CheckControl,
    terms: HashMap<Sort, Vec<SExpr>>,
    seen: HashSet<String>,
}

pub(in crate::certify::fp::quantified) fn collect(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<HashMap<Sort, Vec<SExpr>>, String> {
    let mut collector = Collector {
        env: Environment::default(),
        control,
        terms: HashMap::new(),
        seen: HashSet::new(),
    };
    for command in commands {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = items(command)?;
        match (xs.first().and_then(atom), xs.len()) {
            (Some("define-sort"), 4) if items(&xs[2])?.is_empty() => {
                let sort = collector.env.read_sort(&xs[3])?;
                collector.env.aliases.insert(symbol(&xs[1])?.into(), sort);
            }
            (Some("declare-const"), 3) | (Some("declare-fun"), 4) => {
                if xs.len() == 4 && !items(&xs[2])?.is_empty() {
                    return Err("FP instance terms require scalar declarations".into());
                }
                let sort = collector.env.read_sort(xs.last().unwrap())?;
                if let Ok(values) = literal_choices(sort) {
                    collector
                        .env
                        .values
                        .insert(symbol(&xs[1])?.into(), values[0].clone());
                    if matches!(sort, Sort::Float(_)) {
                        collector.terms.entry(sort).or_default();
                    }
                }
            }
            (Some("define-fun"), 5) => {
                let parameters = items(&xs[2])?
                    .iter()
                    .map(|parameter| {
                        let pair = items(parameter)?;
                        if pair.len() != 2 {
                            return Err("invalid FP instance parameter".into());
                        }
                        Ok((
                            symbol(&pair[0])?.to_owned(),
                            collector.env.read_sort(&pair[1])?,
                        ))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                collector.env.functions.insert(
                    symbol(&xs[1])?.into(),
                    Function {
                        parameters,
                        result: collector.env.read_sort(&xs[3])?,
                        body: copy(&xs[4], control)?,
                    },
                );
            }
            (Some("assert"), 2) => {
                collector.term(&xs[1], &HashMap::new(), 0)?;
            }
            _ => {}
        }
    }
    Ok(collector.terms)
}

impl Collector<'_> {
    fn function(&self, name: &str) -> Result<Option<Function>, String> {
        let Some(function) = self.env.functions.get(name) else {
            return Ok(None);
        };
        let parameters = function
            .parameters
            .iter()
            .map(|(name, sort)| {
                self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                Ok((name.clone(), *sort))
            })
            .collect::<Result<Vec<_>, String>>()?;
        Ok(Some(Function {
            parameters,
            result: function.result,
            body: copy(&function.body, self.control)?,
        }))
    }

    fn record(&mut self, expr: &SExpr) -> Result<(), String> {
        let Ok(value) = self.env.eval(expr, &HashMap::new(), self.control) else {
            self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            return Ok(());
        };
        let sort = value.sort();
        if !matches!(sort, Sort::Float(_) | Sort::Bits(_) | Sort::Rounding)
            || self.terms.get(&sort).is_some_and(|v| v.len() >= MAX_TERMS)
            || atom(expr).is_some()
        {
            return Ok(());
        }
        let mut key = String::new();
        let mut pending = vec![Some(expr)];
        while let Some(next) = pending.pop() {
            self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            match next.map(|e| &e.kind) {
                None => key.push(')'),
                Some(SExprKind::Atom(token)) => {
                    key.push_str(&format!("{:?}:{};", token.kind, token.text))
                }
                Some(SExprKind::List(xs)) => {
                    key.push('(');
                    pending.push(None);
                    pending.extend(xs.iter().rev().map(Some));
                }
            }
        }
        if self.seen.insert(key) {
            self.terms
                .entry(sort)
                .or_default()
                .push(copy(expr, self.control)?);
        }
        Ok(())
    }

    fn term(
        &mut self,
        expr: &SExpr,
        locals: &HashMap<String, Option<Rc<SExpr>>>,
        depth: usize,
    ) -> Result<Option<SExpr>, String> {
        self.control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        if depth > MAX_DEPTH {
            return Err("FP instance term depth".into());
        }
        if let Some(name) = atom(expr) {
            if let Some(value) = locals.get(name) {
                return value
                    .as_ref()
                    .map(|value| copy(value, self.control))
                    .transpose();
            }
            if let Some(function) = self.function(name)? {
                if function.parameters.is_empty() {
                    return self.term(&function.body, &HashMap::new(), depth + 1);
                }
            }
            return copy(expr, self.control).map(Some);
        }
        let SExprKind::List(xs) = &expr.kind else {
            return copy(expr, self.control).map(Some);
        };
        let Some(head) = xs.first() else {
            return Err("empty FP instance term".into());
        };
        if (reserved(head, "exists") || reserved(head, "forall")) && xs.len() == 3 {
            let mut inner = locals.clone();
            for binder in items(&xs[1])? {
                let pair = items(binder)?;
                if pair.len() != 2 {
                    return Err("invalid FP instance binder".into());
                }
                inner.insert(symbol(&pair[0])?.into(), None);
            }
            self.term(&xs[2], &inner, depth + 1)?;
            return Ok(None);
        }
        if reserved(head, "let") && xs.len() == 3 {
            let mut inner = locals.clone();
            for binding in items(&xs[1])? {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("invalid FP instance let".into());
                }
                inner.insert(
                    symbol(&pair[0])?.into(),
                    self.term(&pair[1], locals, depth + 1)?.map(Rc::new),
                );
            }
            return self.term(&xs[2], &inner, depth + 1);
        }
        if reserved(head, "!") && xs.len() >= 2 {
            return self.term(&xs[1], locals, depth + 1);
        }
        if atom(head).is_some_and(|name| locals.contains_key(name)) {
            return Ok(None);
        }
        if reserved(head, "_") {
            self.record(expr)?;
            return copy(expr, self.control).map(Some);
        }
        let args = xs[1..]
            .iter()
            .map(|arg| self.term(arg, locals, depth + 1))
            .collect::<Result<Vec<_>, String>>()?;
        if let Some(function) = atom(head)
            .map(|name| self.function(name))
            .transpose()?
            .flatten()
        {
            if args.len() != function.parameters.len() {
                return Err("FP instance function arity".into());
            }
            let inner = function
                .parameters
                .iter()
                .zip(args)
                .map(|((name, _), arg)| (name.clone(), arg.map(Rc::new)))
                .collect();
            return self.term(&function.body, &inner, depth + 1);
        }
        let Some(args) = args.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        let mut children = vec![copy(head, self.control)?];
        children.extend(args);
        let result = list(expr, children);
        self.record(&result)?;
        Ok(Some(result))
    }
}
