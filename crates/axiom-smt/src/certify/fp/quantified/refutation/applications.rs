use super::*;

#[derive(Default)]
pub(super) struct Applications {
    pub(super) functions: HashMap<String, Sort>,
    pub(super) witnesses: HashMap<String, Sort>,
    arguments: Vec<(Sort, SExpr)>,
    values: HashMap<(String, String), SExpr>,
}

impl Builder<'_> {
    pub(super) fn declare_application(&mut self, xs: &[SExpr]) -> Result<(), String> {
        let [domain] = items(&xs[2])? else {
            return Err("expected unary FP function".into());
        };
        let sort = self.env.read_sort(domain)?;
        if !matches!(sort, Sort::Float(_)) || self.env.read_sort(&xs[3])? != sort {
            return Err("expected FP endofunction".into());
        }
        self.applications
            .functions
            .insert(symbol(&xs[1])?.into(), sort);
        Ok(())
    }

    // After lexical substitution, share only identical calls on fresh witnesses.
    // A source model assigns each result its function value. Omitting congruence
    // between different witnesses can lose a refutation but cannot create one.
    pub(super) fn application(
        &mut self,
        expr: &SExpr,
        name: &str,
        args: &[SExpr],
    ) -> Result<SExpr, String> {
        let [arg] = args else {
            return Err("expected one FP argument".into());
        };
        let sort = self.applications.functions[name];
        let Some(witness) =
            atom(arg).filter(|w| self.applications.witnesses.get(*w) == Some(&sort))
        else {
            // A computed argument needs no sharing. A let binding still
            // substitutes this single result at every use of its variable.
            return self.fresh(expr, sort);
        };
        let key = (name.to_owned(), witness.to_owned());
        if let Some(result) = self.applications.values.get(&key) {
            return Ok(result.clone());
        }
        let result = self.fresh(expr, sort)?;
        self.applications.values.insert(key, result.clone());
        let arguments = &mut self.applications.arguments;
        if arguments.len() < MAX_INSTANCES
            && !arguments.iter().any(|(_, a)| atom(a) == Some(witness))
        {
            arguments.push((sort, arg.clone()));
        }
        Ok(result)
    }

    // Only standalone asserted universals are deferred. Instantiate once at
    // arguments used by the goal, without recursively generating more matches.
    pub(super) fn instantiate_applications(&mut self, axioms: &[&SExpr]) -> Result<(), String> {
        let arguments = self.applications.arguments.clone();
        for axiom in axioms {
            let xs = items(axiom)?;
            let binders = items(&xs[1])?;
            if !matches!(binders.len(), 1 | 2) || has_quantifier(&xs[2], self.control)? {
                continue;
            }
            let [first, domain] = items(&binders[0])? else {
                return Err("invalid FP binder".into());
            };
            let sort = self.env.read_sort(domain)?;
            let Sort::Float(format) = sort else { continue };
            let name = symbol(first)?;
            let mut samples = Vec::new();
            if binders.len() == 2 {
                let [second, domain] = items(&binders[1])? else {
                    return Err("invalid FP binder".into());
                };
                let other = symbol(second)?;
                if self.env.read_sort(domain)? != sort || name == other {
                    continue;
                }
                let one = (format.bias() as u128) << (format.precision - 1);
                for bits in [one, one | (1u128 << (format.width() - 1))] {
                    let value = parse(&Value::Float(format, bits).text())?.remove(0);
                    samples.push(HashMap::from([(other.to_owned(), Rc::new(value))]));
                }
            } else {
                samples.push(HashMap::new());
            }
            for (kind, argument) in &arguments {
                if *kind != sort {
                    continue;
                }
                for locals in &mut samples {
                    locals.insert(name.to_owned(), Rc::new(argument.clone()));
                    let body = self.term(&xs[2], locals, 0)?;
                    self.assert(axiom, body);
                }
            }
        }
        Ok(())
    }
}
