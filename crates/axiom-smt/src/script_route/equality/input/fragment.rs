use super::*;

mod forced;

#[derive(Clone, Copy)]
pub(in crate::script_route::equality) enum Family {
    Word,
    Float,
    FloatApplications,
}

#[derive(Clone, Copy, Default)]
struct Features {
    theory: bool,
    quantified: bool,
    applied: bool,
}

impl Features {
    fn include(&mut self, other: Self) {
        self.theory |= other.theory;
        self.quantified |= other.quantified;
        self.applied |= other.applied;
    }
}

impl Family {
    fn admits(self, sort: &Sort) -> bool {
        // The FP constructor takes bit-vector sign, exponent and fraction fields.
        matches!(sort, Sort::Bool | Sort::BitVec(_))
            || !matches!(self, Self::Word) && matches!(sort, Sort::Float(..) | Sort::RoundingMode)
    }

    // Both equality readers checked the same topological order, including
    // expanded definitions. An unsupported application or sort excludes
    // the whole enclosing assertion, even in a negative position.
    fn classify(self, source: &Snapshot, control: &CheckControl) -> Result<Vec<Option<Features>>> {
        let mut terms: Vec<Option<Features>> = Vec::new();
        for term in &source.terms {
            poll(control)?;
            let mut features = Features {
                theory: match self {
                    Self::Word => matches!(term.sort, Sort::BitVec(_)),
                    Self::Float | Self::FloatApplications => matches!(term.sort, Sort::Float(..)),
                },
                ..Features::default()
            };
            let mut eligible = self.admits(&term.sort);
            match &term.operator {
                Operator::Declared(_) if !term.arguments.is_empty() => {
                    eligible = matches!(self, Self::FloatApplications)
                        && matches!(term.sort, Sort::Float(..))
                        && matches!(term.arguments.as_slice(), [arg] if source.terms[*arg].sort == term.sort);
                    features.applied = true;
                }
                Operator::Tester(_) => eligible = false,
                Operator::Quantifier(_, binders) => {
                    features.quantified = true;
                    for (_, sort) in binders {
                        poll(control)?;
                        eligible &= self.admits(sort);
                    }
                }
                _ => {}
            }
            for &id in &term.arguments {
                poll(control)?;
                let Some(child) = terms[id] else {
                    eligible = false;
                    break;
                };
                features.include(child);
            }
            terms.push(eligible.then_some(features));
        }
        Ok(terms)
    }

    /// Walk dependencies backwards in declaration order. Count bound names and
    /// quoted spellings too. Extra dependencies can prevent replay, but cannot
    /// change which declaration binds a use.
    pub(in crate::script_route::equality) fn commands<'a>(
        self,
        source: &Snapshot,
        levels: &'a [Vec<SExpr>],
        control: &CheckControl,
    ) -> Result<Option<(Vec<&'a SExpr>, bool)>> {
        let terms = self.classify(source, control)?;
        // Removing unused definitions during preparation preserves assertion
        // order but can change command offsets.
        let mut assertions = source.assertions.iter().rev();
        let mut needed = HashSet::new();
        let mut commands = Vec::new();
        let mut features = Features::default();
        for command in levels.iter().flatten().rev() {
            poll(control)?;
            let [head, args @ ..] = items(command)? else {
                return Ok(None);
            };
            match (keyword(head), args) {
                (Some("assert"), [_]) => {
                    let Some(assertion) = assertions.next() else {
                        return Ok(None);
                    };
                    let Some(root) = terms[assertion.root] else {
                        if assertion
                            .name
                            .as_ref()
                            .is_some_and(|name| needed.contains(name.as_str()))
                        {
                            return Ok(None);
                        }
                        continue;
                    };
                    features.include(root);
                }
                (
                    Some(
                        "declare-const" | "declare-fun" | "define-fun" | "declare-sort"
                        | "define-sort",
                    ),
                    [name, ..],
                ) => {
                    let name = identifier(name)?;
                    if !needed.contains(name) {
                        continue;
                    }
                    if operations::floating(name) || operations::word_operator(name) {
                        return Ok(None);
                    }
                }
                (Some("declare-datatype"), [name, body]) => {
                    if needed.contains(identifier(name)?) || datatype_used(body, &needed, control)?
                    {
                        return Ok(None);
                    }
                    continue;
                }
                (Some("declare-datatypes"), [names, bodies]) => {
                    for declaration in items(names)? {
                        poll(control)?;
                        let [name, _] = items(declaration)? else {
                            return Ok(None);
                        };
                        if needed.contains(identifier(name)?) {
                            return Ok(None);
                        }
                    }
                    for body in items(bodies)? {
                        if datatype_used(body, &needed, control)? {
                            return Ok(None);
                        }
                    }
                    continue;
                }
                _ => return Ok(None),
            }
            let mut pending = vec![command];
            while let Some(node) = pending.pop() {
                poll(control)?;
                match &node.kind {
                    SExprKind::List(fields) => pending.extend(fields),
                    SExprKind::Atom(token) => {
                        if matches!(self, Self::Word) && token.kind == TokenKind::QuotedSymbol {
                            return Ok(None);
                        }
                        needed.insert(token.text.as_str());
                    }
                }
            }
            commands.push(command);
        }
        if !features.theory
            || assertions.next().is_some()
            || matches!(self, Self::FloatApplications) && !features.applied
        {
            return Ok(None);
        }
        commands.reverse();
        Ok(Some((commands, features.quantified)))
    }
}

fn datatype_used(body: &SExpr, needed: &HashSet<&str>, control: &CheckControl) -> Result<bool> {
    for constructor in items(body)? {
        poll(control)?;
        let [name, selectors @ ..] = items(constructor)? else {
            return Ok(true);
        };
        if needed.contains(identifier(name)?) {
            return Ok(true);
        }
        for selector in selectors {
            poll(control)?;
            let [name, _] = items(selector)? else {
                return Ok(true);
            };
            if needed.contains(identifier(name)?) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}
