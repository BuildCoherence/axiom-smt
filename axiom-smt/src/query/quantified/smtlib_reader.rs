//! A test-only reader of small quantified SMT-LIB scripts into a captured query.
//!
//! It reads the commands quantified fixtures use (`set-info`, `set-logic`,
//! `declare-sort` of arity 0, `declare-fun`, `assert`, `check-sat`, `exit`)
//! and translates each asserted formula through [`QuantifiedFixtureBuilder`],
//! the authenticated capture path, so a test's originals are exactly the
//! file's bytes. Quantifiers and `let` may appear anywhere (a `let` binding is
//! translated where it is used, its names resolved where it was bound);
//! `:pattern` groups of a root quantifier become trigger groups of its block,
//! and other annotations are dropped. Anything else (definitions, sorts of
//! nonzero arity, theories) is refused with a message, never guessed.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use super::{FixtureNode, QuantifiedFixtureBuilder};
use crate::check_control::CheckControl;
use crate::query::{CheckLimits, QuerySnapshot};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, TokenKind};
use crate::session::Session;
use crate::term::quantified::{OriginalKind, OriginalRootId};
use crate::term::{Declaration, Operator, Sort};

type Result<T> = std::result::Result<T, String>;

/// A read script: its session (the assertions sit in one assertion slot each,
/// in order, inside an opened scope when the script was read `scoped`), the
/// captured query, each assertion's root identity, and the declared names.
pub(crate) struct ReadQuery {
    pub(crate) session: Session,
    pub(crate) snapshot: QuerySnapshot,
    pub(crate) roots: Vec<OriginalRootId>,
    pub(crate) sorts: BTreeMap<String, Sort>,
    pub(crate) declarations: BTreeMap<String, Declaration>,
    pub(crate) status: Option<String>,
}

fn list(form: &SExpr) -> Result<&[SExpr]> {
    match &form.kind {
        SExprKind::List(items) if !items.is_empty() => Ok(items),
        _ => Err("expected a non-empty list".to_owned()),
    }
}

fn atom(form: &SExpr) -> Result<&str> {
    match &form.kind {
        SExprKind::Atom(token) if token.kind != TokenKind::String => Ok(&token.text),
        _ => Err("expected a symbol".to_owned()),
    }
}

fn forms(source: &str) -> Result<Vec<SExpr>> {
    let mut reader = SExprReader::new("quantified-script");
    reader
        .feed(source.as_bytes())
        .map_err(|error| format!("{error:?}"))?;
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().map_err(|error| format!("{error:?}"))? {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return Ok(forms),
            ReadOutcome::NeedMore => return Err("unfinished input".to_owned()),
        }
    }
}

/// Read `source` into a captured query.
pub(crate) fn read(source: &str, scoped: bool) -> Result<ReadQuery> {
    let mut session = Session::new();
    let mut sorts = BTreeMap::new();
    sorts.insert("Bool".to_owned(), session.bool_sort());
    let mut declarations = BTreeMap::new();
    let mut asserted = Vec::new();
    let mut status = None;
    for form in forms(source)? {
        let fields = list(&form)?;
        match atom(&fields[0])? {
            "set-info" => {
                if fields.len() == 3 && atom(&fields[1])? == ":status" {
                    status = Some(atom(&fields[2])?.to_owned());
                }
            }
            "set-logic" | "check-sat" | "exit" => {}
            "declare-sort" => {
                if fields.len() != 3 || atom(&fields[2])? != "0" {
                    return Err("only sorts of arity 0 are read".to_owned());
                }
                let name = atom(&fields[1])?;
                let sort = session
                    .declare_sort(name)
                    .map_err(|error| format!("{error:?}"))?;
                sorts.insert(name.to_owned(), sort);
            }
            "declare-fun" | "declare-const" => {
                let name = atom(&fields[1])?;
                let (arguments, result) = if atom(&fields[0])? == "declare-fun" {
                    let arguments = match &fields[2].kind {
                        SExprKind::List(items) => items
                            .iter()
                            .map(|a| sort_of(&sorts, a))
                            .collect::<Result<Vec<_>>>()?,
                        SExprKind::Atom(_) => return Err("malformed declare-fun".to_owned()),
                    };
                    (arguments, sort_of(&sorts, &fields[3])?)
                } else {
                    (Vec::new(), sort_of(&sorts, &fields[2])?)
                };
                let declaration = session
                    .declare(name, &arguments, result)
                    .map_err(|error| format!("{error:?}"))?;
                declarations.insert(name.to_owned(), declaration);
            }
            "assert" if fields.len() == 2 => asserted.push(fields[1].clone()),
            other => return Err(format!("unread command {other}")),
        }
    }
    if scoped {
        session.push(1).map_err(|error| format!("{error:?}"))?;
    }
    let yes = session
        .bool_const(true)
        .map_err(|error| format!("{error:?}"))?;
    for _ in &asserted {
        session
            .assert(yes, None)
            .map_err(|error| format!("{error:?}"))?;
    }
    let seed = session
        .prepare_query(&[], CheckLimits::default())
        .map_err(|error| format!("{error:?}"))?;
    let mut builder = QuantifiedFixtureBuilder::new(&seed).map_err(|error| format!("{error:?}"))?;
    let mut translator = Translator {
        builder: &mut builder,
        seed: &seed,
        sorts: &sorts,
        declarations: &declarations,
        environment: Vec::new(),
        lets: HashMap::new(),
        next_let: 0,
    };
    for (slot, formula) in asserted.iter().enumerate() {
        let root = translator.root(slot, formula)?;
        translator
            .builder
            .assertion(seed.assertions()[slot].id, root)
            .map_err(|error| format!("{error:?}"))?;
    }
    let control = CheckControl::new(&CheckLimits::default());
    let snapshot = builder
        .finish(&control)
        .map_err(|error| format!("{error:?}"))?;
    let view = snapshot
        .original_view()
        .map_err(|error| format!("{error:?}"))?;
    let roots = (0..asserted.len())
        .map(|slot| {
            view.assertion(seed.assertions()[slot].id)
                .and_then(|assertion| assertion.source)
                .ok_or_else(|| "an assertion without a root".to_owned())
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(ReadQuery {
        session,
        snapshot,
        roots,
        sorts,
        declarations,
        status,
    })
}

fn sort_of(sorts: &BTreeMap<String, Sort>, form: &SExpr) -> Result<Sort> {
    let name = atom(form)?;
    sorts
        .get(name)
        .copied()
        .ok_or_else(|| format!("unknown sort {name}"))
}

/// A name in scope: a bound variable at its level (the number of variables
/// outside it), or a `let` binding with the scope it was read in.
enum Entry {
    Variable {
        name: String,
        level: usize,
    },
    Let {
        name: String,
        form: SExpr,
        scope: Scope,
        id: usize,
    },
}

/// The names in scope, innermost first.
#[derive(Clone, Default)]
struct Scope(Option<Rc<(Entry, Scope)>>);

impl Scope {
    fn with(&self, entry: Entry) -> Self {
        Self(Some(Rc::new((entry, self.clone()))))
    }

    fn find(&self, wanted: &str) -> Option<&Entry> {
        let mut scope = self;
        while let Some(link) = &scope.0 {
            let (Entry::Variable { name, .. } | Entry::Let { name, .. }) = &link.0;
            if name == wanted {
                return Some(&link.0);
            }
            scope = &link.1;
        }
        None
    }
}

/// Translates asserted formulas into the builder's syntax. A failed
/// translation leaves it unusable; the read is abandoned.
struct Translator<'r, 's> {
    builder: &'r mut QuantifiedFixtureBuilder<'s>,
    seed: &'r QuerySnapshot,
    sorts: &'r BTreeMap<String, Sort>,
    declarations: &'r BTreeMap<String, Declaration>,
    /// The sorts of the variables in scope, outermost first.
    environment: Vec<Sort>,
    /// Each `let` binding's translation, by binding and variable depth.
    lets: HashMap<(usize, usize), (FixtureNode, Sort)>,
    next_let: usize,
}

impl Translator<'_, '_> {
    /// The formula of assertion `slot`; the `:pattern` groups of a root
    /// quantifier become trigger groups of its block.
    fn root(&mut self, slot: usize, formula: &SExpr) -> Result<FixtureNode> {
        let (formula, _) = annotated(formula)?;
        if let SExprKind::List(fields) = &formula.kind {
            if fields.len() == 3 && matches!(atom(&fields[0])?, "forall" | "exists") {
                let (body, groups) = annotated(&fields[2])?;
                let (scope, own) = self.binders(&fields[1], &Scope::default())?;
                let body = self.formula(body, &scope);
                let groups = groups
                    .iter()
                    .map(|group| {
                        group
                            .iter()
                            .map(|term| self.term(term, &scope).map(|(node, _)| node))
                            .collect::<Result<Vec<_>>>()
                    })
                    .collect::<Result<Vec<_>>>();
                let (body, groups) = (body?, groups?);
                for terms in groups {
                    let root = u32::try_from(slot).map_err(|e| e.to_string())?;
                    self.builder.pattern(root, &[], &terms);
                }
                return self.quantifier(&fields[0], &own, body);
            }
        }
        self.formula(formula, &Scope::default())
    }

    fn formula(&mut self, form: &SExpr, scope: &Scope) -> Result<FixtureNode> {
        let (node, sort) = self.term(form, scope)?;
        if sort != self.seed.bool_sort() {
            return Err("a formula of another sort".to_owned());
        }
        Ok(node)
    }

    /// Push the variables of a binder list; returns the scope with them and
    /// their sorts.
    fn binders(&mut self, form: &SExpr, scope: &Scope) -> Result<(Scope, Vec<Sort>)> {
        let mut scope = scope.clone();
        let mut own = Vec::new();
        for binder in list(form)? {
            let binder = list(binder)?;
            if binder.len() != 2 {
                return Err("malformed binder".to_owned());
            }
            let sort = sort_of(self.sorts, &binder[1])?;
            scope = scope.with(Entry::Variable {
                name: atom(&binder[0])?.to_owned(),
                level: self.environment.len(),
            });
            self.environment.push(sort);
            own.push(sort);
        }
        Ok((scope, own))
    }

    /// The quantifier over `own`, the innermost variables of the environment,
    /// which are popped.
    fn quantifier(&mut self, head: &SExpr, own: &[Sort], body: FixtureNode) -> Result<FixtureNode> {
        let kind = if atom(head)? == "forall" {
            OriginalKind::Forall
        } else {
            OriginalKind::Exists
        };
        let outer = self.environment.len().saturating_sub(own.len());
        let outer_sorts = self.environment[..outer].to_vec();
        let node = self
            .builder
            .quantifier(&outer_sorts, kind, own, body)
            .map_err(|error| format!("{error:?}"));
        self.environment.truncate(outer);
        node
    }

    /// A term and its sort.
    fn term(&mut self, form: &SExpr, scope: &Scope) -> Result<(FixtureNode, Sort)> {
        let bool_sort = self.seed.bool_sort();
        let (name, arguments) = match &form.kind {
            SExprKind::Atom(_) => (atom(form)?, &[][..]),
            SExprKind::List(fields) => (atom(&fields[0])?, &fields[1..]),
        };
        if matches!(form.kind, SExprKind::Atom(_)) {
            match scope.find(name) {
                Some(Entry::Variable { level, .. }) => {
                    let index = self.environment.len() - 1 - level;
                    let node = self
                        .builder
                        .bound(
                            &self.environment,
                            u32::try_from(index).map_err(|e| e.to_string())?,
                        )
                        .map_err(|error| format!("{error:?}"))?;
                    return Ok((node, self.environment[*level]));
                }
                Some(Entry::Let {
                    form, scope, id, ..
                }) => {
                    let key = (*id, self.environment.len());
                    if let Some(&translated) = self.lets.get(&key) {
                        return Ok(translated);
                    }
                    let (form, scope) = (form.clone(), scope.clone());
                    let translated = self.term(&form, &scope)?;
                    self.lets.insert(key, translated);
                    return Ok(translated);
                }
                None => {}
            }
            if matches!(name, "true" | "false") {
                let node = self
                    .builder
                    .ground(Operator::BoolConst(name == "true"), bool_sort, &[])
                    .map_err(|error| format!("{error:?}"))?;
                return Ok((node, bool_sort));
            }
        }
        match name {
            "forall" | "exists" => {
                let (body, _) = annotated(&arguments[1])?;
                let (inner, own) = self.binders(&arguments[0], scope)?;
                let body = self.formula(body, &inner)?;
                let head = match &form.kind {
                    SExprKind::List(fields) => &fields[0],
                    SExprKind::Atom(_) => form,
                };
                return Ok((self.quantifier(head, &own, body)?, bool_sort));
            }
            "let" => {
                let mut inner = scope.clone();
                for binding in list(&arguments[0])? {
                    let binding = list(binding)?;
                    if binding.len() != 2 {
                        return Err("malformed let binding".to_owned());
                    }
                    inner = inner.with(Entry::Let {
                        name: atom(&binding[0])?.to_owned(),
                        form: binding[1].clone(),
                        scope: scope.clone(),
                        id: self.next_let,
                    });
                    self.next_let += 1;
                }
                return self.term(&arguments[1], &inner);
            }
            "!" => return self.term(&arguments[0], scope),
            _ => {}
        }
        let arguments = arguments
            .iter()
            .map(|argument| self.term(argument, scope))
            .collect::<Result<Vec<_>>>()?;
        let (operator, sort) = match name {
            "not" => (Operator::Not, bool_sort),
            "and" => (Operator::And, bool_sort),
            "or" => (Operator::Or, bool_sort),
            "=>" => (Operator::Implies, bool_sort),
            "xor" => (Operator::Xor, bool_sort),
            "=" => (Operator::Equal, bool_sort),
            "distinct" => (Operator::Distinct, bool_sort),
            "ite" if arguments.len() == 3 => (Operator::Ite, arguments[1].1),
            other => {
                let declaration = *self
                    .declarations
                    .get(other)
                    .ok_or_else(|| format!("unknown symbol {other}"))?;
                let result = self
                    .seed
                    .declaration(declaration)
                    .ok_or("missing declaration")?
                    .result;
                (Operator::Apply(declaration), result)
            }
        };
        let arguments: Vec<FixtureNode> = arguments.iter().map(|(node, _)| *node).collect();
        let node = self
            .builder
            .ground(operator, sort, &arguments)
            .map_err(|error| format!("{error:?}"))?;
        Ok((node, sort))
    }
}

/// The body of a possibly annotated formula, and its `:pattern` groups.
fn annotated(form: &SExpr) -> Result<(&SExpr, Vec<Vec<SExpr>>)> {
    if let SExprKind::List(fields) = &form.kind {
        if atom(&fields[0]).ok() == Some("!") {
            let mut groups = Vec::new();
            for pair in fields[2..].chunks(2) {
                if pair.len() == 2 && atom(&pair[0])? == ":pattern" {
                    groups.push(list(&pair[1])?.to_vec());
                }
            }
            return Ok((&fields[1], groups));
        }
    }
    Ok((form, Vec::new()))
}
