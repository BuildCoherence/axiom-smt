use super::reductions::{self, CheckedMeanings};
use super::{Form, Lit, Lowered, Sort};
use crate::check_control::CheckControl;
use crate::engine::hash::FxHashMap;
use crate::engine::nfa::NfaBudget;
use crate::engine::strings::binding;
use crate::engine::strings::original::{check_values, OriginalVerdict, ORIGINAL_WORK};
use crate::engine::strings::script::{Declined, MAX_EXPANDED_NODES, MAX_NESTING};
use crate::engine::strings::stab::Piece;
use crate::regular_language::CodePoint;
use std::rc::Rc;

// Each replayed word occupies at most four MiB of code-point storage.
const PIN_WORD_LENGTH: usize = 1 << 20;

pub(super) struct Context {
    meanings: CheckedMeanings,
    issuer: Rc<()>,
    extended: bool,
}

pub(in crate::engine::strings) struct CheckedClause {
    clause: Vec<Lit>,
    issuer: Rc<()>,
    folded: bool,
    #[cfg(test)]
    meaning: Option<Form>,
    #[cfg(test)]
    premises: Vec<usize>,
    #[cfg(test)]
    query_prefix: usize,
}

impl CheckedClause {
    pub(in crate::engine::strings) fn clause(&self) -> &[Lit] {
        &self.clause
    }

    pub(in crate::engine::strings) fn belongs_to(&self, issuer: &Rc<()>) -> bool {
        Rc::ptr_eq(&self.issuer, issuer)
    }

    pub(in crate::engine::strings) fn folded(&self) -> bool {
        self.folded
    }

    #[cfg(test)]
    pub(in crate::engine::strings) fn record(&self, id: crate::certify::AcceptedClauseId) {
        let Some(meaning) = &self.meaning else {
            return;
        };
        TRACE.with_borrow_mut(|trace| {
            trace.clauses.push(AdmittedClause {
                id: format!("{id:?}"),
                folded: self.folded,
                literals: self.clause.clone(),
                meaning: meaning.clone(),
                premises: self.premises.clone(),
                query_prefix: self.query_prefix,
            })
        });
    }
}

fn app(head: &str, args: impl IntoIterator<Item = Form>) -> Form {
    Form::List(
        std::iter::once(Form::Sym(head.into()))
            .chain(args)
            .collect(),
    )
}

fn tick(control: &CheckControl, fuel: &mut usize, depth: usize) -> Result<(), Declined> {
    control.poll().map_err(Declined::Stopped)?;
    *fuel = fuel.checked_sub(1).ok_or("pin replay work bound")?;
    if depth > MAX_NESTING {
        return Err("pin replay nesting bound".into());
    }
    Ok(())
}

pub(super) fn checked_closure(
    query: &Lowered,
    closure: &super::super::stab_cert::Checked,
    control: &CheckControl,
) -> Result<(), Declined> {
    if closure.rewrite().is_some() {
        return Err("rewritten folded closure".into());
    }
    binding::checked_rewrite(query, closure, control)
}

impl Context {
    pub(super) fn check(
        lowered: &Lowered,
        skeleton: &super::Skeleton,
        issuer: Rc<()>,
        control: &CheckControl,
    ) -> Result<Self, Declined> {
        lowered
            .originals
            .as_ref()
            .ok_or("missing parsed pin source")?
            .matches(lowered, control)?;
        let meanings =
            reductions::checked_meanings(lowered, skeleton, control).map_err(Declined::from)?;
        Ok(Self {
            meanings,
            issuer,
            extended: skeleton.extended,
        })
    }

    fn expand(
        &self,
        form: &Form,
        control: &CheckControl,
        fuel: &mut usize,
        depth: usize,
    ) -> Result<Form, Declined> {
        tick(control, fuel, depth)?;
        match form {
            Form::Sym(name) => match self.meanings.definition(name) {
                Some(definition) => self.expand(&definition.term, control, fuel, depth + 1),
                None => Ok(form.clone()),
            },
            Form::List(items) => {
                let mut expanded = Vec::with_capacity(items.len());
                if let Some(head) = items.first() {
                    expanded.push(head.clone());
                }
                for item in items.iter().skip(1) {
                    expanded.push(self.expand(item, control, fuel, depth + 1)?);
                }
                Ok(Form::List(expanded))
            }
            _ => Ok(form.clone()),
        }
    }

    fn check_fold(
        &self,
        form: &Form,
        basis: &[Lit],
        control: &CheckControl,
    ) -> Result<(), Declined> {
        #[cfg(test)]
        if !FOLDS_ENABLED.get() {
            return Err("fold closure checking disabled".into());
        }
        let (Some("="), Some([Form::Sym(name), Form::Str(word)])) = (form.head(), form.args())
        else {
            return Err("non-string fold equation".into());
        };
        let definition = self
            .meanings
            .definition(name)
            .ok_or("unknown fold definition")?;
        if definition.sort != Sort::String {
            return Err("integer fold in string query".into());
        }
        let mut fuel = MAX_EXPANDED_NODES;
        let term = self.expand(&definition.term, control, &mut fuel, 0)?;
        let mut bindings = Vec::new();
        let mut names = FxHashMap::default();
        for &literal in basis {
            tick(control, &mut fuel, 0)?;
            if literal.is_negated() {
                return Err("negative fold fixing premise".into());
            }
            let positive = self
                .meanings
                .positive(literal)
                .ok_or("unknown fold fixing premise")?;
            let (Some("="), Some([left, right])) = (positive.head(), positive.args()) else {
                return Err("non-equation fold fixing premise".into());
            };
            let (name, value) = match (left, right) {
                (Form::Sym(name), value) | (value, Form::Sym(name)) => (name, value),
                _ => return Err("non-variable fold fixing premise".into()),
            };
            if !self.meanings.declarations().iter().any(|d| d.name == *name) {
                return Err("undeclared fold fixing variable".into());
            }
            if names.insert(name.as_str(), ()).is_none() {
                bindings.push(Form::List(vec![Form::Sym(name.clone()), value.clone()]));
            }
        }
        // Parallel let bindings have no globals: every fixing value and every
        // free symbol of the checked definition must be closed by these premises.
        let proposition = Form::List(vec![
            Form::Reserved("let".into()),
            Form::List(bindings),
            app("=", [term, Form::Str(word.clone())]),
        ]);
        let evaluation = Lowered {
            declarations: Vec::new(),
            assertions: vec![proposition],
            originals: None,
            reglan: None,
        };
        match check_values(&evaluation, &[], control, ORIGINAL_WORK) {
            OriginalVerdict::True => Ok(()),
            OriginalVerdict::Stopped(reason) => Err(Declined::Stopped(reason)),
            OriginalVerdict::Vetoed(_) => Err("fold value did not independently evaluate".into()),
        }
    }

    fn check_regex(&self, regex: &Form, control: &CheckControl) -> Result<(), Declined> {
        let mut pending = vec![regex];
        let mut fuel = MAX_EXPANDED_NODES;
        while let Some(form) = pending.pop() {
            tick(control, &mut fuel, 0)?;
            match form {
                Form::Sym(name) if self.meanings.declarations().iter().any(|d| d.name == *name) => {
                    return Err("declared symbol in a pin membership regex".into());
                }
                Form::List(items) => pending.extend(items),
                _ => {}
            }
        }
        binding::regex(regex, control, 0).map(|_| ())
    }

    pub(super) fn bind<'a>(
        &'a self,
        query: &'a Lowered,
        queried: &[Lit],
        folded: &[Vec<Lit>],
        control: &CheckControl,
    ) -> Result<BoundQuery<'a>, Declined> {
        let expected: Vec<_> = self
            .meanings
            .declarations()
            .iter()
            .filter(|d| d.sort.sym_text() == Some("String"))
            .cloned()
            .collect();
        if expected != query.declarations || query.assertions.len() != queried.len() + folded.len()
        {
            return Err("pin query declarations or positions mismatch".into());
        }
        let mut basis = Vec::new();
        for (position, form) in query.assertions.iter().enumerate() {
            control.poll().map_err(Declined::Stopped)?;
            if form.head() == Some("and") {
                return Err("conjunction in a pin query position".into());
            }
            if let Ok((_, regex, _)) = binding::membership_input(form) {
                self.check_regex(regex, control)?;
            }
            if let Some(&literal) = queried.get(position) {
                if self.meanings.signed(literal).map_err(Declined::from)? != *form {
                    return Err("signed pin query meaning mismatch".into());
                }
                basis.push(vec![literal]);
            } else {
                let support = &folded[position - queried.len()];
                self.check_fold(form, support, control)?;
                basis.push(support.clone());
            }
        }
        Ok(BoundQuery {
            context: self,
            query,
            basis,
            queried: queried.len(),
        })
    }
}

pub(super) struct BoundQuery<'a> {
    context: &'a Context,
    query: &'a Lowered,
    basis: Vec<Vec<Lit>>,
    queried: usize,
}

#[derive(Clone)]
struct Pin {
    word: Vec<CodePoint>,
    equations: Vec<usize>,
}

enum Side {
    Variable(u32),
    Word(Vec<CodePoint>),
    Open,
}

fn side(
    pieces: &[Piece],
    pins: &FxHashMap<u32, Pin>,
    control: &CheckControl,
    fuel: &mut usize,
) -> Result<(Side, Vec<usize>), Declined> {
    let mut word = Vec::new();
    let mut variables = Vec::new();
    let mut equations = Vec::new();
    for piece in pieces {
        tick(control, fuel, 0)?;
        let points = match piece {
            Piece::Lit(word) => word.as_slice(),
            Piece::Var(variable) => match pins.get(variable) {
                Some(pin) => {
                    for &equation in &pin.equations {
                        tick(control, fuel, 0)?;
                        equations.push(equation);
                    }
                    pin.word.as_slice()
                }
                None => {
                    variables.push(*variable);
                    continue;
                }
            },
        };
        if points.len() > PIN_WORD_LENGTH.saturating_sub(word.len()) {
            return Err("pin replay word bound".into());
        }
        for point in points {
            tick(control, fuel, 0)?;
            word.push(*point);
        }
    }
    let result = match variables.as_slice() {
        [] => Side::Word(word),
        [variable] if word.is_empty() => Side::Variable(*variable),
        _ => Side::Open,
    };
    Ok((result, equations))
}

pub(super) fn candidate(query: &Lowered, budget: NfaBudget, control: &CheckControl) -> bool {
    matches!(pin_positions(query, budget, control), Ok(Some(_)))
}

fn pin_positions(
    query: &Lowered,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Option<Vec<usize>>, Declined> {
    #[cfg(test)]
    if !PINS_ENABLED.get() {
        return Ok(None);
    }
    let names: FxHashMap<_, _> = query
        .declarations
        .iter()
        .zip(0u32..)
        .map(|(d, i)| (d.name.as_str(), i))
        .collect();
    let mut equations = Vec::new();
    for (position, form) in query.assertions.iter().enumerate() {
        if let (Some("="), Some([left, right])) = (form.head(), form.args()) {
            equations.push((
                position,
                binding::pieces(left, &names)?,
                binding::pieces(right, &names)?,
            ));
        }
    }
    let mut pins = FxHashMap::default();
    let mut fuel = MAX_EXPANDED_NODES;
    loop {
        let mut added = false;
        for (position, left, right) in &equations {
            let (left, mut support) = side(left, &pins, control, &mut fuel)?;
            let (right, other) = side(right, &pins, control, &mut fuel)?;
            support.extend(other);
            let (variable, word) = match (left, right) {
                (Side::Variable(variable), Side::Word(word))
                | (Side::Word(word), Side::Variable(variable)) => (variable, word),
                _ => continue,
            };
            support.push(*position);
            support.sort_unstable();
            support.dedup();
            pins.insert(
                variable,
                Pin {
                    word,
                    equations: support,
                },
            );
            added = true;
        }
        if !added {
            break;
        }
    }
    for (position, form) in query.assertions.iter().enumerate() {
        tick(control, &mut fuel, 0)?;
        let Ok((name, regex, positive)) = binding::membership_input(form) else {
            continue;
        };
        let variable = names
            .get(name)
            .ok_or("undeclared pin membership variable")?;
        let Some(pin) = pins.get(variable) else {
            continue;
        };
        let expression = binding::regex(regex, control, 0)?;
        let holds = super::super::stab_validate::membership_independent(
            &expression,
            &pin.word,
            budget,
            control,
        )
        .map_err(|_| Declined::Outside("pin membership evaluation refused".into()))?;
        if holds != positive {
            let mut positions = pin.equations.clone();
            positions.push(position);
            positions.extend(
                query
                    .assertions
                    .iter()
                    .enumerate()
                    .filter(|(_, form)| form.head() == Some("="))
                    .map(|(i, _)| i),
            );
            return Ok(Some(positions));
        }
    }
    Ok(None)
}

impl BoundQuery<'_> {
    pub(super) fn folded_literals(
        &self,
        control: &Rc<CheckControl>,
    ) -> Result<Option<CheckedClause>, Declined> {
        if self.queried == self.basis.len() {
            return Ok(None);
        }
        let mut words = FxHashMap::default();
        let mut clash = false;
        for form in &self.query.assertions {
            control.poll().map_err(Declined::Stopped)?;
            if let (Some("="), Some([left, right])) = (form.head(), form.args()) {
                for (variable, value) in [(left, right), (right, left)] {
                    if let (Form::Sym(name), Form::Str(word)) = (variable, value) {
                        clash |= words.insert(name, word).is_some_and(|old| old != word);
                    }
                }
            }
        }
        if !clash {
            return Ok(None);
        }
        let projection = binding::conjunctive_subset(self.query, control)?;
        let problem =
            super::super::stab_reader::problem_of(&projection).map_err(Declined::Outside)?;
        binding::problem(&projection, &problem, control)?;
        let decision = super::super::driver::decide_problem(&problem, control)
            .map_err(|_| Declined::Outside("fold literal closure refused".into()))?;
        match decision {
            super::StringDecision::Unsat(super::StringUnsat::Stab { certificate, .. }) => {
                checked_closure(&projection, &certificate, control)?;
                self.clause(&(0..self.basis.len()).collect::<Vec<_>>(), control)
                    .map(Some)
            }
            _ => Ok(None),
        }
    }

    fn clause(
        &self,
        positions: &[usize],
        control: &CheckControl,
    ) -> Result<CheckedClause, Declined> {
        let mut clause = Vec::new();
        let mut folded = false;
        for &position in positions {
            control.poll().map_err(Declined::Stopped)?;
            let basis = self
                .basis
                .get(position)
                .ok_or("unbound closure premise position")?;
            folded |= position >= self.queried;
            clause.extend(basis.iter().map(|literal| !*literal));
        }
        clause.sort_unstable();
        clause.dedup();
        #[cfg(test)]
        let meaning = if TRACE_ENABLED.get() {
            let mut forms = Vec::new();
            let mut fuel = MAX_EXPANDED_NODES;
            for &literal in &clause {
                let raw = self
                    .context
                    .meanings
                    .positive(literal)
                    .ok_or("unknown clause atom")?;
                let form = self.context.expand(raw, control, &mut fuel, 0)?;
                forms.push(if literal.is_negated() {
                    app("not", [form])
                } else {
                    form
                });
            }
            Some(app("or", forms))
        } else {
            None
        };
        Ok(CheckedClause {
            clause,
            issuer: self.context.issuer.clone(),
            folded,
            #[cfg(test)]
            meaning,
            #[cfg(test)]
            premises: positions.to_vec(),
            #[cfg(test)]
            query_prefix: self.queried,
        })
    }

    pub(super) fn pin(
        &self,
        budget: NfaBudget,
        control: &CheckControl,
    ) -> Result<Option<CheckedClause>, Declined> {
        pin_positions(self.query, budget, control)?
            .map(|positions| self.clause(&positions, control))
            .transpose()
    }

    pub(super) fn closure(
        &self,
        closure: &super::super::stab_cert::Checked,
        control: &CheckControl,
    ) -> Result<CheckedClause, Declined> {
        #[cfg(test)]
        if self.context.extended && !FOLDS_ENABLED.get() {
            return Err("extended closure basis checking disabled".into());
        }
        checked_closure(self.query, closure, control)?;
        let mut positions: Vec<_> = closure
            .memberships()
            .iter()
            .map(|m| m.idx as usize)
            .collect();
        positions.extend(
            self.query
                .assertions
                .iter()
                .enumerate()
                .filter(|(_, form)| form.head() == Some("="))
                .map(|(i, _)| i),
        );
        self.clause(&positions, control)
    }
}

#[cfg(test)]
#[derive(Default)]
pub(super) struct Trace {
    pub(super) clauses: Vec<AdmittedClause>,
    pub(super) folded_terminal: bool,
}

#[cfg(test)]
pub(super) struct AdmittedClause {
    pub(super) id: String,
    pub(super) folded: bool,
    pub(super) literals: Vec<Lit>,
    pub(super) meaning: Form,
    pub(super) premises: Vec<usize>,
    pub(super) query_prefix: usize,
}

#[cfg(test)]
pub(in crate::engine::strings) fn folded_terminal() {
    TRACE.with_borrow_mut(|trace| trace.folded_terminal = true);
}

#[cfg(test)]
thread_local! {
    pub(super) static PINS_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
    pub(super) static FOLDS_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
    pub(super) static TRACE_ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(super) static TRACE: std::cell::RefCell<Trace> = std::cell::RefCell::new(Trace::default());
}
