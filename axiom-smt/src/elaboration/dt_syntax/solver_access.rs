use std::fmt::Write;

use super::*;

pub(crate) struct SolverCommands {
    logic: Logic,
    census: driver::Census,
}

impl Default for SolverCommands {
    fn default() -> Self {
        Self {
            logic: Logic::UfDt,
            census: driver::Census::default(),
        }
    }
}

impl SolverCommands {
    pub(crate) fn form(
        &mut self,
        form: Node<'_>,
        environment: &mut Environment,
        control: &CheckControl,
        budget: usize,
    ) -> Result<Option<Prepared>, Failure> {
        driver::command(
            form,
            environment,
            &mut self.logic,
            &mut self.census,
            control,
            budget,
        )
    }

    /// The status the script declares with `set-info :status`, or empty.
    pub(crate) fn status(&self) -> &str {
        &self.census.status
    }

    pub(crate) fn into_status(self) -> String {
        self.census.status
    }
}

pub(crate) struct SolverMeter<'a>(Meter<'a>);

impl<'a> SolverMeter<'a> {
    pub(crate) fn new(control: &'a CheckControl, bound: usize) -> Result<Self, Failure> {
        Meter::new(control, bound).map(Self)
    }

    pub(crate) fn tick(&mut self) -> Result<(), Failure> {
        self.0.tick()
    }

    pub(crate) fn finish(&self) -> Result<(), Failure> {
        self.0.finish()
    }
}

impl Sorts {
    pub(crate) fn intern_for_solver(
        &mut self,
        kind: SortKind,
        meter: &mut SolverMeter<'_>,
    ) -> Result<Sort, Failure> {
        self.intern(kind, &mut meter.0)
    }
}

impl Template {
    pub(crate) fn instantiate_for_solver(
        &self,
        arguments: &[Sort],
        sorts: &mut Sorts,
        meter: &mut SolverMeter<'_>,
    ) -> Result<Sort, Failure> {
        signature::instantiate(self, arguments, sorts, &mut meter.0)
    }
}

/// The SMT-LIB text of `sort` as the datatype syntax prints it.
pub(crate) fn sort_text(
    sort: Sort,
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<String, Failure> {
    self::sort(
        sort,
        &environment.sorts,
        &environment.signature,
        control,
        budget,
    )
}

/// The SMT-LIB text of the symbol `name`: bare when it reads back as itself, quoted otherwise.
pub(crate) fn symbol_text(name: &str) -> String {
    quote(name)
}

/// Prepares a term the script asks the value of, against the script's declarations.
pub(crate) fn prepare_term(
    root: Node<'_>,
    environment: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<Prepared, Failure> {
    term::prepare(root, environment, control, budget)
}

pub(super) fn quote(name: &str) -> String {
    use crate::reader::{FormReader, ReadOutcome};
    let mut reader = FormReader::new("symbol");
    if reader.feed(name.as_bytes()).is_ok() {
        reader.finish();
        if let Ok(ReadOutcome::Item(form)) = reader.next_form() {
            if !datatype_keyword(name)
                && matches!(form.kind(),NodeKind::Atom(token) if token.kind()==TokenKind::SimpleSymbol && token.text()==name)
            {
                return name.into();
            }
        }
    }
    format!("|{name}|")
}

pub(super) fn sort(
    sort: Sort,
    sorts: &Sorts,
    signature: &Signature,
    control: &CheckControl,
    budget: usize,
) -> Result<String, Failure> {
    let mut meter = Meter::new(control, budget)?;
    let mut output = String::new();
    enum Step {
        Sort(Sort),
        Text(String),
    }
    let mut pending = vec![Step::Sort(sort)];
    while let Some(step) = pending.pop() {
        meter.node()?;
        match step {
            Step::Text(text) => output.push_str(&text),
            Step::Sort(id) => match &sorts.nodes[id] {
                SortKind::Bool => output.push_str("Bool"),
                SortKind::Declared(id) => output.push_str(&quote(&signature.declared_sorts[*id])),
                SortKind::Instance { head, arguments } => {
                    let name = quote(&signature.heads[*head].name);
                    if arguments.is_empty() {
                        output.push_str(&name);
                    } else {
                        write!(output, "({name}").unwrap();
                        pending.push(Step::Text(")".into()));
                        for &argument in arguments.iter().rev() {
                            pending.push(Step::Sort(argument));
                            pending.push(Step::Text(" ".into()));
                        }
                    }
                }
            },
        }
    }
    meter.finish()?;
    Ok(output)
}
