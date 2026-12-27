//! The arithmetic family over whole scripts: the commands a
//! script route hands over are kept as source text on the assertion level they were read on, and
//! a check decides the live script on the build's route of its lane, the Real lane for real logics
//! and the integer lane for integer ones. SAT is answered only after the exact evaluation of the
//! live original assertions; UNSAT is the certified refutation with the `certify` feature and the
//! solver's refutation without it. A SAT check keeps the model that evaluation judged, and the
//! model prints exactly those values.

use std::cell::{Cell, RefCell};
use std::collections::HashSet;
use std::rc::Rc;

#[cfg(any(test, feature = "certify"))]
pub(crate) use super::model::{
    PreparedRealSyntaxGraph as ProjectionGraph, PreparedRealSyntaxNode as ProjectionNode,
    RealSyntaxEnvironment as ProjectionEnvironment, RealSyntaxOperator as ProjectionOperator,
    RealSyntaxSort as ProjectionSort,
};
#[cfg(any(test, feature = "certify"))]
pub(crate) use super::quantified::Accepted as ProjectedRefutation;

pub(crate) use super::int_lowering::Limits as IntegerSearchLimits;
use super::int_lowering::{self, Limits, Outcome};
pub(crate) use super::int_lowering::{IncrementalPreparation, RewriteSession};
use super::lowering::{decide_for_core, decide_model_with_bounds, decide_refinement};
use super::nonlinear_abstraction::Printed;
use super::RealSyntaxLogic;
use crate::certify::real_eval::{RealEvalValue, RealModel, RealRational, RealSort};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::engine::theory::lra::join::Decision;
use crate::reader::{Node, NodeKind, SExpr, Syntax, TokenKind};

mod exceptional;
pub(crate) use exceptional::ExceptionalModel;

const CLOSED_QUANTIFIED_WORK: usize = 1_048_576;
const CLOSED_QUANTIFIED_SOURCE_BYTES: usize = 16 * 1024;

/// The decision of one check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ScriptAnswer {
    Sat,
    Unsat,
    /// No answer: a bound, a stop or a form outside the lane, named.
    Unknown(String),
    /// No answer, and a failure of the check: a model the evaluation of the originals refused, or
    /// a defect of the lane, named.
    Defect(String),
}

/// A script decision and its checked UNSAT eligibility before status erasure, with the model a
/// SAT answer was evaluated true on.
#[derive(Debug)]
pub(crate) struct ScriptCoreAnswer {
    pub(crate) answer: ScriptAnswer,
    pub(crate) model: Option<ScriptModel>,
    pub(crate) seed: Option<Vec<usize>>,
    checked_unsat: bool,
}

impl ScriptCoreAnswer {
    pub(crate) fn is_checked_unsat(&self) -> bool {
        self.checked_unsat && self.answer == ScriptAnswer::Unsat
    }
}

/// The authority of one checked integer interval refutation of an abstract text: the original
/// captured from that text is source-bound to it, and the interval proof was verified against
/// that original before this token existed. The token borrows the exact text it refutes and
/// verifies only for that same text.
pub(crate) struct NiaIntervalReceipt<'text> {
    text: &'text str,
}

impl<'text> NiaIntervalReceipt<'text> {
    /// Current authority: the very text the proof refuted, with no stop since.
    pub(crate) fn verifies(&self, text: &str, control: &CheckControl) -> bool {
        self.text == text && control.poll().is_ok()
    }
}

/// The integer interval refutation of `text`, as publication authority for a caller that
/// separately admitted the same text against its own theory graph: the original captured from
/// `text` must be source-bound to `text`, and the interval proof must verify against that
/// original. Refused preparation, an unbound source, a stop, or a text the interval refuter
/// does not refute all deny the receipt; only a verified proof returns one.
pub(crate) fn checked_interval_refutation<'text>(
    text: &'text str,
    logic: &str,
    control: &CheckControl,
) -> Result<NiaIntervalReceipt<'text>, String> {
    let (lane, _) = lane_for_logic(logic)
        .ok_or_else(|| format!("interval refutation: unknown logic `{logic}`"))?;
    let logic = match lane {
        Lane::Integer(logic) | Lane::Nonlinear(logic) if logic.is_integer() => logic,
        _ => return Err("interval refutation requires an integer logic".into()),
    };
    let Some(original) = super::nonlinear_bounded::read_originals(text, logic, control) else {
        return Err("interval refutation preparation refused".into());
    };
    let mut source =
        super::lowering::NonlinearSource::read(text, logic, &original.symbols, control)
            .map_err(|reason| format!("interval refutation source binding: {reason:?}"))?;
    source
        .matches(&original, control)
        .map_err(|reason| format!("interval refutation source binding: {reason:?}"))?;
    if !super::nonlinear_abstraction::interval_refutes(&mut source, &original, control) {
        return Err("interval refutation did not reach a proof".into());
    }
    Ok(NiaIntervalReceipt { text })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Lane {
    Real,
    Integer(RealSyntaxLogic),
    Nonlinear(RealSyntaxLogic),
}

fn lane_for_logic(logic: &str) -> Option<(Lane, &'static str)> {
    Some(match logic {
        "QF_LRA" | "LRA" => (Lane::Real, "QF_LRA"),
        "QF_RDL" => (Lane::Real, "QF_RDL"),
        "QF_NIA" | "NIA" => (Lane::Nonlinear(RealSyntaxLogic::QfNia), "QF_NIA"),
        "QF_NRA" | "NRA" => (Lane::Nonlinear(RealSyntaxLogic::QfNra), "QF_NRA"),
        "QF_LIA" | "LIA" => (Lane::Integer(RealSyntaxLogic::QfLia), "QF_LIA"),
        "QF_IDL" => (Lane::Integer(RealSyntaxLogic::QfIdl), "QF_IDL"),
        "UFLIA" => (Lane::Integer(RealSyntaxLogic::QfUflia), "QF_UFLIA"),
        "UFIDL" => (Lane::Integer(RealSyntaxLogic::QfUfidl), "QF_UFIDL"),
        "UFLRA" => (Lane::Real, "QF_UFLRA"),
        _ => return None,
    })
}

/// One kept command printed as source, with the symbol it declares (a declaration or a
/// definition) and every symbol it names.
#[derive(Clone)]
struct Kept {
    text: String,
    declares: Option<String>,
    assertion: bool,
    /// The `:named` labels in the command: a definition's body may introduce a name of its own.
    labels: Vec<String>,
    names: Vec<String>,
    /// The constant a `declare-fun` without arguments or a `declare-const` declares, with its
    /// sort's name, when the sort is `Int`, `Real` or `Bool`.
    constant: Option<(String, &'static str)>,
}

/// A script of one arithmetic logic, read command by command: the commands of each assertion
/// level, the first level below every `push`.
pub(crate) struct ArithmeticScript {
    lane: Lane,
    logic: String,
    quantified: bool,
    uf: bool,
    levels: Vec<Vec<Kept>>,
    /// Whether a level was ever opened or a check made: the script is then incremental.
    incremental: Cell<bool>,
    nonlinear_continuation: bool,
    bound_propagation: bool,
    validation: RefCell<Option<super::file_driver::CommandValidator>>,
    rewrite_session: Option<Rc<int_lowering::RewriteSession>>,
    /// Status routes retain exact values as proposals, never as evidence for the next query.
    integer_model: Option<RefCell<Option<RealModel>>>,
    integer_preparation: Option<RefCell<int_lowering::IncrementalPreparation>>,
}

impl ArithmeticScript {
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn refute_projection(
        source: &str,
        integer: bool,
        control: Rc<CheckControl>,
    ) -> Result<Option<ProjectedRefutation>, String> {
        Ok(super::quantified::check_with_model(source, integer, control)?.0)
    }

    /// The script of `logic`, if the arithmetic family answers it.
    pub(crate) fn new(logic: &str) -> Option<Self> {
        let quantified = matches!(
            logic,
            "LIA" | "LRA" | "NIA" | "NRA" | "UFLIA" | "UFLRA" | "UFIDL"
        );
        let uf = matches!(logic, "UFLIA" | "UFLRA" | "UFIDL");
        let (lane, logic) = lane_for_logic(logic)?;
        Some(Self {
            lane,
            logic: logic.to_owned(),
            quantified,
            uf,
            levels: vec![Vec::new()],
            incremental: Cell::new(false),
            nonlinear_continuation: false,
            bound_propagation: false,
            validation: RefCell::new(None),
            rewrite_session: None,
            integer_model: None,
            integer_preparation: None,
        })
    }

    pub(crate) fn new_status(
        logic: &str,
        rewrite_session: Option<Rc<int_lowering::RewriteSession>>,
    ) -> Option<Self> {
        let mut script = Self::new(logic)?;
        if matches!(logic, "QF_LIA" | "QF_IDL") {
            if let Some(session) = &rewrite_session {
                session.clear_preparation();
            }
            script.rewrite_session = rewrite_session;
            script.integer_model = Some(RefCell::new(None));
            script.integer_preparation =
                Some(RefCell::new(int_lowering::IncrementalPreparation::new()));
        }
        if logic == "QF_NIA" {
            script.integer_preparation =
                Some(RefCell::new(int_lowering::IncrementalPreparation::new()));
        }
        Some(script)
    }

    #[cfg(test)]
    pub(crate) fn integer_rewrite_disabled(&self) -> bool {
        self.rewrite_session
            .as_ref()
            .is_some_and(|session| session.disabled())
    }

    #[cfg(test)]
    pub(crate) fn bound_propagation_enabled(&self) -> bool {
        self.bound_propagation
    }

    pub(crate) fn set_bound_propagation(&mut self, enabled: bool) {
        self.bound_propagation = enabled
            && !self.quantified
            && !self.uf
            && matches!(self.logic.as_str(), "QF_LRA" | "QF_RDL");
    }

    pub(crate) fn set_nonlinear_continuation(&mut self, enabled: bool) {
        self.nonlinear_continuation = enabled;
    }

    pub(crate) fn validate_command(
        &self,
        form: Node<'_>,
        control: &CheckControl,
    ) -> Result<(), String> {
        let logic = match self.lane {
            Lane::Real | Lane::Nonlinear(RealSyntaxLogic::QfNra) => RealSyntaxLogic::QfUflra,
            Lane::Integer(_) | Lane::Nonlinear(_) => RealSyntaxLogic::QfUflia,
        };
        let mut cache = self.validation.borrow_mut();
        let kept: usize = self.levels.iter().map(Vec::len).sum();
        if cache.as_ref().is_some_and(|cache| cache.commands > kept) {
            *cache = None;
        }
        let validator = cache.get_or_insert_with(|| {
            if self.uf {
                super::file_driver::CommandValidator::quantified_uf(logic)
            } else {
                super::file_driver::CommandValidator::new(logic)
            }
        });
        let result = (|| {
            for command in self.levels.iter().flatten().skip(validator.commands) {
                validator.read_text(&command.text, control)?;
            }
            validator.read(form, control)
        })();
        if result.is_err() {
            *cache = None;
        }
        result
    }

    /// Keeps one declaration, definition or assertion on the current level; the lane reads it at
    /// the next check while its level lives.
    pub(crate) fn command(&mut self, form: Node<'_>) {
        let mut text = String::new();
        print(form, &mut text);
        let mut names = Vec::new();
        symbols(form, &mut names);
        let mut labels = Vec::new();
        named_labels(form, &mut labels);
        let constant = declared_constant(form);
        let (declares, assertion) = match form.kind() {
            NodeKind::List(items) => {
                let mut items = items.iter();
                // Command names are SMT-LIB reserved words.
                let head = items.next().and_then(|item| match item.kind() {
                    NodeKind::Atom(token) => Some(token.text()),
                    NodeKind::List(_) => None,
                });
                match head {
                    Some("assert") => (None, true),
                    Some(_) => (items.next().and_then(symbol), false),
                    None => (None, false),
                }
            }
            NodeKind::Atom(_) => (None, false),
        };
        let level = self
            .levels
            .last_mut()
            .expect("the first level is never popped");
        level.push(Kept {
            text,
            declares,
            assertion,
            labels,
            names,
            constant,
        });
    }

    /// Keeps the last command below every pushed level.
    pub(crate) fn promote_last_declaration(&mut self) {
        if self.levels.len() > 1 {
            *self.validation.get_mut() = None;
            let command = self
                .levels
                .last_mut()
                .expect("a current level")
                .pop()
                .expect("a command was just read");
            self.levels[0].push(command);
        }
    }

    /// Opens `levels` assertion levels.
    pub(crate) fn push(&mut self, levels: usize) {
        self.incremental.set(true);
        self.levels
            .extend(std::iter::repeat_with(Vec::new).take(levels));
    }

    /// Closes the last `levels` assertion levels with every declaration, definition and assertion
    /// read on them; closing more levels than are open is refused and closes none.
    pub(crate) fn pop(&mut self, levels: usize) -> Result<(), String> {
        let open = self.levels.len() - 1;
        if levels > open {
            return Err(format!("pop {levels} with {open} levels open"));
        }
        let kept: usize = self.levels.iter().map(Vec::len).sum();
        let unchanged_symbols = self.levels[self.levels.len() - levels..]
            .iter()
            .flatten()
            .all(|command| command.assertion && command.labels.is_empty());
        self.levels.truncate(self.levels.len() - levels);
        match self.validation.get_mut() {
            // A provisionally validated command must not become committed by shortening the cache.
            Some(validator) if unchanged_symbols && validator.commands <= kept => {
                let remaining = self.levels.iter().map(Vec::len).sum();
                validator.commands = validator.commands.min(remaining);
            }
            cache => *cache = None,
        }
        Ok(())
    }

    /// Every constant the live levels declare, in declaration order, with its sort's name.
    fn declared_constants(&self) -> Vec<(&str, &'static str)> {
        self.levels
            .iter()
            .flatten()
            .filter_map(|command| command.constant.as_ref())
            .map(|(name, sort)| (name.as_str(), *sort))
            .collect()
    }

    /// The live script: the live declarations and definitions of the symbols the live assertions
    /// name, closed over definition bodies, then the live assertions. A declaration no live
    /// assertion reaches is left out: every sort of the family holds a value, so it cannot change
    /// the decision.
    fn live(&self) -> String {
        self.live_reaching(&[])
    }

    fn live_reaching(&self, lemmas: &[Vec<SExpr>]) -> String {
        self.live_reaching_with(lemmas, |script, _, _| script)
    }

    fn live_reaching_with<T>(
        &self,
        lemmas: &[Vec<SExpr>],
        finish: impl FnOnce(String, &HashSet<&str>, bool) -> T,
    ) -> T {
        let mut lemma_names = Vec::new();
        for form in lemmas.iter().flatten() {
            let syntax = Syntax::from_tree(form);
            symbols(syntax.root(), &mut lemma_names);
        }
        let kept: Vec<&Kept> = self.levels.iter().flatten().collect();
        let mut named: HashSet<&str> = kept
            .iter()
            .filter(|command| command.declares.is_none())
            .flat_map(|command| command.names.iter().map(String::as_str))
            .collect();
        named.extend(lemma_names.iter().map(String::as_str));
        let mut needed = vec![false; kept.len()];
        let mut has_declarations = false;
        for (index, command) in kept.iter().enumerate().rev() {
            if let Some(name) = &command.declares {
                let mut introduced = std::iter::once(name).chain(&command.labels);
                if introduced.any(|symbol| named.contains(symbol.as_str())) {
                    needed[index] = true;
                    has_declarations = true;
                    named.extend(command.names.iter().map(String::as_str));
                }
            }
        }
        let mut script = format!("(set-logic {})\n", self.logic);
        let declarations = kept.iter().zip(&needed).filter(|(_, needed)| **needed);
        let assertions = kept.iter().filter(|command| command.declares.is_none());
        for command in declarations.map(|(command, _)| command).chain(assertions) {
            script.push_str(&command.text);
            script.push('\n');
        }
        script.push_str("(check-sat)\n");
        finish(script, &named, has_declarations)
    }

    /// Decides the live script.
    pub(crate) fn check(&self, control: Rc<CheckControl>) -> ScriptAnswer {
        self.check_model(control).0
    }

    /// Decides the live script, with the model the live originals were evaluated true on beside a
    /// SAT answer; a SAT whose model cannot be printed is a defect.
    pub(crate) fn check_model(
        &self,
        control: Rc<CheckControl>,
    ) -> (ScriptAnswer, Option<ScriptModel>) {
        self.check_model_with_integer_limits(control, Limits::corpus())
    }

    /// Decides the live script with caller-supplied integer search limits.
    pub(crate) fn check_model_with_integer_limits(
        &self,
        control: Rc<CheckControl>,
        limits: Limits,
    ) -> (ScriptAnswer, Option<ScriptModel>) {
        self.check_model_prepared(control, limits, None)
    }

    pub(crate) fn check_model_with_integer_preparation(
        &self,
        control: Rc<CheckControl>,
        limits: Limits,
        preparation: &mut int_lowering::IncrementalPreparation,
    ) -> (ScriptAnswer, Option<ScriptModel>) {
        self.check_model_prepared(control, limits, Some(preparation))
    }

    fn check_model_prepared(
        &self,
        control: Rc<CheckControl>,
        limits: Limits,
        preparation: Option<&mut int_lowering::IncrementalPreparation>,
    ) -> (ScriptAnswer, Option<ScriptModel>) {
        let (script, rewrite_session, has_declarations) =
            self.live_reaching_with(&[], |script, names, has_declarations| {
                let session = self
                    .rewrite_session
                    .as_deref()
                    .filter(|session| !session.disabled() && names.contains("ite"));
                (script, session, has_declarations)
            });
        if self.uf || (self.quantified && super::quantified::has_quantifiers(&script)) {
            let checked = self
                .check_closed_quantified(&script, &control, CLOSED_QUANTIFIED_WORK)
                .unwrap_or_else(|| {
                    #[cfg(test)]
                    if let Some(answer) = closed_candidate_tests::fallback() {
                        return answer;
                    }
                    self.check_quantified(&script, has_declarations, control)
                });
            return (checked.answer, checked.model);
        }
        let single_query = !self.incremental.replace(true);
        let integer_model = (!single_query)
            .then_some(self.integer_model.as_ref())
            .flatten();
        let mut printed = None;
        let (answer, model) = match self.lane {
            Lane::Nonlinear(logic) => {
                let refined = (single_query && logic == RealSyntaxLogic::QfNia)
                    .then(|| {
                        super::nonlinear_abstraction::check_integer_refinement(
                            &script,
                            logic,
                            control.clone(),
                        )
                    })
                    .filter(|(answer, _)| !matches!(answer, ScriptAnswer::Unknown(_)));
                if let Some(refined) = refined {
                    refined
                } else {
                    let bounded = (single_query && logic == RealSyntaxLogic::QfNia)
                        .then(|| {
                            super::nonlinear_bounded::search_or_refute(&script, logic, &control)
                        })
                        .flatten();
                    match bounded {
                        Some(super::nonlinear_bounded::Bounded::Model(model)) => {
                            (ScriptAnswer::Sat, Some(model))
                        }
                        Some(super::nonlinear_bounded::Bounded::Unsat) => {
                            (ScriptAnswer::Unsat, None)
                        }
                        None => {
                            let mut preparation = self
                                .integer_preparation
                                .as_ref()
                                .filter(|_| !single_query && !self.nonlinear_continuation)
                                .map(RefCell::borrow_mut);
                            let (answer, model, at_root) =
                                super::nonlinear_abstraction::check_printed_with_preparation(
                                    &script,
                                    logic,
                                    control.clone(),
                                    preparation.as_deref_mut(),
                                );
                            if self.nonlinear_continuation
                                && single_query
                                && logic == RealSyntaxLogic::QfNia
                                && matches!(answer, ScriptAnswer::Unknown(_))
                                && control.poll().is_ok()
                            {
                                if let Some(model) = super::nonlinear_bounded::continue_search(
                                    &script, logic, &control,
                                ) {
                                    return with_model(
                                        ScriptAnswer::Sat,
                                        Some(&model),
                                        &self.declared_constants(),
                                    );
                                }
                            }
                            printed = at_root;
                            (answer, model)
                        }
                    }
                }
            }
            Lane::Real => {
                let (decision, model) = decide_model_with_bounds(
                    &mut script.as_bytes(),
                    control,
                    usize::MAX,
                    self.bound_propagation,
                );
                (real_answer(decision), model)
            }
            Lane::Integer(logic) => {
                let row = if let Some(preparation) = preparation {
                    int_lowering::run_incremental(
                        &mut script.as_bytes(),
                        "script",
                        logic,
                        control,
                        limits,
                        rewrite_session,
                        None,
                        preparation,
                    )
                } else if let Some(previous) = integer_model {
                    int_lowering::run_incremental(
                        &mut script.as_bytes(),
                        "script",
                        logic,
                        control,
                        limits,
                        rewrite_session,
                        previous.borrow().as_ref(),
                        &mut self
                            .integer_preparation
                            .as_ref()
                            .expect("status preparation")
                            .borrow_mut(),
                    )
                } else {
                    match rewrite_session {
                        Some(session) => int_lowering::run_script(
                            &mut script.as_bytes(),
                            "script",
                            logic,
                            control,
                            limits,
                            session,
                        ),
                        _ => int_lowering::run(
                            &mut script.as_bytes(),
                            "script",
                            logic,
                            control,
                            limits,
                        ),
                    }
                };
                (integer_answer(row.outcome), row.model)
            }
        };
        let completed = match with_model(answer, model.as_ref(), &self.declared_constants()) {
            (answer, Some(model)) => match printed {
                Some(printed) => match model.printing(&printed) {
                    Ok(model) => (answer, Some(model)),
                    Err(reason) => (ScriptAnswer::Defect(reason), None),
                },
                None => (answer, Some(model)),
            },
            unprinted => unprinted,
        };
        if completed.0 == ScriptAnswer::Sat {
            if let Some(previous) = integer_model {
                *previous.borrow_mut() = model;
            }
        }
        completed
    }

    #[cfg(test)]
    pub(crate) fn with_uncertified_refinement<T>(run: impl FnOnce() -> T) -> T {
        refinement_test::with_uncertified(run)
    }

    /// Decides one refinement round with separately supplied, caller-derived lemma clauses.
    /// An UNSAT comes with the level of its evidence: `Lemma` for the certified refutation, `Trusted`
    /// for the solver's.
    pub(crate) fn check_refinement(
        &self,
        lemmas: &[Vec<SExpr>],
        required: UnsatEvidenceLevel,
        control: Rc<CheckControl>,
    ) -> (
        ScriptAnswer,
        Option<ScriptModel>,
        Option<UnsatEvidenceLevel>,
    ) {
        self.check_refinement_prepared(lemmas, required, control, None)
    }

    pub(crate) fn check_refinement_with_integer_preparation(
        &self,
        lemmas: &[Vec<SExpr>],
        required: UnsatEvidenceLevel,
        control: Rc<CheckControl>,
        preparation: &mut int_lowering::IncrementalPreparation,
    ) -> (
        ScriptAnswer,
        Option<ScriptModel>,
        Option<UnsatEvidenceLevel>,
    ) {
        self.check_refinement_prepared(lemmas, required, control, Some(preparation))
    }

    fn check_refinement_prepared(
        &self,
        lemmas: &[Vec<SExpr>],
        required: UnsatEvidenceLevel,
        control: Rc<CheckControl>,
        preparation: Option<&mut int_lowering::IncrementalPreparation>,
    ) -> (
        ScriptAnswer,
        Option<ScriptModel>,
        Option<UnsatEvidenceLevel>,
    ) {
        if self.uf {
            return (
                ScriptAnswer::Unknown("quantified UF arithmetic incomplete".into()),
                None,
                None,
            );
        }
        if let Lane::Integer(logic) = self.lane {
            let script = self.live_reaching(lemmas);
            let (row, level) = match preparation {
                Some(preparation) => int_lowering::run_refinement_incremental(
                    &mut script.as_bytes(),
                    logic,
                    lemmas,
                    control,
                    required,
                    preparation,
                ),
                None => int_lowering::run_refinement(
                    &mut script.as_bytes(),
                    logic,
                    lemmas,
                    control,
                    required,
                ),
            };
            let (answer, model) = with_model(
                integer_answer(row.outcome),
                row.model.as_ref(),
                &self.declared_constants(),
            );
            return (answer, model, level);
        }
        if self.lane != Lane::Real {
            return (
                ScriptAnswer::Unknown("refused: non-linear refinement".into()),
                None,
                None,
            );
        }
        let script = self.live_reaching(lemmas);
        let mut script = script;
        for form in lemmas.iter().flatten() {
            script.push_str("(assert ");
            let syntax = Syntax::from_tree(form);
            print(syntax.root(), &mut script);
            script.push_str(")\n");
        }
        let (decision, model) = decide_refinement(
            &mut script.as_bytes(),
            lemmas.iter().map(Vec::len).sum(),
            control,
            usize::MAX,
            required,
        );
        #[cfg(test)]
        let (decision, model) = if refinement_test::uncertified() {
            (Decision::UncertifiedUnsat, None)
        } else {
            (decision, model)
        };
        let level = match &decision {
            Decision::CheckedUnsat => Some(UnsatEvidenceLevel::Lemma),
            Decision::UncertifiedUnsat => Some(UnsatEvidenceLevel::Trusted),
            _ => None,
        };
        let (answer, model) = with_model(
            real_answer(decision),
            model.as_ref(),
            &self.declared_constants(),
        );
        (answer, model, level)
    }

    pub(super) fn linear_ground(&self) -> Self {
        let integer = matches!(
            self.lane,
            Lane::Integer(_) | Lane::Nonlinear(RealSyntaxLogic::QfNia)
        );
        let mut script = Self::new(if integer { "QF_LIA" } else { "QF_LRA" }).unwrap();
        script.levels = self.levels.clone();
        script
    }

    /// Ground candidates may use native search without changing refinement evidence admission.
    pub(crate) fn check_quantified_candidate(
        &self,
        arithmetic: bool,
        control: Rc<CheckControl>,
    ) -> (ScriptAnswer, Option<ScriptModel>) {
        if let Lane::Integer(logic) = self.lane {
            if !self.uf {
                let script = self.live_reaching(&[]);
                let row =
                    int_lowering::run_quantified_candidate(&mut script.as_bytes(), logic, control);
                return with_model(
                    integer_answer(row.outcome),
                    row.model.as_ref(),
                    &self.declared_constants(),
                );
            }
        }
        if !arithmetic || self.uf || self.lane != Lane::Real {
            let (answer, model, _) = self.check_refinement(&[], UnsatEvidenceLevel::Lemma, control);
            return (answer, model);
        }
        let script = self.live_reaching(&[]);
        let (decision, model) =
            super::lowering::decide_quantified_candidate(&mut script.as_bytes(), control);
        #[cfg(test)]
        let (decision, model) = if refinement_test::uncertified() {
            (Decision::UncertifiedUnsat, None)
        } else {
            (decision, model)
        };
        with_model(
            real_answer(decision),
            model.as_ref(),
            &self.declared_constants(),
        )
    }

    /// Checks a zero-lemma integer round with a query-bound Full receipt.
    pub(crate) fn check_full(
        &self,
        control: Rc<CheckControl>,
        binding: Rc<()>,
    ) -> (
        ScriptAnswer,
        Option<crate::certify::integer_refutation::IntegerReceipt>,
        Option<Vec<usize>>,
    ) {
        let Lane::Integer(logic) = self.lane else {
            return (
                ScriptAnswer::Unknown("Full integer checking requires an integer lane".into()),
                None,
                None,
            );
        };
        let script = self.live();
        let (row, receipt, support) =
            int_lowering::run_refinement_full(&mut script.as_bytes(), logic, control, binding);
        let answer = match row.outcome {
            Outcome::Refused(reason) => {
                ScriptAnswer::Defect(format!("integer binding: {reason:?}"))
            }
            Outcome::ReaderRefused { kind, detail } => {
                ScriptAnswer::Defect(format!("integer binding: {kind}: {detail}"))
            }
            outcome => integer_answer(outcome),
        };
        (answer, receipt, support)
    }

    /// Decides the script while retaining whether UNSAT passed the checked lane.
    pub(crate) fn check_for_core(&self, control: Rc<CheckControl>) -> ScriptCoreAnswer {
        self.check_core(control, true)
    }

    /// Checks a replay without collecting another candidate seed.
    pub(crate) fn check_replay(&self, control: Rc<CheckControl>) -> ScriptCoreAnswer {
        self.check_core(control, false)
    }

    fn check_core(&self, control: Rc<CheckControl>, observe_support: bool) -> ScriptCoreAnswer {
        let (script, has_declarations) =
            self.live_reaching_with(&[], |script, _, declared| (script, declared));
        if self.uf || (self.quantified && super::quantified::has_quantifiers(&script)) {
            return self
                .check_closed_quantified(&script, &control, CLOSED_QUANTIFIED_WORK)
                .unwrap_or_else(|| {
                    #[cfg(test)]
                    if let Some(answer) = closed_candidate_tests::fallback() {
                        return answer;
                    }
                    self.check_quantified(&script, has_declarations, control)
                });
        }
        match self.lane {
            Lane::Nonlinear(_) => {
                let (answer, model) = self.check_model(control);
                ScriptCoreAnswer {
                    answer,
                    model,
                    seed: None,
                    checked_unsat: false,
                }
            }
            Lane::Real => {
                let (decision, model, seed) = decide_for_core(
                    &mut script.as_bytes(),
                    control,
                    usize::MAX,
                    observe_support,
                    self.bound_propagation,
                );
                #[cfg(feature = "certify")]
                let checked_unsat = matches!(&decision, Decision::CheckedUnsat);
                #[cfg(not(feature = "certify"))]
                let checked_unsat = false;
                let (answer, model) = with_model(
                    real_answer(decision),
                    model.as_ref(),
                    &self.declared_constants(),
                );
                ScriptCoreAnswer {
                    answer,
                    model,
                    seed,
                    checked_unsat,
                }
            }
            Lane::Integer(logic) => {
                let (row, checked_unsat, seed) = int_lowering::run_for_core(
                    &mut script.as_bytes(),
                    "script",
                    logic,
                    control,
                    Limits::corpus(),
                    observe_support,
                );
                let (answer, model) = with_model(
                    integer_answer(row.outcome),
                    row.model.as_ref(),
                    &self.declared_constants(),
                );
                ScriptCoreAnswer {
                    answer,
                    model,
                    seed,
                    checked_unsat,
                }
            }
        }
    }

    pub(crate) fn has_live_quantifiers(&self) -> bool {
        self.quantified && super::quantified::has_quantifiers(&self.live())
    }

    pub(crate) fn ground_uf(&self, control: &CheckControl) -> Option<String> {
        if !self.uf || self.has_live_quantifiers() {
            return None;
        }
        let source = self.live();
        super::quantified::Transport::capture(
            &source,
            matches!(self.lane, Lane::Integer(_)),
            control,
        )
        .ok()?;
        Some(source)
    }

    fn check_closed_quantified(
        &self,
        source: &str,
        control: &Rc<CheckControl>,
        work: usize,
    ) -> Option<ScriptCoreAnswer> {
        if self.lane != Lane::Real
            || self.uf
            || !self.quantified
            || work == 0
            || source.len() > CLOSED_QUANTIFIED_SOURCE_BYTES
            || control.has_work_slice()
        {
            return None;
        }
        let stopped = || ScriptCoreAnswer {
            answer: ScriptAnswer::Unknown("quantified arithmetic incomplete".into()),
            model: None,
            seed: None,
            checked_unsat: false,
        };
        if control.poll().is_err() {
            return Some(stopped());
        }
        let child = Rc::new(control.within_work(work));
        #[cfg(test)]
        closed_candidate_tests::entered();
        let parsed = super::lowering::pipe::read_integer(
            &mut source.as_bytes(),
            &child,
            RealSyntaxLogic::QfLra,
        );
        let closed = parsed.as_ref().is_ok_and(|parsed| {
            parsed.environment().logic == RealSyntaxLogic::QfLra
                && parsed.environment().symbols.is_empty()
        });
        #[cfg(test)]
        let closed = closed || closed_candidate_tests::screen_bypassed();
        let candidate = closed.then(|| ScriptModel::from_constants(Vec::new()));
        let integer = false;
        let model = {
            let control = Rc::clone(&child);
            candidate
                .and_then(|model| {
                    super::quantified::checker::sat::check(source, integer, model, control)
                })
                .filter(|receipt| receipt.matches(source))
                .and_then(|receipt| {
                    receipt
                        .into_model()
                        .complete(&self.declared_constants())
                        .ok()
                })
        };
        #[cfg(test)]
        closed_candidate_tests::finished(closed, child.work_exhausted(), model.is_some());
        if control
            .propagate_stop(&child)
            .and_then(|()| control.poll())
            .is_err()
        {
            return Some(stopped());
        }
        model.map(|model| ScriptCoreAnswer {
            answer: ScriptAnswer::Sat,
            model: Some(model),
            seed: None,
            checked_unsat: false,
        })
    }

    fn eliminate_quantified(
        &self,
        source: &str,
        control: &Rc<CheckControl>,
        per_assertion: usize,
    ) -> Option<ScriptCoreAnswer> {
        let assertions = self
            .levels
            .iter()
            .flatten()
            .filter(|command| command.assertion)
            .count()
            .max(1);
        if assertions > super::quantified::INSTANCE_LIMIT {
            return None;
        }
        let work = per_assertion.checked_mul(assertions)?;
        let child = Rc::new(control.within_work(work));
        let eliminated =
            super::quantified::checker::elimination::check(source, &self.logic, Rc::clone(&child));
        control
            .propagate_stop(&child)
            .and_then(|()| control.poll())
            .ok()?;
        let (answer, model) = eliminated?;
        let model = if answer == ScriptAnswer::Sat {
            Some(model?.complete(&self.declared_constants()).ok()?)
        } else {
            None
        };
        Some(ScriptCoreAnswer {
            checked_unsat: answer == ScriptAnswer::Unsat,
            answer,
            model,
            seed: None,
        })
    }

    fn check_quantified(
        &self,
        source: &str,
        has_declarations: bool,
        control: Rc<CheckControl>,
    ) -> ScriptCoreAnswer {
        // Closed real prefixes can require several independently checked
        // projections. Give them the same allowance as integer residue cases.
        let projection_work = if matches!(self.logic.as_str(), "QF_LIA" | "QF_NIA")
            || (self.logic == "QF_LRA" && !has_declarations)
        {
            super::quantified::checker::elimination::ELIMINATION_WORK
        } else {
            CLOSED_QUANTIFIED_WORK
        };
        if self.lane == Lane::Real && !self.uf {
            // As on the integer lane, prefer instantiation for a single
            // binder with free parameters. Project closed formulas early.
            let mut project = !has_declarations;
            if has_declarations && source.len() <= CLOSED_QUANTIFIED_SOURCE_BYTES {
                if let Ok(parsed) = super::lowering::pipe::read_integer(
                    &mut source.as_bytes(),
                    &control,
                    RealSyntaxLogic::QfLra,
                ) {
                    project = parsed.environment().symbols.is_empty()
                        || super::quantified::has_binders(source, 2);
                    if let Some(model) =
                        super::quantified::checker::elimination::uniform_model(&parsed, &control)
                            .and_then(|model| model.complete(&self.declared_constants()).ok())
                    {
                        return ScriptCoreAnswer {
                            answer: ScriptAnswer::Sat,
                            model: Some(model),
                            seed: None,
                            checked_unsat: false,
                        };
                    }
                }
            }
            if project {
                if let Some(answer) = self.eliminate_quantified(source, &control, projection_work) {
                    return answer;
                }
            }
        }
        if self.uf && !super::quantified::has_quantifiers(source) {
            return ScriptCoreAnswer {
                answer: ScriptAnswer::Unknown("ground UF requires its model evaluator".into()),
                model: None,
                seed: None,
                checked_unsat: false,
            };
        }
        if let Some(model) =
            super::quantified::existential::check(source, &self.logic, Rc::clone(&control))
        {
            return match model.complete(&self.declared_constants()) {
                Ok(model) => ScriptCoreAnswer {
                    answer: ScriptAnswer::Sat,
                    model: Some(model),
                    seed: None,
                    checked_unsat: false,
                },
                Err(reason) => ScriptCoreAnswer {
                    answer: ScriptAnswer::Unknown(reason),
                    model: None,
                    seed: None,
                    checked_unsat: false,
                },
            };
        }
        // Concrete counterexamples can exclude whole assignments to Boolean
        // parameters without first projecting a large integer block.
        let boolean_parameters = self.logic == "QF_LIA"
            && has_declarations
            && self
                .levels
                .iter()
                .flatten()
                .filter(|c| c.declares.is_some())
                .all(|c| matches!(&c.constant, Some((_, "Bool"))));
        if !self.uf
            && (matches!(self.logic.as_str(), "QF_NIA" | "QF_NRA")
                || (self.logic == "QF_LIA"
                    && !boolean_parameters
                    && super::quantified::has_binders(source, 2)))
        {
            if let Some(answer) = self.eliminate_quantified(source, &control, projection_work) {
                return answer;
            }
        }
        let integer = matches!(
            self.lane,
            Lane::Integer(_) | Lane::Nonlinear(RealSyntaxLogic::QfNia)
        );
        let (accepted, candidate) =
            super::quantified::check_with_model(source, integer, Rc::clone(&control))
                .unwrap_or_default();
        let accepted = accepted.filter(|receipt| receipt.matches(source));
        let checked_unsat = accepted.is_some();
        let no_candidate = candidate.is_none();
        if !checked_unsat && !self.uf {
            if let Some(model) = candidate
                .and_then(|model| {
                    super::quantified::checker::sat::check(
                        source,
                        integer,
                        model,
                        Rc::clone(&control),
                    )
                })
                .filter(|receipt| receipt.matches(source))
                .and_then(|receipt| {
                    receipt
                        .into_model()
                        .complete(&self.declared_constants())
                        .ok()
                })
            {
                return ScriptCoreAnswer {
                    answer: ScriptAnswer::Sat,
                    model: Some(model),
                    seed: None,
                    checked_unsat: false,
                };
            }
        }
        if !checked_unsat && no_candidate && !self.uf {
            if let Some(answer) = self.eliminate_quantified(source, &control, projection_work) {
                return answer;
            }
        }
        ScriptCoreAnswer {
            answer: if checked_unsat {
                ScriptAnswer::Unsat
            } else {
                ScriptAnswer::Unknown("quantified arithmetic incomplete".into())
            },
            model: None,
            seed: None,
            checked_unsat,
        }
    }
}

/// A SAT answer with its printable model, completed to every declared constant; a SAT whose model
/// cannot be printed is a defect, and any other answer keeps no model.
fn with_model(
    answer: ScriptAnswer,
    model: Option<&RealModel>,
    declared: &[(&str, &'static str)],
) -> (ScriptAnswer, Option<ScriptModel>) {
    if answer != ScriptAnswer::Sat {
        return (answer, None);
    }
    match model.map(|model| ScriptModel::new(model)?.complete(declared)) {
        Some(Ok(model)) => (answer, Some(model)),
        Some(Err(reason)) => (ScriptAnswer::Defect(reason), None),
        None => (
            ScriptAnswer::Defect("SAT without its evaluated model".into()),
            None,
        ),
    }
}

/// The model of a SAT check: each constant the evaluated model covers, its sort and the value the
/// live original assertions were evaluated true on, in the lane's symbol order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ScriptModel {
    constants: Vec<(String, &'static str, String)>,
    exceptional: Vec<ExceptionalModel>,
}

impl ScriptModel {
    pub(in crate::elaboration::real_syntax) fn constants(
        &self,
    ) -> impl Iterator<Item = (&str, &'static str, &str)> {
        self.constants
            .iter()
            .map(|(name, sort, value)| (name.as_str(), *sort, value.as_str()))
    }

    pub(in crate::elaboration::real_syntax) fn from_constants(
        constants: Vec<(String, &'static str, String)>,
    ) -> Self {
        Self {
            constants,
            exceptional: Vec::new(),
        }
    }

    /// Prints the values of `model`; a symbol without a printable name or value refuses it.
    fn new(model: &RealModel) -> Result<Self, String> {
        let mut constants = Vec::new();
        for (symbol, value) in model.symbols.iter().zip(model.symbol_values.iter()) {
            if !symbol.argument_sorts.is_empty() {
                return Err(format!("model function {} is not printed", symbol.name));
            }
            let value = value
                .and_then(|index| model.values.get(usize::try_from(index).ok()?))
                .ok_or_else(|| format!("model symbol {} has no value", symbol.name))?;
            let (sort, text) = match (symbol.result_sort, value) {
                (RealSort::Int, RealEvalValue::Int(value)) => ("Int", integer(value)),
                (RealSort::Real, RealEvalValue::Real(value)) => ("Real", real(value)),
                (RealSort::Boolean, RealEvalValue::Boolean(value)) => ("Bool", value.to_string()),
                _ => {
                    return Err(format!(
                        "model symbol {} has a value of another sort",
                        symbol.name
                    ))
                }
            };
            if symbol
                .name
                .chars()
                .any(|character| character == '|' || character == '\\' || character.is_control())
            {
                return Err(format!("model symbol {} cannot be quoted", symbol.name));
            }
            constants.push((symbol.name.clone(), sort, text));
        }
        Ok(Self {
            constants,
            exceptional: ExceptionalModel::read(model)?,
        })
    }

    /// Adds each declared constant the evaluated model does not cover, at its sort's default value
    /// (`0`, `0.0`, `false`). The live original assertions the lane evaluated name no such constant
    /// (it is reached by no live assertion, or only through a `let` binding no body uses), so any
    /// value keeps them true; the model then defines every declared constant, as the Model
    /// Validation track requires.
    fn complete(mut self, declared: &[(&str, &'static str)]) -> Result<Self, String> {
        let mut named: HashSet<&str> = self
            .constants
            .iter()
            .map(|(name, _, _)| name.as_str())
            .collect();
        let mut defaults = Vec::new();
        for &(name, sort) in declared {
            if !named.insert(name) {
                continue;
            }
            if name
                .chars()
                .any(|character| character == '|' || character == '\\' || character.is_control())
            {
                return Err(format!("model symbol {name} cannot be quoted"));
            }
            let value = match sort {
                "Int" => "0",
                "Real" => "0.0",
                _ => "false",
            };
            defaults.push((name.to_owned(), sort, value.to_owned()));
        }
        self.constants.extend(defaults);
        Ok(self)
    }

    /// The model with `printed`'s constant printed as its text, which is exact where the model's
    /// own value is a rational stand-in; a model without that constant refuses it.
    fn printing(mut self, printed: &Printed) -> Result<Self, String> {
        for (name, text) in std::iter::once((&printed.name, &printed.text))
            .chain(printed.additional.iter().map(|(name, text)| (name, text)))
        {
            let constant = self
                .constants
                .iter_mut()
                .find(|(constant, sort, _)| constant == name && *sort == "Real")
                .ok_or_else(|| format!("model constant {name} to print is absent"))?;
            constant.2.clone_from(text);
        }
        Ok(self)
    }

    pub(in crate::elaboration::real_syntax) fn renamed_constants(
        &self,
        names: &[String],
    ) -> Option<Self> {
        let constants = names
            .iter()
            .enumerate()
            .map(|(id, name)| {
                let (_, sort, value) = self
                    .constants
                    .iter()
                    .find(|(key, _, _)| key == &format!("v{id}"))?;
                Some((name.clone(), *sort, value.clone()))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            constants,
            exceptional: self.exceptional.clone(),
        })
    }

    /// The `get-model` response: one definition per constant.
    pub(crate) fn text(&self) -> String {
        let mut text = String::from("(");
        for (name, sort, value) in &self.constants {
            text.push_str(&format!("\n  (define-fun |{name}| () {sort} {value})"));
        }
        for table in &self.exceptional {
            text.push_str(&format!("\n  {}", table.definition()));
        }
        text.push_str("\n)");
        text
    }

    pub(crate) fn exceptional(&self) -> &[ExceptionalModel] {
        &self.exceptional
    }

    /// The value of the constant `name`, if the model covers it.
    pub(crate) fn value(&self, name: &str) -> Option<&str> {
        self.constants
            .iter()
            .find(|(constant, _, _)| constant == name)
            .map(|(_, _, value)| value.as_str())
    }
}

/// An Int value as SMT-LIB prints it: a numeral, `(- n)` below zero.
pub(super) fn integer(value: &rug::Integer) -> String {
    if *value < 0 {
        format!("(- {})", rug::Integer::from(value.abs_ref()))
    } else {
        value.to_string()
    }
}

/// A Real value as SMT-LIB prints it: a decimal, `(/ n.0 d.0)` off the integers, `(- v)` below
/// zero.
pub(super) fn real(value: &RealRational) -> String {
    let magnitude = rug::Integer::from(value.numerator().abs_ref());
    let text = if *value.denominator() == 1 {
        format!("{magnitude}.0")
    } else {
        format!("(/ {magnitude}.0 {}.0)", value.denominator())
    };
    if *value.numerator() < 0 {
        format!("(- {text})")
    } else {
        text
    }
}

#[cfg(test)]
pub(super) fn print_for_test(form: Node<'_>, text: &mut String) {
    print(form, text);
}

/// Prints `form` as SMT-LIB source the lanes read back to the same form: quoted symbols in bars,
/// strings with their quotes doubled. Iterative, so the nesting depth is not bounded by the stack.
fn print(form: Node<'_>, text: &mut String) {
    enum Step<'a> {
        Form(Node<'a>),
        Close,
    }
    let mut steps = vec![Step::Form(form)];
    while let Some(step) = steps.pop() {
        match step {
            Step::Close => text.push_str(") "),
            Step::Form(node) => match node.kind() {
                NodeKind::Atom(token) => {
                    match token.kind() {
                        TokenKind::QuotedSymbol => {
                            text.push('|');
                            text.push_str(token.text());
                            text.push('|');
                        }
                        TokenKind::String => {
                            text.push('"');
                            text.push_str(&token.text().replace('"', "\"\""));
                            text.push('"');
                        }
                        _ => text.push_str(token.text()),
                    }
                    text.push(' ');
                }
                NodeKind::List(items) => {
                    text.push('(');
                    steps.push(Step::Close);
                    let children: Vec<_> = items.iter().collect();
                    steps.extend(children.into_iter().rev().map(Step::Form));
                }
            },
        }
    }
}

/// The constant `form` declares, if it is `(declare-fun name () S)` or `(declare-const name S)` with
/// `S` one of `Int`, `Real` and `Bool`, with the sort's name.
fn declared_constant(form: Node<'_>) -> Option<(String, &'static str)> {
    fn command(node: &Node<'_>) -> Option<String> {
        match node.kind() {
            NodeKind::Atom(token) if token.kind() == TokenKind::Reserved => {
                Some(token.text().to_owned())
            }
            _ => None,
        }
    }
    let NodeKind::List(items) = form.kind() else {
        return None;
    };
    let items: Vec<_> = items.iter().collect();
    let sort = match (items.first().and_then(command).as_deref(), items.len()) {
        (Some("declare-fun"), 4) => match items[2].kind() {
            NodeKind::List(arguments) if arguments.iter().next().is_none() => symbol(items[3])?,
            _ => return None,
        },
        (Some("declare-const"), 3) => symbol(items[2])?,
        _ => return None,
    };
    let sort = match sort.as_str() {
        "Int" => "Int",
        "Real" => "Real",
        "Bool" => "Bool",
        _ => return None,
    };
    Some((symbol(items[1])?, sort))
}

/// The symbol an atom names, as the reader reads it: a quoted symbol without its bars.
fn symbol(node: Node<'_>) -> Option<String> {
    match node.kind() {
        NodeKind::Atom(token)
            if matches!(
                token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Some(token.text().to_owned())
        }
        _ => None,
    }
}

/// Every distinct symbol `form` names, once each. Iterative, so the nesting depth is not bounded
/// by the stack.
fn named_labels(form: Node<'_>, labels: &mut Vec<String>) {
    let mut nodes = vec![form];
    while let Some(node) = nodes.pop() {
        if let NodeKind::List(items) = node.kind() {
            for (key, value) in items.iter().zip(items.iter().skip(1)) {
                if let NodeKind::Atom(token) = key.kind() {
                    if matches!(token.kind(), TokenKind::Keyword) && token.text() == ":named" {
                        labels.extend(symbol(value));
                    }
                }
            }
            nodes.extend(items.iter());
        }
    }
}

fn symbols(form: Node<'_>, names: &mut Vec<String>) {
    let mut seen = HashSet::new();
    let mut nodes = vec![form];
    while let Some(node) = nodes.pop() {
        match node.kind() {
            NodeKind::Atom(_) => {
                if let Some(name) = symbol(node) {
                    if seen.insert(name.clone()) {
                        names.push(name);
                    }
                }
            }
            NodeKind::List(items) => nodes.extend(items.iter()),
        }
    }
}

fn real_answer(decision: Decision) -> ScriptAnswer {
    match decision {
        Decision::CheckedSat => ScriptAnswer::Sat,
        Decision::CheckedUnsat => ScriptAnswer::Unsat,
        Decision::UncertifiedUnsat => ScriptAnswer::Unsat,
        Decision::Incomplete(reason) => ScriptAnswer::Unknown(format!("incomplete: {reason}")),
        Decision::Refused(reason) => ScriptAnswer::Unknown(format!("refused: {reason}")),
        Decision::Stopped(phase, reason) => {
            ScriptAnswer::Unknown(format!("stopped in {phase:?}: {reason:?}"))
        }
        Decision::Rejected(reason) => {
            ScriptAnswer::Defect(format!("model refused by the evaluation: {reason}"))
        }
    }
}

fn integer_answer(outcome: Outcome) -> ScriptAnswer {
    match outcome {
        Outcome::CheckedSat => ScriptAnswer::Sat,
        Outcome::Unsat => ScriptAnswer::Unsat,
        Outcome::Refused(reason) => ScriptAnswer::Unknown(format!("refused: {reason:?}")),
        Outcome::ReaderRefused { kind, detail } => {
            ScriptAnswer::Unknown(format!("refused: {kind}: {detail}"))
        }
        Outcome::Incomplete { stage, bound } => {
            ScriptAnswer::Unknown(format!("incomplete: {stage} {bound}"))
        }
        Outcome::EvaluationIncomplete(reason) => {
            ScriptAnswer::Unknown(format!("incomplete evaluation: {reason:?}"))
        }
        Outcome::Stopped(reason) => ScriptAnswer::Unknown(format!("stopped: {reason:?}")),
        // A model the evaluation of the originals refused is one of the lane's defects.
        Outcome::Defect(reason) => ScriptAnswer::Defect(reason),
    }
}

#[cfg(test)]
#[path = "script_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "script_full_tests.rs"]
mod full_tests;

#[cfg(test)]
#[path = "script_closed_candidate_tests.rs"]
mod closed_candidate_tests;

#[cfg(test)]
mod refinement_test {
    use std::cell::Cell;
    thread_local! { static UNCERTIFIED: Cell<bool> = const { Cell::new(false) }; }
    pub(crate) fn uncertified() -> bool {
        UNCERTIFIED.with(Cell::get)
    }
    pub(crate) fn with_uncertified<T>(run: impl FnOnce() -> T) -> T {
        struct Restore(bool);
        impl Drop for Restore {
            fn drop(&mut self) {
                UNCERTIFIED.with(|flag| flag.set(self.0));
            }
        }
        let _restore = Restore(UNCERTIFIED.with(|flag| flag.replace(true)));
        run()
    }
}
