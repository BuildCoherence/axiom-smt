//! Integer model candidates before the nonlinear lane's full search. A short div/mod probe uses
//! the existing abstraction; the bounded encoding computes every operation exactly, and every
//! candidate passes the originals' independent evaluation. No bit-vector refutation answers a
//! check: the variables of a model may need more bits.

use std::rc::Rc;
use std::time::{Duration, Instant};

use super::file_driver::{read_events, PreparedEvent};
use super::int_lowering::{original::Originals, Failure, Limits, Meter};
use super::RealSyntaxLogic;
use crate::certify::real_eval::{
    evaluate_originals, RealEvalValue, RealEvaluation, RealExceptionalInterpretation,
    RealExceptionalOperator, RealFunctionRow, RealLimits, RealModel, RealNodeKind as K, RealRoots,
    RealSort,
};
use crate::check_control::CheckControl;
use crate::model::FiniteModel;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::Session;
use crate::term::{BitVectorOperator as B, Term};

/// The variable widths searched, smallest first.
const WIDTHS: [u32; 3] = [4, 8, 16];

/// Each width's weight in the search time; time a width leaves unused passes to the next, and a
/// width of weight zero searches only in the time the widths before it leave.
const WIDTH_WEIGHTS: [u32; 3] = [1, 1, 0];

/// The wall time shared by the numeral and bounded-width attempts.
#[allow(clippy::disallowed_methods, reason = "L B068")]
const SEARCH_TIME: Duration = Duration::from_secs(45);

/// Give integer reasoning a turn before a division's bit-vector encoding takes the time share.
#[allow(clippy::disallowed_methods, reason = "L B069")]
const DIVISION_PROBE_TIME: Duration = Duration::from_secs(3);

#[allow(clippy::disallowed_methods, reason = "L B069")]
const NUMERAL_PROBE_TIME: Duration = Duration::from_secs(3);

#[allow(clippy::disallowed_methods, reason = "L B069")]
const LARGE_NUMERAL_ENCODE_TIME: Duration = Duration::from_secs(1);

#[allow(clippy::disallowed_methods, reason = "L B069")]
const WIDE_PROBE_TIME: Duration = Duration::from_secs(6);
const WIDE_PROBE_SYMBOLS: usize = 64;

/// The factor cases' time after the integer widths.
#[allow(clippy::disallowed_methods, reason = "R B072")]
const FACTOR_PROBE_TIME: Duration = Duration::from_secs(3);

/// The factor cover's time before the real cell search. Its linearizations search for models with
/// lazy disequality splits, which often need some seconds where an exhausted unsatisfiable domain
/// gives its time to the next.
#[allow(
    clippy::disallowed_methods,
    reason = "L: fixed factor-cover ceiling; parent deadlines and work limits still apply"
)]
pub(super) const COVER_TIME: Duration = Duration::from_secs(6);

/// The factor cover's time before the integer widths. Termination templates' integer
/// linearizations often need 3-5 s in the narrowest domain, which takes half the cover's time.
#[allow(
    clippy::disallowed_methods,
    reason = "L: fixed integer factor-cover ceiling; parent deadlines and work limits still apply"
)]
const INTEGER_COVER_TIME: Duration = Duration::from_secs(10);

/// The escalated integer refinement's time after the factor cover.
#[allow(
    clippy::disallowed_methods,
    reason = "L: fixed refutation ceiling after the factor cover; parent deadlines and work limits still apply"
)]
const REFUTATION_TIME: Duration = Duration::from_secs(10);

/// The search takes at most this fraction of a check timeout's remaining time.
const TIMEOUT_DIVISOR: u32 = 2;

/// Arithmetic widths over the variable width: an operation whose exact result needs more bits is
/// computed at this multiple with its signed overflow asserted absent.
const ARITHMETIC_FACTOR: u32 = 2;

/// The widest numeral encoded: every operation's width is at most this or the cap.
const NUMERAL_BITS: u32 = 64;

/// What the bounded search answers.
pub(super) enum Bounded {
    Model(RealModel),
    /// The escalated integer refinement refuted the script.
    Unsat,
}

/// A model of `script`, judged on the originals, proposed by integer completion, division
/// abstraction, numeral-sized or bounded-width probes, or linear factor cases; `None` answers nothing.
pub(super) fn search(
    script: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
) -> Option<RealModel> {
    match search_stages(script, logic, control, false)? {
        Bounded::Model(model) => Some(model),
        Bounded::Unsat => None,
    }
}

/// [`search`], which once the factor cover has found no model runs the escalated integer
/// refinement for `REFUTATION_TIME`: termination lassos that the refinement before the search
/// left open often refute with more time, and the cover's models come first.
pub(super) fn search_or_refute(
    script: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
) -> Option<Bounded> {
    search_stages(script, logic, control, true)
}

fn search_stages(
    script: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
    refute: bool,
) -> Option<Bounded> {
    #[allow(clippy::disallowed_methods, reason = "R B071")]
    let started = Instant::now();
    let check_share = control
        .remaining()
        .map(|remaining| remaining / TIMEOUT_DIVISOR);
    let share = check_share.map_or(SEARCH_TIME, |remaining| SEARCH_TIME.min(remaining));
    let originals = read_originals(script, logic, control)?;
    let mut source =
        super::lowering::NonlinearSource::read(script, logic, &originals.symbols, control).ok()?;
    source.matches(&originals, control).ok()?;
    let mut division = false;
    for node in &originals.nodes {
        control.poll().ok()?;
        if matches!(node.kind, K::IntDiv | K::IntMod) {
            division = true;
            break;
        }
    }
    if division {
        let budget = DIVISION_PROBE_TIME.min(share / TIMEOUT_DIVISOR);
        let (answer, model, _) = super::nonlinear_abstraction::check_printed(
            script,
            logic,
            Rc::new(control.within(budget)),
        );
        if answer == super::script::ScriptAnswer::Sat {
            if let Some(model) =
                model.and_then(|model| published(&source.originals, model, control))
            {
                return Some(Bounded::Model(model));
            }
        }
        control.poll().ok()?;
    }
    if let Some(model) =
        super::nonlinear_abstraction::partial_model(&source.originals, true, None, control)
    {
        return published(&source.originals, model, control).map(Bounded::Model);
    }
    #[allow(clippy::disallowed_methods, reason = "R B072")]
    let elapsed = || started.elapsed();
    let remaining = || share.saturating_sub(elapsed());
    // Probe the three-coordinate table before a cover or refinement can
    // exhaust the search share. Every proposal still passes publication.
    let separable = control.within(NUMERAL_PROBE_TIME.min(remaining() / 2));
    if let Some(model) =
        super::nonlinear_abstraction::separable_integer_model(&source.originals, &separable)
    {
        if let Some(model) = published(&source.originals, model, control) {
            return Some(Bounded::Model(model));
        }
    }
    control.poll().ok()?;
    // An exact linearization under small factor domains answers template-coefficient queries
    // before uniform-width encodings, which cannot hold their large linear values.
    let covering = control.within(INTEGER_COVER_TIME.min(remaining()));
    if let Some(model) = super::nonlinear_abstraction::covered_model(&originals, &covering) {
        if let Some(model) = published(&source.originals, model, control) {
            return Some(Bounded::Model(model));
        }
    }
    control.poll().ok()?;
    if refute {
        let refining = Rc::new(control.within(REFUTATION_TIME.min(remaining())));
        match super::nonlinear_abstraction::check_integer_refinement_escalated(
            script, logic, refining,
        ) {
            (super::script::ScriptAnswer::Unsat, _) => {
                control.poll().ok()?;
                return Some(Bounded::Unsat);
            }
            (super::script::ScriptAnswer::Sat, Some(model)) => {
                if let Some(model) = published(&source.originals, model, control) {
                    return Some(Bounded::Model(model));
                }
            }
            _ => {}
        }
        control.poll().ok()?;
    }
    if let Some(model) = numeral_probe(&originals, remaining(), control) {
        if let Some(model) = published(&source.originals, model, control) {
            return Some(Bounded::Model(model));
        }
    }
    for (index, &width) in WIDTHS.iter().enumerate() {
        control.poll().ok()?;
        let left = remaining();
        let weights: u32 = WIDTH_WEIGHTS[index..].iter().sum();
        let time = if weights == 0 {
            left
        } else {
            left * WIDTH_WEIGHTS[index] / weights
        };
        let cap = ARITHMETIC_FACTOR * width;
        let active = control.within(time);
        if let Some(model) = model_at_controlled(&originals, width, cap, &active) {
            return published(&source.originals, model, control).map(Bounded::Model);
        }
        if index == 0 && !division && originals.symbols.len() <= WIDE_PROBE_SYMBOLS {
            let active = control.within(WIDE_PROBE_TIME.min(remaining()));
            let wide = WIDTHS[2];
            if let Some(model) =
                model_at_controlled(&originals, wide, ARITHMETIC_FACTOR * wide, &active)
            {
                if active.poll().is_ok() {
                    if let Some(model) = published(&source.originals, model, control) {
                        return Some(Bounded::Model(model));
                    }
                }
            }
            control.poll().ok()?;
        }
    }
    // Factor cases keep their own slice after the established width attempts have spent theirs.
    let active = control.within(factor_probe_budget(check_share, elapsed()));
    if let Some(model) = super::nonlinear_abstraction::bounded_model(&originals, &active) {
        if let Some(model) = published(&source.originals, model, control) {
            return Some(Bounded::Model(model));
        }
    }
    None
}

fn factor_probe_budget(allowed: Option<Duration>, elapsed: Duration) -> Duration {
    allowed.map_or(FACTOR_PROBE_TIME, |allowed| {
        FACTOR_PROBE_TIME.min(allowed.saturating_sub(elapsed))
    })
}

fn numeral_probe(
    originals: &Originals,
    time: Duration,
    control: &CheckControl,
) -> Option<RealModel> {
    let active = control.within(NUMERAL_PROBE_TIME.min(time));
    let mut width = WIDTHS[0];
    let mut division = false;
    for node in &originals.nodes {
        active.poll().ok()?;
        if node.kind == K::IntNumeral {
            let bits = node
                .constant
                .as_ref()
                .expect("numeral value")
                .numerator()
                .signed_bits()
                .max(1);
            if bits > NUMERAL_BITS {
                return None;
            }
            width = width.max(bits);
        } else if matches!(node.kind, K::IntDiv | K::IntMod) {
            division = true;
        }
    }
    if width == WIDTHS[0] {
        return None;
    }
    let encode_guard = if width > WIDTHS[2] && !division {
        Some(active.within(LARGE_NUMERAL_ENCODE_TIME))
    } else {
        None
    };
    let active = encode_guard.as_ref().unwrap_or(&active);
    loop {
        active.poll().ok()?;
        let model = model_at_controlled(originals, width, ARITHMETIC_FACTOR * width, active);
        active.poll().ok()?;
        if model.is_some() {
            return model;
        }
        if width == NUMERAL_BITS {
            return None;
        }
        width = width.saturating_mul(2).min(NUMERAL_BITS);
    }
}

/// Gives small bounded models more search time before widening after the ordinary routes answer
/// unknown. Only SingleQuery and ModelValidation opt in; every candidate is judged on the originals.
pub(super) fn continue_search(
    script: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
) -> Option<RealModel> {
    let originals = read_originals(script, logic, control)?;
    let mut source =
        super::lowering::NonlinearSource::read(script, logic, &originals.symbols, control).ok()?;
    source.matches(&originals, control).ok()?;
    for (width, seconds) in [
        (4, 60),
        (8, 120),
        (16, 180),
        (20, 240),
        (24, 300),
        (32, 120),
        (64, 0),
    ] {
        control.poll().ok()?;
        let attempt;
        #[allow(clippy::disallowed_methods, reason = "L B079")]
        let active = if seconds != 0 {
            attempt = control.within(Duration::from_secs(seconds));
            &attempt
        } else {
            control
        };
        let model = model_at_controlled(&originals, width, ARITHMETIC_FACTOR * width, active);
        if let Some(model) = model {
            if let Some(model) = published(&source.originals, model, control) {
                return Some(model);
            }
        }
    }
    None
}

pub(super) fn read_originals(
    script: &str,
    logic: RealSyntaxLogic,
    control: &CheckControl,
) -> Option<Originals> {
    let limits = Limits::corpus();
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut originals = Originals::new();
    let events = read_events(
        &mut script.as_bytes(),
        "script",
        logic,
        control,
        limits.work,
        |event, env, defs| {
            if let PreparedEvent::Assertion { ordinal, graph } = event {
                originals.append(&graph, &defs.graph, env, ordinal, &mut meter)?;
            }
            Ok::<(), Failure>(())
        },
    );
    events.result.ok()?;
    Some(originals)
}

/// `model` if the evaluation of the originals judges every assertion true.
fn published(originals: &Originals, model: RealModel, control: &CheckControl) -> Option<RealModel> {
    let limits = Limits::corpus();
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let outcome = evaluate_originals(
        &originals.nodes,
        &roots,
        &model,
        &RealLimits {
            unique_nodes: limits.work,
            rational_bits: limits.bits,
        },
        control,
    );
    match outcome {
        RealEvaluation::Decided(verdict)
            if verdict.first_false.is_none() && verdict.assertions.iter().all(|truth| *truth) =>
        {
            control.poll().ok()?;
            Some(model)
        }
        _ => None,
    }
}

/// A model of the encoding of the originals with variables of `width` signed bits and arithmetic
/// of up to `cap` bits, decoded to their symbols; `None` when there is none, none is found within
/// `timeout`, a numeral is wider than [`NUMERAL_BITS`], a form is outside the encoding, or the
/// session fails.
/// The search stops on the memory pressure and cancellation `control` observes.
#[cfg(test)]
fn model_at(
    originals: &Originals,
    width: u32,
    cap: u32,
    timeout: Option<Duration>,
    control: &CheckControl,
) -> Option<RealModel> {
    model_at_polled(originals, width, cap, control, || Some(()), || timeout)
}

fn model_at_controlled(
    originals: &Originals,
    width: u32,
    cap: u32,
    control: &CheckControl,
) -> Option<RealModel> {
    model_at_polled(
        originals,
        width,
        cap,
        control,
        || control.poll().ok(),
        || control.remaining(),
    )
}

fn model_at_polled(
    originals: &Originals,
    width: u32,
    cap: u32,
    control: &CheckControl,
    mut poll: impl FnMut() -> Option<()>,
    timeout: impl FnOnce() -> Option<Duration>,
) -> Option<RealModel> {
    poll()?;
    let mut encoder = build_encoder(originals, width, cap, control, &mut poll)?;
    let terms = encoder.encode_polled(originals, &mut poll)?;
    for root in &originals.roots {
        poll()?;
        encoder
            .session
            .assert(terms[root.node as usize].0, None)
            .ok()?;
    }
    poll()?;
    let limits = CheckLimits {
        timeout: timeout(),
        cancellation: control.cancellation(),
    };
    let prepared = encoder.session.prepare_controlled_query(&[], limits).ok()?;
    let model = Session::propose_integer_model(prepared).ok()??;
    encoder.decode(originals, &model)
}

fn build_encoder(
    originals: &Originals,
    width: u32,
    cap: u32,
    control: &CheckControl,
    poll: &mut impl FnMut() -> Option<()>,
) -> Option<Encoder> {
    let mut division = false;
    for node in &originals.nodes {
        poll()?;
        if matches!(node.kind, K::IntDiv | K::IntMod) {
            division = true;
            break;
        }
    }
    // Division by zero has arbitrary total values. Its auxiliary domains depend on the
    // legacy operand widths, so preserve the whole established encoding on div/mod sources.
    let widths;
    let offsets;
    if division {
        widths = vec![width; originals.symbols.len()];
        offsets = vec![None; originals.symbols.len()];
    } else {
        let limits = Limits::corpus();
        let mut meter = Meter {
            control,
            used: 0,
            bound: limits.work,
            bits: limits.bits,
        };
        widths =
            super::nonlinear_abstraction::bounded_variable_widths(originals, width, &mut meter)
                .unwrap_or_else(|_| vec![width; originals.symbols.len()]);
        // Bounded unsigned offset terms are only safe where both unconditional bounds exist
        // and the whole range fits the legacy signed probe width, so decline otherwise.
        offsets = super::nonlinear_abstraction::bounded_offsets(originals, width, &mut meter)
            .unwrap_or_else(|_| vec![None; originals.symbols.len()]);
    }
    // Range analysis is optional; its refusal must not swallow a global stop.
    control.poll().ok()?;
    let config = SessionConfig {
        logic: Logic::QfBv,
        ..SessionConfig::default()
    };
    let session = match control.runtime() {
        Some(runtime) => Session::try_with_runtime(config, runtime),
        None => Session::try_with_config(config),
    };
    Some(Encoder {
        session: session.ok()?,
        widths,
        offsets,
        #[cfg(test)]
        fresh_widths: vec![None; originals.symbols.len()],
        cap,
        variables: vec![None; originals.symbols.len()],
        divisions: Vec::new(),
    })
}

/// A term with the width it is computed at; a Boolean term has width zero.
type Operand = (Term, u32);

#[derive(Clone, Copy)]
struct Division {
    numerator: Operand,
    divisor: Operand,
    quotient: Operand,
    remainder: Operand,
}

struct Encoder {
    session: Session,
    widths: Vec<u32>,
    offsets: Vec<Option<(i128, i128)>>,
    #[cfg(test)]
    fresh_widths: Vec<Option<u32>>,
    cap: u32,
    variables: Vec<Option<Term>>,
    divisions: Vec<Division>,
}

#[cfg(test)]
impl Encoder {
    /// The fresh unsigned offset width this symbol was declared at, if the bounded unsigned
    /// offset encoding fired. Unit-internal; exposed only so tests can inspect the actual encoding.
    pub(super) fn fresh_bv_width(&self, symbol: usize) -> Option<u32> {
        self.fresh_widths[symbol]
    }
}

impl Encoder {
    /// The term of every original node.
    fn encode_polled(
        &mut self,
        originals: &Originals,
        mut poll: impl FnMut() -> Option<()>,
    ) -> Option<Vec<Operand>> {
        let mut terms: Vec<Operand> = Vec::with_capacity(originals.nodes.len());
        for node in &originals.nodes {
            poll()?;
            let args: Vec<Operand> = node.args.iter().map(|&id| terms[id as usize]).collect();
            let term = match node.kind {
                K::Variable(symbol) => self.variable(symbol, node.sort)?,
                K::IntNumeral => {
                    let value = node.constant.as_ref().expect("numeral value").numerator();
                    let width = value.signed_bits().max(1);
                    if width > NUMERAL_BITS {
                        return None;
                    }
                    let bits = value.clone().keep_bits(width);
                    (
                        self.session
                            .bit_vector_literal(&bits.to_string(), width)
                            .ok()?,
                        width,
                    )
                }
                K::BoolLiteral(value) => (self.session.bool_const(value).ok()?, 0),
                K::UnaryMinus => self.arithmetic(B::Negate, &args)?,
                K::Add => self.fold(B::Add, &args)?,
                K::Sub => self.fold(B::Subtract, &args)?,
                K::Mul => self.fold(B::Multiply, &args)?,
                K::IntDiv | K::IntMod => self.division(&args, node.kind == K::IntDiv)?,
                K::LessThan => self.chain(B::Slt, &args)?,
                K::LessEqual => self.chain(B::Sle, &args)?,
                K::GreaterThan => self.chain(B::Sgt, &args)?,
                K::GreaterEqual => self.chain(B::Sge, &args)?,
                K::Equal => self.equal(&args)?,
                K::Distinct => self.distinct(&args)?,
                K::Itte => {
                    let branches = self.common(&args[1..])?;
                    let width = args[1].1.max(args[2].1);
                    let terms = [args[0].0, branches[0], branches[1]];
                    (self.session.bit_vector_apply(B::Ite, &terms).ok()?, width)
                }
                K::Not => (self.session.bit_vector_apply(B::Not, &[args[0].0]).ok()?, 0),
                K::And => self.boolean(B::And, &args)?,
                K::Or => self.boolean(B::Or, &args)?,
                K::Xor => self.boolean(B::Xor, &args)?,
                K::Implies => self.boolean(B::Implies, &args)?,
                _ => return None,
            };
            terms.push(term);
        }
        Some(terms)
    }

    fn variable(&mut self, symbol: u32, sort: RealSort) -> Option<Operand> {
        let width = if sort == RealSort::Boolean {
            0
        } else {
            self.widths[symbol as usize]
        };
        if let Some(term) = self.variables[symbol as usize] {
            return Some((term, width));
        }
        // A symbol with both unconditional integer bounds whose whole range fits the legacy
        // signed probe width is encoded with a bounded unsigned offset: a fresh bv of the
        // minimum width holding every value in the range, with the signed `unsigned offset +
        // low` term stored so the downstream widths, caps, overflow guards and decode stay
        // exactly as they are. Strictly this takes nothing from the legacy term.
        if sort == RealSort::Int {
            if let Some((low, high)) = self.offsets[symbol as usize] {
                let span = high.checked_sub(low)?.checked_add(1)?;
                let fresh_bits = super::nonlinear_abstraction::unsigned_offset_width(span);
                if fresh_bits <= width {
                    #[cfg(test)]
                    {
                        self.fresh_widths[symbol as usize] = Some(fresh_bits);
                    }
                    let fresh_sort = self.session.bit_vector_sort(fresh_bits).ok()?;
                    let declaration = self
                        .session
                        .declare(format!("v{symbol}"), &[], fresh_sort)
                        .ok()?;
                    let mut fresh = self.session.apply(declaration, &[]).ok()?;
                    if fresh_bits < width {
                        fresh = self
                            .session
                            .bit_vector_apply(B::ZeroExtend(width - fresh_bits), &[fresh])
                            .ok()?;
                    }
                    let decimal = rug::Integer::from(low).keep_bits(width).to_string();
                    let literal = self.session.bit_vector_literal(&decimal, width).ok()?;
                    let term = self
                        .session
                        .bit_vector_apply(B::Add, &[fresh, literal])
                        .ok()?;
                    self.variables[symbol as usize] = Some(term);
                    return Some((term, width));
                }
            }
        }
        let sort = match sort {
            RealSort::Boolean => self.session.bool_sort(),
            RealSort::Int => self.session.bit_vector_sort(width).ok()?,
            _ => return None,
        };
        let declaration = self.session.declare(format!("v{symbol}"), &[], sort).ok()?;
        let term = self.session.apply(declaration, &[]).ok()?;
        self.variables[symbol as usize] = Some(term);
        Some((term, width))
    }

    fn widened(&mut self, (term, width): Operand, to: u32) -> Option<Term> {
        if width == to {
            return Some(term);
        }
        self.session
            .bit_vector_apply(B::SignExtend(to - width), &[term])
            .ok()
    }

    /// The operands at their widest width.
    fn common(&mut self, args: &[Operand]) -> Option<Vec<Term>> {
        let width = args.iter().map(|&(_, width)| width).max().unwrap_or(0);
        args.iter()
            .map(|&operand| self.widened(operand, width))
            .collect()
    }

    fn fold(&mut self, operator: B, args: &[Operand]) -> Option<Operand> {
        let mut result = args[0];
        for &next in &args[1..] {
            result = self.arithmetic(operator, &[result, next])?;
        }
        Some(result)
    }

    /// `operator` on one or two operands at the width its exact result needs, or at the cap with
    /// its signed overflow asserted absent.
    fn arithmetic(&mut self, operator: B, args: &[Operand]) -> Option<Operand> {
        let widest = args.iter().map(|&(_, width)| width).max().unwrap_or(0);
        let exact = match operator {
            B::Multiply => args.iter().map(|&(_, width)| width).sum(),
            _ => widest + 1,
        };
        let width = exact.min(self.cap.max(widest));
        let terms = args
            .iter()
            .map(|&operand| self.widened(operand, width))
            .collect::<Option<Vec<_>>>()?;
        if width < exact {
            let overflow = match operator {
                B::Negate => B::Nego,
                B::Add => B::Saddo,
                B::Subtract => B::Ssubo,
                _ => B::Smulo,
            };
            let overflows = self.session.bit_vector_apply(overflow, &terms).ok()?;
            let absent = self.session.bit_vector_apply(B::Not, &[overflows]).ok()?;
            self.session.assert(absent, None).ok()?;
        }
        Some((self.session.bit_vector_apply(operator, &terms).ok()?, width))
    }

    fn division(&mut self, args: &[Operand], quotient: bool) -> Option<Operand> {
        let numerator = args[0];
        let divisor = args[1];
        if let Some(pair) = self
            .divisions
            .iter()
            .find(|pair| pair.numerator == numerator && pair.divisor == divisor)
        {
            return Some(if quotient {
                pair.quotient
            } else {
                pair.remainder
            });
        }
        // The extra sign bit represents abs(MIN) and MIN / -1 without wrapping.
        let width = numerator.1.max(divisor.1) + 1;
        let sort = self.session.bit_vector_sort(width).ok()?;
        let mut fresh = |name: &str| {
            let declaration = self
                .session
                .declare(format!("{name}{}", self.divisions.len()), &[], sort)
                .ok()?;
            Some((self.session.apply(declaration, &[]).ok()?, width))
        };
        let q = fresh("q")?;
        let r = fresh("r")?;
        let d = self.widened(divisor, width)?;
        let zero = (self.session.bit_vector_literal("0", width).ok()?, width);
        let is_zero = self.equal(&[divisor, zero])?;
        let negative = self.session.bit_vector_apply(B::Slt, &[d, zero.0]).ok()?;
        let negated = self.session.bit_vector_apply(B::Negate, &[d]).ok()?;
        let absolute = self
            .session
            .bit_vector_apply(B::Ite, &[negative, negated, d])
            .ok()?;
        let lower = self.session.bit_vector_apply(B::Sge, &[r.0, zero.0]).ok()?;
        let upper = self
            .session
            .bit_vector_apply(B::Slt, &[r.0, absolute])
            .ok()?;
        let product = self.arithmetic(B::Multiply, &[q, (d, width)])?;
        let sum = self.arithmetic(B::Add, &[product, r])?;
        let equation = self.equal(&[numerator, sum])?;
        let relation = self.boolean(B::And, &[(lower, 0), (upper, 0), equation])?;
        let guarded = self.boolean(B::Or, &[is_zero, relation])?;
        self.session.assert(guarded.0, None).ok()?;
        for index in 0..self.divisions.len() {
            let previous = self.divisions[index];
            let same_numerator = self.equal(&[numerator, previous.numerator])?;
            let previous_zero = self.equal(&[previous.divisor, zero])?;
            let condition = self.boolean(B::And, &[is_zero, previous_zero, same_numerator])?;
            let same_q = self.equal(&[q, previous.quotient])?;
            let same_r = self.equal(&[r, previous.remainder])?;
            let agreement = self.boolean(B::And, &[same_q, same_r])?;
            let congruence = self.boolean(B::Implies, &[condition, agreement])?;
            self.session.assert(congruence.0, None).ok()?;
        }
        self.divisions.push(Division {
            numerator,
            divisor,
            quotient: q,
            remainder: r,
        });
        Some(if quotient { q } else { r })
    }

    /// `comparison` of each operand with the next, conjoined.
    fn chain(&mut self, comparison: B, args: &[Operand]) -> Option<Operand> {
        let mut links = Vec::with_capacity(args.len() - 1);
        for pair in args.windows(2) {
            let terms = self.common(pair)?;
            links.push(self.session.bit_vector_apply(comparison, &terms).ok()?);
        }
        self.boolean(
            B::And,
            &links.into_iter().map(|term| (term, 0)).collect::<Vec<_>>(),
        )
    }

    /// Equality of every operand at their widest width.
    fn equal(&mut self, args: &[Operand]) -> Option<Operand> {
        let terms = self.common(args)?;
        Some((self.session.bit_vector_apply(B::Equal, &terms).ok()?, 0))
    }

    /// Every pair of operands unequal at their widest width.
    fn distinct(&mut self, args: &[Operand]) -> Option<Operand> {
        let terms = self.common(args)?;
        let mut unequal = Vec::new();
        for (index, &left) in terms.iter().enumerate() {
            for &right in &terms[index + 1..] {
                let equal = self
                    .session
                    .bit_vector_apply(B::Equal, &[left, right])
                    .ok()?;
                unequal.push((self.session.bit_vector_apply(B::Not, &[equal]).ok()?, 0));
            }
        }
        self.boolean(B::And, &unequal)
    }

    fn boolean(&mut self, operator: B, args: &[Operand]) -> Option<Operand> {
        if let [only] = args {
            return Some(*only);
        }
        let terms: Vec<Term> = args.iter().map(|&(term, _)| term).collect();
        Some((self.session.bit_vector_apply(operator, &terms).ok()?, 0))
    }

    /// The originals' symbols at their values in the captured model; a symbol no node reads is
    /// zero or false.
    fn decode(&self, originals: &Originals, model: &FiniteModel) -> Option<RealModel> {
        let mut values = Vec::with_capacity(originals.symbols.len());
        for ((symbol, variable), &width) in originals
            .symbols
            .iter()
            .zip(&self.variables)
            .zip(&self.widths)
        {
            let value = match (symbol.result_sort, variable) {
                (RealSort::Boolean, None) => RealEvalValue::Boolean(false),
                (RealSort::Int, None) => RealEvalValue::Int(0.into()),
                (RealSort::Boolean, Some(term)) => {
                    let value =
                        crate::model_eval::evaluate_current_term(model, &self.session, *term)
                            .ok()?;
                    RealEvalValue::Boolean(value.as_bool()?)
                }
                (_, Some(term)) => {
                    let value =
                        crate::model_eval::evaluate_current_term(model, &self.session, *term)
                            .ok()?;
                    let value = model.bit_vector_text(value).ok()??;
                    RealEvalValue::Int(signed(&value, width)?)
                }
                _ => return None,
            };
            values.push(value);
        }
        #[cfg(test)]
        tests::fault_decode(&mut values);
        let mut tables: Vec<(RealExceptionalOperator, Vec<(rug::Integer, rug::Integer)>)> =
            Vec::new();
        for pair in &self.divisions {
            if !self.integer_value(pair.divisor, model)?.is_zero() {
                continue;
            }
            let numerator = self.integer_value(pair.numerator, model)?;
            for (operator, term) in [
                (RealExceptionalOperator::IntegerDivision, pair.quotient),
                (RealExceptionalOperator::IntegerModulus, pair.remainder),
            ] {
                let result = self.integer_value(term, model)?;
                let index = tables
                    .iter()
                    .position(|(key, _)| *key == operator)
                    .unwrap_or_else(|| {
                        tables.push((operator, Vec::new()));
                        tables.len() - 1
                    });
                let rows = &mut tables[index].1;
                if let Some((_, previous)) = rows.iter().find(|(key, _)| *key == numerator) {
                    if *previous != result {
                        return None;
                    }
                } else {
                    rows.push((numerator.clone(), result));
                }
            }
        }
        let mut exceptional = Vec::new();
        for (operator, rows) in tables {
            let mut add = |value| {
                let index = values.len() as u32;
                values.push(RealEvalValue::Int(value));
                index
            };
            let rows = rows
                .into_iter()
                .map(|(key, result)| RealFunctionRow {
                    arguments: vec![add(key)].into(),
                    result: add(result),
                })
                .collect();
            exceptional.push(RealExceptionalInterpretation {
                operator,
                rows,
                default: add(0.into()),
            });
        }
        Some(RealModel {
            symbols: originals.symbols.clone().into(),
            symbol_values: (0..originals.symbols.len())
                .map(|id| Some(id as u32))
                .collect(),
            values: values.into(),
            interpretations: vec![None; originals.symbols.len()].into(),
            exceptional: exceptional.into(),
        })
    }

    fn integer_value(&self, (term, width): Operand, model: &FiniteModel) -> Option<rug::Integer> {
        let value = crate::model_eval::evaluate_current_term(model, &self.session, term).ok()?;
        let value = model.bit_vector_text(value).ok()??;
        signed(&value, width)
    }
}

/// The signed value of a `#b` literal of `width` bits.
fn signed(text: &str, width: u32) -> Option<rug::Integer> {
    let digits = text
        .strip_prefix("#b")
        .filter(|digits| digits.len() == width as usize)?;
    let value = rug::Integer::from_str_radix(digits, 2).ok()?;
    Some(if value.get_bit(width - 1) {
        value - (rug::Integer::from(1) << width)
    } else {
        value
    })
}

#[cfg(test)]
#[path = "nonlinear_bounded_tests.rs"]
mod tests;
