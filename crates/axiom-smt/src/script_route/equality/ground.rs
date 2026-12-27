use std::rc::Rc;

use super::input::Family;
use crate::check_control::CheckControl;
use crate::query::Logic;
use crate::reader::{SExpr, Syntax};
use crate::script_route::{self, ufla, Decision};

/// Once both equality readers have checked the script, a refutation of any
/// closed subset of its assertions suffices. A model of that subset says
/// nothing about the assertions left out.
pub(super) fn refute_fragment(
    logic: &str,
    source: &super::source::Snapshot,
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> super::Result<bool> {
    if !logic.contains("BV") && !logic.contains("FP") {
        return Ok(false);
    }
    #[allow(
        clippy::disallowed_methods,
        reason = "L: bound the untimed fragment probe, otherwise reserve most of the caller's time for equality"
    )]
    let bounded = match control.remaining() {
        Some(time) => control.within(time / 4),
        // As in the quantified FP route, allow for the cost of exact circuits.
        None if logic.contains("FP") => control.within(std::time::Duration::from_secs(5)),
        None => control.within(std::time::Duration::from_secs(1)),
    };
    let result = (|| -> super::Result<bool> {
        let comparisons = |family: Family| -> super::Result<bool> {
            let trial = bounded.within_work(1 << 19);
            let trial = match bounded.remaining() {
                Some(time) => trial.within(time / 12),
                None => trial,
            };
            let refuted = family.refute_comparisons(source, &trial).unwrap_or(false);
            bounded
                .propagate_stop(&trial)
                .map_err(|stop| format!("stopped: {stop:?}"))?;
            super::poll(&bounded)?;
            Ok(refuted)
        };
        if logic.contains("BV") {
            if comparisons(Family::Word)? {
                return Ok(true);
            }
            if let Some((commands, quantified)) = Family::Word.commands(source, levels, &bounded)? {
                let logic = if quantified { Logic::Bv } else { Logic::QfBv };
                if matches!(
                    ufla::native_ground(&commands, logic, &bounded),
                    Ok(Decision::Unsat)
                ) {
                    return Ok(true);
                }
            }
        }
        if logic.contains("FP") {
            use crate::certify::fp::quantified;
            if comparisons(Family::Float)? {
                return Ok(true);
            }
            let probe = |commands: &[&SExpr], applications: bool| -> super::Result<bool> {
                let (work, divisor) = if applications {
                    (1 << 23, 3)
                } else {
                    (1 << 21, 8)
                };
                let trial = bounded.within_work(work);
                let trial = match bounded.remaining() {
                    Some(time) => trial.within(time / divisor),
                    None => trial,
                };
                let refuted = if applications {
                    quantified::refute_applications(commands, &trial)
                } else {
                    quantified::refute_witnesses(commands, &trial)
                };
                bounded
                    .propagate_stop(&trial)
                    .map_err(|stop| format!("stopped: {stop:?}"))?;
                super::poll(&bounded)?;
                Ok(refuted.unwrap_or(false))
            };
            if let Some((commands, _)) =
                Family::FloatApplications.commands(source, levels, &bounded)?
            {
                if probe(&commands, true)? {
                    return Ok(true);
                }
            }
            if let Some((commands, quantified)) =
                Family::Float.commands(source, levels, &bounded)?
            {
                if quantified && probe(&commands, false)? {
                    return Ok(true);
                }
                for exact in [false, true] {
                    if quantified::refute(&commands, &bounded, exact).unwrap_or(false)
                        || quantified::refute_reflected(&commands, &bounded, exact).unwrap_or(false)
                    {
                        return Ok(true);
                    }
                    super::poll(&bounded)?;
                }
            }
        }
        Ok(false)
    })();
    control
        .propagate_stop(&bounded)
        .map_err(|stop| format!("stopped: {stop:?}"))?;
    super::poll(control)?;
    Ok(matches!(result, Ok(true)))
}

/// A wider logic uses only the vocabulary its existing ground lane independently admits.
fn lane(logic: &str) -> Option<&'static str> {
    match logic {
        "ABV" => Some("QF_ABV"),
        "AUFLIA" => Some("QF_AUFLIA"),
        "AUFNIA" => Some("QF_AUFNIA"),
        "UFDT" => Some("QF_UFDT"),
        "UFDTLIA" => Some("QF_UFDTLIA"),
        "UFDTLIRA" => Some("QF_UFDTLIRA"),
        "UFBVDT" | "UFBVDTLIA" | "UFBVDTNIA" | "UFBVDTNIRA" => Some("QF_UFBVDT"),
        "UFBVLIA" => Some("QF_UFBVLIA"),
        "AUFBVDTLIA" => Some("QF_AUFBVLIA"),
        "AUFBVDTNIA" | "AUFBVDTNIRA" => Some("QF_AUFBVNIA"),
        _ => None,
    }
}

pub(super) fn check(
    logic: &str,
    levels: &[Vec<SExpr>],
    control: Rc<CheckControl>,
) -> Result<Option<Decision>, String> {
    let lane = lane(logic);
    if lane.is_none()
        && !matches!(
            logic,
            "AUFLIRA" | "UFNIRA" | "UFDTNIRA" | "AUFDTLIA" | "AUFDTLIRA" | "AUFDTNIRA"
        )
    {
        return Ok(None);
    }
    let Some(commands) = ufla::ground_commands(levels, &control)? else {
        return Ok(None);
    };
    let Some(lane) = lane else {
        // With no retained command, the empty native model has no theory obligations.
        return if commands.is_empty() {
            ufla::native_ground(&commands, Logic::QfUf, &control).map(Some)
        } else {
            Ok(None)
        };
    };
    if lane == "QF_ABV" {
        return ufla::native_ground(&commands, Logic::QfAbv, &control).map(Some);
    }
    let mut driver = script_route::driver(lane).ok_or("missing ground driver")?;
    for command in commands {
        control
            .poll()
            .map_err(|stop| format!("stopped: {stop:?}"))?;
        let syntax = Syntax::from_tree(command);
        driver.command(syntax.root(), &control)?;
    }
    driver.check(control).map(Some)
}
