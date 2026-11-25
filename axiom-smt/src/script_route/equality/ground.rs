use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::query::Logic;
use crate::reader::{SExpr, Syntax};
use crate::script_route::{self, ufla, Decision};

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
