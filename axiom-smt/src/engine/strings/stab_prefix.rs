//! Bounded left cancellation before rechecking chain-freeness.
//! Equal variable pieces and equal literal prefixes cancel in the free monoid;
//! memberships and suffixes remain unchanged.

use crate::check_control::CheckControl;
use crate::engine::nfa::{NfaBudget, NfaBuilder, NfaError};
use crate::regular_language::NfaSource;

use super::stab::{Piece, System};

/// Cancels common prefixes without choosing values or dropping unequal pieces.
pub(crate) fn cancel_prefixes(
    system: &System,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<System, NfaError> {
    control.poll().map_err(NfaError::Stopped)?;
    let mut meter = NfaBuilder::with_budget(budget, NfaSource::Mathematical);
    let tick = meter.add_state()?;
    let mut cancelled = system.clone();
    for equation in &mut cancelled.equations {
        loop {
            control.poll().map_err(NfaError::Stopped)?;
            meter.set_start(tick)?;
            match (equation.lhs.first(), equation.rhs.first()) {
                (Some(Piece::Var(left)), Some(Piece::Var(right))) if left == right => {
                    equation.lhs.remove(0);
                    equation.rhs.remove(0);
                }
                (Some(Piece::Lit(left)), Some(Piece::Lit(right))) => {
                    let mut common = 0;
                    for (a, b) in left.iter().zip(right) {
                        control.poll().map_err(NfaError::Stopped)?;
                        meter.set_start(tick)?;
                        if a != b {
                            break;
                        }
                        common += 1;
                    }
                    if common == 0 {
                        break;
                    }
                    for side in [&mut equation.lhs, &mut equation.rhs] {
                        let Some(Piece::Lit(word)) = side.first_mut() else {
                            unreachable!("both first pieces are literal words");
                        };
                        word.drain(..common);
                        if word.is_empty() {
                            side.remove(0);
                        }
                    }
                }
                _ => break,
            }
        }
    }
    Ok(cancelled)
}

#[cfg(test)]
#[path = "stab_prefix_tests.rs"]
mod tests;
