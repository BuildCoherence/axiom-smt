use super::{Capture, Node, Session};
use axiom_smt::query::Logic;

#[inline(never)]
pub(super) fn select_logic(
    session: &mut Session,
    logic: Logic,
    capture: &mut Option<&mut Capture>,
    form: &Node<'_>,
    before: u64,
) -> Result<(), String> {
    if logic.is_bit_vector() && capture.is_some() {
        if let Some(capture) = capture.as_deref_mut() {
            capture.rejected_dispatch(form, before, "unsupported bit-vector capture");
        }
        return Err("unsupported bit-vector capture".to_owned());
    }
    session
        .set_logic(logic)
        .map_err(|error| format!("{error:?}"))
}
