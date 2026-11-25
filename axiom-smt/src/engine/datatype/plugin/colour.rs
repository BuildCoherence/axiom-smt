//! Decisions that follow a list colouring of a list-colouring script: each coloured base's tester
//! of its colour is offered as the next decision, in the order the colouring pass chose them, so
//! a colouring the pass found is the first descent's.

use super::*;

impl DatatypePlugin {
    /// Offers the first open colour tester as the next decision.
    pub(super) fn colour_hint(&mut self, cx: &mut PluginCtx<'_, '_>) {
        if self.colours.is_none() {
            let colours = match super::super::colouring::colouring(&self.input, cx.check_control())
            {
                Ok(colours) => colours,
                Err(reason) => {
                    self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                    return;
                }
            };
            let bases: FxHashMap<_, _> = self
                .input
                .bases
                .iter()
                .map(|base| (base.id, base))
                .collect();
            let testers = colours
                .into_iter()
                .filter_map(|(term, colour)| {
                    let choice = bases
                        .get(&term)?
                        .choices
                        .iter()
                        .find(|choice| choice.constructor_index == colour)?;
                    Some(self.literal(choice.tester))
                })
                .collect();
            self.colours = Some(testers);
        }
        let testers = self.colours.as_deref().expect("colour testers");
        let Some(offset) = testers[self.colour_next..]
            .iter()
            .position(|&tester| cx.value(tester).is_undef())
        else {
            self.colour_next = testers.len();
            return;
        };
        self.colour_next += offset;
        // A refused hint only leaves the decision to the search.
        let _ = cx.decision_hint(testers[self.colour_next]);
    }
}
