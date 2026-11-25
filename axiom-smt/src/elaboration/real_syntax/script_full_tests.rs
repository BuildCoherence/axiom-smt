use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

#[test]
fn full_integer_source_refusal_is_an_internal_error_without_a_receipt() {
    for source in [
        "(assert missing)",
        "(declare-fun f (Int) Int)(assert (= (f 0) 0))",
    ] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut script = ArithmeticScript::new("QF_LIA").unwrap();
        let mut reader = FormReader::new("test");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            script.command(form);
        }
        let (answer, receipt, support) = script.check_full(control, Rc::new(()));
        assert!(matches!(answer, ScriptAnswer::Defect(_)), "{answer:?}");
        assert!(receipt.is_none());
        assert!(support.is_none());
    }
}
