use std::io::{self, Write};

const COMMAND_ERROR: &[u8] = b"(error \"command failed\")\n";

pub(crate) struct CompetitionOutput<W> {
    output: W,
    pending: Vec<u8>,
}

impl<W: Write> CompetitionOutput<W> {
    pub(crate) fn new(output: W) -> Self {
        Self {
            output,
            pending: Vec::new(),
        }
    }
}

impl<W: Write> Write for CompetitionOutput<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.pending.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        let line = if self.pending.starts_with(b"(error ") {
            COMMAND_ERROR
        } else {
            &self.pending
        };
        self.output.write_all(line)?;
        self.pending.clear();
        self.output.flush()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[test]
    fn competition_output_discards_uncommitted_response_on_panic() {
        struct PanicText;
        impl fmt::Display for PanicText {
            fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result {
                panic!("formatting failed");
            }
        }
        let mut bytes = Vec::new();
        let result = catch_unwind(AssertUnwindSafe(|| {
            let mut output = CompetitionOutput::new(&mut bytes);
            writeln!(output, "(partial {PanicText})").unwrap();
            output.flush().unwrap();
        }));
        assert!(result.is_err());
        assert!(bytes.is_empty());
    }

    #[test]
    fn competition_error_text_cannot_echo_status_tokens() {
        for message in [
            "no current sat model",
            ":reason-unknown requires a current unknown result",
            "UnknownAbstractValue",
            "UnknownSymbol(\"unsat\")",
            "sat-unsat-unknown.smt2: malformed input",
            "duplicate symbol SAT",
            "internal solver error: Terminal",
            "session unusable; use (reset)",
        ] {
            let mut bytes = Vec::new();
            let mut output = CompetitionOutput::new(&mut bytes);
            crate::protocol_error(&mut output, message).unwrap();
            assert_eq!(bytes, COMMAND_ERROR);
            let text = String::from_utf8(bytes).unwrap().to_ascii_lowercase();
            for token in ["sat", "unsat", "unknown"] {
                assert!(!text.contains(token), "{message}: {text}");
            }
        }
    }

    #[test]
    fn status_transaction_publishes_one_complete_line_and_flush() {
        #[derive(Default)]
        struct Recorder {
            writes: Vec<Vec<u8>>,
            flushes: usize,
        }
        impl Write for Recorder {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                self.writes.push(bytes.to_vec());
                Ok(bytes.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                self.flushes += 1;
                Ok(())
            }
        }
        use axiom_smt::session::{CheckStatus, UnknownReason};
        for (status, expected) in [
            (CheckStatus::Sat, &b"sat\n"[..]),
            (CheckStatus::Unsat, &b"unsat\n"[..]),
            (
                CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
                &b"unknown\n"[..],
            ),
        ] {
            let mut recorder = Recorder::default();
            crate::status_response(&mut recorder, status).unwrap();
            assert_eq!(recorder.writes, [expected]);
            assert_eq!(recorder.flushes, 1);
            let mut recorder = Recorder::default();
            let mut output = CompetitionOutput::new(&mut recorder);
            crate::status_response(&mut output, status).unwrap();
            assert_eq!(recorder.writes, [expected]);
            assert_eq!(recorder.flushes, 1);
        }
    }
}
