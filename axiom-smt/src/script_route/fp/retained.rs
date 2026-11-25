use super::*;
use crate::engine::fp::front::RootCheckpoint;
use crate::session::Session;
use crate::term::Term;

struct Level {
    commands: usize,
    end: RootCheckpoint,
}

pub(super) struct Prepared {
    pub(super) input: Input,
    pub(super) session: Session,
    pub(super) terms: Vec<Term>,
    levels: Vec<Level>,
}

impl Prepared {
    pub(super) fn cold(input: Input, control: &CheckControl) -> Result<Self, String> {
        let (session, terms) = input.blast.lower(&input.roots, control)?;
        Ok(Self {
            input,
            session,
            terms,
            levels: Vec::new(),
        })
    }

    pub(super) fn new(levels: &[Vec<SExpr>], control: &CheckControl) -> Result<Self, String> {
        let mut input = Input::default();
        let mut checkpoints = Vec::new();
        for level in levels {
            for command in level {
                input.command(command, control)?;
            }
            checkpoints.push(Level {
                commands: level.len(),
                end: input.checkpoint(),
            });
        }
        // Declarations and array operators outlive assertion scopes in this private Session.
        let (mut session, terms) = input.blast.prepare(control)?;
        let mut start = RootCheckpoint::default();
        for (index, level) in checkpoints.iter().enumerate() {
            if index != 0 {
                session.push(1).map_err(|e| format!("BV push: {e:?}"))?;
            }
            input.assert_between(start, level.end, &mut session, &terms, control)?;
            start = level.end;
        }
        Ok(Self {
            input,
            session,
            terms,
            levels: checkpoints,
        })
    }

    pub(super) fn append(
        &mut self,
        levels: &[Vec<SExpr>],
        control: &CheckControl,
    ) -> Result<(), String> {
        for (index, level) in levels.iter().enumerate() {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            if index == self.levels.len() {
                self.session
                    .push(1)
                    .map_err(|e| format!("BV push: {e:?}"))?;
                self.levels.push(Level {
                    commands: 0,
                    end: self.input.checkpoint(),
                });
            }
            let previous = &self.levels[index];
            if previous.commands == level.len() {
                continue;
            }
            for command in &level[previous.commands..] {
                self.input.command(command, control)?;
            }
            self.input
                .blast
                .extend(&mut self.session, &mut self.terms, control)?;
            let end = self.input.checkpoint();
            self.input.assert_between(
                previous.end,
                end,
                &mut self.session,
                &self.terms,
                control,
            )?;
            self.levels[index] = Level {
                commands: level.len(),
                end,
            };
        }
        Ok(())
    }

    pub(super) fn pop(&mut self, remaining: usize) -> Result<(), String> {
        if remaining < self.levels.len() {
            self.session
                .pop(self.levels.len() - remaining)
                .map_err(|e| format!("BV pop: {e:?}"))?;
            self.levels.truncate(remaining);
            self.input
                .truncate(self.levels.last().expect("base level").end);
        }
        Ok(())
    }
}
