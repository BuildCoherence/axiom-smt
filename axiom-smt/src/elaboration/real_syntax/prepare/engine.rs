use super::super::atoms::prepare_atom;
use super::super::model::*;
use super::{error, lets, LocalEnv};
use crate::check_control::CheckControl;
use crate::reader::{Node, Shape, Syntax, TokenKind};
use std::sync::Arc;

#[derive(Clone, Copy)]
pub(in super::super) struct PreparationMode<'a> {
    pub(in super::super) definitions: Option<&'a DefinitionSet>,
    pub(in super::super) template: bool,
    pub(in super::super) quantified: bool,
    pub(in super::super) definition_limit: usize,
    pub(in super::super) difference:
        Option<&'a std::cell::RefCell<super::super::difference::DifferenceCache>>,
}
#[derive(Clone)]
enum Frame {
    Apply {
        form: usize,
        operator: RealSyntaxOperator,
        count: usize,
        next: usize,
        left: usize,
    },
    Let {
        form: usize,
        pair: usize,
        left: usize,
        count: usize,
        body: usize,
    },
    LetBody {
        count: usize,
    },
    Quantifier {
        form: usize,
        count: usize,
        universal: bool,
    },
    Annotation {
        form: usize,
        named: bool,
        operands: Vec<usize>,
        body: Option<usize>,
    },
}
enum Unwound {
    Descend(usize),
    Done(usize),
}
/// The explicit stacks of one preparation walk over a syntax tree.
struct Walk<'a> {
    syntax: &'a Syntax,
    env: &'a RealSyntaxEnvironment,
    local: &'a mut LocalEnv,
    nodes: &'a mut Vec<PreparedRealSyntaxNode>,
    control: &'a CheckControl,
    node_budget: usize,
    mode: PreparationMode<'a>,
    results: Vec<usize>,
    frames: Vec<Frame>,
    named_boundaries: Vec<usize>,
}
impl Walk<'_> {
    fn finish(&mut self, id: usize, at: Node<'_>) -> Result<(), RealSyntaxOutcome> {
        super::super::definitions::finish_node(
            id,
            self.env,
            self.nodes,
            self.mode,
            self.control,
            self.node_budget,
            at,
        )
    }
    fn charge(&self) -> Result<(), RealSyntaxOutcome> {
        if self.nodes.len() >= self.node_budget {
            return Err(RealSyntaxOutcome::Incomplete {
                bound: self.node_budget,
            });
        }
        self.control.poll().map_err(RealSyntaxOutcome::Stopped)
    }
    fn atom(&mut self, index: usize) -> Result<(), RealSyntaxOutcome> {
        let token = self.syntax.token(index);
        if let Some(&boundary) = self.named_boundaries.last() {
            if matches!(
                token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) && self
                .local
                .binding_index(token.text())
                .is_some_and(|index| index < boundary)
            {
                return Err(error(
                    token.node(),
                    RealSyntaxErrorKind::MalformedDefinition {
                        name: Arc::from(token.text()),
                    },
                ));
            }
        }
        let id = if self.mode.quantified
            && matches!(
                token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) {
            if let Some((id, depth)) = self.local.quantified_binding(token.text()) {
                super::quantifiers::lift(
                    id,
                    self.local.quantifier_depth - depth,
                    self.nodes,
                    self.control,
                    self.node_budget,
                )?
            } else {
                prepare_atom(&token, self.local, self.env, self.nodes)?
            }
        } else {
            prepare_atom(&token, self.local, self.env, self.nodes)?
        };
        super::super::applications::check_reference(
            id,
            self.nodes,
            self.mode.definition_limit,
            token.node(),
        )?;
        self.finish(id, token.node())?;
        self.results.push(id);
        Ok(())
    }
    /// Opens a list form; returns the next index to visit, or `None` when the form is complete.
    fn open(&mut self, index: usize, count: usize) -> Result<Option<usize>, RealSyntaxOutcome> {
        let form = self.syntax.node(index);
        if count == 0 {
            return Err(error(form, RealSyntaxErrorKind::NonSymbolHead));
        }
        if matches!(
            self.syntax.shape(index + 1),
            Shape::Atom(TokenKind::Reserved, "let")
        ) {
            let (pair, count, body) = lets::validate_let(form)?;
            self.frames.push(Frame::Let {
                form: index,
                pair,
                left: count - 1,
                count,
                body,
            });
            return Ok(Some(pair + 2));
        }
        if self.mode.quantified || self.env.validation_only {
            if let Shape::Atom(TokenKind::Reserved, quantifier @ ("forall" | "exists")) =
                self.syntax.shape(index + 1)
            {
                return self.open_quantifier(form, quantifier == "forall");
            }
        }
        let qualified = if self.env.logic.is_integer() {
            super::super::heads::bare_qualified(form, self.env, self.local, self.nodes)?
        } else {
            None
        };
        if let Some(id) = qualified {
            self.finish(id, form)?;
            self.results.push(id);
            return Ok(None);
        }
        if super::super::heads::is_annotation(form) {
            let mut operands =
                super::super::heads::annotation_operands(form, self.allow_patterns())?;
            let body = operands.remove(0);
            operands.reverse();
            let named = super::super::heads::has_named_attribute(form);
            if named {
                self.named_boundaries.push(self.local.depth());
            }
            self.frames.push(Frame::Annotation {
                form: index,
                named,
                operands,
                body: None,
            });
            return Ok(Some(body));
        }
        let (operator, operand_count, first_operand) = super::super::heads::application(
            form,
            self.env,
            self.local,
            self.mode.definition_limit,
        )?;
        let next_operand = if operand_count > 1 {
            self.syntax.node(first_operand).following().index()
        } else {
            0
        };
        self.frames.push(Frame::Apply {
            form: index,
            operator,
            count: operand_count,
            next: next_operand,
            left: operand_count.saturating_sub(1),
        });
        Ok((operand_count > 0).then_some(first_operand))
    }
    fn open_quantifier(
        &mut self,
        form: Node<'_>,
        universal: bool,
    ) -> Result<Option<usize>, RealSyntaxOutcome> {
        let (binders, body) = super::quantifiers::binders(form, self.env)?;
        let count = binders.len();
        self.local.quantifier_depth += count;
        for (position, (name, sort)) in binders.into_iter().enumerate() {
            self.charge()?;
            let id = self.nodes.len();
            let node = if self.mode.quantified {
                PreparedRealSyntaxNode::Bound {
                    index: count - position - 1,
                    sort,
                }
            } else {
                PreparedRealSyntaxNode::Argument {
                    index: self.local.depth(),
                    sort,
                }
            };
            self.nodes.push(node);
            self.local.push(name, id);
        }
        self.frames.push(Frame::Quantifier {
            form: form.index(),
            count,
            universal,
        });
        Ok(Some(body))
    }
    fn apply(
        &mut self,
        form: usize,
        operator: RealSyntaxOperator,
        count: usize,
    ) -> Result<(), RealSyntaxOutcome> {
        let first = self.results.len() - count;
        let child_ids: Vec<usize> = self.results[first..first + count].to_vec();
        self.charge()?;
        let id = super::super::applications::combine(
            self.syntax,
            form,
            operator,
            child_ids,
            self.env,
            self.nodes,
            self.mode.template,
        )?;
        self.finish(id, self.syntax.node(form))?;
        self.results.truncate(first);
        self.results.push(id);
        Ok(())
    }
    fn bind(&mut self, form: usize, count: usize, body: usize) -> usize {
        let first = self.results.len() - count;
        for (name, &value) in lets::let_names(self.syntax.node(form)).zip(&self.results[first..]) {
            self.local.push(name, value);
        }
        self.results.truncate(first);
        self.frames.push(Frame::LetBody { count });
        body
    }
    fn allow_patterns(&self) -> bool {
        self.env.quantified_annotations || (self.mode.quantified && self.env.logic.has_uf())
    }
    fn annotate(
        &mut self,
        form: usize,
        named: bool,
        child: usize,
    ) -> Result<(), RealSyntaxOutcome> {
        if named {
            self.named_boundaries.pop();
        }
        self.control.poll().map_err(RealSyntaxOutcome::Stopped)?;
        if self.nodes.len() >= self.node_budget {
            return Err(RealSyntaxOutcome::Incomplete {
                bound: self.node_budget,
            });
        }
        let attributes = super::super::heads::annotation_attributes(
            self.syntax.node(form),
            self.allow_patterns(),
        )?;
        let id = self.nodes.len();
        let (sort, constant) = (self.nodes[child].sort(), self.nodes[child].constant());
        self.nodes.push(PreparedRealSyntaxNode::Annotated {
            children: vec![child],
            sort,
            constant,
            attributes,
        });
        self.results.push(id);
        Ok(())
    }
    /// Closes completed frames until one names a form to visit or the root is done.
    fn unwind(&mut self) -> Result<Unwound, RealSyntaxOutcome> {
        while let Some(top) = self.frames.pop() {
            match top {
                Frame::Apply {
                    left: 0,
                    form,
                    operator,
                    count,
                    ..
                } => self.apply(form, operator, count)?,
                Frame::Apply {
                    left,
                    form,
                    operator,
                    count,
                    next,
                } => {
                    let remaining = left - 1;
                    let next_next = if remaining > 0 {
                        self.syntax.node(next).following().index()
                    } else {
                        0
                    };
                    self.frames.push(Frame::Apply {
                        form,
                        operator,
                        count,
                        next: next_next,
                        left: remaining,
                    });
                    return Ok(Unwound::Descend(next));
                }
                Frame::Let {
                    left: 0,
                    form,
                    count,
                    body,
                    ..
                } => return Ok(Unwound::Descend(self.bind(form, count, body))),
                Frame::Let {
                    left,
                    form,
                    pair,
                    count,
                    body,
                } => {
                    let next_pair = self.syntax.node(pair).following().index();
                    self.frames.push(Frame::Let {
                        form,
                        pair: next_pair,
                        left: left - 1,
                        count,
                        body,
                    });
                    return Ok(Unwound::Descend(next_pair + 2));
                }
                Frame::Quantifier {
                    form,
                    count,
                    universal,
                } => {
                    self.local.pop_count(count);
                    self.local.quantifier_depth -= count;
                    let body = self.results.pop().expect("quantifier body");
                    let found = self.nodes[body].sort();
                    if found != RealSyntaxSort::Boolean {
                        return Err(error(
                            self.syntax.node(form),
                            RealSyntaxErrorKind::SortMismatch {
                                expected: RealSyntaxSort::Boolean,
                                found,
                            },
                        ));
                    }
                    if self.mode.quantified {
                        self.charge()?;
                        let (binders, _) =
                            super::quantifiers::binders(self.syntax.node(form), self.env)?;
                        let id = self.nodes.len();
                        self.nodes.push(PreparedRealSyntaxNode::Quantifier {
                            universal,
                            binders,
                            children: vec![body],
                        });
                        self.results.push(id);
                    } else {
                        self.results.push(body);
                    }
                }
                Frame::Annotation {
                    form,
                    named,
                    mut operands,
                    body,
                } => {
                    let result = self.results.pop().expect("annotation operand");
                    let body = body.unwrap_or(result);
                    if let Some(next) = operands.pop() {
                        self.frames.push(Frame::Annotation {
                            form,
                            named,
                            operands,
                            body: Some(body),
                        });
                        return Ok(Unwound::Descend(next));
                    }
                    self.annotate(form, named, body)?;
                }
                Frame::LetBody { count } => self.local.pop_count(count),
            }
        }
        Ok(Unwound::Done(self.results.pop().expect("one root result")))
    }
}
pub(in super::super) fn prepare_into_shared(
    root: Node<'_>,
    env: &RealSyntaxEnvironment,
    local: &mut LocalEnv,
    nodes: &mut Vec<PreparedRealSyntaxNode>,
    control: &CheckControl,
    node_budget: usize,
    mode: PreparationMode<'_>,
) -> Result<usize, RealSyntaxOutcome> {
    let syntax = root.syntax();
    let mut walk = Walk {
        syntax,
        env,
        local,
        nodes,
        control,
        node_budget,
        mode,
        results: Vec::new(),
        frames: Vec::new(),
        named_boundaries: Vec::new(),
    };
    let mut index = root.index();
    loop {
        control.poll().map_err(RealSyntaxOutcome::Stopped)?;
        if !env.logic.is_integer() && walk.nodes.len() >= node_budget {
            return Err(RealSyntaxOutcome::Incomplete { bound: node_budget });
        }
        let next = match syntax.shape(index) {
            Shape::Atom(..) => {
                walk.atom(index)?;
                None
            }
            Shape::List(count) => walk.open(index, count)?,
        };
        index = match next {
            Some(next) => next,
            None => match walk.unwind()? {
                Unwound::Descend(next) => next,
                Unwound::Done(root) => return Ok(root),
            },
        };
    }
}
