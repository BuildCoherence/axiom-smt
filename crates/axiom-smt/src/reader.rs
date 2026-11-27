use std::fmt;
use std::sync::Arc;

#[cfg(test)]
thread_local! {
    static SYNTAX_STEPS: crate::check_control::test_work::Counter = const {
        crate::check_control::test_work::Counter::new()
    };
}

#[cfg(test)]
pub(crate) fn measured_syntax_steps<R>(action: impl FnOnce() -> R) -> (R, usize) {
    SYNTAX_STEPS.with(|counter| counter.measure(action))
}

/// A half-open byte range in one UTF-8 source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceSpan {
    pub source: Arc<str>,
    pub start: usize,
    pub end: usize,
}

/// A lexical category, kept distinct from later term meaning.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TokenKind {
    OpenParen,
    CloseParen,
    SimpleSymbol,
    QuotedSymbol,
    Reserved,
    Keyword,
    Numeral,
    Decimal,
    Binary,
    Hexadecimal,
    String,
}

/// A token with decoded spelling and its source location.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub text: String,
    pub span: SourceSpan,
}

/// A located S-expression whose atoms retain their lexical category.
pub struct SExpr {
    pub kind: SExprKind,
    pub span: SourceSpan,
}

/// The contents of one S-expression.
pub enum SExprKind {
    Atom(Token),
    List(Vec<SExpr>),
}

impl Clone for SExpr {
    fn clone(&self) -> Self {
        let mut pending = vec![(self, false)];
        let mut completed = Vec::new();
        while let Some((node, ready)) = pending.pop() {
            if !ready {
                pending.push((node, true));
                if let SExprKind::List(children) = &node.kind {
                    pending.extend(children.iter().rev().map(|child| (child, false)));
                }
                continue;
            }
            let kind = match &node.kind {
                SExprKind::Atom(token) => SExprKind::Atom(token.clone()),
                SExprKind::List(children) => {
                    SExprKind::List(completed.split_off(completed.len() - children.len()))
                }
            };
            completed.push(Self {
                kind,
                span: node.span.clone(),
            });
        }
        completed.pop().expect("one root was cloned")
    }
}

impl Clone for SExprKind {
    fn clone(&self) -> Self {
        match self {
            Self::Atom(token) => Self::Atom(token.clone()),
            Self::List(children) => Self::List(children.to_vec()),
        }
    }
}

impl PartialEq for SExpr {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            if left.span != right.span {
                return false;
            }
            match (&left.kind, &right.kind) {
                (SExprKind::Atom(a), SExprKind::Atom(b)) if a == b => {}
                (SExprKind::List(a), SExprKind::List(b)) if a.len() == b.len() => {
                    pending.extend(a.iter().zip(b).rev());
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for SExpr {}

impl PartialEq for SExprKind {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Atom(a), Self::Atom(b)) => a == b,
            (Self::List(a), Self::List(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for SExprKind {}

enum DebugTask<'a> {
    Expr(&'a SExpr),
    Kind(&'a SExprKind),
    Text(&'static str),
    Span(&'a SourceSpan),
}

fn debug_tree(f: &mut fmt::Formatter<'_>, root: DebugTask<'_>) -> fmt::Result {
    let mut pending = vec![root];
    while let Some(task) = pending.pop() {
        match task {
            DebugTask::Expr(node) => {
                f.write_str("SExpr { kind: ")?;
                pending.push(DebugTask::Text(" }"));
                pending.push(DebugTask::Span(&node.span));
                pending.push(DebugTask::Text(", span: "));
                pending.push(DebugTask::Kind(&node.kind));
            }
            DebugTask::Kind(SExprKind::Atom(token)) => write!(f, "Atom({token:?})")?,
            DebugTask::Kind(SExprKind::List(children)) => {
                f.write_str("List([")?;
                pending.push(DebugTask::Text("])"));
                for (index, child) in children.iter().enumerate().rev() {
                    pending.push(DebugTask::Expr(child));
                    if index != 0 {
                        pending.push(DebugTask::Text(", "));
                    }
                }
            }
            DebugTask::Text(value) => f.write_str(value)?,
            DebugTask::Span(span) => write!(f, "{span:?}")?,
        }
    }
    Ok(())
}

impl fmt::Debug for SExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, DebugTask::Expr(self))
    }
}

impl fmt::Debug for SExprKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, DebugTask::Kind(self))
    }
}

impl Drop for SExprKind {
    fn drop(&mut self) {
        if let Self::List(children) = self {
            let mut pending = std::mem::take(children);
            while let Some(mut node) = pending.pop() {
                if let Self::List(grandchildren) = &mut node.kind {
                    pending.append(grandchildren);
                }
            }
        }
    }
}

/// The result of advancing a byte-fed reader.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReadOutcome<T> {
    Item(T),
    NeedMore,
    Eof,
}

/// A malformed lexical or S-expression input category.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReadErrorKind {
    InvalidEncoding,
    InvalidCharacter,
    InvalidSymbol,
    InvalidKeyword,
    InvalidNumeral,
    InvalidDecimal,
    InvalidBinary,
    InvalidHexadecimal,
    UnterminatedString,
    UnterminatedQuotedSymbol,
    UnterminatedList,
    UnexpectedCloseParen,
    FeedAfterEnd,
}

/// A source-located reader error.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadError {
    pub kind: ReadErrorKind,
    pub span: SourceSpan,
}

/// An incremental UTF-8 SMT-LIB token reader.
#[derive(Debug)]
pub struct TokenReader {
    source: Arc<str>,
    bytes: Vec<u8>,
    base: usize,
    cursor: usize,
    finished: bool,
    in_comment: bool,
    pending: Option<PendingToken>,
    /// The decoded text of the pending or last delimited token.
    decoded: String,
}

#[derive(Clone, Copy, Debug)]
enum PendingToken {
    /// The atom's bytes stay buffered from `start` until it completes.
    Atom {
        start: usize,
    },
    Delimited {
        start: usize,
        delimiter: u8,
    },
}

/// One scanned lexeme; parentheses carry no text.
#[derive(Clone, Copy)]
enum Lexeme {
    Open,
    Close,
    /// A simple atom whose text is [`TokenReader::scanned`] until the next feed.
    Atom(TokenKind),
    /// A string literal or quoted symbol whose text is [`TokenReader::decoded`] until the
    /// next scan.
    Delimited(TokenKind),
}

impl TokenReader {
    /// Creates a reader with a stable source identity for every span.
    pub fn new(source: impl Into<Arc<str>>) -> Self {
        Self {
            source: source.into(),
            bytes: Vec::new(),
            base: 0,
            cursor: 0,
            finished: false,
            in_comment: false,
            pending: None,
            decoded: String::new(),
        }
    }

    /// Appends source bytes; UTF-8 sequences may cross feed boundaries.
    pub fn feed(&mut self, bytes: &[u8]) -> Result<(), ReadError> {
        if self.finished {
            return Err(self.error(
                ReadErrorKind::FeedAfterEnd,
                self.base + self.bytes.len(),
                self.base + self.bytes.len(),
            ));
        }
        self.compact();
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    /// Marks the input complete so incomplete tokens become errors.
    pub fn finish(&mut self) {
        self.finished = true;
    }

    /// Returns the next complete token, or the state of an incomplete stream.
    pub fn next_token(&mut self) -> Result<ReadOutcome<Token>, ReadError> {
        Ok(match self.scan()? {
            ReadOutcome::Item((lexeme, start)) => {
                let span = self.span(start, self.offset());
                let (kind, text) = match lexeme {
                    Lexeme::Open => (TokenKind::OpenParen, String::from("(")),
                    Lexeme::Close => (TokenKind::CloseParen, String::from(")")),
                    Lexeme::Atom(kind) => (kind, self.scanned(start).to_owned()),
                    Lexeme::Delimited(kind) => (kind, self.decoded.clone()),
                };
                ReadOutcome::Item(Token { kind, text, span })
            }
            ReadOutcome::NeedMore => ReadOutcome::NeedMore,
            ReadOutcome::Eof => ReadOutcome::Eof,
        })
    }

    /// Returns the next lexeme and its absolute start; it ends at [`Self::offset`].
    fn scan(&mut self) -> Result<ReadOutcome<(Lexeme, usize)>, ReadError> {
        loop {
            if let Some(pending) = self.pending.take() {
                return self.scan_pending(pending);
            }
            let Some(&byte) = self.bytes.get(self.cursor) else {
                return Ok(if self.finished {
                    ReadOutcome::Eof
                } else {
                    ReadOutcome::NeedMore
                });
            };
            if self.in_comment {
                if byte.is_ascii() {
                    self.cursor += 1;
                    if byte == b'\r' || byte == b'\n' {
                        self.in_comment = false;
                    }
                } else {
                    match self.scalar_at(self.cursor)? {
                        Some((_, width)) => self.cursor += width,
                        None => return Ok(ReadOutcome::NeedMore),
                    }
                }
                continue;
            }
            let start = self.offset();
            match byte {
                b' ' | b'\t' | b'\r' | b'\n' => self.cursor += 1,
                b';' => {
                    self.cursor += 1;
                    self.in_comment = true;
                }
                b'(' | b')' => {
                    self.cursor += 1;
                    let lexeme = if byte == b'(' {
                        Lexeme::Open
                    } else {
                        Lexeme::Close
                    };
                    return Ok(ReadOutcome::Item((lexeme, start)));
                }
                b'"' | b'|' => {
                    self.cursor += 1;
                    self.decoded.clear();
                    self.pending = Some(PendingToken::Delimited {
                        start,
                        delimiter: byte,
                    });
                }
                _ => self.pending = Some(PendingToken::Atom { start }),
            }
        }
    }

    fn scan_pending(
        &mut self,
        pending: PendingToken,
    ) -> Result<ReadOutcome<(Lexeme, usize)>, ReadError> {
        match pending {
            PendingToken::Atom { start } => {
                while let Some(&byte) = self.bytes.get(self.cursor) {
                    if byte.is_ascii() {
                        if matches!(byte, b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';') {
                            break;
                        }
                        self.cursor += 1;
                        continue;
                    }
                    return match self.scalar_at(self.cursor)? {
                        Some((_, width)) => Err(self.error(
                            ReadErrorKind::InvalidCharacter,
                            self.offset(),
                            self.offset() + width,
                        )),
                        None => Ok(self.need_more(pending)),
                    };
                }
                if self.cursor == self.bytes.len() && !self.finished {
                    return Ok(self.need_more(pending));
                }
                let kind = classify_atom(&self.bytes[start - self.base..self.cursor])
                    .map_err(|error| self.error(error, start, self.offset()))?;
                Ok(ReadOutcome::Item((Lexeme::Atom(kind), start)))
            }
            PendingToken::Delimited { start, delimiter } => {
                while self.cursor < self.bytes.len() {
                    let Some((ch, width)) = self.scalar_at(self.cursor)? else {
                        return Ok(self.need_more(pending));
                    };
                    if ch == char::from(delimiter) {
                        if delimiter == b'"' {
                            if self.cursor + 1 == self.bytes.len() && !self.finished {
                                return Ok(self.need_more(pending));
                            }
                            if self.bytes.get(self.cursor + 1) == Some(&b'"') {
                                self.decoded.push('"');
                                self.cursor += 2;
                                continue;
                            }
                        }
                        self.cursor += 1;
                        let kind = if delimiter == b'"' {
                            TokenKind::String
                        } else {
                            TokenKind::QuotedSymbol
                        };
                        return Ok(ReadOutcome::Item((Lexeme::Delimited(kind), start)));
                    }
                    if delimiter == b'|' && ch == '\\' {
                        return Err(self.error(
                            ReadErrorKind::InvalidSymbol,
                            self.offset(),
                            self.offset() + width,
                        ));
                    }
                    if !is_literal_char(ch) {
                        return Err(self.error(
                            ReadErrorKind::InvalidCharacter,
                            self.offset(),
                            self.offset() + width,
                        ));
                    }
                    self.decoded.push(ch);
                    self.cursor += width;
                }
                if self.finished {
                    let kind = if delimiter == b'"' {
                        ReadErrorKind::UnterminatedString
                    } else {
                        ReadErrorKind::UnterminatedQuotedSymbol
                    };
                    Err(self.error(kind, start, self.offset()))
                } else {
                    Ok(self.need_more(pending))
                }
            }
        }
    }

    fn need_more<T>(&mut self, pending: PendingToken) -> ReadOutcome<T> {
        self.pending = Some(pending);
        ReadOutcome::NeedMore
    }

    fn scalar_at(&self, index: usize) -> Result<Option<(char, usize)>, ReadError> {
        let byte = self.bytes[index];
        if byte.is_ascii() {
            return Ok(Some((char::from(byte), 1)));
        }
        let width = match byte {
            0xC2..=0xDF => 2,
            0xE0..=0xEF => 3,
            0xF0..=0xF4 => 4,
            _ => return Err(self.encoding_error(index, index + 1)),
        };
        let end = (index + width).min(self.bytes.len());
        match std::str::from_utf8(&self.bytes[index..end]) {
            Ok(value) => Ok(Some((
                value.chars().next().expect("nonempty UTF-8 sequence"),
                width,
            ))),
            Err(error) if error.error_len().is_some() || self.finished => {
                Err(self.encoding_error(index, end))
            }
            Err(_) => Ok(None),
        }
    }

    fn encoding_error(&self, start: usize, end: usize) -> ReadError {
        self.error(
            ReadErrorKind::InvalidEncoding,
            self.base + start,
            self.base + end,
        )
    }

    fn error(&self, kind: ReadErrorKind, start: usize, end: usize) -> ReadError {
        ReadError {
            kind,
            span: self.span(start, end),
        }
    }

    fn span(&self, start: usize, end: usize) -> SourceSpan {
        SourceSpan {
            source: Arc::clone(&self.source),
            start,
            end,
        }
    }

    /// The absolute offset of the next unscanned byte.
    fn offset(&self) -> usize {
        self.base + self.cursor
    }

    /// The text of the simple atom just scanned from `start`.
    fn scanned(&self, start: usize) -> &str {
        std::str::from_utf8(self.scanned_bytes(start)).expect("atoms are ASCII")
    }

    /// The bytes of the simple atom just scanned from `start`.
    fn scanned_bytes(&self, start: usize) -> &[u8] {
        &self.bytes[start - self.base..self.cursor]
    }

    fn compact(&mut self) {
        let keep = match self.pending {
            Some(PendingToken::Atom { start }) => start - self.base,
            _ => self.cursor,
        };
        if keep > 0 {
            self.bytes.drain(..keep);
            self.base += keep;
            self.cursor -= keep;
        }
    }
}

/// One form stored flat in pre-order: every list precedes its subtree, and atoms index a
/// shared text buffer.
#[derive(Debug)]
pub struct Syntax {
    source: Arc<str>,
    nodes: Vec<SyntaxNode>,
    text: String,
    /// The exact spans of a flattened owned tree, by node; read forms derive theirs.
    tree_spans: Option<Vec<TreeSpan>>,
}

#[derive(Clone, Copy, Debug)]
struct SyntaxNode {
    start: usize,
    end: usize,
    kind: SyntaxKind,
}

#[derive(Clone, Copy, Debug)]
enum SyntaxKind {
    Atom {
        token: TokenKind,
        text: usize,
        len: usize,
    },
    /// `next` is the index just past the list's subtree.
    List { count: usize, next: usize },
}

#[derive(Debug)]
struct TreeSpan {
    form: SourceSpan,
    /// An atom's token span, which an owned tree need not keep equal to its form span.
    token: Option<SourceSpan>,
}

impl Syntax {
    fn new(source: Arc<str>) -> Self {
        Self {
            source,
            nodes: Vec::new(),
            text: String::new(),
            tree_spans: None,
        }
    }

    /// Flattens an owned tree, keeping every form and token span exactly.
    pub fn from_tree(form: &SExpr) -> Self {
        enum Step<'t> {
            Open(&'t SExpr),
            Close(usize),
        }
        let mut syntax = Self::new(Arc::clone(&form.span.source));
        let mut spans = Vec::new();
        let mut steps = vec![Step::Open(form)];
        while let Some(step) = steps.pop() {
            match step {
                Step::Open(node) => {
                    let index = syntax.nodes.len();
                    let kind = match &node.kind {
                        SExprKind::Atom(token) => {
                            let text = syntax.text.len();
                            syntax.text.push_str(&token.text);
                            spans.push(TreeSpan {
                                form: node.span.clone(),
                                token: Some(token.span.clone()),
                            });
                            SyntaxKind::Atom {
                                token: token.kind,
                                text,
                                len: token.text.len(),
                            }
                        }
                        SExprKind::List(children) => {
                            spans.push(TreeSpan {
                                form: node.span.clone(),
                                token: None,
                            });
                            steps.push(Step::Close(index));
                            steps.extend(children.iter().rev().map(Step::Open));
                            SyntaxKind::List {
                                count: children.len(),
                                next: 0,
                            }
                        }
                    };
                    syntax.nodes.push(SyntaxNode {
                        start: node.span.start,
                        end: node.span.end,
                        kind,
                    });
                }
                Step::Close(index) => {
                    let end = syntax.nodes.len();
                    if let SyntaxKind::List { next, .. } = &mut syntax.nodes[index].kind {
                        *next = end;
                    }
                }
            }
        }
        syntax.tree_spans = Some(spans);
        syntax
    }

    /// Returns the outermost form.
    pub fn root(&self) -> Node<'_> {
        self.node(0)
    }

    #[inline]
    pub(crate) fn node(&self, index: usize) -> Node<'_> {
        Node {
            syntax: self,
            index,
        }
    }

    /// The atom at `index`.
    #[inline]
    pub(crate) fn token(&self, index: usize) -> TokenRef<'_> {
        TokenRef {
            syntax: self,
            index,
        }
    }

    #[inline]
    pub(crate) fn shape(&self, index: usize) -> Shape<'_> {
        match self.nodes[index].kind {
            SyntaxKind::Atom { token, text, len } => {
                Shape::Atom(token, &self.text[text..text + len])
            }
            SyntaxKind::List { count, .. } => Shape::List(count),
        }
    }

    fn span(&self, index: usize) -> SourceSpan {
        match &self.tree_spans {
            Some(spans) => spans[index].form.clone(),
            None => {
                let node = &self.nodes[index];
                SourceSpan {
                    source: Arc::clone(&self.source),
                    start: node.start,
                    end: node.end,
                }
            }
        }
    }

    fn token_span(&self, index: usize) -> SourceSpan {
        match &self.tree_spans {
            Some(spans) => spans[index].token.clone().expect("atom node"),
            None => self.span(index),
        }
    }

    /// Returns the index of the node that follows `index`'s subtree.
    #[inline]
    pub(crate) fn next(&self, index: usize) -> usize {
        #[cfg(test)]
        SYNTAX_STEPS.with(crate::check_control::test_work::Counter::step);
        match self.nodes[index].kind {
            SyntaxKind::Atom { .. } => index + 1,
            SyntaxKind::List { next, .. } => next,
        }
    }

    fn to_sexpr(&self, root: usize) -> SExpr {
        let mut pending = vec![(root, false)];
        let mut completed = Vec::new();
        let mut children = Vec::new();
        while let Some((index, ready)) = pending.pop() {
            match self.nodes[index].kind {
                SyntaxKind::Atom { token, text, len } => completed.push(SExpr {
                    span: self.span(index),
                    kind: SExprKind::Atom(Token {
                        kind: token,
                        text: self.text[text..text + len].to_owned(),
                        span: self.token_span(index),
                    }),
                }),
                SyntaxKind::List { count, .. } if !ready => {
                    pending.push((index, true));
                    children.clear();
                    let mut child = index + 1;
                    for _ in 0..count {
                        children.push((child, false));
                        child = self.next(child);
                    }
                    pending.extend(children.iter().rev());
                }
                SyntaxKind::List { count, .. } => {
                    let children = completed.split_off(completed.len() - count);
                    completed.push(SExpr {
                        span: self.span(index),
                        kind: SExprKind::List(children),
                    });
                }
            }
        }
        completed.pop().expect("one root was converted")
    }
}

/// One node's lexical shape.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Shape<'a> {
    Atom(TokenKind, &'a str),
    /// A list and its number of children.
    List(usize),
}

/// A borrowed S-expression: one node of a flat [`Syntax`].
#[derive(Clone, Copy, Debug)]
pub struct Node<'a> {
    syntax: &'a Syntax,
    index: usize,
}

/// The contents of one borrowed S-expression.
#[derive(Clone, Copy, Debug)]
pub enum NodeKind<'a> {
    Atom(TokenRef<'a>),
    List(Items<'a>),
}

/// A borrowed atom token.
#[derive(Clone, Copy, Debug)]
pub struct TokenRef<'a> {
    syntax: &'a Syntax,
    index: usize,
}

/// The borrowed children of one list.
#[derive(Clone, Copy, Debug)]
pub struct Items<'a> {
    syntax: &'a Syntax,
    list: usize,
}

impl<'a> Node<'a> {
    /// Returns the atom token or list children.
    #[inline]
    pub fn kind(self) -> NodeKind<'a> {
        match self.syntax.nodes[self.index].kind {
            SyntaxKind::Atom { .. } => NodeKind::Atom(TokenRef {
                syntax: self.syntax,
                index: self.index,
            }),
            SyntaxKind::List { .. } => NodeKind::List(Items {
                syntax: self.syntax,
                list: self.index,
            }),
        }
    }

    /// Returns the form's complete source location.
    pub fn span(self) -> SourceSpan {
        self.syntax.span(self.index)
    }

    /// Returns an owned copy of the form.
    pub fn to_sexpr(self) -> SExpr {
        self.syntax.to_sexpr(self.index)
    }

    #[inline]
    pub(crate) fn syntax(self) -> &'a Syntax {
        self.syntax
    }

    /// The node's pre-order index in its [`Syntax`].
    #[inline]
    pub(crate) fn index(self) -> usize {
        self.index
    }

    /// Returns the form that follows this one among its siblings.
    #[inline]
    pub(crate) fn following(self) -> Node<'a> {
        Node {
            syntax: self.syntax,
            index: self.syntax.next(self.index),
        }
    }
}

impl<'a> TokenRef<'a> {
    #[inline]
    fn atom(self) -> (TokenKind, usize, usize) {
        match self.syntax.nodes[self.index].kind {
            SyntaxKind::Atom { token, text, len } => (token, text, len),
            SyntaxKind::List { .. } => unreachable!("atom node"),
        }
    }

    /// Returns the lexical category.
    #[inline]
    pub fn kind(self) -> TokenKind {
        self.atom().0
    }

    /// Returns the decoded spelling.
    #[inline]
    pub fn text(self) -> &'a str {
        let (_, text, len) = self.atom();
        &self.syntax.text[text..text + len]
    }

    /// Returns the token's source location.
    pub fn span(self) -> SourceSpan {
        self.syntax.token_span(self.index)
    }

    /// Returns the atom as a form.
    #[inline]
    pub(crate) fn node(self) -> Node<'a> {
        Node {
            syntax: self.syntax,
            index: self.index,
        }
    }
}

impl<'a> Items<'a> {
    /// Returns the number of children.
    #[inline]
    pub fn len(self) -> usize {
        match self.syntax.nodes[self.list].kind {
            SyntaxKind::List { count, .. } => count,
            SyntaxKind::Atom { .. } => unreachable!("list node"),
        }
    }

    /// Reports whether there are no children.
    #[inline]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }

    /// Returns one child in time linear in `index`; panics when `index` is out of range.
    pub fn get(self, index: usize) -> Node<'a> {
        assert!(index < self.len(), "list child out of range");
        Node {
            syntax: self.syntax,
            index: (0..index).fold(self.list + 1, |node, _| self.syntax.next(node)),
        }
    }

    /// Returns the first child, if any.
    #[inline]
    pub fn first(self) -> Option<Node<'a>> {
        (!self.is_empty()).then_some(Node {
            syntax: self.syntax,
            index: self.list + 1,
        })
    }

    /// Iterates the children in order.
    #[inline]
    pub fn iter(self) -> impl ExactSizeIterator<Item = Node<'a>> {
        ItemsIter {
            syntax: self.syntax,
            next: self.list + 1,
            left: self.len(),
        }
    }
}

struct ItemsIter<'a> {
    syntax: &'a Syntax,
    next: usize,
    left: usize,
}

impl<'a> Iterator for ItemsIter<'a> {
    type Item = Node<'a>;

    #[inline]
    fn next(&mut self) -> Option<Node<'a>> {
        if self.left == 0 {
            return None;
        }
        let index = self.next;
        self.left -= 1;
        if self.left != 0 {
            self.next = self.syntax.next(index);
        }
        Some(Node {
            syntax: self.syntax,
            index,
        })
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl ExactSizeIterator for ItemsIter<'_> {}

/// An incremental reader of complete top-level SMT-LIB S-expressions.
#[derive(Debug)]
pub struct SExprReader {
    forms: FormReader,
}

impl SExprReader {
    /// Creates a reader with a stable source identity for every form.
    pub fn new(source: impl Into<Arc<str>>) -> Self {
        Self {
            forms: FormReader::new(source),
        }
    }

    /// Appends a source fragment.
    pub fn feed(&mut self, bytes: &[u8]) -> Result<(), ReadError> {
        self.forms.feed(bytes)
    }

    /// Marks final EOF.
    pub fn finish(&mut self) {
        self.forms.finish();
    }

    /// Returns one complete form as soon as its final token arrives.
    pub fn next_form(&mut self) -> Result<ReadOutcome<SExpr>, ReadError> {
        Ok(match self.forms.next_form()? {
            ReadOutcome::Item(form) => ReadOutcome::Item(form.to_sexpr()),
            ReadOutcome::NeedMore => ReadOutcome::NeedMore,
            ReadOutcome::Eof => ReadOutcome::Eof,
        })
    }
}

/// An incremental reader of top-level forms into one reused flat [`Syntax`].
#[derive(Debug)]
pub struct FormReader {
    tokens: TokenReader,
    syntax: Syntax,
    /// The atom text of the form being read; it becomes `syntax.text` once the form is complete.
    text: Vec<u8>,
    /// Each open list's node index and its number of children so far, innermost last.
    lists: Vec<(usize, usize)>,
    /// Whether `syntax` holds a form that was already returned.
    returned: bool,
}

impl FormReader {
    /// Creates a reader with a stable source identity for every form.
    pub fn new(source: impl Into<Arc<str>>) -> Self {
        let tokens = TokenReader::new(source);
        let syntax = Syntax::new(Arc::clone(&tokens.source));
        Self {
            tokens,
            syntax,
            text: Vec::new(),
            lists: Vec::new(),
            returned: false,
        }
    }

    /// Appends a source fragment.
    pub fn feed(&mut self, bytes: &[u8]) -> Result<(), ReadError> {
        self.tokens.feed(bytes)
    }

    /// Marks final EOF.
    pub fn finish(&mut self) {
        self.tokens.finish();
    }

    /// Returns one complete form, borrowed until the next read, as soon as its final token arrives.
    pub fn next_form(&mut self) -> Result<ReadOutcome<Node<'_>>, ReadError> {
        Ok(match self.advance()? {
            ReadOutcome::Item(()) => ReadOutcome::Item(self.syntax.root()),
            ReadOutcome::NeedMore => ReadOutcome::NeedMore,
            ReadOutcome::Eof => ReadOutcome::Eof,
        })
    }

    /// Reads one complete form, which [`Self::form`] then returns, as soon as its final token
    /// arrives.
    pub fn advance(&mut self) -> Result<ReadOutcome<()>, ReadError> {
        if std::mem::take(&mut self.returned) {
            self.syntax.nodes.clear();
            self.text = std::mem::take(&mut self.syntax.text).into_bytes();
            self.text.clear();
        }
        loop {
            if self.scan_buffered() {
                return Ok(self.complete());
            }
            let (lexeme, start) = match self.tokens.scan()? {
                ReadOutcome::Item(item) => item,
                ReadOutcome::NeedMore => return Ok(ReadOutcome::NeedMore),
                ReadOutcome::Eof => {
                    if let Some(&(list, _)) = self.lists.first() {
                        let opening = self.syntax.nodes[list].start;
                        return Err(ReadError {
                            kind: ReadErrorKind::UnterminatedList,
                            span: self.tokens.span(opening, opening + 1),
                        });
                    }
                    return Ok(ReadOutcome::Eof);
                }
            };
            let end = self.tokens.offset();
            match lexeme {
                Lexeme::Open => {
                    self.count_child();
                    self.lists.push((self.syntax.nodes.len(), 0));
                    self.syntax.nodes.push(SyntaxNode {
                        start,
                        end,
                        kind: SyntaxKind::List { count: 0, next: 0 },
                    });
                    continue;
                }
                Lexeme::Close => {
                    let (list, count) = self.lists.pop().ok_or_else(|| ReadError {
                        kind: ReadErrorKind::UnexpectedCloseParen,
                        span: self.tokens.span(start, end),
                    })?;
                    let next = self.syntax.nodes.len();
                    let node = &mut self.syntax.nodes[list];
                    node.end = end;
                    node.kind = SyntaxKind::List { count, next };
                }
                Lexeme::Atom(token) => {
                    let text = self.text.len();
                    self.text
                        .extend_from_slice(self.tokens.scanned_bytes(start));
                    self.push_atom(start, end, token, text);
                }
                Lexeme::Delimited(token) => {
                    let text = self.text.len();
                    self.text.extend_from_slice(self.tokens.decoded.as_bytes());
                    self.push_atom(start, end, token, text);
                }
            }
            if self.lists.is_empty() {
                return Ok(self.complete());
            }
        }
    }

    fn complete(&mut self) -> ReadOutcome<()> {
        self.syntax.text =
            String::from_utf8(std::mem::take(&mut self.text)).expect("atom text is UTF-8");
        self.returned = true;
        ReadOutcome::Item(())
    }

    /// Reads buffered lexemes that need no decoding, no further input, and raise no error, and
    /// reports whether they completed a form; [`TokenReader::scan`] reads any other lexeme.
    fn scan_buffered(&mut self) -> bool {
        if self.tokens.pending.is_some() || self.tokens.in_comment {
            return false;
        }
        let bytes = self.tokens.bytes.as_slice();
        let base = self.tokens.base;
        let mut cursor = self.tokens.cursor;
        let completed = loop {
            let Some(&byte) = bytes.get(cursor) else {
                break false;
            };
            match byte {
                b' ' | b'\t' | b'\r' | b'\n' => cursor += 1,
                b'(' => {
                    if let Some((_, count)) = self.lists.last_mut() {
                        *count += 1;
                    }
                    self.lists.push((self.syntax.nodes.len(), 0));
                    self.syntax.nodes.push(SyntaxNode {
                        start: base + cursor,
                        end: base + cursor + 1,
                        kind: SyntaxKind::List { count: 0, next: 0 },
                    });
                    cursor += 1;
                }
                b')' => {
                    let Some((list, count)) = self.lists.pop() else {
                        break false;
                    };
                    cursor += 1;
                    let next = self.syntax.nodes.len();
                    let node = &mut self.syntax.nodes[list];
                    node.end = base + cursor;
                    node.kind = SyntaxKind::List { count, next };
                    if self.lists.is_empty() {
                        break true;
                    }
                }
                b';' => {
                    let Some(end) = bytes[cursor + 1..]
                        .iter()
                        .position(|&byte| !byte.is_ascii() || byte == b'\r' || byte == b'\n')
                    else {
                        break false;
                    };
                    if !bytes[cursor + 1 + end].is_ascii() {
                        break false;
                    }
                    cursor += end + 2;
                }
                b'"' | b'|' => break false,
                _ => {
                    let start = cursor;
                    let mut classes = u8::MAX;
                    let terminated = loop {
                        let Some(&byte) = bytes.get(cursor) else {
                            break self.tokens.finished;
                        };
                        let class = BYTE_CLASSES[usize::from(byte)];
                        if class & (TERMINATOR | NON_ASCII) != 0 {
                            break class & NON_ASCII == 0;
                        }
                        classes &= class;
                        cursor += 1;
                    };
                    let atom = &bytes[start..cursor];
                    let token = if !terminated {
                        None
                    } else if classes & SIMPLE_CONTINUATION != 0 && is_simple_initial(atom[0]) {
                        Some(if is_reserved(atom) {
                            TokenKind::Reserved
                        } else {
                            TokenKind::SimpleSymbol
                        })
                    } else {
                        classify_atom(atom).ok()
                    };
                    let Some(token) = token else {
                        cursor = start;
                        break false;
                    };
                    if let Some((_, count)) = self.lists.last_mut() {
                        *count += 1;
                    }
                    let text = self.text.len();
                    // A fixed-length copy compiles without a memcpy call; the excess is dropped.
                    match bytes.get(start..start + SHORT_ATOM) {
                        Some(window) if atom.len() <= SHORT_ATOM => {
                            self.text.extend_from_slice(window);
                            self.text.truncate(text + atom.len());
                        }
                        _ => self.text.extend_from_slice(atom),
                    }
                    self.syntax.nodes.push(SyntaxNode {
                        start: base + start,
                        end: base + cursor,
                        kind: SyntaxKind::Atom {
                            token,
                            text,
                            len: atom.len(),
                        },
                    });
                    if self.lists.is_empty() {
                        break true;
                    }
                }
            }
        };
        self.tokens.cursor = cursor;
        completed
    }

    /// Returns the form read by the last call to [`Self::advance`], if it read one.
    pub fn form(&self) -> Option<Node<'_>> {
        self.returned.then(|| self.syntax.root())
    }

    fn count_child(&mut self) {
        if let Some((_, count)) = self.lists.last_mut() {
            *count += 1;
        }
    }

    /// Appends an atom whose text was just appended from byte `text` on.
    fn push_atom(&mut self, start: usize, end: usize, token: TokenKind, text: usize) {
        self.count_child();
        let len = self.text.len() - text;
        self.syntax.nodes.push(SyntaxNode {
            start,
            end,
            kind: SyntaxKind::Atom { token, text, len },
        });
    }
}

fn is_literal_char(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\r' | '\n') || ('!'..='~').contains(&ch) || ch >= '\u{80}'
}

/// The atom length up to which [`FormReader::scan_buffered`] copies text in one fixed block.
const SHORT_ATOM: usize = 16;

const SIMPLE_INITIAL: u8 = 1;
const SIMPLE_CONTINUATION: u8 = 2;
/// Whitespace, a parenthesis, or a comment start, which ends a simple atom.
const TERMINATOR: u8 = 4;
const NON_ASCII: u8 = 8;

/// The lexical classes of every byte.
static BYTE_CLASSES: [u8; 256] = byte_classes();

const fn byte_classes() -> [u8; 256] {
    let mut classes = [0; 256];
    let mut index = 0;
    while index < classes.len() {
        let byte = index as u8;
        if !byte.is_ascii() {
            classes[index] = NON_ASCII;
        } else if matches!(byte, b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';') {
            classes[index] = TERMINATOR;
        } else if byte.is_ascii_alphabetic()
            || matches!(
                byte,
                b'~' | b'!'
                    | b'@'
                    | b'$'
                    | b'%'
                    | b'^'
                    | b'&'
                    | b'*'
                    | b'_'
                    | b'-'
                    | b'+'
                    | b'='
                    | b'<'
                    | b'>'
                    | b'.'
                    | b'?'
                    | b'/'
            )
        {
            classes[index] = SIMPLE_INITIAL | SIMPLE_CONTINUATION;
        } else if byte.is_ascii_digit() {
            classes[index] = SIMPLE_CONTINUATION;
        }
        index += 1;
    }
    classes
}

fn is_simple_initial(byte: u8) -> bool {
    BYTE_CLASSES[usize::from(byte)] & SIMPLE_INITIAL != 0
}

fn is_simple_continuation(byte: u8) -> bool {
    BYTE_CLASSES[usize::from(byte)] & SIMPLE_CONTINUATION != 0
}

fn classify_atom(bytes: &[u8]) -> Result<TokenKind, ReadErrorKind> {
    if bytes[0] == b':' {
        return if bytes.len() > 1
            && is_simple_initial(bytes[1])
            && bytes[2..].iter().copied().all(is_simple_continuation)
        {
            Ok(TokenKind::Keyword)
        } else {
            Err(ReadErrorKind::InvalidKeyword)
        };
    }
    if bytes[0] == b'#' {
        return match bytes.get(1) {
            Some(b'b')
                if bytes.len() > 2 && bytes[2..].iter().all(|b| *b == b'0' || *b == b'1') =>
            {
                Ok(TokenKind::Binary)
            }
            Some(b'x') if bytes.len() > 2 && bytes[2..].iter().all(u8::is_ascii_hexdigit) => {
                Ok(TokenKind::Hexadecimal)
            }
            Some(b'b') => Err(ReadErrorKind::InvalidBinary),
            _ => Err(ReadErrorKind::InvalidHexadecimal),
        };
    }
    if bytes[0].is_ascii_digit() {
        let digits = bytes.iter().take_while(|b| b.is_ascii_digit()).count();
        if digits > 1 && bytes[0] == b'0' {
            return Err(ReadErrorKind::InvalidNumeral);
        }
        if digits == bytes.len() {
            return Ok(TokenKind::Numeral);
        }
        if bytes[digits] != b'.' {
            return Err(ReadErrorKind::InvalidNumeral);
        }
        let fraction = &bytes[digits + 1..];
        if fraction.is_empty() || !fraction.iter().all(u8::is_ascii_digit) {
            return Err(ReadErrorKind::InvalidDecimal);
        }
        return Ok(TokenKind::Decimal);
    }
    if !is_simple_initial(bytes[0]) || !bytes[1..].iter().copied().all(is_simple_continuation) {
        return Err(ReadErrorKind::InvalidSymbol);
    }
    if is_reserved(bytes) {
        Ok(TokenKind::Reserved)
    } else {
        Ok(TokenKind::SimpleSymbol)
    }
}

/// Defines the reserved words once, for their matcher and its prefilter.
macro_rules! reserved_words {
    ($($word:literal),* $(,)?) => {
        const RESERVED_WORDS: &[&[u8]] = &[$($word),*];

        #[inline(never)]
        fn is_reserved_word(text: &[u8]) -> bool {
            matches!(text, $($word)|*)
        }
    };
}

reserved_words!(
    b"BINARY",
    b"DECIMAL",
    b"HEXADECIMAL",
    b"NUMERAL",
    b"STRING",
    b"_",
    b"!",
    b"as",
    b"let",
    b"exists",
    b"forall",
    b"match",
    b"par",
    b"assert",
    b"check-sat",
    b"check-sat-assuming",
    b"declare-const",
    b"declare-datatype",
    b"declare-datatypes",
    b"declare-fun",
    b"declare-sort",
    b"define-fun",
    b"define-fun-rec",
    b"define-funs-rec",
    b"define-sort",
    b"echo",
    b"exit",
    b"get-assertions",
    b"get-assignment",
    b"get-info",
    b"get-model",
    b"get-option",
    b"get-proof",
    b"get-unsat-assumptions",
    b"get-unsat-core",
    b"get-value",
    b"pop",
    b"push",
    b"reset",
    b"reset-assertions",
    b"set-info",
    b"set-logic",
    b"set-option",
);

/// Bit `n` of entry `b` is set when a reserved word of `n` bytes starts with byte `b`.
static RESERVED_SHAPES: [u32; 256] = reserved_shapes();

const fn reserved_shapes() -> [u32; 256] {
    let mut shapes = [0; 256];
    let mut index = 0;
    while index < RESERVED_WORDS.len() {
        let word = RESERVED_WORDS[index];
        assert!(word.len() < 32);
        shapes[word[0] as usize] |= 1 << word.len();
        index += 1;
    }
    shapes
}

#[inline(always)]
fn is_reserved(text: &[u8]) -> bool {
    // Most symbols fail this test, which is cheaper than matching them.
    match text.first() {
        Some(&first) if text.len() < 32 => {
            (RESERVED_SHAPES[usize::from(first)] >> text.len()) & 1 != 0 && is_reserved_word(text)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserved_words_are_recognized_exactly() {
        for &word in RESERVED_WORDS {
            assert!(is_reserved(word), "{}", String::from_utf8_lossy(word));
            let mut longer = word.to_vec();
            longer.push(b'x');
            assert!(!is_reserved(&longer));
            let shorter = &word[..word.len() - 1];
            assert_eq!(is_reserved(shorter), RESERVED_WORDS.contains(&shorter));
        }
        for text in [&b""[..], b"x", b"Assert", b"true", b"and", b"lets", b"e0"] {
            assert!(!is_reserved(text));
        }
    }
}
