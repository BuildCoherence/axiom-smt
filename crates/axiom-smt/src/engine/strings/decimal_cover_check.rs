//! Check a cover of all words by length and, when needed, by one
//! character. Every leaf needs a definitely false source assertion.
//! Arithmetic overflow or unsupported syntax can only lose a conflict.
use super::{script, CheckControl, Form, Lowered};

pub(crate) struct Checked(());

// The last length class covers every length >= PREFIX. A slice of
// such a word is known only if it lies in the visible prefix.
const PREFIX: usize = 12;
#[derive(Clone, Copy)]
struct Span {
    var: usize,
    start: usize,
    end: usize,
    tail: bool,
}

#[derive(Clone, Copy)]
enum Letter {
    Digit(i64),
    Minus,
    Other,
}

struct Case<'a> {
    names: Vec<&'a str>,
    lengths: [usize; 2],
    pin: Option<(usize, usize, Letter)>,
    control: &'a CheckControl,
}

// A missing upper endpoint means unbounded above.
#[derive(Clone, Copy)]
struct Range(i64, Option<i64>);
impl Range {
    fn point(v: i64) -> Self {
        Self(v, Some(v))
    }
    fn exact(self) -> Option<i64> {
        (self.1 == Some(self.0)).then_some(self.0)
    }
    fn plus(self, b: Self) -> Option<Self> {
        Some(Self(
            self.0.checked_add(b.0)?,
            self.1.zip(b.1).and_then(|(x, y)| x.checked_add(y)),
        ))
    }
    fn minus(self, b: Self) -> Option<Self> {
        Some(Self(
            self.0.checked_sub(b.1?)?,
            self.1.and_then(|x| x.checked_sub(b.0)),
        ))
    }
    fn hull(self, b: Self) -> Self {
        Self(self.0.min(b.0), self.1.zip(b.1).map(|(x, y)| x.max(y)))
    }
    fn compare(self, op: &str, b: Self) -> Option<bool> {
        let lt = |x: Self, y: Self| x.1.is_some_and(|hi| hi < y.0);
        let le = |x: Self, y: Self| x.1.is_some_and(|hi| hi <= y.0);
        let (yes, no) = match op {
            "=" => (
                self.exact().is_some() && self.exact() == b.exact(),
                lt(self, b) || lt(b, self),
            ),
            "<" => (lt(self, b), le(b, self)),
            ">" => (lt(b, self), le(self, b)),
            "<=" => (le(self, b), lt(b, self)),
            ">=" => (le(b, self), lt(self, b)),
            _ => return None,
        };
        (yes || no).then_some(yes)
    }
}

impl Case<'_> {
    fn slice(&self, f: &Form) -> Option<Span> {
        self.control.poll().ok()?;
        if let Form::Sym(name) = f {
            let var = self.names.iter().position(|&n| n == name)?;
            let end = self.lengths[var];
            return Some(Span {
                var,
                start: 0,
                end,
                tail: end == PREFIX,
            });
        }
        let (base, index, count) = match (f.head()?, f.args()?) {
            ("str.at", [base, index]) => (base, index, 1),
            ("str.substr", [base, index, count]) => (base, index, self.int(count)?.exact()?),
            _ => return None,
        };
        let s = self.slice(base)?;
        let index = self.int(index)?.exact()?;
        if index < 0 || count <= 0 {
            return Some(Span {
                start: 0,
                end: 0,
                tail: false,
                ..s
            });
        }
        let start = s.start.checked_add(usize::try_from(index).ok()?)?;
        let end = start.checked_add(usize::try_from(count).ok()?)?;
        if s.tail && end > s.end {
            return None;
        }
        Some(Span {
            start: start.min(s.end),
            end: end.min(s.end),
            tail: false,
            ..s
        })
    }

    fn letter(&self, s: Span, i: usize) -> Option<Letter> {
        let (var, position, letter) = self.pin?;
        (var == s.var && position == i).then_some(letter)
    }

    fn reading(&self, s: Span) -> Option<Range> {
        if s.tail {
            return None;
        }
        if s.start == s.end {
            return Some(Range::point(-1));
        }
        let (mut lo, mut hi, mut invalid) = (0, 0, false);
        for i in s.start..s.end {
            lo *= 10;
            hi *= 10;
            match self.letter(s, i) {
                Some(Letter::Digit(d)) => {
                    lo += d;
                    hi += d;
                }
                Some(_) => return Some(Range::point(-1)),
                None => {
                    invalid = true;
                    hi += 9;
                }
            }
        }
        Some(Range(if invalid { -1 } else { lo }, Some(hi)))
    }

    fn length(&self, f: &Form) -> Option<Range> {
        self.control.poll().ok()?;
        if let Form::Str(w) = f {
            return Some(Range::point(i64::try_from(w.len()).ok()?));
        }
        match (f.head(), f.args()) {
            (Some("str.++"), Some(parts)) => parts
                .iter()
                .try_fold(Range::point(0), |v, x| v.plus(self.length(x)?)),
            (Some("str.from_int"), Some([arg])) => {
                let digits = |n: i64| {
                    if n < 0 {
                        0
                    } else {
                        i64::from(n.checked_ilog10().unwrap_or(0)) + 1
                    }
                };
                let value = self.int(arg)?;
                Some(Range(digits(value.0), value.1.map(digits)))
            }
            _ => {
                let s = self.slice(f)?;
                let n = (s.end - s.start) as i64;
                Some(Range(n, (!s.tail).then_some(n)))
            }
        }
    }

    fn int(&self, f: &Form) -> Option<Range> {
        self.control.poll().ok()?;
        if let Form::Num(n) = f {
            return Some(Range::point(n.parse().ok()?));
        }
        match (f.head()?, f.args()?) {
            ("+", args) => args
                .iter()
                .try_fold(Range::point(0), |v, x| v.plus(self.int(x)?)),
            ("-", [x]) => Range::point(0).minus(self.int(x)?),
            ("-", [a, b]) => self.int(a)?.minus(self.int(b)?),
            ("str.len", [s]) => self.length(s),
            ("str.to_int", [s]) => self.reading(self.slice(s)?),
            ("ite", [c, a, b]) => match self.truth(c) {
                Some(true) => self.int(a),
                Some(false) => self.int(b),
                None => Some(self.int(a)?.hull(self.int(b)?)),
            },
            _ => None,
        }
    }

    fn truth(&self, f: &Form) -> Option<bool> {
        self.control.poll().ok()?;
        match (f.head()?, f.args()?) {
            ("not", [x]) => Some(!self.truth(x)?),
            ("str.prefixof", [Form::Str(w), subject])
                if w.len() == 1 && w[0].as_u32() == u32::from(b'-') =>
            {
                let s = self.slice(subject)?;
                if s.start == s.end {
                    return Some(false);
                }
                Some(matches!(self.letter(s, s.start)?, Letter::Minus))
            }
            (op @ ("=" | "<" | ">" | "<=" | ">="), [a, b]) => {
                self.int(a)?.compare(op, self.int(b)?)
            }
            _ => None,
        }
    }

    fn closed(&self, atoms: &[&Form]) -> bool {
        atoms.iter().any(|f| self.truth(f) == Some(false))
    }

    fn cover(&mut self, atoms: &[&Form]) -> Option<()> {
        self.pin = None;
        if self.closed(atoms) {
            return Some(());
        }
        for var in 0..self.names.len() {
            for i in 0..self.lengths[var] {
                self.control.poll().ok()?;
                let mut classes = (0..=9)
                    .map(Letter::Digit)
                    .chain([Letter::Minus, Letter::Other]);
                if classes.all(|c| {
                    self.pin = Some((var, i, c));
                    self.closed(atoms)
                }) {
                    return Some(());
                }
            }
        }
        None
    }
}

pub(super) fn verify(
    lowered: &Lowered,
    indices: &[usize],
    control: &CheckControl,
) -> Option<Checked> {
    if !(1..=2).contains(&lowered.declarations.len()) {
        return None;
    }
    let mut names = Vec::new();
    for d in &lowered.declarations {
        if d.sort.sym_text() != Some("String") || names.contains(&d.name.as_str()) {
            return None;
        }
        names.push(d.name.as_str());
    }
    let mut atoms = Vec::new();
    for &i in indices {
        control.poll().ok()?;
        let f = lowered.assertions.get(i)?;
        if script::nesting(f) > 32 {
            return None;
        }
        atoms.push(f);
    }
    let last = if names.len() == 2 { PREFIX } else { 0 };
    let mut case = Case {
        names,
        lengths: [0, 0],
        pin: None,
        control,
    };
    for a in 0..=PREFIX {
        for b in 0..=last {
            case.lengths = [a, b];
            case.cover(&atoms)?;
        }
    }
    control.poll().ok()?;
    Some(Checked(()))
}
