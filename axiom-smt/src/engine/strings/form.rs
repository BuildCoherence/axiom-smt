//! A decoded S-expression form of an SMT-LIB script: symbols, decoded string
//! literals and lists. The deciders keep original assertions in this form.

use crate::regular_language::CodePoint;

/// The forms of the script, decoded.
#[derive(Debug, PartialEq, Eq, Hash)]
pub(crate) enum Form {
    /// A canonical symbol name.
    Sym(String),
    /// A numeral token.
    Num(String),
    /// A reserved token.
    Reserved(String),
    /// A keyword token.
    Keyword(String),
    /// A literal outside the string and integer term language.
    OtherLiteral(String),
    /// A string literal decoded by the elaborator's SMT-LIB rules.
    Str(Vec<CodePoint>),
    /// A list.
    List(Vec<Form>),
}

impl Clone for Form {
    fn clone(&self) -> Self {
        let mut frames: Vec<(&[Form], usize, Vec<Form>)> = Vec::new();
        let mut current = self;
        loop {
            let mut value = match current {
                Self::Sym(text) => Some(Self::Sym(text.clone())),
                Self::Num(text) => Some(Self::Num(text.clone())),
                Self::Reserved(text) => Some(Self::Reserved(text.clone())),
                Self::Keyword(text) => Some(Self::Keyword(text.clone())),
                Self::OtherLiteral(text) => Some(Self::OtherLiteral(text.clone())),
                Self::Str(chars) => Some(Self::Str(chars.clone())),
                Self::List(items) => {
                    frames.push((items, 0, Vec::with_capacity(items.len())));
                    None
                }
            };
            loop {
                let Some((items, next, built)) = frames.last_mut() else {
                    return value.expect("completed form");
                };
                if let Some(form) = value.take() {
                    built.push(form);
                }
                if *next < items.len() {
                    current = &items[*next];
                    *next += 1;
                    break;
                }
                let (_, _, built) = frames.pop().expect("pending list");
                value = Some(Self::List(built));
            }
        }
    }
}

impl Form {
    pub(crate) fn atom_text(&self) -> Option<&str> {
        match self {
            Self::Sym(text)
            | Self::Num(text)
            | Self::Reserved(text)
            | Self::Keyword(text)
            | Self::OtherLiteral(text) => Some(text),
            _ => None,
        }
    }

    #[cfg(test)]
    pub(crate) fn numeral_text(&self) -> Option<&str> {
        match self {
            Self::Num(text) => Some(text),
            _ => None,
        }
    }

    pub(crate) fn reserved(&self, name: &str) -> bool {
        matches!(self, Self::Reserved(text) if text == name)
    }

    #[cfg(test)]
    pub(crate) fn atom(text: &str) -> Self {
        if !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) {
            Self::Num(text.into())
        } else {
            Self::Sym(text.into())
        }
    }

    /// The head symbol of a list, if it is one.
    pub(crate) fn head(&self) -> Option<&str> {
        match self {
            Form::List(items) => items.first().and_then(Form::atom_text),
            _ => None,
        }
    }

    /// The arguments of a list of arity at least two, if any.
    pub(crate) fn args(&self) -> Option<&[Form]> {
        match self {
            Form::List(items) if items.len() >= 2 => Some(&items[1..]),
            _ => None,
        }
    }

    /// The text of a symbol form, if it is one.
    pub(crate) fn sym_text(&self) -> Option<&str> {
        match self {
            Form::Sym(text) => Some(text.as_str()),
            _ => None,
        }
    }

    /// The code points of a string form, if it is one.
    pub(crate) fn str_chars(&self) -> Option<&[CodePoint]> {
        match self {
            Form::Str(chars) => Some(chars),
            _ => None,
        }
    }

    /// Whether the symbol `name` occurs anywhere in the form.
    #[cfg(test)]
    pub(crate) fn contains_sym(&self, name: &str) -> bool {
        match self {
            Form::Sym(text) => text == name,
            Form::OtherLiteral(_)
            | Form::Num(_)
            | Form::Reserved(_)
            | Form::Keyword(_)
            | Form::Str(_) => false,
            Form::List(items) => items.iter().any(|item| item.contains_sym(name)),
        }
    }

    /// Replaces every occurrence of the symbol `name` by `value`.
    #[cfg(test)]
    pub(crate) fn subst(&self, name: &str, value: &Form) -> Form {
        match self {
            Form::Sym(text) if text == name => value.clone(),
            Form::Sym(text) => Form::Sym(text.clone()),
            Form::OtherLiteral(_) | Form::Num(_) | Form::Reserved(_) | Form::Keyword(_) => {
                self.clone()
            }
            Form::Str(chars) => Form::Str(chars.clone()),
            Form::List(items) => {
                Form::List(items.iter().map(|item| item.subst(name, value)).collect())
            }
        }
    }
}
