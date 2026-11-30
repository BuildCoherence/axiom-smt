use std::collections::{HashMap, HashSet};

use super::{bit_vector, reserved, symbol};
use crate::reader::{SExpr, SExprKind, TokenKind};
use crate::script_route::ufla::model::Value;

#[derive(Clone)]
struct Constructor {
    sort: String,
    fields: Vec<SExpr>,
}

#[derive(Clone)]
struct Selector {
    constructor: String,
    index: usize,
    sort: String,
    result: SExpr,
}

#[derive(Default)]
pub(super) struct Declarations {
    sorts: HashSet<String>,
    uninterpreted: HashSet<String>,
    aliases: HashMap<String, SExpr>,
    constructors: HashMap<String, Constructor>,
    selectors: HashMap<String, Selector>,
    functions: HashMap<String, (Vec<SExpr>, SExpr)>,
}

fn list(expr: &SExpr) -> Result<&[SExpr], String> {
    match &expr.kind {
        SExprKind::List(items) => Ok(items),
        _ => Err("a declaration list expected".into()),
    }
}

fn name(expr: &SExpr) -> Result<&str, String> {
    symbol(expr).ok_or_else(|| "a declaration symbol expected".into())
}

fn zero(expr: &SExpr) -> bool {
    matches!(&expr.kind, SExprKind::Atom(t) if t.kind == TokenKind::Numeral && t.text == "0")
}

impl Declarations {
    pub(super) fn builtin_sorts_only(&self) -> bool {
        self.sorts.is_empty() && self.uninterpreted.is_empty()
    }

    pub(super) fn read(commands: &[&SExpr]) -> Result<Self, String> {
        let mut declared = Self::default();
        for command in commands {
            let items = list(command)?;
            match items.first().and_then(reserved) {
                Some("declare-sort") => {
                    let [_, sort, arity] = items else {
                        return Err("a malformed sort declaration".into());
                    };
                    if !zero(arity) {
                        return Err("a nonzero sort arity".into());
                    }
                    declared.uninterpreted.insert(name(sort)?.to_owned());
                }
                Some("define-sort") => {
                    let [_, sort, parameters, body] = items else {
                        return Err("a malformed sort definition".into());
                    };
                    if !list(parameters)?.is_empty() {
                        continue;
                    }
                    declared
                        .aliases
                        .insert(name(sort)?.to_owned(), body.clone());
                }
                Some("declare-datatype") => {
                    let [_, sort, _] = items else {
                        return Err("a malformed datatype declaration".into());
                    };
                    declared.sorts.insert(name(sort)?.to_owned());
                }
                Some("declare-datatypes") => {
                    let [_, sorts, bodies] = items else {
                        return Err("a malformed datatype group".into());
                    };
                    let sorts = list(sorts)?;
                    if sorts.len() != list(bodies)?.len() {
                        return Err("datatype sort and body counts differ".into());
                    }
                    for sort in sorts {
                        let [sort, arity] = list(sort)? else {
                            return Err("a malformed datatype sort".into());
                        };
                        if !zero(arity) {
                            return Err("a parameterized datatype".into());
                        }
                        declared.sorts.insert(name(sort)?.to_owned());
                    }
                }
                _ => {}
            }
        }
        for command in commands {
            let items = list(command)?;
            match items.first().and_then(reserved) {
                Some("declare-datatype") => {
                    declared.datatype(name(&items[1])?, &items[2])?;
                }
                Some("declare-datatypes") => {
                    for (sort, body) in list(&items[1])?.iter().zip(list(&items[2])?) {
                        declared.datatype(name(&list(sort)?[0])?, body)?;
                    }
                }
                Some("declare-const") => {
                    let [_, constant, sort] = items else {
                        return Err("a malformed constant declaration".into());
                    };
                    declared
                        .functions
                        .insert(name(constant)?.to_owned(), (Vec::new(), sort.clone()));
                }
                Some("declare-fun") => {
                    let [_, function, arguments, result] = items else {
                        return Err("a malformed function declaration".into());
                    };
                    declared.functions.insert(
                        name(function)?.to_owned(),
                        (list(arguments)?.to_vec(), result.clone()),
                    );
                }
                Some("define-fun") => {
                    let [_, function, parameters, result, _] = items else {
                        return Err("a malformed function definition".into());
                    };
                    let arguments = list(parameters)?
                        .iter()
                        .map(|parameter| {
                            let [_, sort] = list(parameter)? else {
                                return Err("a malformed function parameter".into());
                            };
                            Ok(sort.clone())
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    declared
                        .functions
                        .insert(name(function)?.to_owned(), (arguments, result.clone()));
                }
                _ => {}
            }
        }
        Ok(declared)
    }

    fn datatype(&mut self, sort: &str, body: &SExpr) -> Result<(), String> {
        let constructors = list(body)?;
        if constructors.is_empty() {
            return Err("a datatype without constructors".into());
        }
        for constructor in constructors {
            let fields = list(constructor)?;
            let constructor = fields.first().ok_or("an empty constructor")?;
            let constructor = name(constructor)?;
            let mut field_sorts = Vec::new();
            for (index, field) in fields[1..].iter().enumerate() {
                let [selector, result] = list(field)? else {
                    return Err("a malformed datatype field".into());
                };
                if self
                    .selectors
                    .insert(
                        name(selector)?.to_owned(),
                        Selector {
                            constructor: constructor.to_owned(),
                            index,
                            sort: sort.to_owned(),
                            result: result.clone(),
                        },
                    )
                    .is_some()
                {
                    return Err("a repeated datatype selector".into());
                }
                field_sorts.push(result.clone());
            }
            if self
                .constructors
                .insert(
                    constructor.to_owned(),
                    Constructor {
                        sort: sort.to_owned(),
                        fields: field_sorts,
                    },
                )
                .is_some()
            {
                return Err("a repeated datatype constructor".into());
            }
        }
        Ok(())
    }

    fn resolve<'a>(&'a self, mut sort: &'a SExpr) -> Result<&'a SExpr, String> {
        for _ in 0..=self.aliases.len() {
            let Some(body) = symbol(sort).and_then(|sort| self.aliases.get(sort)) else {
                return Ok(sort);
            };
            sort = body;
        }
        Err("a cyclic sort alias".into())
    }

    fn same_sort(&self, left: &SExpr, right: &SExpr) -> Result<bool, String> {
        let (left, right) = (self.resolve(left)?, self.resolve(right)?);
        Ok(match (&left.kind, &right.kind) {
            (SExprKind::Atom(a), SExprKind::Atom(b)) => {
                a.text == b.text
                    && (a.kind == b.kind
                        || matches!(a.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol)
                            && matches!(b.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol))
            }
            (SExprKind::List(a), SExprKind::List(b)) if a.len() == b.len() => {
                let mut same = true;
                for (a, b) in a.iter().zip(b) {
                    same &= self.same_sort(a, b)?;
                }
                same
            }
            _ => false,
        })
    }

    pub(super) fn signature(
        &self,
        name: &str,
        parameters: &[(String, SExpr)],
        result: &SExpr,
    ) -> Result<(), String> {
        if self.sorts.is_empty() && self.uninterpreted.is_empty() {
            return Ok(());
        }
        if let Some((arguments, expected)) = self.functions.get(name) {
            if arguments.len() != parameters.len() || !self.same_sort(expected, result)? {
                return Err("a model function signature differs from its declaration".into());
            }
            for (expected, (_, actual)) in arguments.iter().zip(parameters) {
                if !self.same_sort(expected, actual)? {
                    return Err("a model parameter sort differs from its declaration".into());
                }
            }
        }
        if let Some(selector) = self.selectors.get(name) {
            let [(_, parameter)] = parameters else {
                return Err("a selector model has another arity".into());
            };
            if symbol(self.resolve(parameter)?) != Some(selector.sort.as_str())
                || !self.same_sort(&selector.result, result)?
            {
                return Err("a selector model has another signature".into());
            }
        }
        if self.constructors.contains_key(name) {
            return Err("a model overrides a datatype constructor".into());
        }
        Ok(())
    }

    pub(super) fn check_type(&self, value: &Value, sort: &SExpr) -> Result<(), String> {
        if self.sorts.is_empty() && self.uninterpreted.is_empty() {
            return bit_vector::check_type(value, sort);
        }
        self.check_bound_type(value, sort)
    }

    pub(super) fn check_bound_type(&self, value: &Value, sort: &SExpr) -> Result<(), String> {
        let mut pending = vec![(value, sort)];
        while let Some((value, sort)) = pending.pop() {
            let sort = self.resolve(sort)?;
            if let Some(sort) = symbol(sort) {
                match value {
                    Value::Bool(_) if sort == "Bool" => {}
                    Value::Number(n) if sort == "Real" || (sort == "Int" && n.denom() == &1) => {}
                    Value::Uninterpreted(actual, _)
                        if self.uninterpreted.contains(sort) && actual == sort => {}
                    Value::Datatype(constructor, fields) if self.sorts.contains(sort) => {
                        let declared = self
                            .constructors
                            .get(constructor)
                            .ok_or("an undeclared model constructor")?;
                        if declared.sort != sort || declared.fields.len() != fields.len() {
                            return Err(
                                "a datatype value has another declared sort or arity".into()
                            );
                        }
                        pending.extend(fields.iter().zip(&declared.fields));
                    }
                    _ => return Err("a model value has another declared sort".into()),
                }
                continue;
            }
            let items = list(sort)?;
            if items.len() == 3 && symbol(&items[0]) == Some("Array") {
                let Value::Array(array) = value else {
                    return Err("a non-array model value".into());
                };
                bit_vector::check_type(value, sort)?;
                pending.push((&array.default, &items[2]));
                pending.extend(array.entries.values().map(|value| (value, &items[2])));
                if symbol(self.resolve(&items[1])?) == Some("Int")
                    && (array.index_width.is_some()
                        || array.entries.keys().any(|index| index.denom() != &1))
                {
                    return Err("an array index has another declared sort".into());
                }
            } else if items.len() == 3
                && reserved(&items[0]) == Some("_")
                && symbol(&items[1]) == Some("BitVec")
            {
                bit_vector::check_type(value, sort)?;
            } else {
                return Err("an unsupported model sort".into());
            }
        }
        Ok(())
    }

    pub(super) fn qualified(&self, expr: &SExpr) -> Result<Option<Value>, String> {
        let items = list(expr)?;
        if items.first().and_then(reserved) != Some("as") {
            return Ok(None);
        }
        let [_, atom, sort] = items else {
            return Err("a malformed qualified value".into());
        };
        let atom = name(atom)?;
        let sort = symbol(self.resolve(sort)?).ok_or("a nonmonomorphic qualified value")?;
        let value = if self.uninterpreted.contains(sort) {
            Value::Uninterpreted(sort.to_owned(), atom.to_owned())
        } else {
            self.constructor(atom, &[])?
                .ok_or("an undeclared qualified constructor")?
        };
        self.check_type(&value, &items[2])?;
        Ok(Some(value))
    }

    pub(super) fn check_qualification(&self, value: &Value, sort: &SExpr) -> Result<(), String> {
        let sort = self.resolve(sort)?;
        match symbol(sort) {
            Some("Bool" | "Int" | "Real") => bit_vector::typed(value, sort),
            _ => self.check_type(value, sort),
        }
    }

    pub(super) fn constructor(
        &self,
        name: &str,
        arguments: &[Value],
    ) -> Result<Option<Value>, String> {
        let Some(constructor) = self.constructors.get(name) else {
            return Ok(None);
        };
        if constructor.fields.len() != arguments.len() {
            return Err("a constructor has another arity".into());
        }
        for (argument, sort) in arguments.iter().zip(&constructor.fields) {
            self.check_type(argument, sort)?;
        }
        Ok(Some(Value::Datatype(name.to_owned(), arguments.to_vec())))
    }

    pub(super) fn qualified_application(
        &self,
        head: &SExpr,
        arguments: &[Value],
    ) -> Result<Option<Value>, String> {
        let SExprKind::List(items) = &head.kind else {
            return Ok(None);
        };
        if items.first().and_then(reserved) != Some("as") {
            return Ok(None);
        }
        let [_, constructor, sort] = items.as_slice() else {
            return Err("a malformed qualified constructor".into());
        };
        let value = self
            .constructor(name(constructor)?, arguments)?
            .ok_or("an undeclared qualified constructor")?;
        self.check_type(&value, sort)?;
        Ok(Some(value))
    }

    pub(super) fn tester(
        &self,
        head: &SExpr,
        arguments: &[Value],
    ) -> Result<Option<Value>, String> {
        let SExprKind::List(items) = &head.kind else {
            return Ok(None);
        };
        if items.first().and_then(reserved) != Some("_")
            || items.get(1).and_then(symbol) != Some("is")
        {
            return Ok(None);
        }
        let [_, _, constructor] = items.as_slice() else {
            return Err("a malformed datatype tester".into());
        };
        let name = name(constructor)?;
        let expected = self
            .constructors
            .get(name)
            .ok_or("an undeclared tested constructor")?;
        let [Value::Datatype(actual, fields)] = arguments else {
            return Err("a tester needs one datatype argument".into());
        };
        let actual_declared = self
            .constructors
            .get(actual)
            .ok_or("an undeclared tested value")?;
        if expected.sort != actual_declared.sort || actual_declared.fields.len() != fields.len() {
            return Err("a tester argument has another datatype sort".into());
        }
        Ok(Some(Value::Bool(actual == name)))
    }

    pub(super) fn selector(
        &self,
        name: &str,
        arguments: &[Value],
    ) -> Result<Option<Value>, String> {
        let Some(selector) = self.selectors.get(name) else {
            return Ok(None);
        };
        let [Value::Datatype(constructor, fields)] = arguments else {
            return Err("a selector needs one datatype argument".into());
        };
        let actual = self
            .constructors
            .get(constructor)
            .ok_or("an undeclared selected value")?;
        if actual.sort != selector.sort || actual.fields.len() != fields.len() {
            return Err("a selector argument has another datatype sort".into());
        }
        if *constructor == selector.constructor {
            let value = fields
                .get(selector.index)
                .ok_or("a missing constructor field")?;
            self.check_type(value, &selector.result)?;
            return Ok(Some(value.clone()));
        }
        Ok(None)
    }
}
