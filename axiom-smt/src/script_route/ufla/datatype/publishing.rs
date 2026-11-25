use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::binding::{Binding, Input, Lemma, Literal, Witness};
use super::{application, list, name, parse, quote, Mode, Schema, Ty};
use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::engine::datatype::signature::{
    Constructor, DatatypeSort, DeclaredConstructor, DeclaredSort, Signature,
};
use crate::reader::{SExpr, SExprKind, TokenKind};
use crate::script_route::ufla::{self, term};
use crate::term::{Context, Declaration, Operator, Sort, Term};

mod source_binding;

#[derive(Clone)]
enum Form {
    Literal(String),
    Numeric(String),
    Product,
}

#[derive(Clone)]
struct Macro {
    parameters: Vec<(String, Ty)>,
    result: Ty,
    body: SExpr,
}

struct Original {
    native: bool,
    input: Input,
    types: HashMap<Sort, Ty>,
    sorts: HashMap<Ty, Sort>,
    symbols: HashMap<String, Declaration>,
    numeric: HashMap<(String, Vec<Sort>, Sort), Declaration>,
    forms: HashMap<Term, Form>,
    macros: HashMap<String, Macro>,
}

fn error(error: crate::term::TermError) -> String {
    format!("datatype original: {error:?}")
}

impl Original {
    fn read(commands: &[&SExpr], control: &CheckControl) -> Result<Self, String> {
        Self::read_source(commands, false, control)
    }

    fn read_native(commands: &[&SExpr], control: &CheckControl) -> Result<Self, String> {
        Self::read_source(commands, true, control)
    }

    fn read_source(
        commands: &[&SExpr],
        native: bool,
        control: &CheckControl,
    ) -> Result<Self, String> {
        let schema = Schema::read_with_arrays(commands, native)?;
        let context = Context::try_new().map_err(error)?;
        let boolean = context.bool_sort();
        let mut original = Self {
            native,
            input: Input {
                context,
                signature: Signature::default(),
                declared: Vec::new(),
                assertions: Vec::new(),
            },
            types: HashMap::from([(boolean, Ty::Bool)]),
            sorts: HashMap::from([(Ty::Bool, boolean)]),
            symbols: HashMap::new(),
            numeric: HashMap::new(),
            forms: HashMap::new(),
            macros: HashMap::new(),
        };
        for (symbol, signature) in &schema.symbols {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let arguments = signature
                .arguments
                .iter()
                .map(|ty| original.sort(ty))
                .collect::<Result<Vec<_>, _>>()?;
            let result = original.sort(&signature.result)?;
            let declaration = original
                .input
                .context
                .declare(symbol, &arguments, result)
                .map_err(error)?;
            original.symbols.insert(symbol.clone(), declaration);
        }
        for (sort, constructors) in &schema.sorts {
            if constructors.is_empty() {
                continue;
            }
            let sort = original.sort(&Ty::Named(sort.clone()))?;
            let mut metadata = Vec::new();
            let mut declared = Vec::new();
            for constructor in constructors {
                let signature = &schema.symbols[constructor];
                let fields = signature
                    .arguments
                    .iter()
                    .map(|ty| original.sort(ty))
                    .collect::<Result<Vec<_>, _>>()?;
                metadata.push(Constructor {
                    declaration: original.symbols[constructor],
                    tester: original.symbols[&schema.testers[constructor]],
                    selectors: schema.fields[constructor]
                        .iter()
                        .map(|selector| original.symbols[selector])
                        .collect(),
                    fields,
                    finite: false,
                });
                declared.push(DeclaredConstructor {
                    name: constructor.clone(),
                    fields: signature.arguments.len(),
                });
            }
            original.input.signature.sorts.push(DatatypeSort {
                sort,
                constructors: metadata,
                finite: false,
            });
            original.input.declared.push(DeclaredSort {
                sort,
                constructors: declared,
            });
        }
        for command in commands {
            let parts = list(command)?;
            match parts.first().and_then(term::reserved) {
                Some("assert") => {
                    let [_, body] = parts else {
                        return Err("malformed original assertion".into());
                    };
                    let root = original.read_term(body, &schema, &HashMap::new(), 0, control)?;
                    if original.ty(root)? != Ty::Bool {
                        return Err("non-Boolean original assertion".into());
                    }
                    original.input.assertions.push(root);
                }
                Some("define-fun") => {
                    let [_, symbol, parameters, result, body] = parts else {
                        return Err("malformed original definition".into());
                    };
                    let symbol = name(symbol)?.to_owned();
                    if original.symbols.contains_key(&symbol)
                        || original.macros.contains_key(&symbol)
                    {
                        return Err("duplicate original definition".into());
                    }
                    let mut seen = HashSet::new();
                    let mut bindings = HashMap::new();
                    let mut params = Vec::new();
                    for parameter in list(parameters)? {
                        let [name_expr, ty] = list(parameter)? else {
                            return Err("malformed original parameter".into());
                        };
                        let n = name(name_expr)?.to_owned();
                        if !seen.insert(n.clone()) {
                            return Err("duplicate original parameter".into());
                        }
                        let ty = schema.ty(ty)?;
                        let sort = original.sort(&ty)?;
                        let declaration = original
                            .input
                            .context
                            .declare("parameter", &[], sort)
                            .map_err(error)?;
                        let term = original
                            .input
                            .context
                            .apply(declaration, &[])
                            .map_err(error)?;
                        bindings.insert(n.clone(), term);
                        params.push((n, ty));
                    }
                    let result = schema.ty(result)?;
                    let checked = original.read_term(body, &schema, &bindings, 0, control)?;
                    original.coerce(checked, &result)?;
                    original.macros.insert(
                        symbol,
                        Macro {
                            parameters: params,
                            result,
                            body: body.clone(),
                        },
                    );
                }
                Some(
                    "declare-datatype" | "declare-datatypes" | "declare-sort" | "define-sort"
                    | "declare-fun" | "declare-const",
                ) => {}
                _ => return Err("unsupported original datatype command".into()),
            }
        }
        Ok(original)
    }

    fn sort(&mut self, ty: &Ty) -> Result<Sort, String> {
        if let Some(&sort) = self.sorts.get(ty) {
            return Ok(sort);
        }
        let context = &mut self.input.context;
        let sort = match ty {
            Ty::Bool => context.bool_sort(),
            Ty::BitVec(width) => context.bit_vector_sort(*width).map_err(error)?,
            Ty::Real => {
                let plan = context.plan_real_sort().map_err(error)?;
                context.reserve_real_sort(plan).map_err(error)?;
                context.commit_real_sort(plan)
            }
            Ty::Int | Ty::Named(_) | Ty::Array(..) => {
                context.fresh_sort(ty.text()).map_err(error)?
            }
        };
        self.sorts.insert(ty.clone(), sort);
        self.types.insert(sort, ty.clone());
        Ok(sort)
    }

    fn ty(&self, term: Term) -> Result<Ty, String> {
        self.types
            .get(&self.input.context.term_sort(term).map_err(error)?)
            .cloned()
            .ok_or("an unregistered original sort".into())
    }

    fn numeric(
        &mut self,
        head: &str,
        arguments: &[Term],
        ty: &Ty,
        form: Form,
    ) -> Result<Term, String> {
        let sorts = arguments
            .iter()
            .map(|&term| self.input.context.term_sort(term).map_err(error))
            .collect::<Result<Vec<_>, _>>()?;
        let result = self.sort(ty)?;
        let key = (head.to_owned(), sorts.clone(), result);
        let declaration = if let Some(&declaration) = self.numeric.get(&key) {
            declaration
        } else {
            let declaration = self
                .input
                .context
                .declare(head, &sorts, result)
                .map_err(error)?;
            self.numeric.insert(key, declaration);
            declaration
        };
        let term = self
            .input
            .context
            .apply(declaration, arguments)
            .map_err(error)?;
        self.forms.insert(term, form);
        Ok(term)
    }

    fn coerce(&mut self, term: Term, expected: &Ty) -> Result<Term, String> {
        let actual = self.ty(term)?;
        if &actual == expected {
            return Ok(term);
        }
        if actual == Ty::Int && *expected == Ty::Real {
            return self.numeric(
                "to_real",
                &[term],
                expected,
                Form::Numeric("to_real".into()),
            );
        }
        Err("an original application has another sort".into())
    }

    fn read_term(
        &mut self,
        expression: &SExpr,
        schema: &Schema,
        bound: &HashMap<String, Term>,
        depth: usize,
        control: &CheckControl,
    ) -> Result<Term, String> {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if depth > crate::elaboration::MAX_EXPANSION_DEPTH
            || self.input.context.storage_stats().live_terms
                > crate::elaboration::MAX_EXPANDED_NODES
        {
            return Err("original datatype expansion limit".into());
        }
        if let SExprKind::Atom(token) = &expression.kind {
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) {
                if let Some(&term) = bound.get(&token.text) {
                    return Ok(term);
                }
                if let Some(&declaration) = self.symbols.get(&token.text) {
                    return self.input.context.apply(declaration, &[]).map_err(error);
                }
                if let Some(m) = self.macros.get(&token.text).cloned() {
                    if !m.parameters.is_empty() {
                        return Err("a macro lacks its arguments".into());
                    }
                    let term =
                        self.read_term(&m.body, schema, &HashMap::new(), depth + 1, control)?;
                    return self.coerce(term, &m.result);
                }
            }
            if token.kind == TokenKind::Numeral {
                let value: rug::Integer = token
                    .text
                    .parse()
                    .map_err(|_| "malformed original numeral")?;
                return self.numeric(
                    &format!("number:{value}"),
                    &[],
                    &Ty::Int,
                    Form::Literal(value.to_string()),
                );
            }
            if token.kind == TokenKind::Decimal {
                term::decimal(&token.text).ok_or("malformed original decimal")?;
                return self.numeric(
                    &format!("number:{}", token.text),
                    &[],
                    &Ty::Real,
                    Form::Literal(token.text.clone()),
                );
            }
            if let Some((value, width)) = ufla::mixed::literal(token.kind, &token.text)? {
                return self.numeric(
                    &format!("bv:{width}:{value}"),
                    &[],
                    &Ty::BitVec(width),
                    Form::Literal(format!("(_ bv{value} {width})")),
                );
            }
            return match name(expression)? {
                "true" => self.input.context.bool_const(true).map_err(error),
                "false" => self.input.context.bool_const(false).map_err(error),
                _ => Err("an unknown original symbol".into()),
            };
        }
        let items = list(expression)?;
        let head = items.first().ok_or("empty original application")?;
        if term::reserved(head) == Some("!") {
            return self.read_term(
                items.get(1).ok_or("empty original annotation")?,
                schema,
                bound,
                depth + 1,
                control,
            );
        }
        if term::reserved(head) == Some("let") {
            let [_, bindings, body] = items else {
                return Err("malformed original let".into());
            };
            let mut local = bound.clone();
            let mut seen = HashSet::new();
            for binding in list(bindings)? {
                let [symbol, value] = list(binding)? else {
                    return Err("malformed original binding".into());
                };
                let symbol = name(symbol)?.to_owned();
                if !seen.insert(symbol.clone()) {
                    return Err("duplicate original let binding".into());
                }
                let value = self.read_term(value, schema, bound, depth + 1, control)?;
                local.insert(symbol, value);
            }
            return self.read_term(body, schema, &local, depth + 1, control);
        }
        if term::reserved(head) == Some("as") {
            let [_, symbol, ty] = items else {
                return Err("malformed original qualification".into());
            };
            let result = self.read_term(symbol, schema, bound, depth + 1, control)?;
            if self.ty(result)? != schema.ty(ty)? {
                return Err("an original qualification has another instance".into());
            }
            return Ok(result);
        }
        if term::reserved(head) == Some("_") {
            let arena = term::Arena::new();
            let (value, sort) = ufla::mixed::application(expression, &[], &arena)?
                .ok_or("unsupported indexed original literal")?;
            let term::Sort::BitVec(width) = sort else {
                return Err("non-BV indexed original literal".into());
            };
            return self.numeric(
                &value,
                &[],
                &Ty::BitVec(width),
                Form::Literal(value.to_string()),
            );
        }
        let mut arguments = items[1..]
            .iter()
            .map(|expr| self.read_term(expr, schema, bound, depth + 1, control))
            .collect::<Result<Vec<_>, _>>()?;
        let tester = if let SExprKind::List(index) = &head.kind {
            if let [underscore, is, constructor] = index.as_slice() {
                if term::reserved(underscore) == Some("_") && name(is)? == "is" {
                    Some(
                        schema
                            .testers
                            .get(name(constructor)?)
                            .ok_or("unknown original tester")?
                            .clone(),
                    )
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        let head_name = tester.as_deref().or_else(|| term::atom(head));
        if let Some(symbol) = head_name {
            if let Some(&declaration) = self.symbols.get(symbol) {
                let expected = &schema.symbols[symbol].arguments;
                if expected.len() != arguments.len() {
                    return Err("wrong original arity".into());
                }
                for (argument, expected) in arguments.iter_mut().zip(expected) {
                    *argument = self.coerce(*argument, expected)?;
                }
                return self
                    .input
                    .context
                    .apply(declaration, &arguments)
                    .map_err(error);
            }
            if let Some(m) = self.macros.get(symbol).cloned() {
                if m.parameters.len() != arguments.len() {
                    return Err("wrong original macro arity".into());
                }
                let mut local = HashMap::new();
                for ((name, expected), argument) in m.parameters.iter().zip(arguments) {
                    local.insert(name.clone(), self.coerce(argument, expected)?);
                }
                let result = self.read_term(&m.body, schema, &local, depth + 1, control)?;
                return self.coerce(result, &m.result);
            }
        }
        let head_name = head_name.unwrap_or("");
        let mut types = arguments
            .iter()
            .map(|&term| self.ty(term))
            .collect::<Result<Vec<_>, _>>()?;
        if matches!(
            head_name,
            "=" | "distinct" | "ite" | "+" | "-" | "*" | "/" | "<" | "<=" | ">" | ">="
        ) && types.contains(&Ty::Real)
        {
            for (index, ty) in types.iter_mut().enumerate() {
                if *ty == Ty::Int {
                    arguments[index] = self.coerce(arguments[index], &Ty::Real)?;
                    *ty = Ty::Real;
                }
            }
        }
        let all = |ty: &Ty| types.iter().all(|actual| actual == ty);
        if self.native && head_name == "=" && arguments.len() > 2 {
            let mut pairs = Vec::new();
            for pair in arguments.windows(2) {
                control.poll().map_err(|e| format!("{e:?}"))?;
                pairs.push(self.input.context.equal(pair[0], pair[1]).map_err(error)?);
            }
            return self.input.context.and(&pairs).map_err(error);
        }
        let operator = match head_name {
            "=" if arguments.len() == 2 => Some(Operator::Equal),
            "distinct" => Some(Operator::Distinct),
            "not" => Some(Operator::Not),
            "and" => Some(Operator::And),
            "or" => Some(Operator::Or),
            "=>" => Some(Operator::Implies),
            "xor" => Some(Operator::Xor),
            "ite" => Some(Operator::Ite),
            _ => None,
        };
        if let Some(operator) = operator {
            if self.native && arguments.len() > 2 {
                if matches!(operator, Operator::And | Operator::Or | Operator::Xor) {
                    let mut term = arguments[0];
                    for &next in &arguments[1..] {
                        control.poll().map_err(|e| format!("{e:?}"))?;
                        term = self
                            .input
                            .context
                            .construct(operator, &[term, next])
                            .map_err(error)?;
                    }
                    return Ok(term);
                }
                if operator == Operator::Implies {
                    let mut term = *arguments.last().ok_or("missing implication result")?;
                    for &left in arguments[..arguments.len() - 1].iter().rev() {
                        control.poll().map_err(|e| format!("{e:?}"))?;
                        term = self
                            .input
                            .context
                            .construct(operator, &[left, term])
                            .map_err(error)?;
                    }
                    return Ok(term);
                }
            }
            return self
                .input
                .context
                .construct(operator, &arguments)
                .map_err(error);
        }
        if head_name == "select" {
            if let [Ty::Array(index, element), Ty::BitVec(actual)] = types.as_slice() {
                if index == actual {
                    return self.numeric(
                        "select",
                        &arguments,
                        &Ty::BitVec(*element),
                        Form::Numeric("select".into()),
                    );
                }
            }
        }
        if head_name == "store" {
            if let [Ty::Array(index, element), Ty::BitVec(actual_index), Ty::BitVec(actual_element)] =
                types.as_slice()
            {
                if index == actual_index && element == actual_element {
                    return self.numeric(
                        "store",
                        &arguments,
                        &Ty::Array(*index, *element),
                        Form::Numeric("store".into()),
                    );
                }
            }
        }
        if head_name == "to_real" && types == [Ty::Int] {
            return self.coerce(arguments[0], &Ty::Real);
        }
        let numeric = !types.is_empty()
            && types.iter().all(|ty| matches!(ty, Ty::Int | Ty::Real))
            && all(&types[0]);
        let result = match head_name {
            "+" | "*" if numeric && arguments.len() >= 2 => Some(types[0].clone()),
            "-" if numeric => Some(types[0].clone()),
            "/" if numeric && all(&Ty::Real) && arguments.len() == 2 => Some(Ty::Real),
            "div" | "mod" if all(&Ty::Int) && arguments.len() == 2 => Some(Ty::Int),
            "abs" if types == [Ty::Int] => Some(Ty::Int),
            "<" | "<=" | ">" | ">=" if numeric && arguments.len() >= 2 => Some(Ty::Bool),
            _ => None,
        };
        if let Some(result) = result {
            let form = if head_name == "*" {
                Form::Product
            } else {
                Form::Numeric(head_name.into())
            };
            return self.numeric(head_name, &arguments, &result, form);
        }
        let bv = if term::reserved(head) == Some("_") {
            expression
        } else {
            head
        };
        if self.native
            && arguments.len() > 2
            && matches!(
                head_name,
                "concat" | "bvand" | "bvor" | "bvxor" | "bvadd" | "bvmul"
            )
        {
            let mut term = arguments[0];
            for &next in &arguments[1..] {
                control.poll().map_err(|e| format!("{e:?}"))?;
                term = self.bit_vector(bv, &[term, next])?;
            }
            return Ok(term);
        }
        self.bit_vector(bv, &arguments)
    }

    fn bit_vector(&mut self, head: &SExpr, arguments: &[Term]) -> Result<Term, String> {
        let mut arena = term::Arena::new();
        let mut ids = Vec::new();
        for (index, &argument) in arguments.iter().enumerate() {
            let sort = match self.ty(argument)? {
                Ty::Bool => term::Sort::Bool,
                Ty::BitVec(w) => term::Sort::BitVec(w),
                _ => return Err("a code or numeric term under a BV operator".into()),
            };
            ids.push(arena.intern(term::Node::Var(index.to_string()), sort));
        }
        let (name, sort) =
            ufla::mixed::application(head, &ids, &arena)?.ok_or("unsupported original operator")?;
        let ty = match sort {
            term::Sort::Bool => Ty::Bool,
            term::Sort::BitVec(w) => Ty::BitVec(w),
            _ => return Err("an unsupported original BV conversion".into()),
        };
        self.numeric(&name, arguments, &ty, Form::Numeric(name.to_string()))
    }
}

pub(super) fn unsat(
    commands: &[&SExpr],
    mode: Mode,
    control: &Rc<CheckControl>,
) -> Option<UnsatEvidenceLevel> {
    prove(Original::read(commands, control).ok()?, mode, control)
}

pub(super) fn native_unsat(
    commands: &[&SExpr],
    source: &crate::query::QuerySnapshot,
    control: &Rc<CheckControl>,
) -> Option<UnsatEvidenceLevel> {
    control.poll().ok()?;
    let original = Original::read_native(commands, control).ok()?;
    source_binding::check(&original, source, control).ok()?;
    prove(original, Mode::BitVector, control)
}

fn prove(
    mut original: Original,
    mode: Mode,
    control: &Rc<CheckControl>,
) -> Option<UnsatEvidenceLevel> {
    let witnesses = original.witnesses(control).ok()?;
    let binding = Binding::new(&original.input, control).ok()?;
    for witness in &witnesses {
        binding.check(witness, control).ok()?;
    }
    let codes = binding.codes(control).ok()?;
    codes.check(&binding, control).ok()?;
    let round = Round::new(&original, witnesses, codes.width(), mode, control).ok()?;
    round.admit(&original, control).ok()?;
    let level = if matches!(mode, Mode::BitVector) {
        let refs: Vec<_> = round.forms.iter().collect();
        let logic = if original
            .types
            .values()
            .any(|ty| matches!(ty, Ty::Array(..)))
        {
            crate::query::Logic::QfAufbv
        } else {
            crate::query::Logic::QfUfBv
        };
        ufla::mixed::native(&refs, logic, control).ok()?.err()?
    } else {
        let mut script = term::ReadCache::datatype(matches!(mode, Mode::Real))
            .read(std::slice::from_ref(&round.forms))
            .ok()?;
        match ufla::refine::solve(
            &mut script,
            matches!(mode, Mode::Real),
            false,
            UnsatEvidenceLevel::Lemma,
            control,
        ) {
            ufla::refine::Outcome::Unsat(level) => level,
            _ => return None,
        }
    };
    control.poll().ok()?;
    level.satisfies(UnsatEvidenceLevel::Lemma).then_some(level)
}

impl Original {
    fn witnesses(&mut self, control: &CheckControl) -> Result<Vec<Witness>, String> {
        let mut reachable = HashSet::new();
        let mut pending = self.input.assertions.clone();
        while let Some(term) = pending.pop() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            if reachable.insert(term) {
                pending.extend(self.input.context.term(term).map_err(error)?.arguments());
            }
        }
        let mut constructors = Vec::new();
        let mut selectors = Vec::new();
        let mut terms: Vec<_> = reachable.into_iter().collect();
        terms.sort_unstable_by_key(|term| term.identity_key());
        for term in terms {
            let view = self.input.context.term(term).map_err(error)?;
            if let Operator::Apply(head) = view.operator {
                let arguments: Vec<_> = view.arguments().collect();
                for (sort, instance) in self.input.signature.sorts.iter().enumerate() {
                    for (index, constructor) in instance.constructors.iter().enumerate() {
                        if constructor.declaration == head {
                            constructors.push((term, sort, index, arguments.clone()));
                        }
                        for (field, &selector) in constructor.selectors.iter().enumerate() {
                            if selector == head {
                                selectors.push((term, sort, index, field, arguments[0]));
                            }
                        }
                    }
                }
            }
        }
        let mut witnesses = Vec::new();
        for (position, &(first, sort, index, ref a)) in constructors.iter().enumerate() {
            for &(second, other_sort, other_index, ref b) in &constructors[..position] {
                control.poll().map_err(|e| format!("{e:?}"))?;
                if self.input.context.storage_stats().live_terms
                    > crate::elaboration::MAX_EXPANDED_NODES
                {
                    return Err("datatype lemma expansion limit".into());
                }
                if sort != other_sort {
                    continue;
                }
                if index != other_index {
                    let equality = self.input.context.equal(first, second).map_err(error)?;
                    witnesses.push(Witness {
                        lemma: Lemma::Disjoint { first, second },
                        clause: vec![Literal {
                            equality,
                            positive: false,
                        }],
                    });
                } else {
                    for (field, (&left, &right)) in a.iter().zip(b).enumerate() {
                        let premise = self.input.context.equal(first, second).map_err(error)?;
                        let conclusion = self.input.context.equal(left, right).map_err(error)?;
                        witnesses.push(Witness {
                            lemma: Lemma::Injective {
                                first,
                                second,
                                field,
                            },
                            clause: vec![
                                Literal {
                                    equality: premise,
                                    positive: false,
                                },
                                Literal {
                                    equality: conclusion,
                                    positive: true,
                                },
                            ],
                        });
                    }
                }
            }
        }
        for (selector, sort, index, field, base) in selectors {
            let base_is_other = constructors
                .iter()
                .any(|&(term, s, c, _)| term == base && s == sort && c != index);
            if base_is_other {
                continue;
            }
            let base_is_constructor = constructors.iter().any(|&(term, _, _, _)| term == base);
            for &(constructor, s, c, ref arguments) in &constructors {
                control.poll().map_err(|e| format!("{e:?}"))?;
                if s != sort || c != index {
                    continue;
                }
                if base_is_constructor && constructor != base {
                    continue;
                }
                let conclusion = self
                    .input
                    .context
                    .equal(selector, arguments[field])
                    .map_err(error)?;
                let mut clause = Vec::new();
                let lemma = if base == constructor {
                    Lemma::Project {
                        selector,
                        constructor,
                        field,
                    }
                } else {
                    let equality = self.input.context.equal(base, constructor).map_err(error)?;
                    clause.push(Literal {
                        equality,
                        positive: false,
                    });
                    Lemma::Match {
                        selector,
                        constructor,
                        field,
                    }
                };
                clause.push(Literal {
                    equality: conclusion,
                    positive: true,
                });
                witnesses.push(Witness { lemma, clause });
            }
        }
        Ok(witnesses)
    }
}

struct Round {
    forms: Vec<SExpr>,
    witnesses: Vec<Witness>,
    width: u32,
    mode: Mode,
    terms: Vec<Term>,
}

fn node_name(term: Term) -> String {
    format!("dt!n{}", term.identity_key().3)
}

impl Round {
    fn nodes(
        original: &Original,
        witnesses: &[Witness],
        control: &CheckControl,
    ) -> Result<Vec<Term>, String> {
        let mut seen = HashSet::new();
        let mut pending = original.input.assertions.clone();
        pending.extend(
            witnesses
                .iter()
                .flat_map(|w| w.clause.iter().map(|lit| lit.equality)),
        );
        while let Some(term) = pending.pop() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            if seen.insert(term) {
                pending.extend(
                    original
                        .input
                        .context
                        .term(term)
                        .map_err(error)?
                        .arguments(),
                );
            }
        }
        let mut terms: Vec<_> = seen.into_iter().collect();
        terms.sort_unstable_by_key(|term| term.identity_key());
        Ok(terms)
    }

    fn lowered_sort(&self, ty: &Ty) -> Result<String, String> {
        match (ty, self.mode) {
            (Ty::Array(..), Mode::Integer | Mode::Real | Mode::Nonlinear) => {
                Err("an array outside the BV publishing lane".into())
            }
            (Ty::Named(_), Mode::BitVector) => Ok(format!("(_ BitVec {})", self.width)),
            (Ty::Named(_) | Ty::Int, Mode::Real) => Ok("Real".into()),
            (Ty::Named(_), _) => Ok("Int".into()),
            (Ty::Real, Mode::Integer | Mode::Nonlinear | Mode::BitVector) => {
                Err("a Real outside the real publishing lane".into())
            }
            (Ty::Int, Mode::BitVector)
            | (Ty::BitVec(_), Mode::Integer | Mode::Real | Mode::Nonlinear) => {
                Err("a numeric sort outside its publishing lane".into())
            }
            _ => Ok(ty.text()),
        }
    }

    fn body(&self, original: &Original, term: Term) -> Result<Option<String>, String> {
        let view = original.input.context.term(term).map_err(error)?;
        let args: Vec<_> = view.arguments().collect();
        let head = match view.operator {
            Operator::BoolConst(value) => return Ok(Some(value.to_string())),
            Operator::Equal => "=",
            Operator::Distinct => "distinct",
            Operator::Not => "not",
            Operator::And => "and",
            Operator::Or => "or",
            Operator::Implies => "=>",
            Operator::Xor => "xor",
            Operator::Ite => "ite",
            Operator::Apply(_) => match original.forms.get(&term) {
                None | Some(Form::Product) => return Ok(None),
                Some(Form::Literal(text)) => return Ok(Some(text.clone())),
                Some(Form::Numeric(head)) => {
                    if matches!(self.mode, Mode::Real)
                        && matches!(head.as_str(), "div" | "mod" | "abs")
                    {
                        return Err(
                            "an integer operation in the relaxed Real publishing lane".into()
                        );
                    }
                    if head == "to_real" {
                        if !matches!(self.mode, Mode::Real) {
                            return Err("to_real outside the real publishing lane".into());
                        }
                        return Ok(Some(quote(&node_name(args[0]))));
                    }
                    head
                }
            },
            _ => return Err("an unsupported original operator".into()),
        };
        if !matches!(
            head,
            "=" | "distinct" | "ite" | "and" | "or" | "not" | "=>" | "xor"
        ) && args
            .iter()
            .any(|&arg| matches!(original.ty(arg), Ok(Ty::Named(_))))
        {
            return Err("a datatype code below a numeric operator".into());
        }
        Ok(Some(application(
            head,
            &args
                .iter()
                .map(|&arg| quote(&node_name(arg)))
                .collect::<Vec<_>>(),
        )))
    }

    fn new(
        original: &Original,
        witnesses: Vec<Witness>,
        width: u32,
        mode: Mode,
        control: &CheckControl,
    ) -> Result<Self, String> {
        let terms = Self::nodes(original, &witnesses, control)?;
        let mut round = Self {
            forms: Vec::new(),
            witnesses,
            width,
            mode,
            terms,
        };
        let mut text = String::new();
        for &term in &round.terms {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let name = quote(&node_name(term));
            let sort = round.lowered_sort(&original.ty(term)?)?;
            if let Some(body) = round.body(original, term)? {
                text.push_str(&format!("(define-fun {name} () {sort} {body})\n"));
            } else {
                text.push_str(&format!("(declare-fun {name} () {sort})\n"));
            }
        }
        for &root in &original.input.assertions {
            text.push_str(&format!("(assert {})\n", quote(&node_name(root))));
        }
        for witness in &round.witnesses {
            text.push_str(&format!("(assert {})\n", Self::clause(witness)));
        }
        round.forms = parse(&text)?;
        Ok(round)
    }

    fn clause(witness: &Witness) -> String {
        let terms: Vec<_> = witness
            .clause
            .iter()
            .map(|literal| {
                let term = quote(&node_name(literal.equality));
                if literal.positive {
                    term
                } else {
                    format!("(not {term})")
                }
            })
            .collect();
        if terms.len() == 1 {
            terms[0].clone()
        } else {
            format!("(or {})", terms.join(" "))
        }
    }

    fn admit(&self, original: &Original, control: &CheckControl) -> Result<(), String> {
        let binding = Binding::new(&original.input, control)?;
        for witness in &self.witnesses {
            binding.check(witness, control)?;
        }
        let terms = Self::nodes(original, &self.witnesses, control)?;
        if terms != self.terms {
            return Err("a publishing round has another term map".into());
        }
        let mut counts: HashMap<Sort, usize> = HashMap::new();
        for &term in &terms {
            if matches!(original.ty(term)?, Ty::Named(_)) {
                *counts
                    .entry(original.input.context.term_sort(term).map_err(error)?)
                    .or_default() += 1;
            }
        }
        if matches!(self.mode, Mode::BitVector)
            && counts.values().any(|&count| {
                (usize::BITS - count.saturating_sub(1).leading_zeros()).max(1) > self.width
            })
        {
            return Err("a publishing BV code sort has insufficient capacity".into());
        }
        if self.forms.len() != terms.len() + original.input.assertions.len() + self.witnesses.len()
        {
            return Err("a publishing round has missing or extra forms".into());
        }
        for (&term, form) in terms.iter().zip(&self.forms) {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let parts = list(form)?;
            let n = node_name(term);
            let (sort, body) = match parts {
                [head, symbol, params, sort]
                    if term::atom(head) == Some("declare-fun")
                        && name(symbol)? == n
                        && list(params)?.is_empty() =>
                {
                    (sort, None)
                }
                [head, symbol, params, sort, body]
                    if term::atom(head) == Some("define-fun")
                        && name(symbol)? == n
                        && list(params)?.is_empty() =>
                {
                    (sort, Some(body))
                }
                _ => return Err("a publishing declaration differs from its original node".into()),
            };
            if !self.check_sort(sort, &original.ty(term)?) {
                return Err("a publishing declaration has another lowered sort".into());
            }
            let view = original.input.context.term(term).map_err(error)?;
            let arguments: Vec<_> = view.arguments().collect();
            match view.operator {
                Operator::Apply(_)
                    if !original.forms.contains_key(&term)
                        || matches!(original.forms.get(&term), Some(Form::Product)) =>
                {
                    if body.is_some() {
                        return Err("a free original value was defined or bounded".into());
                    }
                }
                Operator::Apply(_) => match &original.forms[&term] {
                    Form::Literal(text) => {
                        let expected = parse(text)?.remove(0);
                        if !body.is_some_and(|body| same(body, &expected)) {
                            return Err("a publishing literal differs".into());
                        }
                    }
                    Form::Numeric(head) if head == "to_real" && matches!(self.mode, Mode::Real) => {
                        if body.and_then(term::atom) != Some(node_name(arguments[0]).as_str()) {
                            return Err("a publishing to_real is not the identity".into());
                        }
                    }
                    Form::Numeric(head) => {
                        self.check_operation(original, head, &arguments, body)?;
                    }
                    Form::Product => unreachable!(),
                },
                Operator::BoolConst(value) => {
                    if body.and_then(term::atom) != Some(if value { "true" } else { "false" }) {
                        return Err("a publishing Boolean literal differs".into());
                    }
                }
                operator => {
                    let head = match operator {
                        Operator::Equal => "=",
                        Operator::Distinct => "distinct",
                        Operator::Not => "not",
                        Operator::And => "and",
                        Operator::Or => "or",
                        Operator::Implies => "=>",
                        Operator::Xor => "xor",
                        Operator::Ite => "ite",
                        _ => return Err("an unsupported publishing operator".into()),
                    };
                    self.check_operation(original, head, &arguments, body)?;
                }
            }
        }
        let mut forms = self.forms[terms.len()..].iter();
        for &root in &original.input.assertions {
            let parts = list(forms.next().ok_or("missing original root")?)?;
            if !matches!(parts, [head, body] if term::atom(head)==Some("assert") && term::atom(body)==Some(node_name(root).as_str()))
            {
                return Err("a publishing root differs from its original occurrence".into());
            }
        }
        for witness in &self.witnesses {
            let parts = list(forms.next().ok_or("missing datatype lemma")?)?;
            if !matches!(parts, [head, body] if term::atom(head)==Some("assert") && Self::check_clause(body, witness))
            {
                return Err("a publishing lemma differs from its checked clause".into());
            }
        }
        Ok(())
    }

    fn check_sort(&self, actual: &SExpr, original: &Ty) -> bool {
        let actual = match self.mode {
            Mode::Real => term::sort_of(actual, true),
            Mode::BitVector => ufla::mixed::sort(actual, &ufla::sort::Aliases::default(), false),
            Mode::Integer | Mode::Nonlinear => term::sort_of(actual, false),
        };
        match (original, self.mode, actual) {
            (Ty::Bool, _, Ok(term::Sort::Bool)) => true,
            (Ty::Named(_), Mode::BitVector, Ok(term::Sort::BitVec(width))) => width == self.width,
            (Ty::Named(_) | Ty::Int | Ty::Real, Mode::Real, Ok(term::Sort::Real)) => true,
            (Ty::Named(_) | Ty::Int, Mode::Integer | Mode::Nonlinear, Ok(term::Sort::Int)) => true,
            (Ty::BitVec(expected), Mode::BitVector, Ok(term::Sort::BitVec(actual))) => {
                *expected == actual
            }
            (
                Ty::Array(index, element),
                Mode::BitVector,
                Ok(term::Sort::Array(actual_index, actual_element)),
            ) => {
                *actual_index == term::Sort::BitVec(*index)
                    && *actual_element == term::Sort::BitVec(*element)
            }
            _ => false,
        }
    }

    fn check_clause(actual: &SExpr, witness: &Witness) -> bool {
        let literals = if witness.clause.len() == 1 {
            std::slice::from_ref(actual)
        } else {
            let Some(parts) = term::list(actual) else {
                return false;
            };
            if parts.first().and_then(term::atom) != Some("or") {
                return false;
            }
            &parts[1..]
        };
        literals.len() == witness.clause.len()
            && literals
                .iter()
                .zip(&witness.clause)
                .all(|(actual, expected)| {
                    let equality = if expected.positive {
                        actual
                    } else {
                        let Some([head, inner]) = term::list(actual) else {
                            return false;
                        };
                        if term::atom(head) != Some("not") {
                            return false;
                        }
                        inner
                    };
                    term::atom(equality) == Some(node_name(expected.equality).as_str())
                })
    }

    fn check_operation(
        &self,
        original: &Original,
        head: &str,
        arguments: &[Term],
        body: Option<&SExpr>,
    ) -> Result<(), String> {
        if matches!(self.mode, Mode::Real) && matches!(head, "div" | "mod" | "abs") {
            return Err("an integer operator in the Real publishing lane".into());
        }
        if !matches!(
            head,
            "=" | "distinct" | "ite" | "and" | "or" | "not" | "=>" | "xor"
        ) && arguments
            .iter()
            .any(|&arg| matches!(original.ty(arg), Ok(Ty::Named(_))))
        {
            return Err("a publishing code occurs under a numeric operator".into());
        }
        let body = list(body.ok_or("a non-free publishing node lacks its definition")?)?;
        let expected_head = parse(head)?.remove(0);
        if body.len() != arguments.len() + 1
            || !same(&body[0], &expected_head)
            || body[1..]
                .iter()
                .zip(arguments)
                .any(|(part, &argument)| term::atom(part) != Some(node_name(argument).as_str()))
        {
            return Err("a publishing operation has another head or operands".into());
        }
        Ok(())
    }
}

fn same(left: &SExpr, right: &SExpr) -> bool {
    match (&left.kind, &right.kind) {
        (SExprKind::Atom(a), SExprKind::Atom(b)) => a.kind == b.kind && a.text == b.text,
        (SExprKind::List(a), SExprKind::List(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests;
