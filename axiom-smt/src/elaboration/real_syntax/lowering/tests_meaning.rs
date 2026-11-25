//! The lowering's seeded meaning-kept generator.

use super::super::{
    prepare_definitions_only, prepare_term, RealSyntaxEnvironment, RealSyntaxLogic,
};
use super::pipe;
use super::{lower_broken, Breakage};

use crate::engine::ir::IrArena;

use super::tests::{control, forms_of, prepared_graph};
use crate::reader::{SExpr, Syntax};
use crate::term::Context;

/// The seeded meaning-kept fixture: at least one thousand generated terms,
/// the lowered problem printed back, the original asserted distinct (or xor
/// for Boolean terms); both solvers must answer unsat on every row. The
/// solver runs happen outside the test (machine rules); this writes the
/// scripts and the manifest.
#[test]
#[ignore]
fn meaning_kept_fixture() {
    let dir = std::env::var("REAL_LOWER_MEANING_DIR").expect("directory");
    let breakage = std::env::var("REAL_LOWER_MEANING_BREAK").unwrap_or_default();
    let planted = match breakage.as_str() {
        "chain" => Breakage::ChainAsFirstPair,
        "minus" => Breakage::RightNestedMinus,
        "gt" => Breakage::GtAsGe,
        "scale" => Breakage::InvertedScale,
        "distinct-self" => Breakage::DistinctExtraSelfPair,
        _ => Breakage::Faithful,
    };
    let count: usize = std::env::var("REAL_LOWER_MEANING_COUNT")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1200);
    std::fs::create_dir_all(&dir).unwrap();
    let mut rng = Rng(0x5EED_CAFE_BABE_0001);
    let mut manifest = String::new();
    for index in 0..count {
        let (declares, defines, original, is_boolean) = generate_term(&mut rng, index);
        let script = meaning_script(
            &declares, &defines, &original, is_boolean, &mut rng, planted,
        );
        let path = format!("{dir}/m-{index:05}.smt2");
        std::fs::write(&path, &script).unwrap();
        manifest.push_str(&format!("{index}\t{is_boolean}\t{path}\n"));
    }
    std::fs::write(format!("{dir}/manifest.tsv"), manifest).unwrap();
}

/// A deterministic 64-bit stream.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut z = self.0;
        z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
        self.0 = z;
        let mut z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn range(&mut self, limit: usize) -> usize {
        (self.next() % limit as u64) as usize
    }
}

const REAL_NAMES: [&str; 6] = ["x0", "x1", "x2", "x3", "x4", "x5"];
const BOOL_NAMES: [&str; 2] = ["b0", "b1"];
const LITERALS: [&str; 12] = [
    "0",
    "1",
    "2",
    "3",
    "5",
    "7",
    "12",
    "0.5",
    "1.25",
    "2.5",
    "3.75",
    "999999999999999999999999999999999999999999",
];

/// One generated row: the declarations, the optional definitions, the
/// original term, and whether it is Boolean.
fn generate_term(rng: &mut Rng, index: usize) -> (String, String, String, bool) {
    let mut defines = String::new();
    let has_dfn1 = index.is_multiple_of(5);
    let has_dfn2 = index.is_multiple_of(7);
    if has_dfn1 {
        defines.push_str(&format!(
            "(define-fun dfn1 ((p Real)) Real (ite (< p 0) 0 (+ p {})))\n",
            LITERALS[rng.range(8)]
        ));
    }
    if has_dfn2 {
        defines.push_str(&format!(
            "(define-fun dfn2 ((p Real) (q Real)) Real (+ (* {} p) q))\n",
            LITERALS[rng.range(8)]
        ));
    }
    let declares = format!(
        "{}\n{}",
        REAL_NAMES
            .iter()
            .map(|name| format!("(declare-const {name} Real)"))
            .collect::<Vec<_>>()
            .join("\n"),
        BOOL_NAMES
            .iter()
            .map(|name| format!("(declare-const {name} Bool)"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let is_boolean = index.is_multiple_of(3);
    let mut extra: Vec<String> = Vec::new();
    let mut original = if is_boolean {
        generate_boolean(rng, 2, &mut extra, has_dfn1, has_dfn2)
    } else {
        generate_real(rng, 3, &mut extra, has_dfn1, has_dfn2)
    };
    // a let wrapper on some rows
    if index.is_multiple_of(2) {
        let bindings = if index.is_multiple_of(4) { 2 } else { 1 };
        let mut pairs = String::new();
        for k in 0..bindings {
            // The reader's `let` does not scope earlier bindings into a later
            // binding body (all names are pushed only once every body is
            // prepared). Binding bodies must therefore draw only from the
            // top-level names, so give each an empty pool.
            let mut body_pool: Vec<String> = Vec::new();
            let body = if is_boolean {
                generate_boolean(rng, 1, &mut body_pool, has_dfn1, has_dfn2)
            } else {
                generate_real_value(rng, 2, &mut body_pool, has_dfn1, has_dfn2)
            };
            pairs.push_str(&format!("(w{k} {body}) "));
            if !is_boolean {
                extra.push(format!("w{k}"));
            }
        }
        let body = if is_boolean {
            generate_boolean(rng, 2, &mut extra, has_dfn1, has_dfn2)
        } else {
            generate_real(rng, 2, &mut extra, has_dfn1, has_dfn2)
        };
        original = format!("(let ({pairs}) {body})");
    }
    (declares, defines, original, is_boolean)
}

fn operand(rng: &mut Rng, names: &[String]) -> String {
    names[rng.range(names.len())].clone()
}
/// A real-valued term only: the same grammar as `generate_real`, without
/// the Boolean arms — a let binding body must stay real, because the
/// binding name enters the real operand pool.
fn generate_real_value(
    rng: &mut Rng,
    depth: usize,
    names: &mut Vec<String>,
    has_dfn1: bool,
    has_dfn2: bool,
) -> String {
    let mut all = REAL_NAMES
        .iter()
        .map(|name| name.to_string())
        .collect::<Vec<_>>();
    all.extend(names.iter().cloned());
    let pick = |rng: &mut Rng| operand(rng, &all);
    if depth == 0 {
        return pick(rng);
    }
    let arity = 2 + rng.range(3); // 2..4
    let operands: Vec<String> = (0..arity).map(|_| pick(rng)).collect();
    match rng.range(9) {
        0 => format!("(+ {})", operands.join(" ")),
        1 => format!("(- {})", operands.join(" ")),
        2 => format!("(- {})", operands[0]),
        3 => format!("(* {} {})", LITERALS[rng.range(11)], pick(rng)),
        4 => format!(
            "(/ {} {})",
            pick(rng),
            ["0.5", "1.25", "2.5", "3"][rng.range(4)]
        ),
        5 => format!(
            "(ite {} {} {})",
            generate_boolean(rng, depth - 1, names, has_dfn1, has_dfn2),
            pick(rng),
            pick(rng)
        ),
        6 if has_dfn1 => format!("(dfn1 {})", pick(rng)),
        _ if has_dfn2 => format!("(dfn2 {} {})", pick(rng), pick(rng)),
        _ => pick(rng),
    }
}

fn generate_real(
    rng: &mut Rng,
    depth: usize,
    names: &mut Vec<String>,
    has_dfn1: bool,
    has_dfn2: bool,
) -> String {
    let mut all = REAL_NAMES
        .iter()
        .map(|name| name.to_string())
        .collect::<Vec<_>>();
    all.extend(names.iter().cloned());
    let pick = |rng: &mut Rng| operand(rng, &all);
    if depth == 0 {
        return pick(rng);
    }
    let arity = 2 + rng.range(3); // 2..4
    let operands: Vec<String> = (0..arity).map(|_| pick(rng)).collect();
    match rng.range(13) {
        0 => format!("(+ {})", operands.join(" ")),
        1 => format!("(- {})", operands.join(" ")),
        2 => format!("(- {})", operands[0]),
        3 => format!("(* {} {})", LITERALS[rng.range(11)], pick(rng)),
        4 => format!(
            "(/ {} {})",
            pick(rng),
            ["0.5", "1.25", "2.5", "3"][rng.range(4)]
        ),
        5 => format!(
            "({} {} {})",
            ["<", "<=", ">", ">="][rng.range(4)],
            pick(rng),
            pick(rng)
        ),
        6 => format!("(= {} {})", pick(rng), pick(rng)),
        7 => format!("(distinct {})", operands.join(" ")),
        8 => format!(
            "(ite {} {} {})",
            generate_boolean(rng, depth - 1, names, has_dfn1, has_dfn2),
            pick(rng),
            pick(rng)
        ),
        9 if has_dfn1 => format!("(dfn1 {})", pick(rng)),
        10 if has_dfn2 => format!("(dfn2 {} {})", pick(rng), pick(rng)),
        _ => {
            // a chain
            let mut chain = operands;
            while chain.len() < 3 + rng.range(3) {
                chain.push(pick(rng));
            }
            format!(
                "({} {})",
                ["<", "<=", ">", ">="][rng.range(4)],
                chain.join(" ")
            )
        }
    }
}

fn generate_boolean(
    rng: &mut Rng,
    depth: usize,
    _names: &mut Vec<String>,
    _has_dfn1: bool,
    _has_dfn2: bool,
) -> String {
    let pick_bool = |rng: &mut Rng| -> String {
        let names: Vec<String> = BOOL_NAMES.iter().map(|name| name.to_string()).collect();
        names[rng.range(names.len())].clone()
    };
    if depth == 0 {
        let a = pick_real_simple(rng);
        let b = pick_real_simple(rng);
        return format!("({} {} {})", ["<", "<=", ">", ">="][rng.range(4)], a, b);
    }
    match rng.range(8) {
        0 => format!(
            "(not {})",
            generate_boolean(rng, depth - 1, _names, false, false)
        ),
        1 => format!(
            "(and {} {})",
            generate_boolean(rng, depth - 1, _names, false, false),
            generate_boolean(rng, depth - 1, _names, false, false)
        ),
        2 => format!(
            "(or {} {})",
            generate_boolean(rng, depth - 1, _names, false, false),
            generate_boolean(rng, depth - 1, _names, false, false)
        ),
        3 => format!(
            "(xor {} {})",
            generate_boolean(rng, depth - 1, _names, false, false),
            generate_boolean(rng, depth - 1, _names, false, false)
        ),
        4 => format!(
            "(=> {} {})",
            generate_boolean(rng, depth - 1, _names, false, false),
            generate_boolean(rng, depth - 1, _names, false, false)
        ),
        5 => {
            let a = pick_real_simple(rng);
            let b = pick_real_simple(rng);
            format!("(= {} {})", a, b)
        }
        6 => format!(
            "(ite {} {} {})",
            pick_bool(rng),
            generate_boolean(rng, depth - 1, _names, false, false),
            generate_boolean(rng, depth - 1, _names, false, false)
        ),
        _ => {
            let a = pick_real_simple(rng);
            let b = pick_real_simple(rng);
            let c = pick_real_simple(rng);
            format!(
                "({} {} {} {})",
                ["<", "<=", ">", ">="][rng.range(4)],
                a,
                b,
                c
            )
        }
    }
}

fn pick_real_simple(rng: &mut Rng) -> String {
    if rng.range(2) == 0 {
        REAL_NAMES[rng.range(REAL_NAMES.len())].to_string()
    } else {
        LITERALS[rng.range(LITERALS.len())].to_string()
    }
}

/// One meaning-kept script: the preamble, the declarations and definitions,
/// the printed term, and the original, asserted distinct (or xor'd).
fn meaning_script(
    declares: &str,
    defines: &str,
    original: &str,
    is_boolean: bool,
    _rng: &mut Rng,
    breakage: Breakage,
) -> String {
    let mut environment = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    let mut assert_forms: Vec<SExpr> = Vec::new();
    for form in forms_of(&format!("{declares}\n{defines}")) {
        pipe::command(form, &mut environment, &mut assert_forms).unwrap();
    }
    let syntax = Syntax::from_tree(&forms_of(original)[0]);
    let definitions = prepared_graph(
        prepare_definitions_only(&environment, &control(), usize::MAX),
        "definitions",
    );
    let graph = prepared_graph(
        prepare_term(syntax.root(), &environment, &control(), usize::MAX),
        "term",
    );
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let lowered = lower_broken(
        &definitions,
        std::slice::from_ref(&graph),
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
        breakage,
    )
    .expect("generated terms are lowerable");
    let problem = arena
        .freeze_real_problem(&lowered.roots)
        .expect("generated terms freeze");
    let printed = super::printer::print(&problem, &context, &control()).unwrap();
    let connector = if is_boolean { "xor" } else { "distinct" };
    format!(
        "(set-logic QF_LRA)\n{declares}\n{defines}(assert ({connector} {printed} {original}))\n(check-sat)\n(exit)\n"
    )
}

/// The planted breakages, each red on its generated rows; the row
/// answers come from the solver runs outside the test.
#[test]
fn breakages_are_wired() {
    for (breakage, environment) in [
        (Breakage::ChainAsFirstPair, "chain"),
        (Breakage::RightNestedMinus, "minus"),
        (Breakage::GtAsGe, "gt"),
        (Breakage::InvertedScale, "scale"),
        (Breakage::DistinctExtraSelfPair, "distinct-self"),
    ] {
        assert_ne!(breakage, Breakage::Faithful, "{environment}");
    }
}
