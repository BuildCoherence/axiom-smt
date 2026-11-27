#!/usr/bin/env python3
"""Generate exact QF_UFLRA queries and validate them with qualified references."""

import argparse
from dataclasses import dataclass, field, replace
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import re
import sys

import qbench
from fuzz_harness import (
    FuzzCase,
    GeneratorIdentity,
    MetamorphicCase,
    MetamorphIdentity,
    PlannedCase,
    StrictOracle,
    SubprocessRunner,
    bounded_map,
    canonical_json,
    qualified_reference_specs,
)
import fuzz_harness as harness

REFERENCE_BINARIES = harness.default_reference_binaries(qbench.DATA, qbench.REFERENCE_BINARIES)


LOGIC = "QF_UFLRA"
GENERATOR = GeneratorIdentity("qf_uflra", "1")
TRANSFORM_VERSION = "1"
RECEIPT_SCHEMA = "axiom-fuzz-qf-uflra-reference-v1"
PROFILES = ("mixed", "sat", "unsat")
DEFAULT_CASES = 100
DEFAULT_JOBS = 8
DEFAULT_TIMEOUT_SECONDS = 10.0
DEFAULT_AUDIT_EVERY = 1000
MAX_RANDOM_NUMERATOR = 9
MAX_RANDOM_DENOMINATOR = 9
RATIONAL_RESPELL_FACTOR = 2
IDENTIFIER = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
RESERVED_SYMBOLS = frozenset({
    "BINARY", "DECIMAL", "HEXADECIMAL", "NUMERAL", "STRING", "_", "!", "as",
    "let", "exists", "forall", "match", "par", "assert", "check-sat",
    "check-sat-assuming", "declare-const", "declare-datatype", "declare-datatypes",
    "declare-fun", "declare-sort", "define-fun", "define-fun-rec", "define-funs-rec",
    "define-sort", "echo", "exit", "get-assertions", "get-assignment", "get-info",
    "get-model", "get-option", "get-proof", "get-unsat-assumptions", "get-unsat-core",
    "get-value", "pop", "push", "reset", "reset-assertions", "set-info", "set-logic",
    "set-option", "Bool", "Int", "Real", "String",
})
REAL = "Real"
FREE_SORT = "U"


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _valid_identifier(value):
    return type(value) is str and IDENTIFIER.fullmatch(value) and value not in RESERVED_SYMBOLS


def render_rational(value, spelling_factor=1):
    """Render one exact rational as an SMT-LIB Real term."""
    value = Fraction(value)
    _require(type(spelling_factor) is int and spelling_factor > 0,
             "rational spelling factor must be a positive integer")
    numerator = value.numerator * spelling_factor
    denominator = value.denominator * spelling_factor

    def integer(number):
        return str(number) if number >= 0 else f"(- {-number})"

    if denominator == 1:
        return integer(numerator)
    return f"(/ {integer(numerator)} {denominator})"


@dataclass(frozen=True)
class Term:
    """Represent one typed linear or uninterpreted SMT-LIB term."""

    sort: str
    operator: str
    arguments: tuple = ()
    value: object = None
    spelling_factor: int = 1

    def __post_init__(self):
        _require(self.sort in (REAL, FREE_SORT), "term sort differs")
        _require(self.operator in ("symbol", "rational", "application", "sum", "scale"),
                 "term operator differs")
        _require(type(self.arguments) is tuple, "term arguments must be a tuple")
        if self.operator == "symbol":
            _require(_valid_identifier(self.value), "symbol name differs")
            _require(not self.arguments and self.spelling_factor == 1,
                     "symbol payload differs")
        elif self.operator == "rational":
            _require(self.sort == REAL and isinstance(self.value, Fraction),
                     "rational term differs")
            _require(not self.arguments and type(self.spelling_factor) is int
                     and self.spelling_factor > 0,
                     "rational payload differs")
        elif self.operator == "application":
            _require(_valid_identifier(self.value), "function name differs")
            _require(self.arguments and self.spelling_factor == 1,
                     "function application differs")
        elif self.operator == "sum":
            _require(self.sort == REAL and len(self.arguments) >= 2,
                     "sum requires two Real terms")
            _require(all(term.sort == REAL for term in self.arguments),
                     "sum argument sort differs")
            _require(self.value is None and self.spelling_factor == 1,
                     "sum payload differs")
        else:
            _require(self.sort == REAL and isinstance(self.value, Fraction),
                     "scale coefficient differs")
            _require(len(self.arguments) == 1 and self.arguments[0].sort == REAL,
                     "scale argument differs")
            _require(self.spelling_factor == 1, "scale spelling differs")

    @classmethod
    def symbol(cls, name, sort):
        return cls(sort, "symbol", value=name)

    @classmethod
    def rational(cls, value):
        return cls(REAL, "rational", value=Fraction(value))

    @classmethod
    def application(cls, name, arguments, result_sort):
        return cls(result_sort, "application", tuple(arguments), name)

    @classmethod
    def sum(cls, *terms):
        return cls(REAL, "sum", tuple(terms))

    @classmethod
    def scale(cls, coefficient, term):
        return cls(REAL, "scale", (term,), Fraction(coefficient))

    def render(self):
        if self.operator == "symbol":
            return self.value
        if self.operator == "rational":
            return render_rational(self.value, self.spelling_factor)
        if self.operator == "application":
            return f"({self.value} {' '.join(term.render() for term in self.arguments)})"
        if self.operator == "sum":
            return f"(+ {' '.join(term.render() for term in self.arguments)})"
        return f"(* {render_rational(self.value)} {self.arguments[0].render()})"

    def rename(self, mapping):
        if self.operator == "symbol":
            return replace(self, value=mapping[self.value])
        if self.operator == "application":
            return replace(self, value=mapping[self.value],
                           arguments=tuple(term.rename(mapping) for term in self.arguments))
        if self.arguments:
            return replace(self, arguments=tuple(term.rename(mapping) for term in self.arguments))
        return self


@dataclass(frozen=True)
class Declaration:
    """Represent one free constant or function declaration."""

    name: str
    argument_sorts: tuple
    result_sort: str

    def __post_init__(self):
        _require(_valid_identifier(self.name), "declaration name differs")
        _require(type(self.argument_sorts) is tuple, "declaration arguments must be a tuple")
        _require(self.result_sort in (REAL, FREE_SORT), "declaration result sort differs")
        _require(all(sort in (REAL, FREE_SORT) for sort in self.argument_sorts),
                 "declaration argument sort differs")

    def render(self):
        if not self.argument_sorts:
            return f"(declare-const {self.name} {self.result_sort})"
        return f"(declare-fun {self.name} ({' '.join(self.argument_sorts)}) {self.result_sort})"


@dataclass(frozen=True)
class Assertion:
    """Represent one typed equality, disequality, or Real comparison."""

    operator: str
    left: Term
    right: Term

    def __post_init__(self):
        _require(self.operator in ("=", "distinct", "<=", "<", ">=", ">"),
                 "assertion operator differs")
        _require(self.left.sort == self.right.sort, "assertion sort differs")
        if self.operator in ("<=", "<", ">=", ">"):
            _require(self.left.sort == REAL, "comparison requires Real terms")

    def render(self):
        return f"(assert ({self.operator} {self.left.render()} {self.right.render()}))"

    def rename(self, mapping):
        return replace(self, left=self.left.rename(mapping), right=self.right.rename(mapping))


def _rewrite_first(term, predicate, rewrite):
    if predicate(term):
        return rewrite(term), True
    for index, argument in enumerate(term.arguments):
        changed, found = _rewrite_first(argument, predicate, rewrite)
        if found:
            arguments = list(term.arguments)
            arguments[index] = changed
            return replace(term, arguments=tuple(arguments)), True
    return term, False


@dataclass(frozen=True)
class Problem:
    """Represent one closed, quantifier-free UFLRA generator product."""

    declarations: tuple
    assertions: tuple
    free_sorts: tuple = (FREE_SORT,)

    def __post_init__(self):
        _require(type(self.declarations) is tuple and type(self.assertions) is tuple,
                 "problem members must be tuples")
        _require(self.free_sorts == (FREE_SORT,), "free sort set differs")
        names = [declaration.name for declaration in self.declarations]
        _require(len(names) == len(set(names)), "declaration names must be unique")
        _require(self.assertions, "problem requires assertions")
        declarations = {declaration.name: declaration for declaration in self.declarations}
        for assertion in self.assertions:
            self._validate_term(assertion.left, declarations)
            self._validate_term(assertion.right, declarations)

    @staticmethod
    def _validate_term(term, declarations):
        if term.operator == "symbol":
            declaration = declarations.get(term.value)
            _require(declaration is not None and not declaration.argument_sorts,
                     f"undeclared constant {term.value}")
            _require(declaration.result_sort == term.sort, "constant sort differs")
        elif term.operator == "application":
            declaration = declarations.get(term.value)
            _require(declaration is not None and declaration.argument_sorts,
                     f"undeclared function {term.value}")
            _require(declaration.argument_sorts == tuple(arg.sort for arg in term.arguments),
                     "function argument sort differs")
            _require(declaration.result_sort == term.sort, "function result sort differs")
        for argument in term.arguments:
            Problem._validate_term(argument, declarations)

    def render(self):
        lines = [f"(set-logic {LOGIC})"]
        lines.extend(f"(declare-sort {sort} 0)" for sort in self.free_sorts)
        lines.extend(declaration.render() for declaration in self.declarations)
        lines.extend(assertion.render() for assertion in self.assertions)
        lines.append("(check-sat)")
        return ("\n".join(lines) + "\n").encode()

    def rename_symbols(self, mapping):
        """Apply a total bijection over declared symbols."""
        names = {declaration.name for declaration in self.declarations}
        _require(set(mapping) == names, "renaming must cover every declared symbol")
        targets = tuple(mapping[name] for name in sorted(names))
        _require(len(targets) == len(set(targets)), "renaming targets must be unique")
        _require(all(_valid_identifier(name) for name in targets),
                 "renaming target differs")
        declarations = tuple(replace(declaration, name=mapping[declaration.name])
                             for declaration in self.declarations)
        assertions = tuple(assertion.rename(mapping) for assertion in self.assertions)
        return replace(self, declarations=declarations, assertions=assertions)

    def permute_assertions(self, order):
        """Apply a permutation within the single top-level assertion frame."""
        _require(tuple(sorted(order)) == tuple(range(len(self.assertions))),
                 "assertion order must be a permutation")
        return replace(self, assertions=tuple(self.assertions[index] for index in order))

    def dual_comparison(self, index):
        """Swap one Real comparison's operands and use its exact dual."""
        _require(0 <= index < len(self.assertions), "comparison index differs")
        assertion = self.assertions[index]
        dual = {"<=": ">=", ">=": "<=", "<": ">", ">": "<"}
        _require(assertion.operator in dual, "target assertion is not a comparison")
        assertions = list(self.assertions)
        assertions[index] = Assertion(dual[assertion.operator], assertion.right, assertion.left)
        return replace(self, assertions=tuple(assertions))

    def insert_additive_zero(self):
        """Insert an exact zero into the first Real sum."""
        assertions = list(self.assertions)
        for index, assertion in enumerate(assertions):
            left, found = _rewrite_first(
                assertion.left,
                lambda term: term.operator == "sum",
                lambda term: replace(term, arguments=(*term.arguments, Term.rational(0))),
            )
            right = assertion.right
            if not found:
                right, found = _rewrite_first(
                    assertion.right,
                    lambda term: term.operator == "sum",
                    lambda term: replace(term, arguments=(*term.arguments, Term.rational(0))),
                )
            if found:
                assertions[index] = replace(assertion, left=left, right=right)
                return replace(self, assertions=tuple(assertions))
        raise ValueError("problem has no Real sum for zero insertion")

    def respell_rational(self, factor):
        """Respell the first nonintegral rational by a positive common factor."""
        _require(type(factor) is int and factor > 0,
                 "rational respelling factor must be a positive integer")
        assertions = list(self.assertions)
        predicate = lambda term: term.operator == "rational" and term.value.denominator > 1
        rewrite = lambda term: replace(term, spelling_factor=term.spelling_factor * factor)
        for index, assertion in enumerate(assertions):
            left, found = _rewrite_first(assertion.left, predicate, rewrite)
            right = assertion.right
            if not found:
                right, found = _rewrite_first(assertion.right, predicate, rewrite)
            if found:
                assertions[index] = replace(assertion, left=left, right=right)
                return replace(self, assertions=tuple(assertions))
        raise ValueError("problem has no nonintegral rational for respelling")


@dataclass(frozen=True)
class MetamorphSpec:
    """Name one transform and its satisfiability-preserving side condition."""

    name: str
    side_condition: str


METAMORPHS = (
    MetamorphSpec(
        "bijective-symbol-renaming",
        "The mapping is total, bijective, sort-preserving, and applied to every declaration and use.",
    ),
    MetamorphSpec(
        "assertion-permutation",
        "Every assertion remains in the sole top-level stack frame and appears exactly once.",
    ),
    MetamorphSpec(
        "comparison-dual",
        "Both operands are Real terms and swapping them also replaces the comparison by its exact dual.",
    ),
    MetamorphSpec(
        "additive-zero-insertion",
        "The target is a Real sum and the inserted term is the exact rational zero.",
    ),
    MetamorphSpec(
        "exact-rational-respelling",
        "A positive integer multiplies the numerator and positive denominator of one exact rational.",
    ),
)


def _random_fraction(rng, *, nonzero=False):
    while True:
        value = Fraction(rng.randint(-MAX_RANDOM_NUMERATOR, MAX_RANDOM_NUMERATOR),
                         rng.randint(1, MAX_RANDOM_DENOMINATOR))
        if value or not nonzero:
            return value


def _generator_rng(plan):
    material = canonical_json({"generator": plan.generator.record(), "seed": plan.seed,
                               "index": plan.index, "profile": plan.profile})
    return random.Random(int.from_bytes(hashlib.sha256(material).digest(), "big"))


def planted_kind(plan):
    """Select a deterministic constructive template without acting as the oracle."""
    _require(plan.profile in PROFILES, "unknown QF_UFLRA profile")
    if plan.profile == "sat":
        return "sat"
    if plan.profile == "unsat":
        return "bound-unsat" if plan.index % 2 == 0 else "congruence-unsat"
    return ("sat", "bound-unsat", "congruence-unsat")[plan.index % 3]


def generate_problem(plan):
    """Construct one exact typed QF_UFLRA problem from generator coordinates."""
    _require(plan.logic == LOGIC and plan.generator == GENERATOR,
             "plan does not name this generator")
    rng = _generator_rng(plan)
    kind = planted_kind(plan)
    x0_value = Fraction(2 * rng.randint(-MAX_RANDOM_NUMERATOR, MAX_RANDOM_NUMERATOR) + 1, 2)
    x1_value = x0_value if kind == "congruence-unsat" else _random_fraction(rng)
    value_at_u0 = _random_fraction(rng)
    score_at_x0 = _random_fraction(rng)
    coefficient_x0 = _random_fraction(rng, nonzero=True)
    coefficient_x1 = _random_fraction(rng, nonzero=True)
    offset = _random_fraction(rng)
    slack = Fraction(rng.randint(1, MAX_RANDOM_NUMERATOR),
                     rng.randint(1, MAX_RANDOM_DENOMINATOR))

    u0 = Term.symbol("u0", FREE_SORT)
    u1 = Term.symbol("u1", FREE_SORT)
    x0 = Term.symbol("x0", REAL)
    x1 = Term.symbol("x1", REAL)
    value_u0 = Term.application("value", (u0,), REAL)
    score_u0_x0 = Term.application("score", (u0, x0), REAL)
    linear_left = Term.sum(Term.scale(coefficient_x0, x0),
                           Term.scale(coefficient_x1, x1), value_u0,
                           Term.rational(offset))
    linear_right = Term.rational(coefficient_x0 * x0_value
                                 + coefficient_x1 * x1_value
                                 + value_at_u0 + offset + slack)
    declarations = (
        Declaration("u0", (), FREE_SORT),
        Declaration("u1", (), FREE_SORT),
        Declaration("x0", (), REAL),
        Declaration("x1", (), REAL),
        Declaration("value", (FREE_SORT,), REAL),
        Declaration("score", (FREE_SORT, REAL), REAL),
    )
    assertions = [
        Assertion("distinct", u0, u1),
        Assertion("=", x0, Term.rational(x0_value)),
        Assertion("=", x1, Term.rational(x1_value)),
        Assertion("=", value_u0, Term.rational(value_at_u0)),
        Assertion("=", score_u0_x0, Term.rational(score_at_x0)),
        Assertion("<=", linear_left, linear_right),
    ]
    if kind == "bound-unsat":
        bound = _random_fraction(rng)
        assertions.extend((Assertion("<=", x0, Term.rational(bound)),
                           Assertion(">", x0, Term.rational(bound))))
    elif kind == "congruence-unsat":
        score_u0_x1 = Term.application("score", (u0, x1), REAL)
        assertions.extend((Assertion("=", x0, x1),
                           Assertion("distinct", score_u0_x0, score_u0_x1)))
    return Problem(declarations, tuple(assertions))


def generate_case(plan):
    """Create a harness case whose identity binds exact generated bytes."""
    return FuzzCase.create(plan, generate_problem(plan).render())


def metamorphic_cases(base, problem):
    """Derive every named same-status case after checking its side condition."""
    results = []
    names = [declaration.name for declaration in problem.declarations]
    mapping = {name: f"renamed_{name}" for name in names}
    comparison_index = next(index for index, assertion in enumerate(problem.assertions)
                            if assertion.operator in ("<=", "<", ">=", ">"))
    for spec in METAMORPHS:
        parameters = {"side_condition": spec.side_condition}
        if spec.name == "bijective-symbol-renaming":
            transformed = problem.rename_symbols(mapping)
            parameters["mapping"] = mapping
        elif spec.name == "assertion-permutation":
            order = tuple(reversed(range(len(problem.assertions))))
            transformed = problem.permute_assertions(order)
            parameters["order"] = list(order)
        elif spec.name == "comparison-dual":
            transformed = problem.dual_comparison(comparison_index)
            parameters["assertion"] = comparison_index
        elif spec.name == "additive-zero-insertion":
            transformed = problem.insert_additive_zero()
        else:
            transformed = problem.respell_rational(RATIONAL_RESPELL_FACTOR)
            parameters["factor"] = RATIONAL_RESPELL_FACTOR
        identity = MetamorphIdentity.create(spec.name, TRANSFORM_VERSION,
                                            parameters=parameters)
        results.append(MetamorphicCase.create(base, identity, transformed.render()))
    return tuple(results)


@dataclass(frozen=True)
class ReferenceEvaluation:
    """Retain one strict two-reference decision."""

    classification: str
    expected: str | None
    outcomes: tuple

    def record(self, include_raw=False):
        return {"classification": self.classification, "expected": self.expected,
                "references": [outcome.record(include_raw) for outcome in self.outcomes]}


@dataclass(frozen=True)
class ReferenceBundle:
    """Retain base and metamorphic reference-only evidence for one plan."""

    base: FuzzCase
    metamorphs: tuple
    base_evaluation: ReferenceEvaluation
    metamorph_evaluations: tuple
    classification: str

    @property
    def clean(self):
        return self.classification == "clean"

    def record(self, include_full=False):
        return {
            "schema": RECEIPT_SCHEMA,
            "classification": self.classification,
            "base": {"case": self.base.record(include_full),
                     "evaluation": self.base_evaluation.record(include_full)},
            "metamorphs": [
                {"case": metamorph.record(include_full),
                 "evaluation": evaluation.record(include_full)}
                for metamorph, evaluation in zip(self.metamorphs,
                                                  self.metamorph_evaluations)
            ],
            "axiom": {"status": "not_run", "reason": "unsupported_by_scope"},
        }


def _evaluate_query(case, runner, references, oracle):
    outcomes = tuple(runner(specification, case) for specification in references)
    decision = oracle.classify(outcomes)
    return ReferenceEvaluation(decision.classification, decision.expected, outcomes)


def evaluate_plan(plan, runner, references, oracle):
    """Run the qualified references on one base and all derived queries."""
    problem = generate_problem(plan)
    base = FuzzCase.create(plan, problem.render())
    metamorphs = metamorphic_cases(base, problem)
    base_evaluation = _evaluate_query(base, runner, references, oracle)
    evaluations = []
    classification = "clean"
    if base_evaluation.classification != "clean":
        classification = f"base_{base_evaluation.classification}"
    for metamorph in metamorphs:
        derived = FuzzCase.create(plan, metamorph.derived_query)
        evaluation = _evaluate_query(derived, runner, references, oracle)
        evaluations.append(evaluation)
        if classification == "clean" and evaluation.classification != "clean":
            classification = f"{metamorph.metamorph.name}_{evaluation.classification}"
        elif classification == "clean" and evaluation.expected != base_evaluation.expected:
            classification = f"{metamorph.metamorph.name}_reference_metamorphic_split"
    return ReferenceBundle(base, metamorphs, base_evaluation, tuple(evaluations), classification)


@dataclass
class ValidationSummary:
    """Count strict base and metamorphic agreements for one bounded run."""

    cases: int = 0
    base_agreements: int = 0
    metamorphic_agreements: int = 0
    failures: int = 0
    classifications: dict = field(default_factory=dict)

    @property
    def success(self):
        return self.failures == 0 and self.cases > 0


def validate(plans, *, runner, references, oracle, jobs, output=None,
             audit_every=DEFAULT_AUDIT_EVERY):
    """Run a bounded reference-only campaign and optionally retain JSONL receipts."""
    _require(jobs > 0 and audit_every > 0, "jobs and audit interval must be positive")
    summary = ValidationSummary()
    destination = None
    try:
        if output is not None:
            output = Path(output)
            output.parent.mkdir(parents=True, exist_ok=True)
            destination = output.open("wb")

        def work(plan):
            return evaluate_plan(plan, runner, references, oracle)

        for bundle in bounded_map(work, plans, jobs):
            summary.cases += 1
            summary.base_agreements += bundle.base_evaluation.classification == "clean"
            summary.metamorphic_agreements += sum(
                evaluation.classification == "clean"
                and evaluation.expected == bundle.base_evaluation.expected
                for evaluation in bundle.metamorph_evaluations
            )
            summary.failures += not bundle.clean
            summary.classifications[bundle.classification] = (
                summary.classifications.get(bundle.classification, 0) + 1
            )
            if destination is not None:
                retain = not bundle.clean or bundle.base.index % audit_every == 0
                destination.write(canonical_json(bundle.record(retain)) + b"\n")
                destination.flush()
    finally:
        if destination is not None:
            destination.close()
    return summary


def _parser():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=int, default=DEFAULT_CASES)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--profile", choices=PROFILES, default="mixed")
    parser.add_argument("--jobs", type=int, default=DEFAULT_JOBS)
    parser.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_SECONDS)
    parser.add_argument("--audit-every", type=int, default=DEFAULT_AUDIT_EVERY)
    parser.add_argument("--out", help="optional JSONL receipt path")
    parser.add_argument("--cvc5", default=REFERENCE_BINARIES["cvc5"])
    parser.add_argument("--z3", default=REFERENCE_BINARIES["z3"])
    parser.add_argument("--reference-fleet", type=Path, default=harness.FLEET_PATH,
                        help="JSON declaration pinning required reference binaries and configurations")
    return parser


def main(argv=None):
    """Run a fixed-coordinate reference-only QF_UFLRA validation."""
    args = _parser().parse_args(argv)
    if args.cases <= 0 or args.seed < 0 or args.start < 0 or args.jobs <= 0 \
            or args.timeout <= 0 or args.audit_every <= 0:
        raise SystemExit("cases, jobs, timeout, and audit interval must be positive; seed/start nonnegative")
    plans = (PlannedCase(LOGIC, GENERATOR, args.seed, index, args.profile)
             for index in range(args.start, args.start + args.cases))
    specifications = qualified_reference_specs({"cvc5": str(Path(args.cvc5).resolve()),
                                                "z3": str(Path(args.z3).resolve())},
                                                fleet_path=args.reference_fleet)
    references = tuple(specifications[name] for name in ("cvc5", "z3"))
    oracle = StrictOracle(specifications)
    summary = validate(plans, runner=SubprocessRunner(args.timeout), references=references,
                       oracle=oracle, jobs=args.jobs, output=args.out,
                       audit_every=args.audit_every)
    variants = summary.cases * (1 + len(METAMORPHS))
    print(f"cases={summary.cases} variants={variants} "
          f"base_agreements={summary.base_agreements} "
          f"metamorphic_agreements={summary.metamorphic_agreements} "
          f"failures={summary.failures} classifications="
          f"{json.dumps(summary.classifications, sort_keys=True)}")
    print("axiom=not_run/unsupported_by_scope")
    return 0 if summary.success else 1


if __name__ == "__main__":
    sys.exit(main())
