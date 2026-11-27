#!/usr/bin/env python3
"""Shared evidence harness for differential and metamorphic fuzz campaigns."""

import base64
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time


HARNESS_VERSION = "2"
CASE_SCHEMA = "axiom-fuzz-case-v1"
METAMORPH_SCHEMA = "axiom-fuzz-metamorph-v1"
OUTCOME_SCHEMA = "axiom-fuzz-outcome-v1"
REPRODUCER_SCHEMA = "axiom-fuzz-reproducer-v1"
LEDGER_SCHEMA = "axiom-fuzz-ledger-v1"
INTAKE_SCHEMA = "axiom-fuzz-p0-intake-v1"
REQUIRED_REFERENCES = ("cvc5", "z3")
DIAGNOSTIC_REFERENCES = ("yices",)
DECIDED = ("sat", "unsat")
LEDGER_FLUSH_CASES = 1000
FLEET_PATH = Path(__file__).with_name("fixtures") / "fuzz-reference-fleet.json"


def canonical_json(value):
    """Return deterministic UTF-8 JSON bytes."""
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def sha256_bytes(value):
    """Return the hexadecimal SHA-256 digest of bytes."""
    return hashlib.sha256(value).hexdigest()


def sha256_file(path):
    """Return the hexadecimal SHA-256 digest of a file without loading it whole."""
    digest = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _encoded(value):
    return base64.b64encode(value).decode("ascii")


def _decoded(value):
    return base64.b64decode(value.encode("ascii"), validate=True)


def _atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("wb", dir=path.parent, delete=False) as output:
        temporary = Path(output.name)
        output.write(json.dumps(value, indent=2, sort_keys=True).encode() + b"\n")
        output.flush()
        os.fsync(output.fileno())
    os.replace(temporary, path)


@dataclass(frozen=True)
class GeneratorIdentity:
    """Name one immutable generator format."""

    name: str
    version: str

    def __post_init__(self):
        _require(bool(self.name) and bool(self.version), "generator name and version are required")

    def record(self):
        return {"name": self.name, "version": self.version}


@dataclass(frozen=True)
class PlannedCase:
    """Name one lazily planned generator invocation."""

    logic: str
    generator: GeneratorIdentity
    seed: int
    index: int
    profile: str

    def record(self):
        return {"logic": self.logic, "generator": self.generator.record(), "seed": self.seed,
                "index": self.index, "profile": self.profile}

    @property
    def plan_id(self):
        return sha256_bytes(canonical_json(self.record()))


@dataclass(frozen=True)
class FuzzCase:
    """Bind generator coordinates to exact query bytes."""

    logic: str
    generator: GeneratorIdentity
    seed: int
    index: int
    profile: str
    query: bytes = field(repr=False)
    query_sha256: str

    def __post_init__(self):
        _require(type(self.query) is bytes, "query must be bytes")
        _require(self.query_sha256 == sha256_bytes(self.query), "query hash differs from bytes")
        _require(self.seed >= 0 and self.index >= 0, "seed and index must be nonnegative")
        _require(bool(self.logic) and bool(self.profile), "logic and profile are required")

    @classmethod
    def create(cls, plan, query):
        _require(isinstance(plan, PlannedCase), "case plan is required")
        _require(type(query) is bytes, "query must be bytes")
        return cls(plan.logic, plan.generator, plan.seed, plan.index, plan.profile, query,
                   sha256_bytes(query))

    @classmethod
    def from_record(cls, record, query):
        _require(record.get("schema") == CASE_SCHEMA, "case schema differs")
        generator = record.get("generator", {})
        return cls(record["logic"], GeneratorIdentity(generator["name"], generator["version"]),
                   record["seed"], record["index"], record["profile"], query,
                   record["query_sha256"])

    @property
    def case_id(self):
        return sha256_bytes(canonical_json(self.record()))

    def record(self, include_query=False):
        record = {"schema": CASE_SCHEMA, "logic": self.logic,
                  "generator": self.generator.record(), "seed": self.seed,
                  "index": self.index, "profile": self.profile,
                  "query_sha256": self.query_sha256, "query_size": len(self.query)}
        if include_query:
            record["query_base64"] = _encoded(self.query)
        return record


@dataclass(frozen=True)
class MetamorphIdentity:
    """Name one versioned transform and its fixed parameters."""

    name: str
    version: str
    relation: str
    parameters_json: str

    def __post_init__(self):
        _require(bool(self.name) and bool(self.version), "metamorph name and version are required")
        _require(self.relation in ("same-status",), "unsupported metamorphic relation")
        parameters = json.loads(self.parameters_json)
        _require(type(parameters) is dict, "metamorph parameters must be an object")
        _require(self.parameters_json == canonical_json(parameters).decode(),
                 "metamorph parameters are not canonical")

    @classmethod
    def create(cls, name, version, relation="same-status", parameters=None):
        encoded = canonical_json(parameters or {}).decode()
        return cls(name, version, relation, encoded)

    def record(self):
        return {"name": self.name, "version": self.version, "relation": self.relation,
                "parameters": json.loads(self.parameters_json)}


@dataclass(frozen=True)
class MetamorphicCase:
    """Bind a base case to exact deterministically transformed bytes."""

    base: FuzzCase
    metamorph: MetamorphIdentity
    derived_query: bytes = field(repr=False)
    derived_sha256: str

    def __post_init__(self):
        _require(type(self.derived_query) is bytes, "derived query must be bytes")
        _require(self.derived_sha256 == sha256_bytes(self.derived_query),
                 "derived query hash differs from bytes")

    @classmethod
    def create(cls, base, metamorph, derived_query):
        return cls(base, metamorph, derived_query, sha256_bytes(derived_query))

    @property
    def case_id(self):
        return sha256_bytes(canonical_json(self.record()))

    def record(self, include_queries=False):
        record = {"schema": METAMORPH_SCHEMA, "base": self.base.record(False),
                  "metamorph": self.metamorph.record(),
                  "derived_sha256": self.derived_sha256,
                  "derived_size": len(self.derived_query)}
        if include_queries:
            record["base_query_base64"] = _encoded(self.base.query)
            record["derived_query_base64"] = _encoded(self.derived_query)
        return record


@dataclass(frozen=True)
class SolverSpec:
    """Pin one solver role and executable configuration."""

    solver_id: str
    role: str
    binary: str
    binary_sha256: str
    arguments: tuple
    source: str
    config_sha256: str
    environment: tuple = ()

    @classmethod
    def create(cls, solver_id, role, binary, definition):
        _require(role in ("reference", "diagnostic", "candidate"), "unknown solver role")
        _require(type(definition) is dict, "solver definition must be an object")
        required = {"binary_sha256", "arguments", "source"}
        _require(required <= set(definition), "solver definition is incomplete")
        arguments = definition["arguments"]
        environment = definition.get("environment", {})
        _require(type(environment) is dict and all(
            type(key) is str and type(value) is str for key, value in environment.items()),
            "solver environment must contain strings")
        _require(type(arguments) is list and sum(
            arg.count("{input}") for arg in (*arguments, *environment.values())) == 1,
            "solver arguments and environment require one input placeholder")
        return cls(solver_id, role, str(Path(binary)), definition["binary_sha256"],
                   tuple(arguments), definition["source"],
                   sha256_bytes(canonical_json(definition)), tuple(sorted(environment.items())))

    def record(self):
        return {"solver_id": self.solver_id, "role": self.role, "binary": self.binary,
                "binary_sha256": self.binary_sha256, "arguments": list(self.arguments),
                "source": self.source, "config_sha256": self.config_sha256,
                "environment": dict(self.environment)}


def default_reference_binaries(data_root: Path | None, bindings: dict[str, str]) -> dict[str, str]:
    """Bind campaign references while preserving explicit environment overrides."""
    result = dict(bindings)
    default_z3 = str(data_root / "qualified-references/z3-5.3.0/bin/z3") if data_root is not None else "z3"
    result["z3"] = os.environ.get("AXIOM_BENCH_Z3", default_z3)
    return result


def qualified_reference_specs(bindings, fleet_path=FLEET_PATH, diagnostic=None):
    """Load required cvc5 and Z3 definitions from the qualified fleet fixture."""
    fleet = json.loads(Path(fleet_path).read_text())
    _require(set(REQUIRED_REFERENCES) <= set(fleet), "qualified fleet lacks cvc5 or z3")
    _require(set(bindings) >= set(REQUIRED_REFERENCES), "reference bindings lack cvc5 or z3")
    _require(all(Path(bindings[name]).is_absolute() for name in REQUIRED_REFERENCES),
             "qualified reference bindings must be absolute")
    specs = {name: SolverSpec.create(name, "reference", bindings[name], fleet[name])
             for name in REQUIRED_REFERENCES}
    if diagnostic is not None:
        definition = {"binary_sha256": diagnostic["binary_sha256"],
                      "arguments": diagnostic.get("arguments", ["{input}"]),
                      "source": diagnostic.get("source", "diagnostic Yices binding")}
        specs["yices"] = SolverSpec.create("yices", "diagnostic", diagnostic["binary"], definition)
    return specs


@dataclass(frozen=True)
class OutcomeRecord:
    """Retain one solver launch and its normalized outcome."""

    solver_id: str
    role: str
    binary_sha256: str
    config_sha256: str
    argv: tuple
    environment: tuple
    status: str
    logical: str | None
    stdout: bytes = field(repr=False)
    stderr: bytes = field(repr=False)
    returncode: int | None
    duration_seconds: float

    def __post_init__(self):
        _require(self.role in ("reference", "diagnostic", "candidate"), "outcome role differs")
        _require(self.status in ("completed", "timeout", "crash", "malformed", "unavailable",
                                 "pin_drift", "harness_error"), "outcome status differs")
        _require(self.logical is None or self.logical in ("sat", "unsat", "unknown"),
                 "logical outcome differs")
        _require(type(self.stdout) is bytes and type(self.stderr) is bytes,
                 "raw output must be bytes")

    @classmethod
    def fake(cls, spec, *, status="completed", logical="sat", stdout=None, stderr=b"",
             returncode=0):
        output = (logical + "\n").encode() if stdout is None and logical else (stdout or b"")
        return cls(spec.solver_id, spec.role, spec.binary_sha256, spec.config_sha256,
                   (spec.binary,), (), status, logical, output, stderr, returncode, 0.0)

    def record(self, include_raw=False):
        record = {"schema": OUTCOME_SCHEMA, "solver_id": self.solver_id, "role": self.role,
                  "binary_sha256": self.binary_sha256, "config_sha256": self.config_sha256,
                  "argv": list(self.argv), "environment": dict(self.environment),
                  "status": self.status, "logical": self.logical,
                  "stdout_sha256": sha256_bytes(self.stdout),
                  "stderr_sha256": sha256_bytes(self.stderr),
                  "returncode": self.returncode,
                  "duration_seconds": self.duration_seconds}
        if include_raw:
            record.update({"stdout_base64": _encoded(self.stdout),
                           "stderr_base64": _encoded(self.stderr)})
        return record


class SubprocessRunner:
    """Run pinned solver specifications against exact saved bytes."""

    def __init__(self, timeout, scratch=None):
        self.timeout = timeout
        self.scratch = None if scratch is None else Path(scratch)
        self._verified_pins = {}

    def __call__(self, spec, case):
        binary = Path(spec.binary)
        if not binary.is_absolute() or binary.is_symlink() or not binary.is_file():
            return self._without_launch(spec, "unavailable")
        fingerprint = self._fingerprint(binary)
        cache_key = (str(binary), spec.binary_sha256)
        if self._verified_pins.get(cache_key) != fingerprint \
                and sha256_file(binary) != spec.binary_sha256:
            return self._without_launch(spec, "pin_drift")
        self._verified_pins[cache_key] = fingerprint
        with tempfile.NamedTemporaryFile("wb", suffix=".smt2", dir=self.scratch,
                                         delete=False) as source:
            source.write(case.query)
            input_path = source.name
        argv = (spec.binary, *(arg.replace("{input}", input_path) for arg in spec.arguments))
        env = {"LANG": "C", "LC_ALL": "C", "PATH": os.environ.get("PATH", ""),
               "TMPDIR": str(self.scratch or Path(tempfile.gettempdir()))}
        env.update({key: value.replace("{input}", input_path)
                    for key, value in spec.environment})
        environment = tuple(sorted(env.items()))
        start = time.monotonic()
        try:
            try:
                process = self._run(argv, env)
                duration = time.monotonic() - start
                if process.returncode != 0:
                    status, logical = "crash", None
                else:
                    status, logical = self.normalize(spec, process.stdout, process.stderr)
                outcome = OutcomeRecord(spec.solver_id, spec.role, spec.binary_sha256,
                                        spec.config_sha256, argv, environment, status, logical,
                                        process.stdout, process.stderr, process.returncode, duration)
                return self._after_launch(spec, binary, fingerprint, outcome)
            except subprocess.TimeoutExpired as expired:
                outcome = OutcomeRecord(spec.solver_id, spec.role, spec.binary_sha256,
                                        spec.config_sha256, argv, environment, "timeout", None,
                                        expired.stdout or b"", expired.stderr or b"", None,
                                        time.monotonic() - start)
                return self._after_launch(spec, binary, fingerprint, outcome)
        finally:
            Path(input_path).unlink()

    def _run(self, argv, env):
        with subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, env=env, start_new_session=True) as process:
            def terminate():
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass

            try:
                try:
                    stdout, stderr = process.communicate(timeout=self.timeout)
                except subprocess.TimeoutExpired as error:
                    terminate()
                    stdout, stderr = process.communicate()
                    raise subprocess.TimeoutExpired(argv, self.timeout,
                                                    output=stdout, stderr=stderr) from error
                return subprocess.CompletedProcess(argv, process.returncode, stdout, stderr)
            finally:
                terminate()

    def normalize(self, spec, stdout, stderr):
        """Classify a successful process's protocol output."""
        lines = [line.strip() for line in stdout.decode("utf-8", "replace").splitlines()
                 if line.strip()]
        clean = len(lines) == 1 and lines[0] in ("sat", "unsat", "unknown") and not stderr
        return ("completed", lines[0]) if clean else ("malformed", None)

    @staticmethod
    def _without_launch(spec, status):
        return OutcomeRecord(spec.solver_id, spec.role, spec.binary_sha256,
                             spec.config_sha256, (), (), status, None, b"", b"", None, 0.0)

    @staticmethod
    def _fingerprint(binary):
        stat = binary.stat()
        return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns

    def _after_launch(self, spec, binary, fingerprint, outcome):
        try:
            unchanged = self._fingerprint(binary) == fingerprint
        except OSError:
            unchanged = False
        if unchanged:
            return outcome
        self._verified_pins.pop((str(binary), spec.binary_sha256), None)
        return OutcomeRecord(spec.solver_id, spec.role, spec.binary_sha256, spec.config_sha256,
                             outcome.argv, outcome.environment, "pin_drift", None,
                             outcome.stdout, outcome.stderr, outcome.returncode,
                             outcome.duration_seconds)


@dataclass(frozen=True)
class OracleDecision:
    """Classify required-reference evidence."""

    classification: str
    expected: str | None
    detail: str


class StrictOracle:
    """Require clean agreement from qualified cvc5 and Z3 references."""

    def __init__(self, specifications):
        _require(set(specifications) == set(REQUIRED_REFERENCES),
                 "oracle requires exactly cvc5 and z3")
        _require(all(spec.role == "reference" for spec in specifications.values()),
                 "oracle specifications must be references")
        self.specifications = dict(specifications)

    def classify(self, outcomes):
        required = [outcome for outcome in outcomes
                    if outcome.solver_id in REQUIRED_REFERENCES]
        by_name = {outcome.solver_id: outcome for outcome in required}
        if len(required) != len(REQUIRED_REFERENCES) \
                or set(by_name) != set(REQUIRED_REFERENCES):
            return OracleDecision("reference_identity_error", None,
                                  "required reference outcome is missing")
        for name in REQUIRED_REFERENCES:
            outcome, spec = by_name[name], self.specifications[name]
            if (outcome.role != "reference" or outcome.binary_sha256 != spec.binary_sha256
                    or outcome.config_sha256 != spec.config_sha256):
                return OracleDecision("reference_identity_error", None,
                                      f"{name} identity differs")
        statuses = {name: by_name[name].status for name in REQUIRED_REFERENCES}
        if "timeout" in statuses.values():
            return OracleDecision("reference_timeout", None, self._detail(by_name))
        if "crash" in statuses.values():
            return OracleDecision("reference_crash", None, self._detail(by_name))
        if any(status != "completed" for status in statuses.values()):
            return OracleDecision("reference_error", None, self._detail(by_name))
        answers = {name: by_name[name].logical for name in REQUIRED_REFERENCES}
        if any(answer not in DECIDED for answer in answers.values()):
            return OracleDecision("reference_inconclusive", None, self._detail(by_name))
        if len(set(answers.values())) != 1:
            return OracleDecision("reference_split", None, self._detail(by_name))
        return OracleDecision("clean", answers["cvc5"], self._detail(by_name))

    @staticmethod
    def _detail(outcomes):
        return ", ".join(f"{name}:{outcomes[name].status}/{outcomes[name].logical}"
                         for name in REQUIRED_REFERENCES)


@dataclass(frozen=True)
class CaseEvaluation:
    """Classify reference, diagnostic, and candidate receipts for one case."""

    classification: str
    expected: str | None
    observed: str | None
    references: tuple
    candidate: OutcomeRecord | None
    diagnostics: tuple = ()

    @property
    def signature(self):
        return f"{self.classification}:{self.expected}:{self.observed}"

    @property
    def failed(self):
        return self.classification != "clean"

    def record(self, include_raw=False):
        return {"classification": self.classification, "expected": self.expected,
                "observed": self.observed,
                "references": [outcome.record(include_raw) for outcome in self.references],
                "candidate": None if self.candidate is None else self.candidate.record(include_raw),
                "diagnostics": [outcome.record(include_raw) for outcome in self.diagnostics]}


@dataclass(frozen=True)
class MetamorphicEvaluation:
    """Classify one declared relation across base and derived evaluations."""

    classification: str
    base: CaseEvaluation
    derived: CaseEvaluation

    @property
    def failed(self):
        return self.classification != "clean"

    def record(self, include_raw=False):
        return {"classification": self.classification,
                "base": self.base.record(include_raw),
                "derived": self.derived.record(include_raw)}


def classify_evaluation(oracle, references, candidate, diagnostics=()):
    """Classify a candidate only after the strict reference oracle is clean."""
    decision = oracle.classify(references)
    if decision.classification != "clean":
        return CaseEvaluation(decision.classification, None, None, tuple(references), candidate,
                              tuple(diagnostics))
    if candidate is None:
        classification, observed = "candidate_error", None
    elif candidate.status == "timeout":
        classification, observed = "candidate_timeout", None
    elif candidate.status == "crash":
        classification, observed = "candidate_crash", None
    elif candidate.status != "completed":
        classification, observed = "candidate_error", candidate.logical
    elif candidate.logical not in DECIDED:
        classification, observed = "candidate_inconclusive", candidate.logical
    elif candidate.logical != decision.expected:
        classification, observed = "disagreement", candidate.logical
    else:
        classification, observed = "clean", candidate.logical
    return CaseEvaluation(classification, decision.expected, observed, tuple(references), candidate,
                          tuple(diagnostics))


def classify_metamorphic(metamorph, base, derived):
    """Classify a supported metamorphic relation without weakening differential failures."""
    _require(metamorph.relation == "same-status", "unsupported metamorphic relation")
    if base.expected is None:
        return MetamorphicEvaluation(f"base_{base.classification}", base, derived)
    if derived.expected is None:
        return MetamorphicEvaluation(f"derived_{derived.classification}", base, derived)
    if base.expected != derived.expected:
        return MetamorphicEvaluation("reference_metamorphic_split", base, derived)
    if base.observed is not None and derived.observed is not None \
            and base.observed != derived.observed:
        return MetamorphicEvaluation("metamorphic_disagreement", base, derived)
    if base.failed:
        return MetamorphicEvaluation(f"base_{base.classification}", base, derived)
    if derived.failed:
        return MetamorphicEvaluation(f"derived_{derived.classification}", base, derived)
    return MetamorphicEvaluation("clean", base, derived)


@dataclass(frozen=True)
class ScheduleShard:
    """Name one deterministic contiguous schedule shard."""

    number: int
    start: int
    stop: int
    shard_sha256: str


class CaseSchedule:
    """Represent a large deterministic case range without materializing it."""

    def __init__(self, *, logic, generator, seed, profile, count, start=0, shard_size=10_000):
        _require(count >= 0 and start >= 0 and shard_size > 0, "invalid schedule bounds")
        self.logic = logic
        self.generator = generator
        self.seed = seed
        self.profile = profile
        self.count = count
        self.start = start
        self.shard_size = shard_size
        self.schedule_id = sha256_bytes(canonical_json({
            "harness_version": HARNESS_VERSION, "logic": logic, "generator": generator.record(),
            "seed": seed, "profile": profile, "start": start, "count": count,
            "shard_size": shard_size}))

    def __len__(self):
        return self.count

    @property
    def stop(self):
        return self.start + self.count

    def plan_at(self, index):
        _require(self.start <= index < self.stop, "case index is outside schedule")
        return PlannedCase(self.logic, self.generator, self.seed, index, self.profile)

    def plans(self, resume_at=None):
        position = self.start if resume_at is None else resume_at
        _require(self.start <= position <= self.stop, "resume index is outside schedule")
        for index in range(position, self.stop):
            yield self.plan_at(index)

    def shards(self):
        for number, start in enumerate(range(self.start, self.stop, self.shard_size)):
            stop = min(start + self.shard_size, self.stop)
            identity = {"schedule_id": self.schedule_id, "number": number,
                        "start": start, "stop": stop}
            yield ScheduleShard(number, start, stop, sha256_bytes(canonical_json(identity)))


def bounded_map(function, items, max_in_flight):
    """Yield completed calls while retaining at most max_in_flight futures."""
    _require(max_in_flight > 0, "max_in_flight must be positive")
    iterator = iter(items)
    with ThreadPoolExecutor(max_workers=max_in_flight) as pool:
        pending = set()
        for _ in range(max_in_flight):
            try:
                pending.add(pool.submit(function, next(iterator)))
            except StopIteration:
                break
        while pending:
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                yield future.result()
                try:
                    pending.add(pool.submit(function, next(iterator)))
                except StopIteration:
                    pass


def bounded_ordered_map(function, items, max_in_flight, stop_requested=None):
    """Yield calls in input order while retaining at most max_in_flight futures."""
    _require(max_in_flight > 0, "max_in_flight must be positive")
    stop_requested = stop_requested or (lambda: False)
    iterator = iter(items)
    with ThreadPoolExecutor(max_workers=max_in_flight) as pool:
        pending = deque()

        def submit_one():
            if stop_requested():
                return False
            try:
                pending.append(pool.submit(function, next(iterator)))
            except StopIteration:
                return False
            return True

        while len(pending) < max_in_flight and submit_one():
            pass
        while pending:
            yield pending.popleft().result()
            submit_one()


@dataclass(frozen=True)
class RetentionPolicy:
    """Select deterministic full-evidence audit samples."""

    audit_every: int = 1000
    audit_offset: int = 0

    def __post_init__(self):
        _require(self.audit_every > 0, "audit interval must be positive")
        _require(0 <= self.audit_offset < self.audit_every, "audit offset differs")

    def audit(self, case):
        return case.index % self.audit_every == self.audit_offset


@dataclass(frozen=True)
class ResumeState:
    """Summarize a verified append-only campaign ledger."""

    next_index: int
    counts: dict


class CampaignLedger:
    """Retain one compact status-and-hash row for every completed case."""

    def __init__(self, path, schedule):
        self.path = Path(path)
        self.schedule = schedule

    def resume_state(self):
        counts = {}
        expected = self.schedule.start
        if not self.path.exists():
            return ResumeState(expected, counts)
        with self.path.open("rb") as rows:
            for line in rows:
                row = json.loads(line)
                _require(row.get("schema") == LEDGER_SCHEMA, "ledger schema differs")
                _require(row.get("schedule_id") == self.schedule.schedule_id,
                         "ledger schedule differs")
                _require(row.get("index") == expected, "ledger is not contiguous")
                row_hash = row.pop("row_sha256", None)
                _require(row_hash == sha256_bytes(canonical_json(row)), "ledger row hash differs")
                expected += 1
                classification = row["classification"]
                counts[classification] = counts.get(classification, 0) + 1
        _require(expected <= self.schedule.stop, "ledger exceeds schedule")
        return ResumeState(expected, counts)

    def _row(self, case, evaluation, retained_kind=None, evidence_path=None):
        row = {"schema": LEDGER_SCHEMA, "schedule_id": self.schedule.schedule_id,
               "index": case.index, "case_id": case.case_id,
               "query_sha256": case.query_sha256,
               "classification": evaluation.classification,
               "expected": evaluation.expected, "observed": evaluation.observed,
               "outcomes": [outcome.record(False) for outcome in
                            (*evaluation.references, *evaluation.diagnostics,
                             *((evaluation.candidate,) if evaluation.candidate else ()))],
               "retained": retained_kind,
               "evidence_path": None if evidence_path is None else str(evidence_path)}
        row["row_sha256"] = sha256_bytes(canonical_json(row))
        return row

    @contextmanager
    def writer(self):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        flush_cases = min(LEDGER_FLUSH_CASES, self.schedule.shard_size)
        pending = 0
        with self.path.open("ab") as output:
            def append(case, evaluation, retained_kind=None, evidence_path=None):
                nonlocal pending
                output.write(canonical_json(self._row(
                    case, evaluation, retained_kind, evidence_path)) + b"\n")
                pending += 1
                if pending >= flush_cases or evaluation.failed:
                    output.flush()
                    os.fsync(output.fileno())
                    pending = 0

            yield append
            if pending:
                output.flush()
                os.fsync(output.fileno())


@dataclass(frozen=True)
class ReproducerRecord:
    """Describe exact original and minimized bytes for one replayable failure."""

    failure_class: str
    failure_signature: str
    original_sha256: str
    minimized_sha256: str
    original_size: int
    minimized_size: int
    shrink_attempted: bool

    def record(self):
        return {"schema": REPRODUCER_SCHEMA, "failure_class": self.failure_class,
                "failure_signature": self.failure_signature,
                "original": {"path": "original.smt2", "sha256": self.original_sha256,
                             "size": self.original_size},
                "minimized": {"path": "minimized.smt2", "sha256": self.minimized_sha256,
                              "size": self.minimized_size},
                "shrink_attempted": self.shrink_attempted}


class EvidenceStore:
    """Write deduplicable failure bundles and deterministic audit samples."""

    def __init__(self, root):
        self.root = Path(root)

    def failure(self, case, evaluation, minimized, minimized_evaluation):
        reproducer = ReproducerRecord(
            evaluation.classification, evaluation.signature, case.query_sha256,
            sha256_bytes(minimized), len(case.query), len(minimized), minimized != case.query)
        dedupe = sha256_bytes(canonical_json({
            "schema": INTAKE_SCHEMA, "failure_class": evaluation.classification,
            "signature": minimized_evaluation.signature,
            "minimized_sha256": reproducer.minimized_sha256,
            "candidate": minimized_evaluation.candidate.solver_id
            if minimized_evaluation.candidate else None}))
        directory = self.root / "failures" / dedupe
        if directory.exists():
            return directory
        directory.mkdir(parents=True)
        (directory / "original.smt2").write_bytes(case.query)
        (directory / "minimized.smt2").write_bytes(minimized)
        receipt = {"schema": "axiom-fuzz-failure-bundle-v1", "dedupe_key": dedupe,
                   "case": case.record(False), "reproducer": reproducer.record(),
                   "original_evaluation": evaluation.record(True),
                   "minimized_evaluation": minimized_evaluation.record(True)}
        _atomic_json(directory / "receipt.json", receipt)
        reference_side = any(part.startswith(("reference_", "reference-"))
                             for part in evaluation.classification.split(":"))
        action = "Adjudicate" if reference_side else "Repair"
        intake = {"schema": INTAKE_SCHEMA, "priority": "P3" if reference_side else "P0",
                  "dedupe_key": dedupe,
                  "title": f"{action} {evaluation.classification} found by {case.generator.name}",
                  "failure_class": evaluation.classification,
                  "candidate": minimized_evaluation.candidate.record(True)
                  if minimized_evaluation.candidate else None,
                  "case_id": case.case_id,
                  "original_query_sha256": case.query_sha256,
                  "regression": {"path": "minimized.smt2",
                                 "sha256": reproducer.minimized_sha256},
                  "receipt": "receipt.json",
                  "operator_action": "File through triage-to-beads; the harness does not mutate trackers."}
        _atomic_json(directory / "p0-intake.json", intake)
        return directory

    def audit(self, case, evaluation):
        directory = self.root / "audits" / case.case_id
        if directory.exists():
            return directory
        directory.mkdir(parents=True)
        (directory / "query.smt2").write_bytes(case.query)
        _atomic_json(directory / "receipt.json", {
            "schema": "axiom-fuzz-audit-sample-v1", "case": case.record(False),
            "evaluation": evaluation.record(True)})
        return directory


@dataclass(frozen=True)
class CampaignResult:
    """Summarize one bounded or resumed campaign invocation."""

    completed: int
    counts: dict
    next_index: int
    success: bool
    bundles: tuple

    @property
    def exit_code(self):
        return 0 if self.success else 1


class Campaign:
    """Run a bounded resumable campaign with compact default retention."""

    def __init__(self, *, schedule, generator, runner, oracle, references, candidate,
                 output, diagnostics=(), shrinker=None, retention=None):
        self.schedule = schedule
        self.generator = generator
        self.runner = runner
        self.oracle = oracle
        self.references = tuple(references)
        self.candidate = candidate
        self.diagnostics = tuple(diagnostics)
        self.output = Path(output)
        self.shrinker = shrinker
        self.retention = retention or RetentionPolicy()
        self.ledger = CampaignLedger(self.output / "cases.jsonl", schedule)
        self.evidence = EvidenceStore(self.output)

    def evaluate(self, case):
        references = tuple(self.runner(spec, case) for spec in self.references)
        diagnostics = tuple(self.runner(spec, case) for spec in self.diagnostics)
        candidate = self.runner(self.candidate, case)
        return classify_evaluation(self.oracle, references, candidate, diagnostics)

    def run(self, limit=None, jobs=1, stop_requested=None):
        _require(limit is None or limit >= 0, "campaign limit must be nonnegative")
        _require(jobs > 0, "campaign jobs must be positive")
        state = self.ledger.resume_state()
        counts = dict(state.counts)
        bundles = []
        completed = 0
        next_index = state.next_index

        def plans():
            for offset, plan in enumerate(self.schedule.plans(state.next_index)):
                if limit is not None and offset >= limit:
                    break
                yield plan

        def execute(plan):
            case = self.generator(plan)
            _require(isinstance(case, FuzzCase), "generator must return FuzzCase")
            _require((case.logic, case.generator, case.seed, case.index, case.profile) ==
                     (plan.logic, plan.generator, plan.seed, plan.index, plan.profile),
                     "generated case identity differs from its plan")
            return plan, case, self.evaluate(case)

        with self.ledger.writer() as append:
            for plan, case, evaluation in bounded_ordered_map(
                    execute, plans(), jobs, stop_requested):
                evidence_path = None
                retained = None
                if evaluation.failed:
                    minimized, minimized_evaluation = self._minimize(case, evaluation)
                    evidence_path = self.evidence.failure(case, evaluation, minimized,
                                                          minimized_evaluation)
                    bundles.append(evidence_path)
                    retained = "failure"
                elif self.retention.audit(case):
                    evidence_path = self.evidence.audit(case, evaluation)
                    retained = "audit"
                relative = evidence_path.relative_to(self.output) if evidence_path else None
                append(case, evaluation, retained, relative)
                counts[evaluation.classification] = counts.get(evaluation.classification, 0) + 1
                completed += 1
                next_index = plan.index + 1
        success = next_index == self.schedule.stop and set(counts) <= {"clean"}
        return CampaignResult(completed, counts, next_index, success, tuple(bundles))

    def _minimize(self, case, evaluation):
        if self.shrinker is None:
            return case.query, evaluation

        def interesting(query):
            replay = FuzzCase.create(PlannedCase(case.logic, case.generator, case.seed,
                                                 case.index, case.profile), query)
            return self.evaluate(replay).signature == evaluation.signature

        minimized = self.shrinker(case.query, interesting)
        _require(type(minimized) is bytes, "shrinker must return bytes")
        replay = FuzzCase.create(PlannedCase(case.logic, case.generator, case.seed,
                                             case.index, case.profile), minimized)
        minimized_evaluation = self.evaluate(replay)
        if minimized_evaluation.signature != evaluation.signature:
            return case.query, evaluation
        return minimized, minimized_evaluation


def replay_bundle(bundle, runner, oracle, references, candidate, diagnostics=(), *,
                  original=False, classifier=classify_evaluation, evaluator=None):
    """Replay a reproducer from its saved bytes and receipt without regeneration."""
    bundle = Path(bundle)
    receipt = json.loads((bundle / "receipt.json").read_text())
    _require(receipt.get("schema") == "axiom-fuzz-failure-bundle-v1",
             "failure bundle schema differs")
    reproducer = receipt["reproducer"]
    original_query = (bundle / reproducer["original"]["path"]).read_bytes()
    _require(sha256_bytes(original_query) == reproducer["original"]["sha256"]
             == receipt["case"]["query_sha256"], "saved original bytes differ")
    minimized = (bundle / reproducer["minimized"]["path"]).read_bytes()
    _require(sha256_bytes(minimized) == reproducer["minimized"]["sha256"],
             "saved minimized bytes differ")
    query = original_query if original else minimized
    case_record = dict(receipt["case"])
    case_record["query_sha256"] = sha256_bytes(query)
    case_record["query_size"] = len(query)
    case = FuzzCase.from_record(case_record, query)
    if evaluator is not None:
        return evaluator(case)
    reference_outcomes = tuple(runner(spec, case) for spec in references)
    diagnostic_outcomes = tuple(runner(spec, case) for spec in diagnostics)
    candidate_outcome = runner(candidate, case)
    return classifier(oracle, reference_outcomes, candidate_outcome, diagnostic_outcomes)


def decode_saved_raw(outcome_record):
    """Decode the raw byte fields of a retained outcome receipt."""
    return (_decoded(outcome_record["stdout_base64"]),
            _decoded(outcome_record["stderr_base64"]))


def link_p0_bead(bundle, bead_id):
    """Attach a controller-filed P0 bead to a retained intake bundle."""
    _require(type(bead_id) is str and bead_id and not any(c.isspace() for c in bead_id),
             "bead ID must be nonempty without whitespace")
    path = Path(bundle) / "p0-intake.json"
    intake = json.loads(path.read_text())
    _require(intake.get("schema") == INTAKE_SCHEMA and intake.get("priority") == "P0",
             "bundle does not carry a P0 intake")
    _require(intake.get("bead_id") in (None, bead_id), "bundle links another bead")
    intake["bead_id"] = bead_id
    _atomic_json(path, intake)


def link_p0_proposal(bundle, proposal):
    """Freeze proposed bead text in an intake without claiming controller filing."""
    bundle = Path(bundle)
    path = bundle / "p0-intake.json"
    intake = json.loads(path.read_text())
    _require(intake.get("schema") == INTAKE_SCHEMA and intake.get("priority") == "P0",
             "bundle does not carry a P0 intake")
    content = Path(proposal).read_bytes()
    _require(content.strip(), "proposed bead text is empty")
    record = {"path": "p0-proposal.md", "sha256": sha256_bytes(content), "status": "proposed"}
    _require(intake.get("proposed_bead") in (None, record), "bundle links another proposal")
    (bundle / record["path"]).write_bytes(content)
    intake["proposed_bead"] = record
    _atomic_json(path, intake)
