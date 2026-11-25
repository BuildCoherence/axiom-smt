#!/usr/bin/env python3
"""Extract and structurally gate one bounded cvc5 Alethe proof."""

from dataclasses import dataclass
from contextlib import nullcontext
import hashlib
import os
from pathlib import Path
import re
import stat
import time

from proof_adjudication import MAX_DEPTH, SExpressions


ORIGINAL_SHA256 = "c95a85b0e06e87148ce2b9fd48f4313e505f4b791f517127682ac85d3ab00d05"
ORIGINAL_BYTES = 69_955
READ_BYTES = 64 * 1024
ATOM_BYTES = 256
ID = re.compile(r"[A-Za-z_?][A-Za-z0-9_.$!@?~^+*=%<>/-]*\Z")
RULE = re.compile(r"[a-z][a-z0-9_]*\Z")
SHARED = re.compile(r"@p_[1-9][0-9]*\Z")
CHECKED_RULES = frozenset("""
true false not_not and_pos and_neg or_pos or_neg xor_pos1 xor_pos2 xor_neg1 xor_neg2
implies_pos implies_neg1 implies_neg2 equiv_pos1 equiv_pos2 equiv_neg1 equiv_neg2
ite_pos1 ite_pos2 ite_neg1 ite_neg2 eq_reflexive eq_transitive eq_congruent
eq_congruent_pred distinct_elim resolution th_resolution strict_resolution refl trans
cong ho_cong and_intro and tautology not_or or not_and xor1 xor2 not_xor1
not_xor2 implies not_implies1 not_implies2 equiv1 equiv2 not_equiv1 not_equiv2
ite1 ite2 not_ite1 not_ite2 ite_intro contraction connective_def ite_simplify
eq_simplify and_simplify or_simplify not_simplify implies_simplify equiv_simplify
bool_simplify nary_elim ac_simp aci_simp bfun_elim reordering shuffle symm
not_symm eq_symmetric weakening bind_let evaluate subproof let bind
""".split())
SOURCE_BUILTINS = frozenset({"true", "false", "=", "distinct", "not", "and", "or",
                             "xor", "=>", "ite"})
SOURCE_COMMANDS = frozenset({"set-info", "set-option", "set-logic", "declare-sort",
                             "declare-fun", "declare-const", "define-sort", "define-fun",
                             "check-sat", "exit"})
SOURCE_DECLARATIONS = frozenset({"declare-sort", "declare-fun", "declare-const",
                                 "define-sort", "define-fun"})


class _Quoted(str):
    pass


def _keyword(value, expected):
    return type(value) is str and value == expected


def _symbol(value):
    if isinstance(value, _Quoted):
        return str(value)
    if value.startswith("|"):
        if (len(value) < 3 or not value.endswith("|") or
                "|" in value[1:-1] or "\\" in value[1:-1]):
            raise ValueError("malformed quoted symbol")
        return value[1:-1]
    return value


class _SourceParser:
    def __init__(self, raw, limits, deadline):
        self.raw = raw
        self.at = 0
        self.limits = limits
        self.deadline = deadline
        self.nodes = 0

    def _deadline(self):
        if self.at & 4095 == 0 and time.monotonic() >= self.deadline:
            raise TimeoutError("Alethe gate deadline")

    def space(self):
        raw = self.raw
        while self.at < len(raw):
            self._deadline()
            char = raw[self.at]
            if char in b" \t\r\n":
                self.at += 1
            elif char == 59:
                end = raw.find(b"\n", self.at)
                self.at = len(raw) if end < 0 else end + 1
            else:
                break

    def _token(self):
        raw = self.raw
        self.space()
        if self.at == len(raw):
            raise ValueError("truncated source expression")
        start = self.at
        char = raw[start]
        if char in (40, 41):
            self.at += 1
            return chr(char)
        if char in (34, 124):
            self.at += 1
            while self.at < len(raw):
                self._deadline()
                current = raw[self.at]
                self.at += 1
                if char == 124 and current == 92:
                    raise ValueError("invalid quoted symbol escape")
                if current == char:
                    if char == 34 and self.at < len(raw) and raw[self.at] == char:
                        self.at += 1
                        continue
                    if self.at < len(raw) and raw[self.at] not in b" \t\r\n();":
                        raise ValueError("malformed quoted token")
                    value = raw[start + 1:self.at - 1].decode("utf-8")
                    if char == 124:
                        if not value:
                            raise ValueError("empty quoted symbol")
                        return _Quoted(value)
                    return raw[start:self.at].decode("utf-8")
            raise ValueError("unclosed quoted token")
        while self.at < len(raw) and raw[self.at] not in b" \t\r\n();":
            self._deadline()
            if raw[self.at] in b'|"':
                raise ValueError("malformed source token")
            self.at += 1
        if self.at == start:
            raise ValueError("empty source token")
        return raw[start:self.at].decode("utf-8")

    def expr(self):
        self.nodes = 0
        start = self.at
        stack = []
        while True:
            token = self._token()
            if _keyword(token, "("):
                if len(stack) >= self.limits.source_depth:
                    raise ValueError("source depth cap")
                stack.append([])
                self.nodes += 1
            elif _keyword(token, ")"):
                if not stack:
                    raise ValueError("unexpected source close")
                value = stack.pop()
                if stack:
                    stack[-1].append(value)
                else:
                    if self.at - start > self.limits.source_command_bytes:
                        raise ValueError("source command byte cap")
                    return value
            else:
                self.nodes += 1
                if not stack:
                    raise ValueError("invalid source command")
                stack[-1].append(token)
            if self.nodes > self.limits.source_command_nodes:
                raise ValueError("source command node cap")
            if self.at - start > self.limits.source_command_bytes:
                raise ValueError("source command byte cap")


@dataclass
class _Premises:
    unnamed: set
    named: dict

    def __len__(self):
        return len(self.unnamed) + len(self.named)


@dataclass(frozen=True)
class SourcePin:
    sha256: str = ORIGINAL_SHA256
    bytes: int = ORIGINAL_BYTES


@dataclass(frozen=True)
class GateLimits:
    raw_bytes: int = 4 * 1024**3
    proof_bytes: int = 4 * 1024**3
    raw_and_proof_bytes: int = 4 * 1024**3
    source_bytes: int = 16_000_000
    source_depth: int = 8_192
    source_command_bytes: int = 16_000_000
    source_command_nodes: int = 1_000_000
    source_dag_nodes: int = 2_000_000
    source_dag_visits: int = 12_000_000
    command_bytes: int = 16 * 1024**2
    commands: int = 2_000_000
    nodes: int = 20_000_000
    dag_nodes: int = 500_000
    dag_visits: int = 20_000_000
    depth: int = 512
    seconds: int = 600


@dataclass(frozen=True)
class FlatGateLimits(GateLimits):
    commands: int = 7_000_000
    nodes: int = 250_000_000
    dag_visits: int = 2_000_000


@dataclass(frozen=True)
class GateEvidence:
    source_sha256: str
    source_bytes: int
    raw_sha256: str
    raw_bytes: int
    proof_sha256: str
    proof_offset: int
    proof_bytes: int
    commands: int
    steps: int
    top_assumptions: int


@dataclass(frozen=True)
class FlatGateEvidence:
    schema: str
    source_sha256: str
    source_bytes: int
    proof_sha256: str
    proof_bytes: int
    commands: int
    steps: int
    top_assumptions: int


class _Reader:
    def __init__(self, source, maximum, deadline):
        self.source = source
        self.maximum = maximum
        self.deadline = deadline
        self.block = b""
        self.index = 0
        self.loaded = 0
        self.at = 0
        self.digest = hashlib.sha256()

    def _fill(self):
        if self.index < len(self.block):
            return True
        if time.monotonic() >= self.deadline:
            raise TimeoutError("Alethe gate deadline")
        self.block = self.source.read(min(READ_BYTES, self.maximum - self.loaded + 1))
        self.index = 0
        self.loaded += len(self.block)
        if self.loaded > self.maximum:
            raise ValueError("input byte cap")
        self.digest.update(self.block)
        return bool(self.block)

    def peek(self):
        return self.block[self.index] if self._fill() else None

    def get(self):
        char = self.peek()
        if char is not None:
            self.index += 1
            self.at += 1
        return char

    def space(self):
        while True:
            char = self.peek()
            if char in (32, 9, 10, 13):
                self.get()
            elif char == 59:
                while self.peek() not in (None, 10):
                    self.get()
            else:
                return

    def atom(self):
        result = bytearray()
        while True:
            char = self.peek()
            if char is None or char in b" \t\r\n();":
                break
            if len(result) >= ATOM_BYTES:
                raise ValueError("status token cap")
            result.append(self.get())
        return bytes(result)

    def expression(self, maximum, depth_cap):
        if self.get() != 40:
            raise ValueError("expected proof command")
        command = bytearray(b"(")
        depth = 1
        quoted = None
        comment = False
        escaped = False
        while depth:
            char = self.get()
            if char is None:
                raise ValueError("truncated proof expression")
            command.append(char)
            if len(command) > maximum:
                raise ValueError("proof command byte cap")
            if comment:
                if char == 10:
                    comment = False
            elif quoted == 124:
                if escaped:
                    escaped = False
                elif char == 92:
                    escaped = True
                elif char == 124:
                    quoted = None
            elif quoted == 34:
                if char == 34:
                    if self.peek() == 34:
                        command.append(self.get())
                    else:
                        quoted = None
            elif char == 59:
                comment = True
            elif char in (34, 124):
                quoted = char
            elif char == 40:
                depth += 1
                if depth > depth_cap:
                    raise ValueError("proof depth cap")
            elif char == 41:
                depth -= 1
        return bytes(command)


def _scan_raw(source, limits, deadline):
    reader = _Reader(source, limits.raw_bytes, deadline)
    reader.space()
    if reader.atom() != b"unsat":
        raise ValueError("expected exactly one unsat status")
    reader.space()
    proof_start = reader.at
    if reader.get() != 40:
        raise ValueError("expected outer proof")
    depth = 1
    quoted = None
    comment = False
    escaped = False
    while depth:
        char = reader.get()
        if char is None:
            raise ValueError("truncated outer proof")
        if reader.at - proof_start > limits.proof_bytes:
            raise ValueError("proof byte cap")
        if comment:
            if char == 10:
                comment = False
        elif quoted == 124:
            if escaped:
                escaped = False
            elif char == 92:
                escaped = True
            elif char == 124:
                quoted = None
        elif quoted == 34:
            if char == 34 and reader.peek() == 34:
                reader.get()
            elif char == 34:
                quoted = None
        elif char == 59:
            comment = True
        elif char in (34, 124):
            quoted = char
        elif char == 40:
            depth += 1
            if depth > limits.depth + 1:
                raise ValueError("proof depth cap")
        elif char == 41:
            depth -= 1
    reader.space()
    if reader.peek() is not None:
        raise ValueError("trailing status or proof command")
    return proof_start, reader.at, reader.at, reader.digest.hexdigest()


def _copy_proof(source, output, start, end, deadline):
    source.seek(start)
    digest = hashlib.sha256()
    remaining = end - start
    while remaining:
        if time.monotonic() >= deadline:
            raise TimeoutError("Alethe gate deadline")
        block = source.read(min(READ_BYTES, remaining))
        if not block:
            raise ValueError("raw proof changed during extraction")
        output.write(block)
        digest.update(block)
        remaining -= len(block)
    output.flush()
    os.fsync(output.fileno())
    return digest.hexdigest()


class _Dag:
    def __init__(self, cap, visit_cap, deadline):
        self.ids = {}
        self.cap = cap
        self.visit_cap = visit_cap
        self.deadline = deadline
        self.visits = 0
        self.base_nodes = 0
        self.protected_names = set()

    def proof_budget(self, cap, visit_cap):
        self.base_nodes = len(self.ids)
        self.cap = cap
        self.visit_cap = visit_cap
        self.visits = 0

    def intern(self, key):
        found = self.ids.get(key)
        if found is not None:
            return found
        if len(self.ids) - self.base_nodes >= self.cap:
            raise ValueError("term DAG cap")
        found = len(self.ids) + 1
        self.ids[key] = found
        return found

    def term(self, value, env=None, shared=None, allow_named_in_let=False):
        self.visits += 1
        if self.visits > self.visit_cap:
            raise ValueError("term normalization work cap")
        if self.visits & 4095 == 1 and time.monotonic() >= self.deadline:
            raise TimeoutError("Alethe gate deadline")
        if env is None:
            env = {}
        if isinstance(value, str):
            value = _symbol(value)
            if value.startswith(":"):
                raise ValueError("nested or ignored attribute")
            if value in env:
                return env[value]
            if shared is not None and SHARED.fullmatch(value):
                if value not in shared:
                    raise ValueError("undefined named term")
                return shared[value]
            return self.intern(("atom", value))
        if not isinstance(value, list) or not value or not isinstance(value[0], str):
            raise ValueError("empty term")
        if _keyword(value[0], "!"):
            if (len(value) != 4 or not _keyword(value[2], ":named") or
                    not isinstance(value[3], str) or not SHARED.fullmatch(_symbol(value[3])) or
                    shared is None or (env and not allow_named_in_let)):
                raise ValueError("unreviewed term annotation")
            name = _symbol(value[3])
            if name in shared or name in self.protected_names:
                raise ValueError("duplicate named term")
            result = self.term(value[1], env, shared, allow_named_in_let)
            shared[name] = result
            return result
        if _keyword(value[0], "let"):
            if len(value) != 3 or not isinstance(value[1], list) or not value[1]:
                raise ValueError("invalid let")
            bindings = {}
            for pair in value[1]:
                if (not isinstance(pair, list) or len(pair) != 2 or
                        not isinstance(pair[0], str) or not ID.fullmatch(_symbol(pair[0])) or
                        _symbol(pair[0]) in bindings):
                    raise ValueError("invalid let binding")
                if shared is not None and SHARED.fullmatch(_symbol(pair[0])):
                    raise ValueError("named term shadowed by let")
                bindings[_symbol(pair[0])] = self.term(pair[1], env, shared, allow_named_in_let)
            return self.term(value[2], {**env, **bindings}, shared, allow_named_in_let)
        if isinstance(value[0], str) and value[0].startswith(":"):
            raise ValueError("nested or ignored attribute")
        children = tuple(self.term(part, env, shared, allow_named_in_let) for part in value)
        if _symbol(value[0]) == "=" and len(children) == 3 and children[1] > children[2]:
            children = (children[0], children[2], children[1])
        return self.intern(("list", children))

    def source_term(self, value, symbols, names):
        env = {}
        values = []
        tasks = [("visit", value)]
        while tasks:
            self.visits += 1
            if self.visits > self.visit_cap:
                raise ValueError("source normalization work cap")
            if self.visits & 4095 == 1 and time.monotonic() >= self.deadline:
                raise TimeoutError("Alethe gate deadline")
            action, item = tasks.pop()
            if action == "visit":
                if isinstance(item, str):
                    atom = _symbol(item)
                    if atom.startswith(":") or atom.startswith('"'):
                        raise ValueError("invalid source term atom")
                    if atom in env:
                        values.append(env[atom])
                    elif atom in names:
                        values.append(names[atom])
                    elif atom in symbols or atom in SOURCE_BUILTINS:
                        values.append(self.intern(("atom", atom)))
                    else:
                        raise ValueError("open or forward source term")
                    continue
                if not isinstance(item, list) or not item or not isinstance(item[0], str):
                    raise ValueError("invalid source term")
                head = item[0]
                if _keyword(head, "!"):
                    raise ValueError("unreviewed term annotation")
                if _keyword(head, "let"):
                    if len(item) != 3 or not isinstance(item[1], list) or not item[1]:
                        raise ValueError("invalid let")
                    bindings = []
                    seen = set()
                    for pair in item[1]:
                        if not isinstance(pair, list) or len(pair) != 2 or not isinstance(pair[0], str):
                            raise ValueError("invalid let binding")
                        name = _symbol(pair[0])
                        if not name or name in seen or name in names or name.startswith(":"):
                            raise ValueError("invalid let binding")
                        seen.add(name)
                        bindings.append(name)
                    tasks.append(("bind", (bindings, item[2])))
                    for pair in reversed(item[1]):
                        tasks.append(("visit", pair[1]))
                    continue
                if head.startswith(":"):
                    raise ValueError("invalid source term")
                tasks.append(("list", (len(item), _symbol(head) == "=")))
                for child in reversed(item):
                    tasks.append(("visit", child))
            elif action == "bind":
                bindings, body = item
                rhs = values[-len(bindings):]
                del values[-len(bindings):]
                saved = [(name, env.get(name)) for name in bindings]
                env.update(zip(bindings, rhs))
                tasks.append(("restore", saved))
                tasks.append(("visit", body))
            elif action == "restore":
                for name, previous in item:
                    if previous is None:
                        del env[name]
                    else:
                        env[name] = previous
            else:
                count, equality = item
                children = tuple(values[-count:])
                del values[-count:]
                if equality and count == 3 and children[1] > children[2]:
                    children = (children[0], children[2], children[1])
                values.append(self.intern(("list", children)))
        if len(values) != 1:
            raise ValueError("invalid source normalization")
        return values[0]


def _source_premises(source_path, pin, limits, deadline):
    if Path(source_path).stat().st_size > limits.source_bytes:
        raise ValueError("source byte cap")
    with Path(source_path).open("rb") as source:
        raw = source.read(limits.source_bytes + 1)
    return _parse_source(raw, pin, limits, deadline)


def _parse_source(raw, pin, limits, deadline):
    if len(raw) != pin.bytes or len(raw) > limits.source_bytes:
        raise ValueError("source byte pin or cap")
    if hashlib.sha256(raw).hexdigest() != pin.sha256:
        raise ValueError("source SHA-256 pin")
    parser = _SourceParser(raw, limits, deadline)
    dag = _Dag(limits.source_dag_nodes, limits.source_dag_visits, deadline)
    premises = _Premises(set(), {})
    symbols = set()
    while True:
        parser.space()
        if parser.at == len(raw):
            break
        value = parser.expr()
        if not isinstance(value, list) or not value or not isinstance(value[0], str):
            raise ValueError("invalid source command")
        head = value[0]
        if _keyword(head, "assert"):
            if len(value) != 2:
                raise ValueError("invalid source assertion")
            term = value[1]
            name = None
            if isinstance(term, list) and term and _keyword(term[0], "!"):
                if (len(term) != 4 or not _keyword(term[2], ":named") or
                        not isinstance(term[3], str) or term[3].startswith('"')):
                    raise ValueError("unreviewed term annotation")
                name = _symbol(term[3])
                if (not name or name.startswith(":") or name in symbols or
                        name in SOURCE_BUILTINS or name in premises.named):
                    raise ValueError("source name collision")
                term = term[1]
            normalized = dag.source_term(term, symbols, premises.named)
            if name is None:
                premises.unnamed.add(normalized)
            else:
                premises.named[name] = normalized
        elif type(head) is not str or head not in SOURCE_COMMANDS:
            raise ValueError("unsupported source command")
        elif head in SOURCE_DECLARATIONS:
            if len(value) < 2 or not isinstance(value[1], str) or value[1].startswith('"'):
                raise ValueError("invalid source declaration")
            symbol = _symbol(value[1])
            if (not symbol or symbol.startswith(":") or symbol in symbols or
                    symbol in premises.named or symbol in SOURCE_BUILTINS):
                raise ValueError("source declaration collision")
            symbols.add(symbol)
    if not premises:
        raise ValueError("source has no assertions")
    dag.source_nodes = len(dag.ids)
    dag.source_visits = dag.visits
    dag.proof_budget(limits.dag_nodes, limits.dag_visits)
    return premises, dag


def _id(value):
    if not isinstance(value, str):
        raise ValueError("invalid proof id")
    result = _symbol(value)
    if not result or (not value.startswith("|") and not ID.fullmatch(result)):
        raise ValueError("invalid proof id")
    return result


def _term(value, dag, shared, under_let=False, allow_named=True,
          allow_named_in_let=False):
    if isinstance(value, str):
        atom = _symbol(value)
        if type(value) is str and atom.startswith(":"):
            raise ValueError("nested or ignored attribute")
        if SHARED.fullmatch(atom) and atom not in shared:
            raise ValueError("undefined named term")
        return
    if not isinstance(value, list) or not value or not isinstance(value[0], str):
        raise ValueError("unreviewed term grammar")
    if _keyword(value[0], "!"):
        if (under_let and not allow_named_in_let) or not allow_named:
            raise ValueError("named term outside top-level scope")
        dag.term(value, shared=shared, allow_named_in_let=allow_named_in_let)
        return
    if _keyword(value[0], "let"):
        if len(value) != 3 or not isinstance(value[1], list) or not value[1]:
            raise ValueError("invalid let")
        names = set()
        for pair in value[1]:
            if (not isinstance(pair, list) or len(pair) != 2 or
                    not isinstance(pair[0], str) or not ID.fullmatch(_symbol(pair[0])) or
                    _symbol(pair[0]) in names or SHARED.fullmatch(_symbol(pair[0]))):
                raise ValueError("invalid let binding")
            names.add(_symbol(pair[0]))
            _term(pair[1], dag, shared, True, allow_named, allow_named_in_let)
        _term(value[2], dag, shared, True, allow_named, allow_named_in_let)
        return
    for child in value:
        _term(child, dag, shared, under_let, allow_named, allow_named_in_let)


class _Frame:
    def __init__(self, end=None):
        self.end = end
        self.ids = set()
        self.assumptions = set()
        self.count = 0
        self.seen_step = False


def _references(value, frames, kind):
    if not isinstance(value, list) or not all(isinstance(item, str) for item in value):
        raise ValueError(f"invalid {kind} references")
    names = [_id(item) for item in value]
    if len(names) != len(set(names)):
        raise ValueError(f"duplicate {kind} reference")
    for name in names:
        if not any(name in frame.ids for frame in frames):
            raise ValueError(f"out-of-scope {kind} reference: {name}")
    return set(names)


def _validate_command(value, frames, all_ids, premises, dag, shared, flat=False):
    if not isinstance(value, list) or not value or not isinstance(value[0], str):
        raise ValueError("invalid proof command")
    head = value[0]
    frame = frames[-1]
    if head == "anchor":
        if len(value) not in (3, 5) or value[1] != ":step":
            raise ValueError("invalid anchor")
        end = _id(value[2])
        if end in all_ids or any(active.end == end for active in frames):
            raise ValueError("duplicate anchor end id")
        if len(value) == 5:
            if value[3] != ":args" or not isinstance(value[4], list):
                raise ValueError("invalid anchor arguments")
            names = set()
            for arg in value[4]:
                if not isinstance(arg, list):
                    raise ValueError("invalid anchor argument")
                if len(arg) == 2:
                    name, sort = arg
                elif (len(arg) == 3 and arg[0] == ":=" and isinstance(arg[1], list) and
                      len(arg[1]) == 2):
                    name, sort = arg[1]
                    _term(arg[2], dag, shared, allow_named=flat,
                          allow_named_in_let=flat)
                else:
                    raise ValueError("invalid anchor argument")
                name = _id(name)
                if name in names:
                    raise ValueError("duplicate anchor argument")
                names.add(name)
                _term(sort, dag, shared, allow_named=flat,
                      allow_named_in_let=flat)
        frames.append(_Frame(end))
        return "anchor", False
    if head not in {"assume", "step"} or len(value) < 3:
        raise ValueError("unapproved proof command")
    name = _id(value[1])
    if name in all_ids:
        raise ValueError("duplicate proof id")
    if name in premises.named and (head != "assume" or len(frames) != 1):
        raise ValueError("proof id collides with source name")
    if head == "assume":
        if len(value) != 3 or frame.seen_step:
            raise ValueError("invalid assumption or ignored attribute")
        if len(frames) == 1:
            term = dag.term(value[2], shared=shared, allow_named_in_let=flat)
            expected = premises.named.get(name)
            if ((expected is not None and term != expected) or
                    (expected is None and term not in premises.unnamed)):
                raise ValueError("top-level assumption absent from pinned source")
        else:
            _term(value[2], dag, shared, allow_named=flat,
                  allow_named_in_let=flat)
        all_ids.add(name)
        frame.ids.add(name)
        frame.assumptions.add(name)
        frame.count += 1
        return "assume", False
    if len(value) < 5 or not isinstance(value[2], list) or not value[2] or value[2][0] != "cl":
        raise ValueError("invalid step clause")
    for term in value[2][1:]:
        _term(term, dag, shared, allow_named=flat or len(frames) == 1,
              allow_named_in_let=flat)
    if value[3] != ":rule" or not isinstance(value[4], str) or not RULE.fullmatch(value[4]):
        raise ValueError("invalid step rule field")
    rule = value[4]
    if rule not in CHECKED_RULES:
        raise ValueError(f"unapproved Alethe rule: {rule}")
    closing_rules = {"subproof", "let", "bind"} if flat else {"subproof"}
    if rule in closing_rules and name != frame.end:
        raise ValueError("subproof rule outside anchor closing step")
    attrs = value[5:]
    if len(attrs) % 2:
        raise ValueError("incomplete step attribute")
    used = set()
    references = {}
    order = [":premises", ":args", ":discharge"]
    previous = -1
    for key, argument in zip(attrs[::2], attrs[1::2]):
        if key not in order or key in used or order.index(key) <= previous:
            raise ValueError("unknown, duplicate or reordered step attribute")
        used.add(key)
        previous = order.index(key)
        if key == ":args":
            if not isinstance(argument, list):
                raise ValueError("invalid step arguments")
            for term in argument:
                _term(term, dag, shared, allow_named=flat or len(frames) == 1,
                      allow_named_in_let=flat)
        else:
            references[key] = _references(argument, frames, key)
    if ":discharge" in references and (rule != "subproof" or len(frames) == 1 or name != frame.end):
        raise ValueError("invalid discharge scope")
    if name == frame.end:
        if (rule not in closing_rules or frame.count < 1 or
                (rule == "subproof" and references.get(":discharge", set()) != frame.assumptions) or
                (rule != "subproof" and frame.assumptions)):
            raise ValueError("invalid anchor closing step")
    elif ":discharge" in references:
        raise ValueError("discharge outside anchor closing step")
    all_ids.add(name)
    frame.ids.add(name)
    frame.count += 1
    frame.seen_step = True
    if name == frame.end:
        frames.pop()
        frames[-1].ids.add(name)
        frames[-1].count += 1
        frames[-1].seen_step = True
    return "step", value[2] == ["cl"]


def _proof_commands(source, limits, deadline, flat):
    if flat:
        total = 0
        maximum = min(limits.proof_bytes, limits.raw_and_proof_bytes)
        while line := source.readline(limits.command_bytes + 2):
            total += len(line)
            if total > maximum:
                raise ValueError("input byte cap")
            if not line.endswith(b"\n") or len(line) - 1 > limits.command_bytes:
                raise ValueError("flat proof command line cap or framing")
            if not line.startswith(b"("):
                raise ValueError("non-command in proof")
            if limits.depth < MAX_DEPTH and _line_depth_exceeded(line, limits.depth):
                raise ValueError("proof depth cap")
            if time.monotonic() >= deadline:
                raise TimeoutError("Alethe gate deadline")
            yield line[:-1]
        if total != os.fstat(source.fileno()).st_size:
            raise ValueError("proof size changed")
        return
    reader = _Reader(source, limits.proof_bytes, deadline)
    reader.space()
    if reader.get() != 40:
        raise ValueError("missing outer proof")
    while True:
        reader.space()
        if reader.peek() == 41:
            reader.get()
            break
        if reader.peek() is None:
            raise ValueError("truncated outer proof")
        if reader.peek() != 40:
            raise ValueError("non-command in proof")
        yield reader.expression(limits.command_bytes, limits.depth)
    reader.space()
    if reader.peek() is not None:
        raise ValueError("trailing proof data")
    if reader.at != os.fstat(source.fileno()).st_size:
        raise ValueError("proof size changed")


def _line_depth_exceeded(line, cap):
    depth = 0
    quote = None
    at = 0
    while at < len(line):
        char = line[at]
        if quote == 124:
            if char == 92:
                at += 1
            elif char == 124:
                quote = None
        elif quote == 34:
            if char == 34:
                if at + 1 < len(line) and line[at + 1] == 34:
                    at += 1
                else:
                    quote = None
        elif char == 59:
            break
        elif char in (34, 124):
            quote = char
        elif char == 40:
            depth += 1
            if depth > cap:
                return True
        elif char == 41:
            depth -= 1
        at += 1
    return False


def _validate_proof(proof_path, premises, dag, limits, deadline, *, flat=False, stats=None):
    frames = [_Frame()]
    all_ids = set()
    shared = {}
    dag.protected_names = set(premises.named)
    command_count = steps = top_assumptions = nodes = 0
    last_kind = None
    last_empty = False
    manager = nullcontext(proof_path) if hasattr(proof_path, "read") else Path(proof_path).open("rb")
    with manager as source:
        source.seek(0)
        for raw in _proof_commands(source, limits, deadline, flat):
            if flat and last_kind == "step" and last_empty:
                raise ValueError("trailing command after empty clause")
            parser = SExpressions(raw, deadline)
            value = parser.expr()[0]
            parser.space()
            if parser.at != len(raw):
                raise ValueError("trailing command data")
            nodes += parser.nodes
            if nodes > limits.nodes:
                raise ValueError("proof node cap")
            before = len(frames)
            kind, empty = _validate_command(value, frames, all_ids, premises, dag, shared, flat)
            if len(frames) > limits.depth:
                raise ValueError("anchor depth cap")
            command_count += 1
            if command_count > limits.commands:
                raise ValueError("proof command cap")
            if kind == "step":
                steps += 1
            if kind == "assume" and before == 1:
                top_assumptions += 1
            if before == 1:
                last_kind, last_empty = kind, empty
    if len(frames) != 1:
        raise ValueError("unclosed anchor")
    if last_kind != "step" or not last_empty or not steps:
        raise ValueError("final top-level command is not an empty-clause step")
    if stats is not None:
        stats.update(nodes=nodes, dag_nodes=len(dag.ids), dag_visits=dag.visits)
    return command_count, steps, top_assumptions


def _open_regular(path):
    descriptor = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC | os.O_NOFOLLOW)
    try:
        if not stat.S_ISREG(os.fstat(descriptor).st_mode):
            raise ValueError("Alethe input is not a regular file")
        return os.fdopen(descriptor, "rb")
    except BaseException:
        os.close(descriptor)
        raise


def _same_regular_path(path, before):
    current = path.lstat()
    return stat.S_ISREG(current.st_mode) and _identity(current) == _identity(before)


def gate_file(proof_path, source_path, *, source_pin=SourcePin(), limits=FlatGateLimits(),
              deadline=None):
    """Gate a veriT flat Alethe proof file against an exact source pin."""
    deadline = _deadline(limits.seconds, deadline)
    source_path, proof_path = Path(source_path), Path(proof_path)
    with _open_regular(source_path) as source, _open_regular(proof_path) as proof:
        source_before, proof_before = os.fstat(source.fileno()), os.fstat(proof.fileno())
        if (not stat.S_ISREG(source_before.st_mode) or
                source_before.st_size != source_pin.bytes or
                source_before.st_size > limits.source_bytes):
            raise ValueError("source byte pin, cap or file type")
        if (not stat.S_ISREG(proof_before.st_mode) or proof_before.st_size == 0 or
                proof_before.st_size > min(limits.proof_bytes, limits.raw_and_proof_bytes)):
            raise ValueError("proof byte cap or file type")
        premises, dag = _parse_source(source.read(limits.source_bytes + 1),
                                      source_pin, limits, deadline)
        proof_sha = _stream_digest(proof, proof_before.st_size, deadline)
        commands, steps, assumptions = _validate_proof(
            proof, premises, dag, limits, deadline, flat=True)
        if (_stream_digest(source, source_before.st_size, deadline) != source_pin.sha256 or
                _stream_digest(proof, proof_before.st_size, deadline) != proof_sha or
                _identity(os.fstat(source.fileno())) != _identity(source_before) or
                _identity(os.fstat(proof.fileno())) != _identity(proof_before) or
                not _same_regular_path(source_path, source_before) or
                not _same_regular_path(proof_path, proof_before)):
            raise ValueError("Alethe input changed during validation")
        if time.monotonic() >= deadline:
            raise TimeoutError("Alethe gate deadline")
        return FlatGateEvidence("axiom-verit-alethe-gate-v1", source_pin.sha256,
                                source_pin.bytes, proof_sha, proof_before.st_size,
                                commands, steps, assumptions)


def verify_file_evidence(proof_path, source_path, evidence, *, source_pin=SourcePin(),
                         limits=FlatGateLimits(), deadline=None):
    """Reparse and rehash a flat proof before consuming its evidence."""
    if not isinstance(evidence, FlatGateEvidence):
        raise ValueError("Alethe file evidence changed")
    observed = gate_file(proof_path, source_path, source_pin=source_pin,
                         limits=limits, deadline=deadline)
    if observed != evidence:
        raise ValueError("Alethe file evidence changed")


def _deadline(seconds, absolute):
    deadline = time.monotonic() + seconds
    if absolute is not None:
        deadline = min(deadline, absolute)
    if time.monotonic() >= deadline:
        raise TimeoutError("Alethe gate deadline")
    return deadline


def gate(raw_path, source_path, proof_path, *, source_pin=SourcePin(), limits=GateLimits(),
         deadline=None):
    """Extract exact proof bytes and return evidence only after structural validation."""
    deadline = _deadline(limits.seconds, deadline)
    premises, dag = _source_premises(source_path, source_pin, limits, deadline)
    proof_path = Path(proof_path)
    raw_path = Path(raw_path)
    with raw_path.open("rb") as source:
        before = os.fstat(source.fileno())
        if not stat.S_ISREG(before.st_mode) or before.st_size == 0 or before.st_size > limits.raw_bytes:
            raise ValueError("raw output byte cap or file type")
        start, end, raw_bytes, raw_sha = _scan_raw(source, limits, deadline)
        if raw_bytes != before.st_size:
            raise ValueError("raw output size changed")
        if raw_bytes + end - start > limits.raw_and_proof_bytes:
            raise ValueError("combined raw and proof byte cap")
        created = False
        try:
            with proof_path.open("xb") as output:
                created = True
                proof_sha = _copy_proof(source, output, start, end, deadline)
            after = os.fstat(source.fileno())
            if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns,
                    before.st_ctime_ns) != (after.st_dev, after.st_ino, after.st_size,
                                            after.st_mtime_ns, after.st_ctime_ns):
                raise ValueError("raw output changed during extraction")
            commands, steps, assumptions = _validate_proof(proof_path, premises, dag, limits, deadline)
            if _file_digest(source_path, limits.source_bytes, deadline) != source_pin.sha256:
                raise ValueError("source changed during validation")
            if _file_digest(proof_path, end - start, deadline) != proof_sha:
                raise ValueError("proof changed during validation")
            if time.monotonic() >= deadline:
                raise TimeoutError("Alethe gate deadline")
            return GateEvidence(source_pin.sha256, source_pin.bytes, raw_sha, raw_bytes,
                                proof_sha, start, end - start,
                                commands, steps, assumptions)
        except BaseException:
            if created:
                proof_path.unlink(missing_ok=True)
            raise


def _file_digest(path, maximum, deadline):
    with Path(path).open("rb") as source:
        return _stream_digest(source, maximum, deadline)


def _stream_digest(source, maximum, deadline):
    digest = hashlib.sha256()
    measured = 0
    source.seek(0)
    for block in iter(lambda: source.read(READ_BYTES), b""):
        measured += len(block)
        if measured > maximum:
            raise ValueError("digest byte cap")
        if time.monotonic() >= deadline:
            raise TimeoutError("Alethe gate deadline")
        digest.update(block)
    return digest.hexdigest()


def _identity(info):
    return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def verify_evidence(raw_path, source_path, proof_path, evidence, *, source_pin=SourcePin(),
                    deadline=None):
    """Reject any source, raw output, or extracted proof changed after gating."""
    deadline = _deadline(GateLimits().seconds, deadline)
    caps = GateLimits()
    if (evidence.source_sha256 != source_pin.sha256 or
            evidence.source_bytes != source_pin.bytes or
            evidence.raw_bytes > caps.raw_bytes or evidence.proof_bytes > caps.proof_bytes or
            evidence.raw_bytes + evidence.proof_bytes > caps.raw_and_proof_bytes or
            evidence.proof_offset < 0):
        raise ValueError("Alethe evidence changed")
    with Path(source_path).open("rb") as source, Path(raw_path).open("rb") as raw, \
            Path(proof_path).open("rb") as proof:
        source_before = os.fstat(source.fileno())
        raw_before = os.fstat(raw.fileno())
        proof_before = os.fstat(proof.fileno())
        if (not stat.S_ISREG(source_before.st_mode) or
                source_before.st_size != evidence.source_bytes or
                raw_before.st_size != evidence.raw_bytes or
                proof_before.st_size != evidence.proof_bytes):
            raise ValueError("Alethe evidence changed")
        source_bytes = source.read(caps.source_bytes + 1)
        premises, dag = _parse_source(source_bytes, source_pin, caps, deadline)
        start, end, raw_bytes, raw_sha = _scan_raw(raw, caps, deadline)
        if (start != evidence.proof_offset or end - start != evidence.proof_bytes or
                raw_bytes != evidence.raw_bytes or raw_sha != evidence.raw_sha256):
            raise ValueError("Alethe evidence changed")
        raw.seek(start)
        digest = hashlib.sha256()
        remaining = evidence.proof_bytes
        while remaining:
            if time.monotonic() >= deadline:
                raise TimeoutError("Alethe gate deadline")
            from_raw = raw.read(min(READ_BYTES, remaining))
            from_proof = proof.read(len(from_raw))
            if not from_raw or from_raw != from_proof:
                raise ValueError("Alethe evidence changed")
            digest.update(from_proof)
            remaining -= len(from_raw)
        if proof.read(1) or digest.hexdigest() != evidence.proof_sha256:
            raise ValueError("Alethe evidence changed")
        counts = _validate_proof(proof, premises, dag, caps, deadline)
        if counts != (evidence.commands, evidence.steps, evidence.top_assumptions):
            raise ValueError("Alethe evidence changed")
        if (_stream_digest(proof, evidence.proof_bytes, deadline) != evidence.proof_sha256 or
                _identity(os.fstat(raw.fileno())) != _identity(raw_before) or
                _identity(os.fstat(proof.fileno())) != _identity(proof_before)):
            raise ValueError("Alethe evidence changed")
        if (_stream_digest(source, evidence.source_bytes, deadline) != evidence.source_sha256 or
                _identity(os.fstat(source.fileno())) != _identity(source_before) or
                _identity(Path(source_path).stat()) != _identity(source_before) or
                _identity(Path(raw_path).stat()) != _identity(raw_before) or
                _identity(Path(proof_path).stat()) != _identity(proof_before)):
            raise ValueError("Alethe evidence changed")
        if time.monotonic() >= deadline:
            raise TimeoutError("Alethe gate deadline")
