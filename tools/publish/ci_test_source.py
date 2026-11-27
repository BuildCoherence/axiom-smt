#!/usr/bin/env python3
"""Prepare isolated library-test compiler inputs for CI."""

from contextlib import contextmanager
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import tomllib
from typing import Iterator, Mapping


ROLES = ("a", "b")
GROUP_CLOSE = {"(": ")", "[": "]", "{": "}"}
COHORTS = (
    ("src/engine/encode/inspection_chain_tests.rs",
     "src/engine/encode/retirement_continuation_tests.rs",
     "src/engine/encode/structural_recapture_tests.rs"),
    ("src/engine/encode/completion_tests.rs", "src/engine/encode/induction_tests.rs"),
    ("src/elaboration/bv_syntax/lowering/census/survey/cost.rs",
     "src/elaboration/bv_syntax/lowering/census.rs"),
)
SOLVER = Path("crates/axiom-smt")
NATIVE = Path("crates/native-consumer")
OMIT_TREES = (Path("target"), SOLVER / "target", NATIVE / "target", Path("tools/bench/native_consumer/target"))
AMBIENT_COMPILER = ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER")
WORKSPACE_INPUTS = tuple(map(Path, ("Cargo.toml", "Cargo.lock", ".cargo", ".config", "tools/bench"))) + (SOLVER, NATIVE)
REQUIRED = ("Cargo.toml", "Cargo.lock", ".cargo/config.toml", "tools/bench/rustc_repro.py",
            "crates/axiom-smt/Cargo.toml", "crates/axiom-smt/src/lib.rs", "crates/native-consumer/Cargo.toml")
DIGEST_READERS = ("src/certify/quantified_eval/reference_reader.rs",
                  "src/certify/quantified_eval/corpus_reader.rs")
LEGACY_DIGEST_COMMAND = b'Command::new("/nix/store/hqkszxk2c0cxvd04xa4gsaqs182dw8l2-coreutils-9.8/bin/sha256sum")'


@dataclass(frozen=True, slots=True)
class Token:
    value: str
    line: int
    start: int
    end: int


@dataclass(frozen=True, slots=True)
class TestSite:
    start: int
    end: int
    line: int
    name: str
    macro: bool


def rust_tokens(text: str) -> list[Token]:
    """Tokenize item syntax while excluding literal and comment contents."""
    out = []
    i = 0
    line = 1
    while i < len(text):
        ch = text[i]
        if ch.isspace():
            line += ch == "\n"
            i += 1
            continue
        if text.startswith("//", i):
            end = text.find("\n", i + 2)
            i = len(text) if end < 0 else end
            continue
        if text.startswith("/*", i):
            depth = 1
            j = i + 2
            while j < len(text) and depth:
                if text.startswith("/*", j):
                    depth += 1
                    j += 2
                elif text.startswith("*/", j):
                    depth -= 1
                    j += 2
                else:
                    line += text[j] == "\n"
                    j += 1
            if depth:
                raise ValueError(f"unterminated block comment at line {line}")
            i = j
            continue
        raw_end = None
        for prefix in ("br", "cr", "r"):
            if not text.startswith(prefix, i):
                continue
            quote = i + len(prefix)
            while quote < len(text) and text[quote] == "#":
                quote += 1
            if quote >= len(text) or text[quote] != '"':
                continue
            hashes = text[i + len(prefix):quote]
            close = text.find('"' + hashes, quote + 1)
            if close < 0:
                raise ValueError(f"unterminated raw literal at line {line}")
            raw_end = close + 1 + len(hashes)
            break
        if raw_end is not None:
            line += text.count("\n", i, raw_end)
            i = raw_end
            continue
        if text.startswith("r#", i) and i + 2 < len(text) and (text[i + 2].isalpha() or text[i + 2] == "_"):
            j = i + 3
            while j < len(text) and (text[j].isalnum() or text[j] == "_"):
                j += 1
            out.append(Token(text[i:j], line, i, j))
            i = j
            continue
        quote = i + 1 if ch in ("b", "c") and text[i + 1:i + 2] in ('"', "'") else i
        delimiter = text[quote:quote + 1]
        if delimiter == "'":
            j = quote + 1
            if text[j:j + 1] == "\\":
                j += 2
                if text[quote + 2:j] == "u" and text[j:j + 1] == "{":
                    close = text.find("}", j + 1)
                    j = len(text) if close < 0 else close + 1
                elif text[quote + 2:j] == "x":
                    j += 2
            else:
                j += 1
            if text[j:j + 1] == "'":
                i = j + 1
                continue
        if delimiter == '"':
            j = quote + 1
            escaped = False
            while j < len(text):
                if not escaped and text[j] == '"':
                    j += 1
                    break
                escaped = not escaped and text[j] == "\\"
                if text[j] != "\\":
                    escaped = False
                j += 1
            else:
                raise ValueError(f"unterminated string at line {line}")
            line += text.count("\n", i, j)
            i = j
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < len(text) and (text[j].isalnum() or text[j] == "_"):
                j += 1
            out.append(Token(text[i:j], line, i, j))
            i = j
            continue
        out.append(Token(ch, line, i, i + 1))
        i += 1
    return out


def rust_group_ends(tokens: list[Token]) -> dict[int, int]:
    ends = {}
    stack = []
    for i, token in enumerate(tokens):
        if token.value in GROUP_CLOSE:
            stack.append((i, GROUP_CLOSE[token.value]))
        elif token.value in GROUP_CLOSE.values():
            if not stack or token.value != stack[-1][1]:
                raise ValueError(f"unbalanced delimiter at line {token.line}")
            opener, _ = stack.pop()
            ends[opener] = i + 1
    if stack:
        raise ValueError(f"unclosed delimiter at line {tokens[stack[-1][0]].line}")
    return ends


def rust_identifier(value: str) -> bool:
    plain = value[2:] if value.startswith("r#") else value
    return bool(plain) and (plain[0].isalpha() or plain[0] == "_") and all(
        ch.isalnum() or ch == "_" for ch in plain[1:])


class RustItems:
    def __init__(self, text: str):
        self.tokens = rust_tokens(text)
        self.groups = rust_group_ends(self.tokens)
        self.sites: list[TestSite] = []

    def value(self, i: int) -> str:
        return self.tokens[i].value

    def attribute(self, i: int, limit: int) -> tuple[int, bool] | None:
        if i + 1 >= limit or self.value(i) != "#":
            return None
        bracket = i + 1
        outer = True
        if self.value(bracket) == "!":
            bracket += 1
            outer = False
        if bracket >= limit or self.value(bracket) != "[":
            return None
        end = self.groups[bracket]
        body = [t.value for t in self.tokens[bracket + 1:end - 1]]
        if outer and body[:1] == ["test"] and body != ["test"]:
            raise ValueError(f"unsupported test attribute at line {self.tokens[i].line}")
        return end, outer and body == ["test"]

    def skip_item(self, i: int, limit: int, angles: bool = False) -> int:
        depth = 0
        while i < limit:
            value = self.value(i)
            if value == ";" and depth == 0:
                return i + 1
            if angles and value == "<":
                depth += 1
                i += 1
            elif angles and value == ">" and depth:
                depth -= 1
                i += 1
            elif value in GROUP_CLOSE:
                end = self.groups[i]
                if value == "{" and depth == 0:
                    return end
                i = end
            else:
                i += 1
        return limit

    def module_body(self, i: int, limit: int) -> tuple[int | None, int]:
        while i < limit:
            value = self.value(i)
            if value == ";":
                return None, i + 1
            if value == "{":
                return i, self.groups[i]
            i = self.groups[i] if value in ("(", "[") else i + 1
        return None, limit

    def macro_rules(self, i: int, limit: int) -> int:
        if i + 3 >= limit or self.value(i + 1) != "!" or not rust_identifier(self.value(i + 2)):
            raise ValueError(f"unsupported macro definition at line {self.tokens[i].line}")
        opening = i + 3
        if self.value(opening) not in GROUP_CLOSE:
            raise ValueError(f"unsupported macro body at line {self.tokens[i].line}")
        end = self.groups[opening]
        j = opening + 1
        while j < end - 1:
            if self.value(j) in (";", ","):
                j += 1
                continue
            if self.value(j) not in GROUP_CLOSE:
                raise ValueError(f"unsupported macro matcher at line {self.tokens[j].line}")
            j = self.groups[j]
            if j + 2 >= end or (self.value(j), self.value(j + 1)) != ("=", ">"):
                raise ValueError(f"unsupported macro arm at line {self.tokens[j].line}")
            opening = j + 2
            if self.value(opening) not in GROUP_CLOSE:
                raise ValueError(f"unsupported macro transcriber at line {self.tokens[opening].line}")
            next_i = self.groups[opening]
            self.walk(opening + 1, next_i - 1, macro=True)
            j = next_i
        return end

    def walk(self, i: int, limit: int, macro: bool = False) -> None:
        while i < limit:
            if self.value(i) == ";":
                i += 1
                continue
            if macro and self.value(i) == "$" and i + 1 < limit and self.value(i + 1) == "(":
                end = self.groups[i + 1]
                self.walk(i + 2, end - 1, macro=True)
                i = end
                while i < limit and self.value(i) in (",", ";", "*", "+", "?"):
                    i += 1
                continue
            attributes = []
            while attribute := self.attribute(i, limit):
                end, is_test = attribute
                if is_test:
                    attributes.append((i, end))
                i = end
                if i >= limit:
                    break
            if i >= limit:
                if attributes:
                    raise ValueError("test attribute without an item")
                break
            if self.value(i) == "pub":
                i += 1
                if i < limit and self.value(i) == "(":
                    i = self.groups[i]
            while i < limit and self.value(i) in ("const", "async", "safe", "unsafe", "default", "auto"):
                i += 1
            if i < limit and self.value(i) == "extern":
                i += 1
            if i >= limit:
                raise ValueError("incomplete item")
            kind = self.value(i)
            if kind == "mod" and i + 1 < limit and rust_identifier(self.value(i + 1)):
                if attributes:
                    raise ValueError(f"test attribute on a module at line {self.tokens[i].line}")
                body, next_i = self.module_body(i + 2, limit)
                if body is not None:
                    self.walk(body + 1, next_i - 1, macro)
                i = next_i
                continue
            if kind == "macro_rules":
                if attributes:
                    raise ValueError(f"test attribute on a macro at line {self.tokens[i].line}")
                i = self.macro_rules(i, limit)
                continue
            name = i + 1
            if macro and name < limit and self.value(name) == "$":
                name += 1
            if kind == "fn" and name + 1 < limit and rust_identifier(self.value(name)) and self.value(name + 1) == "(":
                if len(attributes) > 1:
                    raise ValueError(f"duplicate test attributes at line {self.tokens[i].line}")
                for start, end in attributes:
                    self.sites.append(TestSite(self.tokens[start].start, self.tokens[end - 1].end,
                                               self.tokens[start].line, self.value(name), macro))
                i = self.skip_item(name + 1, limit, angles=True)
                continue
            if attributes:
                raise ValueError(f"unsupported test item at line {self.tokens[i].line}")
            i = self.skip_item(i, limit)


def test_sites(text: str) -> list[TestSite]:
    """Locate executable free-function test attributes, including macro transcribers."""
    items = RustItems(text)
    items.walk(0, len(items.tokens))
    return items.sites


def assignments(sites: Mapping[str, list[TestSite]]) -> dict[str, str]:
    """Assign whole-file cohorts deterministically to the fixed library roles."""
    remaining = set(sites)
    units = []
    for cohort in COHORTS:
        group = tuple(sorted(remaining.intersection(cohort)))
        if group:
            units.append(group)
            remaining.difference_update(group)
    units.extend((name,) for name in remaining)
    units.sort(key=lambda group: (-sum(len(sites[name]) for name in group), group))
    loads = dict.fromkeys(ROLES, 0)
    result = {}
    for group in units:
        role = min(ROLES, key=lambda name: (loads[name], name))
        for name in group:
            result[name] = role
            loads[role] += len(sites[name])
    return result


def read_file(path: Path) -> bytes:
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(descriptor, "rb") as source:
        if not stat.S_ISREG(os.fstat(source.fileno()).st_mode):
            raise ValueError(f"unsupported input file: {path}")
        return source.read()


def inventory(package: Path, roots: tuple[Path, ...] | None = None) -> dict[str, dict]:
    info = package.lstat()
    if not stat.S_ISDIR(info.st_mode):
        raise ValueError("Cargo source root must be a regular directory")
    entries = {"": {"kind": "directory", "mode": stat.S_IMODE(info.st_mode)}}

    def walk(directory: Path) -> None:
        for path in sorted(directory.iterdir()):
            relative = path.relative_to(package)
            if roots is not None and not any(relative == root or relative.is_relative_to(root)
                                             or root.is_relative_to(relative) for root in roots):
                continue
            if (path.name in (".git", "__pycache__") or path.suffix == ".pyc"
                    or any(relative == omitted or relative.is_relative_to(omitted) for omitted in OMIT_TREES)):
                continue
            info = path.lstat()
            row = {"mode": stat.S_IMODE(info.st_mode)}
            if stat.S_ISLNK(info.st_mode):
                target = os.readlink(path)
                if Path(target).is_absolute():
                    raise ValueError(f"absolute input symlink: {relative}")
                try:
                    resolved = path.resolve(strict=True)
                except (OSError, RuntimeError) as error:
                    raise ValueError(f"invalid input symlink: {relative}") from error
                if not resolved.is_relative_to(package) or any(
                        relative.is_relative_to(source) for source in (Path("src"), SOLVER / "src", NATIVE / "src")):
                    raise ValueError(f"unsupported input symlink: {relative}")
                row.update(kind="symlink", target=target, resolved=resolved.relative_to(package).as_posix())
            elif stat.S_ISDIR(info.st_mode):
                row["kind"] = "directory"
                entries[relative.as_posix()] = row
                walk(path)
                continue
            elif stat.S_ISREG(info.st_mode):
                data = read_file(path)
                row.update(kind="file", bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
            else:
                raise ValueError(f"unsupported input: {relative}")
            entries[relative.as_posix()] = row
    walk(package)
    for name, row in entries.items():
        if row["kind"] == "symlink" and row["resolved"] not in entries:
            raise ValueError(f"symlink points to omitted input: {name}")
    return entries


def discover(package: Path, inputs: dict[str, dict] | None = None) -> tuple[dict[str, list[TestSite]], dict[str, str]]:
    """Discover source test items and their whole-file assignment."""
    package = package.absolute()
    inputs = inventory(package) if inputs is None else inputs
    found = {}
    for name, row in sorted(inputs.items()):
        if row["kind"] != "file" or not name.startswith("src/") or not name.endswith(".rs"):
            continue
        data = read_file(package / name)
        if hashlib.sha256(data).hexdigest() != row["sha256"]:
            raise ValueError(f"source changed during preparation: {name}")
        try:
            sites = test_sites(data.decode("utf-8"))
        except ValueError as error:
            raise ValueError(f"{name}: {error}") from error
        if sites:
            found[name] = sites
    return found, assignments(found)


def render(text: str, sites: list[TestSite]) -> str:
    for site in sorted(sites, key=lambda item: item.start, reverse=True):
        ending = "".join(ch for ch in text[site.start:site.end] if ch in "\r\n")
        text = text[:site.start] + "#[cfg(any())]" + ending + text[site.end:]
    return text



def runtime_tools(package: Path, inputs: Mapping[str, dict]) -> dict[str, str]:
    readers = [name for name in DIGEST_READERS if name in inputs]
    if not readers:
        return {}
    for name in DIGEST_READERS:
        if inputs.get(name, {}).get("kind") != "file" or read_file(package / name).count(LEGACY_DIGEST_COMMAND) != 1:
            raise ValueError(f"unsupported runtime digest command: {name}")
    selected = shutil.which("sha256sum")
    if selected is None:
        raise ValueError("runtime sha256sum is unavailable")
    executable = Path(selected).absolute()
    if not executable.is_file() or not os.access(executable, os.X_OK):
        raise ValueError("runtime sha256sum is not executable")
    return {"sha256sum": str(executable)}


def adapt_runtime_tools(name: str, data: bytes, tools: Mapping[str, str]) -> bytes:
    if name not in DIGEST_READERS:
        return data
    command = ("Command::new(" + json.dumps(tools["sha256sum"], ensure_ascii=False) + ")").encode("utf-8")
    return data.replace(LEGACY_DIGEST_COMMAND, command)


def wrapper_source(original: Path, copied: Path) -> bytes:
    configuration = repr({"original": str(original), "copied": str(copied)})
    return ("#!" + sys.executable + "\n" + '''import importlib.util
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
CONFIG = ''' + configuration + '''
original = Path(CONFIG["original"])
copied = Path(CONFIG["copied"])
helper = copied / "tools/bench/rustc_repro.py"
spec = importlib.util.spec_from_file_location("ci_rustc_repro", helper)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
for name, suffix in (("CARGO_MANIFEST_DIR", ""), ("CARGO_MANIFEST_PATH", "/Cargo.toml")):
    if os.environ.get(name) == str(copied / "crates/axiom-smt") + suffix:
        os.environ[name] = str(original / "crates/axiom-smt") + suffix
cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
flags = module.remap_flags(original, cargo_home)
for prefix in dict.fromkeys((copied.absolute(), copied.resolve())):
    flags.append(f"--remap-path-prefix={prefix}=/axiom")
compiler, *arguments = sys.argv[1:]
os.execvp(compiler, [compiler, *arguments, *flags])
''').encode("utf-8")


@dataclass(frozen=True)
class Prepared:
    root: Path
    package: Path
    target: Path
    identity: str
    sites: dict[str, list[TestSite]]
    assignments: dict[str, str]

    def environment(self, base: Mapping[str, str] | None = None) -> dict[str, str]:
        env = dict(os.environ if base is None else base)
        if any(env.get(name) for name in AMBIENT_COMPILER):
            raise ValueError("CI source preparation requires no ambient compiler flags or wrappers")
        env.update(RUSTC_WRAPPER=str(self.root / "ci-rustc-wrapper.py"), CARGO_TARGET_DIR=str(self.target),
                   AXIOM_SMT_WORKSPACE_ROOT=str(self.root))
        return env


def remove_owned(directory: Path) -> None:
    if directory.is_symlink():
        raise ValueError("owned source directory became a symlink")
    for current, _, _ in os.walk(directory, followlinks=False):
        mode = stat.S_IMODE(Path(current).stat().st_mode)
        os.chmod(current, mode | stat.S_IRWXU, follow_symlinks=False)
    shutil.rmtree(directory)


@contextmanager
def prepare(root: Path, directory: Path, role: str) -> Iterator[Prepared]:
    """Create one exclusively owned source/target pair and remove it on exit."""
    if role not in ROLES:
        raise ValueError("unknown library role")
    root = root.resolve()
    package = root / SOLVER
    if not stat.S_ISDIR(package.lstat().st_mode) or not stat.S_ISDIR((root / NATIVE).lstat().st_mode):
        raise ValueError("Cargo source root must be a regular directory")
    directory = directory.absolute()
    if directory.is_symlink():
        raise ValueError("source output must not be a symlink")
    resolved = directory.resolve()
    if resolved.is_relative_to(root) and not resolved.is_relative_to(root / "target"):
        raise ValueError("source output inside checkout must be under its ignored target directory")
    if any(os.environ.get(name) for name in AMBIENT_COMPILER):
        raise ValueError("CI source preparation requires no ambient compiler flags or wrappers")
    inputs = inventory(root, WORKSPACE_INPUTS)
    if any(inputs.get(name, {}).get("kind") != "file" for name in REQUIRED):
        raise ValueError("missing required Cargo source inputs")
    manifest = tomllib.loads(read_file(root / "Cargo.toml").decode("utf-8"))
    if "package" in manifest or manifest.get("workspace") != {
            "members": [SOLVER.as_posix(), NATIVE.as_posix()], "resolver": "2"}:
        raise ValueError("unsupported copied Cargo workspace membership")
    package_inputs = {Path(name).relative_to(SOLVER).as_posix(): row for name, row in inputs.items()
                      if Path(name).is_relative_to(SOLVER)}
    sites, groups = discover(package, package_inputs)
    tools = runtime_tools(package, package_inputs)
    renderer = hashlib.sha256(read_file(Path(__file__).resolve())).hexdigest()
    material = {"original": str(root), "role": role, "inputs": inputs, "renderer": renderer, "python": sys.executable,
                "runtime_tools": tools}
    identity = hashlib.sha256(json.dumps(material, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    directory.parent.mkdir(parents=True, exist_ok=True)
    directory.mkdir()
    try:
        partial = directory / ".partial"
        copied = directory / ("inputs-" + identity + "-" + role)
        destination = partial
        destination.mkdir(parents=True)
        for name, row in sorted(inputs.items()):
            if not name:
                continue
            target = destination / name
            if row["kind"] == "directory":
                target.mkdir()
            elif row["kind"] == "symlink":
                target.symlink_to(row["target"])
            else:
                data = read_file(root / name)
                if hashlib.sha256(data).hexdigest() != row["sha256"]:
                    raise ValueError(f"source changed during preparation: {name}")
                relative = Path(name).relative_to(SOLVER).as_posix() if Path(name).is_relative_to(SOLVER) else ""
                if relative in sites and groups[relative] != role:
                    data = render(data.decode("utf-8"), sites[relative]).encode("utf-8")
                data = adapt_runtime_tools(relative, data, tools)
                target.write_bytes(data)
                target.chmod(row["mode"])
        wrapper = partial / "ci-rustc-wrapper.py"
        wrapper.write_bytes(wrapper_source(root, copied))
        wrapper.chmod(0o700)
        for name, row in sorted(inputs.items(), key=lambda item: len(Path(item[0]).parts), reverse=True):
            if row["kind"] == "directory":
                (destination / name).chmod(row["mode"])
        if inventory(root, WORKSPACE_INPUTS) != inputs:
            raise ValueError("source changed during preparation")
        partial.rename(copied)
        target = directory / ("target-" + identity + "-" + role)
        yield Prepared(copied, copied / SOLVER, target, identity, sites, groups)
    finally:
        remove_owned(directory)
