#!/usr/bin/env python3
import argparse
from collections import Counter
import functools
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import tomllib
import zlib

from pdf import DecodeError, pdf_chunks, pdf_text


CONFIG = Path(__file__).resolve().parent
CONTENT_EMAIL = 'contact@coherencelabs.net'
MAX_DEPTH = 32
HEX256 = re.compile(r'[0-9a-f]{64}')
FROZEN_TRACE_CASES = {
    'traces': (*range(1, 38), *range(39, 61), *range(62, 65)),
    'traces-v2': (*range(1, 61), *range(62, 69)),
}
FROZEN_TRACE_LOCATIONS = frozenset(
    f'{prefix}/checkpoint/{directory}/checkpoint-{case:03d}.trace.gz'
    for prefix in ('axiom-smt/tools/bench', 'tools/bench')
    for directory, cases in FROZEN_TRACE_CASES.items()
    for case in cases
)
QF_UF_REFERENCE_PATHS = frozenset((
    'axiom-smt/tools/bench/evidence/qf_uf_reference.tsv.gz',
    'tools/bench/evidence/qf_uf_reference.tsv.gz',
))
QF_UF_REFERENCE_SHA256 = 'fd45e3c65b879e62b1114e2c6cca3509f2edb90b8f205032a193acd736f8fe8a'


class InputError(Exception):
    pass


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read_text(path: Path, label: str) -> str:
    try:
        return path.read_text(encoding='utf-8')
    except (OSError, UnicodeError) as exc:
        raise InputError('missing or unreadable ' + label) from exc


def read_toml(content: str, label: str) -> dict:
    try:
        return tomllib.loads(content)
    except tomllib.TOMLDecodeError as exc:
        raise InputError('invalid ' + label) from exc


def allow_entries(rows: list, private: bool = False) -> set[tuple[str, str, str]]:
    entries = set()
    if not isinstance(rows, list):
        raise InputError('invalid allow entries')
    key = 'term' if private else 'pattern'
    fields = {'path', 'line_sha256', key} | (set() if private else {'reason'})
    for row in rows:
        if not isinstance(row, dict) or set(row) != fields:
            raise InputError('invalid allow entry fields')
        if not all(isinstance(value, str) and value for value in row.values()):
            raise InputError('invalid allow entry value')
        if not HEX256.fullmatch(row['line_sha256']):
            raise InputError('invalid allow entry sha256')
        entries.add((row['path'], row['line_sha256'], row[key].casefold() if private else row[key]))
    return entries


class Rules:
    def __init__(self, args: argparse.Namespace):
        config = args.config
        patterns = read_text(config / 'deny-public.txt', 'pattern file')
        self.patterns = []
        try:
            for line in patterns.splitlines():
                if line.strip() and not line.startswith('#'):
                    name, expression = line.split('\t', 1)
                    if not re.fullmatch(r'[A-Za-z][A-Za-z ]*', name):
                        raise ValueError()
                    self.patterns.append((name, re.compile(expression, re.IGNORECASE)))
        except (ValueError, re.error) as exc:
            raise InputError('invalid pattern file') from exc
        required = {'home directory', 'temporary path', 'worktree path', 'CGNAT', 'old bead prefix', 'private key', 'email'}
        names = [name for name, _ in self.patterns]
        if not required <= set(names) or len(names) != len(set(names)):
            raise InputError('missing required pattern or duplicate pattern name')
        contributors = read_toml(read_text(config / 'contributors.toml', 'contributors.toml'), 'contributors.toml')
        self.identities = set()
        try:
            if set(contributors) != {'identity'} or not contributors['identity']:
                raise ValueError()
            for row in contributors['identity']:
                if set(row) != {'name', 'email', 'kind'} or not all(isinstance(v, str) and v for v in row.values()):
                    raise ValueError()
                self.identities.add((row['name'], row['email']))
        except (TypeError, ValueError, KeyError) as exc:
            raise InputError('invalid contributors.toml') from exc
        self.emails = {email.casefold() for _, email in self.identities} | {CONTENT_EMAIL}
        public = read_toml(read_text(config / 'scan-allow.toml', 'scan-allow.toml'), 'scan-allow.toml')
        if set(public) != {'allow'}:
            raise InputError('invalid scan-allow.toml')
        self.allow = allow_entries(public['allow'])
        if any(pattern == 'private term' for _, _, pattern in self.allow):
            raise InputError('private term allowances belong in private terms input')
        self.terms = []
        self.private_allow = set()
        self.term_hash = None
        if not args.generic_only:
            if args.terms_file is not None:
                content = read_text(args.terms_file, 'terms file')
            elif 'DENY_TERMS' in os.environ:
                content = os.environ['DENY_TERMS']
            else:
                raise InputError('missing DENY_TERMS or --terms-file')
            private = read_toml(content, 'private terms input')
            if not {'terms'} <= set(private) <= {'terms', 'allow'}:
                raise InputError('invalid private terms fields')
            terms = private['terms']
            if not isinstance(terms, list) or not terms or not all(isinstance(t, str) and t.strip() and not any(c in t for c in '\r\n\x00') for t in terms):
                raise InputError('private terms must be a nonempty string array')
            self.terms = sorted({term.casefold() for term in terms})
            self.private_allow = allow_entries(private.get('allow', []), private=True)
            if any(term not in self.terms for _, _, term in self.private_allow):
                raise InputError('allowed private term absent from terms')
            canonical = [json.dumps(['term', term], ensure_ascii=False, separators=(',', ':')) for term in self.terms]
            canonical += [json.dumps(['allow', *entry], ensure_ascii=False, separators=(',', ':')) for entry in sorted(self.private_allow)]
            self.term_hash = sha256('\n'.join(canonical).encode())

    def safe_label(self, label: str) -> str:
        folded = label.casefold()
        positions = [index for index, char in enumerate(label) for _ in char.casefold()]
        hidden = set()
        for term in self.terms:
            start = 0
            while (found := folded.find(term, start)) >= 0:
                hidden.update(range(positions[found], positions[found + len(term) - 1] + 1))
                start = found + 1
        for _, pattern in self.patterns:
            for match in pattern.finditer(label):
                hidden.update(range(match.start(), match.end()))
        return ''.join(('[redacted]' if index == 0 or index - 1 not in hidden else '')
                       if index in hidden else (char if char.isprintable() else '?')
                       for index, char in enumerate(label))

    def candidates(self, text: str):
        for name, pattern in self.patterns:
            matches = list(pattern.finditer(text))
            if name == 'email':
                matches = [match for match in matches if match[0].casefold() not in self.emails]
            if matches:
                yield name, ''
        folded = text.casefold()
        for term in self.terms:
            if term in folded:
                yield 'private term', term


class Git:
    def __init__(self, repo: Path):
        self.repo = repo.resolve()
        self.run('rev-parse', '--git-dir')
        if self.run('rev-parse', '--is-shallow-repository').strip() == b'true':
            raise InputError('shallow repository cannot prove history clean')

    def run(self, *args: str, optional: bool = False, input_data: bytes | None = None) -> bytes:
        env = dict(os.environ, GIT_NO_REPLACE_OBJECTS='1', GIT_NO_LAZY_FETCH='1')
        try:
            result = subprocess.run(['git', '-C', str(self.repo), *args], capture_output=True, env=env, input=input_data)
        except OSError as exc:
            raise InputError('missing git binary') from exc
        if result.returncode and not optional:
            raise InputError('git input could not be read (' + args[0] + ')')
        return result.stdout if result.returncode == 0 else b''

    @functools.lru_cache(maxsize=128)
    def blob(self, oid: str) -> bytes:
        return self.run('cat-file', 'blob', oid)

    def tree(self, revision: str) -> dict[str, str]:
        entries = {}
        for record in self.run('ls-tree', '-rz', '--full-tree', revision).split(b'\x00'):
            if not record:
                continue
            header, path = record.split(b'\t', 1)
            mode, kind, oid = header.split()
            if kind != b'blob':
                raise InputError('unsupported tree entry')
            entries[self.path(path)] = oid.decode('ascii')
        return entries

    @staticmethod
    def path(path: bytes) -> str:
        try:
            return path.decode('utf-8')
        except UnicodeError as exc:
            raise InputError('non UTF-8 file path') from exc

    def index(self) -> dict[str, str]:
        entries = {}
        for record in self.run('ls-files', '--stage', '-z').split(b'\x00'):
            if not record:
                continue
            header, path = record.split(b'\t', 1)
            mode, oid, stage = header.split()
            if stage != b'0' or mode == b'160000':
                raise InputError('unmerged index or unsupported tree entry')
            entries[self.path(path)] = oid.decode('ascii')
        return entries

    def changed(self, commit: str) -> dict[str, str]:
        paths = self.run('diff-tree', '--root', '-m', '--no-commit-id', '--name-only', '--no-renames', '--diff-filter=ACMT', '-r', '-z', commit).split(b'\x00')
        tree = self.tree(commit)
        return {self.path(path): tree[self.path(path)] for path in paths if path and self.path(path) in tree}

    def export(self, entries: dict[str, str], destination: Path) -> None:
        for path, oid in entries.items():
            parts = PurePosixPath(path).parts
            if not parts or any(part in ('.', '..', '.git') for part in parts) or PurePosixPath(path).is_absolute():
                raise InputError('unsafe tracked path')
            target = destination.joinpath(*parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(self.blob(oid))


def container(data: bytes) -> bool:
    return data.startswith((b'\x1f\x8b', b'%PDF-'))


def decode(data: bytes, depth: int = 0) -> list[bytes]:
    if depth > MAX_DEPTH:
        raise DecodeError()
    if data.startswith(b'\x1f\x8b'):
        try:
            unwrapped = gzip.decompress(data)
        except (OSError, EOFError, zlib.error) as exc:
            raise DecodeError() from exc
        return decode(unwrapped, depth + 1)
    if data.startswith(b'%PDF-'):
        result = []
        for index, chunk in enumerate(pdf_chunks(data)):
            if index and chunk.startswith((b'\x1f\x8b', b'%PDF-')):
                result.extend(decode(chunk, depth + 1))
            else:
                result.append(chunk.decode('latin-1').encode())
                # Font programs are byte strings, not PDF content syntax.
                if index == 0 or b'\x00' not in chunk or re.search(rb'\b(?:BT|Tj|TJ)\b', chunk):
                    result.append(pdf_text(chunk).encode())
        return result
    if b'\x00' in data:
        raise UnicodeError()
    data.decode('utf-8')
    return [data]


class Scanner:
    def __init__(self, args: argparse.Namespace):
        self.args = args
        self.rules = Rules(args)
        self.git = Git(args.repo)
        self.counts = Counter()
        self.seen = set()
        self.scanned_blobs = 0
        self.blob_hits = {}
        self.gitleaks = args.gitleaks or shutil.which('gitleaks')
        if not self.gitleaks or not Path(self.gitleaks).is_file():
            raise InputError('missing gitleaks binary')
        self.gitleaks = str(Path(self.gitleaks).resolve())
        self.ignore = args.config / '.gitleaksignore'
        self.leak_config = args.config / 'gitleaks.toml'
        read_text(self.ignore, '.gitleaksignore')
        read_text(self.leak_config, 'gitleaks.toml')
        self.pinned_version = read_text(args.config / 'gitleaks-version.txt', 'gitleaks-version.txt').strip()

    def finding(self, label: str, number: int, pattern: str) -> None:
        key = (label, number, pattern)
        if key not in self.seen:
            self.seen.add(key)
            self.counts[pattern] += 1
            print(f'{self.rules.safe_label(label)}:{number}: {pattern}')

    def hits(self, data: bytes) -> list[tuple[int, str, str, str]]:
        hits = []
        for number, line in enumerate(data.splitlines(), 1):
            digest = sha256(line)
            try:
                text = line.decode('utf-8')
            except UnicodeError:
                hits.append((number, digest, 'unknown binary', ''))
                continue
            hits.extend((number, digest, name, term) for name, term in self.rules.candidates(text))
        return hits

    def emit(self, hits: list[tuple[int, str, str, str]], path: str, label: str) -> None:
        for number, digest, name, term in hits:
            if name == 'private term':
                if (path, digest, term) in self.rules.private_allow:
                    continue
            elif (path, digest, name) in self.rules.allow:
                continue
            self.finding(label, number, name)

    def text(self, data: bytes, path: str, label: str | None = None) -> None:
        self.emit(self.hits(data), path, path if label is None else label)

    def path(self, path: str, label: str | None = None) -> None:
        self.text(path.encode(), path, (label or path) + ' path')

    def blob(self, oid: str, path: str, commit: str | None = None) -> None:
        label = path + (f' (commit {commit})' if commit else '')
        if oid not in self.blob_hits:
            self.scanned_blobs += 1
            try:
                chunks = decode(self.git.blob(oid))
                self.blob_hits[oid] = [hit for chunk in chunks for hit in self.hits(chunk)]
            except DecodeError:
                self.blob_hits[oid] = [(1, '', 'container decode', '')]
            except UnicodeError:
                self.blob_hits[oid] = [(1, '', 'unknown binary', '')]
        self.emit(self.blob_hits[oid], path, label)

    def compressed_location(self, entries: dict[str, str], commit: str | None = None) -> None:
        for path, oid in entries.items():
            if path in QF_UF_REFERENCE_PATHS:
                if sha256(self.git.blob(oid)) != QF_UF_REFERENCE_SHA256:
                    self.finding(path + (f' (commit {commit})' if commit else ''), 1, 'compressed blob digest')
                continue
            allowed = (path.startswith(('axiom-smt/tests/fixtures/', 'crates/axiom-smt/tests/fixtures/'))
                       or path in ('axiom-smt/tools/submission/system-description.pdf',
                                   'tools/submission/system-description.pdf'))
            if not allowed and path not in FROZEN_TRACE_LOCATIONS and container(self.git.blob(oid)):
                self.finding(path + (f' (commit {commit})' if commit else ''), 1, 'compressed location')

    def identity(self, data: bytes, label: str) -> None:
        self.text(data, label)
        match = re.fullmatch(rb'(.*?) <([^<>]*)> [0-9]+ [+-][0-9]{4}', data.strip())
        try:
            identity = (match[1].decode(), match[2].decode()) if match else None
        except UnicodeError:
            identity = None
        if identity not in self.rules.identities or (identity and identity[1].casefold() == CONTENT_EMAIL):
            self.finding(label, 1, 'identity')

    def metadata(self, oid: str, kind: str) -> None:
        data = self.git.run('cat-file', kind, oid)
        header, _, message = data.partition(b'\n\n')
        for line in header.splitlines():
            field, _, value = line.partition(b' ')
            label = f'{kind} {oid} {field.decode("ascii", errors="replace")}'
            if kind == 'commit' and field in (b'author', b'committer'):
                self.identity(value, label)
            else:
                self.text(line, f'{kind} {oid} metadata')
        self.text(message, f'{kind} {oid} message')

    def leaks(self, mode: str, target: Path, log_opts: str | None = None) -> None:
        with tempfile.TemporaryDirectory(prefix='publication-leaks-') as temp:
            report = Path(temp) / 'report.json'
            command = [self.gitleaks, mode, '.' if mode == 'dir' else str(target), '--redact', '--report-format', 'json', '--report-path', str(report),
                       '--no-banner', '--no-color', '--ignore-gitleaks-allow', '--gitleaks-ignore-path', str(self.ignore), '--config', str(self.leak_config)]
            if log_opts:
                command += ['--log-opts', log_opts]
            env = {key: value for key, value in os.environ.items() if not key.startswith('GITLEAKS_')}
            env['GIT_NO_REPLACE_OBJECTS'] = '1'
            env['GOMAXPROCS'] = '4'
            try:
                result = subprocess.run(command, cwd=target if mode == 'dir' else temp, capture_output=True, env=env)
            except OSError as exc:
                raise InputError('gitleaks could not run') from exc
            if result.returncode not in (0, 1) or not report.is_file():
                raise InputError('gitleaks failed')
            try:
                findings = json.loads(report.read_text()) or []
                if not isinstance(findings, list) or (result.returncode == 1 and not findings):
                    raise ValueError()
                for row in findings:
                    path = row['File']
                    if mode == 'dir' and Path(path).is_absolute():
                        path = str(Path(path).relative_to(target))
                    commit = row.get('Commit', '')
                    # Report details can contain secrets even with redaction enabled.
                    self.finding(path + (f' (commit {commit})' if commit else ''), int(row['StartLine']), 'gitleaks')
            except (ValueError, KeyError, TypeError) as exc:
                raise InputError('invalid gitleaks report') from exc

    def version(self) -> None:
        try:
            result = subprocess.run([self.gitleaks, 'version'], capture_output=True)
        except OSError as exc:
            raise InputError('gitleaks could not run') from exc
        match = re.fullmatch(rb'v?(\d+\.\d+\.\d+)\s*', result.stdout)
        if result.returncode or not match:
            raise InputError('gitleaks version unavailable')
        print('gitleaks version: ' + match[1].decode())

    def commit_message(self) -> None:
        if self.args.message_file is None:
            raise InputError('missing --message-file')
        message = read_text(self.args.message_file, 'commit message').encode()
        identities = [(role, self.git.run('var', 'GIT_' + role.upper() + '_IDENT').strip()) for role in ('author', 'committer')]
        with tempfile.TemporaryDirectory(prefix='publication-message-') as temp:
            export = Path(temp)
            (export / 'commit-message').write_bytes(message)
            for role, data in identities:
                (export / role).write_bytes(data)
            self.leaks('dir', export)
        self.text(message, 'commit message')
        for role, data in identities:
            self.identity(data, 'commit ' + role)

    def run(self) -> int:
        self.version()
        if self.args.mode == 'commit-msg':
            self.commit_message()
        else:
            self.repository()
        print(f'summary: {sum(self.counts.values())} findings; {self.scanned_blobs} blobs scanned')
        print('term-list sha256: ' + (self.rules.term_hash or 'no terms loaded (generic-only)'))
        return 1 if self.counts else 0

    def repository(self) -> None:
        mode = self.args.mode
        refs = self.git.run('for-each-ref', '--format=%(objectname) %(objecttype) %(refname)').splitlines()
        if mode == 'range':
            revision = self.args.revision_range
            if not revision or revision.count('..') != 1 or '...' in revision:
                raise InputError('missing or invalid --range A..B')
            start, end = revision.split('..')
            if not start or not end or start.startswith('-') or end.startswith('-'):
                raise InputError('invalid range endpoints')
            left = self.git.run('rev-parse', '--verify', start + '^{commit}').strip().decode()
            right = self.git.run('rev-parse', '--verify', end + '^{commit}').strip().decode()
            revision = left + '..' + right
            commits = self.git.run('rev-list', revision).decode().splitlines()
            entries = self.git.tree(right)
            self.leaks('git', self.git.repo, revision)
        elif mode == 'full':
            commits = self.git.run('rev-list', '--all').decode().splitlines()
            head = self.git.run('rev-parse', '--verify', 'HEAD^{commit}', optional=True).strip().decode()
            entries = self.git.tree(head) if head else {}
            if refs or commits:
                self.leaks('git', self.git.repo, '--all')
        else:
            entries = self.git.index()
            commits = []
        with tempfile.TemporaryDirectory(prefix='publication-tree-') as temp:
            export = Path(temp)
            self.git.export(entries, export)
            self.leaks('dir', export)
        seen_blobs = set()
        seen_paths = set()
        paths = []
        for path, oid in entries.items():
            self.blob(oid, path)
            paths.append((path, None))
            seen_blobs.add(oid)
            seen_paths.add((oid, path))
        if mode == 'staged':
            head = self.git.run('rev-parse', '--verify', 'HEAD^{commit}', optional=True).strip().decode()
            if head:
                old = self.git.tree(head)
                self.compressed_location({path: oid for path, oid in entries.items() if old.get(path) != oid})
        for commit in commits:
            changed = self.git.changed(commit)
            parents = self.git.run('rev-list', '--parents', '-n', '1', commit).split()[1:]
            if parents:
                self.compressed_location(changed, commit)
            tree = self.git.tree(commit) if mode == 'full' else changed
            for path, oid in tree.items():
                paths.append((path, f'{path} (commit {commit})'))
                if (oid, path) not in seen_paths:
                    self.blob(oid, path, commit)
                    seen_blobs.add(oid)
                    seen_paths.add((oid, path))
        tags = []
        if mode == 'full':
            for row in refs:
                oid, kind, name = row.split(b' ', 2)
                peeled = self.git.run('rev-parse', '--verify', oid.decode() + '^{}').strip().decode()
                if self.git.run('cat-file', '-t', peeled).strip() == b'tree':
                    for path, blob in self.git.tree(peeled).items():
                        paths.append((path, f'{path} (tree {peeled})'))
                        if (blob, path) not in seen_paths:
                            self.blob(blob, path)
                            seen_blobs.add(blob)
                            seen_paths.add((blob, path))
            objects = self.git.run('rev-list', '--objects', '--all', '--no-object-names')
            types = self.git.run('cat-file', '--batch-check=%(objectname) %(objecttype)', input_data=objects)
            for row in types.splitlines():
                oid, kind = row.decode('ascii').split()
                if kind == 'blob' and oid not in seen_blobs:
                    self.blob(oid, 'blob ' + oid)
                    seen_blobs.add(oid)
                elif kind == 'tag':
                    tags.append(oid)
        for path, label in paths:
            self.path(path, label)
        for commit in commits:
            self.metadata(commit, 'commit')
        for tag in tags:
            self.metadata(tag, 'tag')
        if mode == 'full':
            for row in refs:
                oid, kind, name = row.split(b' ', 2)
                self.text(name, 'ref ' + oid.decode())


def install_hooks(args: argparse.Namespace) -> int:
    git = Git(args.repo)
    scan = args.scan.resolve()
    if not scan.is_file():
        raise InputError('missing scan location')
    read_text(args.terms_file, 'terms file')
    hooks = Path(os.fsdecode(git.run('rev-parse', '--git-path', 'hooks').strip()))
    if not hooks.is_absolute():
        hooks = git.repo / hooks
    hooks.mkdir(parents=True, exist_ok=True)
    common = ['--repo', str(git.repo), '--config', str(args.config.resolve()), '--terms-file', str(args.terms_file.resolve())]
    if args.gitleaks:
        common += ['--gitleaks', args.gitleaks]
    for mode in ('staged', 'commit-msg'):
        hook = hooks / ('pre-commit' if mode == 'staged' else mode)
        command = [sys.executable, str(scan), mode, *common]
        script = '#!/bin/sh\n'
        script += f'if [ ! -f {shlex.quote(str(scan))} ]; then\n  echo "publication scan: missing scan location" >&2\n  exit 2\nfi\n'
        script += 'exec ' + shlex.join(command)
        if mode == 'commit-msg':
            script += ' --message-file "$1"'
        hook.write_text(script + '\n')
        hook.chmod(0o755)
    print('publication hooks installed')
    return 0


def parser() -> argparse.ArgumentParser:
    help_text = '''Private input is TOML: terms = ["synthetic-term"]. Optional [[allow]] rows
have path, line_sha256 (line bytes without terminator), and term. Terms match
case-insensitive substrings. Supply --terms-file or DENY_TERMS containing the
same TOML; an explicit file takes precedence and must exist. Canonical SHA256:
casefolded unique terms sorted, then unique (path, line_sha256, casefolded term)
allow rows sorted; compact UTF-8 JSON arrays ["term",term] and
["allow",path,line_sha256,term], LF-joined without a final LF. Comments, blank
lines, CRLF and ordering do not affect it. Never put this input in the repo.
Public allowances: scan-allow.toml [[allow]] with path, line_sha256, pattern,
reason. deny-public.txt has name<TAB>regex. .gitleaksignore accepts both git
(commit:file:rule:line) and dir (file:rule:line) fingerprints. Full and range
scan committed trees; staged scans the index. Working and untracked files are
excluded. Use a complete, non-shallow clone for history scans.
Exit status: 0 clean, 1 findings, 2 invalid or missing input.'''
    result = argparse.ArgumentParser(description='Publication Scan', epilog=help_text,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    result.add_argument('mode', choices=('staged', 'commit-msg', 'range', 'full', 'install-hooks'))
    result.add_argument('--repo', type=Path, required=True)
    result.add_argument('--config', type=Path, default=CONFIG)
    result.add_argument('--terms-file', type=Path)
    result.add_argument('--generic-only', action='store_true')
    result.add_argument('--gitleaks')
    result.add_argument('--range', dest='revision_range')
    result.add_argument('--message-file', type=Path)
    result.add_argument('--scan', type=Path)
    return result


def main() -> int:
    args = parser().parse_args()
    args.config = args.config.resolve()
    try:
        if args.mode == 'install-hooks':
            if args.scan is None or args.terms_file is None:
                raise InputError('install-hooks requires --scan and --terms-file')
            return install_hooks(args)
        return Scanner(args).run()
    except InputError as exc:
        print('publication scan: ' + str(exc), file=sys.stderr)
        return 2
    except (OSError, ValueError, RecursionError):
        print('publication scan: unreadable or invalid input', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
