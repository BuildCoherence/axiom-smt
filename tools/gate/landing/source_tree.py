import hashlib
from pathlib import Path
import stat

import subprocess


class InputError(ValueError):
    pass


class Git:
    def __init__(self, repo: Path):
        self.repo = repo

    def run(self, *args: str) -> bytes:
        result = subprocess.run(["git", *args], cwd=self.repo, capture_output=True, timeout=120)
        if result.returncode:
            raise InputError("source_tree git command failed")
        return result.stdout

    @staticmethod
    def path(raw: bytes) -> str:
        try:
            return raw.decode("utf-8")
        except UnicodeDecodeError as error:
            raise InputError("source_tree requires UTF-8 paths") from error

    def blob(self, oid: str) -> bytes:
        return self.run("cat-file", "blob", oid)


SINGLE_FILES = (
    'axiom-smt/build.rs',
    'axiom-smt/hot-text.ld',
    'axiom-smt/.cargo/config.toml',
    'axiom-smt/tools/bench/rustc_repro.py',
    'flake.lock',
    'nix/package.nix',
    'rust-toolchain.toml',
)
WORKSPACE_SINGLE_FILES = (
    'Cargo.toml', 'Cargo.lock', '.cargo/config.toml',
    'crates/axiom-smt/Cargo.toml', 'crates/native-consumer/Cargo.toml',
    'crates/axiom-smt/build.rs', 'crates/axiom-smt/hot-text.ld',
    'tools/bench/rustc_repro.py', 'flake.lock', 'nix/package.nix', 'rust-toolchain.toml',
)
SOURCE_DIRECTORIES = ('axiom-smt/src', 'crates/axiom-smt/src', 'crates/native-consumer/src')


def selected(path: str) -> bool:
    return (path in (*SINGLE_FILES, *WORKSPACE_SINGLE_FILES)
            or any(path.startswith(directory + '/') for directory in SOURCE_DIRECTORIES)
            or (path.startswith('axiom-smt/Cargo.') and path.count('/') == 1)
            or (path.startswith('Cargo.') and path.count('/') == 0))


def single_files(files: dict[str, tuple[str, bytes]]) -> tuple[str, ...]:
    workspace = any(path.startswith('crates/') or path.startswith('Cargo.') for path in files)
    if not workspace:
        return SINGLE_FILES
    required = set(WORKSPACE_SINGLE_FILES[:8])
    if (not required <= files.keys() or any(path.startswith('axiom-smt/') for path in files)
            or any(not any(path.startswith(directory + '/') for path in files)
                   for directory in SOURCE_DIRECTORIES[1:])):
        raise InputError('source_tree requires a complete, unmixed workspace layout')
    return WORKSPACE_SINGLE_FILES


def digest(files: dict[str, tuple[str, bytes]]) -> str:
    if any('\n' in path or '\r' in path for path in files):
        raise InputError('source_tree requires single-line paths')
    lines = {path: f'{mode} {hashlib.sha256(data).hexdigest()} {path}'
             for path, (mode, data) in files.items()}
    lines.update({path: 'absent ' + path for path in single_files(files) if path not in files})
    text = ''.join(lines[path] + '\n' for path in sorted(lines, key=lambda p: p.encode('utf-8')))
    return 'st1:' + hashlib.sha256(text.encode('utf-8')).hexdigest()


def from_commit(repo: Path, revision: str) -> str:
    git = Git(repo)
    files = {}
    for record in git.run('ls-tree', '-rzt', '--full-tree', revision).split(b'\0'):
        if not record:
            continue
        header, raw_path = record.split(b'\t', 1)
        path = git.path(raw_path)
        mode, kind, oid = header.decode('ascii').split()
        if (path in SOURCE_DIRECTORIES
                or any(single.startswith(path + '/') for single in (*SINGLE_FILES, *WORKSPACE_SINGLE_FILES))):
            if mode == '120000':
                raise InputError('source_tree requires regular input directories')
        if selected(path):
            if kind == 'tree' and path not in (*SINGLE_FILES, *WORKSPACE_SINGLE_FILES):
                continue
            if kind != 'blob' or mode not in ('100644', '100755'):
                raise InputError('source_tree requires regular files')
            files[path] = (mode, git.blob(oid))
    return digest(files)


def from_directory(root: Path) -> str:
    files = {}
    singles = {root / path for path in (*SINGLE_FILES, *WORKSPACE_SINGLE_FILES)}
    candidates = list(singles)
    candidates.extend((root / 'axiom-smt').glob('Cargo.*'))
    candidates.extend(root.glob('Cargo.*'))
    for directory in SOURCE_DIRECTORIES:
        source = root / directory
        if source.is_symlink():
            raise InputError('source_tree requires a regular source directory')
        if source.exists():
            candidates.extend(source.rglob('*'))
    for path in candidates:
        if any(parent.is_symlink() for parent in (path, *path.parents) if parent != root):
            raise InputError('source_tree requires regular files')
        if not path.exists():
            continue
        if path.is_dir() and path not in singles:
            continue
        info = path.stat()
        if not stat.S_ISREG(info.st_mode):
            raise InputError('source_tree requires regular files')
        name = path.relative_to(root).as_posix()
        if '\n' in name or '\r' in name:
            raise InputError('source_tree requires single-line paths')
        files[name] = ('100755' if info.st_mode & stat.S_IXUSR else '100644', path.read_bytes())
    return digest(files)
