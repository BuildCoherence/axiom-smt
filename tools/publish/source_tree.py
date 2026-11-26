import importlib.util
from pathlib import Path

import scan


PATH = Path(__file__).resolve().parents[2] / "axiom-smt/tools/gate/landing/source_tree.py"
SPEC = importlib.util.spec_from_file_location("axiom_source_tree", PATH)
SOURCE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SOURCE)
SINGLE_FILES = SOURCE.SINGLE_FILES
selected = SOURCE.selected


def digest(files):
    try:
        return SOURCE.digest(files)
    except SOURCE.InputError as error:
        raise scan.InputError(str(error)) from error


def from_commit(repo, revision):
    try:
        return SOURCE.from_commit(repo, revision)
    except SOURCE.InputError as error:
        raise scan.InputError(str(error)) from error


def from_directory(root):
    try:
        return SOURCE.from_directory(root)
    except SOURCE.InputError as error:
        raise scan.InputError(str(error)) from error
