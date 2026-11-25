#!/usr/bin/env python3
"""Reconstruct the lost M07 exclusion list from retained selection records."""
import contextlib
import hashlib
import json
from pathlib import Path
import locations
from types import SimpleNamespace

import selection

M07_LOST_PATH = locations.path("${AXIOM_SMT_STATE}/jobs/m07-KgaR2k32/manifest.json")
M07_LOST_BYTES = 191454
M07_LOST_SHA256 = "b080d13989a1c90f7bd2b6a683ae136941b8e42b476111ef37fdd335bbc173fd"
EXCLUDED_M04_IDS = (
    "non-incremental/QF_UF/2018-Goel-hwbench/QF_UF_brp.2.prop1_ab_cti_max.smt2",
    "non-incremental/QF_UF/2018-Goel-hwbench/QF_UF_needham.3.prop2_ab_cti_max.smt2",
    "non-incremental/QF_UF/QG-classification/loops6/iso_brn010.smt2",
    "non-incremental/QF_UF/QG-classification/loops6/iso_brn039.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/gensys_brn042.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/gensys_brn687.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/iso_brn1315.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/iso_brn181.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/iso_brn182.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/iso_brn794.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/iso_brn857.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/iso_icl1187.smt2",
    "non-incremental/QF_UF/QG-classification/qg5/iso_icl365.smt2",
)


def _digest(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


class _RecordedM07:
    """Stands in for the lost manifest: the recorded path and size, the one datum read."""

    def __fspath__(self):
        return str(M07_LOST_PATH)

    def __str__(self):
        return str(M07_LOST_PATH)

    def read_text(self):
        return json.dumps({"join": {"excluded_m04_ids": list(EXCLUDED_M04_IDS)}})

    def stat(self):
        return SimpleNamespace(st_size=M07_LOST_BYTES)


@contextlib.contextmanager
def recorded_input():
    """selection.build() with the lost m07 manifest supplied from the record."""
    if M07_LOST_PATH.is_file():
        if _digest(M07_LOST_PATH) != M07_LOST_SHA256:
            raise RuntimeError(
                f"lost m07 manifest present with another digest at {M07_LOST_PATH}")
        yield
        return
    real_sha256, real_m07 = selection.sha256, selection.M07
    selection.sha256 = lambda path: (
        M07_LOST_SHA256 if Path(path) == M07_LOST_PATH else real_sha256(path))
    selection.M07 = _RecordedM07()
    try:
        yield
    finally:
        selection.sha256, selection.M07 = real_sha256, real_m07


def built_selection():
    """The frozen selection re-derived by the unmodified tool from the recorded input."""
    with recorded_input():
        return selection.build()
