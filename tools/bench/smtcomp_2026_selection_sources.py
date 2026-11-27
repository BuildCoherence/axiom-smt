"""Pinned official inputs for the 2026 selection materializer."""

SOURCE_SHA256 = {
    "benchmarks-2026.json.gz": "ba855e47e1ed88e2e6bb26272e84a20a0e8f0c320adc704b062f4c287e586a54",
    "results-sq-2026.json.gz": "7abe5cadf800cc84db00506f85176378f714cdaa8c02a0e491059835f5039c58",
    "results-inc-2026.json.gz": "02553cb2a11547c032022184f97acf5938969c680c053e928d5caf4d67b612db",
    "results-mv-2026.json.gz": "ff49b61ddddab39246bea6652030be91162bd02e0f6bf6ead3efaf4b5611829e",
    "results-uc-2026.json.gz": "f917049c0ccfb123899309ca2c8e33284d20945f3d67dca92251e7b7c78b494a",
    "results-parallel-2026.json.gz": "5718ecb21890307c53a95dca9b88bae554fbf8f35478f1726dfd049365b35bdf",
}

OFFICIAL_COMMIT = "cd15cbedd4ef312d615448100797a80e922cf575"
SOURCE_URL_PREFIX = f"https://raw.githubusercontent.com/SMT-COMP/smt-comp.github.io/{OFFICIAL_COMMIT}/data/"
RELEASE_MANIFEST_SHA256 = "3078d76c7ea8475b5ece974a428f2106d64f04d310f8edb86b32402dc6a99b51"
RELEASE_VERIFICATION_SHA256 = "d39d8dc75b9e185abbc3bf4ba05783f4b88cd6e9711174e39bcc6c731afb903f"
OFFICIAL_DEFS_SHA256 = "5d2ee752d639a60980f5d80a4291e8ee18c5dc9c6831b1dbd678013456729d33"
OFFICIAL_SELECTION_SHA256 = "e4d5c9f9c8fc15ec500714f24e2c63aa439408109c9c9cc51b8243391223cdfb"
SEEDS = (22731074, 1, 2)
SPLIT_LABEL = "axiom-smtcomp-2026-path-v1"

TRACK_FILES = {
    "SingleQuery": "results-sq-2026.json.gz",
    "Incremental": "results-inc-2026.json.gz",
    "ModelValidation": "results-mv-2026.json.gz",
    "UnsatCore": "results-uc-2026.json.gz",
    "Parallel": "results-parallel-2026.json.gz",
}
