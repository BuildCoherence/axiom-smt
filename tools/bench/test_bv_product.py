"""Run the private BV path with cfg(test) absent in all four feature builds."""

import json
import os
from pathlib import Path
import resource
import subprocess
import unittest


SMT_ROOT = Path(__file__).resolve().parents[2]
MAX_MEMORY_KIB = 16_000_000


def bound_memory():
    requested = int(os.environ.get("AXIOM_BV_PRODUCT_MEMORY_KIB", MAX_MEMORY_KIB)) * 1024
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    maximum = MAX_MEMORY_KIB * 1024
    if hard != resource.RLIM_INFINITY:
        maximum = min(maximum, hard)
    limit = min(requested, maximum)
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))


class BvProductTests(unittest.TestCase):
    def run_features(self, features):
        name = "-".join(features) or "default"
        target_root = Path(os.environ.get(
            "AXIOM_BV_PRODUCT_TARGET_DIR",
            os.environ.get("CARGO_TARGET_DIR", SMT_ROOT / "target"),
        )) / "bv-product"
        target = target_root / name
        output = Path(os.environ.get("AXIOM_BV_PRODUCT_OUT", target_root / "receipts"))
        output.mkdir(parents=True, exist_ok=True)
        seconds = int(os.environ.get("AXIOM_BV_PRODUCT_TIMEOUT_SECONDS", "1200"))
        command = ["timeout", "-s", "9", str(seconds)]
        cpus = os.environ.get("AXIOM_BV_PRODUCT_CPUS")
        if cpus:
            command.extend(["taskset", "-c", cpus])
        command.extend([
            os.environ.get("CARGO", "cargo"), "run", "--release", "--locked", "--quiet",
            "--no-default-features", "--package", "axiom-smt", "--manifest-path", str(SMT_ROOT / "Cargo.toml"),
            "--example", "bv_product", "--jobs",
            os.environ.get("AXIOM_BV_PRODUCT_JOBS", os.environ.get("CARGO_BUILD_JOBS", "2")),
        ])
        if features:
            command.extend(["--features", ",".join(features)])
        environment = dict(os.environ, CARGO_TARGET_DIR=str(target))
        result = subprocess.run(
            command, cwd=SMT_ROOT, env=environment, capture_output=True,
            text=True, timeout=seconds + 30, preexec_fn=bound_memory,
        )
        record = {
            "features": list(features), "command": command, "returncode": result.returncode,
            "stdout": result.stdout, "stderr": result.stderr,
            "profile_overrides": {
                key: value for key, value in environment.items()
                if key.startswith("CARGO_PROFILE_RELEASE_")
                or key in {"RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"}
            },
        }
        receipt = output / f"{name}.json"
        receipt.write_text(json.dumps(record, indent=2) + "\n")
        self.assertEqual(result.returncode, 0, f"{receipt}\n{result.stdout}\n{result.stderr}")
        actual = json.loads(result.stdout)
        record["observed"] = actual
        receipt.write_text(json.dumps(record, indent=2) + "\n")
        self.assertEqual(actual, {
            "cfg_test": False, "proofs": "proofs" in features,
            "certify": "certify" in features, "nested_shared": "sat", "wide": "sat",
            "conflicting": "unsat", "model_guard": "rejected",
            "distinct_arity": "refused", "qf_bv": "sat", "qf_bv_proofs": "rejected",
        })

    def test_default_product_executes_private_bv_path(self):
        self.run_features(())

    def test_proofs_product_executes_private_bv_path(self):
        self.run_features(("proofs",))

    def test_certify_product_executes_checked_bv_path(self):
        self.run_features(("certify",))

    def test_proofs_certify_product_executes_checked_bv_path(self):
        self.run_features(("proofs", "certify"))


if __name__ == "__main__":
    unittest.main()
