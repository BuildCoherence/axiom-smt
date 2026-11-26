import collections
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import full_protocol as protocol


class FullProtocolTests(unittest.TestCase):
    def test_frozen_population_panel_and_shards(self):
        frozen = json.loads(protocol.PACKET.read_text())
        cases = frozen["cases"]
        by_id = {case["case_id"]: case for case in cases}
        panel = [by_id[case_id] for case_id in frozen["panel"]["case_ids"]]
        rows = frozen["schedule"]["rows"]
        self.assertEqual((len(cases), len(panel), len(rows)), (7503, 512, 42635))
        self.assertEqual(len({case["identity"] for case in cases}), 7503)
        self.assertEqual(len({row["run_id"] for row in rows}), 42635)
        self.assertEqual({case["family"] for case in panel},
                         {case["family"] for case in cases})
        self.assertEqual({(case["status_label"], case["size_bin"]) for case in panel},
                         {(label, size) for label in ("sat", "unsat") for size in range(4)})
        self.assertEqual(collections.Counter(case["family"] for case in panel),
                         frozen["panel"]["family_quotas"])
        self.assertEqual(len(frozen["schedule"]["shards"]), 72)
        self.assertEqual(sum(shard["request_count"] for shard in frozen["schedule"]["shards"]),
                         len(rows))
        self.assertEqual({shard["pass"] for shard in frozen["schedule"]["shards"][:64]}, {1})
        self.assertEqual({shard["pass"] for shard in frozen["schedule"]["shards"][64:68]}, {2})
        self.assertEqual({shard["pass"] for shard in frozen["schedule"]["shards"][68:]}, {3})
        self.assertEqual(len(frozen["validation"]["conditional_rows"]), 7503)

    def test_reversed_panel_and_duplicate_identity_rejected(self):
        cases = [{"case_id": f"full-{i:05d}", "identity": f"non-incremental/QF_UF/F/{i}.smt2"}
                 for i in range(1, 21)]
        panel = cases[:8]
        with (patch.object(protocol, "CENSUS_SHARDS", 4),
              patch.object(protocol, "PANEL_SHARDS_PER_PASS", 2),
              patch.object(protocol, "PROOF_SHARDS", 4),
              patch.object(protocol, "BASE_REQUEST_COUNT", 180)):
            rows, validation = protocol.schedule(cases, panel)
            shards = protocol.shard_manifest(rows)
            self.assertEqual(len(rows), 180)
            self.assertEqual(len(shards), 8)
            self.assertEqual(len(validation), 20)
            self.assertEqual([row["case_id"] for row in rows[100:105]], [panel[-1]["case_id"]] * 5)
            self.assertEqual([row["solver"] for row in rows[100:105]],
                             list(reversed(protocol.solver_pair_order(panel[-1]["case_id"], 1))))
            self.assertEqual([row["case_id"] for row in rows[140:145]], [panel[0]["case_id"]] * 5)
            with self.assertRaisesRegex(ValueError, "base request IDs"):
                protocol.schedule(cases[:-1] + [cases[0]], panel)

    def test_packet_reconstructs_from_exact_sources(self):
        missing = protocol.selection.locations.missing_inputs(
            protocol.selection.ARCHIVE, protocol.selection.METADATA)
        if missing:
            self.skipTest("configured full-protocol inputs are absent: " + ", ".join(missing))
        self.assertEqual(protocol.template(), json.loads(protocol.PACKET.read_text()))
        self.assertFalse((Path(__file__).resolve().parent.parent /
                          "checkpoint/full_protocol.py").exists())




class ConfiguredPathsTests(unittest.TestCase):
    def test_environment_paths_resolve_only_when_needed(self):
        import os
        import tempfile
        with patch.dict(os.environ, {}, clear=True):
            self.assertEqual(protocol.resolve_paths({"path": "/data/example"}), {"path": "/data/example"})
            for variable in ("AXIOM_SMT_DATA", "AXIOM_SMT_STATE"):
                for value in (None, ""):
                    if value is None:
                        os.environ.pop(variable, None)
                    else:
                        os.environ[variable] = value
                    with self.assertRaisesRegex(SystemExit, variable + " is not set"):
                        protocol.resolve_paths("${" + variable + "}/jobs")
        with tempfile.TemporaryDirectory() as temporary:
            with patch.dict(os.environ, {"AXIOM_SMT_DATA": temporary + "/data",
                                         "AXIOM_SMT_STATE": temporary + "/state"}, clear=True):
                self.assertEqual(protocol.resolve_paths({"argv": ["${AXIOM_SMT_DATA}/solver"],
                                                         "root": "${AXIOM_SMT_STATE}/jobs"}),
                                 {"argv": [temporary + "/data/solver"], "root": temporary + "/state/jobs"})


if __name__ == "__main__":
    unittest.main()
