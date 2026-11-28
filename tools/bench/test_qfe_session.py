import argparse
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))

import capture_score as capture  # noqa: E402
import headline_metrics as metrics  # noqa: E402
import qfe_session as session  # noqa: E402


LIST = ("division\tlogic\tpath\tinput_sha256\texpected\n"
        "QF_Equality\tQF_UF\tnon-incremental/QF_UF/a.smt2\t" + "a" * 64 + "\tsat\n"
        "QF_Equality\tQF_AX\tnon-incremental/QF_AX/b.smt2\t" + "b" * 64 + "\tunknown\n"
        "QF_Bitvec\tQF_BV\tnon-incremental/QF_BV/c.smt2\t" + "c" * 64 + "\tsat\n")
CONFIGS = {"configs": [
    {"name": "axiom", "solver": "axiom-smt", "binary": "BIN/axiom", "arguments": ["--competition", "{input}"],
     "launch": "direct"},
    {"name": "yices", "solver": "Yices2", "binary": "BIN/yices", "arguments": ["{input}"], "launch": "direct",
     "env": {"PATH": "/bin"}}]}


def fake_record(request, answers):
    path = request["argv"][-1].split("/inputs/", 1)[1]
    solver = Path(request["argv"][0]).name
    answer = answers[(solver, path)]
    assert request["env"] == ({"LANG": "C", "LC_ALL": "C", "PATH": "/bin"} if solver == "yices"
                              else {"LANG": "C", "LC_ALL": "C"}), request["env"]
    job_dir = Path(request["output_dir"]) / request["run_id"]
    job_dir.mkdir(parents=True)
    record = {"launch": request["launch"], "outcome": {
        "execution_status": "completed", "logical_result": answer,
        "metrics": {"cpu": {"value": 0.5}, "wall": {"value": 0.6}, "peak_memory": {"value": 1000}}}}
    (job_dir / "result.json").write_text(json.dumps(record))
    (job_dir / "tool.output").write_text(f"{answer}\n")
    return record


class SessionTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        self.list = root / "list.tsv"
        self.list.write_text(LIST)
        for name in ("axiom", "yices"):
            (root / name).write_text(name)
        self.configs = root / "configs.json"
        self.configs.write_text(json.dumps(CONFIGS).replace("BIN", str(root)))
        self.out = root / "session"
        self.repo = root / "repo"
        (self.repo / "bench" / "points" / "2026").mkdir(parents=True)

    def tearDown(self):
        self.tmp.cleanup()

    def run_session(self, answers):
        args = argparse.Namespace(configs=self.configs, list=self.list, logics="QF_UF,QF_AX", reps=2, seed=7,
                                  out=self.out, inputs=Path("/inputs"), worker="test", workers=1)
        block = mock.MagicMock()
        block.__enter__.return_value = "26,58"
        with mock.patch.object(session.bench_cache, "whole_core_block", return_value=block), \
                mock.patch.object(session.bench_cache, "held_cpus", return_value=[26]), \
                mock.patch.object(session.os, "sched_setaffinity"), \
                mock.patch.object(session.run, "run_job", side_effect=lambda r: fake_record(r, answers)):
            return session.run_session(args)

    def export(self):
        return session.export(argparse.Namespace(
            out=self.out, list=self.list, axiom_config="axiom", compared_configs="yices", commit="c" * 40,
            features="certify", spec_ref='{"id": "sq2026-24s"}', machine_ref='{"id": "tr9970x-1"}',
            compared_with="[]", repo=self.repo))

    def test_plan_is_seeded_complete_and_limited_to_the_logics(self):
        listed = capture.read_list(self.list, {"list_sha256": capture.digest(self.list)})
        configs = json.loads(self.configs.read_text())["configs"]
        first = session.plan(listed, {"QF_UF", "QF_AX"}, configs, 3, 11)
        self.assertEqual(first, session.plan(listed, {"QF_UF", "QF_AX"}, configs, 3, 11))
        self.assertEqual(len(first), 2 * 2 * 3)
        self.assertNotIn("non-incremental/QF_BV/c.smt2", {job["path"] for job in first})

    def test_session_exports_a_data_point_with_same_session_verdicts(self):
        self.run_session({("axiom", "non-incremental/QF_UF/a.smt2"): "sat",
                          ("axiom", "non-incremental/QF_AX/b.smt2"): "unsat",
                          ("yices", "non-incremental/QF_UF/a.smt2"): "sat",
                          ("yices", "non-incremental/QF_AX/b.smt2"): "sat"})
        result = self.export()
        point, rows = metrics.load_point(self.repo / "bench" / "points" / "2026" / f"{result['id']}.json")
        self.assertEqual(point["same_session"], ["Yices2"])
        self.assertEqual(point["harness"]["launch"], "direct")
        self.assertEqual(point["machine"]["slots_held"], 1)
        self.assertIn("load_end", point["machine"])
        verdicts = {(r["solver"], r["logic"]): r["verdict"] for r in rows}
        self.assertEqual(verdicts[("axiom-smt", "QF_AX")], "disputed")
        self.assertEqual(verdicts[("axiom-smt", "QF_UF")], "correct")
        self.assertEqual(len(rows), 8)

    def test_partial_or_altered_session_is_refused(self):
        self.run_session({(s, p): "sat" for s in ("axiom", "yices")
                          for p in ("non-incremental/QF_UF/a.smt2", "non-incremental/QF_AX/b.smt2")})
        results = self.out / session.RESULTS
        lines = results.read_text().splitlines()
        results.write_text("\n".join(lines[:-1]) + "\n")
        with self.assertRaisesRegex(capture.CaptureRefused, "partial session"):
            session.verified_rows(self.out)
        results.write_text("\n".join(lines) + "\n")
        run_id = json.loads(lines[0])["run_id"]
        (self.out / "runs" / run_id / "tool.output").write_text("unsat\n")
        with self.assertRaisesRegex(capture.CaptureRefused, "artifact hash differs"):
            session.verified_rows(self.out)


if __name__ == "__main__":
    unittest.main()
