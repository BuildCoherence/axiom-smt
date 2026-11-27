"""Assert completed chain measurements against the independent contracts."""
import csv
import json
import os
from pathlib import Path
import unittest
import array_chain_run as driver


@unittest.skipUnless(os.environ.get("ARRAY_COUNT_RESULTS"), "completed run directory required")
class CountResults(unittest.TestCase):
    def setUp(self):
        self.root = Path(os.environ["ARRAY_COUNT_RESULTS"])

    def rows(self, name):
        with (self.root / name / "rows.tsv").open() as stream:
            return list(csv.DictReader(stream, delimiter="\t"))

    def totals(self, name):
        return json.loads((self.root / name / "totals.json").read_text())

    def test_own_index_reproduction_has_one_evaluated_lemma(self):
        for build in ["default", "certify"]:
            rows = self.rows("reproduction-" + build)
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["instances"], "1")
            self.assertEqual(rows[0]["same_index"], "1")
            self.assertEqual(rows[0]["other_index"], "0")
            self.assertEqual(rows[0]["evaluated"], "true")

    def test_table_33_expanded_counts_and_all_nine_refusal_reasons(self):
        comparison = json.loads((self.root / "table-default" / "table-comparison.json").read_text())
        self.assertEqual(comparison["counts"]["oracle_counts"], 32)
        self.assertEqual(comparison["counts"]["refused_reason"], 9)
        self.assertEqual(len(comparison["differences"]), 1)
        difference = comparison["differences"][0]
        self.assertEqual(difference["table"]["row"], "swap_swap_invalid_t3_np_nf_ai_00009_005")
        terms = json.loads((self.root / "term-set-comparison.json").read_text())
        native = {"i0", "i1", "i2", "i4", "i5", "i7", "i8", "__array_w0"}
        reference = {"i0", "i1", "i2", "i4", "i5", "i7", "i8"} | {"__w%d" % i for i in range(13)}
        self.assertEqual(set(terms["native_other_indices"]), native)
        self.assertEqual(set(terms["reference_other_indices"]), reference)
        self.assertEqual(int(difference["table"]["n_defs"]), 14)
        self.assertEqual(difference["differences"], [{"instance_counts": {
            "instances": {"actual": "253", "expected": "601"},
            "other_index": {"actual": "224", "expected": "560"},
            "extensionality": {"actual": "1", "expected": "13"},
            "witnesses": {"actual": "1", "expected": "13"}}}])
        # Expanded lets have one compared pair; named definitions add 12 pairs and their store instances.
        _, expected = driver.reference.read_table(driver.reference.TABLE)
        columns = {"instances": "n_instances_raw", "same_index": "n_row",
                   "other_index": "n_other", "extensionality": "n_ext", "witnesses": "n_witnesses"}
        for build in ["default", "certify"]:
            actual = {Path(row["file"]).stem: row for row in self.rows("table-" + build)}
            admitted = 0
            for item in expected:
                if item["expected"] != "admitted":
                    continue
                counts = {field: int(item[column]) for field, column in columns.items()}
                if item["row"] == terms["row"]:
                    counts.update(instances=253, same_index=28, other_index=224, extensionality=1, witnesses=1)
                    self.assertEqual(int(item["n_instances_raw"]) - counts["instances"], 28 * 12 + 12)
                    self.assertEqual(int(item["n_other"]) - counts["other_index"], 28 * 12)
                    self.assertEqual(int(item["n_ext"]) - counts["extensionality"], 12)
                self.assertEqual({field: int(actual[item["row"]][field]) for field in columns}, counts, item["row"])
                admitted += 1
            self.assertEqual(admitted, 33)

    def test_prediction_equals_emission_on_33_table_rows(self):
        for build in ["default", "certify"]:
            rows = [r for r in self.rows("table-" + build) if r["status"] in ["sat", "unsat"]]
            self.assertEqual(len(rows), 33)
            for row in rows:
                self.assertEqual(int(row["instances"]), sum(int(row[k]) for k in ["same_index", "other_index", "extensionality"]), row["file"])

    def test_prediction_equals_emission_on_5000_generated_problems(self):
        for build in ["default", "certify"]:
            rows = self.rows("generated-" + build)
            self.assertEqual(len({r["file"] for r in rows}), 5000)
            for row in rows:
                self.assertEqual(int(row["instances"]), sum(int(row[k]) for k in ["same_index", "other_index", "extensionality"]), row["file"])

    def test_library_551_shown_on_both_builds(self):
        for build in ["default", "certify"]:
            totals = self.totals("library-" + build)
            self.assertEqual(totals["timeout"], 1200)
            self.assertEqual(totals["right"], 551)
            self.assertEqual(totals["evaluated"], 272)
            self.assertEqual(totals["matched"], 279)
            if build == "certify":
                self.assertEqual(totals["certified"], 279)
            self.assertEqual(totals["abnormal"], 0)

    def test_generated_5000_shown_with_no_other_outcome(self):
        for build in ["default", "certify"]:
            totals = self.totals("generated-" + build)
            self.assertEqual(totals["right"], 5000)
            self.assertEqual(totals["evaluated"], 2500)
            self.assertEqual(totals["matched"], 2500)
            if build == "certify":
                self.assertEqual(totals["certified"], 2500)
            for name in ["wrong", "refused", "vetoed", "error", "abnormal", "unknown", "answered, not shown"]:
                self.assertEqual(totals[name], 0, name)

            self.assertTrue(all(row["status"] in ["sat", "unsat"] for row in self.rows("generated-" + build)))

    def test_270_controls_refused_with_their_reason_and_no_engine_answer(self):
        manifest = json.loads((self.root / "generated" / "control-manifest.json").read_text())
        expected = {row["file"]: row["declared"].split(":", 1)[1] for row in manifest}
        for build in ["default", "certify"]:
            rows = self.rows("control-" + build)
            self.assertEqual(len(rows), 270)
            constructors = []
            for row in rows:
                self.assertTrue(row["status"].startswith("refused(" + driver.REFUSAL_NAMES[expected[row["file"]]]), row["file"])
                self.assertEqual(row["engine_status"], "")
                if "h_ref_const_" in row["file"]:
                    constructors.append(row)
            self.assertEqual(len(constructors), 50)
            self.assertEqual(sum("constant_meaning" in r["file"] for r in rows), 20)

    def test_earlier_controls_sat_by_meaning_and_new_controls_unsat(self):
        with (self.root / "generated" / "judgments.tsv").open() as stream:
            rows = list(csv.DictReader(stream, delimiter="\t"))
        old = [r for r in rows if "h_ref_const_" in r["key"]]
        new = [r for r in rows if "constant_meaning" in r["key"]]
        self.assertEqual(len(old), 50)
        self.assertEqual(len(new), 20)
        self.assertTrue(all(r["z3"] == "sat" for r in old))
        self.assertTrue(all(r["z3"] == "unsat" for r in new))

    def test_eight_alterations_are_red_and_restored(self):
        rows = json.loads((self.root / "alterations.json").read_text())
        self.assertEqual(len(rows), 8)
        for row in rows:
            self.assertNotEqual(row["returncode"], 0)
            self.assertTrue(row["test_failed"])
            self.assertTrue(row["restored_identical"])


if __name__ == "__main__":
    unittest.main()
