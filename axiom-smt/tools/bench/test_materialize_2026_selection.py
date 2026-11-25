import gzip
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import materialize_2026_selection as selection


def row(name, status="unknown", track="SingleQuery", solver="one", answer="sat"):
    file = {"incremental": False, "logic": "QF_UF", "family": ["fixture"], "name": name + ".smt2"}
    return {"track": track, "solver": solver, "file": file, "result": answer}, {"file": file, "status": status, "asserts": 1}


class SelectionTests(unittest.TestCase):
    def test_pinned_fixture_provenance(self):
        self.assertEqual(selection.digest(selection.DIVISIONS), selection.DIVISIONS_SHA256)
        self.assertEqual(selection.digest(selection.PAGES), selection.PAGES_SHA256)
        self.assertEqual(len(json.loads(selection.PAGES.read_text())), 74)
        self.assertEqual(len(set(selection.SEEDS)), 3)
        self.assertEqual(selection.SEEDS[0], 22731074)

    def test_missing_duplicate_and_changed_selection_record(self):
        result, metadata = row("a")
        key = selection.identity(result["file"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "metadata.json.gz"
            path.write_bytes(gzip.compress(json.dumps({"incremental": [], "non_incremental": []}).encode(), mtime=0))
            with self.assertRaisesRegex(ValueError, "missing from official metadata"):
                selection.selected_metadata(path, {"SingleQuery": {key}})
            path.write_bytes(gzip.compress(json.dumps({"incremental": [], "non_incremental": [metadata, metadata]}).encode(), mtime=0))
            with self.assertRaisesRegex(ValueError, "duplicate or wrong metadata"):
                selection.selected_metadata(path, {"SingleQuery": {key}})
            official = Path(directory) / "results-sq-2026.json.gz"
            official.write_bytes(gzip.compress(json.dumps({"results": [result, result]}).encode(), mtime=0))
            with self.assertRaisesRegex(ValueError, "duplicate selection result"):
                selection.selected_results({"results-sq-2026.json.gz": official}, {"SingleQuery": {"QF_UF": "QF_Equality"}})
            original = selection.SOURCE_SHA256["results-sq-2026.json.gz"]
            with self.assertRaisesRegex(ValueError, "changed official source"):
                selection.source_path(Path(directory), "results-sq-2026.json.gz")
            self.assertEqual(selection.SOURCE_SHA256["results-sq-2026.json.gz"], original)

    def test_unknown_status_dispute_retains_selection(self):
        a, _ = row("a", status="unknown")
        b, _ = row("b", status="sat")
        c, _ = row("c", status="unknown")
        ka, kb, kc = [selection.identity(r["file"]) for r in (a, b, c)]
        metadata = {ka: {"status": "unknown"}, kb: {"status": "sat"}, kc: {"status": "unknown"}}
        results = [("sound-a", ka, "sat"), ("sound-b", ka, "unsat"),
                   ("bad", kb, "unsat"), ("bad", kc, "sat"), ("sound-a", kc, "unsat")]
        disputed, excluded = selection.score_flags(results, metadata)
        self.assertEqual(disputed, {ka})
        self.assertEqual(excluded, ["bad"])
        groups = {f"Division{i}": [] for i in range(19)}
        selected = {ka}
        groups["Division0"].append("QF_UF")
        for index in range(1, 88):
            logic = f"Logic{index}"
            groups[f"Division{index % 19}"].append(logic)
            item = f"non-incremental/{logic}/fixture/a.smt2"
            selected.add(item)
            metadata[item] = {"status": "unknown", "asserts": 1}
        pages = {selection.page_key("SingleQuery", division): {"count": len(logics) - (division == "Division0")}
                 for division, logics in groups.items()}
        records, counts = selection.reconcile(
            {"SingleQuery": selected}, metadata,
            [("sound-a", ka, "sat"), ("sound-b", ka, "unsat")],
            {"SingleQuery": groups}, pages)
        self.assertIn(ka, records)
        self.assertFalse(records[ka]["tracks"]["SingleQuery"]["scored"])
        self.assertEqual(counts["sq_unknown_disagreements"], 1)

    def test_safe_identity_and_path_split(self):
        result, _ = row("a")
        key = selection.identity(result["file"])
        self.assertEqual(key, "non-incremental/QF_UF/fixture/a.smt2")
        self.assertEqual(selection.split_for(key), selection.split_for(key))
        for bad in ("..", "a/b", "", "a\\b"):
            result["file"]["name"] = bad
            with self.assertRaises(ValueError):
                selection.identity(result["file"])

    def test_missing_and_duplicate_archive_member(self):
        result, _ = row("a")
        key = selection.identity(result["file"])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def archive_with(member_names):
                raw = io.BytesIO()
                with tarfile.open(fileobj=raw, mode="w") as archive:
                    for name in member_names:
                        payload = b"(set-logic QF_UF)\n(check-sat)\n"
                        info = tarfile.TarInfo(name)
                        info.size = len(payload)
                        archive.addfile(info, io.BytesIO(payload))
                compressed = subprocess.run(["zstd", "-q", "-c"], input=raw.getvalue(),
                                            capture_output=True, check=True).stdout
                path = root / "fixture.tar.zst"
                path.write_bytes(compressed)
                return path

            with self.assertRaisesRegex(ValueError, "members missing"):
                selection.extract_archive(archive_with([]), {key: None}, root)
            with self.assertRaisesRegex(ValueError, "duplicate selected archive member"):
                selection.extract_archive(archive_with([key, key]), {key: None}, root)

    def test_published_count_change_is_rejected(self):
        groups = {f"Division{i}": [] for i in range(19)}
        keys = set()
        for index in range(88):
            logic = f"Logic{index}"
            groups[f"Division{index % 19}"].append(logic)
            keys.add(f"non-incremental/{logic}/fixture/a.smt2")
        pages = {selection.page_key("SingleQuery", division): {"count": len(logics)}
                 for division, logics in groups.items()}
        pages[selection.page_key("SingleQuery", "Division0")]["count"] += 1
        metadata = {key: {"status": "unknown", "asserts": 1} for key in keys}
        with self.assertRaisesRegex(ValueError, "published selection counts differ"):
            selection.reconcile({"SingleQuery": keys}, metadata, [], {"SingleQuery": groups}, pages)


if __name__ == "__main__":
    unittest.main()
