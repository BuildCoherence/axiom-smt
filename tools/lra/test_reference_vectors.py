import importlib.util
from pathlib import Path
import tempfile
import unittest
from fractions import Fraction

SPEC = importlib.util.spec_from_file_location("lra_vectors", Path(__file__).with_name("reference_vectors.py"))
vectors = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(vectors)


class ReferenceTests(unittest.TestCase):
    def test_strict_elimination_and_unbounded_projection(self):
        bounds = [(0, "L", Fraction(0), True, 0), (0, "U", Fraction(0), False, 1)]
        self.assertEqual(vectors.eliminate(1, [], bounds), "unsat")
        self.assertEqual(vectors.eliminate(1, [], bounds[:1]), "sat")

    def test_slack_substitution_and_fraction_arithmetic(self):
        rows = [(Fraction(2), Fraction(-3))]
        bounds = [(0, "U", Fraction(1), False, 0), (1, "L", Fraction(0), False, 1), (2, "L", Fraction(3), False, 2)]
        self.assertEqual(vectors.eliminate(2, rows, bounds), "unsat")

    def test_fixture_counts_digest_duplicates_and_status(self):
        system = ("sparse-0000", "sparse", 1, [], [], "sat")
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as directory:
            path = Path(directory)/"fixture.tsv"
            vectors.write_fixture(path, [system], 1, "no", 0)
            self.assertEqual(vectors.read_fixture(path)[1][0], system)
            text = path.read_text()
            for changed in (text.replace("rows=1", "rows=2"), text + vectors.encode(system) + "\n", text.replace("\tsat", "\tunsat")):
                path.write_text(changed)
                with self.assertRaises(vectors.ToolError): vectors.read_fixture(path)

    def test_confirm_retains_only_three_way_agreement(self):
        from unittest.mock import patch
        system = ("sparse-0000", "sparse", 1, [], [], "sat")
        with patch.object(vectors, "solver_status", side_effect=["sat", "unsat"]):
            self.assertEqual(vectors.confirm([system], "a", "b"), ([], ["sparse-0000"]))
        with patch.object(vectors, "solver_status", side_effect=["sat", "sat"]):
            self.assertEqual(vectors.confirm([system], "a", "b"), ([system], []))

    def test_reference_failure_and_duplicate_tags_are_refused(self):
        from unittest.mock import patch
        import subprocess
        with patch.object(vectors.subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "unknown\n", "")):
            with self.assertRaises(vectors.ToolError): vectors.solver_status("solver", "")
        with self.assertRaises(vectors.ToolError):
            vectors.decode("sparse-0000\tsparse\t1\t-\t0,L,0,0,1;0,U,0,0,1\tsat")

    def test_seeded_corpus_has_anchored_ties_and_free_directions(self):
        systems = vectors.generate(20261013)
        self.assertEqual(len(systems), 2304)
        for system in systems:
            _identity, family, n, rows, bounds, _status = system
            if family == "degenerate":
                self.assertEqual(bounds[0][:3], (0, "L", Fraction(1)))
            if family == "unbounded":
                self.assertTrue(all(row[-1] == 0 for row in rows))
                self.assertTrue(all(v >= n for v, *_ in bounds))
        fixture = Path(__file__).parents[2]/"crates/axiom-smt/tests/fixtures/lra/reference-vectors.tsv"
        header, confirmed = vectors.read_fixture(fixture)
        self.assertEqual(header["confirmed"], "three-way")
        self.assertEqual(confirmed, systems)

    def test_distinct_ids_cannot_repeat_a_system(self):
        system = ("sparse-0000", "sparse", 1, [], [], "sat")
        repeated = ("sparse-0001", "sparse", 1, [], [], "sat")
        with tempfile.TemporaryDirectory(dir=Path(__file__).parent) as directory:
            path = Path(directory)/"duplicate.tsv"
            vectors.write_fixture(path, [system, repeated], 1, "no", 0)
            with self.assertRaisesRegex(vectors.ToolError, "duplicate system"):
                vectors.read_fixture(path)


if __name__ == "__main__": unittest.main()
