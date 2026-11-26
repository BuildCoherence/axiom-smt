from pathlib import Path
import tempfile
import unittest

import measure


class ResourceMeasurementTests(unittest.TestCase):
    def test_cgroup_peak_uses_the_current_nonroot_group(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            proc = root / "proc"
            proc.write_text("0::/job/subgroup\n")
            path = root / "cgroup/job/subgroup/memory.peak"
            path.parent.mkdir(parents=True)
            path.write_text("73400320\n")
            found = measure.cgroup_peak(proc, root / "cgroup")
            self.assertEqual(found, path)
            self.assertEqual(measure.peak(found), 73400320)
            path.unlink()
            with self.assertRaises(ValueError):
                measure.cgroup_peak(proc, root / "cgroup")

    def test_ram_parsing_and_invalid_peak(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "memory"
            path.write_text("MemTotal: 8000000 kB\n")
            self.assertEqual(measure.memory_total(path), 8192000000)
            path.write_text("-1\n")
            with self.assertRaises(ValueError):
                measure.peak(path)

    def test_disjoint_peaks_have_a_conservative_combined_bound(self):
        record = {"workload_tree_peak_bytes": 70, "runner_ram_bytes": 100}
        self.assertEqual(measure.combined(record, 20)["job_peak_upper_bound_bytes"], 90)
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary) / "resources.json"
            self.assertTrue(measure.save(record, output))
            self.assertFalse(measure.save(measure.combined(record, 40), output))
        measure.combined(record, None)
        self.assertEqual(record["coverage"], "workload-only")
        self.assertIsNone(record["job_peak_upper_bound_bytes"])
