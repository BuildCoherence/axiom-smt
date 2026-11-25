import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import native_sidecar as sidecar


TEST_TARGET = Path(__file__).resolve().parents[2] / "target"
TEST_TARGET.mkdir(parents=True, exist_ok=True)


class FrozenRunnerPinTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="frozen-runner-pins-", dir=TEST_TARGET)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.retained = self.root / "retained/axiom-smt/tools/bench"
        self.observer = self.root / "observers/alternate/axiom-smt/tools/bench"
        self.retained.mkdir(parents=True)
        self.observer.mkdir(parents=True)
        pins = []
        for name in ("run.py", "exec_solver.py"):
            payload = (sidecar.HERE / name).read_bytes()
            path = self.retained / name
            path.write_bytes(payload)
            (self.observer / name).write_bytes(payload)
            pins.append({"path": str(path), "bytes": len(payload), "sha256": sidecar.sha(payload)})
        self.selection = {"implementation": {"runner_files": pins}}
        self.enterContext(mock.patch.object(sidecar, "HERE", self.observer))

    def test_retained_pins_validate_from_another_worktree(self):
        for path in self.observer.iterdir():
            path.write_bytes(b"observer source differs")
        original = copy.deepcopy(self.selection)
        sidecar.frozen_runner_pins(self.selection)
        self.assertEqual(self.selection, original)

    def test_real_frozen_selection_validates_from_another_worktree(self):
        selection_path = Path(sidecar.__file__).resolve().parent / "checkpoint/selection.json"
        original = selection_path.read_bytes()
        sidecar.frozen_runner_pins(json.loads(original))
        self.assertEqual(selection_path.read_bytes(), original)

    def test_changed_retained_content_rejected_despite_matching_observer(self):
        for pin in self.selection["implementation"]["runner_files"]:
            path = Path(pin["path"])
            original = path.read_bytes()
            with self.subTest(path=path):
                path.write_bytes(bytes([original[0] ^ 1]) + original[1:])
                with self.assertRaisesRegex(ValueError, "frozen runner file changed"):
                    sidecar.frozen_runner_pins(self.selection)
                path.write_bytes(original)

    def test_size_and_hash_pins_rejected(self):
        for field, value in (("bytes", 1), ("sha256", "0" * 64)):
            selection = copy.deepcopy(self.selection)
            selection["implementation"]["runner_files"][0][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "frozen runner file changed"):
                sidecar.frozen_runner_pins(selection)

    def test_missing_retained_file_does_not_fall_back_to_observer(self):
        Path(self.selection["implementation"]["runner_files"][0]["path"]).unlink()
        with self.assertRaises(OSError):
            sidecar.frozen_runner_pins(self.selection)

    def test_symlinked_retained_file_rejected(self):
        path = Path(self.selection["implementation"]["runner_files"][0]["path"])
        payload = path.read_bytes()
        target = self.root / "runner-copy.py"
        target.write_bytes(payload)
        path.unlink()
        path.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "frozen runner file changed"):
            sidecar.frozen_runner_pins(self.selection)

    def test_runner_inventory_rejected(self):
        pins = self.selection["implementation"]["runner_files"]
        alternatives = ([pins[0]], [pins[0], pins[0]],
                        [{**pins[0], "path": str(self.retained / "wrong.py")}, pins[1]],
                        [{**pins[0], "path": "run.py"}, pins[1]],
                        [{**pins[0], "path": str(self.observer / "run.py")}, pins[1]],
                        [{**pins[0], "path": str(self.retained) + "/../bench/run.py"}, pins[1]])
        for files in alternatives:
            with self.subTest(files=files), self.assertRaisesRegex(ValueError, "frozen runner file inventory differs"):
                sidecar.frozen_runner_pins({"implementation": {"runner_files": files}})
