"""Scrambler validation and scrambling with a stand-in scrambler; none of these files is sweep evidence."""

import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import division_gate as gate  # noqa: E402
import division_scramble as scramble  # noqa: E402
import division_sweep as sweep  # noqa: E402

UF = "non-incremental/QF_UF/f"
STAND_IN = 'grep -q refuse && { echo partial; exit 3; }\nprintf "%s %s %s %s\\n" "$@"\n'


def row(name, selected, logic="QF_UF"):
    return {"id": f"non-incremental/{logic}/f/{name}", "logic": logic, "status": "sat", "profile": "fits",
            "selected": selected}


class ScrambleTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.scrambler = self.root / "scrambler"
        self.scrambler.write_text(f"#!/bin/sh\n{STAND_IN}")
        self.scrambler.chmod(0o755)
        self.originals = self.root / "orig"
        for name, body in (("a.smt2", b"(check-sat)\n"), ("b.smt2", b"(assert true)\n"), ("c.smt2", b"refuse\n")):
            (self.originals / UF).mkdir(parents=True, exist_ok=True)
            (self.originals / UF / name).write_bytes(body)
        self.scrambled = {seed: self.root / f"s{seed}" for seed in gate.SEEDS}
        for seed, base in self.scrambled.items():
            (base / UF).mkdir(parents=True)
            (base / UF / "a.smt2").write_bytes(f"-term_annot pattern -seed {seed}\n".encode())

    def validation(self, name="validation.json"):
        return scramble.validate(self.scrambler, self.originals, self.scrambled, self.root / name)

    def test_the_scrambler_runs_with_the_official_arguments_and_stack(self):
        self.scrambler.write_text('#!/bin/sh\nprintf "%s|" "$@"; ulimit -s; cat\n')
        produced, reason = scramble.scramble(self.scrambler, self.originals / UF / "b.smt2", 7)
        self.assertIsNone(reason)
        self.assertEqual(produced, b"-term_annot|pattern|-seed|7|1048576\n(assert true)\n")
        self.assertEqual(scramble.scramble(self.scrambler, self.originals / UF / "missing.smt2", 7),
                         (None, "original missing"))

    def test_validation_reproduces_every_retained_file_and_names_a_mismatch(self):
        clean = self.validation()
        self.assertEqual((clean["files"], clean["reproduced"], clean["mismatches"]), (3, 3, []))
        scramble.clean_validation(self.root / "validation.json", self.scrambler)
        self.scrambled[gate.SEEDS[1]].joinpath(UF, "a.smt2").write_bytes(b"other bytes\n")
        broken = self.validation("broken.json")
        self.assertEqual(broken["reproduced"], 2)
        self.assertEqual([(row["seed"], row["file"], row["problem"]) for row in broken["mismatches"]],
                         [(gate.SEEDS[1], f"{UF}/a.smt2", "bytes differ")])
        with self.assertRaisesRegex(ValueError, "did not reproduce"):
            scramble.clean_validation(self.root / "broken.json", self.scrambler)
        self.scrambler.write_text(f"#!/bin/sh\n{STAND_IN}\n")
        with self.assertRaisesRegex(ValueError, "another scrambler"):
            scramble.clean_validation(self.root / "validation.json", self.scrambler)

    def test_incremental_preparation_uses_official_mode_and_success_prefix(self):
        self.scrambler.write_text('#!/bin/sh\nprintf "%s|" "$@"; cat\n')
        produced, reason = scramble.scramble(self.scrambler, self.originals / UF / "b.smt2", 7, incremental=True)
        self.assertIsNone(reason)
        self.assertEqual(produced, b'(set-option :print-success true)\n'
                         b'-term_annot|pattern|-seed|7|-incremental|true|(assert true)\n')

    def scramble_rows(self, name="run.json"):
        rows = [row("a.smt2", True), row("b.smt2", False), row("c.smt2", False), row("d.smt2", False, "QF_AX")]
        with mock.patch.object(gate, "inventory_population", return_value=rows):
            return scramble.scramble_rows(self.scrambler, self.originals, self.scrambled, self.root / "inventory",
                                          self.root / "validation.json", self.root / name)

    def test_scrambling_writes_absent_inputs_and_keeps_a_refusal_as_a_row(self):
        self.validation()
        receipt = self.scramble_rows()
        self.assertEqual(receipt["counts"], {"validated": 3, "scrambled": 3, "refused": 3, "differs": 0})
        for seed, base in self.scrambled.items():
            self.assertEqual((base / UF / "b.smt2").read_bytes(), f"-term_annot pattern -seed {seed}\n".encode())
            self.assertFalse((base / UF / "c.smt2").exists())
        self.assertEqual({(r["id"][-6:], r["reason"]) for r in receipt["rows"] if r["state"] == "refused"},
                         {("c.smt2", "exit 3")})
        self.assertEqual(sorted(path.name for path in self.root.rglob("*.partial")), [])
        again = self.scramble_rows("again.json")
        self.assertEqual(again["counts"], receipt["counts"])
        self.scrambled[gate.SEEDS[0]].joinpath(UF, "b.smt2").write_bytes(b"tampered\n")
        self.assertEqual(self.scramble_rows("tampered.json")["counts"]["differs"], 1)

    def test_the_sweep_pins_the_scrambler_and_runs_every_row_at_every_seed(self):
        self.validation()
        self.scramble_rows()
        pin = sweep.scrambler_pin(self.scrambler, self.root / "validation.json", self.root / "run.json")
        self.assertEqual((pin["sha256"], pin["validation"]["reproduced"], pin["run"]["counts"]["refused"]),
                         (scramble.selection.digest(self.scrambler), 3, 3))
        rows = [row("a.smt2", True), row("b.smt2", False)]
        entries = sweep.schedule_for(rows, self.originals, self.scrambled, every_row=True)
        self.assertEqual([(e["id"][-6:], e["seed"]) for e in entries],
                         [(name, seed) for name in ("a.smt2", "b.smt2") for seed in (sweep.ORIGINAL, *gate.SEEDS)])
        self.assertTrue(all(entry["input_sha256"] for entry in entries))
        tampered = json.loads((self.root / "run.json").read_bytes())
        tampered["counts"]["differs"] = 1
        (self.root / "tampered-run.json").write_text(json.dumps(tampered))
        with self.assertRaisesRegex(ValueError, "differing bytes"):
            sweep.scrambler_pin(self.scrambler, self.root / "validation.json", self.root / "tampered-run.json")
        (self.root / "second.json").write_bytes((self.root / "validation.json").read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "another scrambler or validation"):
            sweep.scrambler_pin(self.scrambler, self.root / "second.json", self.root / "run.json")
        self.scrambled[gate.SEEDS[2]].joinpath(UF, "a.smt2").write_bytes(b"other bytes\n")
        self.validation("broken.json")
        forged = json.loads((self.root / "run.json").read_bytes())
        forged["validation_sha256"] = scramble.selection.digest(self.root / "broken.json")
        (self.root / "forged-run.json").write_text(json.dumps(forged))
        with self.assertRaisesRegex(ValueError, "did not reproduce"):
            sweep.scrambler_pin(self.scrambler, self.root / "broken.json", self.root / "forged-run.json")

    def test_a_sweep_frozen_with_a_scrambler_pin_schedules_every_row_and_records_the_pin(self):
        self.validation()
        self.scramble_rows()
        pin = sweep.scrambler_pin(self.scrambler, self.root / "validation.json", self.root / "run.json")
        inventory = self.root / "inventory"
        inventory.mkdir()
        (inventory / "summary.json").write_text("{}")
        binaries = {"default": self.scrambler, "certify": self.scrambler}
        rows = [row("a.smt2", True), row("b.smt2", False)]
        with mock.patch.object(gate, "inventory_population", return_value=rows):
            plain = sweep.freeze(inventory, self.originals, self.scrambled, binaries, self.root / "plain", {"p": "0.01"})
            pinned = sweep.freeze(inventory, self.originals, self.scrambled, binaries, self.root / "pinned",
                                  {"p": "0.01"}, pin)
        self.assertIsNone(plain["scrambler"])
        self.assertEqual(len(plain["schedule"]), 5)
        self.assertEqual(pinned["scrambler"], pin)
        self.assertEqual(len(pinned["schedule"]), 8)


if __name__ == "__main__":
    unittest.main()
