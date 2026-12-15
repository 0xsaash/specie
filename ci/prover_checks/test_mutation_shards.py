"""Check that each fold mutation shard runs the control and its share of the matrix."""

import sys
import unittest
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import mutants_fold_release
import mutants_fold_step
from mutants_lib import finalize, select_rows


class ShardSelection(unittest.TestCase):
    def test_control_repeats_and_each_other_row_runs_once(self):
        for runner in (mutants_fold_step, mutants_fold_release):
            with self.subTest(runner=runner.__name__):
                names = [row[0] for row in runner.MUTANTS]
                controls = [name for name in names if name.startswith("CONTROL")]
                self.assertEqual(len(controls), 1)
                counts = Counter()
                for shard in ("1/2", "2/2"):
                    selected = select_rows(runner.MUTANTS, [runner.__name__, "--shard", shard])
                    shard_names = [row[0] for row in selected]
                    self.assertIn(controls[0], shard_names)
                    counts.update(shard_names)
                self.assertEqual(counts, Counter(names + controls))

    def test_control_verdict_when_control_is_fourth(self):
        names = ["guard A", "guard B", "guard C", "CONTROL guard"]
        cases = [
            ("KILLED", "KILLED", 0, False),
            ("GUARD-ERR", "KILLED", 1, False),
            ("KILLED", "SURVIVED", 1, True),
        ]
        for first, control, status, control_failed in cases:
            with self.subTest(first=first, control=control):
                verdicts = [first, "KILLED", "KILLED", control]
                rows = [dict(name=n, verdict=v, expected="KILLED") for n, v in zip(names, verdicts)]
                files = {}
                dest = SimpleNamespace(path="test", write=files.__setitem__)
                with patch("mutants_lib.git_head", return_value="test"), \
                     patch("mutants_lib.evidence_hash", return_value="test"), redirect_stdout(StringIO()):
                    self.assertEqual(finalize("block_tx24", rows, dest, "test", names), status)
                problems = json.loads(files["matrix.json"])["problems"]
                self.assertEqual(any("CONTROL did not KILL" in p for p in problems), control_failed)
                self.assertEqual(any("GUARD-ERR" in p for p in problems), first == "GUARD-ERR")
