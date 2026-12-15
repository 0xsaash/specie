"""Tests for merge_ctest_shards.py, which merges sharded node CTest results into one JUnit report.

Each case builds two shard plans and JUnit reports in a temporary directory, runs the merge script,
and checks the exit status. The merge must fail on a missing report or partition, a duplicated
partition, a changed commit, tier, test list or order, a wrong or forged test slice, swapped shards,
duplicated or dropped tests, failures, errors and unexpected skips, and, in release mode, a skipped
optional receipt test. A complete, correct partition must merge in selected-test order.
"""
import copy
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET

SCRIPT = Path(__file__).resolve().parents[1] / "merge_ctest_shards.py"
spec = importlib.util.spec_from_file_location("ctest_shards", SCRIPT)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class CTestShards(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.commit = "a" * 40
        self.all_tests = ["a", "excluded", "b", "c", "d"]
        self.selected = ["a", "b", "c", "d"]
        self.plans = []
        for shard in range(2):
            directory = self.root / str(shard)
            directory.mkdir()
            self.plans.append(dict(
                schema=1, commit=self.commit, tier="standard", gate_tier="full",
                shard=shard, parts=2, all_tests=self.all_tests,
                selected_tests=self.selected,
                tests=module.partition(self.all_tests, self.selected, shard, 2)))
        self.write_plans()
        for shard, plan in enumerate(self.plans):
            self.write_junit(shard, plan["tests"])

    def write_plans(self):
        for shard, plan in enumerate(self.plans):
            (self.root / str(shard) / "ctest-shard.json").write_text(json.dumps(plan))

    def write_junit(self, shard, names, status=None):
        suite = ET.Element("testsuite")
        for name in names:
            case = ET.SubElement(suite, "testcase", name=name, time="1")
            if status:
                ET.SubElement(case, status)
        ET.ElementTree(suite).write(self.root / str(shard) / "ctest-results.xml")

    def run_merge(self, expected=0, manifests=None, extra=()):
        if manifests is None:
            manifests = [self.root / str(k) / "ctest-shard.json" for k in range(2)]
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "--commit", self.commit, "--parts", "2",
             "--tier", "standard", "--out", str(self.root / "merged.xml"), *extra,
             "--manifests", *map(str, manifests)], capture_output=True, text=True)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def test_complete_partition_coverage(self):
        self.assertEqual(self.plans[0]["tests"], ["a", "c"])
        self.assertEqual(self.plans[1]["tests"], ["b", "d"])
        self.run_merge()
        cases = ET.parse(self.root / "merged.xml").getroot().findall("testcase")
        self.assertEqual([c.get("name") for c in cases], self.selected)

    def test_missing_report_or_partition_fails(self):
        self.run_merge(1, manifests=[self.root / "0" / "ctest-shard.json"])
        (self.root / "1" / "ctest-results.xml").unlink()
        self.run_merge(1)

    def test_duplicate_partition_fails(self):
        self.plans[1] = copy.deepcopy(self.plans[0])
        self.write_plans()
        self.run_merge(1)

    def test_changed_commit_selection_or_order_fails(self):
        original = copy.deepcopy(self.plans)
        for key, value in (("commit", "b" * 40), ("tier", "full"),
                           ("gate_tier", "fast"),
                           ("all_tests", list(reversed(self.all_tests))),
                           ("selected_tests", list(reversed(self.selected)))):
            with self.subTest(key=key):
                self.plans = copy.deepcopy(original)
                self.plans[1][key] = value
                self.write_plans()
                self.run_merge(1)

    def test_same_count_wrong_test_fails(self):
        self.write_junit(1, ["b", "unrelated"])
        self.run_merge(1)

    def test_duplicate_or_dropped_test_fails(self):
        self.write_junit(0, ["a", "a"])
        self.run_merge(1)
        self.write_junit(0, ["a"])
        self.run_merge(1)

    def test_swapped_shards_fail_even_with_complete_union(self):
        self.write_junit(0, self.plans[1]["tests"])
        self.write_junit(1, self.plans[0]["tests"])
        self.run_merge(1)

    def test_forged_slice_fails(self):
        self.plans[1]["tests"] = ["unrelated"]
        self.write_plans()
        self.write_junit(1, ["unrelated"])
        self.run_merge(1)

    def test_failures_errors_and_unexpected_skips_fail(self):
        for status in ("failure", "error", "skipped"):
            with self.subTest(status=status):
                self.write_junit(1, self.plans[1]["tests"], status)
                self.run_merge(1)

    def test_receipt_skip_is_rejected_in_every_mode(self):
        for plan in self.plans:
            for key in ("all_tests", "selected_tests", "tests"):
                plan[key] = ["fold_history_receipt_kat_test" if n == "d" else n
                             for n in plan[key]]
        self.write_plans()
        self.write_junit(1, self.plans[1]["tests"])
        path = self.root / "1" / "ctest-results.xml"
        tree = ET.parse(path)
        for case in tree.getroot().findall("testcase"):
            if case.get("name") == "fold_history_receipt_kat_test":
                ET.SubElement(case, "skipped")
        tree.write(path)
        self.run_merge(1)
        self.run_merge(1, extra=("--release",))


if __name__ == "__main__":
    unittest.main()
