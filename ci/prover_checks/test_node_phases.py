"""Exercises node-gate phase selection and failure propagation without building a node.
Runs the gate script against fake git and build tools in a temporary directory, and checks that
incomplete or incompatible partial-phase settings are rejected before any build, that the
partitioned phases plus follow-up cover the default checks, and that a failed ctest or
functional tier can never yield a green phase.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
COMMIT = "a" * 40


class NodePhases(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.work = Path(self.tmp.name)
        self.bin = self.work / "bin"
        self.bin.mkdir()
        self.trace = self.work / "trace"
        self.env = {k: v for k, v in os.environ.items()
                    if not k.startswith(("NODE_", "SPECIE_", "GATE_"))}
        self.env.update(PATH=str(self.bin) + os.pathsep + os.environ["PATH"],
                        TRACE=str(self.trace), REAL_PYTHON=sys.executable,
                        FAKE_HEAD=COMMIT, GATE_EXPECT_SHA=COMMIT)
        self.write("bin/git", '''#!/bin/sh
case "$*" in
  *rev-parse*) echo "$FAKE_HEAD" ;;
  *status*) [ "${FAKE_STATUS_FAIL:-0}" = 0 ] || exit 23
            printf '%s' "${FAKE_DIRTY:-}" ;;
  *) exit 99 ;;
esac
''')

    def write(self, name, data):
        path = self.work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data)
        path.chmod(0o755)

    def run_gate(self, **env):
        return subprocess.run(["bash", str(self.work / "ci/node-gate.sh")],
                              env=dict(self.env, **env), capture_output=True, text=True)

    def install_gate(self):
        (self.work / "ci").mkdir(exist_ok=True)
        shutil.copyfile(ROOT / "ci/node-gate.sh", self.work / "ci/node-gate.sh")

    def install_tools(self):
        self.install_gate()
        for name in ("word_width_tripwire", "thread_safety_live", "switch_tripwire",
                     "durable_write_ordering", "crash_seam_lint", "reorg_effect_matrix",
                     "surface_closure", "negative_controls", "assert_policy",
                     "namespace_collision", "vendor_integrity"):
            self.write(f"ci/{name}.sh", f'echo {name} >> "$TRACE"\n')
        for name in ("mine_verify", "recover_verify"):
            self.write(f"wallet/scripts/{name}.sh", f'echo {name} >> "$TRACE"\n')
        self.write("build/specied", '#!/bin/sh\necho specied >> "$TRACE"\n')
        for name in ("consensus_constants.h", "fold/fold_vk.gen.h"):
            self.write("node/src/consensus/" + name, "pin\n")
        self.write("bin/cmake", '#!/bin/sh\necho cmake >> "$TRACE"\n')
        self.write("bin/nm", "#!/bin/sh\nexit 0\n")
        self.write("bin/cargo", '#!/bin/sh\necho relayer-build >> "$TRACE"\n')
        self.write("bin/python3", '''#!/bin/sh
case "$1" in
  -|-c) exec "$REAL_PYTHON" "$@" ;;
  cmake/gen_consensus_constants.py) printf 'pin\n' > "$3" ;;
  cmake/gen_fold_vk.py) printf 'pin\n' > "$4" ;;
  node/test/functional/test_runner.py)
    echo functional >> "$TRACE"
    exit "${FAIL_FUNCTIONAL:-0}" ;;
  *) echo "$1" >> "$TRACE" ;;
esac
''')
        self.write("bin/ctest", '''#!/bin/sh
case "$*" in
  *--show-only*) exec "$REAL_PYTHON" -c 'import json; print(json.dumps({"tests":[{"name":"case-"+str(i)} for i in range(100)]}))' ;;
esac
echo ctest-run >> "$TRACE"
while [ "$#" -gt 0 ]; do
  if [ "$1" = --output-junit ]; then
    shift
    "$REAL_PYTHON" -c 'import sys,xml.etree.ElementTree as E; r=E.Element("testsuite"); [E.SubElement(r,"testcase",name="case-"+str(i)) for i in range(100)]; E.ElementTree(r).write(sys.argv[1])' "$1"
  fi
  shift
done
exit "${FAIL_CTEST:-0}"
''')

    def test_partial_modes_reject_incomplete_or_incompatible_configuration_before_build(self):
        self.install_gate()
        for overrides in (
            dict(NODE_GATE_PHASE="unknown"),
            dict(NODE_GATE_PHASE="ctest"),
            dict(NODE_GATE_PHASE="followup", NODE_CTEST_SHARD="0/4"),
            dict(NODE_GATE_PHASE="followup", NODE_GATE_TIER="fast"),
            dict(NODE_GATE_PHASE="followup", SPECIE_SANITIZE="1"),
            dict(NODE_GATE_PHASE="followup", SPECIE_BUILD_DIR="other"),
            dict(NODE_GATE_PHASE="followup", NODE_RECEIPT_EVIDENCE_DIR="receipt"),
            dict(NODE_GATE_PHASE="followup", NODE_CTEST_FOLLOWUP="1"),
            dict(NODE_GATE_PHASE="followup", GATE_EXPECT_SHA=""),
            dict(NODE_GATE_PHASE="followup", GATE_EXPECT_SHA="b" * 40),
            dict(NODE_GATE_PHASE="ctest", NODE_CTEST_SHARD="0/4", FAKE_DIRTY=" M source.cpp"),
            dict(NODE_GATE_PHASE="followup", FAKE_STATUS_FAIL="1"),
        ):
            with self.subTest(overrides=overrides):
                result = self.run_gate(**overrides)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertNotIn("before build and live proofs", result.stdout)

    @unittest.skipUnless(sys.platform == "linux", "node gate execution requires Linux")
    def test_partition_and_followup_cover_the_default_checks(self):
        self.install_tools()
        phases = {}
        for phase, extra in (("all", {}), ("ctest", {"NODE_CTEST_SHARD": "0/4"}),
                             ("followup", {})):
            with self.subTest(phase=phase):
                self.trace.unlink(missing_ok=True)
                result = self.run_gate(NODE_GATE_PHASE=phase, **extra)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                phases[phase] = set(self.trace.read_text().splitlines())
                if phase != "all":
                    self.assertNotIn("all tiers ran + passed", result.stdout)
        self.assertEqual(phases["all"], (phases["ctest"] | phases["followup"]) -
                         {"ci/merge_ctest_shards.py"})
        self.assertIn("ctest-run", phases["ctest"])
        self.assertNotIn("functional", phases["ctest"])
        self.assertNotIn("ctest-run", phases["followup"])
        self.assertTrue({"mine_verify", "recover_verify", "relayer-build", "functional",
                         "assert_policy", "vendor_integrity"} <= phases["followup"])

    @unittest.skipUnless(sys.platform == "linux", "node gate execution requires Linux")
    def test_failed_ctest_or_functional_tier_cannot_produce_a_green_phase(self):
        self.install_tools()
        for phase, overrides in (
            ("ctest", dict(NODE_CTEST_SHARD="0/4", FAIL_CTEST="17")),
            ("followup", dict(FAIL_FUNCTIONAL="17")),
            ("all", dict(FAIL_FUNCTIONAL="17")),
        ):
            with self.subTest(phase=phase):
                self.trace.unlink(missing_ok=True)
                result = self.run_gate(NODE_GATE_PHASE=phase, **overrides)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertNotIn("node_phase: PASS", result.stdout)
                if phase != "ctest":
                    self.assertIn("vendor_integrity", self.trace.read_text())


if __name__ == "__main__":
    unittest.main()
