#!/usr/bin/env python3
"""Black-box control for release.sh's orchestration without starting a proof bake.

Builds a throwaway git repo with stub matrix, record and node-evidence scripts, then runs
release.sh through the auto, sharded, failed-gate and supplied-evidence cases. It checks the
order of calls and exit codes, that an existing tag is never overwritten or re-run, and that
node evidence is attached only when it is the sole missing item.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import textwrap
import unittest

SOURCE = Path(__file__).resolve().with_name("release.sh")


def write(path, body):
    """Write a dedented script body to path."""
    path.write_text(textwrap.dedent(body))


def main():
    """Run every orchestration case against stubbed release steps; raise on any mismatch."""
    with tempfile.TemporaryDirectory(prefix="specie-release-flow-") as tmp:
        root = Path(tmp)
        (root / "ci").mkdir()
        (root / "ci" / "release.sh").write_bytes(SOURCE.read_bytes())
        write(root / "ci" / "gate_selftests.sh", '''
            [ "$1" = --before-record ] || exit 2
            echo selftests >> calls
            [ -z "${STUB_FAIL_SELFTESTS:-}" ]
        ''')
        write(root / "ci" / "mutants_shards.sh", "echo matrices >> calls\n")
        write(root / "ci" / "release_record.py", '''
            import json, os, pathlib, sys
            root = pathlib.Path(__file__).resolve().parent.parent
            mode = sys.argv[1]
            if mode == 'validate':
                with (root / 'calls').open('a') as f: f.write('validate\\n')
                sys.exit(0)
            tag = sys.argv[sys.argv.index('--tag') + 1]
            out = root / 'release-evidence' / tag
            out.mkdir(parents=True, exist_ok=True)
            with (root / 'calls').open('a') as f: f.write(mode + '\\n')
            if mode == 'assemble':
                (out / 'receipt-capture').mkdir()
                (out / 'receipt-capture' / 'receipt-run.json').write_text('{}')
                if os.getenv('GATE_SHARD_BASE'):
                    (out / 'gate-shards').mkdir()
                    (out / 'gate-shards' / 'node-evidence.json').write_text('{}')
                failed = ['gate_full'] if os.getenv('STUB_FAIL_GATE') else []
                missing = [] if '--node-evidence' in sys.argv else ['node_evidence']
                (out / 'RELEASE-RECORD.json').write_text(json.dumps({'failed': failed, 'missing': missing}))
                sys.exit(1 if failed or missing else 0)
            if mode == 'attach':
                assert (out / 'node-evidence.json').is_file()
                (out / 'RELEASE-RECORD.json').write_text(json.dumps({'failed': [], 'missing': [], 'verdict': 'COMPLETE'}))
                sys.exit(0)
            sys.exit(2)
        ''')
        write(root / "ci" / "node_evidence.py", '''
            import os, pathlib, sys
            assert pathlib.Path(sys.argv[sys.argv.index('--receipt-from') + 1]).is_file()
            pathlib.Path(os.environ['NODE_EVIDENCE_OUT']).write_text('{}')
            with open('calls', 'a') as f: f.write('node-evidence\\n')
        ''')
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "."], cwd=root, check=True)
        subprocess.run(["git", "-c", "user.name=Flow Test", "-c", "user.email=flow@example.invalid",
                        "commit", "-qm", "fixture"], cwd=root, check=True)
        a, b = root / "a", root / "b"
        a.mkdir(); b.mkdir()
        cases = [
            ("auto", [], {}, ["selftests", "matrices", "assemble", "node-evidence", "attach", "validate"], 0),
            ("sharded", [], {"GATE_SHARD_BASE": "runner:/checkout"}, ["selftests", "matrices", "assemble", "attach", "validate"], 0),
            ("gate-failed", [], {"STUB_FAIL_GATE": "1"}, ["selftests", "matrices", "assemble"], 1),
            ("selftests-failed", [], {"STUB_FAIL_SELFTESTS": "1"}, ["selftests"], 1),
            ("supplied", ["--node-evidence", "supplied.json"], {}, ["selftests", "matrices", "assemble", "validate"], 0),
        ]
        for tag, extra, extra_env, expected, expected_rc in cases:
            (root / "calls").unlink(missing_ok=True)
            run = subprocess.run(["bash", "ci/release.sh", tag, str(a), str(b), *extra], cwd=root,
                                 env={**os.environ, "GATE_SHARD_BASE": "", **extra_env}, capture_output=True, text=True)
            if run.returncode != expected_rc:
                raise AssertionError((tag, run.stdout, run.stderr))
            actual = (root / "calls").read_text().splitlines()
            if actual != expected:
                raise AssertionError((tag, actual, expected))
            assert (root / "release-evidence" / tag / "RELEASE-RECORD.json").is_file() == ("assemble" in expected)
        assert not (root / "releases").exists(), "release flow recreated the retired directory"
        record = root / "release-evidence" / "auto" / "RELEASE-RECORD.json"
        before = record.read_bytes()
        (root / "calls").unlink()
        repeat = subprocess.run(["bash", "ci/release.sh", "auto", str(a), str(b)], cwd=root,
                                capture_output=True, text=True)
        assert repeat.returncode != 0 and "already exists" in repeat.stderr
        assert not (root / "calls").exists(), "an existing tag started release work"
        assert record.read_bytes() == before, "an existing tag changed its record"
    print("release orchestration selftest: GREEN (local evidence path, no overwrite, guarded attachment)")


class ReleaseFlow(unittest.TestCase):
    def test_release_orchestration(self):
        main()


if __name__ == "__main__":
    unittest.main()
