"""Exercises the proof-batch runner in ci/prover-gate.sh without building or proving.
Checks that a batch with zero tests, a nonzero exit hidden behind a success summary, or a
compiler failure cannot pass, and that output is retained untruncated. Also covers the
consensus-header export step, distributed preflight (a failed or empty preflight starts no
shards), release fixture proof-profile checks, and verifier source scoping.
"""
import importlib.util
import io
import json
import os
import re
import shlex
from pathlib import Path
from contextlib import redirect_stdout
from unittest import mock
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]
SOURCE = (ROOT / 'ci/prover-gate.sh').read_text()
START = SOURCE.index('proof_selected() {')
PAR_START = SOURCE.index('par_tests() {')
RUNNER = SOURCE[START:SOURCE.index('\n}\n', PAR_START) + 3]


class ProverRunner(unittest.TestCase):
    def run_batch(self, bodies, build_fails=False):
        with tempfile.TemporaryDirectory(prefix='specie-proof-runner-') as td:
            tmp = Path(td)
            executables = []
            for name, body in bodies.items():
                exe = tmp / (name + '-abcdef01')
                exe.write_text('#!/usr/bin/env bash\n' + body + '\n')
                exe.chmod(0o755)
                executables.append(str(exe))
            cargo = tmp / 'cargo'
            artifacts = [json.dumps({'reason': 'compiler-artifact', 'executable': exe,
                                    'profile': {'test': True}}) for exe in executables]
            cargo.write_text('#!/usr/bin/env python3\nimport sys\n' +
                             ("print('compiler diagnostic', file=sys.stderr)\nsys.exit(7)\n" if build_fails
                              else 'print(' + repr('\n'.join(artifacts)) + ')\n'))
            cargo.chmod(0o755)
            logs = tmp / 'logs'
            logs.mkdir()
            env = dict(os.environ, PATH=str(tmp) + os.pathsep + os.environ['PATH'],
                       GATE_LOG_DIR=str(logs), GATE_FOLD_PAR='2', SPECIE_FOLD_CACHE_DIR='test-cache',
                       SHARD='fold', SHARD_LABEL='fold', PART='1', PARTS='1')
            args = [x for name in bodies for x in ('--test', name)]
            result = subprocess.run(['bash', '-c', 'set -euo pipefail\nROOT=$1\nshift\n' + RUNNER +
                                     '\npar_tests "$PWD" "$@"\n', '_', str(ROOT), *args],
                                    cwd=tmp, env=env, capture_output=True, text=True)
            captured = {f.name: f.read_text() for f in logs.rglob('*') if f.is_file()}
            return result, captured

    def test_success_retains_output_and_disables_cache_only_for_fork_mutation(self):
        body = '''[[ " $* " == *" --show-output "* ]] || exit 9
printf 'cache=%s\\n' "${SPECIE_FOLD_CACHE_DIR:-unset}"
echo 'phase diagnostic'
echo 'test result: ok. 1 passed; 0 failed; 0 ignored;' '''
        result, logs = self.run_batch({'ordinary': body, 'fork_activation_fold_negatives': body})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('phase diagnostic', logs['ordinary.log'])
        self.assertIn('cache=test-cache', logs['ordinary.log'])
        self.assertIn('cache=unset', logs['fork_activation_fold_negatives.log'])
        self.assertIn('wall=', result.stdout)

    def test_zero_tests_cannot_pass(self):
        result, logs = self.run_batch({'empty': "echo 'test result: ok. 0 passed; 0 failed; 1 ignored;'"})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('FAILED', result.stdout)
        self.assertIn('empty.log', logs)

    def test_nonzero_exit_cannot_hide_behind_success_summary(self):
        result, logs = self.run_batch({'failed': "echo 'test result: ok. 1 passed;'; exit 3"})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('FAILED', result.stdout)
        self.assertIn('failed.log', logs)

    def test_compiler_failure_retains_diagnostic(self):
        result, logs = self.run_batch({'not_run': 'exit 0'}, build_fails=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('compiler diagnostic', result.stderr)
        self.assertEqual(logs['build.stderr'], 'compiler diagnostic\n')

    def test_combined_output_is_not_truncated(self):
        with tempfile.TemporaryDirectory() as td:
            log = Path(td) / 'combined.log'
            tee = re.search(r'(tee .+?) \| grep -E "test result"', SOURCE).group(1)
            with log.open('w') as f:
                result = subprocess.run(['bash', '-c',
                    "set -euo pipefail; echo before; printf 'detail\\nsummary\\n' | " +
                    tee + " | grep summary; wait; echo after"], stdout=f, stderr=f)
            self.assertEqual(result.returncode, 0)
            # The process substitution's cat can finish its write after bash exits, so wait for it.
            markers = ['before', 'detail', 'summary', 'after']
            deadline = time.monotonic() + 5
            text = log.read_text()
            while not all(m in text for m in markers) and time.monotonic() < deadline:
                time.sleep(0.05)
                text = log.read_text()
            for marker in markers:
                self.assertIn(marker, text)


    @unittest.skipUnless(sys.platform.startswith("linux"), "GNU tee truncation control requires Linux")
    def test_log_control_detects_truncating_tee(self):
        bad = SOURCE.replace('tee >(cat >&2)', 'tee /dev/stderr')
        self.assertNotEqual(bad, SOURCE)
        with mock.patch(__name__ + '.SOURCE', bad):
            with self.assertRaises(AssertionError):
                self.test_combined_output_is_not_truncated()


class RebakeExport(unittest.TestCase):
    def test_consensus_header_is_regenerated_and_checked_without_rewriting_in_check_mode(self):
        source = (ROOT / 'ci/rebake_land.sh').read_text()
        write_start = source.index('  python3 cmake/gen_consensus_constants.py')
        write_end = source.index('  python3 docs/spec/tools/gen_spec_consts.py', write_start)
        check_start = source.index('  CONSTANTS_CHECK_TMP=')
        check_end = source.index('  python3 docs/spec/tools/gen_spec_consts.py', check_start)
        with tempfile.TemporaryDirectory(prefix='specie-header-') as td:
            root = Path(td)
            for path in ['cmake/gen_consensus_constants.py', 'conformance/consensus_constants.json',
                         'node/src/consensus/consensus_constants.h']:
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes((ROOT / path).read_bytes())
            header = root / 'node/src/consensus/consensus_constants.h'
            expected = header.read_bytes()
            def run(fragment):
                return subprocess.run(['bash', '-c', 'set -euo pipefail\nnote() { :; }\n' + fragment],
                                      cwd=root, capture_output=True, text=True)
            self.assertEqual(run(source[check_start:check_end]).returncode, 0)
            header.write_bytes(expected.replace(b'MAX_AGG_SIZE = 524288', b'MAX_AGG_SIZE = 262144'))
            self.assertNotEqual(header.read_bytes(), expected)
            stale = header.read_bytes()
            result = run(source[check_start:check_end])
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('STALE node/src/consensus/consensus_constants.h', result.stdout)
            self.assertEqual(header.read_bytes(), stale)
            result = run(source[write_start:write_end])
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(header.read_bytes(), expected)
            self.assertEqual(run(source[check_start:check_end]).returncode, 0)

    def run_export(self, exit_code):
        source = (ROOT / 'ci/rebake_land.sh').read_text()
        start = source.index('ACCEPT_TMP="$(mktemp')
        end = source.index('\nif [ "$CHECK" = 0 ]; then', start)
        with tempfile.TemporaryDirectory(prefix='specie-export-') as td:
            tmp = Path(td)
            cargo = tmp / 'cargo'
            cargo.write_text(
                '#!' + sys.executable + '\n'
                'import json, os, pathlib, sys\n'
                'assert sys.argv[1] == "test"\n'
                'assert "SPECIE_FOLD_PROD" not in os.environ\n'
                'out = pathlib.Path(os.environ["SPECIE_ACCEPT_EXPORT_OUT"])\n'
                'assert out.name == "accept_vectors.json"\n'
                'out.write_text(json.dumps({"exported": True}))\n'
                'print("export diagnostic")\n'
                'sys.exit(int(os.environ["STUB_EXPORT_EXIT"]))\n')
            cargo.chmod(0o755)
            env = {'PATH': str(tmp) + os.pathsep + os.defpath,
                   'TMPDIR': str(tmp), 'SPECIE_FOLD_PROD': '1',
                   'STUB_EXPORT_EXIT': str(exit_code)}
            result = subprocess.run(
                ['bash', '-c', 'set -euo pipefail\n' + source[start:end] +
                 '\nprintf "export guard passed\\n"\n'],
                cwd=tmp, env=env, capture_output=True, text=True)
            exported = [json.loads(p.read_text()) for p in tmp.glob('*/accept_vectors.json')]
            return result, exported

    def test_success_receives_export_environment_and_continues(self):
        result, exported = self.run_export(0)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(exported, [{'exported': True}])
        self.assertIn('export guard passed', result.stdout)
        self.assertNotIn('FAILED', result.stdout)

    def test_failure_reports_diagnostics_and_stops(self):
        result, exported = self.run_export(7)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(exported, [{'exported': True}])
        self.assertIn('export diagnostic', result.stdout)
        self.assertIn('acceptance comparison export FAILED', result.stdout)
        self.assertNotIn('export guard passed', result.stdout)


class DistributedPreflight(unittest.TestCase):
    def test_failed_or_empty_preflight_starts_no_shards(self):
        spec = importlib.util.spec_from_file_location("full_gate_shards", ROOT / "ci/full_gate_shards.py")
        shards = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(shards)
        for exit_code in [0, 17]:
            with self.subTest(exit=exit_code), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "run"
                targets = {"GATE_SHARD_" + name.upper(): "host:/checkouts/" + name for name in shards.SHARDS}
                with mock.patch.dict(os.environ, targets), \
                     mock.patch.object(sys, "argv", ["full_gate_shards.py", "--out", str(out)]), \
                     mock.patch.object(shards.subprocess, "check_output", side_effect=["a" * 40, b""]), \
                     mock.patch.object(shards, "source_proof_plans", return_value={}), \
                     mock.patch.object(shards.subprocess, "run") as remote, \
                     mock.patch.object(shards.concurrent.futures, "ThreadPoolExecutor",
                                       side_effect=AssertionError("proof shards started before preflight passed")), \
                     redirect_stdout(io.StringIO()):
                    remote.return_value.returncode = exit_code
                    self.assertEqual(shards.main(), 1)
                self.assertEqual(remote.call_count, 1)
                self.assertEqual(shlex.split(remote.call_args.args[0][-1])[-1], "preflight")
                self.assertTrue((out / "preflight.log").is_file())
                self.assertFalse((out / "shard-run.json").exists())


class ReleaseAcceptance(unittest.TestCase):
    def test_exact_test_with_interleaved_output(self):
        with tempfile.TemporaryDirectory() as td:
            cargo = Path(td) / 'cargo'
            cargo.write_text(
                '#!/usr/bin/env bash\n'
                'echo "test $CASE_NAME ... proving block 1"\n'
                'echo ok\n'
                'echo "test result: ok. $COUNT passed; 0 failed; 0 ignored;"\n'
                'exit "$CARGO_RC"\n')
            cargo.chmod(0o755)
            name = 'server_prove_block1_roundtrip_prod_fri'
            for case, count, rc, passes in [(name, 1, 0, True), (name, 0, 0, False),
                                            ('another_test', 1, 0, False), (name, 1, 1, False)]:
                with self.subTest(case=case, count=count, rc=rc):
                    env = dict(os.environ, PATH=td + os.pathsep + os.environ['PATH'],
                               TMPDIR=td, CASE_NAME=case, COUNT=str(count), CARGO_RC=str(rc))
                    result = subprocess.run(['bash', ROOT / 'ci/release_acceptance.sh', '--daemon-only'],
                                            env=env, capture_output=True, text=True)
                    self.assertEqual(result.returncode == 0, passes, result.stdout + result.stderr)


class ReleaseFixtureProfile(unittest.TestCase):
    def test_fixture_fri_follows_production_source_and_rejects_stale_or_dev_proofs(self):
        spec = importlib.util.spec_from_file_location('gen_spec_artifacts', ROOT / 'docs/spec/tools/gen_spec_artifacts.py')
        generator = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(generator)
        with tempfile.TemporaryDirectory() as td, mock.patch.object(generator, 'ROOT', Path(td)):
            config = Path(td) / 'prover/fold/specie-fold/src/config.rs'
            config.parent.mkdir(parents=True)
            for production, stale in [((4, 57, 16), (2, 108, 16)), ((5, 60, 20), (4, 57, 16))]:
                config.write_text(''.join(f'pub const {name}: usize = {value};\n' for name, value in zip(
                    ['PROD_LOG_BLOWUP', 'PROD_NUM_QUERIES', 'PROD_POW_BITS'], production)))
                generator.check_release_fri({'prod_fri': True, 'fri_params': str(production)})
                for fixture in [{'prod_fri': True, 'fri_params': str(stale)},
                                {'prod_fri': False, 'fri_params': str(production)}]:
                    with self.subTest(production=production, fixture=fixture), self.assertRaises(ValueError):
                        generator.check_release_fri(fixture)


class VerifierSourceScope(unittest.TestCase):
    def test_integration_tests_do_not_exempt_build_or_library_inputs(self):
        spec = importlib.util.spec_from_file_location("check_release_profile", ROOT / "docs/spec/tools/check_release_profile.py")
        profile = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(profile)
        tests = ["prover/fold/specie-fold/tests/cabi_network_and_atomicity.rs",
                 "prover/validity/tests/new_case.rs"]
        bins = profile.recorded_bins(json.loads((ROOT / "docs/spec/verifier-profile.json").read_text()))
        self.assertEqual(profile.production_changes(tests, set(), bins), set())
        for path in ["prover/fold/specie-fold/src/abi.rs", "prover/fold/specie-fold/build.rs",
                     "prover/fold/Cargo.toml", "prover/fold/Cargo.lock",
                     "prover/fold/vendor/plonky2_goldibear/plonky2/tests/data.bin",
                     "prover/validity/src/air/block_tx24.rs", "prover/validity/Cargo.toml"]:
            with self.subTest(path=path):
                self.assertEqual(profile.production_changes(tests + [path], set(), bins), {path})


if __name__ == '__main__':
    unittest.main()
