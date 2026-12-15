"""Checks proof-plan completeness and host scheduling without running a prover.
Covers the shard plans of the full gate: each command appears exactly once, consensus groups
keep the parent fee once, wrong revisions and dirty checkouts are refused before cargo runs,
and the verifier rejects missing, duplicate, wrong or plan-only evidence. Also checks the shared
cache layout, remote worker environment, ssh argument transport, and that one partition runs
per host while distinct hosts start concurrently.
"""
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('full_gate_shards', ROOT / 'ci/full_gate_shards.py')
gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gate)
COMMIT = 'a' * 40


class ProofPartitions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plans = gate.source_proof_plans({'fold': 3, 'bridge': 3}, True)

    def plan(self, label):
        with tempfile.TemporaryDirectory() as td:
            env = dict(os.environ, GATE_TIER='full', GATE_HEAVY='1', GATE_SHARD=label, GATE_LOG_DIR=td)
            p = subprocess.run(['bash', str(ROOT / 'ci/prover-gate.sh'), '--proof-plan'],
                               env=env, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertNotIn('prover_shard: PASS', p.stdout)
        self.assertNotIn('fold_heavy: PASS', p.stdout)
        self.assertNotIn('test result:', p.stdout)
        return p.stdout

    def test_actual_plans_cover_each_command_once(self):
        for family in ('fold', 'bridge'):
            seen = set()
            for part in range(1, 4):
                label = f'{family}-{part}-of-3'
                data = self.plan(label)
                self.assertEqual(gate.partition_plan(label, data, 'PLAN'), self.plans[family])
                assigned = {int(i) for i in re.findall(r'^proof_task: \S+ ([0-9]+) ', data, re.M)}
                self.assertFalse(seen & assigned)
                seen.update(assigned)
            self.assertEqual(seen, set(range(len(self.plans[family]))))
            for part in (1, 20):
                label = f'{family}-{part}-of-20'
                self.assertEqual(gate.partition_plan(label, self.plan(label), 'PLAN'), self.plans[family])

    def test_consensus_groups_keep_parent_fee_exactly_once(self):
        import shlex
        case = 'classed_fold_step_out_of_rule_basefee_unprovable'
        groups = [shlex.split(label) for label in self.plans['fold'].values()
                  if label.startswith('consensus_gate ')]
        self.assertEqual(len(groups), 2)
        dedicated = [args for args in groups if '--skip' not in args]
        remaining = [args for args in groups if '--skip' in args]
        self.assertEqual(len(dedicated), 1)
        self.assertEqual(len(remaining), 1)
        self.assertIn(case, dedicated[0])
        self.assertIn('--exact', dedicated[0])
        self.assertIn('--exact', remaining[0])
        self.assertEqual(remaining[0][remaining[0].index('--skip') + 1], case)

    def test_two_output_parity_stays_required_without_heavy_acceptance(self):
        ordinary = gate.source_proof_plans({'fold': 3, 'bridge': 3}, False)['fold']
        parity = [label for label in ordinary.values() if label.startswith('block_from_body_roundtrip ')]
        self.assertEqual(len(parity), 1)
        self.assertIn('two_output_coinbase_fold_stateless_matches_adapter_dev_fri --exact', parity[0])
        heavy = [label for label in self.plans['fold'].values() if label.startswith('block_from_body_roundtrip ')]
        self.assertEqual(len(heavy), 1)
        self.assertNotIn('two_output_coinbase_fold_stateless_matches_adapter_dev_fri', heavy[0])
        self.assertFalse(any(label.startswith('history_fold ') for label in ordinary.values()))

    def test_execution_refuses_wrong_revision_and_dirty_checkout_before_cargo(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            git = tmp / 'git'
            git.write_text('''#!/bin/sh
case "$*" in *rev-parse*) echo "$FAKE_HEAD";; *status*) echo ' M source.rs';; esac
''')
            git.chmod(0o755)
            cargo = tmp / 'cargo'
            marker = tmp / 'cargo-was-started'
            cargo.write_text('#!/bin/sh\ntouch "$CARGO_MARKER"; exit 77\n')
            cargo.chmod(0o755)
            for expected, message in [('b' * 40, 'HEAD does not match'), (COMMIT, 'tracked checkout is dirty')]:
                env = dict(os.environ, PATH=td + os.pathsep + os.environ['PATH'], FAKE_HEAD=COMMIT,
                           CARGO_MARKER=str(marker), GATE_TIER='full', GATE_HEAVY='1',
                           GATE_SHARD='fold-1-of-3', GATE_EXPECT_SHA=expected, GATE_LOG_DIR=td)
                result = subprocess.run(['bash', str(ROOT / 'ci/prover-gate.sh')], env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn(message, result.stderr)
                self.assertFalse(marker.exists())

    def test_empty_and_malformed_layouts_are_refused(self):
        values = {s: f'host:/{s}' for s in gate.SHARDS}
        values['fold'] = 'a:/one,b:/two'
        targets, counts = gate.expand_targets(values)
        self.assertEqual(set(targets), set(gate.shard_names(counts)))
        self.assertEqual(counts, {'fold': 2, 'bridge': 1})
        values['fold'] = 'a:/one,a:/one'
        targets, counts = gate.expand_targets(values)
        self.assertEqual(targets['fold-1-of-2'], targets['fold-2-of-2'])
        for label in ('fold-0-of-3', 'fold-4-of-3', 'bridge-1-of-0'):
            with self.assertRaises(ValueError):
                gate.proof_partition(label)
        with self.assertRaises(ValueError):
            gate.source_proof_plans({'fold': 31, 'bridge': 31}, True)

    def test_verifier_rejects_missing_duplicate_wrong_and_plan_only_evidence(self):
        counts = {'fold': 3, 'bridge': 3}
        with tempfile.TemporaryDirectory() as td:
            out = Path(td)
            rows = {}
            for shard in gate.shard_names(counts):
                text = '\n'.join(gate.markers(shard, COMMIT, True)) + '\n'
                if shard not in ('base', 'node'):
                    family, part, count = gate.proof_partition(shard)
                    plan = self.plans[family]
                    selected = {i: label for i, label in plan.items() if int(i) % count + 1 == part}
                    text += ''.join(f'proof_plan: {family} {i} {label}\n' for i, label in plan.items())
                    text += ''.join(f'proof_task: {shard} {i} {label}\n' for i, label in selected.items())
                    text += f'proof_partition: PASS {shard} total={len(plan)} selected={len(selected)}\n'
                log = out / f'{shard}.log'
                log.write_text(text)
                rows[shard] = dict(status='PASS', exit=0, commit=COMMIT, log=log.name, log_sha256=gate.sha256(log))
            receipt = out / 'receipt-capture/receipt-run.json'
            receipt.parent.mkdir()
            receipt.write_text('{}\n')
            rows['node']['receipt_sha256'] = gate.sha256(receipt)
            record = dict(commit=COMMIT, heavy=True, node_evidence=False, partition_counts=counts,
                          proof_plans=self.plans, shards=rows)
            def verify():
                (out / 'full-gate-shards.json').write_text(json.dumps(record))
                return gate.verify(out, COMMIT)
            self.assertEqual(verify(), [])
            shard = 'fold-2-of-3'
            log = out / (shard + '.log')
            original = log.read_text()
            task = next(line for line in original.splitlines() if line.startswith('proof_task:'))
            for changed in [original + task + '\n', original.replace('proof_partition: PASS', 'proof_partition: PLAN'),
                            original.replace(task, task.replace(' 1 ', ' 0 ', 1)),
                            original.replace('proof_plan: fold 0 ', 'proof_plan: fold 99 ', 1)]:
                log.write_text(changed)
                rows[shard]['log_sha256'] = gate.sha256(log)
                self.assertTrue(verify())
            log.write_text(original)
            rows[shard]['log_sha256'] = gate.sha256(log)
            missing = rows.pop(shard)
            self.assertTrue(verify())
            rows[shard] = missing
            self.assertEqual(verify(), [])
            record['run_id'] = '1' * 32
            for name, row in rows.items():
                row.update(host='host', checkout='/' + name)
            record['proof_caches'] = gate.proof_cache_layout(
                {name: 'host:/' + name for name in rows}, record['run_id'])
            cache = record['proof_caches']['host']
            for name in rows:
                if name in ('base', 'node'): continue
                path = out / (name + '.log')
                path.write_text(path.read_text() + f'proof_cache: {record["run_id"]} {COMMIT} {cache}\n')
                rows[name]['log_sha256'] = gate.sha256(path)
            self.assertEqual(verify(), [])
            saved = record.pop('proof_caches')
            self.assertTrue(verify())
            record['proof_caches'] = saved
            record['run_id'] = '2' * 32
            self.assertTrue(verify())
            record['run_id'] = '1' * 32
            self.assertEqual(verify(), [])

    def test_shared_cache_freshness_resume_and_owner(self):
        run_id = '1' * 32
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / 'cache'
            def prepare(mode, token=run_id, commit=COMMIT):
                return subprocess.run(['bash', '-s', '--', str(cache), token, commit, mode],
                    input=gate.CACHE, capture_output=True, text=True)
            self.assertEqual(prepare('new').returncode, 0)
            payload = cache / 'fold-cache/sentinel'
            payload.parent.mkdir(); payload.write_text('kept across partitions')
            self.assertNotEqual(prepare('new').returncode, 0, 'new run accepted an existing cache')
            self.assertEqual(prepare('resume').returncode, 0)
            self.assertEqual(payload.read_text(), 'kept across partitions')
            for token, commit in [('2' * 32, COMMIT), (run_id, 'b' * 40)]:
                self.assertNotEqual(prepare('resume', token, commit).returncode, 0)
                self.assertNotEqual(prepare('cleanup', token, commit).returncode, 0)
                self.assertTrue(payload.exists())
            self.assertEqual(prepare('cleanup').returncode, 0)
            self.assertFalse(payload.exists())
            self.assertTrue((cache / 'owner').exists())

    def test_cache_layout_shares_one_root_per_proof_host(self):
        targets = {'base': 'base:/checkout', 'node': 'node:/checkout',
            'fold-1-of-2': 'one:/a', 'fold-2-of-2': 'one:/a', 'bridge': 'two:/b'}
        caches = gate.proof_cache_layout(targets, '1' * 32)
        self.assertEqual(set(caches), {'one', 'two'})
        self.assertEqual(caches['one'], caches['two'])
        self.assertNotEqual(caches, gate.proof_cache_layout(targets, '2' * 32))
        for bad in ['', '../other', 'z' * 32]:
            with self.assertRaises(ValueError): gate.proof_cache_layout(targets, bad)

    def test_gate_refuses_foreign_cache_before_building(self):
        source = (ROOT / 'ci/prover-gate.sh').read_text()
        function = source[source.index('activate_proof_cache() {'):source.index('# Every partition walks')]
        with tempfile.TemporaryDirectory() as td:
            cache = Path(td) / 'cache'; cache.mkdir()
            (cache / 'owner').write_text('another-run ' + COMMIT + '\n')
            revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
            env = dict(os.environ, GATE_RUN_CACHE_DIR=str(cache), GATE_RUN_ID='1' * 32,
                GATE_EXPECT_SHA=revision, ROOT=str(ROOT), PROOF_PLAN_ONLY='0')
            p = subprocess.run(['bash', '-c', function + '\nactivate_proof_cache'],env=env,capture_output=True,text=True)
            self.assertNotEqual(p.returncode, 0)
            self.assertFalse((cache / 'fold-cache').exists())
            (cache / 'owner').write_text('1' * 32 + ' ' + revision + '\n')
            p = subprocess.run(['bash', '-c', function + '\nactivate_proof_cache'],env=env,capture_output=True,text=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertIn(f'proof_cache: {"1" * 32} {revision} {cache}', p.stdout)
            self.assertTrue((cache / 'fold-cache').is_dir())

    def test_detached_job_forwards_shared_cache_only_to_proof_gate(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td); checkout = root / 'checkout'; job = root / 'job'
            (checkout / 'ci').mkdir(parents=True); job.mkdir(); (job / 'log').write_text('')
            fake_git = root / 'git'
            fake_git.write_text('#!/bin/sh\ncase "$*" in *rev-parse*) echo "' + COMMIT + '";; *status*) :;; *) exit 2;; esac\n')
            fake_git.chmod(0o755)
            (checkout / 'ci/prover-gate.sh').write_text('#!/bin/bash\nset -eu\n[ "$GATE_RUN_CACHE_DIR" = "$EXPECTED_CACHE" ]\n[ "$GATE_RUN_ID" = "$EXPECTED_RUN" ]\n[ "$GATE_EXPECT_SHA" = "$EXPECTED_COMMIT" ]\necho forwarded\n')
            for shard, cache in [('fold-1-of-2', str(root / 'cache')), ('base', '')]:
                env = dict(os.environ, PATH=td + os.pathsep + os.environ['PATH'],
                    EXPECTED_CACHE=cache, EXPECTED_RUN='1' * 32, EXPECTED_COMMIT=COMMIT)
                p = subprocess.run(['bash', '-s', '--', str(checkout), COMMIT, shard, '1',
                    str(job / 'receipt'), str(job), cache, '1' * 32],input=gate.JOB,
                    env=env,capture_output=True,text=True)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                self.assertIn('forwarded', p.stdout)
                self.assertEqual((job / 'exit').read_text().strip(), '0')

    def test_remote_worker_environment_reaches_prover_and_node_and_fails_closed(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / 'ci').mkdir(); (root / 'release-evidence').mkdir()
            tools = root / 'sdk'; tools.mkdir()
            git = tools / 'git'
            git.write_text('#!/bin/sh\ncase "$*" in *rev-parse*) echo "' + COMMIT + '";; *status*) :;; *) exit 2;; esac\n')
            git.chmod(0o755)
            for name, text in [('g++-13', '#!/bin/sh\nexit 0\n'),
                               ('worker-probe', '#!/bin/sh\necho isolated-sdk\n')]:
                path = tools / name; path.write_text(text); path.chmod(0o755)
            config = root / 'release-evidence/worker.env'
            config.write_text('export WORKER_CHECK=ready CARGO_BUILD_JOBS=3 RAYON_NUM_THREADS=7\n'
                              'export PATH="' + str(tools) + ':$PATH"\n')
            probe = '#!/bin/bash\nset -eu\n[ "$WORKER_CHECK" = ready ]\n[ "$CARGO_BUILD_JOBS" = 3 ]\n[ "$RAYON_NUM_THREADS" = 7 ]\n[ "$(worker-probe)" = isolated-sdk ]\necho worker-env-loaded\n'
            for name in ['prover-gate.sh', 'node-gate.sh']:
                (root / 'ci' / name).write_text(probe)
            env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ['PATH'])
            for shard in ['base', 'node']:
                args = ['bash', '-s', '--', str(root), COMMIT, shard, '0', str(root / 'receipt')]
                p = subprocess.run(args, input=gate.REMOTE, env=env, capture_output=True, text=True)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
                self.assertIn('worker-env-loaded', p.stdout)
            (root / 'ci/node_evidence.py').write_text('import os\nassert os.environ["WORKER_CHECK"] == "ready"\nassert os.environ["CARGO_BUILD_JOBS"] == "3"\nassert os.environ["RAYON_NUM_THREADS"] == "7"\nprint("worker-env-loaded")\n')
            p = subprocess.run(['bash', '-s', '--', str(root), COMMIT, str(root / 'receipt'), str(root / 'evidence.json')],
                               input=gate.NODE_EVIDENCE, env=env, capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            self.assertIn('worker-env-loaded', p.stdout)
            config.write_text('exit 17\n')
            p = subprocess.run(args, input=gate.REMOTE, env=env, capture_output=True, text=True)
            self.assertEqual(p.returncode, 17)
            self.assertNotIn('worker-env-loaded', p.stdout)

    def fake_ssh_transport(self, root):
        ssh = root / 'ssh'
        ssh.write_text('#!/usr/bin/env python3\nimport os,sys\na=sys.argv[1:]\nwhile a[0] == "-o": a=a[2:]\na=a[1:]\nos.execv("/bin/bash", ["bash", "-c", " ".join(a)])\n')
        ssh.chmod(0o755)
        return dict(os.environ, PATH=str(root) + os.pathsep + os.environ['PATH'])

    def test_ssh_shell_transport_preserves_empty_and_literal_arguments(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            marker = root / 'must-not-run'
            args = ['', 'two words', "a'b", '$(touch ' + str(marker) + ')']
            p = subprocess.run(gate.ssh_bash('testhost', *args),
                input=b'printf "%s\\0" "$@"\n', env=self.fake_ssh_transport(root), capture_output=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertEqual(p.stdout.split(b'\0')[:-1], [arg.encode() for arg in args])
            self.assertFalse(marker.exists())

    def test_preflight_stays_preflight_after_ssh_shell_transport(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td); checkout = root / 'checkout'; out = root / 'out'
            (checkout / 'ci').mkdir(parents=True); out.mkdir()
            git = root / 'git'
            git.write_text('#!/bin/sh\ncase "$*" in *rev-parse*) echo "' + COMMIT + '";; *status*) :;; *) exit 2;; esac\n')
            git.chmod(0o755)
            (checkout / 'ci/prover-gate.sh').write_text('#!/bin/bash\nset -eu\n[ "${1:-}" = --preflight ] || { echo unintended-full-base >&2; exit 97; }\necho "prover_preflight: PASS $GATE_EXPECT_SHA"\n')
            with mock.patch.dict(os.environ, self.fake_ssh_transport(root)):
                result = gate.preflight('testhost:' + str(checkout), COMMIT, out)
            self.assertEqual(result['status'], 'PASS', (out / 'preflight.log').read_text())
            self.assertEqual(result['exit'], 0)

    def run_scheduler(self, locations, execute):
        with tempfile.TemporaryDirectory() as td:
            env = {'GATE_SHARD_' + s.upper(): locations[s] for s in gate.SHARDS}
            with mock.patch.dict(os.environ, env), \
                 mock.patch.object(sys, 'argv', ['full_gate_shards.py', '--out', td + '/run']), \
                 mock.patch.object(gate.subprocess, 'check_output', side_effect=[COMMIT, b'']), \
                 mock.patch.object(gate, 'source_proof_plans', return_value=self.plans), \
                 mock.patch.object(gate, 'preflight', return_value={'status': 'PASS'}), \
                 mock.patch.object(gate, 'prepare_caches'), \
                 mock.patch.object(gate, 'run', side_effect=execute), \
                 mock.patch.object(gate, 'verify', return_value=[]), contextlib.redirect_stdout(io.StringIO()):
                return gate.main()

    def test_one_active_partition_per_host_and_pending_blocks_its_queue(self):
        calls = []
        def execute(shard, *args):
            calls.append(shard)
            return {'status': 'PASS', 'exit': 0}
        locations = {s: f'host:/{s}' for s in gate.SHARDS}
        self.assertEqual(self.run_scheduler(locations, execute), 0)
        self.assertEqual(calls, list(gate.SHARDS))
        calls.clear()
        def pending(shard, *args):
            calls.append(shard)
            return {'status': 'PENDING'}
        self.assertEqual(self.run_scheduler(locations, pending), 1)
        self.assertEqual(calls, ['base'])

    def test_distinct_hosts_start_concurrently(self):
        barrier = threading.Barrier(4, timeout=5)
        def execute(*args):
            barrier.wait()
            return {'status': 'PASS', 'exit': 0}
        locations = {s: f'{s}:/{s}' for s in gate.SHARDS}
        self.assertEqual(self.run_scheduler(locations, execute), 0)



class FastPhaseGuards(unittest.TestCase):
    def test_partial_phases_require_fast_mode_and_an_immutable_candidate(self):
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            marker = tmp / "cargo-started"
            git = tmp / "git"
            git.write_text("""#!/bin/sh
case "$*" in
  *rev-parse*) echo "$FAKE_HEAD";;
  *status*) printf '%s' "$FAKE_DIRTY";;
esac
""")
            git.chmod(0o755)
            cargo = tmp / "cargo"
            cargo.write_text('#!/bin/sh\ntouch "$CARGO_MARKER"\nexit 77\n')
            cargo.chmod(0o755)
            cases = [
                ({"GATE_FAST_PHASE": "unknown"}, [], "must be all|native|circuits"),
                ({"GATE_TIER": "full"}, [], "fast phases require"),
                ({}, ["--preflight"], "fast phases require"),
                ({"GATE_EXPECT_SHA": ""}, [], "HEAD does not match"),
                ({"GATE_EXPECT_SHA": "b" * 40}, [], "HEAD does not match"),
                ({"FAKE_DIRTY": " M source.rs"}, [], "tracked checkout is dirty"),
            ]
            for overrides, args, message in cases:
                with self.subTest(overrides=overrides, args=args):
                    env = dict(os.environ, PATH=td + os.pathsep + os.environ["PATH"],
                               GATE_TIER="fast", GATE_SHARD="all", GATE_FAST_PHASE="native",
                               GATE_EXPECT_SHA=COMMIT, FAKE_HEAD=COMMIT, FAKE_DIRTY="",
                               CARGO_MARKER=str(marker))
                    env.update(overrides)
                    result = subprocess.run(["bash", str(ROOT / "ci/prover-gate.sh"), *args],
                                            env=env, capture_output=True, text=True)
                    self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                    self.assertIn(message, result.stderr)
                    self.assertFalse(marker.exists())


if __name__ == '__main__':
    unittest.main()
