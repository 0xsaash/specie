#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Concurrency soak: drives the node and vendored-code seams under parallel load.

Two real nodes run. The main thread churns the chain (mine, relay, divergent-fork reorg,
invalidateblock/reconsiderblock) while background threads hammer read RPCs on both nodes over
separate connections, so handlers that take cs_main overlap with the network threads. At the
end one node is stopped while load is still in flight.

This is a stress harness, not a logic test: it asserts that nothing crashes, hangs or races.
Run it against the TSan-instrumented daemon to turn a data race into a hard failure:

    SPECIED=$PWD/build-tsan/specied SPECIE_CLI=$PWD/build-tsan/specie-cli \
      TSAN_OPTIONS="halt_on_error=1:suppressions=$PWD/ci/tsan.supp" \
      python3 node/test/functional/test_runner.py feature_concurrent_soak.py
"""
import os
import sys
import threading
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.authproxy import AuthServiceProxy, JSONRPCException
from test_framework.util import assert_equal, assert_not_equal, get_auth_cookie

OWNER_A = "01" + "0" * 94
OWNER_B = "02" + "0" * 94

ROUNDS = 5
HAMMER_THREADS = 2
HAMMER_PAUSE = 0.02
READ_RPCS = ("getblockchaininfo", "getchaintips", "getmininginfo",
             "getrawmempool", "getpeerinfo", "getblockcount", "getbestblockhash")


class ConcurrentSoakTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

    def _proxy(self, node):
        user, password = get_auth_cookie(node.datadir, node.chain)
        return AuthServiceProxy(f"http://{user}:{password}@127.0.0.1:{node.rpcport}/")

    def _hammer(self, node, stop_evt, errors, ok_calls):
        # An RPC error from a read RPC fails the test unless it comes from the node being stopped.
        rpc = None
        while not stop_evt.is_set():
            for method in READ_RPCS:
                if stop_evt.is_set():
                    break
                try:
                    if rpc is None:
                        rpc = self._proxy(node)
                    getattr(rpc, method)()
                    ok_calls.append(method)
                except JSONRPCException as e:
                    if not (node is self.nodes[1] and self._stopping.is_set()):
                        errors.append(f"node{node.index} {method}: RPC error {e!r}")
                        return
                    rpc = None
                except (ConnectionError, OSError, ValueError):
                    rpc = None
                except Exception as e:
                    errors.append(f"{method}: {e!r}")
                    return
            stop_evt.wait(HAMMER_PAUSE)

    @staticmethod
    def _retry(node, fn, *args, budget=30.0, delay=0.3):
        last = None
        deadline = time.time() + budget
        while time.time() < deadline:
            try:
                return fn(*args)
            except (ConnectionError, OSError) as e:
                last = e
                if node.process is not None and node.process.poll() is not None:
                    raise AssertionError(f"node {node.index} CRASHED (exit {node.process.returncode}) under load")
                time.sleep(delay)
        raise AssertionError(f"RPC kept failing for {budget}s under load (node alive but wedged?): {last!r}")

    def _sync(self, budget=120.0):
        n0, n1 = self.nodes
        deadline = time.time() + budget
        while time.time() < deadline:
            for n in (n0, n1):
                if n.process is not None and n.process.poll() is not None:
                    raise AssertionError(f"node {n.index} CRASHED (exit {n.process.returncode}) during sync")
            try:
                if self._retry(n0, n0.getbestblockhash) == self._retry(n1, n1.getbestblockhash):
                    return
            except (ConnectionError, OSError):
                pass
            time.sleep(0.2)
        raise AssertionError("nodes did not converge within budget")

    def run_test(self):
        n0, n1 = self.nodes
        self.connect_nodes(0, 1)

        stop_evt = threading.Event()
        self._stopping = threading.Event()
        errors = []
        ok_calls = [[] for _ in range(HAMMER_THREADS * 2)]
        threads = [threading.Thread(target=self._hammer, args=(self.nodes[i % 2], stop_evt, errors, ok_calls[i]),
                                    daemon=True)
                   for i in range(HAMMER_THREADS * 2)]
        for t in threads:
            t.start()

        for r in range(ROUNDS):
            self._retry(n0, n0.generatetoowner, OWNER_A, 2)
            self._retry(n1, n1.generatetoowner, OWNER_B, 3)
            self._sync()
            tip = self._retry(n1, n1.getbestblockhash)
            self._retry(n1, n1.invalidateblock, tip)
            self._retry(n1, n1.reconsiderblock, tip)
            self._sync()
            if errors:
                break

        assert not errors, f"hammer thread errors: {errors[:5]}"
        height = self._retry(n0, n0.getblockcount)
        assert_equal(self._retry(n0, n0.getbestblockhash), self._retry(n1, n1.getbestblockhash))

        # Every reader thread on both nodes completed calls before the stop.
        assert all(len(c) > 0 for c in ok_calls), [len(c) for c in ok_calls]
        self._stopping.set()
        self.nodes[1].stop()
        time.sleep(0.5)
        stop_evt.set()
        for t in threads:
            t.join(timeout=10)

        assert self._retry(n0, n0.getblockcount) >= height
        assert not errors, f"hammer thread errors after shutdown: {errors[:5]}"
        self._check_no_tsan_race()

    def _check_no_tsan_race(self):
        for node in self.nodes:
            log = os.path.join(node.datadir, "node.out")
            if not os.path.exists(log):
                continue
            with open(log, "r", errors="replace") as f:
                txt = f.read()
            assert "ThreadSanitizer: data race" not in txt, f"TSan DATA RACE in {log}"
            assert "ThreadSanitizer: lock-order" not in txt, f"TSan lock-order inversion in {log}"


if __name__ == "__main__":
    ConcurrentSoakTest().main()
