#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Soak test: repeated deep reorgs on a single regtest node under concurrent read-RPC load.
Each round mines a heavier chain X, invalidates its fork block (deep disconnect), mines a lighter
chain Y on a different owner, then reconsiders X so the node reorgs back to X across DEPTH blocks.
It exercises multi-block disconnect and reconnect, coin-state journal revert and re-apply, and
most-work chain selection over divergent branches, driven locally with no relay-timing flake.
Reader threads hammer RPCs throughout, and the test fails on a crash, a wedged RPC, or (under the
TSan build) a reported data race or lock-order inversion in the node log.
"""
import os
import sys
import threading
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.authproxy import AuthServiceProxy, JSONRPCException
from test_framework.util import assert_equal, get_auth_cookie

OWNER_A = "01" + "0" * 94
OWNER_B = "02" + "0" * 94

DEPTH = 30
ROUNDS = 4
HAMMER_THREADS = 3
HAMMER_PAUSE = 0.02
READ_RPCS = ("getblockchaininfo", "getchaintips", "getblockcount", "getbestblockhash", "getrawmempool")


class DeepReorgSoakTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def _proxy(self, node):
        user, password = get_auth_cookie(node.datadir, node.chain)
        return AuthServiceProxy(f"http://{user}:{password}@127.0.0.1:{node.rpcport}/")

    def _hammer(self, node, stop_evt, errors, ok_calls):
        # A read RPC never returns an RPC error here; transport errors only reset the connection.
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
                    errors.append(f"{method}: RPC error {e!r}")
                    return
                except (ConnectionError, OSError, ValueError):
                    rpc = None
                except Exception as e:
                    errors.append(f"{method}: {e!r}")
                    return
            stop_evt.wait(HAMMER_PAUSE)

    def _retry(self, node, fn, *args, budget=30.0, delay=0.3):
        last = None
        deadline = time.time() + budget
        while time.time() < deadline:
            try:
                return fn(*args)
            except (ConnectionError, OSError) as e:
                last = e
                if node.process is not None and node.process.poll() is not None:
                    raise AssertionError(f"node CRASHED (exit {node.process.returncode}) under deep-reorg load")
                time.sleep(delay)
        raise AssertionError(f"RPC wedged {budget}s under load: {last!r}")

    def run_test(self):
        node = self.nodes[0]

        stop_evt = threading.Event()
        errors = []
        ok_calls = [[] for _ in range(HAMMER_THREADS)]
        threads = [threading.Thread(target=self._hammer, args=(node, stop_evt, errors, ok_calls[i]), daemon=True)
                   for i in range(HAMMER_THREADS)]
        for t in threads:
            t.start()

        for r in range(ROUNDS):
            h = self._retry(node, node.getblockcount)

            self._retry(node, node.generatetoowner, OWNER_A, DEPTH + 1)
            assert_equal(self._retry(node, node.getblockcount), h + DEPTH + 1)
            x_fork = self._retry(node, node.getblockhash, h + 1)
            x_tip = self._retry(node, node.getbestblockhash)

            self._retry(node, node.invalidateblock, x_fork)
            assert_equal(self._retry(node, node.getblockcount), h)

            self._retry(node, node.generatetoowner, OWNER_B, DEPTH)
            assert_equal(self._retry(node, node.getblockcount), h + DEPTH)
            y_tip = self._retry(node, node.getbestblockhash)

            self._retry(node, node.reconsiderblock, x_fork)
            assert_equal(self._retry(node, node.getbestblockhash), x_tip)
            assert_equal(self._retry(node, node.getblockcount), h + DEPTH + 1)
            assert_equal(self._retry(node, node.getblock, y_tip)["confirmations"], -1)

            if errors:
                break

        assert not errors, f"hammer errors during churn: {errors[:5]}"
        final_h = self._retry(node, node.getblockcount)
        assert final_h == ROUNDS * (DEPTH + 1)

        stop_evt.set()
        for t in threads:
            t.join(timeout=10)
        assert not errors, f"hammer errors: {errors[:5]}"
        # Every reader thread completed calls, so the load was real.
        assert all(len(c) > 0 for c in ok_calls), [len(c) for c in ok_calls]
        self._check_no_tsan_race()

    def _check_no_tsan_race(self):
        log = os.path.join(self.nodes[0].datadir, "node.out")
        if not os.path.exists(log):
            return
        with open(log, "r", errors="replace") as f:
            txt = f.read()
        assert "ThreadSanitizer: data race" not in txt, f"TSan DATA RACE in {log}"
        assert "ThreadSanitizer: lock-order" not in txt, f"TSan lock-order inversion in {log}"


if __name__ == "__main__":
    DeepReorgSoakTest().main()
