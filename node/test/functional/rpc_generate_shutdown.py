#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks that a very large generatetoowner call does not block clean node shutdown.
generatetoowner accepts nblocks up to INT_MAX, and the HTTP server shutdown joins the worker
running the mint loop. Without a per-iteration shutdown check, a large or mistyped nblocks
would pin that worker and leave SIGKILL as the only way to stop the node.
The test starts a practically unbounded generate on a separate RPC connection, then calls
`stop` and requires the node to exit on its own with status 0. The generate call must still be in
flight when `stop` is sent, and it must end with either the distinct blocks it made or, when stop
lands between its shutdown check and the block connect, the connect's error.
"""
import os
import subprocess
import sys
import threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.authproxy import AuthServiceProxy
from test_framework.util import CANONICAL_OWNER, assert_equal, get_auth_cookie, wait_until


class GenerateShutdownTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]

        user, password = get_auth_cookie(node.datadir, node.chain)
        hog_rpc = AuthServiceProxy(f"http://{user}:{password}@127.0.0.1:{node.rpcport}/")

        hog_result = {}

        def hog():
            try:
                hog_result["r"] = hog_rpc.generatetoowner(CANONICAL_OWNER, 100_000_000)
            except Exception as e:
                hog_result["e"] = e

        t = threading.Thread(target=hog, daemon=True)
        t.start()

        def mined_two():
            with open(node.log.name, encoding="utf-8", errors="replace") as log:
                return sum("UpdateTip:" in line for line in log) >= 2

        wait_until(mined_two, timeout=20, check_interval=0.1)
        assert t.is_alive(), f"generatetoowner finished before stop was sent: {hog_result!r}"

        reply = node.rpc.stop()
        assert "stopping" in reply.lower(), f"unexpected stop reply: {reply!r}"
        try:
            node.process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            raise AssertionError("`stop` did not terminate the node while generatetoowner was in flight — the "
                                 "mint loop is missing its ShutdownWasRequested() check ")
        assert_equal(node.process.returncode, 0)
        t.join(timeout=5)
        assert not t.is_alive(), "the in-flight generatetoowner call never returned"
        # The call ends either at the loop's shutdown check, replying with the blocks it made, or,
        # when shutdown starts between that check and the block connect, with the connect's error.
        if "r" in hog_result:
            made = hog_result["r"]["blocks"]
            assert 2 <= len(made) < 100_000_000, len(made)
            assert_equal(len(set(made)), len(made))
        else:
            assert "ConnectCoinbaseBlock failed" in str(hog_result.get("e")), hog_result

        node.process = None
        node._rpc = None
        if hasattr(node, "log"):
            node.log.close()


if __name__ == "__main__":
    GenerateShutdownTest().main()
