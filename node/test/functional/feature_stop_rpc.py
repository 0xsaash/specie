#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the `stop` RPC actually shuts the node down.
The node installs a clean-shutdown callback so `stop` trips the same shutdown signal as SIGTERM.
Without it `stop` would be a no-op and SIGTERM the only way to stop the node.
The test calls the RPC `stop` (not the framework's SIGTERM-based stop) and asserts the process
exits cleanly with status 0 on its own, instead of hanging until a forced kill.
"""
import os
import subprocess
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import assert_equal


class StopRpcTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        assert_equal(node.getblockchaininfo()["blocks"], 0)

        reply = node.rpc.stop()
        assert "stopping" in reply.lower(), f"unexpected stop reply: {reply!r}"

        try:
            node.process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            raise AssertionError("`stop` RPC did not terminate the node — shutdown hook not wired")
        assert_equal(node.process.returncode, 0)

        node.process = None
        node._rpc = None
        if hasattr(node, "log"):
            node.log.close()
        with open(os.path.join(node.datadir, "node.out")) as f:
            assert "clean shutdown" in f.read(), "node exited without logging a clean shutdown"


if __name__ == "__main__":
    StopRpcTest().main()
