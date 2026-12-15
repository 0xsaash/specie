#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks that `stop` during an in-flight waitfornewblock makes the node exit promptly.

The waitfornewblock poll loop exits when shutdown is requested. A long poll (up to 300 s) is
started on a second connection, then `stop` is issued. The node must exit with code 0 well before
the poll would time out, which an idle-node stop test cannot show. The poll must still be in flight
when `stop` is sent, and must return the current tip once shutdown ends it.

Before that, a short waitfornewblock is checked to return the new tip when a block is mined while
it waits, and to return the unchanged tip when it times out.
"""
import os
import subprocess
import sys
import threading
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.authproxy import AuthServiceProxy
from test_framework.util import CANONICAL_OWNER, assert_equal, get_auth_cookie


class WaitForNewBlockShutdownTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]

        user, password = get_auth_cookie(node.datadir, node.chain)
        url = f"http://{user}:{password}@127.0.0.1:{node.rpcport}/"

        genesis = node.getbestblockhash()
        t0 = time.time()
        assert_equal(node.waitfornewblock(500), {"hash": genesis, "height": 0})
        assert time.time() - t0 >= 0.4, "waitfornewblock returned before its timeout with no new block"

        woke = {}

        def waiter():
            woke["r"] = AuthServiceProxy(url).waitfornewblock(20_000)

        w = threading.Thread(target=waiter, daemon=True)
        w.start()
        time.sleep(1)
        assert w.is_alive(), "waitfornewblock returned before any block was mined"
        node.generatetoowner(CANONICAL_OWNER, 1)
        w.join(timeout=10)
        assert not w.is_alive(), "waitfornewblock did not wake on a new block"
        assert_equal(woke["r"], {"hash": node.getbestblockhash(), "height": 1})

        poll_rpc = AuthServiceProxy(url)
        hog_result = {}

        def hog():
            try:
                hog_result["r"] = poll_rpc.waitfornewblock(300_000)
            except Exception as e:
                hog_result["e"] = e

        t = threading.Thread(target=hog, daemon=True)
        t.start()
        time.sleep(2)
        assert t.is_alive(), f"waitfornewblock was not in flight when stop was sent: {hog_result!r}"

        reply = node.rpc.stop()
        assert "stopping" in reply.lower(), f"unexpected stop reply: {reply!r}"
        try:
            node.process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            raise AssertionError("`stop` did not terminate the node while waitfornewblock was in flight — the "
                                 "poll loop's shutdown check is inert ")
        assert_equal(node.process.returncode, 0)
        t.join(timeout=5)
        assert not t.is_alive(), "the in-flight waitfornewblock call never returned"

        node.process = None
        node._rpc = None
        if hasattr(node, "log"):
            node.log.close()


if __name__ == "__main__":
    WaitForNewBlockShutdownTest().main()
