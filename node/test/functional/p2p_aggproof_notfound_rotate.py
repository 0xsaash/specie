#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_aggproof_notfound_rotate: a peer that answers NOTFOUND frees the pull slot on the reply.

Sibling to p2p_aggproof_pull_timeout, which covers a silent peer whose slot is freed only by the
pull timeout. Here the peer answers NOTFOUND(MSG_AGGPROOF), the honest reply of an empty store
during initial sync. That answer is immediate, so waiting out the timeout before rotating to the
next peer would slow acquisition to timeout-length cycles.

The observable is the absence of a timeout: the "timed out" log line must never fire for a
NOTFOUND peer, although the node asked, took the slot, and (after backoff) asked again. The test
asserts the node asked, no timeout fired, the peer was not punished, and pulling continued.
-aggpulltimeout shortens the 60 s default so the no-timeout window is cheap to prove.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.aggproof import NotFoundPeer
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port

PULL_TIMEOUT = 3


class P2PAggproofNotFoundRotateTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-verifymock=1", "-debug=net", f"-aggpulltimeout={PULL_TIMEOUT}"])
        self.nodes.append(node)

    def _log_count(self, needle):
        path = os.path.join(self.nodes[0].datadir, "regtest", "debug.log")
        if not os.path.exists(path):
            path = os.path.join(self.nodes[0].datadir, "debug.log")
        with open(path, "r", errors="replace") as f:
            return sum(1 for line in f if needle in line)

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 10)

        empty = node.add_p2p_connection(NotFoundPeer())
        wait_until(lambda: len(empty.getdata_agg) > 0, timeout=30)
        asked_first = len(empty.getdata_agg)
        print(f"  [ask] the node took the slot and the peer answered NOTFOUND ({asked_first} request(s))")

        wait_until(lambda: len(empty.getdata_agg) > asked_first, timeout=40)
        print(f"  [rotate] the node asked again after the NOTFOUND ({len(empty.getdata_agg)} total) — the "
              f"slot was freed, so pulling continued")

        assert_equal(self._log_count("timed out"), 0)
        print("  [no-timeout] the slot was freed by the REPLY, not the timeout — no 'timed out' ever fired")

        assert empty.is_connected, \
            "a peer that answers NOTFOUND must not be disconnected: 'I retain nothing' is not misbehaviour"
        print("  [no-penalty] the peer stayed connected — a negative answer is not a strike")

        print("p2p_aggproof_notfound_rotate OK: NOTFOUND(MSG_AGGPROOF) frees the pull slot on the reply, "
              "the node keeps pulling, and the honest empty peer is never timed out or punished")


if __name__ == "__main__":
    P2PAggproofNotFoundRotateTest().main()
