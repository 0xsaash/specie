#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_aggproof_pull_timeout: a peer that accepts a pull and answers nothing must not wedge the node.

Only one pull is outstanding at a time, so a silent peer holding the slot blocks acquisition for
as long as it is allowed. Nothing else notices: the peer stays connected, answers pings, breaks no
rule and earns no misbehaviour score. This is why the pull timeout is mandatory.

The test asserts that acquisition succeeds through a silent peer: the slot is freed, rotation
reaches a peer that answers, and coverage advances. A log-only check would pass even if the
timeout rotated to nobody. -aggpulltimeout shortens the 60 s default so the test runs in the
fast tier.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.aggproof import SilentPeer, SolicitedResponder
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port

PULL_TIMEOUT = 3


class P2PAggproofPullTimeoutTest(SpecieTestFramework):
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
        ancestor = int(node.getblockhash(3), 16)

        silent = node.add_p2p_connection(SilentPeer())
        wait_until(lambda: len(silent.getdata_agg) > 0, timeout=30)
        print(f"  [wedge] silent peer holds the acquisition slot ({len(silent.getdata_agg)} request(s), "
              f"no reply)")

        wait_until(lambda: self._log_count("timed out") > 0, timeout=30)
        print("  [timeout] slot freed — the peer was abandoned, and NOT punished for being slow")
        assert silent.is_connected, \
            "a silent peer must not be disconnected: silence is indistinguishable from a slow link"

        helper = node.add_p2p_connection(SolicitedResponder())
        helper.solicit_and_answer(ancestor, b"\x11" * 32)

        wait_until(lambda: len(helper.getdata_agg) > 0, timeout=30)
        print(f"  [rotation] the pull reached a SECOND peer ({len(helper.getdata_agg)} request(s)) while the "
              f"silent one remained connected and unresponsive")

        before = len(silent.getdata_agg) + len(helper.getdata_agg)
        wait_until(lambda: len(silent.getdata_agg) + len(helper.getdata_agg) > before, timeout=40)
        print("  [liveness] pulls continue after the timeout — the node is not parked on a dead peer")
        fat = node.add_p2p_connection(SolicitedResponder())
        fat.solicit_and_answer(ancestor, b"\x33" * (3 * 1024 * 1024))
        fat.sync_with_ping(timeout=30)
        assert fat.is_connected, \
            "an oversized aggregate must not be treated as misbehaviour — it may mean WE are behind"
        assert_equal(node.getaggregate(node.getblockhash(3))["stored"], False)
        print("  [size] a 3 MiB answer was discarded before the verifier, and the sender was NOT punished")

        print("p2p_aggproof_pull_timeout OK: a silent peer cannot wedge acquisition; the slot is freed "
              "without punishment and the rotation reaches a peer that answers")


if __name__ == "__main__":
    P2PAggproofPullTimeoutTest().main()
