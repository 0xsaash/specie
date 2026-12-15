#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_aggproof_no_announcements: aggregate-proof acquisition does not depend on announcements.

The periodic pull sweep is guarantee-bearing: it needs no external event. Announcements only
reset backoff so a pull happens sooner. A node must still ask, and keep asking, when no
announcement ever arrives (an INV can be dropped by a middlebox or never sent).

An implementation that pulls only in response to announcements passes every cooperative test and
then wedges on a network where announcements go missing. The peers here never announce, and
`InvDropper` also ignores announcements sent to it, so no announcement traffic flows either way.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.aggproof import AggproofPeer, InvDropper
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port


class P2PAggproofNoAnnouncementsTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-verifymock=1", "-debug=net", "-aggpulltimeout=3"])
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 10)

        quiet = node.add_p2p_connection(AggproofPeer())
        deaf = node.add_p2p_connection(InvDropper())
        assert_equal(node.getconnectioncount(), 2)

        wait_until(lambda: len(quiet.getdata_agg) + len(deaf.getdata_agg) > 0, timeout=45)
        first = len(quiet.getdata_agg) + len(deaf.getdata_agg)
        print(f"  [sweep] node issued {first} pull(s) with ZERO announcements received — the sweep does not "
              f"wait to be told")

        assert_equal(len(quiet.agg_invs), 0)
        assert_equal(len(deaf.agg_invs), 0)

        wait_until(lambda: len(quiet.getdata_agg) + len(deaf.getdata_agg) > first, timeout=45)
        print(f"  [recurs] pulls continue ({len(quiet.getdata_agg) + len(deaf.getdata_agg)} total) — "
              f"announcements are an optimisation, not a dependency")

        wait_until(lambda: len(quiet.getdata_agg) > 0 and len(deaf.getdata_agg) > 0, timeout=60)
        print(f"  [rotation] both peers were asked (quiet={len(quiet.getdata_agg)}, deaf={len(deaf.getdata_agg)})")

        assert quiet.is_connected and deaf.is_connected, \
            "a peer that never announces is not misbehaving and must not be punished"
        print("p2p_aggproof_no_announcements OK: the node acquires by sweeping, not by being told; "
              "announcement loss costs latency, never liveness")


if __name__ == "__main__":
    P2PAggproofNoAnnouncementsTest().main()
