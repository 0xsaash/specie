#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Aggregate proofs propagate across a relay hop, and a node without a verifier abstains.

Topology: n0 - n1 - n2 in a line (n2 has no link to n0), plus n0 - n3.
  n0 producer (-provemock): mines, produces and announces aggregates.
  n1 relay (-verifymock): verifies, stores and re-announces them.
  n2 relay (-verifymock): can only learn an aggregate through n1 (multi-hop propagation).
     It gets the tip aggregate either from n1's re-announce or, if that arrives before n2 has
     the block, from its own later pull from n1; this test does not tell the two apart.
  n3 plain node: ignores aggregate announcements, syncs blocks by re-execution, never stores
     an aggregate, and is not disconnected (it abstains rather than misbehaves).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port

AGG_LAG = 6


class AggproofRelayMultihopTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 4

    def setup_nodes(self):
        args = ["-provemock=1", "-verifymock=1", "-verifymock=1", None]
        for i, a in enumerate(args):
            node = TestNode(i, os.path.join(self.tmpdir, f"node{i}"), rpc_port(i), p2p_port(i))
            node.start([a] if a else [])
            self.nodes.append(node)

    def run_test(self):
        n0, n1, n2, n3 = self.nodes
        self.connect_nodes(0, 1)
        self.connect_nodes(1, 2)
        self.connect_nodes(0, 3)

        base = AGG_LAG + 2
        n0.generatetoowner(CANONICAL_OWNER, base)
        self.sync_blocks(timeout=60)
        for nd in (n1, n2, n3):
            assert_equal(nd.getblockcount(), base)

        bh = n0.getblockhash(base)
        assert n0.getaggregate(bh)["stored"], "producer holds its own aggregate"

        n0.generatetoowner(CANONICAL_OWNER, AGG_LAG + 1)
        self.sync_blocks(timeout=60)

        tip_h = base + AGG_LAG + 1
        assert_equal(n0.getblockcount(), tip_h)
        # n2 is linked to n1 only, so anything it holds came through n1.
        assert_equal(n2.getconnectioncount(), 1)
        assert_equal(n3.getconnectioncount(), 1)
        wait_until(lambda: n2.getaggproofinfo()["coverage_height"] == tip_h, timeout=120)
        assert_equal(n1.getaggproofinfo()["coverage_height"], tip_h)
        print(f"  [multihop] n2 reached aggregate coverage {n2.getaggproofinfo()['coverage_height']} via n1")

        # Every aggregate a relay holds equals the producer's bytes; the tip's is held by both relays.
        tip_hash = n0.getblockhash(tip_h)
        for nd in (n1, n2):
            assert_equal(nd.getaggregate(tip_hash)["stored"], True)
            for h in range(0, tip_h + 1):
                bh = n0.getblockhash(h)
                if nd.getaggregate(bh)["stored"]:
                    assert_equal(nd.getaggregatebytes(bh), n0.getaggregatebytes(bh))

        assert_equal(n3.getaggproofinfo()["coverage_height"], -1)
        for h in range(0, tip_h + 1):
            assert_equal(n3.getaggregate(n0.getblockhash(h))["stored"], False)
        assert_equal(n3.getblockcount(), tip_h)
        assert n3.getconnectioncount() >= 1, "the abstaining node stays connected (no disconnect)"
        print("  [abstain] n3 (no verifier) ignored the announcement, stored nothing, stayed connected")
        print("aggproof_relay_multihop OK: aggregates forward across a relay hop; a no-verifier node abstains")


if __name__ == "__main__":
    AggproofRelayMultihopTest().main()
