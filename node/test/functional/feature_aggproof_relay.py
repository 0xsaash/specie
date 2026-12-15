#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""feature_aggproof_relay: a verifier-only peer acquires a producer's aggregate through P2P relay.

Node 0 mines with a mock prover and produces aggregates; node 1 only verifies (-verifymock).
The test checks that node 1 syncs the blocks, reports an unknown aggregate as not stored, then
verifies and stores the aggregate relayed from node 0 and advances its coverage height.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port

AGG_LAG = 6


class AggproofRelayTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

    def setup_nodes(self):
        n0 = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        n0.start(["-provemock=1"])
        self.nodes.append(n0)
        n1 = TestNode(1, os.path.join(self.tmpdir, "node1"), rpc_port(1), p2p_port(1))
        n1.start(["-verifymock=1"])
        self.nodes.append(n1)

    def run_test(self):
        n0, n1 = self.nodes
        self.connect_nodes(0, 1)

        base = AGG_LAG + 2
        n0.generatetoowner(CANONICAL_OWNER, base)
        self.sync_blocks(timeout=60)
        assert_equal(n1.getblockcount(), base)
        print(f"  [sync] node1 synced the chain to height {base} (blocks only; produces no aggregates)")

        wait_until(lambda: n0.getaggregate(n0.getblockhash(base))["stored"], timeout=90)

        never = "ff" * 32
        assert_equal(n1.getaggregate(never)["stored"], False)

        wait_until(lambda: n1.getaggproofinfo()["coverage_height"] == base, timeout=90)
        covered = n1.getaggproofinfo()["coverage_height"]
        got = n1.getaggregate(n1.getblockhash(covered))
        assert_equal(got["stored"], True)
        assert_equal(got["size"], 32)
        # Every aggregate node1 holds is byte-identical to the producer's copy.
        held = []
        for h in range(0, base + 1):
            bh = n0.getblockhash(h)
            if n1.getaggregate(bh)["stored"]:
                held.append(h)
                assert_equal(n1.getaggregatebytes(bh), n0.getaggregatebytes(bh))
        assert base in held, held
        ap1 = n1.getaggproofinfo()
        assert_equal(ap1["proving"], False)
        assert_equal(ap1["own_production_height"], -1)
        assert_equal(ap1["frontier_aggregate_bytes"], 32)
        print(f"  [relay] node1 holds aggregates at heights {held}, each equal to node0's bytes")


if __name__ == "__main__":
    AggproofRelayTest().main()
