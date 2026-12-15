#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_3node_net: three specied nodes propagate blocks across hops on a line topology.

Topology: node0 <-> node1 <-> node2, with no direct link between node0 and node2. node0 mines
and node2 learns the blocks only by relay through node1; then node2 mines and the chain
propagates back the other way.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import assert_equal, CANONICAL_OWNER


class ThreeNodeNetTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 3

    def run_test(self):
        n0, n1, n2 = self.nodes

        self.connect_nodes(0, 1)
        self.connect_nodes(1, 2)

        from test_framework.util import wait_until
        wait_until(lambda: len(n0.getpeerinfo()) >= 1 and len(n2.getpeerinfo()) >= 1, timeout=20)
        assert_equal(len(n1.getpeerinfo()) >= 2, True)
        self.log_tips("connected")

        n0.generatetoowner(CANONICAL_OWNER, 5)
        self.sync_blocks(timeout=60)
        tip = n0.getbestblockhash()
        assert_equal(n1.getbestblockhash(), tip)
        assert_equal(n2.getbestblockhash(), tip)
        assert_equal(n2.getblockcount(), 5)
        self.log_tips("after node0 mined 5 (relayed 0->1->2)")

        n2.generatetoowner(CANONICAL_OWNER, 3)
        self.sync_blocks(timeout=60)
        tip2 = n2.getbestblockhash()
        assert_equal(n0.getbestblockhash(), tip2)
        assert_equal(n0.getblockcount(), 8)
        self.log_tips("after node2 mined 3 (relayed 2->1->0)")

        print("p2p_3node_net OK: 3 specied nodes synced over a line topology (multi-hop block relay both ways)")

    def log_tips(self, label):
        h = [n.getblockcount() for n in self.nodes]
        print(f"  [{label}] heights = node0:{h[0]} node1:{h[1]} node2:{h[2]}")


if __name__ == "__main__":
    ThreeNodeNetTest().main()
