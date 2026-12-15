#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: mine real Blake3 PoW blocks through the testnet ASERT activation.
The anchor is height 1; heights 0, 1 and 2 use the initial target and height 3 is the first
ASERT-adjusted block. Its target may still sit at the powLimit, because slow real mining cannot
lower difficulty below that limit. The deterministic ASERT transition is covered by
consensus_graft_difficulty_tests.
The RPC comes up before -mine finishes, so the test polls getblockcount rather than relying on
node start blocking; real PoW can exceed the RPC-connect timeout. It uses a single node, since
multi-node concurrent testnet mining is a separate scenario.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import rpc_port, p2p_port, assert_equal, wait_until

MINE_TO = 3
MINE_TIMEOUT = 3600


class TestnetAsertTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        dd = os.path.join(self.tmpdir, "node0")
        node = TestNode(0, dd, rpc_port(0), p2p_port(0), chain="test")
        node.start([f"-mine={MINE_TO}"], rpc_timeout=MINE_TIMEOUT)
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        wait_until(lambda: node.getblockcount() == MINE_TO, timeout=MINE_TIMEOUT)
        assert_equal(node.getblockcount(), MINE_TO)

        rows = []
        for h in range(0, MINE_TO + 1):
            hdr = node.getblockheader(node.getblockhash(h))
            rows.append((h, hdr["bits"], float(hdr["difficulty"])))
            print(f"    h={h} bits={hdr['bits']} diff={hdr['difficulty']:.4e}")

        assert_equal(rows[0][1], rows[1][1])
        assert_equal(rows[1][1], rows[2][1])
        assert rows[3][2] >= rows[2][2], "difficulty cannot fall below the initial powLimit"

        print("feature_testnet_asert OK: real Blake3 PoW testnet mining through ASERT activation")


if __name__ == "__main__":
    TestnetAsertTest().main()
