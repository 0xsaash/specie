#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a node reorgs onto a peer's heavier, genuinely divergent chain over real P2P.

Two daemons mine competing chains to different owners, so the chains diverge from height 1
(regtest mining is deterministic, so same-owner chains would only share a prefix). On connect the
node with the shorter chain disconnects its own blocks and adopts the heavier chain; both nodes
converge on the heavier tip.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import assert_equal, assert_not_equal

OWNER_A = "01" + "0" * 94
OWNER_B = "02" + "0" * 94


class ReorgTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

    def run_test(self):
        n0, n1 = self.nodes

        n0.generatetoowner(OWNER_A, 3)
        n1.generatetoowner(OWNER_B, 6)
        a_tip = n0.getbestblockhash()
        b_tip = n1.getbestblockhash()
        a_hashes = [n0.getblockhash(h) for h in range(0, 4)]
        b_hashes = [n1.getblockhash(h) for h in range(0, 7)]
        assert_equal(a_hashes[0], b_hashes[0])
        assert_not_equal(a_tip, b_tip)
        assert_not_equal(n0.getblockhash(1), n1.getblockhash(1))

        self.connect_nodes(0, 1)
        self.sync_blocks(timeout=60)

        assert_equal(n0.getbestblockhash(), b_tip)
        assert_equal(n1.getbestblockhash(), b_tip)
        assert_equal(n0.getblockcount(), 6)

        for h in range(1, 7):
            assert_equal(n0.getblockhash(h), n1.getblockhash(h))
            assert_equal(n0.getblockhash(h), b_hashes[h])
        assert_not_equal(n0.getblockhash(1), a_tip)
        for h in range(1, 4):
            assert_equal(n0.getblock(a_hashes[h])["confirmations"], -1)
            assert_not_equal(n0.getblockhash(h), a_hashes[h])
        assert_equal(n0.getblock(n0.getblockhash(1), 2)["coinbase"][0]["owner"], OWNER_B)
        assert_equal(n1.getblock(b_tip)["confirmations"], 1)
        assert_equal(n0.getblockchaininfo()["chainwork"], n1.getblockchaininfo()["chainwork"])


if __name__ == "__main__":
    ReorgTest().main()
