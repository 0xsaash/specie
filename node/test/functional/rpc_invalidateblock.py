#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks the invalidateblock and reconsiderblock RPC pair.
Invalidating a mid-chain block rolls the tip back to its parent and leaves the block known
(queryable, confirmations -1); a divergent fork can then be mined.
reconsiderblock clears the failed marks and re-activates the heavier original branch.
getchaintips reports the invalidated branch as "invalid" and, after reconsider, the abandoned fork
as "valid-fork". Invalidating an unknown hash or genesis, and reconsidering an unknown hash, are
refused with -5; a malformed hash with -8.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import assert_equal, assert_greater_than, assert_not_equal, assert_raises_rpc_error

OWNER_A = "01" + "0" * 94
OWNER_B = "02" + "0" * 94


class InvalidateBlockTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]

        node.generatetoowner(OWNER_A, 5)
        assert_equal(node.getblockcount(), 5)
        h2 = node.getblockhash(2)
        h3 = node.getblockhash(3)
        tip5 = node.getbestblockhash()

        assert node.invalidateblock(h3) is None
        assert_equal(node.getblockcount(), 2)
        assert_equal(node.getbestblockhash(), h2)

        assert_equal(node.getblock(h3)["confirmations"], -1)
        assert_equal(node.getblock(tip5)["confirmations"], -1)
        assert_not_equal(node.getbestblockhash(), tip5)
        assert_equal(sorted(node.getchaintips(), key=lambda t: t["height"]),
                     [{"height": 2, "hash": h2, "branchlen": 0, "status": "active"},
                      {"height": 5, "hash": tip5, "branchlen": 3, "status": "invalid"}])

        node.generatetoowner(OWNER_B, 1)
        assert_equal(node.getblockcount(), 3)
        new_h3 = node.getblockhash(3)
        assert_not_equal(new_h3, h3)
        assert_equal(node.getblock(new_h3)["previousblockhash"], h2)

        assert node.reconsiderblock(h3) is None
        assert_equal(node.getblockcount(), 5)
        assert_equal(node.getbestblockhash(), tip5)
        assert_equal(node.getblockhash(3), h3)
        assert_equal(node.getblock(h3)["confirmations"], 3)
        assert_equal(node.getblock(new_h3)["confirmations"], -1)
        assert_equal(sorted(node.getchaintips(), key=lambda t: t["height"]),
                     [{"height": 3, "hash": new_h3, "branchlen": 1, "status": "valid-fork"},
                      {"height": 5, "hash": tip5, "branchlen": 0, "status": "active"}])

        assert_raises_rpc_error(-5, "Block not found", node.invalidateblock, "00" * 32)
        genesis = node.getblockhash(0)
        assert_raises_rpc_error(-5, "genesis", node.invalidateblock, genesis)
        assert_raises_rpc_error(-5, "Block not found", node.reconsiderblock, "00" * 32)
        assert_raises_rpc_error(-8, "32-byte hex", node.invalidateblock, "xyz")
        assert_equal(node.getbestblockhash(), tip5)
        assert_equal(node.getblockcount(), 5)


if __name__ == "__main__":
    InvalidateBlockTest().main()
