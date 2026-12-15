#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks the coinbase emission rule end to end over RPC on a real regtest node.
Every coinbase must pay exactly emission(height) to the named owner; in era 0 that is the constant
initial subsidy. The test cross-checks getblock's coinbase against getblocktemplate's coinbasevalue
and the constants published by getblockchaininfo (subsidy, units per coin, max block bytes).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_greater_than


class EmissionTest(SpecieTestFramework):
    def run_test(self):
        node = self.nodes[0]
        info = node.getblockchaininfo()
        subsidy = info["initial_subsidy"]
        assert_equal(subsidy, 50000000)
        assert_greater_than(info["subsidy_halving_interval"], 0)
        assert_equal(info["subsidy_halving_interval"], 210000)
        assert_equal(info["units_per_coin"], 1000000)
        assert_equal(info["max_block_bytes"], 33488896)

        t = node.getblocktemplate(CANONICAL_OWNER)
        assert_equal(t["height"], 1)
        assert_equal(t["coinbasevalue"], subsidy)

        node.generatetoowner(CANONICAL_OWNER, 3)
        for h in (1, 2, 3):
            blk = node.getblock(node.getblockhash(h), 2)
            cb = blk["coinbase"]
            assert_equal(len(cb), 1)
            assert_equal(cb[0]["amount"], subsidy)
            assert_equal(cb[0]["owner"], CANONICAL_OWNER)
            assert_equal(blk["tx"], [])
            assert_equal(blk["nTx"], 1)

        assert_equal(node.getblocktemplate(CANONICAL_OWNER)["coinbasevalue"], subsidy)
        assert_equal(node.getblocktemplate(CANONICAL_OWNER)["height"], 4)


if __name__ == "__main__":
    EmissionTest().main()
