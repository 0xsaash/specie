#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: end-to-end mining smoke test on a regtest node.
Mines blocks with generatetoowner over RPC, checks that the chain advances and the query
RPCs agree, and that the chain survives a node restart (rebuilt from the block database).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_not_equal


class MiningTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]

        assert_equal(node.getblockcount(), 0)
        info = node.getblockchaininfo()
        assert_equal(info["chain"], "regtest")
        assert_equal(info["blocks"], 0)
        genesis_tip = node.getbestblockhash()

        result = node.generatetoowner(CANONICAL_OWNER, 5)
        hashes = result["blocks"]
        assert_equal(len(hashes), 5)
        assert_equal(result["height"], 5)
        assert_equal(node.getblockcount(), 5)
        assert_equal(node.getbestblockhash(), hashes[-1])
        assert_not_equal(node.getbestblockhash(), genesis_tip)
        assert_equal(len(set(hashes)), 5)
        prev = genesis_tip
        for h, bh in enumerate(hashes, start=1):
            assert_equal(node.getblockhash(h), bh)
            blk = node.getblock(bh, 2)
            assert_equal((blk["height"], blk["previousblockhash"]), (h, prev))
            assert_equal([(c["owner"], c["amount"]) for c in blk["coinbase"]], [(CANONICAL_OWNER, 50000000)])
            assert_equal(blk["tx"], [])
            prev = bh

        assert_equal(node.getblockhash(5), hashes[-1])
        assert_equal(node.getblockhash(1), hashes[0])
        hdr = node.getblockheader(hashes[-1])
        assert_equal(hdr["height"], 5)
        assert_equal(hdr["previousblockhash"], hashes[-2])

        more = node.generatetoowner(CANONICAL_OWNER, 1)["blocks"]
        assert_equal(node.getblockcount(), 6)
        assert_equal(node.getbestblockhash(), more[0])
        tip6 = node.getbestblockhash()

        self.restart_node(0)
        assert_equal(node.getblockcount(), 6)
        assert_equal(node.getbestblockhash(), tip6)
        assert_equal(node.getblockhash(6), tip6)


if __name__ == "__main__":
    MiningTest().main()
