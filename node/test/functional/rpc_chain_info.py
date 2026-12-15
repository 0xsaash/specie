#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""rpc_chain_info: the chain-info RPCs agree with each other after mining a short chain.

getblockchaininfo, getmininginfo, getchaintips, getchaintxstats, getblockstats and getdifficulty
must report the same height, tip hash and difficulty, with the counts pinned to exact values for a
chain of N coinbase-only blocks (txcount counts every coinbase including genesis). Also checks that getdeploymentinfo validates
its block hash argument and reports that block's own height, rejecting unknown hashes.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_greater_than, assert_raises_rpc_error


class ChainInfoTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        N = 5
        node.generatetoowner(CANONICAL_OWNER, N)
        tip = node.getbestblockhash()

        bci = node.getblockchaininfo()
        assert_equal(bci["blocks"], N)
        assert_equal(bci["bestblockhash"], tip)
        assert_equal(bci["chain"], "regtest")
        assert_equal(bci["headers"], N)
        assert_equal(bci["bits"], "207fffff")
        assert_equal(bci["initialblockdownload"], False)

        mi = node.getmininginfo()
        assert_equal(mi["blocks"], N)
        assert_equal(mi["pooledtx"], 0)

        tips = node.getchaintips()
        assert_equal(tips, [{"height": N, "hash": tip, "branchlen": 0, "status": "active"}])

        cts = node.getchaintxstats()
        assert_equal(cts["window_final_block_hash"], tip)
        assert_equal(cts["txcount"], N + 1)
        assert_equal(cts["window_final_block_height"], N)

        bs_h = node.getblockstats(N)
        bs_hash = node.getblockstats(tip)
        assert_equal(bs_h["height"], N)
        assert_equal(bs_h["blockhash"], tip)
        assert_equal(bs_h, bs_hash)
        assert_equal((bs_h["txs"], bs_h["ins"], bs_h["outs"], bs_h["subsidy"], bs_h["totalfee"]),
                     (1, 0, 1, 50_000_000, 0))
        assert_equal(node.getblockstats(1)["blockhash"], node.getblockhash(1))

        assert_equal(node.getdifficulty(), bci["difficulty"])
        assert_equal(node.getdifficulty(), mi["difficulty"])

        di_tip = node.getdeploymentinfo()
        assert_equal(di_tip["hash"], tip)
        assert_equal(di_tip["height"], N)
        h1 = node.getblockhash(1)
        di_1 = node.getdeploymentinfo(h1)
        assert_equal(di_1["hash"], h1)
        assert_equal(di_1["height"], 1)
        bogus = "de" * 32
        assert_raises_rpc_error(-5, "Block not found", node.getdeploymentinfo, bogus)


if __name__ == "__main__":
    ChainInfoTest().main()
