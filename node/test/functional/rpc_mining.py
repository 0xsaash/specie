#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test that getmininginfo agrees with the node's other views of the chain.
Blocks, difficulty, network hash rate, pooled transaction count and chain name must match
getblockcount, getdifficulty, getnetworkhashps and the mempool size. getnetworkhashps must also
accept an nblocks argument.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_greater_than


FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")


class MiningRpcTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)

        mi = node.getmininginfo()
        assert_equal(mi["blocks"], node.getblockcount())
        assert_equal(mi["chain"], "regtest")
        assert_equal(mi["difficulty"], node.getdifficulty())
        assert_equal(mi["networkhashps"], node.getnetworkhashps())
        assert_equal(mi["pooledtx"], 0)
        assert_greater_than(mi["networkhashps"], 0)

        assert_greater_than(node.getnetworkhashps(1), 0)

        assert_equal(mi["blocks"], 1 + COINBASE_MATURITY)
        assert_equal(mi["bits"], "207fffff")

        txid = node.sendrawtransaction(fx["spend"])
        assert_equal(node.getmininginfo()["pooledtx"], 1)
        assert_equal(node.getmininginfo()["blocks"], node.getblockcount())
        node.generateblock(fx["owner"], [txid])
        mi = node.getmininginfo()
        assert_equal((mi["pooledtx"], mi["blocks"]), (0, 2 + COINBASE_MATURITY))


if __name__ == "__main__":
    MiningRpcTest().main()
