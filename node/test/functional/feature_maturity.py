#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a coinbase is unspendable until it matures (regtest maturity is 8 blocks).

A coinbase minted at height h sits in the coinbase-maturity ring and joins the live state only
once the tip reaches h + 8. The test replays the committed tx-relay fixture, a signed spend of
the height-1 coinbase. It is rejected while immature (tip 8) and accepted once a further block
matures the coinbase (tip 9). getcoin pins the same edge on the coin state: the height-1 coinbase
is not live at tips 1, 7 and 8 and is live at tip 9, while the height-2 coinbase turns live at 10.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework import wots
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_raises_rpc_error

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")



class MaturityTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]

        assert_equal(COINBASE_MATURITY, 8)
        owner = bytes.fromhex(fx["owner"])
        coin1 = wots.commit(fx["coin1_amount"], owner, bytes.fromhex(fx["coin1_salt"])).hex()
        coin2 = wots.commit(fx["coin2_amount"], owner, bytes.fromhex(fx["coin2_salt"])).hex()

        node.generatetoowner(fx["owner"], 1)
        assert_equal(node.getcoin(coin1)["live"], False)
        node.generatetoowner(fx["owner"], COINBASE_MATURITY - 2)
        assert_equal(node.getblockcount(), COINBASE_MATURITY - 1)
        assert_equal(node.getcoin(coin1)["live"], False)
        node.generatetoowner(fx["owner"], 1)
        assert_equal(node.getblockcount(), COINBASE_MATURITY)
        assert_equal(node.getcoin(coin1)["live"], False)
        res = node.testmempoolaccept([fx["spend"]])[0]
        assert_equal(res["allowed"], False)
        assert_equal(res["reject-reason"], "missing-inputs")
        assert_raises_rpc_error(-26, "missing-or-spent-input", node.sendrawtransaction, fx["spend"])
        assert_equal(node.getrawmempool(), [])

        node.generatetoowner(fx["owner"], 1)
        assert_equal(node.getblockcount(), 1 + COINBASE_MATURITY)
        assert_equal(node.getcoin(coin1)["live"], True)
        assert_equal(node.getcoin(coin2)["live"], False)
        assert_equal(node.testmempoolaccept([fx["spend"]])[0]["allowed"], True)
        txid = node.sendrawtransaction(fx["spend"])
        assert_equal(txid, fx["spend_txid"])
        assert_equal(node.getrawmempool(), [txid])

        node.generatetoowner(fx["owner"], 1)
        assert_equal(node.getcoin(coin2)["live"], True)


if __name__ == "__main__":
    MaturityTest().main()
