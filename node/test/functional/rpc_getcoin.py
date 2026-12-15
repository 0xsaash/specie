#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks that the getcoin RPC tracks state-tree membership across a coin's lifecycle.
There is no UTXO set: a coin is live when its commitment is a member of the state tree R.
The test walks one coin: absent before mint, immature, live after maturity, then spent once
its spend is mined, while the spend's output becomes live in the same block.
Commitments use the canonical Poseidon2 commitment (wots.commit). A commitment that is not exactly
48 bytes of hex is refused with -8.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework import wots
from test_framework.miniwallet import realized_fee, sec_fee, vsize, F_FEE
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_raises_rpc_error

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")
OUT_SALT = bytes([0x42]) + bytes(47)


def _live(node, commitment_hex):
    return node.getcoin(commitment_hex)["live"]


class GetCoinTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        owner = bytes.fromhex(fx["owner"])
        coin1 = wots.commit(fx["coin1_amount"], owner, bytes.fromhex(fx["coin1_salt"])).hex()
        out_amount = fx["coin1_amount"] - realized_fee(F_FEE, vsize(1, 1, 1)) - sec_fee(0, fx["coin1_amount"])
        out = wots.commit(out_amount, owner, OUT_SALT).hex()

        assert_equal(_live(node, coin1), False)
        assert_equal(_live(node, out), False)
        for bad in (coin1[:-2], coin1 + "00"):
            assert_raises_rpc_error(-8, "commitment must be 48 bytes", node.getcoin, bad)
        for bad in ("zz" * 48, ""):
            assert_raises_rpc_error(-8, "must be hexadecimal", node.getcoin, bad)

        node.generatetoowner(fx["owner"], 1)
        assert_equal(_live(node, coin1), False)

        node.generatetoowner(fx["owner"], COINBASE_MATURITY)
        assert_equal(_live(node, coin1), True)
        assert_equal(_live(node, out), False)

        txid = node.sendrawtransaction(fx["spend"])
        node.generateblock(fx["owner"], [txid])
        assert_equal(node.getrawmempool(), [])
        assert_equal(_live(node, coin1), False)
        assert_equal(_live(node, out), True)


if __name__ == "__main__":
    GetCoinTest().main()
