#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a 2-input / 2-output transaction relays, mines, and updates the state tree.

Spends two matured coinbases to two new outputs in one transaction (MAX_INPUTS=4, MAX_OUTPUTS=2).
Each input carries its own XMSS-root signature (7192 B) over the shared transaction digest.
The spend is accepted and mined, and the state-tree delta is exact: both inputs leave and both
outputs enter.
Also checks that each input reports its leaf_index. Replays the committed `multi` fixture, which is
signed offline.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework import wots
from test_framework.miniwallet import realized_fee, sec_fee, vsize, F_FEE
from test_framework.util import COINBASE_MATURITY, assert_equal

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")
SALT_M1 = bytes([0x51]) + bytes(47)
SALT_M2 = bytes([0x52]) + bytes(47)
OUT_DELTA = 1000


def _live(node, c):
    return node.getcoin(c)["live"]


class TxMultiTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 2 + COINBASE_MATURITY)
        owner = bytes.fromhex(fx["owner"])
        coin1 = wots.commit(fx["coin1_amount"], owner, bytes.fromhex(fx["coin1_salt"])).hex()
        coin2 = wots.commit(fx["coin2_amount"], owner, bytes.fromhex(fx["coin2_salt"])).hex()
        out1 = wots.commit(fx["coin1_amount"] - OUT_DELTA, owner, SALT_M1).hex()
        sum_in = fx["coin1_amount"] + fx["coin2_amount"]
        realized = realized_fee(F_FEE, vsize(1, 2, 2))
        sec = sec_fee(0, sum_in)
        out2_amount = sum_in - (fx["coin1_amount"] - OUT_DELTA) - realized - sec
        out2 = wots.commit(out2_amount, owner, SALT_M2).hex()

        assert_equal(_live(node, coin1), True)
        assert_equal(_live(node, coin2), True)

        assert_equal(node.testmempoolaccept([fx["multi"]])[0]["allowed"], True)
        txid = node.sendrawtransaction(fx["multi"])
        assert_equal(txid, fx["multi_txid"])
        assert_equal(node.getrawmempool(), [txid])

        node.generateblock(fx["owner"], [txid])
        assert_equal(node.getrawmempool(), [])
        assert_equal(_live(node, coin1), False)
        assert_equal(_live(node, coin2), False)
        assert_equal(_live(node, out1), True)
        assert_equal(_live(node, out2), True)

        blk = node.getblock(node.getbestblockhash(), 2)
        spend_tx = [t for t in blk["tx"] if t.get("txid") == txid]
        assert_equal(len(spend_tx), 1)
        assert_equal(len(blk["tx"]), 1)
        vin = spend_tx[0]["vin"]
        assert_equal(len(vin), 2)
        # leaf_index sits after the 6404-B prefix and 768-B auth path (offset 7172); a wrong offset
        # would yield a plausible u32 from the auth path, so the value is asserted, not just the key.
        for k, i in enumerate(vin):
            assert "leaf_index" in i, f"vin[{k}] has no leaf_index — the wallet's restore fence stays inert"
            assert_equal(i["leaf_index"], 0)
        print(f"  [leaf_index] both inputs report leaf_index=0, parsed from the 7192-B XMSS sig")


if __name__ == "__main__":
    TxMultiTest().main()
