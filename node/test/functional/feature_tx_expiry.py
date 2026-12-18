#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: native transaction expiry is enforced end to end on a real node (def:txexpiry).

A spend is admissible to the mempool only with enough expiry headroom (expiry_height >= tip + 6),
and the coinbase sentinel expiry_height == 0 is never valid on a real transaction. The test probes
the exact boundary with testmempoolaccept (which does not mutate the pool) and checks that
sendrawtransaction fails with RPC error -26 and the stable token "tx-expired", which wallets rely on.
It then pools spends expiring at tip+6 and tip+7, advances six blocks, and checks only the tip+6
spend left the pool, while the tip+7 spend stays minable in the block at its expiry height.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import (COINBASE_MATURITY, JSONRPCException, assert_equal, assert_raises_rpc_error,
                                 rpc_port, p2p_port)
from test_framework import wots
from test_framework.miniwallet import MiniWallet, Coin

SEED = bytes([0x22 + i for i in range(48)])


class TxExpiryTest(SpecieTestFramework):
    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start([])
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        signer = wots.Signer(SEED)
        w = MiniWallet(signer)
        node.generatetoowner(signer.owner.hex(), 3 + COINBASE_MATURITY)
        coin1 = w.coinbase_from_block(node, 1)
        coin2 = w.coinbase_from_block(node, 2)
        coin3 = w.coinbase_from_block(node, 3)
        out = Coin(coin1.amount - 1000, signer.owner, bytes([0x42]) + bytes(47))
        out2 = Coin(coin2.amount - 1000, signer.owner, bytes([0x43]) + bytes(47))
        out3 = Coin(coin3.amount - 1000, signer.owner, bytes([0x44]) + bytes(47))
        tip = node.getblockcount()

        def accept(expiry):
            txhex, _ = w.build_spend([coin1], [out], expiry=expiry)
            return node.testmempoolaccept([txhex])[0]

        MIN_ADMISSION_EXPIRY = 6
        assert_equal(accept(tip + 100)["allowed"], True)
        assert_equal(accept(tip + MIN_ADMISSION_EXPIRY)["allowed"], True)
        r_short = accept(tip + MIN_ADMISSION_EXPIRY - 1)
        assert_equal(r_short["allowed"], False)
        assert_equal(r_short["reject-reason"], "tx-expired")
        r_next = accept(tip + 1)
        assert_equal(r_next["allowed"], False)
        assert_equal(r_next["reject-reason"], "tx-expired")
        r = accept(tip)
        assert_equal(r["allowed"], False)
        assert_equal(r["reject-reason"], "tx-expired")
        r0 = accept(0)
        assert_equal(r0["allowed"], False)
        assert_equal(r0["reject-reason"], "tx-expired")

        expired_hex, _ = w.build_spend([coin1], [out], expiry=tip)
        assert_raises_rpc_error(-26, "tx-expired", node.sendrawtransaction, expired_hex)
        try:
            node.sendrawtransaction(expired_hex)
            raise AssertionError("expired spend accepted")
        except JSONRPCException as e:
            assert_equal(e.error["message"], "tx-expired")
            assert_equal(e.error["data"], {"reject": "tx-expired", "terminal": True})
        sentinel_hex, _ = w.build_spend([coin1], [out], expiry=0)
        assert_raises_rpc_error(-26, "tx-expired", node.sendrawtransaction, sentinel_hex)
        assert_equal(node.getrawmempool(), [])

        # Pooled spends leave the pool when a connected block brings the tip to their expiry
        # height, and a spend whose expiry equals the next block's height can still be mined in
        # that block. The blocks that move the tip carry only an unrelated spend or coinbases.
        a_hex, a_id = w.build_spend([coin1], [out], expiry=tip + MIN_ADMISSION_EXPIRY)
        b_hex, b_id = w.build_spend([coin2], [out2], expiry=tip + MIN_ADMISSION_EXPIRY + 1)
        c_hex, c_id = w.build_spend([coin3], [out3], expiry=tip + 100)
        assert_equal(node.sendrawtransaction(a_hex), a_id.hex())
        assert_equal(node.sendrawtransaction(b_hex), b_id.hex())
        assert_equal(node.sendrawtransaction(c_hex), c_id.hex())
        assert_equal(sorted(node.getrawmempool()), sorted([a_id.hex(), b_id.hex(), c_id.hex()]))
        node.generateblock(signer.owner.hex(), [c_id.hex()])
        node.generatetoowner(signer.owner.hex(), MIN_ADMISSION_EXPIRY - 1)
        assert_equal(node.getblockcount(), tip + MIN_ADMISSION_EXPIRY)
        assert_equal(node.getrawmempool(), [b_id.hex()])
        assert_equal(node.getcoin(coin1.commitment().hex())["live"], True)
        r = node.testmempoolaccept([a_hex])[0]
        assert_equal((r["allowed"], r["reject-reason"]), (False, "tx-expired"))
        node.generateblock(signer.owner.hex(), [b_id.hex()])
        assert_equal(node.getblockcount(), tip + MIN_ADMISSION_EXPIRY + 1)
        mined = node.getblock(node.getbestblockhash(), 2)["tx"]
        assert_equal([t["txid"] for t in mined if "txid" in t], [b_id.hex()])
        assert_equal(node.getrawmempool(), [])
        assert_equal(node.getcoin(coin2.commitment().hex())["live"], False)

        ok_hex, _ = w.build_spend([coin1], [out], expiry=tip + 100)
        assert node.sendrawtransaction(ok_hex) in node.getrawmempool(), "valid-expiry spend not pooled"

        print("feature_tx_expiry OK: expired/short/sentinel rejected (tx-expired), "
              "boundary tip+6 accepted, valid spend relays")


if __name__ == "__main__":
    TxExpiryTest().main()
