#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks the external-miner fee roundtrip over getblocktemplate -> submitblock.
With two fee-bearing spends in the mempool, the template must offer both and its coinbasevalue must
equal emission plus the sum of security fees (security fees are paid to the coinbase, the realized
congestion fee is burned). Submitting that exact template must connect, and the connected block's
coinbase must claim the same value, so the external path agrees with the internal
generateblock path.
The test skips if the XMSS signer library needed to build distinct spends is unavailable.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, CANONICAL_OWNER, assert_equal
from test_framework.blocktools import block_from_template

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin, sec_fee
    _HAVE_PROVER = True
except Exception:
    _HAVE_PROVER = False

OUT_DELTA = 1000


class GbtSubmitFeesTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.salt_ctr = 0

    def _spend(self, wallet, coin):
        self.salt_ctr += 1
        out = Coin(coin.amount - OUT_DELTA, wallet.owner,
                   bytes([self.salt_ctr & 0xff, (self.salt_ctr >> 8) & 0xff]) + bytes(46))
        return wallet.build_spend([coin], [out])

    def run_test(self):
        if not _HAVE_PROVER:
            print("feature_gbt_submit_fees SKIP: XMSS signer dylib (libspecie_signer_shared) not available")
            return
        node = self.nodes[0]
        signer = wots.Signer(bytes((0x71 + i) & 0xff for i in range(48)))
        wallet = MiniWallet(signer)
        try:
            self._run(node, wallet)
        finally:
            signer.close()

    def _run(self, node, wallet):
        subsidy = node.getblockchaininfo()["initial_subsidy"]
        node.generatetoowner(wallet.owner.hex(), 2 + COINBASE_MATURITY)
        coins = [wallet.coinbase_from_block(node, h) for h in (1, 2)]

        txids = []
        for c in coins:
            tx_hex, tid = self._spend(wallet, c)
            assert_equal(node.sendrawtransaction(tx_hex), tid.hex())
            txids.append(tid.hex())
        assert set(node.getrawmempool()) == set(txids), "both fee-bearing spends should be pooled"

        height = node.getblockcount() + 1
        expected_cb = subsidy + sum(sec_fee(height, c.amount) for c in coins)
        # Era 0: two 50,000,000 inputs at 4 bps pay 20,000 each to the coinbase.
        assert_equal([c.amount for c in coins], [50_000_000, 50_000_000])
        assert_equal(expected_cb, 50_040_000)

        t = node.getblocktemplate(CANONICAL_OWNER)
        assert_equal(t["height"], height)
        assert_equal(len(t["transactions"]), 2)
        assert_equal(t["coinbasevalue"], expected_cb)

        assert_equal(node.submitblock(block_from_template(t)), None)
        assert_equal(node.getblockcount(), height)
        assert node.getbestblockhash() == node.getblockhash(height)
        for tid in txids:
            assert tid not in node.getrawmempool(), "template txs must leave the mempool once mined"

        blk = node.getblock(node.getblockhash(height), 2)
        cb = blk["coinbase"][0]
        assert_equal(len(blk["coinbase"]), 1)
        assert_equal(cb["amount"], expected_cb)
        assert_equal(cb["owner"], CANONICAL_OWNER)
        # The single output is floating change: input minus the 20,000 security fee minus the
        # realized fee (1 unit at the floor base fee), which is burned rather than paid out.
        assert_equal(sorted(t["txid"] for t in blk["tx"]), sorted(txids))
        burned = 0
        for t in blk["tx"]:
            assert_equal([i["amount"] for i in t["vin"]], [50_000_000])
            assert_equal([o["amount"] for o in t["vout"]], [49_979_999])
            burned += 50_000_000 - 49_979_999 - 20_000
        assert_equal(burned, 2)
        assert_equal(cb["amount"] - subsidy, 2 * (50_000_000 - 49_979_999) - burned)

        print(f"feature_gbt_submit_fees OK: gbt offered 2 fee-bearing txs, coinbasevalue == emission + Σsec_fees "
              f"({expected_cb}), submitblock connected and the realized congestion fees were burned")


if __name__ == "__main__":
    GbtSubmitFeesTest().main()
