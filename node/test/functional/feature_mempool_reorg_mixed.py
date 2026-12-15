#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: one reorg whose mempool re-add mixes resurrected and dropped transactions.
Node A mines three spends, each in its own block; node B's longer chain re-mines only the
second one. When A reorgs onto B's chain, the first and third spends return to A's mempool
because their input coins are still unspent, and the second is dropped because B's chain
already spent its coin. This covers both outcomes across several disconnected blocks in a
single UpdateForReorg call. Needs the signer library for runtime-signed spends; skips without it.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal, wait_until

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin
    _HAVE_PROVER = True
except Exception:
    _HAVE_PROVER = False

FEE = 1000
DEPTH = 8


class MempoolReorgMixedTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2
        self.salt_ctr = 0

    def _spend(self, wallet, coin):
        self.salt_ctr += 1
        out = Coin(coin.amount - FEE, wallet.owner,
                   bytes([self.salt_ctr & 0xff, (self.salt_ctr >> 8) & 0xff]) + bytes(46))
        return wallet.build_spend([coin], [out])

    def _sync_to(self, a, b, budget=120.0):
        deadline = time.time() + budget
        while time.time() < deadline:
            for n in (a, b):
                if n.process is not None and n.process.poll() is not None:
                    raise AssertionError("a node crashed during the deep reorg")
            try:
                if a.getbestblockhash() == b.getbestblockhash():
                    return
            except (ConnectionError, OSError):
                pass
            time.sleep(0.2)
        raise AssertionError("A did not reorg onto B's chain within budget")

    def run_test(self):
        if not _HAVE_PROVER:
            print("feature_mempool_reorg_mixed SKIP: XMSS signer dylib (libspecie_signer_shared) not available")
            return
        a, b = self.nodes
        signer = wots.Signer(bytes((0x61 + i) & 0xff for i in range(48)))
        wallet = MiniWallet(signer)
        try:
            self._run(a, b, wallet)
        finally:
            signer.close()

    def _run(self, a, b, wallet):
        ow = wallet.owner.hex()
        for n in (a, b):
            n.generatetoowner(ow, 3 + COINBASE_MATURITY)
        coins = [wallet.coinbase_from_block(a, h) for h in range(1, 4)]

        spends = [self._spend(wallet, c) for c in coins]
        txids = [tid.hex() for _, tid in spends]
        tx1, tx2, tx3 = txids

        for (tx_hex, _), txid in zip(spends, txids):
            a.sendrawtransaction(tx_hex)
            a.generateblock(ow, [txid])
        a.generatetoowner(ow, DEPTH)

        b.sendrawtransaction(spends[1][0])
        b.generateblock(ow, [tx2])
        b_tx2_block = b.getbestblockhash()
        b.generatetoowner(ow, DEPTH + 3)
        b_tip = b.getbestblockhash()
        assert a.getbestblockhash() != b_tip, "branches must diverge before connecting"

        self.connect_nodes(0, 1)
        self._sync_to(a, b)
        assert a.getbestblockhash() == b_tip, "A must adopt B's heavier chain"
        assert_equal(a.getblockhash(4 + COINBASE_MATURITY), b_tx2_block)

        mp_list = a.getrawmempool()
        assert_equal(sorted(mp_list), sorted([tx1, tx3]))
        mp = set(mp_list)
        assert tx1 in mp, "tx1 (input c1 still free on Y) must resurrect"
        assert tx3 in mp, "tx3 (input c3 still free on Y) must resurrect"
        assert tx2 not in mp, "tx2 (input c2 re-consumed by Y's re-mined tx2) must be DROPPED, not resurrected"
        assert mp == {tx1, tx3}, f"expected exactly {{tx1,tx3}} pooled after the mixed reorg, got {sorted(mp)}"

        wait_until(lambda: {tx1, tx3}.issubset(set(b.getrawmempool())), timeout=30)
        bmp_list = b.getrawmempool()
        assert_equal(sorted(bmp_list), sorted([tx1, tx3]))
        bmp = set(bmp_list)
        assert tx1 in bmp and tx3 in bmp, f"peer B never received the resurrected txs (re-add did not relay); B={sorted(bmp)}"
        assert tx2 not in bmp, "tx2 is confirmed on B's own chain, not pooled"

        print("feature_mempool_reorg_mixed OK: one reorg, multi-block disconnect — tx1/tx3 resurrected, tx2 "
              "dropped, and the resurrected txs RELAYED to the peer (re-add announces, not just pools)")


if __name__ == "__main__":
    MempoolReorgMixedTest().main()
