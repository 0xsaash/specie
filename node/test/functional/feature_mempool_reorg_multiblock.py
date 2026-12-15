#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the reorg walk collects transactions from every disconnected block.
Three distinct spends are mined into three consecutive blocks, then a deep invalidate
disconnects all of them. All three must return to the mempool, not just the tip's or the
fork-adjacent block's. Re-mining only the second spend must then remove just that one.
Needs the signer library for runtime-signed spends; skips without it.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin
    _HAVE_PROVER = True
except Exception:
    _HAVE_PROVER = False

FEE = 1000


class MempoolReorgMultiblockTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.salt_ctr = 0

    def _spend(self, wallet, coin):
        self.salt_ctr += 1
        out = Coin(coin.amount - FEE, wallet.owner,
                   bytes([self.salt_ctr & 0xff, (self.salt_ctr >> 8) & 0xff]) + bytes(46))
        return wallet.build_spend([coin], [out])

    def run_test(self):
        if not _HAVE_PROVER:
            print("feature_mempool_reorg_multiblock SKIP: XMSS signer dylib (libspecie_signer_shared) not available")
            return
        node = self.nodes[0]
        signer = wots.Signer(bytes((0x53 + i) & 0xff for i in range(48)))
        wallet = MiniWallet(signer)
        try:
            self._run(node, wallet)
        finally:
            signer.close()

    def _run(self, node, wallet):
        node.generatetoowner(wallet.owner.hex(), 3 + COINBASE_MATURITY)
        coins = [wallet.coinbase_from_block(node, h) for h in range(1, 4)]
        assert node.getrawmempool() == [], "mempool should start empty"

        spends = [self._spend(wallet, c) for c in coins]
        txids = [tid.hex() for _, tid in spends]

        block_hashes = []
        for (tx_hex, _), txid in zip(spends, txids):
            node.sendrawtransaction(tx_hex)
            node.generateblock(wallet.owner.hex(), [txid])
            block_hashes.append(node.getblockhash(node.getblockcount()))
            blk = node.getblock(block_hashes[-1], 2)
            assert_equal([t["txid"] for t in blk["tx"] if "txid" in t], [txid])
            assert txid not in node.getrawmempool(), "mined tx should leave the mempool"
        b1 = block_hashes[0]
        assert node.getrawmempool() == [], "all three spends mined; mempool empty"

        node.generatetoowner(wallet.owner.hex(), 5)
        height_before = node.getblockcount()

        node.invalidateblock(b1)
        assert_equal(node.getblockcount(), 3 + COINBASE_MATURITY)
        mp_list = node.getrawmempool()
        assert_equal(sorted(mp_list), sorted(txids))
        mp = set(mp_list)
        for i, txid in enumerate(txids, start=1):
            assert txid in mp, (f"tx{i} did NOT resurrect after the multi-block reorg — UpdateForReorg's "
                                f"disconnected walk failed to collect from every block (got mempool={sorted(mp)})")
        assert len(mp) == 3, f"expected exactly the 3 orphaned spends back, got {sorted(mp)}"

        node.generateblock(wallet.owner.hex(), [txids[1]])
        mp2_list = node.getrawmempool()
        assert_equal(sorted(mp2_list), sorted([txids[0], txids[2]]))
        mp2 = set(mp2_list)
        assert txids[1] not in mp2, "tx2 should leave the mempool once re-mined (RemoveForBlock)"
        assert txids[0] in mp2 and txids[2] in mp2, f"tx1 and tx3 must remain pooled, got {sorted(mp2)}"
        assert len(mp2) == 2, f"expected exactly tx1+tx3 pooled, got {sorted(mp2)}"

        print(f"feature_mempool_reorg_multiblock OK: 3 spends in 3 disconnected blocks all resurrected "
              f"(deep reorg from height {height_before}), selective re-mine kept the other two")


if __name__ == "__main__":
    MempoolReorgMultiblockTest().main()
