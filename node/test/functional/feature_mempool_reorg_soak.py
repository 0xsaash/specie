#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: randomized reorgs with live mempool transactions.
Each step is a random mine, invalidate, reconsider, tx-submit or tx-mine operation. After
every step, each tracked tx must be in getrawmempool exactly when the wallet coin it spends
is still live. Each coin is spent by at most one tracked tx, so this holds across reorgs.
Wallet coinbases sit at the lowest heights and are never invalidated.
Needs the signer library; skips without it. Environment: SPECIE_SOAK_SEED fixes the random
seed for reproduction; SPECIE_SOAK_STEPS sets the number of steps.
"""
import os
import sys
import random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY

SEED = int(os.environ.get("SPECIE_SOAK_SEED", "0xC0FFEE"), 0)
STEPS = int(os.environ.get("SPECIE_SOAK_STEPS", "50"))
NCOINS = 8
MAXREORG = 25
FEE = 1000

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin
    _HAVE_PROVER = True
except Exception:
    _HAVE_PROVER = False


def unique_owner(i):
    return bytes([i & 0xff, (i >> 8) & 0xff, (i >> 16) & 0x7f]).hex() + "00" * 45


class MempoolReorgSoak(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self._oc = 0
        self.tracked = {}
        self.used = set()
        self.salt_ctr = 0

    def owner(self):
        self._oc += 1
        return unique_owner(self._oc)

    def check_iff(self, node, ctx):
        mp_list = node.getrawmempool()
        mp = set(mp_list)
        assert len(mp_list) == len(mp), f"[{ctx}] a txid is listed twice in the mempool"
        assert mp <= set(self.tracked), f"[{ctx}] mempool holds untracked txs: {sorted(mp - set(self.tracked))}"
        for txid_hex, coin in self.tracked.items():
            live = node.getcoin(coin.commitment().hex())["live"]
            in_pool = txid_hex in mp
            assert in_pool == live, (f"[{ctx}] MEMPOOL<->REORG BUG: tx {txid_hex[:16]} in_mempool={in_pool} "
                                     f"but input-coin-live={live} (must be equal: resurrect iff input free)")

    def run_test(self):
        if not _HAVE_PROVER:
            print("feature_mempool_reorg_soak SKIP: XMSS signer dylib (libspecie_signer_shared) not available (runtime signing)")
            return
        node = self.nodes[0]
        signer = wots.Signer(bytes((0x21 + i) & 0xff for i in range(48)))
        wallet = MiniWallet(signer)
        print(f"feature_mempool_reorg_soak seed={hex(SEED)} owner={signer.owner.hex()[:16]} (override SPECIE_SOAK_SEED)")
        try:
            self._run(node, wallet)
        finally:
            signer.close()

    def _run(self, node, wallet):
        node.generatetoowner(wallet.owner.hex(), NCOINS + COINBASE_MATURITY)
        coins = [wallet.coinbase_from_block(node, h) for h in range(1, NCOINS + 1)]
        floor = NCOINS + COINBASE_MATURITY
        self.check_iff(node, "init")

        for step in range(STEPS):
            rop = random.Random(SEED + step)
            op = rop.choice(["mine", "mine", "invalidate", "reconsider", "tx_submit", "tx_mine"])
            h = node.getblockcount()

            if op == "mine":
                node.generatetoowner(self.owner(), random.Random(SEED * 7 + step).randint(1, 5))
            elif op == "invalidate" and h > floor + 1:
                lo = max(floor + 1, h - MAXREORG)
                tgt = random.Random(SEED * 13 + step).randint(lo, h)
                node.invalidateblock(node.getblockhash(tgt))
            elif op == "tx_submit":
                free = [c for c in coins if c.commitment() not in self.used]
                if free:
                    c = rop.choice(free)
                    self.salt_ctr += 1
                    out = Coin(c.amount - FEE, wallet.owner, bytes([self.salt_ctr & 0xff, (self.salt_ctr >> 8) & 0xff]) + bytes(46))
                    tx_hex, tid = wallet.build_spend([c], [out])
                    assert node.sendrawtransaction(tx_hex) == tid.hex()
                    self.tracked[tid.hex()] = c
                    self.used.add(c.commitment())
            elif op == "tx_mine":
                pool = [t for t in self.tracked if t in set(node.getrawmempool())]
                if pool:
                    node.generateblock(self.owner(), [rop.choice(pool)])
            else:
                continue

            self.check_iff(node, f"step {step} op={op}")

        print(f"feature_mempool_reorg_soak OK: {STEPS} ops, {len(self.tracked)} txs, IFF held (seed {hex(SEED)})")


if __name__ == "__main__":
    MempoolReorgSoak().main()
