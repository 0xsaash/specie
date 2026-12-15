#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional soak test: random churn over the mempool's own policy logic.

Drives the accept gate, the conflict index (spent-coin map) and block-removal cleanup with a
seeded random mix of submit, conflict, mine and expire operations, checking invariants each step:
no two pooled txs spend one coin; every pooled tx's input is live; a conflicting spend is
rejected; a mined tx leaves the pool; and after the TTL passes plus an accept, old txs are evicted.
The node runs with a short -mempoolexpiry and a mockable clock. Needs the signer library, else
the test skips. The seed comes from SPECIE_SOAK_SEED, the step count from SPECIE_SOAK_STEPS.
"""
import os
import sys
import random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, JSONRPCException, assert_equal

SEED = int(os.environ.get("SPECIE_SOAK_SEED", "0xC0FFEE"), 0)
STEPS = int(os.environ.get("SPECIE_SOAK_STEPS", "60"))
NCOINS = 14
FEE = 1000
EXPIRY_HOURS = 1
EXPIRY_SECS = EXPIRY_HOURS * 3600

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin
    _HAVE_PROVER = True
except Exception:
    _HAVE_PROVER = False


def unique_owner(i):
    return bytes([i & 0xff, (i >> 8) & 0xff, (i >> 16) & 0x7f]).hex() + "00" * 45


class MempoolChurnSoak(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self._oc = 0
        self.pooled = {}
        self.spent = set()
        self.salt_ctr = 0
        self.now = 0
        self.fired = {"expire": 0, "conflict": 0, "mine": 0}

    def setup_nodes(self):
        import os
        from test_framework.test_node import TestNode
        from test_framework.util import rpc_port, p2p_port
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i))
            node.start([f"-mempoolexpiry={EXPIRY_HOURS}"])
            self.nodes.append(node)

    def owner(self):
        self._oc += 1
        return unique_owner(self._oc)

    def _spend(self, wallet, coin):
        self.salt_ctr += 1
        out = Coin(coin.amount - FEE, wallet.owner,
                   bytes([self.salt_ctr & 0xff, (self.salt_ctr >> 8) & 0xff]) + bytes(46))
        return wallet.build_spend([coin], [out])

    def check_invariants(self, node, ctx):
        """Assert the no-double-spend, all-valid and mined-gone invariants over the current pool."""
        mp_list = node.getrawmempool()
        mp = set(mp_list)
        assert len(mp_list) == len(mp), f"[{ctx}] a txid is listed twice in the mempool"
        assert mp <= set(self.pooled), f"[{ctx}] mempool holds txs this test never submitted: {sorted(mp - set(self.pooled))}"
        live_pooled = {tid: c for tid, c in self.pooled.items() if tid in mp}
        commits = [c.commitment() for c in live_pooled.values()]
        assert len(commits) == len(set(commits)), f"[{ctx}] DOUBLE-SPEND in pool: two txs share an input coin"
        for tid, c in live_pooled.items():
            assert node.getcoin(c.commitment().hex())["live"] is True, f"[{ctx}] pooled tx {tid[:16]} spends a non-live coin"
        for tid, c in self.pooled.items():
            if c.commitment() in self.spent:
                assert tid not in mp, f"[{ctx}] mined tx {tid[:16]} still pooled"

    def run_test(self):
        if not _HAVE_PROVER:
            print("feature_mempool_churn_soak SKIP: XMSS signer dylib (libspecie_signer_shared) not available")
            return
        node = self.nodes[0]
        signer = wots.Signer(bytes((0x41 + i) & 0xff for i in range(48)))
        wallet = MiniWallet(signer)
        print(f"feature_mempool_churn_soak seed={hex(SEED)} owner={signer.owner.hex()[:16]}")
        try:
            self._run(node, wallet)
        finally:
            signer.close()

    def _run(self, node, wallet):
        tip_time = node.getblockheader(node.getbestblockhash())["time"]
        self.now = tip_time + 1
        node.setmocktime(self.now)

        node.generatetoowner(wallet.owner.hex(), NCOINS + COINBASE_MATURITY)
        coins = [wallet.coinbase_from_block(node, h) for h in range(1, NCOINS + 1)]
        self.check_invariants(node, "init")

        for step in range(STEPS):
            rop = random.Random(SEED + step)
            op = rop.choice(["submit", "submit", "conflict", "mine", "mine", "expire"])
            mp = set(node.getrawmempool())

            if op == "submit":
                free = [c for c in coins if c.commitment() not in self.spent
                        and c.commitment() not in {pc.commitment() for tid, pc in self.pooled.items() if tid in mp}]
                if free:
                    c = rop.choice(free)
                    tx_hex, tid = self._spend(wallet, c)
                    assert_equal(node.sendrawtransaction(tx_hex), tid.hex())
                    self.pooled[tid.hex()] = c
            elif op == "conflict":
                pooled_now = [(tid, c) for tid, c in self.pooled.items() if tid in mp]
                if pooled_now:
                    _, c = rop.choice(pooled_now)
                    tx_hex, tid2 = self._spend(wallet, c)
                    if tid2.hex() in mp:
                        continue
                    try:
                        node.sendrawtransaction(tx_hex)
                        raise AssertionError(f"[step {step}] CONFLICT ACCEPTED: a second spend of a pooled coin was not rejected")
                    except JSONRPCException as e:
                        assert_equal((step, e.error["code"], e.error["message"]), (step, -26, "txn-mempool-conflict"))
                    self.fired["conflict"] += 1
            elif op == "mine":
                pool = [t for t in self.pooled if t in mp]
                if pool:
                    pick = rop.sample(pool, k=min(len(pool), rop.randint(1, 3)))
                    node.generateblock(self.owner(), pick)
                    mined = node.getblock(node.getbestblockhash(), 2)["tx"]
                    assert_equal(sorted(t["txid"] for t in mined if "txid" in t), sorted(pick))
                    for tid in pick:
                        self.spent.add(self.pooled[tid].commitment())
                    self.fired["mine"] += 1
                else:
                    node.generatetoowner(self.owner(), 1)
            elif op == "expire":
                pooled_now = [(tid, c) for tid, c in self.pooled.items() if tid in mp]
                pooled_commits = {c.commitment() for _, c in pooled_now}
                free = [c for c in coins if c.commitment() not in self.spent
                        and c.commitment() not in pooled_commits]
                if pooled_now and free:
                    self.now += EXPIRY_SECS + 120
                    node.setmocktime(self.now)
                    c = rop.choice(free)
                    tx_hex, tid = self._spend(wallet, c)
                    node.sendrawtransaction(tx_hex)
                    mp2 = set(node.getrawmempool())
                    for ptid, pc in pooled_now:
                        assert ptid not in mp2, f"[step {step}] EXPIRY: stale tx {ptid[:16]} not evicted after TTL+accept"
                        assert node.getcoin(pc.commitment().hex())["live"] is True, \
                            f"[step {step}] EXPIRY: expired tx's coin {pc.commitment().hex()[:16]} not live again"
                        del self.pooled[ptid]
                    self.pooled[tid.hex()] = c
                    self.fired["expire"] += 1
            else:
                continue

            self.check_invariants(node, f"step {step} op={op}")

        assert self.fired["expire"] > 0, "EXPIRY op never fired (vacuous) — adjust seed/STEPS/op-mix"
        assert self.fired["conflict"] > 0, "CONFLICT op never fired (vacuous) — adjust seed/STEPS/op-mix"
        assert self.fired["mine"] > 0, "no tx was ever mined (vacuous) — adjust seed/STEPS/op-mix"
        print(f"feature_mempool_churn_soak OK: {STEPS} ops, invariants held "
              f"(expiry sweeps fired={self.fired['expire']}, seed {hex(SEED)})")


if __name__ == "__main__":
    MempoolChurnSoak().main()
