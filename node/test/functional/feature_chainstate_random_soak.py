#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Seeded, randomized soak of chainstate fork choice (mine, invalidate, reconsider).

Each step performs a random mine, invalidateblock or reconsiderblock operation, then checks
invariants using the node's own getchaintips as the oracle (fork choice is not re-implemented):
  1. exactly one active tip, matching getblockcount and getblockchaininfo.
  2. the active tip is at least as high as every valid-fork tip (ties keep the current tip).
  3. the active tip is on the active chain and not marked invalid.
  4. periodically, a restart leaves the active tip unchanged (recovery restores the tip and
     the durable failed-block marks).
Every mined block uses a unique owner, so blocks never collide and the operations compose.
The seed is printed; reproduce with SPECIE_SOAK_SEED=<n>. SPECIE_SOAK_STEPS sets the length.
"""
import os
import sys
import random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal
try:
    from test_framework import wots
    wots.commit(50000000, bytes.fromhex("01" + "0" * 94), bytes(48))
    _HAVE_COMMIT = True
except Exception:
    _HAVE_COMMIT = False

STEPS = int(os.environ.get("SPECIE_SOAK_STEPS", "60"))
MAXREORG = 30
RESTART_EVERY = int(os.environ.get("SPECIE_SOAK_RESTART_EVERY", "20"))
SEED = int(os.environ.get("SPECIE_SOAK_SEED", "0xC0FFEE"), 0)


def unique_owner(i):
    return bytes([i & 0xff, (i >> 8) & 0xff, (i >> 16) & 0x7f]).hex() + "00" * 45


class ChainstateRandomSoak(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self._oc = 0
        self.invalidated = set()
        self.ops_done = {"mine": 0, "invalidate": 0, "reconsider": 0}

    def owner(self):
        self._oc += 1
        return unique_owner(self._oc)

    def _coinbase_commit(self, node, block_hash):
        cb = node.getblock(block_hash, 2)["coinbase"][0]
        return wots.commit(cb["amount"], bytes.fromhex(cb["owner"]), bytes.fromhex(cb["salt"])).hex()

    def check_invariants(self, node, ctx):
        info = node.getblockchaininfo()
        tips = node.getchaintips()
        active = [t for t in tips if t["status"] == "active"]
        assert len(active) == 1, f"[{ctx}] not exactly one active tip: {tips}"
        at = active[0]
        assert at["height"] == node.getblockcount() == info["blocks"], f"[{ctx}] height disagreement: {at} vs {info['blocks']}"
        for vf in (t for t in tips if t["status"] == "valid-fork"):
            assert at["height"] >= vf["height"], f"[{ctx}] FORK-CHOICE BUG: valid-fork {vf['hash'][:16]}@{vf['height']} taller than active @{at['height']}"
        assert node.getbestblockhash() == at["hash"], f"[{ctx}] getbestblockhash != active tip"
        assert node.getblock(at["hash"], 1)["confirmations"] >= 1, f"[{ctx}] active tip not confirmed on the chain"
        if _HAVE_COMMIT and at["height"] >= COINBASE_MATURITY + 1:
            c = self._coinbase_commit(node, node.getblockhash(at["height"] - COINBASE_MATURITY))
            assert node.getcoin(c)["live"] is True, f"[{ctx}] LEDGER BUG: matured active-chain coinbase not live in the SMT"

    def run_test(self):
        node = self.nodes[0]
        self.log_seed()
        node.generatetoowner(self.owner(), 5)
        self.check_invariants(node, "init")

        for step in range(STEPS):
            op = random.Random(SEED + step).choice(["mine", "mine", "mine", "invalidate", "reconsider"])
            h = node.getblockcount()
            if op == "mine":
                k = random.Random(SEED * 7 + step).randint(1, 6)
                node.generatetoowner(self.owner(), k)
            elif op == "invalidate" and h > 1:
                tgt = random.Random(SEED * 13 + step).randint(max(1, h - MAXREORG), h)
                bh = node.getblockhash(tgt)
                cb_commit = self._coinbase_commit(node, bh) if (_HAVE_COMMIT and tgt <= h - COINBASE_MATURITY) else None
                node.invalidateblock(bh)
                self.invalidated.add(bh)
                if cb_commit is not None:
                    assert node.getcoin(cb_commit)["live"] is False, f"[step {step}] LEDGER BUG: invalidated coinbase still live (coin-state revert failed)"
            elif op == "reconsider" and self.invalidated:
                bh = random.Random(SEED * 17 + step).choice(sorted(self.invalidated))
                node.reconsiderblock(bh)
                self.invalidated.discard(bh)
            else:
                continue
            self.ops_done[op] += 1

            self.check_invariants(node, f"step {step} op={op}")

            if step > 0 and step % RESTART_EVERY == 0:
                tip = node.getbestblockhash()
                before = {t["hash"]: (t["height"], t["status"]) for t in node.getchaintips()}
                node.restart()
                assert_equal(node.getbestblockhash(), tip)
                after = {t["hash"]: (t["height"], t["status"]) for t in node.getchaintips()}
                # The same tips at the same heights; a directly invalidated tip stays invalid and no
                # tip becomes invalid. The one allowed change is invalid -> valid: a branch whose
                # only invalid ancestor was cleared by reconsidering another descendant still shows
                # invalid until the restart.
                assert_equal({k: v[0] for k, v in after.items()}, {k: v[0] for k, v in before.items()})
                for k, (_, st) in after.items():
                    if before[k][1] != "invalid":
                        assert_equal((k, st), (k, before[k][1]))
                    if k in self.invalidated and before[k][1] == "invalid":
                        assert_equal((k, st), (k, "invalid"))
                self.check_invariants(node, f"step {step} post-restart")
                self.invalidated.clear()

        assert self.ops_done["mine"] > 0 and self.ops_done["invalidate"] > 0 and self.ops_done["reconsider"] > 0, \
            self.ops_done
        print(f"feature_chainstate_random_soak OK: {STEPS} random ops, invariants held (seed {hex(SEED)})")

    def log_seed(self):
        print(f"feature_chainstate_random_soak seed = {hex(SEED)} (override: SPECIE_SOAK_SEED=<n>)")


if __name__ == "__main__":
    ChainstateRandomSoak().main()
