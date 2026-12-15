#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Seeded, randomized SIGKILL-and-recover soak over the real node process.

Each cycle mines a burst (sometimes racing the kill against an in-flight generate), SIGKILLs
the process to model power loss, restarts on the same datadir and checks recovery invariants:
  1. recovers: the node restarts and answers RPC.
  2. prefix: every height with a known mined hash still returns that hash.
  3. durability: start_height <= recovered height <= start_height + burst.
  4. ledger: sampled matured coinbases are live in the coin state (needs the commit library).
  5. mine-forward: a fresh block mines and connects after recovery.
The shipped node compiles crash injection out, so this covers process-level recovery, not
precise torn-commit points. Seed: SPECIE_SOAK_SEED=<n>; length: SPECIE_SOAK_STEPS.
"""
import os
import sys
import threading
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import random

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY

try:
    from test_framework import wots
    wots.commit(50000000, bytes.fromhex("01" + "0" * 94), bytes(48))
    _HAVE_COMMIT = True
except Exception:
    _HAVE_COMMIT = False

SEED = int(os.environ.get("SPECIE_SOAK_SEED", "0xCA11AB1E"), 0)
STEPS = int(os.environ.get("SPECIE_SOAK_STEPS", "24"))
MATURITY = COINBASE_MATURITY


def unique_owner(i):
    return bytes([i & 0xff, (i >> 8) & 0xff, (i >> 16) & 0x7f]).hex() + "00" * 45


class CrashRecoverySoak(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self._oc = 0
        self._oc_lock = threading.Lock()
        self.recorded = {}
        self.fired = {"race": 0, "idle": 0}

    def owner(self):
        with self._oc_lock:
            self._oc += 1
            return unique_owner(self._oc)

    def _coinbase_commit(self, node, block_hash):
        cb = node.getblock(block_hash, 2)["coinbase"][0]
        return wots.commit(cb["amount"], bytes.fromhex(cb["owner"]), bytes.fromhex(cb["salt"])).hex()

    def _check_recovery(self, node, ctx, start_height, burst, exact):
        rh = node.getblockcount()
        if exact:
            assert rh == start_height + burst, \
                f"[{ctx}] DURABILITY: idle-kill recovered {rh}, expected exactly {start_height + burst} (committed=>durable)"
        else:
            assert rh >= start_height, f"[{ctx}] DURABILITY: lost a committed block ({rh} < start {start_height})"
        for h, want in self.recorded.items():
            if h <= rh:
                got = node.getblockhash(h)
                assert got == want, f"[{ctx}] PREFIX BUG: height {h} recovered as {got[:16]}, mined {want[:16]}"
        for h in range(start_height + 1, rh + 1):
            self.recorded.setdefault(h, node.getblockhash(h))
        if _HAVE_COMMIT and rh > MATURITY:
            matured = list(range(1, rh - MATURITY + 1))
            sample = set(matured[-1:])
            rng = random.Random(SEED ^ rh)
            sample.update(rng.sample(matured, k=min(3, len(matured))))
            for h in sample:
                c = self._coinbase_commit(node, node.getblockhash(h))
                assert node.getcoin(c)["live"] is True, \
                    f"[{ctx}] LEDGER BUG: matured coinbase at height {h} not live after recovery (coin state/chain skew)"

    def _mine_clean(self, node, n):
        for _ in range(n):
            h0 = node.getblockcount()
            self.recorded[h0 + 1] = node.generatetoowner(self.owner(), 1)["blocks"][-1]

    def _race_kill(self, node, deadline_s):
        stop = threading.Event()

        def miner():
            while not stop.is_set():
                try:
                    node.generatetoowner(self.owner(), 1)
                except Exception:
                    return
        t = threading.Thread(target=miner, daemon=True)
        t.start()
        time.sleep(deadline_s)
        node.crash()
        stop.set()
        t.join(timeout=5)

    def run_test(self):
        node = self.nodes[0]
        print(f"feature_crash_recovery_soak seed={hex(SEED)} steps={STEPS} ledger={'on' if _HAVE_COMMIT else 'SKIP(no dylib)'}")
        rng = random.Random(SEED)

        node.generatetoowner(self.owner(), 3)
        for h in range(1, node.getblockcount() + 1):
            self.recorded.setdefault(h, node.getblockhash(h))

        for step in range(STEPS):
            start_height = node.getblockcount()
            burst = rng.randint(1, 5)
            mode = rng.choice(["idle", "idle", "race"])

            if mode == "race":
                self._race_kill(node, deadline_s=rng.uniform(0.05, 0.40))
                self.fired["race"] += 1
            else:
                self._mine_clean(node, burst)
                node.crash()
                self.fired["idle"] += 1

            time.sleep(0.5)
            node.start()
            self._check_recovery(node, f"step {step} mode={mode}", start_height, burst, exact=(mode != "race"))

            h0 = node.getblockcount()
            hh = node.generatetoowner(self.owner(), 1)["blocks"][-1]
            assert node.getblockcount() == h0 + 1, f"[step {step}] MINE-FORWARD failed: chain did not advance after recovery"
            self.recorded[h0 + 1] = hh

        if STEPS >= 10:
            assert self.fired["idle"] > 0 and self.fired["race"] > 0, self.fired
        print(f"feature_crash_recovery_soak OK: {STEPS} crash/recover cycles, invariants held "
              f"(idle={self.fired['idle']} race={self.fired['race']}, final height={node.getblockcount()}, seed {hex(SEED)})")


if __name__ == "__main__":
    CrashRecoverySoak().main()
