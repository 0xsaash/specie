#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_outoforder_blocks_soak: seeded, randomized out-of-order block delivery soak.

Node A is the sole block source; node B is reached only through a mininode, so its chain advances
only with the blocks handed to it. Each round A mines a burst; B gets the new headers first,
then the bodies in a seeded shuffle, so children often arrive before parents and park until the
parent body lands. This exercises the unlinked-block drain at arbitrary depth and the deferred
v9 ring and execution root derivation for parked blocks. After each round B must reach A's tip.

Invariants: I1 converge to A's tip; I2 identical chain at every height; I3 sampled matured
coinbases live in B's state (needs the commit dylib, else skipped); I4 reverse-order delivery
still converges. Set SPECIE_SOAK_SEED for the seed and SPECIE_SOAK_STEPS for rounds and burst.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import random

from test_framework.test_framework import SpecieTestFramework
from test_framework.messages import CBlock, CBlockHeader, msg_block, msg_headers, from_hex
from test_framework.p2p import P2PInterface
from test_framework.util import COINBASE_MATURITY, CANONICAL_OWNER, assert_equal, wait_until

try:
    from test_framework import wots
    wots.commit(50000000, bytes.fromhex("01" + "0" * 94), bytes(48))
    _HAVE_COMMIT = True
except Exception:
    _HAVE_COMMIT = False

SEED = int(os.environ.get("SPECIE_SOAK_SEED", "0x0FF5E7"), 0)
ROUNDS = int(os.environ.get("SPECIE_SOAK_STEPS", "12"))
MATURITY = COINBASE_MATURITY


class OutOfOrderBlocksSoak(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2
        self._captured = {}
        self.fired = {"parked_cascade": 0}

    def _capture(self, a, height):
        h = a.getblockhash(height)
        blk = from_hex(CBlock(), a.getblock(h, 0))
        assert_equal(blk.hash_hex, h)
        self._captured[height] = blk
        return blk

    def _deliver_burst(self, peer, b, lo, hi, order, ctx, *, prove_park=False):
        headers = [CBlockHeader(self._captured[h]) for h in range(lo, hi + 1)]
        peer.send_and_ping(msg_headers(headers))
        try:
            if prove_park:
                assert order[-1] == lo and hi > lo, "prove_park needs the gap-filler (lo) delivered last, burst>=2"
                for h in order[:-1]:
                    peer.send_without_ping(msg_block(self._captured[h]))
                peer.sync_with_ping()
                assert_equal(b.getblockcount(), lo - 1)
                peer.send_without_ping(msg_block(self._captured[lo]))
                self.fired["parked_cascade"] += 1
            else:
                for h in order:
                    peer.send_without_ping(msg_block(self._captured[h]))
            wait_until(lambda: b.getblockcount() == hi, timeout=30)
        except (AssertionError, IOError, ConnectionError):
            try:
                where = f"B at height {b.getblockcount()}, expected {hi}"
            except Exception:
                where = f"B's RPC is DOWN (node aborted? likely a CheckBlockIndex invariant trip), expected {hi}"
            raise AssertionError(f"[{ctx}] CONVERGE/PARK-DRAIN BUG: {where} after full out-of-order delivery "
                                 f"(parked descendants not cascaded / node stalled or crashed)")
        assert_equal(b.getbestblockhash(), self._captured[hi].hash_hex)

    def _check_prefix_and_ledger(self, a, b, ctx):
        rh = b.getblockcount()
        for h in range(1, rh + 1):
            assert b.getblockhash(h) == a.getblockhash(h), \
                f"[{ctx}] PREFIX BUG: B height {h} = {b.getblockhash(h)[:16]}, A = {a.getblockhash(h)[:16]}"
        if _HAVE_COMMIT and rh > MATURITY:
            matured = list(range(1, rh - MATURITY + 1))
            sample = set(matured[-1:])
            rng = random.Random(SEED ^ rh)
            sample.update(rng.sample(matured, k=min(3, len(matured))))
            for h in sample:
                cb = b.getblock(b.getblockhash(h), 2)["coinbase"][0]
                c = wots.commit(cb["amount"], bytes.fromhex(cb["owner"]), bytes.fromhex(cb["salt"])).hex()
                assert b.getcoin(c)["live"] is True, \
                    f"[{ctx}] LEDGER BUG: B matured coinbase at height {h} not live (deferred v9 re-derivation skew)"

    def run_test(self):
        a, b = self.nodes[0], self.nodes[1]
        print(f"p2p_outoforder_blocks_soak seed={hex(SEED)} rounds={ROUNDS} "
              f"ledger={'on' if _HAVE_COMMIT else 'SKIP(no dylib)'}")
        rng = random.Random(SEED)
        peer = b.add_p2p_connection(P2PInterface())

        a.generatetoowner(CANONICAL_OWNER, 4)
        for h in range(1, 5):
            self._capture(a, h)
        order = list(range(1, 5)); rng.shuffle(order)
        self._deliver_burst(peer, b, 1, 4, order, "init")
        self._check_prefix_and_ledger(a, b, "init")

        for step in range(ROUNDS):
            lo = a.getblockcount() + 1
            burst = rng.randint(1, 6)
            a.generatetoowner(CANONICAL_OWNER, burst)
            hi = a.getblockcount()
            for h in range(lo, hi + 1):
                self._capture(a, h)

            order = list(range(lo, hi + 1))
            reverse = (burst >= 2) and (rng.random() < 0.40)
            if reverse:
                order.reverse()
                mode = "reverse"
            else:
                rng.shuffle(order)
                mode = "shuffle"
            self._deliver_burst(peer, b, lo, hi, order, f"round {step} {mode} [{lo}..{hi}]",
                                prove_park=reverse)
            self._check_prefix_and_ledger(a, b, f"round {step} {mode}")

        assert self.fired["parked_cascade"] > 0, \
            "no proven park+cascade round fired (vacuous) — adjust SPECIE_SOAK_SEED/STEPS"
        print(f"p2p_outoforder_blocks_soak OK: {ROUNDS} bursts delivered out of order, B converged to A "
              f"(parked-cascade rounds proven={self.fired['parked_cascade']}, "
              f"final height={b.getblockcount()}, seed {hex(SEED)})")


if __name__ == "__main__":
    OutOfOrderBlocksSoak().main()
