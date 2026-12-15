#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the coinbase-maturity ring re-derives correctly across a competing-branch reorg.

The ring decides when a coinbase enters the coin-state tree: connecting the block at height H
matures the coinbase at H-N, and disconnecting reverses it. Two nodes mine chains to distinct
coinbase owners, so they diverge at genesis; node A is shorter, node B is heavier. After A reorgs
onto B, none of A's coinbases may be live, and on B's branch exactly the coinbases at heights
1..tip-N are live (checked on every height, before and after the reorg). Needs the commit library for coinbase commitments; the test skips if absent.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, CANONICAL_OWNER, CANONICAL_OWNER2, assert_equal

try:
    from test_framework import wots
    wots.commit(50000000, bytes.fromhex("01" + "0" * 94), bytes(48))
    _HAVE_COMMIT = True
except Exception:
    _HAVE_COMMIT = False

KA = 11


class ReorgMaturityRingTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

    def _coinbase_commit(self, node, block_hash):
        cb = node.getblock(block_hash, 2)["coinbase"][0]
        return wots.commit(cb["amount"], bytes.fromhex(cb["owner"]), bytes.fromhex(cb["salt"])).hex()

    def _sync_to(self, a, b, budget=120.0):
        deadline = time.time() + budget
        while time.time() < deadline:
            for n in (a, b):
                if n.process is not None and n.process.poll() is not None:
                    raise AssertionError("a node crashed during the reorg")
            try:
                if a.getbestblockhash() == b.getbestblockhash():
                    return
            except (ConnectionError, OSError):
                pass
            time.sleep(0.2)
        raise AssertionError("A did not reorg onto B's chain within budget")

    def run_test(self):
        if not _HAVE_COMMIT:
            print("feature_reorg_maturity_ring SKIP: XMSS signer/commit dylib not available")
            return
        a, b = self.nodes

        a.generatetoowner(CANONICAL_OWNER, KA)
        b.generatetoowner(CANONICAL_OWNER2, KA + 2)
        assert a.getbestblockhash() != b.getbestblockhash(), "branches must diverge before connecting"

        a_cb_hash = a.getblockhash(3)
        a_cb_commit = self._coinbase_commit(a, a_cb_hash)
        assert a.getcoin(a_cb_commit)["live"] is True, "A's matured coinbase should be live before the reorg"
        a_all = [self._coinbase_commit(a, a.getblockhash(h)) for h in range(1, KA + 1)]
        b_all = [self._coinbase_commit(b, b.getblockhash(h)) for h in range(1, KA + 3)]
        a_matured = KA - COINBASE_MATURITY
        b_matured = KA + 2 - COINBASE_MATURITY
        assert_equal([a.getcoin(c)["live"] for c in a_all],
                     [True] * a_matured + [False] * COINBASE_MATURITY)
        assert_equal([a.getcoin(c)["live"] for c in b_all], [False] * (KA + 2))

        self.connect_nodes(0, 1)
        self._sync_to(a, b)
        assert a.getbestblockhash() == b.getbestblockhash(), "A must adopt B's heavier chain"

        assert a.getcoin(a_cb_commit)["live"] is False, \
            "orphaned OWNER_A coinbase still live after the reorg — maturity ring / coin-state revert did not un-mature it"

        b_cb_commit = self._coinbase_commit(a, a.getblockhash(3))
        assert a.getcoin(b_cb_commit)["live"] is True, \
            "winning OWNER_B coinbase not live after the reorg — maturity ring did not mature the new branch"
        assert b_cb_commit != a_cb_commit, "the two branches' height-3 coinbases must differ (distinct owners)"

        # Every orphaned coinbase is out of the state, and on the winning branch exactly the
        # coinbases at heights 1..tip-N are live, matching B's own view.
        assert_equal([a.getcoin(c)["live"] for c in a_all], [False] * KA)
        assert_equal([a.getcoin(c)["live"] for c in b_all],
                     [True] * b_matured + [False] * COINBASE_MATURITY)
        assert_equal([b.getcoin(c)["live"] for c in b_all],
                     [True] * b_matured + [False] * COINBASE_MATURITY)
        assert_equal(b_cb_commit, b_all[2])

        print("feature_reorg_maturity_ring OK: competing-branch reorg flipped the maturity ring both ways — "
              "orphaned coinbase un-matured, winning coinbase matured")


if __name__ == "__main__":
    ReorgMaturityRingTest().main()
