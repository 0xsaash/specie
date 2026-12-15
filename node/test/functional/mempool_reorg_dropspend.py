#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""mempool_reorg_dropspend: a tx orphaned by a reorg is not resurrected if its input was re-spent.

This is the negative case of re-adding disconnected txs after a reorg (NodeContext::UpdateForReorg):
the re-add must see the input as already spent on the new active branch and drop the tx.
It complements feature_mempool_reorg, which covers the case where the input is still free.

Two nodes both hold coin1 (the height-1 coinbase to the fixture owner) and, while disconnected,
build divergent branches over the same coin:
  node A (loser):  mines `spend` (coin1 -> A's output), then extends by DEPTH blocks
  node B (winner): mines `conflict` (coin1 -> a different output), extends by DEPTH+1 (heavier)
On connect A reorgs onto B's chain and `spend` must be dropped, not resurrected.
"""
import os
import sys
import json
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_raises_rpc_error

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_framework", "data", "txrelay_fixture.json")
DEPTH = 20


class MempoolReorgDropTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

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
        fx = json.load(open(FIXTURE))
        a, b = self.nodes
        owner = fx["owner"]
        spend, spend_txid = fx["spend"], fx["spend_txid"]
        conflict, conflict_txid = fx["conflict"], fx["conflict_txid"]

        for n in (a, b):
            n.generatetoowner(owner, 1 + COINBASE_MATURITY)
            assert_equal(n.getrawmempool(), [])

        assert_equal(a.sendrawtransaction(spend), spend_txid)
        a.generateblock(owner, [spend_txid])
        assert spend_txid not in a.getrawmempool()
        a.generatetoowner(owner, DEPTH)
        assert_equal(a.getblockcount(), 2 + COINBASE_MATURITY + DEPTH)

        assert_equal(b.sendrawtransaction(conflict), conflict_txid)
        b.generateblock(owner, [conflict_txid])
        assert conflict_txid not in b.getrawmempool()
        b.generatetoowner(owner, DEPTH + 1)
        assert_equal(b.getblockcount(), 3 + COINBASE_MATURITY + DEPTH)
        b_tip = b.getbestblockhash()

        assert a.getbestblockhash() != b_tip, "branches must diverge before connecting"

        self.connect_nodes(0, 1)
        self._sync_to(a, b)
        assert_equal(a.getbestblockhash(), b_tip)
        assert_equal(a.getblockcount(), 3 + COINBASE_MATURITY + DEPTH)

        mp = a.getrawmempool()
        assert spend_txid not in mp, "DOUBLE-SPENT tx was wrongly resurrected (UpdateForReorg re-add must drop it)"
        assert conflict_txid not in mp, "conflict should be confirmed, not pooled"
        assert_equal(mp, [])

        # The orphaned `spend` must be reported absent, not as confirmed in the reorged-away block.
        assert_raises_rpc_error(-5, "No such transaction", a.getrawtransaction, spend_txid, True)
        conflict_h = 2 + COINBASE_MATURITY
        gconf = a.getrawtransaction(conflict_txid, True)
        assert_equal(gconf["height"], conflict_h)
        assert_equal(gconf["blockhash"], b.getblockhash(conflict_h))
        assert_equal(gconf["blockhash"], a.getblockhash(conflict_h))
        assert_equal(gconf["confirmations"], DEPTH + 2)

        print("mempool_reorg_dropspend OK: a double-spent tx is DROPPED (not resurrected) across a deep reorg, "
              "and getrawtransaction reports neither a stale orphaned-block confirmation for the loser nor "
              "loses the winner's confirmation")


if __name__ == "__main__":
    MempoolReorgDropTest().main()
