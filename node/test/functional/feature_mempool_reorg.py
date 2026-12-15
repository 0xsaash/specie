#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: mempool correctness across a deep reorg's re-add path.

Txs in disconnected blocks whose inputs the new branch does not re-spend return to the mempool;
txs in (re)connected blocks leave it. Uses the committed tx-relay fixture, a pre-signed spend,
so no runtime signing is needed. Scenarios on one node, with depth made by invalidateblock:
  1. Resurrect: mine the spend, build a deep chain on it, invalidate it; the spend returns.
  2. Reconfirm: reconsider the block; the spend leaves the mempool again.
  3. Idempotent: a second deep invalidate resurrects it exactly once, and it can be mined again.
Each step checks the whole mempool and the tip hash, not just membership.
"""
import os
import sys
import json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_not_equal

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_framework", "data", "txrelay_fixture.json")
DEPTH = 20
OTHER_OWNER = "02" + "0" * 94


def block_txids(node, block_hash):
    return [t["txid"] for t in node.getblock(block_hash, 2)["tx"] if "txid" in t]


class MempoolReorgTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        owner, spend, spend_txid = fx["owner"], fx["spend"], fx["spend_txid"]

        node.generatetoowner(owner, 1 + COINBASE_MATURITY)
        assert_equal(node.getrawmempool(), [])

        assert_equal(node.sendrawtransaction(spend), spend_txid)
        assert_equal(node.getrawmempool(), [spend_txid])
        node.generateblock(owner, [spend_txid])
        assert_equal(node.getblockcount(), 2 + COINBASE_MATURITY)
        b_hash = node.getblockhash(2 + COINBASE_MATURITY)
        assert_equal(block_txids(node, b_hash), [spend_txid])
        assert_equal(node.getrawmempool(), [])

        node.generatetoowner(owner, DEPTH)
        assert_equal(node.getblockcount(), 2 + COINBASE_MATURITY + DEPTH)

        tip_deep = node.getbestblockhash()
        fork_point = node.getblockhash(1 + COINBASE_MATURITY)

        node.invalidateblock(b_hash)
        assert_equal(node.getblockcount(), 1 + COINBASE_MATURITY)
        assert_equal(node.getbestblockhash(), fork_point)
        assert_equal(node.getrawmempool(), [spend_txid])

        node.reconsiderblock(b_hash)
        assert_equal(node.getblockcount(), 2 + COINBASE_MATURITY + DEPTH)
        assert_equal(node.getbestblockhash(), tip_deep)
        assert_equal(node.getrawmempool(), [])

        node.invalidateblock(b_hash)
        assert_equal(node.getblockcount(), 1 + COINBASE_MATURITY)
        mp = node.getrawmempool()
        assert_equal(mp, [spend_txid])
        assert_equal(node.getmempoolinfo()["size"], 1)

        # Another coinbase owner, so the new block differs from the invalidated one.
        node.generateblock(OTHER_OWNER, [spend_txid])
        assert_equal(node.getblockcount(), 2 + COINBASE_MATURITY)
        assert_not_equal(node.getbestblockhash(), b_hash)
        assert_equal(node.getrawmempool(), [])
        assert_equal(block_txids(node, node.getbestblockhash()), [spend_txid])

        self.log_done()

    def log_done(self):
        print("feature_mempool_reorg OK: spend resurrects across deep reorg, leaves on reconfirm, idempotent")


if __name__ == "__main__":
    MempoolReorgTest().main()
