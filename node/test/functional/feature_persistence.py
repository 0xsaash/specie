#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the chain and the coin state are rebuilt from durable storage across restarts.
Mines a chain, restarts the node, and checks every block and the tip survive: the full
getblock (verbosity 2) of each block, the getblockchaininfo chain fields, and the live flag of
every coinbase commitment (matured coinbases live, immature ones not) are equal before and
after. A second mine and restart shows the rebuilt chain can be extended and is durable again,
with the maturity edge moved by exactly the new blocks.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework import wots
from test_framework.util import CANONICAL_OWNER, COINBASE_MATURITY, assert_equal

CHAIN_FIELDS = ("chain", "blocks", "headers", "bestblockhash", "chainwork", "bits", "target",
                "time", "mediantime")


def chain_info(node):
    info = node.getblockchaininfo()
    return {k: info[k] for k in CHAIN_FIELDS}


def snapshot(node):
    """Return every block (verbosity 2), the chain fields and each coinbase's live flag."""
    tip = node.getblockcount()
    blocks = [node.getblock(node.getblockhash(h), 2) for h in range(tip + 1)]
    live = []
    for blk in blocks[1:]:
        cb = blk["coinbase"][0]
        c = wots.commit(cb["amount"], bytes.fromhex(cb["owner"]), bytes.fromhex(cb["salt"])).hex()
        live.append(node.getcoin(c)["live"])
    return blocks, chain_info(node), live


class PersistenceTest(SpecieTestFramework):
    def run_test(self):
        node = self.nodes[0]

        node.generatetoowner(CANONICAL_OWNER, 10)
        assert_equal(node.getblockcount(), 10)
        tip = node.getbestblockhash()
        hashes = [node.getblockhash(h) for h in range(11)]
        blocks, info, live = snapshot(node)
        assert_equal(live, [True] * (10 - COINBASE_MATURITY) + [False] * COINBASE_MATURITY)

        self.restart_node(0)
        assert_equal(node.getblockcount(), 10)
        assert_equal(node.getbestblockhash(), tip)
        for h in range(11):
            assert_equal(node.getblockhash(h), hashes[h])
            blk = node.getblock(hashes[h], 1)
            assert_equal(blk["height"], h)
            assert_equal(blk["hash"], hashes[h])
        blocks2, info2, live2 = snapshot(node)
        assert_equal(info2, info)
        assert_equal(live2, live)
        for h in range(11):
            assert_equal(blocks2[h], blocks[h])

        node.generatetoowner(CANONICAL_OWNER, 5)
        assert_equal(node.getblockcount(), 15)
        tip2 = node.getbestblockhash()
        assert_equal(node.getblock(node.getblockhash(11))["previousblockhash"], tip)
        blocks, info, live = snapshot(node)
        assert_equal(live, [True] * (15 - COINBASE_MATURITY) + [False] * COINBASE_MATURITY)
        self.restart_node(0)
        assert_equal(node.getblockcount(), 15)
        assert_equal(node.getbestblockhash(), tip2)
        assert_equal(node.getblockhash(15), tip2)
        blocks2, info2, live2 = snapshot(node)
        assert_equal(info2, info)
        assert_equal(live2, live)
        assert_equal(blocks2, blocks)


if __name__ == "__main__":
    PersistenceTest().main()
