#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks the external-mining template contract of getblocktemplate on a real node.
The template must be consistent with the current tip: previous hash is the tip, height is tip+1,
coinbasevalue is emission(height), and the state root (48-byte word) and payload root (32-byte)
commitments the miner must bind are present with the right sizes. The template tracks the tip
as the chain advances, and submitting it unchanged connects a block carrying its commitments.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_greater_than
from test_framework.blocktools import block_from_template


class GbtTest(SpecieTestFramework):
    def run_test(self):
        node = self.nodes[0]
        subsidy = node.getblockchaininfo()["initial_subsidy"]
        assert_equal(subsidy, 50_000_000)

        t = node.getblocktemplate(CANONICAL_OWNER)
        assert_equal(t["height"], 1)
        assert_equal(t["previousblockhash"], node.getbestblockhash())
        assert_equal(t["coinbasevalue"], subsidy)
        assert_equal(len(t["stateroot"]), 96)
        for k in ("payloadroot",):
            assert_equal(len(t[k]), 64)
        assert_equal(len(t["body"]) > 0, True)

        node.generatetoowner(CANONICAL_OWNER, 1)
        t2 = node.getblocktemplate(CANONICAL_OWNER)
        assert_equal(t2["height"], 2)
        assert_greater_than(t2["height"], t["height"])
        assert_equal(t2["previousblockhash"], node.getbestblockhash())
        assert_equal(t2["coinbasevalue"], subsidy)
        assert_equal(t2["previousblockhash"] != t["previousblockhash"], True)
        assert_equal(t2["transactions"], [])

        # Submitting the template unchanged connects a block that carries exactly the
        # template's commitments, and pays emission to the named owner.
        assert_equal(node.submitblock(block_from_template(t2)), None)
        assert_equal(node.getblockcount(), 2)
        hdr = node.getblockheader(node.getbestblockhash())
        assert_equal(hdr["previousblockhash"], t2["previousblockhash"])
        # The template gives roots in header byte order; getblockheader and getblock show them reversed.
        for k in ("stateroot", "payloadroot"):
            assert_equal(hdr[k], bytes.fromhex(t2[k])[::-1].hex())
        blk = node.getblock(node.getbestblockhash())
        for k in ("stateroot", "payloadroot", "ringroot", "executionroot"):
            assert_equal(blk[k], bytes.fromhex(t2[k])[::-1].hex())
        cb = node.getblock(node.getbestblockhash(), 2)["coinbase"]
        assert_equal([(c["amount"], c["owner"]) for c in cb], [(50_000_000, CANONICAL_OWNER)])
        t3 = node.getblocktemplate(CANONICAL_OWNER)
        assert_equal((t3["height"], t3["previousblockhash"]), (3, node.getbestblockhash()))


if __name__ == "__main__":
    GbtTest().main()
