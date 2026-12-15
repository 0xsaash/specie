#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: submitanchor is refused when the node tracks no Bitcoin SPV chain.

Without -btcanchorcheckpoint the node cannot measure how deep an anchor is buried in real Bitcoin
work. Raising the durable, irreversible finality floor on a caller-attested depth would let a
fabricated low-difficulty header lock the node's chain against an honest reorg, so the RPC
refuses outright and the floor stays at 0.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_raises_rpc_error


class RequiresSpvTest(SpecieTestFramework):
    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 5)
        assert_equal(node.getblockcount(), 5)
        assert_equal(node.getfinalityinfo()["finality_floor"], 0)

        dummy_hdr = "00" * 80
        dummy_tx = "02000000" + "00"
        assert_raises_rpc_error(-8, "requires the node's own Bitcoin SPV chain",
                                node.submitanchor, dummy_hdr, dummy_tx, [], 0, 6)
        # Header feeding is refused the same way: -1 accepted, no tip.
        res = node.submitbtcheaders([dummy_hdr])
        assert_equal((res["accepted"], res["tip_height"]), (-1, -1))

        assert_equal(node.getfinalityinfo()["finality_floor"], 0)
        print("  bitcoin-anchor: submitanchor refused without a tracked SPV chain (no caller-attested depth)")


if __name__ == "__main__":
    RequiresSpvTest().main()
