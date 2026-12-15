#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks the raw and JSON forms returned by the getblock RPC.
Verbosity 0 returns the serialized block in the P2P CBlock wire form:
header(292) || CompactSize(body) || body. The test parses it with the functional CBlock,
checks the hash matches and that re-serializing gives the same bytes.
Verbosity 1 must return JSON describing the same block: height, parent, confirmations and the
coinbase paid to the mining owner. An unknown hash is refused with -5.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.messages import CBlock, from_hex
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_raises_rpc_error


class GetBlockRawTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 3)
        h = node.getbestblockhash()

        raw = node.getblock(h, 0)
        assert isinstance(raw, str), "verbosity 0 must return a hex string, not JSON"

        cb = from_hex(CBlock(), raw)
        assert_equal(cb.hash_hex, h)
        assert len(cb.m_specie_body) > 0, "body present (coinbase at least)"
        assert_equal(cb.serialize().hex(), raw)

        j = node.getblock(h, 1)
        assert_equal(j["hash"], h)
        assert_equal(j["height"], 3)
        assert_equal(j["confirmations"], 1)
        assert_equal(j["previousblockhash"], node.getblockhash(2))
        assert_equal(j["nTx"], 1)
        assert_equal(j["tx"], [])
        assert_equal(len(j["coinbase"]), 1)
        assert_equal(j["coinbase"][0]["amount"], 50_000_000)
        assert_equal(j["coinbase"][0]["owner"], CANONICAL_OWNER)
        assert_equal(len(j["stateroot"]), 96)

        j1 = node.getblock(node.getblockhash(1), 1)
        assert_equal(j1["height"], 1)
        assert_equal(j1["confirmations"], 3)
        assert_equal(j1["previousblockhash"], node.getblockhash(0))
        assert j1["coinbase"][0]["salt"] != j["coinbase"][0]["salt"]

        assert_raises_rpc_error(-5, "Block not found", node.getblock, "de" * 32, 0)


if __name__ == "__main__":
    GetBlockRawTest().main()
