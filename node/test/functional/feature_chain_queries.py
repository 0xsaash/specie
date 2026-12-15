#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the chain-query RPCs agree with each other on a real node.

After mining a few blocks it walks genesis to tip and checks that getblockhash, getblock and
getblockheader report the same height and hash, that previousblockhash links form an unbroken
chain back to genesis, and that chainwork strictly increases. It also checks that
getbestblockhash is the hash at the tip height, that nextblockhash links forward at every height
and is absent at the tip, that confirmations count down from the tip, and that an out-of-range
getblockhash (above the tip or negative) returns an RPC error.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_greater_than, assert_raises_rpc_error


class ChainQueriesTest(SpecieTestFramework):
    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 6)
        n = node.getblockcount()
        assert_equal(n, 6)
        assert_equal(node.getbestblockhash(), node.getblockhash(n))

        prev = None
        last_work = -1
        for h in range(n + 1):
            bh = node.getblockhash(h)
            blk = node.getblock(bh, 1)
            hdr = node.getblockheader(bh)
            assert_equal(blk["height"], h)
            assert_equal(blk["hash"], bh)
            assert_equal(hdr["height"], h)
            assert_equal(hdr["hash"], bh)
            assert_equal(hdr["previousblockhash"] if h > 0 else None,
                         prev if h > 0 else None)
            if h > 0:
                assert_equal(blk["previousblockhash"], prev)
            else:
                assert "previousblockhash" not in blk and "previousblockhash" not in hdr, (blk, hdr)
            assert_equal(blk["confirmations"], n - h + 1)
            assert_equal(hdr["confirmations"], n - h + 1)
            if h < n:
                assert_equal(blk["nextblockhash"], node.getblockhash(h + 1))
                assert_equal(hdr["nextblockhash"], node.getblockhash(h + 1))
            else:
                assert "nextblockhash" not in blk and "nextblockhash" not in hdr, (blk, hdr)
            work = int(blk["chainwork"], 16)
            assert_greater_than(work, last_work)
            last_work = work
            prev = bh

        assert_equal(node.getblock(node.getblockhash(0), 1)["nextblockhash"], node.getblockhash(1))

        assert_raises_rpc_error(None, None, node.getblockhash, n + 1)
        assert_raises_rpc_error(None, None, node.getblockhash, -1)


if __name__ == "__main__":
    ChainQueriesTest().main()
