#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the built-in dev miner (-mine=<height>) produces real, full PoW blocks.

At startup the node mines connectable blocks up to the target height through the generate path
(coinbase, body, state effects, a real Blake3 grind, verification). Real PoW is verified on every
network, so nothing opts in. The test checks that the chain reaches the target height, that each
block's PoW hash meets the target of its own bits, that every coinbase mints exactly the era-0
emission, and that mining stops at the target height.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import rpc_port, p2p_port, assert_equal, wait_until
from test_framework.messages import uint256_from_compact

ZERO32 = "0" * 64
TARGET = 4


class BuiltinMinerTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        dd = os.path.join(self.tmpdir, "node0")
        node = TestNode(0, dd, rpc_port(0), p2p_port(0))
        node.start([f"-mine={TARGET}"])
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]

        wait_until(lambda: node.getblockcount() == TARGET, timeout=120)
        assert_equal(node.getblockcount(), TARGET)

        for h in range(1, TARGET + 1):
            hdr = node.getblockheader(node.getblockhash(h))
            assert hdr["hashpow"] != ZERO32, f"mined block {h} carries a real Blake3 PoW"
            assert_equal(hdr["hashpow"], node.getblockhash(h))
            target = uint256_from_compact(int(hdr["bits"], 16))
            assert int(hdr["hashpow"], 16) <= target, (h, hdr["hashpow"], hdr["bits"])
            cb = node.getblock(node.getblockhash(h), 2)["coinbase"]
            assert_equal([int(x["amount"]) for x in cb], [50_000_000])

        # The miner stops at the target height.
        time.sleep(1)
        assert_equal(node.getblockcount(), TARGET)

        print(f"feature_builtin_miner OK: -mine={TARGET} mined {TARGET} real full PoW blocks (verified, coinbase minted)")


if __name__ == "__main__":
    BuiltinMinerTest().main()
