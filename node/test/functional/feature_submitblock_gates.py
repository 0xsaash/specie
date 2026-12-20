#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: connect-path consensus gates, end to end over RPC on a real node.
Counterpart of the C++ connect_path_matrix_test. From one honest getblocktemplate, a flipped byte
in each header-bound root must be rejected independently by submitblock with the tip hash unchanged:
payloadRoot, stateRoot, ringRoot, executionRoot and bridgeRoot (the live bridge commitment).
Submitting each block twice shows whether the node remembers the first rejection.
The untouched template then connects, showing each rejection came from the tampered field alone.
Blocks are rebuilt with the re-serializing block codec in test_framework/blocktools.py.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_not_equal
from test_framework.blocktools import (block_from_template, tamper_byte,
                                       OFF_PAYLOAD_ROOT, OFF_STATE_ROOT,
                                       OFF_RING_ROOT, OFF_EXEC_ROOT, OFF_BRIDGE_ROOT)

# submitblock verdicts for the first and a repeated submission of the same tampered block.
# A body that disagrees with payloadRoot leaves the header eligible for a matching body.
# With a matching payloadRoot, the node remembers ring and execution root failures before
# indexing, and state and bridge root failures at connect time.
UNCACHED_REJECT = ("rejected", "rejected")
CACHED_REJECT = ("rejected", "duplicate-invalid")


class SubmitBlockGatesTest(SpecieTestFramework):
    def run_test(self):
        node = self.nodes[0]

        gbt = node.getblocktemplate(CANONICAL_OWNER)
        assert_equal(node.submitblock(block_from_template(gbt)), None)
        assert_equal(node.getblockcount(), 1)

        tip1 = node.getbestblockhash()
        for name, off, verdicts in (("payloadRoot", OFF_PAYLOAD_ROOT, UNCACHED_REJECT),
                                    ("stateRoot", OFF_STATE_ROOT, CACHED_REJECT),
                                    ("ringRoot", OFF_RING_ROOT, CACHED_REJECT),
                                    ("executionRoot", OFF_EXEC_ROOT, CACHED_REJECT),
                                    ("bridgeRoot", OFF_BRIDGE_ROOT, CACHED_REJECT)):
            gbt = node.getblocktemplate(CANONICAL_OWNER)
            bad = tamper_byte(block_from_template(gbt), off)
            res = node.submitblock(bad)
            assert_not_equal(res, None, error_message=f"{name} tamper must be rejected")
            again = node.submitblock(bad)
            assert_equal((name, res, again), (name,) + verdicts)
            assert_equal(node.getblockcount(), 1)
            assert_equal(node.getbestblockhash(), tip1)

        gbt = node.getblocktemplate(CANONICAL_OWNER)
        assert_equal(node.submitblock(block_from_template(gbt)), None)
        assert_equal(node.getblockcount(), 2)


if __name__ == "__main__":
    SubmitBlockGatesTest().main()
