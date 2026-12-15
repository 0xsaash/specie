#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: an invalidated block stays invalid across a node restart.

Recovery rebuilds only the active chain, so an off-chain block marked invalid must be reloaded
from a durable failed-block marker; otherwise it would vanish from the index and be re-mineable.
The test invalidates the tip, restarts, and checks getchaintips still reports it as 'invalid'.
Re-mining the identical block after the restart is refused, because the reloaded mark still
covers it. It then checks reconsiderblock reorgs back onto the block and that this survives a
second restart. Finally it invalidates a block that has descendants: only that block's mark is
stored, so the restart must re-mark the descendants, and the node must not return to their branch.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_raises_rpc_error

N = 5


def invalid_tip(node, h):
    """Return the getchaintips entry for hash h if reported 'invalid', else None."""
    for t in node.getchaintips():
        if t["hash"] == h and t["status"] == "invalid":
            return t
    return None


class InvalidatePersistsRestartTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, N)
        assert_equal(node.getblockcount(), N)
        bad = node.getblockhash(N)
        parent = node.getblockhash(N - 1)

        node.invalidateblock(bad)
        assert_equal(node.getblockcount(), N - 1)
        assert node.getbestblockhash() != bad
        assert_equal(node.getbestblockhash(), parent)
        assert_equal(invalid_tip(node, bad)["height"], N)
        assert invalid_tip(node, bad) is not None, "before restart: the invalidated block is reported 'invalid'"

        self.restart_node(0)

        assert_equal(node.getblockcount(), N - 1)
        assert node.getbestblockhash() != bad
        assert_equal(node.getbestblockhash(), parent)
        assert_equal(invalid_tip(node, bad)["height"], N)
        assert invalid_tip(node, bad) is not None, \
            ("after restart: the invalidated block must still be reported 'invalid' (reloaded from the "
             "durable failed-block set)")

        # Regtest mining is deterministic, so mining to the same owner rebuilds the identical
        # block; the reloaded failed mark must keep it from connecting.
        assert_raises_rpc_error(-32603, "ConnectCoinbaseBlock failed", node.generatetoowner, CANONICAL_OWNER, 1)
        assert_equal(node.getbestblockhash(), parent)
        assert invalid_tip(node, bad) is not None

        node.reconsiderblock(bad)
        assert invalid_tip(node, bad) is None, "after reconsider: the block is no longer 'invalid'"
        assert_equal(node.getbestblockhash(), bad)
        assert_equal(node.getblockcount(), N)

        self.restart_node(0)
        assert_equal(node.getbestblockhash(), bad)
        assert_equal(node.getblockcount(), N)
        assert invalid_tip(node, bad) is None, \
            "after reconsider + restart: the block stays valid (the un-fail survived recovery)"

        # A block with descendants: the descendants must come back invalid after a restart.
        node.generatetoowner(CANONICAL_OWNER, 3)
        assert_equal(node.getblockcount(), N + 3)
        root = node.getblockhash(N + 1)
        branch_tip = node.getblockhash(N + 3)
        node.invalidateblock(root)
        assert_equal(node.getbestblockhash(), bad)
        assert_equal(invalid_tip(node, branch_tip)["height"], N + 3)

        self.restart_node(0)
        assert_equal(node.getbestblockhash(), bad)
        assert_equal(node.getblockcount(), N)
        assert invalid_tip(node, branch_tip) is not None, \
            "after restart: descendants of an invalidated block must still be reported 'invalid'"
        assert_equal(len([t for t in node.getchaintips() if t["status"] != "invalid" and t["hash"] != bad]), 0)

        print("feature_invalidate_persists_restart OK: invalidation persists across restart, reconsider "
              "un-fails it, the un-fail also survives restart, and descendants stay invalid")


if __name__ == "__main__":
    InvalidatePersistsRestartTest().main()
