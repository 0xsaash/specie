#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""The Bitcoin-anchoring finality floor refuses a heavier reorg below the floor, end to end.

A real submitanchor RPC raises the finality floor on a real node. A competing chain with
strictly more work, propagated over P2P but branching below the floor, must then be refused
by fork choice. A control node without a floor takes the heavier fork, which shows the
refusal is caused by the floor and not by some other rejection.

  node0 (floor)  : chain A, floor raised via a self-confirmed anchor
  node1 (source) : chain B, different owner, diverges at block 1 so the fork point is genesis
  node2 (control): starts on A synced from node0, no floor, must adopt the heavier B

Then the fork-point boundary: node3 copies A up to FLOOR_H - 1 and mines a heavier branch from
there, which node0 refuses; node4 copies A up to FLOOR_H and mines a heavier branch from there,
which node0 adopts because the floor block itself is kept.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, CANONICAL_OWNER2, assert_equal, wait_until, rpc_port, p2p_port
from test_framework import btc_anchor

FLOOR_H = 5
A_HEIGHT = 12
B_HEIGHT = 14
REFUSAL_LOG = "Refusing reorg below the Bitcoin-final floor"


def _root_at_internal(node, h):
    return bytes.fromhex(node.getanchor(node.getblockcount() - h)["id"])


class AnchorReorgGuardTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 5

    def setup_nodes(self):
        self._checkpoint = btc_anchor.checkpoint_header()
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i))
            node.start(btc_anchor.anchor_args(self._checkpoint) if i == 0 else None)
            self.nodes.append(node)

    def _refusal_count(self, node):
        log = os.path.join(node.datadir, node.chain, "debug.log")
        if not os.path.exists(log):
            return 0
        with open(log) as f:
            return sum(1 for ln in f if REFUSAL_LOG in ln)

    def _refused(self, node):
        return self._refusal_count(node) > 0

    def _branch_from_a(self, nd, a_hashes, fork_h, height):
        """Copy chain A blocks 1..fork_h into an unconnected node, then mine a different branch to height."""
        src = self.nodes[0]
        for h in range(1, fork_h + 1):
            nd.submitblock(src.getblock(a_hashes[h - 1], 0))
        assert_equal(nd.getbestblockhash(), a_hashes[fork_h - 1])
        nd.generatetoowner(CANONICAL_OWNER2, height - fork_h)
        assert_equal(nd.getblockcount(), height)
        assert nd.getblockhash(fork_h + 1) != a_hashes[fork_h]
        return nd.getbestblockhash()

    def run_test(self):
        n0, n1, n2 = self.nodes[:3]

        n0.generatetoowner(CANONICAL_OWNER, A_HEIGHT)
        a_tip = n0.getbestblockhash()
        (hdr, tx), = btc_anchor.build_and_feed(n0, self._checkpoint, [(FLOOR_H, _root_at_internal(n0, FLOOR_H))])
        res = n0.submitanchor(hdr, tx, [], 0, 1)
        assert_equal(res["status"], "advanced")
        assert_equal(res["finality_floor"], FLOOR_H)

        self.connect_nodes(2, 0)
        self.sync_blocks([n0, n2], timeout=30)
        assert_equal(n2.getbestblockhash(), a_tip)
        assert_equal(n2.getfinalityinfo()["finality_floor"], 0)

        n1.generatetoowner(CANONICAL_OWNER2, B_HEIGHT)
        b_tip = n1.getbestblockhash()
        assert b_tip != a_tip

        self.connect_nodes(0, 1)
        self.connect_nodes(2, 1)

        wait_until(lambda: n2.getbestblockhash() == b_tip, timeout=45)
        wait_until(lambda: self._refused(n0), timeout=45)

        assert_equal(n0.getbestblockhash(), a_tip)
        assert_equal(n0.getblockcount(), A_HEIGHT)
        assert_equal(n0.getfinalityinfo()["finality_floor"], FLOOR_H)
        b_known = [t for t in n0.getchaintips() if t["hash"] == b_tip and t["height"] == B_HEIGHT]
        assert len(b_known) == 1 and b_known[0]["status"] != "active", n0.getchaintips()

        assert_equal(n2.getbestblockhash(), b_tip)
        assert_equal(n2.getblockcount(), B_HEIGHT)

        n3, n4 = self.nodes[3], self.nodes[4]
        a_hashes = [n0.getblockhash(h) for h in range(1, A_HEIGHT + 1)]

        # Fork point FLOOR_H - 1: one block below the floor, refused even with more work.
        c_tip = self._branch_from_a(n3, a_hashes, FLOOR_H - 1, B_HEIGHT + 2)
        before = self._refusal_count(n0)
        self.connect_nodes(3, 0)
        wait_until(lambda: any(t["hash"] == c_tip for t in n0.getchaintips()), timeout=45)
        wait_until(lambda: self._refusal_count(n0) > before, timeout=45)
        assert_equal(n0.getbestblockhash(), a_tip)
        assert_equal(n0.getfinalityinfo()["finality_floor"], FLOOR_H)

        # Fork point FLOOR_H: the floor block stays, so the heavier branch is adopted.
        d_height = B_HEIGHT + 4
        d_tip = self._branch_from_a(n4, a_hashes, FLOOR_H, d_height)
        self.connect_nodes(4, 0)
        wait_until(lambda: n0.getbestblockhash() == d_tip, timeout=45)
        assert_equal(n0.getblockcount(), d_height)
        assert_equal(n0.getblockhash(FLOOR_H), a_hashes[FLOOR_H - 1])
        assert_equal(n0.getfinalityinfo()["finality_floor"], FLOOR_H)

        print(f"  anchor-reorg-guard: node0 (floor={FLOOR_H}) REFUSED a heavier B@{B_HEIGHT} forking at genesis "
              f"(kept A@{A_HEIGHT}); floorless node2 took B@{B_HEIGHT} — finality held against more work; "
              f"fork at {FLOOR_H - 1} refused, fork at {FLOOR_H} adopted")


if __name__ == "__main__":
    AnchorReorgGuardTest().main()
