#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a reorg onto a heavier branch whose tip is invalid settles on the valid prefix.

A node offered a strictly heavier branch disconnects its chain to the fork and connects the branch.
If a block fails to connect, it marks that block invalid and settles on the best valid chain.
Here B mines 2 blocks and A mines 3 with A3's stateRoot tampered (well formed but state-invalid).
A mininode delivers A1, A2, A3 to B. After A3 the tip must be A2 at height 2, never the tampered A3,
and the node must stay alive and keep serving RPC.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CBlock, msg_block, from_hex
from test_framework.util import CANONICAL_OWNER, CANONICAL_OWNER2, assert_equal, wait_until


class ReorgInvalidTipTest(SpecieTestFramework):
    """Checks the node ends on the valid prefix after a heavier branch fails at its tip."""
    def set_test_params(self):
        self.num_nodes = 2
        self.extra_args = [["-debug=net"]] * 2

    def run_test(self):
        a, b = self.nodes[0], self.nodes[1]
        b.generatetoowner(CANONICAL_OWNER2, 2)
        a.generatetoowner(CANONICAL_OWNER, 3)

        a1 = from_hex(CBlock(), a.getblock(a.getblockhash(1), 0))
        a2 = from_hex(CBlock(), a.getblock(a.getblockhash(2), 0))
        a3 = from_hex(CBlock(), a.getblock(a.getblockhash(3), 0))
        a2h = a2.hash_hex

        a3.stateRoot ^= 1
        a3.grind_pow()
        a3_bad = a3.hash_hex

        peer = b.add_p2p_connection(P2PInterface())
        peer.send_and_ping(msg_block(a1))
        peer.send_and_ping(msg_block(a2))
        assert_equal(b.getblockcount(), 2)
        assert_equal(b.getbestblockhash(), b.getblockhash(2))

        with b.assert_debug_log(["rejected/parked by CommitResult::STATE_MISMATCH",
                                 "InvalidBlockFound: block %s" % a3_bad[:16],
                                 "Misbehaving: peer=0"]):
            peer.send_without_ping(msg_block(a3))
            wait_until(lambda: b.getbestblockhash() == a2h, timeout=20)
            peer.wait_for_disconnect(timeout=20)
        assert_equal(b.getblockcount(), 2)
        assert b.getbestblockhash() != a3_bad
        b.generatetoowner(CANONICAL_OWNER, 1)
        assert_equal(b.getblockcount(), 3)


if __name__ == "__main__":
    ReorgInvalidTipTest().main()
