#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_unrequested_blocks: fork choice when a block's parent is known as a header but not a body.

Two unconnected nodes: B mines one block (tip B1), A mines two (A1, A2), so A2 outworks B1. A peer
of B delivers A1's header only, then A2 as a full block. B must keep both headers, store A2's body,
stay on B1, and park A2 until A1's body arrives; then it connects A1 and A2 and the tip becomes A2.
Guards two failures: connecting through the body-less A1 and wrongly marking it invalid, and
rejecting the higher-work A2 and punishing the peer instead of parking it.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CBlock, CBlockHeader, msg_block, msg_headers, from_hex
from test_framework.util import CANONICAL_OWNER, CANONICAL_OWNER2, assert_equal


class UnrequestedBlocksTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2
        self.extra_args = [["-debug=net"]] * 2

    def run_test(self):
        a, b = self.nodes[0], self.nodes[1]
        # Distinct owners: mining is deterministic, so the same owner at the same height gives the
        # identical block, and B must hold a block A lacks.
        b.generatetoowner(CANONICAL_OWNER2, 1)
        a.generatetoowner(CANONICAL_OWNER, 2)

        a1h, a2h = a.getblockhash(1), a.getblockhash(2)
        a1 = from_hex(CBlock(), a.getblock(a1h, 0))
        a2 = from_hex(CBlock(), a.getblock(a2h, 0))
        assert_equal(a1.hash_hex, a1h)
        assert_equal(a2.hash_hex, a2h)

        peer = b.add_p2p_connection(P2PInterface())

        peer.send_and_ping(msg_headers([CBlockHeader(a1)]))
        b1h = b.getbestblockhash()
        peer.send_and_ping(msg_block(a2))
        assert_equal(b.getblockcount(), 1)
        assert_equal(b.getbestblockhash(), b1h)
        assert peer.is_connected, "a parked higher-work block is not a reason to punish its sender"

        peer.send_and_ping(msg_block(a1))
        peer.wait_until(lambda: b.getblockcount() == 2, timeout=20)
        assert_equal(b.getbestblockhash(), a2h)
        assert_equal(b.getblockhash(1), a1h)
        assert peer.is_connected


if __name__ == "__main__":
    UnrequestedBlocksTest().main()
