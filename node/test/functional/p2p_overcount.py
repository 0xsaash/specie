#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license
"""p2p_overcount: per-message count caps are enforced before any count-driven allocation.

net_processing bounds inbound element counts (MAX_HEADERS_RESULTS=2000, MAX_INV_SZ=50000,
MAX_LOCATOR_SZ=101), and the header cap is checked before headers.resize(nCount). That ordering is
the defense: a resize() or reserve() above the check would let a peer claim a huge count and force
an unbounded allocation on the shared message-handler thread.

Each case uses a fresh peer (the cap triggers misbehavior, discouragement and disconnect) and
asserts the node is unharmed. The headers case sends a raw message claiming about 16M headers with
no header bytes: a cheap reject if the check comes first, a multi-GB allocation otherwise.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.p2p import P2PInterface
from test_framework.messages import (
    msg_inv, msg_getheaders, msg_generic, CInv, MSG_BLOCK, ser_compact_size,
)
from test_framework.util import assert_equal, rpc_port, p2p_port


class OverCountTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-debug=net"])
        self.nodes.append(node)

    @staticmethod
    def peer_id(node):
        """Returns the node-side id of the most recently connected peer."""
        return max(p["id"] for p in node.getpeerinfo())

    def run_test(self):
        node = self.nodes[0]

        # Each cap is checked at its exact boundary: the cap itself is accepted, one more disconnects.
        p = node.add_p2p_connection(P2PInterface())
        p.send_and_ping(msg_inv(inv=[CInv(MSG_BLOCK, 1) for _ in range(50000)]))
        assert p.is_connected, "an inv of exactly MAX_INV_SZ=50000 entries must be accepted"
        with node.assert_debug_log(["Misbehaving: peer=%d: inv message size = 50001" % self.peer_id(node)]):
            p.send_without_ping(msg_inv(inv=[CInv(MSG_BLOCK, 1) for _ in range(50001)]))
            p.wait_for_disconnect(timeout=30)

        p = node.add_p2p_connection(P2PInterface())
        with node.assert_debug_log(["Misbehaving: peer=%d: headers message size = 16000000" % self.peer_id(node)]):
            p.send_without_ping(msg_generic(b"headers", ser_compact_size(16_000_000)))
            p.wait_for_disconnect(timeout=30)

        p = node.add_p2p_connection(P2PInterface())
        gh = msg_getheaders()
        gh.locator.vHave = [i + 1 for i in range(101)]
        gh.hashstop = 0
        p.send_and_ping(gh)
        assert p.is_connected, "a locator of exactly MAX_LOCATOR_SZ=101 entries must be accepted"
        gh.locator.vHave = [i + 1 for i in range(102)]
        with node.assert_debug_log(["getheaders locator size 102 > 101"]):
            p.send_without_ping(gh)
            p.wait_for_disconnect(timeout=30)

        assert_equal(node.getblockcount(), 0)
        print("  overcount: inv 50000 ok/50001 cut, headers~16M (pre-resize reject), locator 101 ok/102 cut; node unharmed")


if __name__ == "__main__":
    OverCountTest().main()
