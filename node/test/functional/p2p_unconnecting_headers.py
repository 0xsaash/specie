#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_unconnecting_headers: an orphan (unconnecting) header makes the node try to fill the gap.

When a peer sends `headers` whose first parent the node does not have, the node replies with
`getheaders` from its best header to connect the chain and does not disconnect the peer. The test
answers the node's on-connect getheaders first (the node sends at most one getheaders per peer until
it is answered), then sends a well-formed header with an unknown hashPrevBlock and asserts the node
asks for headers with a locator starting at its tip and keeps the peer.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface, p2p_lock
from test_framework.messages import CBlockHeader, msg_headers
from test_framework.util import CANONICAL_OWNER, assert_equal


class UnconnectingHeadersTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.extra_args = [["-debug=net"]]

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 1)
        gen = node.getblockheader(node.getblockhash(0))

        peer = node.add_p2p_connection(P2PInterface())
        h = CBlockHeader()
        h.nVersion = 1
        h.hashPrevBlock = int("ab" * 32, 16)
        h.payloadRoot = h.stateRoot = h.ringRoot = h.executionRoot = 0
        h.nTime = int(gen["time"]) + 1
        h.nBits = int(gen["bits"], 16)
        h.nNonce = 0
        h.rulesVersion = 1
        h.extraNonce = 0
        # The header needs valid proof of work to pass the anti-DoS pre-check before the node
        # reaches the unconnecting-headers path.
        h.grind_pow()

        # The node sends its own getheaders on connect and holds further getheaders to this peer
        # until it answers. Answer it with an empty headers message, then drop it, so only the reply
        # to the unconnecting header can satisfy the wait below.
        peer.wait_for_getheaders(timeout=20)
        peer.send_and_ping(msg_headers([]))
        with p2p_lock:
            peer.last_message.pop("getheaders", None)
            before = peer.message_count["getheaders"]

        with node.assert_debug_log(["missing prev block %064x, sending getheaders" % h.hashPrevBlock]):
            peer.send_without_ping(msg_headers([h]))
            peer.wait_until(lambda: peer.message_count["getheaders"] > before, timeout=20)
        gh = peer.last_message["getheaders"]
        assert_equal(gh.locator.vHave[0], int(node.getbestblockhash(), 16))
        assert_equal(gh.hashstop, 0)
        peer.sync_with_ping()
        assert peer.is_connected
        assert_equal(node.getblockcount(), 1)


if __name__ == "__main__":
    UnconnectingHeadersTest().main()
