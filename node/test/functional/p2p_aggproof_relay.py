#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a node handles hostile aggregate-proof relay without storing forgeries or banning
honest peers.

A mininode answers the node's aggregate request with crafted `aggproof` messages against a
-verifymock node:
  1. A forged aggregate for a real ancestor fails verification against the node's own chain, so
     the sender is disconnected and the forgery is never stored or relayed.
  2. An aggregate for an unknown ancestor cannot be verified yet; it is ignored without
     punishment, because a peer that is ahead of us is not misbehaving.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.aggproof import SolicitedResponder
from test_framework.p2p import P2PInterface
from test_framework.util import CANONICAL_OWNER, assert_equal, rpc_port, p2p_port



class P2PAggproofRelayTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-verifymock=1", "-debug=net"])
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 10)
        real_ancestor = int(node.getblockhash(3), 16)

        bad = node.add_p2p_connection(SolicitedResponder())
        assert_equal(node.getconnectioncount(), 1)
        # The peer must answer a request: an unsolicited push is discarded before verification,
        # so only a solicited answer can be judged forged.
        with node.assert_debug_log(["Misbehaving: peer=0: invalid aggproof aggregate"]):
            bad.solicit_and_answer(real_ancestor, b"\xde\xad\xbe\xef" * 8)
            bad.wait_for_disconnect(timeout=20)
        assert_equal(node.getaggregate(node.getblockhash(3))["stored"], False)
        print("  [forged] aggproof with a bad aggregate for a real ancestor → sender DISCONNECTED, not stored")

        unknown = 0xdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef
        peer = node.add_p2p_connection(SolicitedResponder())
        with node.assert_debug_log(["from peer=1 — rc=-1 (ancestor unknown, cannot verify yet)"],
                                   unexpected_msgs=["Misbehaving"]):
            peer.solicit_and_answer(unknown, b"\x11" * 32)
            peer.sync_with_ping(timeout=20)
        assert peer.is_connected, "unknown-ancestor aggproof must NOT get the sender banned"
        assert_equal(node.getconnectioncount(), 1)
        print("  [unknown] aggproof for an unknown ancestor → ignored, sender stays connected (no false ban)")
        print("p2p_aggproof_relay OK: verify-before-store rejects+bans a forged proof; an unknown ancestor is "
              "ignored without punishment")


if __name__ == "__main__":
    P2PAggproofRelayTest().main()
