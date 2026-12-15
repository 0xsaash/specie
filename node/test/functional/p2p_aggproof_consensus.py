#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_aggproof_consensus: the real fold verifier (specie_verify_aggregate) is live under -aggproof.

Unlike p2p_aggproof_relay, which uses the regtest -verifymock sentinel verifier, this node runs
-aggproof=1 and so installs the production fold verifier. Adversarial paths are driven through a
mininode to confirm the real verify decides acceptance:
  1. A forged aggregate (garbage SAGG bytes) for a real ancestor fails to decode or verify (rc>0),
     so the sender is penalised and disconnected and the forgery is never stored.
  2. An aggregate for an unknown ancestor cannot be resolved to public inputs (rc<0), so it is
     ignored without punishing the sender: a peer legitimately ahead of us must not be banned.
This proves the real verifier is wired into block validation and follows the rc taxonomy.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.aggproof import SolicitedResponder
from test_framework.p2p import P2PInterface
from test_framework.util import CANONICAL_OWNER, assert_equal, rpc_port, p2p_port

AGG_LAG = 6



class P2PAggproofConsensusTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-aggproof=1", "-debug=net"])
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, AGG_LAG)
        assert_equal(node.getblockcount(), AGG_LAG)
        real_ancestor = int(node.getblockhash(3), 16)

        bad = node.add_p2p_connection(SolicitedResponder())
        assert_equal(node.getconnectioncount(), 1)
        bad.solicit_and_answer(real_ancestor, b"\xde\xad\xbe\xef" * 40)
        bad.wait_for_disconnect(timeout=20)
        assert_equal(node.getaggregate(node.getblockhash(3))["stored"], False)
        print("  [forged] real verifier rejected a forged aggregate for a real ancestor → sender DISCONNECTED")

        unknown = 0xdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef
        peer = node.add_p2p_connection(SolicitedResponder())
        peer.solicit_and_answer(unknown, b"\x11" * 160)
        peer.sync_with_ping(timeout=20)
        assert peer.is_connected, "unknown-ancestor aggproof must NOT get the sender banned"
        assert_equal(node.getconnectioncount(), 1)
        print("  [unknown] aggproof for an unknown ancestor → ignored, sender stays connected (no false ban)")
        print("p2p_aggproof_consensus OK: the production specie_verify_aggregate is live under -aggproof — it "
              "rejects+bans a forged proof and ignores an unresolvable ancestor")


if __name__ == "__main__":
    P2PAggproofConsensusTest().main()
