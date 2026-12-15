#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_tx_relay: a mininode relays a transaction to the node over P2P.

A Specie tx travels as a length-prefixed opaque serialized blob in a `tx` message. Using the
committed WOTS+-signed fixture (coinbase matured first), a valid spend relayed over P2P enters the
node's mempool, and a consensus-invalid (bad-signature) tx gets the relaying peer discouraged and
disconnected. A bad-signature tx that conflicts with a pooled spend is dropped without punishment.
The node must be out of initial block download (it ignores txs then), so the test mines first.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_generic, ser_string
from test_framework.util import COINBASE_MATURITY, assert_equal, wait_until

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")



def tx_message(wire_hex):
    """Build a `tx` P2P message carrying the Specie tx wire bytes as a length-prefixed blob."""
    return msg_generic(b"tx", ser_string(bytes.fromhex(wire_hex)))


class TxRelayP2PTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.extra_args = [["-debug=net"]]

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)
        assert_equal(node.getrawmempool(), [])

        # Sent first, while the pool is empty: once the spend is pooled, the same bad tx is a conflict,
        # settled before the signature verify, so its sender is not punished.
        bad_peer = node.add_p2p_connection(P2PInterface())
        bad_id = max(p["id"] for p in node.getpeerinfo())
        with node.assert_debug_log(["Misbehaving: peer=%d: bad-txns-invalid" % bad_id]):
            bad_peer.send_without_ping(tx_message(fx["bad_sig"]))
            bad_peer.wait_for_disconnect(timeout=20)
        assert_equal(node.getrawmempool(), [])

        peer = node.add_p2p_connection(P2PInterface())
        peer.send_without_ping(tx_message(fx["spend"]))
        wait_until(lambda: fx["spend_txid"] in node.getrawmempool(), timeout=20)
        peer.sync_with_ping()
        assert peer.is_connected

        conflict_peer = node.add_p2p_connection(P2PInterface())
        with node.assert_debug_log([], unexpected_msgs=["Misbehaving"]):
            conflict_peer.send_without_ping(tx_message(fx["bad_sig"]))
            conflict_peer.sync_with_ping()
        assert conflict_peer.is_connected, "a CONFLICTING bad-sig tx is dropped quietly (verify never ran)"

        assert fx["spend_txid"] in node.getrawmempool()
        assert_equal(node.getblockcount(), 1 + COINBASE_MATURITY)


if __name__ == "__main__":
    TxRelayP2PTest().main()
