#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_tx_request: the node requests an announced tx (inv, getdata, tx), the pull half of relay.

p2p_tx_relay pushes a tx unsolicited; this test covers the pull path. The mininode announces a tx
by `inv` (MSG_WTX; wtxidrelay is negotiated and wtxid equals txid for witness-free Specie), the
node answers with `getdata`, the mininode serves the tx, and it lands in the mempool. Uses the
committed WOTS+-signed fixture, with the coinbase matured first.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CInv, MSG_WTX, msg_inv, msg_generic, ser_string
from test_framework.util import COINBASE_MATURITY, wait_until

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")



class TxAnnouncer(P2PInterface):
    """Peer that announces one tx by inv and serves it when the node sends getdata."""
    target_txid = None
    wire_hex = None
    served = False

    def on_getdata(self, message):
        for inv in message.inv:
            if self.target_txid is not None and inv.hash == self.target_txid:
                self.send_without_ping(msg_generic(b"tx", ser_string(bytes.fromhex(self.wire_hex))))
                self.served = True


class TxRequestTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)

        peer = TxAnnouncer()
        # The txid is 48 bytes, but the inv/getdata handle is its first 32 bytes.
        peer.target_txid = int.from_bytes(bytes.fromhex(fx["spend_txid"])[:32], "little")
        peer.wire_hex = fx["spend"]
        node.add_p2p_connection(peer)

        peer.send_without_ping(msg_inv([CInv(MSG_WTX, peer.target_txid)]))
        peer.wait_until(lambda: peer.served, timeout=30)
        wait_until(lambda: fx["spend_txid"] in node.getrawmempool(), timeout=20)


if __name__ == "__main__":
    TxRequestTest().main()
