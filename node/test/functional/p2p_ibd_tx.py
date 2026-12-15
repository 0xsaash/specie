#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_ibd_tx: tx relay is suppressed during initial block download (IBD) and resumes on leaving it.

  (1) A fresh genesis-only node is in IBD. An announced tx is not requested (the request scheduler
      is IBD-gated, so no GETDATA is scheduled) and the announcing peer is not punished.
  (2) Leaving IBD does not trigger a mempool dump: the node never sends peers a MEMPOOL request.
  (3) Once out of IBD, the same announcement from a fresh peer is requested (GETDATA).

Uses the committed WOTS+ tx-relay fixture for a real tx digest to announce.
"""
import json
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import NONPREF_PEER_TX_DELAY, P2PInterface
from test_framework.messages import CInv, MSG_WTX, msg_inv
from test_framework.util import COINBASE_MATURITY

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_framework", "data", "txrelay_fixture.json")


class Announcer(P2PInterface):
    """A peer that records the hashes the node requests with getdata."""
    def __init__(self):
        super().__init__()
        self.getdata_hashes = set()

    def on_getdata(self, message):
        for inv in message.inv:
            self.getdata_hashes.add(inv.hash)


class IbdTxTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        assert os.path.exists(FIXTURE), f"committed tx-relay fixture missing: {FIXTURE}"
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        handle = int.from_bytes(bytes.fromhex(fx["spend_txid"])[:32], "little")

        assert node.getblockchaininfo()["initialblockdownload"] is True, "a genesis-only node is in IBD"

        ibd_peer = node.add_p2p_connection(Announcer())
        ibd_peer.sync_with_ping()
        ibd_peer.send_without_ping(msg_inv([CInv(MSG_WTX, handle)]))
        ibd_peer.sync_with_ping()
        # Wait past NONPREF_PEER_TX_DELAY, the longest delay a request to an inbound peer can be
        # scheduled with, before concluding nothing was scheduled.
        time.sleep(NONPREF_PEER_TX_DELAY + 2)
        ibd_peer.sync_with_ping()
        assert node.getblockchaininfo()["initialblockdownload"] is True
        assert handle not in ibd_peer.getdata_hashes, "IBD: an announced tx must not be requested (scheduler is IBD-gated)"
        assert ibd_peer.is_connected, "an unsolicited inv during IBD is not a protocol violation — no disconnect"

        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)
        assert node.getblockchaininfo()["initialblockdownload"] is False, "mining a recent chain leaves IBD"
        ibd_peer.sync_with_ping()
        assert ibd_peer.message_count.get("mempool", 0) == 0, "leaving IBD must not send peers a MEMPOOL dump request"

        peer = node.add_p2p_connection(Announcer())
        peer.sync_with_ping()
        start = time.time()
        peer.send_without_ping(msg_inv([CInv(MSG_WTX, handle)]))
        peer.wait_until(lambda: handle in peer.getdata_hashes, timeout=30)
        # The same wait as the IBD phase is long enough for a request to go out.
        assert time.time() - start < NONPREF_PEER_TX_DELAY + 2, "out-of-IBD request slower than the IBD wait"


if __name__ == "__main__":
    IbdTxTest().main()
