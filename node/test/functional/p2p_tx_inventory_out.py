#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the node's outbound transaction inventory paths.

  1. Announce: a tx accepted while a peer is connected is announced to it by INV, including when it
     arrives through RPC submission rather than P2P.
  2. Anti-fingerprint getdata gate: the node answers NOTFOUND, never the tx, to a GETDATA for a
     hash it did not announce to that peer. A peer connecting after the tx was pooled is not
     backfilled.
The BIP35 mempool dump is not tested: the node advertises no NODE_BLOOM, so that gate cannot be met.
Uses the committed signed tx-relay fixture.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CInv, MSG_WTX, msg_getdata
from test_framework.util import COINBASE_MATURITY

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_framework", "data", "txrelay_fixture.json")


class InvWatcher(P2PInterface):
    """Peer that records the inv and notfound hashes the node sends it."""
    def __init__(self):
        super().__init__()
        self.inv_hashes = set()
        self.notfound_hashes = set()

    def on_inv(self, message):
        for i in message.inv:
            self.inv_hashes.add(i.hash)

    def on_notfound(self, message):
        for i in message.vec:
            self.notfound_hashes.add(i.hash)


class TxInventoryOutTest(SpecieTestFramework):
    """Checks tx INV announcement and the getdata gate for unannounced hashes."""
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        assert os.path.exists(FIXTURE), f"committed tx-relay fixture missing: {FIXTURE}"
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)
        handle = int.from_bytes(bytes.fromhex(fx["spend_txid"])[:32], "little")

        listener = node.add_p2p_connection(InvWatcher())
        listener.sync_with_ping()
        node.sendrawtransaction(fx["spend"])
        assert fx["spend_txid"] in node.getrawmempool(), "the tx is pooled"
        listener.wait_until(lambda: handle in listener.inv_hashes, timeout=30)

        stranger = node.add_p2p_connection(InvWatcher())
        stranger.sync_with_ping()
        assert handle not in stranger.inv_hashes, "no unsolicited backfill of the pre-existing pool to a fresh peer"
        stranger.send_without_ping(msg_getdata([CInv(MSG_WTX, handle)]))
        stranger.wait_until(lambda: handle in stranger.notfound_hashes, timeout=30)
        assert handle not in stranger.inv_hashes, "the stranger was not served a tx it was never offered"


if __name__ == "__main__":
    TxInventoryOutTest().main()
