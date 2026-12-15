#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_mempool_dump: a BIP35 MEMPOOL request from a permitted peer is answered with the pool.

The node replies to MEMPOOL with INV messages announcing every txid in its live pool. The test
covers the whole path: -whitelist grants the peer the Mempool permission, and the dump lists the
pool's txids.

A peer that connects after a tx is pooled is not backfilled by relay, so MEMPOOL is the only way it
learns the existing pool. A negative control checks the peer receives nothing until it asks.
Uses the committed WOTS+ tx-relay fixture.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_mempool
from test_framework.util import COINBASE_MATURITY, rpc_port, p2p_port

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_framework", "data", "txrelay_fixture.json")


class InvWatcher(P2PInterface):
    def __init__(self):
        super().__init__()
        self.inv_hashes = set()

    def on_inv(self, message):
        for i in message.inv:
            self.inv_hashes.add(i.hash)


class MempoolDumpTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        dd = os.path.join(self.tmpdir, "node0")
        node = TestNode(0, dd, rpc_port(0), p2p_port(0))
        node.start(["-whitelist=mempool@127.0.0.1"])
        self.nodes.append(node)

    def run_test(self):
        assert os.path.exists(FIXTURE), f"committed tx-relay fixture missing: {FIXTURE}"
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)
        node.sendrawtransaction(fx["spend"])
        assert fx["spend_txid"] in node.getrawmempool(), "the tx is pooled"
        handle = int.from_bytes(bytes.fromhex(fx["spend_txid"])[:32], "little")

        peer = node.add_p2p_connection(InvWatcher())
        peer.sync_with_ping()
        assert handle not in peer.inv_hashes, "negative control: no unsolicited backfill of the pre-existing pool"

        peer.send_without_ping(msg_mempool())
        peer.wait_until(lambda: handle in peer.inv_hashes, timeout=30)


if __name__ == "__main__":
    MempoolDumpTest().main()
