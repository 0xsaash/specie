#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license
"""Functional test: the per-peer inbound-tx token bucket caps a flood of well-formed junk txs.

A well-formed tx with random openings costs hashing plus many leveldb membership reads under
cs_main, and fails with a view-dependent verdict that carries no peer penalty. A unique txid also
avoids the recent-rejects filter. net_processing limits inbound tx processing per peer.
Once `spend` is pooled, `bad_sig` (same coin) is a well-formed unpunished conflict. Flooding it past
the burst must trip the limiter without punishing the peer. The -debug=net drop log is the only
observable, since a limited and a processed-then-rejected conflict otherwise look the same.
"""
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_generic, ser_string
from test_framework.util import COINBASE_MATURITY, assert_equal, wait_until, rpc_port, p2p_port

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")

CAPACITY = 128
REFILL_PER_SEC = 8
FLOOD = 400


def tx_message(wire_hex):
    """Builds a `tx` P2P message carrying the tx wire as a length-prefixed blob."""
    return msg_generic(b"tx", ser_string(bytes.fromhex(wire_hex)))


class TxRateLimitTest(SpecieTestFramework):
    """Checks flooding conflicting txs trips the limiter and the peer is not punished."""
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-debug=net"])
        self.nodes.append(node)

    def _ratelimit_hits(self):
        path = os.path.join(self.nodes[0].datadir, "regtest", "debug.log")
        if not os.path.exists(path):
            path = os.path.join(self.nodes[0].datadir, "debug.log")
        with open(path, "r", errors="replace") as f:
            return sum(1 for line in f if "inbound tx rate-limited" in line)

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)
        assert_equal(node.getrawmempool(), [])

        seed = node.add_p2p_connection(P2PInterface())
        seed.send_without_ping(tx_message(fx["spend"]))
        wait_until(lambda: fx["spend_txid"] in node.getrawmempool(), timeout=20)
        assert_equal(self._ratelimit_hits(), 0)

        flood = node.add_p2p_connection(P2PInterface())
        start = time.time()
        for _ in range(FLOOD):
            flood.send_without_ping(tx_message(fx["bad_sig"]))
        flood.sync_with_ping()
        elapsed = time.time() - start

        # A full bucket admits CAPACITY txs at once, plus REFILL_PER_SEC for each second the
        # flood took to arrive; every other tx is dropped with one log line.
        hits = self._ratelimit_hits()
        processed = FLOOD - hits
        ceiling = CAPACITY + int(REFILL_PER_SEC * elapsed) + 1
        print(f"  flood: {processed} processed, {hits} rate-limited, {elapsed:.2f}s")
        assert processed >= CAPACITY, f"bucket admitted {processed} < capacity {CAPACITY}"
        assert processed <= ceiling, f"bucket admitted {processed} > {ceiling} (capacity {CAPACITY} + refill)"
        assert flood.is_connected, "rate-limited txs are DROPPED, not punished -- unsolicited tx is no protocol violation"

        assert fx["spend_txid"] in node.getrawmempool()
        assert_equal(node.getblockcount(), 1 + COINBASE_MATURITY)


if __name__ == "__main__":
    TxRateLimitTest().main()
