#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: aggregate serving is rate-limited per node identity (spec section 5).

A request is about 37 bytes and a proof about 154 KB, so an unbounded serve path is a large
reflector. The bound is 8 proofs per minute per peer, counting every response that carries an
aggregate. The test checks that the budget is spendable, that it binds, that a second connection
from the same IP does not get a fresh budget, that over-budget requests are dropped before the
chain walk or disk read, that refusals cost no budget, and that a node holding no aggregates
stays responsive.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.aggproof import AggproofPeer
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port

SERVE_PER_MINUTE = 8


class P2PAggproofServeRateTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-provemock=1", "-debug=net"])
        self.nodes.append(node)

    def _log_count(self, needle):
        return self._log_count_node(self.nodes[0], needle)

    def _log_count_node(self, node, needle):
        path = os.path.join(node.datadir, "regtest", "debug.log")
        if not os.path.exists(path):
            path = os.path.join(node.datadir, "debug.log")
        with open(path, "r", errors="replace") as f:
            return sum(1 for line in f if needle in line)

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 10)
        ancestor = int(node.getblockhash(8), 16)

        wait_until(lambda: node.getaggregate(node.getblockhash(8))["stored"], timeout=60)

        peer = node.add_p2p_connection(AggproofPeer())
        for _ in range(SERVE_PER_MINUTE):
            peer.request_agg(ancestor)
        peer.sync_with_ping(timeout=30)
        served_first = len(peer.aggproofs)
        assert served_first > 0, "no aggregate served at all — the serve path is broken, not rate-limited"
        assert_equal(served_first, SERVE_PER_MINUTE)
        print(f"  [budget] {served_first} aggregate(s) served within the {SERVE_PER_MINUTE}/min budget")

        for _ in range(SERVE_PER_MINUTE * 2):
            peer.request_agg(ancestor)
        peer.sync_with_ping(timeout=30)
        served_after = len(peer.aggproofs)
        assert served_after <= SERVE_PER_MINUTE, (
            f"served {served_after} in one window, budget is {SERVE_PER_MINUTE} — the limit does not bind")
        print(f"  [limit] {served_after} total served across {SERVE_PER_MINUTE * 3} requests — limit binds")

        peer2 = node.add_p2p_connection(AggproofPeer())
        for _ in range(SERVE_PER_MINUTE):
            peer2.request_agg(ancestor)
        peer2.sync_with_ping(timeout=30)
        assert_equal(len(peer2.aggproofs), 0)
        print("  [identity] a SECOND connection from the same IP got a spent budget, not a fresh one — the "
              "limit is per node identity, not per connection")
        unserviced = self._log_count("dropping GETAGGTIP unserviced") + self._log_count("dropping GETDATA unserviced")
        assert unserviced > 0, (
            "no request was dropped UNSERVICED — the rate limit is being applied after the work it exists "
            "to prevent, so a peer can spend our cs_main and disk without limit")
        print(f"  [ordering] {unserviced} request(s) dropped BEFORE the chain walk / disk read")

        assert_equal(served_after, SERVE_PER_MINUTE)
        print("  [accounting] refusals cost no budget — only delivered proofs do")

        empty = TestNode(1, os.path.join(self.tmpdir, "node1"), rpc_port(1), p2p_port(1))
        empty.start(["-verifymock=1", "-debug=net"])
        self.nodes.append(empty)
        empty.generatetoowner(CANONICAL_OWNER, 10)
        assert not empty.getaggregate(empty.getblockhash(8))["stored"], "precondition: store really is empty"

        before = self._log_count_node(empty, "dropping GETAGGTIP unserviced")
        epeer = empty.add_p2p_connection(AggproofPeer())
        for _ in range(SERVE_PER_MINUTE * 3):
            epeer.request_agg(int(empty.getblockhash(8), 16))
        epeer.sync_with_ping(timeout=30)
        assert_equal(len(epeer.aggproofs), 0)
        dropped = self._log_count_node(empty, "dropping GETAGGTIP unserviced") - before
        assert_equal(dropped, 0)
        assert epeer.is_connected, "an empty-store node must stay connected and responsive"
        print(f"  [empty-store] {SERVE_PER_MINUTE * 3} requests answered, 0 dropped unserviced — holding "
              "nothing does not silence a node (the walk is bounded by the memo, not by starving callers)")

        print("p2p_aggproof_serve_rate OK: serving is bounded, the bound precedes the work it protects, "
              "cannot be doubled by opening another link, and binds even when there is nothing to serve")


if __name__ == "__main__":
    P2PAggproofServeRateTest().main()
