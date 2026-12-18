#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: an aggregate nobody asked for is discarded without verification.

Verification is the expensive step (about 6.7 ms p50 at production parameters), so a peer that
could force verification on demand would hold a cheap CPU lever. Only aggregates that answer a
request of ours enter the verify path. The test watches the node's verify log, pairs the absence
of verification with a positive control (the discard log line), checks that a sustained flood
gets the sender disconnected, and that strikes decay so an honest slow peer is not banned.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.aggproof import UnsolicitedPusher
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port

MAX_UNSOLICITED_AGGPROOF = 8
UNSOLICITED_WINDOW = 4


class P2PAggproofUnsolicitedTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-provemock=1", "-debug=net", f"-aggunsolicitedwindow={UNSOLICITED_WINDOW}"])
        self.nodes.append(node)

    def _log_count(self, needle):
        path = os.path.join(self.nodes[0].datadir, "regtest", "debug.log")
        if not os.path.exists(path):
            path = os.path.join(self.nodes[0].datadir, "debug.log")
        with open(path, "r", errors="replace") as f:
            return sum(1 for line in f if needle in line)

    @staticmethod
    def peer_id(node):
        """Returns the node-side id of the most recently connected peer."""
        return max(p["id"] for p in node.getpeerinfo())

    def verify_attempts(self):
        """Counts verify-outcome log lines, evidence that bytes reached the verifier."""
        return self._log_count("aggproof: invalid aggregate")

    def unsolicited_discards(self):
        return self._log_count("UNSOLICITED aggregate")

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 10)
        real_ancestor = int(node.getblockhash(3), 16)
        garbage = b"\xde\xad\xbe\xef" * 8

        wait_until(lambda: node.getaggregate(node.getblockhash(10))["stored"], timeout=60)

        pusher = node.add_p2p_connection(UnsolicitedPusher())

        pusher.push_many(real_ancestor, garbage, 1)
        pusher.sync_with_ping(timeout=30)

        before_verify = self.verify_attempts()
        discards_before = self.unsolicited_discards()

        FLOOD = 4
        pusher.push_many(real_ancestor, garbage, FLOOD)
        pusher.sync_with_ping(timeout=30)

        assert_equal(self.verify_attempts(), before_verify)

        discards = self.unsolicited_discards() - discards_before
        assert_equal(discards, FLOOD)
        assert pusher.is_connected, "a few unsolicited aggregates are a race, not an offence — do not ban yet"
        print(f"  [] {FLOOD} unsolicited pushes → {discards} discarded, ZERO verifications, sender kept")

        before_flood = self.verify_attempts()
        with node.assert_debug_log(["Misbehaving: peer=%d: unsolicited aggproof flood" % self.peer_id(node)]):
            pusher.push_many(real_ancestor, garbage, MAX_UNSOLICITED_AGGPROOF)
            pusher.wait_for_disconnect(timeout=30)
        assert_equal(self.verify_attempts(), before_flood)
        print(f"  [] sustained pushing → DISCONNECTED, and not a single verification across the flood")
        slow = node.add_p2p_connection(UnsolicitedPusher())
        slow_id = self.peer_id(node)
        # Coverage is already current: height 10 is stored, and ProduceBundleUpTo
        # (parent 81ca4e2f) verifies the mock fold then NoteAggregateAdopted, so
        # AggPullTarget (cov + AGG_LAG > tip) is false. This commit does not change
        # AggPullTarget or MaybeSendAggPull; a lagging node still GETAGGTIPs every
        # connected peer, including a newly connected one. No pull is outstanding,
        # so the first pushes below are unsolicited.
        slow.sync_with_ping(timeout=30)
        assert_equal(len(slow.getdata_agg), 0)
        for _ in range(MAX_UNSOLICITED_AGGPROOF - 1):
            slow.push(real_ancestor, garbage)
        slow.sync_with_ping(timeout=30)
        assert slow.is_connected

        wait_until(lambda: True, timeout=1)
        time.sleep(UNSOLICITED_WINDOW + 1)
        offset = node.debug_log_size()
        for _ in range(MAX_UNSOLICITED_AGGPROOF - 1):
            slow.push(real_ancestor, garbage)
        slow.sync_with_ping(timeout=30)
        # Coverage is still current, so only the window reset can explain a count
        # that starts again at 1.
        assert_equal(len(slow.getdata_agg), 0)
        node.wait_for_debug_log(["from peer=%d (1 so far)" % slow_id,
                                 "from peer=%d (%d so far)" % (slow_id, MAX_UNSOLICITED_AGGPROOF - 1)],
                                offset=offset)
        assert slow.is_connected, (
            f"peer discouraged after {2 * (MAX_UNSOLICITED_AGGPROOF - 1)} pushes spread across two windows, "
            f"never more than {MAX_UNSOLICITED_AGGPROOF - 1} in either — the count is cumulative, so it "
            f"measures connection age rather than misbehaviour and will ban honest slow peers")
        print(f"  [decay] {2 * (MAX_UNSOLICITED_AGGPROOF - 1)} pushes across two windows did NOT ban — "
              f"strikes decay, so a lost race cannot accumulate")

        # Exact threshold: MAX-1 pushes in one window keep the peer, the MAX-th disconnects it.
        # Same as `slow`: coverage is current, so there is no outstanding pull and every push
        # below is unsolicited.
        edge = node.add_p2p_connection(UnsolicitedPusher())
        edge_id = self.peer_id(node)
        edge.sync_with_ping(timeout=30)
        assert_equal(len(edge.getdata_agg), 0)
        with node.assert_debug_log(["from peer=%d (%d so far)" % (edge_id, MAX_UNSOLICITED_AGGPROOF - 1)],
                                   unexpected_msgs=["Misbehaving: peer=%d" % edge_id]):
            edge.push_many(real_ancestor, garbage, MAX_UNSOLICITED_AGGPROOF - 1)
            edge.sync_with_ping(timeout=30)
        assert edge.is_connected, f"peer dropped after {MAX_UNSOLICITED_AGGPROOF - 1} unsolicited pushes"
        with node.assert_debug_log(["from peer=%d (%d so far)" % (edge_id, MAX_UNSOLICITED_AGGPROOF),
                                    "Misbehaving: peer=%d: unsolicited aggproof flood" % edge_id]):
            edge.push(real_ancestor, garbage)
            edge.wait_for_disconnect(timeout=30)
        assert_equal(len(edge.getdata_agg), 0)
        print(f"  [edge] {MAX_UNSOLICITED_AGGPROOF - 1} pushes kept the peer, push {MAX_UNSOLICITED_AGGPROOF} disconnected it")

        print("p2p_aggproof_unsolicited OK: pushing aggregates never buys a verification; a burst is "
              "punished, but strikes decay so an honest slow peer is never banned by accumulation")


if __name__ == "__main__":
    P2PAggproofUnsolicitedTest().main()
