#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""feature_aggproof_mock: a mock proof (-provemock) lets a node mine through the enforced gate.

Counterpart to feature_aggproof_enforce, which halts at AGG_LAG with no producer. Here the node
runs with -aggproof=1 -provemock=1, so a cheap mock aggregate is produced and verified per block
with no real proving, and the chain advances past AGG_LAG at full speed. This lets regtest
tests exercise consensus with proving enabled without waiting for real proofs.
The mock is regtest-only; it stands in for the fold proof's presence, while real validity is
still enforced by re-execution.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port

AGG_LAG = 6


class AggproofMockTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        dd = os.path.join(self.tmpdir, "node0")
        node = TestNode(0, dd, rpc_port(0), p2p_port(0))
        node.start(["-aggproof=1", "-provemock=1"])
        self.nodes.append(node)

    def run_test(self):
        n0 = self.nodes[0]

        n0.generatetoowner(CANONICAL_OWNER, AGG_LAG)
        assert_equal(n0.getblockcount(), AGG_LAG)
        print(f"  [exempt] mined the ramp to height {AGG_LAG}")

        target = AGG_LAG + 5
        n0.generatetoowner(CANONICAL_OWNER, target - AGG_LAG)
        assert_equal(n0.getblockcount(), target)
        print(f"  [through] mined to height {target} through the ENFORCED gate via the mock aggregate")

        ap = n0.getaggproofinfo()
        assert_equal(ap["enforce"], True)
        assert_equal(ap["proving"], True)
        assert_equal(ap["tip_height"], target)
        assert_equal(ap["best_header_height"], target)
        assert ap["coverage_height"] >= target - AGG_LAG, ap
        assert_equal(ap["max_connectable_height"], max(AGG_LAG, ap["coverage_height"] + AGG_LAG))
        assert ap["max_connectable_height"] >= target, ap
        assert_equal(ap["halted"], False)
        # The producer keeps going after the last block: coverage reaches the tip, and every
        # height from 1 to the tip holds a 32-byte mock aggregate.
        # Coverage is published before the fold counters, so wait for both.
        wait_until(lambda: (lambda ap: ap["coverage_height"] == target and ap["own_production_height"] == target)(
            n0.getaggproofinfo()), timeout=60)
        for h in range(1, target + 1):
            got = n0.getaggregate(n0.getblockhash(h))
            assert_equal((h, got["stored"], got["size"]), (h, True, 32))
        assert_equal(n0.getaggregate(n0.getblockhash(0))["stored"], False)
        ap = n0.getaggproofinfo()
        assert_equal(ap["frontier_aggregate_bytes"], 32)
        assert_equal(ap["max_connectable_height"], target + AGG_LAG)
        assert_equal(ap["own_production_height"], target)
        print(f"  [healthy] getaggproofinfo: proving=True, coverage={ap['coverage_height']}, halted=False")
        print("aggproof_mock OK: -provemock satisfies the -aggproof gate with no proving — the chain mines "
              "through AGG_LAG at full speed (Tier-A fast regtest testing for proving-in-consensus)")


if __name__ == "__main__":
    AggproofMockTest().main()
