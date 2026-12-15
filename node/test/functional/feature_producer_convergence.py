#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: two producers that mined competing chains from genesis converge on the
most-work chain once peered.

Both nodes run with -provemock and -aggproof, so the loser must abandon its own chain and adopt
the heavier peer chain through an aggregate-proof-gated reorg: download the fork blocks, obtain
the aggregates each connect needs, and connect through the enforce gate. The test also checks
that the log shows no depth-based suspicious-reorg refusal, so reorgs are followed at any depth.
Deep partition-then-merge catch-up is not covered; this exercises continuous shallow reorgs.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, CANONICAL_OWNER2, assert_equal, wait_until, rpc_port, p2p_port

AGG_LAG = 6
GUARD_LOG = "Refusing suspiciously deep reorg"


class ProducerConvergenceTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

    def setup_nodes(self):
        for i in range(self.num_nodes):
            n = TestNode(i, os.path.join(self.tmpdir, f"node{i}"), rpc_port(i), p2p_port(i))
            n.start(["-provemock=1", "-aggproof=1", "-debug=net"])
            self.nodes.append(n)

    def _guard_refused(self, node):
        log = os.path.join(node.datadir, node.chain, "debug.log")
        assert os.path.exists(log), f"no debug.log at {log}, so the guard check would read nothing"
        with open(log) as f:
            lines = f.readlines()
        assert len(lines) > 0, "debug.log is empty, so the guard check would read nothing"
        return any(GUARD_LOG in ln for ln in lines)

    def _wait(self, predicate, timeout, msg):
        try:
            wait_until(predicate, timeout=timeout)
        except Exception:
            raise AssertionError(msg)

    def _mine_paced(self, node, owner, target):
        while node.getblockcount() < target:
            h = node.getblockcount()
            node.generatetoowner(owner, min(AGG_LAG, target - h))
            top = node.getblockcount()
            self._wait(lambda: node.getaggregate(node.getblockhash(top))["stored"], 60,
                       f"mock producer did not fold up to height {top}")

    def run_test(self):
        n0, n1 = self.nodes

        self._mine_paced(n0, CANONICAL_OWNER, 12)
        self._mine_paced(n1, CANONICAL_OWNER2, 18)
        tip1 = n1.getbestblockhash()
        assert n0.getbestblockhash() != tip1, "nodes must be on competing chains"

        self.connect_nodes(0, 1)
        self.connect_nodes(1, 0)
        self._wait(lambda: n0.getbestblockhash() == tip1, 90,
                   "n0 did NOT converge onto the higher-work chain — the aggproof-gated P2P reorg is broken")
        assert_equal(n0.getblockcount(), 18)
        for h in range(1, 19):
            assert_equal(n0.getblockhash(h), n1.getblockhash(h))
        assert_equal(n0.getblock(n0.getblockhash(1), 2)["coinbase"][0]["owner"], CANONICAL_OWNER2)
        assert_equal(n0.getblock(n0.getblockhash(18 - AGG_LAG))["confirmations"], AGG_LAG + 1)
        # Under enforcement the tip can only sit AGG_LAG above the aggregate coverage.
        ap = n0.getaggproofinfo()
        assert_equal((ap["enforce"], ap["halted"]), (True, False))
        assert ap["coverage_height"] >= 18 - AGG_LAG, ap
        assert_equal(ap["max_connectable_height"], ap["coverage_height"] + AGG_LAG)
        assert not self._guard_refused(n0), "the removed suspicious-reorg guard fired — still present"
        print("  competing producers (fork @ genesis): n0 abandoned its own chain and converged onto n1's "
              "height-18 chain via an aggproof-gated reorg, no depth-guard refusal")
        print("producer_convergence OK: competing producers from genesis converge on the most-work chain over "
              "P2P (aggproof reorg). Deep-reorg-follows is covered by csm_reorg/very_deep_reorg_followed.")


if __name__ == "__main__":
    ProducerConvergenceTest().main()
