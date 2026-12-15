#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""feature_aggproof_enforce: enforced rule:aggproof on a 3-node network with no aggregate producer.

Heights up to AGG_LAG are exempt and connect. The first block above AGG_LAG needs a held, valid
aggregate for its ancestor; none exists, so it is rejected and the chain halts at AGG_LAG.
The nodes stay alive (RPC keeps serving), do not fork and do not crash: a halt, not a fork.
This is the liveness property the enforcing gate needs before any producer exists.
While halted, getblockchaininfo, getmininginfo, getnetworkinfo and specie-cli -getinfo carry a
PROOF STARVATION warning; before the halt, and on the nodes that are not halted, they do not.
"""
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import (CANONICAL_OWNER, assert_equal, assert_raises_rpc_error, rpc_port,
                                 p2p_port)

AGG_LAG = 6


def _mask_blocked_seconds(warnings):
    return [re.sub(r"blocked_seconds=\d+", "blocked_seconds=*", w) for w in warnings]


class AggproofEnforceTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 3

    def setup_nodes(self):
        # spec: rule:aggproof
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i))
            node.start(["-aggproof=1"])
            self.nodes.append(node)

    def run_test(self):
        n0, n1, n2 = self.nodes
        self.connect_nodes(0, 1)
        self.connect_nodes(1, 2)

        ap = n0.getaggproofinfo()
        assert_equal(ap["enforce"], True)
        assert_equal(ap["proving"], False)
        assert_equal(ap["agg_lag"], AGG_LAG)
        assert_equal(ap["coverage_height"], -1)
        assert_equal(ap["max_connectable_height"], AGG_LAG)
        assert_equal(ap["halted"], False)
        w_bci = n0.getblockchaininfo()["warnings"]
        assert_equal(n0.getmininginfo()["warnings"], w_bci)
        assert_equal(n0.getnetworkinfo()["warnings"], w_bci)
        assert not any("PROOF STARVATION" in w for w in w_bci)
        assert "PROOF STARVATION" not in n0.cli("-getinfo").send_cli()

        n0.generatetoowner(CANONICAL_OWNER, AGG_LAG)
        self.sync_blocks(timeout=60)
        for nm, nd in (("node0", n0), ("node1", n1), ("node2", n2)):
            assert_equal(nd.getblockcount(), AGG_LAG)
        print(f"  [exempt] all 3 nodes connected heights 1..{AGG_LAG} (no proof required)")

        # The first height above AGG_LAG must be refused, and stays refused on a retry.
        for _ in range(2):
            assert_raises_rpc_error(-32603, "ConnectCoinbaseBlock failed",
                                    n0.generatetoowner, CANONICAL_OWNER, 1)
        print(f"  [halt] mining height {AGG_LAG+1} rejected by the enforcing gate (twice)")
        assert_raises_rpc_error(None, None, n0.getblockhash, AGG_LAG + 1)

        tip = n0.getbestblockhash()
        for nm, nd in (("node0", n0), ("node1", n1), ("node2", n2)):
            h = nd.getblockcount()
            assert_equal(h, AGG_LAG)
            assert_equal(nd.getbestblockhash(), tip)
        print(f"  [alive] all 3 nodes: height={AGG_LAG}, same tip, RPC responsive — HALT not fork not crash")

        # No node holds an aggregate, so coverage is -1 everywhere and the connect ceiling is AGG_LAG.
        # The refused block is never relayed: only node0 has its header.
        for nm, nd in (("node0", n0), ("node1", n1), ("node2", n2)):
            ap = nd.getaggproofinfo()
            assert_equal(ap["enforce"], True)
            assert_equal(ap["proving"], False)
            assert_equal(ap["relay"], True)
            assert_equal(ap["tip_height"], AGG_LAG)
            assert_equal(ap["coverage_height"], -1)
            assert_equal(ap["blocking_coverage_height"], -1)
            assert_equal(ap["max_connectable_height"], AGG_LAG)
            assert_equal(ap["own_production_height"], -1)
            assert_equal(ap["frontier_aggregate_bytes"], -1)
            if nd is not n0:
                assert_equal(ap["best_header_height"], AGG_LAG)
                assert_equal(ap["halted"], False)
                w_bci = nd.getblockchaininfo()["warnings"]
                assert_equal(nd.getmininginfo()["warnings"], w_bci)
                assert_equal(nd.getnetworkinfo()["warnings"], w_bci)
                assert not any("PROOF STARVATION" in w for w in w_bci)
            print(f"  [probe] {nm} getaggproofinfo = {ap}")
        ap0 = n0.getaggproofinfo()
        assert_equal(ap0["initialblockdownload"], False)
        assert_equal(ap0["best_header_height"], AGG_LAG + 1)
        assert_equal(ap0["halted"], True)
        w0 = n0.getblockchaininfo()["warnings"]
        assert_equal(_mask_blocked_seconds(n0.getmininginfo()["warnings"]), _mask_blocked_seconds(w0))
        assert_equal(_mask_blocked_seconds(n0.getnetworkinfo()["warnings"]), _mask_blocked_seconds(w0))
        assert any("PROOF STARVATION" in w for w in w0), w0
        assert "PROOF STARVATION" in n0.cli("-getinfo").send_cli()
        print(f"  [halted] node0 knows height {AGG_LAG+1} it cannot connect → halted=True (k-deferred halt visible)")
        print("aggproof_enforce_demo OK: inline verification ENFORCED; chain halts at AGG_LAG (no producer), "
              "nodes stay alive — the k-deferred halt, not a fork")


if __name__ == "__main__":
    AggproofEnforceTest().main()
