#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Manual demo (not in the test suite): a live 3-node testnet that shows rule:aggproof enforcement.

Run: python3 node/test/functional/run_testnet_3node.py

Testnet enforces rule:aggproof by default and each node runs the production fold verifier. With no
producer the network mines the exempt ramp (heights 1..AGG_LAG) and then halts at AGG_LAG+1. The
demo asserts that this is a halt, not a fork: every node stays alive and all share one tip.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, rpc_port, p2p_port

AGG_LAG = 6


class Testnet3Node(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 3

    def setup_nodes(self):
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i), chain="test")
            node.start([f"-mine={AGG_LAG + 2}"] if i == 0 else None)
            self.nodes.append(node)

    def run_test(self):
        from test_framework.util import wait_until
        n0, n1, n2 = self.nodes
        print("\n=== TESTNET is up: 3 nodes, rule:aggproof ENFORCED (production fold verifier) ===")
        for i, n in enumerate(self.nodes):
            print(f"  node{i}: chain={n.getblockchaininfo()['chain']}  genesis={n.getbestblockhash()[:16]}")

        self.connect_nodes(1, 0)
        self.connect_nodes(2, 1)
        wait_until(lambda: all(n.getconnectioncount() >= 1 for n in self.nodes), timeout=30)
        print("\n=== peered (line n0—n1—n2) ===")
        for i, n in enumerate(self.nodes):
            print(f"  node{i}: connections={n.getconnectioncount()}")

        print(f"\n=== node0 mines the exempt ramp (real PoW), halts at the aggproof gate (block {AGG_LAG + 1}) ===")
        wait_until(lambda: n0.getblockcount() >= AGG_LAG, timeout=120)
        # The miner's aggregate gate logs this once it holds block AGG_LAG+1 back for lack of A@1.
        gate_line = "waiting for RELAYED aggregate coverage to reach height 1"

        def gate_held():
            with open(n0.log.name, encoding="utf-8", errors="replace") as log:
                return any(gate_line in line for line in log)

        wait_until(gate_held, timeout=60)
        print(f"  node0 mined REAL testnet PoW to height {n0.getblockcount()} (tip {n0.getbestblockhash()[:16]}),"
              f" then the enforcing gate held block {AGG_LAG + 1} back — no aggregate for A@1.")
        assert n0.getblockcount() == AGG_LAG, "node0 halted exactly at AGG_LAG (rule:aggproof enforced)"

        print("\n=== node1, node2 sync node0's ramp (IBD over 1 and 2 hops) ===")
        self.sync_blocks(timeout=60)

        print("\n=== final state: HALT, not fork, not crash ===")
        tips = set()
        for i, n in enumerate(self.nodes):
            h = n.getblockcount()
            t = n.getbestblockhash()
            tips.add(t)
            print(f"  node{i}: height={h}  tip={t[:16]}  peers={n.getconnectioncount()}  (alive)")
        assert len(tips) == 1, "all nodes converged on one tip (no fork)"
        assert all(n.getblockcount() == AGG_LAG for n in self.nodes), "all at AGG_LAG (synced + halted)"
        print(f"\nlive 3-node TESTNET: node0 mined the exempt ramp on real PoW, node1/node2 synced it (2 hops), "
              f"and all HALT at height {AGG_LAG} — rule:aggproof enforced (production fold verifier), "
              f"a halt not a fork, one shared tip, RPC responsive.")


if __name__ == "__main__":
    Testnet3Node().main()
