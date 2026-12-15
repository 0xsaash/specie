#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""run_relay_prod: multi-node prod-FRI aggregate relay demo (manual, not part of the test suite).

Usage: python3 node/test/functional/run_relay_prod.py

Line topology node0 - node1 - node2; node2 has no direct link to node0.
  node0 is the producer (-aggproof=1 -prove -provefri=0). It mines, produces the real aggregate
  for each block at production FRI (the pinned VK), and announces it one block later.
  node1 is a validator (-aggproof=1). It verifies in-process against the embedded pinned VK,
  produces nothing, and passes the gate only by receiving node0's aggregates over relay.
  node2 is a validator reachable only through node1, so its aggregates arrive via
  node1's re-announce (two hops).

A validator cannot connect block AGG_LAG+1 without a held, verified aggregate for the ancestor,
so reaching a height past AGG_LAG proves relay worked. Production FRI matches the pinned VK,
so validators need no prover daemon.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

os.environ.setdefault("SPECIE_PROVERD", os.path.abspath(os.path.join(
    os.path.dirname(__file__), "..", "..", "..", "fold", "target", "release", "specie-proverd")))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.authproxy import AuthServiceProxy
from test_framework.util import CANONICAL_OWNER, get_auth_cookie, wait_until, rpc_port, p2p_port

AGG_LAG = 6
TARGET = AGG_LAG + 2


class RelayProdDemo(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 3

    def setup_nodes(self):
        for i in range(3):
            n = TestNode(i, os.path.join(self.tmpdir, f"node{i}"), rpc_port(i), p2p_port(i))
            if i == 0:
                n.start(["-aggproof=1", "-prove", "-provefri=0"], rpc_timeout=1500)
                user, pw = get_auth_cookie(n.datadir, n.chain)
                n._rpc = AuthServiceProxy(f"http://{user}:{pw}@127.0.0.1:{n.rpcport}/", timeout=900)
            else:
                n.start(["-aggproof=1"])
            self.nodes.append(n)

    def run_test(self):
        n0, n1, n2 = self.nodes
        print("\n=== 3 regtest nodes up: node0=producer(-prove -provefri=0), node1/node2=pinned-VK validators ===")
        self.connect_nodes(1, 0)
        self.connect_nodes(2, 1)
        wait_until(lambda: all(n.getconnectioncount() >= 1 for n in self.nodes), timeout=30)
        print("  peered: node1—node0, node2—node1 (node2 reaches node0 only THROUGH node1)")

        import time

        def wait_agg(height, label):
            anc = n0.getblockhash(height)
            t0 = time.time()
            while not n0.getaggregate(anc)["stored"]:
                if time.time() - t0 > 3600:
                    raise SystemExit(f"node0 producer did not store agg({height}) within 1h — see debug.log")
                print(f"  node0: waiting for producer to store agg({height}) [{label}] … ({int(time.time()-t0)}s)")
                time.sleep(10)

        print(f"\n=== node0 mines + PRODUCES to height {TARGET} (prod FRI, one block at a time) ===")
        while n0.getblockcount() < TARGET:
            h = n0.getblockcount() + 1
            need = h - AGG_LAG
            if need > 0:
                wait_agg(need, f"gate for block {h}")
            n0.generatetoowner(CANONICAL_OWNER, 1)
            bh = n0.getblockhash(h)
            print(f"  node0 @ h={h}  agg(stored)={n0.getaggregate(bh)['stored']}  "
                  f"[node1 h={n1.getblockcount()} node2 h={n2.getblockcount()}]")

        print("\n=== validators cross the enforced gate on RELAYED aggregates ===")
        self.sync_blocks(timeout=180)

        a1, a2 = n0.getblockhash(1), n0.getblockhash(2)
        for name, node in (("node1", n1), ("node2", n2)):
            for lbl, bh in (("A@1", a1), ("A@2", a2)):
                g = node.getaggregate(bh)
                assert g["stored"], f"{name} is missing the relayed aggregate for {lbl}"
        print("  node1 + node2 hold the aggregates for A@1 and A@2 — obtained purely via P2P relay")

        print("\n=== final state ===")
        tips = set()
        for i, n in enumerate(self.nodes):
            t = n.getbestblockhash(); tips.add(t)
            print(f"  node{i}: height={n.getblockcount()}  tip={t[:16]}  peers={n.getconnectioncount()}")
        assert len(tips) == 1, "all three converged on one tip"
        assert all(n.getblockcount() == TARGET for n in self.nodes), "all three at TARGET (past AGG_LAG)"
        print(f"\nOK: coherent prod-FRI relay — node0 produced real aggregates (pinned VK); node1 (1 hop) and "
              f"node2 (2 hops) crossed the ENFORCED gate to height {TARGET} on relayed+verified aggregates, one "
              f"shared tip. Validators run NO prover — cdylib verify against the embedded VK.")


if __name__ == "__main__":
    RelayProdDemo().main()
