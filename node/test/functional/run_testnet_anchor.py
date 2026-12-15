#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Manual demo (not part of the test suite): a 3-node testnet where each peer checks Bitcoin anchors.

Run: python3 node/test/functional/run_testnet_anchor.py

An anchor is an SPCA(H, root) OP_RETURN published on Bitcoin. A node re-verifies the Bitcoin PoW and
Merkle inclusion itself and confirms the root against its own chain before raising a durable
finality floor. There is no P2P anchor relay, so a sidecar cannot force a wrong finalization.

The demo gives every peer the same synthetic anchor: a matching root advances each floor, and a
wrong root is rejected as a conflict and moves no floor.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import wait_until, rpc_port, p2p_port
from test_framework import btc_anchor

MINE_TO = 6
H = 3


def root_at_internal(node, h):
    """Return root_at(h), the history root over blocks 0..h, in the node's internal byte order."""
    mmr_display = node.getblockheader(node.getblockhash(h + 1))["mmrroot"]
    return bytes.fromhex(mmr_display)[::-1]


class TestnetAnchorDemo(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 3

    def setup_nodes(self):
        self._checkpoint = btc_anchor.checkpoint_header()
        cp_args = btc_anchor.anchor_args(self._checkpoint)
        for i in range(self.num_nodes):
            n = TestNode(i, os.path.join(self.tmpdir, f"node{i}"), rpc_port(i), p2p_port(i), chain="test")
            n.start(([f"-mine={MINE_TO}"] if i == 0 else []) + cp_args)
            self.nodes.append(n)

    def run_test(self):
        n0, n1, n2 = self.nodes
        print("\n=== 3 TESTNET peers up (Bitcoin-anchoring active; finality floor starts at 0) ===")
        for i, n in enumerate(self.nodes):
            print(f"  node{i}: floor={n.getfinalityinfo()['finality_floor']}")

        self.connect_nodes(1, 0)
        self.connect_nodes(2, 1)
        wait_until(lambda: n0.getblockcount() >= MINE_TO, timeout=120)
        self.sync_blocks(timeout=60)
        print(f"\n=== all three peers share ONE chain at height {MINE_TO} ===")

        root = root_at_internal(n0, H)
        for i, n in enumerate(self.nodes):
            assert root_at_internal(n, H) == root, f"node{i} disagrees on root_at({H})"
        print(f"  all peers agree: root_at({H}) = {root[::-1].hex()[:16]}…")

        subs = None
        for n in self.nodes:
            subs = btc_anchor.build_and_feed(
                n, self._checkpoint, [(H, root), (H + 1, b"\x11" * 32)], burial=5)
        hdr, tx = subs[0]
        hdr_c, tx_c = subs[1]

        print(f"\n=== each peer independently CHECKS a valid anchor SPCA({H}, root_at({H})) ===")
        for i, n in enumerate(self.nodes):
            res = n.submitanchor(hdr, tx, [], 0, 6)
            print(f"  node{i}: submitanchor -> status={res['status']}  advanced={res['advanced']}  "
                  f"floor={res['finality_floor']}  H={res['anchor_height']}")
            assert res["status"] == "advanced" and res["finality_floor"] == H, res
        print(f"  → every peer self-confirmed the anchor against its OWN chain and raised its floor to {H}")

        print(f"\n=== each peer independently REJECTS a wrong-root anchor SPCA({H + 1}, bogus) ===")
        for i, n in enumerate(self.nodes):
            res = n.submitanchor(hdr_c, tx_c, [], 0, 6)
            floor = n.getfinalityinfo()["finality_floor"]
            print(f"  node{i}: submitanchor -> status={res['status']}  floor still {floor}")
            assert res["status"] == "conflict" and floor == H, res
        print("  → every peer rejected the forged anchor (root != its own root_at) and kept its floor")

        print("\n=== final state ===")
        floors = set()
        for i, n in enumerate(self.nodes):
            f = n.getfinalityinfo()["finality_floor"]; floors.add(f)
            print(f"  node{i}: height={n.getblockcount()}  finality_floor={f}  peers={n.getconnectioncount()}")
        assert floors == {H}, "all peers agree on the Bitcoin-final floor"
        print(f"\nOK: live 3-node testnet with Bitcoin-anchoring — every peer INDEPENDENTLY re-verified the "
              f"anchor (BTC PoW + Merkle + self-confirm vs its own chain), advanced its finality floor to {H} "
              f"on the valid anchor, and rejected the forged one. No anchor relay, no trusted submitter — "
              f"below height {H} no peer will now reorg regardless of Blake3 work.")


if __name__ == "__main__":
    TestnetAnchorDemo().main()
