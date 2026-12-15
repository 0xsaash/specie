#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Manual demo (not in the test suite): a 3-node testnet where each peer runs a real specie-anchord.

Run: python3 node/test/functional/run_testnet_anchor_sidecar.py

Three testnet peers share one chain and one mock Bitcoin JSON-RPC node serving an easy-PoW header
chain whose block 1 carries an SPCA(H, id_H) anchor. Each peer has its own specie-anchord sidecar,
which tracks Bitcoin over SPV, waits for the anchor to bury, and calls its peer's submitanchor. The
peer re-verifies the anchor against its own chain and raises its finality floor. No RPC injection
and no anchor relay is used, so every peer reaches the same floor through its own sidecar.
"""
import os
import subprocess
import sys
import threading

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.messages import uint256_from_compact
from test_framework.util import get_auth_cookie, repo_root, wait_until, rpc_port, p2p_port
from test_framework import btc_anchor
from feature_anchord_sidecar import MockBitcoin, make_server, EASY_BITS

MINE_TO = 6
H = 3


class TestnetAnchorSidecarDemo(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 3

    def setup_nodes(self):
        cp = MockBitcoin(n=1, anchor_idx=99, anchor_height=0, anchor_id=b"\x00" * 32).blocks[0]["header_hex"]
        cp_args = ["-btcanchorcheckpoint=" + cp, "-btcanchorcheckpointheight=0",
                   "-btcanchorpowlimit=" + btc_anchor.powlimit_hex()]
        for i in range(self.num_nodes):
            n = TestNode(i, os.path.join(self.tmpdir, f"node{i}"), rpc_port(i), p2p_port(i), chain="test")
            n.start(([f"-mine={MINE_TO}"] if i == 0 else []) + cp_args)
            self.nodes.append(n)

    def run_test(self):
        n0, n1, n2 = self.nodes
        print("\n=== 3 TESTNET peers up; each will run its OWN specie-anchord sidecar ===")
        self.connect_nodes(1, 0)
        self.connect_nodes(2, 1)
        wait_until(lambda: n0.getblockcount() >= MINE_TO, timeout=120)
        self.sync_blocks(timeout=60)
        for i, n in enumerate(self.nodes):
            assert n.getfinalityinfo()["finality_floor"] == 0
        print(f"  all three peers share one chain at height {MINE_TO}, finality_floor = 0")

        root = bytes.fromhex(n0.getanchor(n0.getblockcount() - H)["id"])

        mock = MockBitcoin(n=4, anchor_idx=1, anchor_height=H, anchor_id=root)
        server = make_server(mock)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        btc_port = server.server_address[1]
        print(f"\n=== mock Bitcoin up (port {btc_port}); block 1 carries SPCA({H}, root_at({H})) ===")

        anchord = os.path.join(repo_root(), "build", "specie-anchord")
        assert os.path.exists(anchord), f"specie-anchord not built at {anchord}"
        pl = uint256_from_compact(EASY_BITS).to_bytes(32, "little").hex()

        print("=== launching one specie-anchord sidecar per peer (real daemon, SPV over the mock Bitcoin) ===")
        procs = []
        for i, n in enumerate(self.nodes):
            user, pw = get_auth_cookie(n.datadir, n.chain)
            cmd = [anchord,
                   "127.0.0.1", str(btc_port), "mock:mock",
                   "127.0.0.1", str(n.rpcport), f"{user}:{pw}",
                   "0", mock.blocks[0]["header_hex"],
                   "2", "1", pl]
            logf = open(os.path.join(n.datadir, "anchord.out"), "w")
            procs.append((subprocess.Popen(cmd, stdout=logf, stderr=subprocess.STDOUT), logf))
            print(f"  node{i}: sidecar started (pid {procs[-1][0].pid})")

        try:
            print(f"\n=== each peer's sidecar tracks Bitcoin, verifies the buried anchor, submits it ===")
            for i, n in enumerate(self.nodes):
                wait_until(lambda n=n: n.getfinalityinfo()["finality_floor"] == H, timeout=60)
                print(f"  node{i}: its sidecar drove submitanchor → self-confirmed → finality_floor = "
                      f"{n.getfinalityinfo()['finality_floor']}")
        finally:
            for p, logf in procs:
                p.terminate()
                try:
                    p.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    p.kill()
                logf.close()
            server.shutdown()

        print("\n=== final state ===")
        floors = set()
        for i, n in enumerate(self.nodes):
            f = n.getfinalityinfo()["finality_floor"]; floors.add(f)
            print(f"  node{i}: height={n.getblockcount()}  finality_floor={f}")
        assert floors == {H}, "every peer reached the same Bitcoin-final floor via its own sidecar"
        print(f"\nOK: live 3-node testnet, full production anchoring path — each peer ran its OWN real "
              f"specie-anchord sidecar, independently tracked Bitcoin (SPV), verified the buried SPCA anchor, "
              f"and submitted it; each node self-confirmed against its own chain and raised its finality floor "
              f"to {H}. No injection, no relay — three peers, three sidecars, one Bitcoin-final floor.")


if __name__ == "__main__":
    TestnetAnchorSidecarDemo().main()
