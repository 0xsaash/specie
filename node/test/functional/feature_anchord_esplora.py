#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""The specie-anchord Esplora source, end to end, over real HTTP.

The sibling feature_anchord_sidecar covers the bitcoind-RPC source. This test covers the
Esplora source and the layers under it:
  * the curl transport in anchord (fork+exec, no shell, drain then reap, exit-status check)
  * the 16 MiB response cap in that transport
  * the six Esplora REST endpoints over a real socket with real HTTP framing and real curl
  * the --esplora argument layout and max_new_per_poll batching
  * a multi-tx anchor block, so the Merkle proof has a real two-level branch in display order
  * the STALLED report for a bad header height
Hostile behaviour runs first, then a healthy source. The final check, that the node's finality
floor advances on its own, shows the daemon survived the hostile phases; each phase is also
confirmed from the daemon log. The mock serves the fixture blocks built by
feature_anchord_sidecar.MockBitcoin, so both sources share one fixture generator.
"""
import http.server
import json
import os
import shutil
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from feature_anchord_sidecar import EASY_BITS, MockBitcoin, free_port, mine_header
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.messages import hash256, uint256_from_compact
from test_framework.util import (CANONICAL_OWNER, assert_equal, get_auth_cookie, repo_root, wait_until,
                                 rpc_port, p2p_port)
from test_framework import btc_anchor

CURL_RESPONSE_CAP = 16 << 20
OVERSIZE_BODY = b"9" * (CURL_RESPONSE_CAP + (64 << 10))


def bad_pow_header(prev32, merkleroot32, t):
    target = uint256_from_compact(EASY_BITS)
    prefix = (0x20000000).to_bytes(4, "little") + prev32 + merkleroot32 + t.to_bytes(4, "little") \
        + EASY_BITS.to_bytes(4, "little")
    nonce = 0
    while True:
        header = prefix + nonce.to_bytes(4, "little")
        if int.from_bytes(hash256(header), "little") > target:
            return header
        nonce += 1


class EsploraMock:

    def __init__(self, btc):
        self.btc = btc
        self.mode = "healthy"
        b1 = btc.blocks[1]
        self.bad_header_hex = bad_pow_header(
            prev32=bytes.fromhex(btc.blocks[0]["hash"])[::-1],
            merkleroot32=bytes.fromhex(b1["header_hex"])[36:68],
            t=1000001,
        ).hex()

    def by_hash(self, disp):
        return next(b for b in self.btc.blocks if b["hash"] == disp)

    def route(self, path):
        parts = [p for p in path.split("/") if p]

        if parts[:3] == ["blocks", "tip", "height"]:
            if self.mode == "oversize":
                return 200, OVERSIZE_BODY
            return 200, str(len(self.btc.blocks) - 1).encode()

        if parts[0] == "block-height":
            if self.mode == "badjson":
                return 200, b'{"error": "upstream is having a moment"}'
            return 200, self.btc.blocks[int(parts[1])]["hash"].encode()

        if parts[0] == "block" and len(parts) == 2:
            return 200, json.dumps({"tx_count": len(self.by_hash(parts[1])["txs"])}).encode()

        if parts[0] == "block" and parts[2] == "header":
            b = self.by_hash(parts[1])
            if self.mode == "badpow" and b is self.btc.blocks[1]:
                return 200, self.bad_header_hex.encode()
            return 200, b["header_hex"].encode()

        if parts[0] == "block" and parts[2] == "txs":
            b = self.by_hash(parts[1])
            # Esplora pages hold up to 25 txs, starting at the given index.
            page = b["txs"][int(parts[3]):int(parts[3]) + 25]
            return 200, json.dumps([{"txid": e["txid"], "vout": [{"scriptpubkey": e["spk_hex"]}]}
                                    for e in page]).encode()

        if parts[0] == "tx" and parts[2] == "merkle-proof":
            b = next(x for x in self.btc.blocks if x["txid"] == parts[1])
            return 200, json.dumps({"block_height": self.btc.blocks.index(b),
                                    "merkle": b["branch"], "pos": b["anchor_pos"]}).encode()

        if parts[0] == "tx" and parts[2] == "hex":
            return 200, next(e for x in self.btc.blocks for e in x["txs"]
                             if e["txid"] == parts[1])["tx_hex"].encode()

        raise KeyError(path)


def make_esplora_server(mock):
    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.0"

        def log_message(self, *_):
            pass

        def do_GET(self):
            try:
                status, body = mock.route(self.path)
            except Exception:  # noqa — an unrouted path is a 404, which curl -f turns into a failure
                status, body = 404, b"not found"
            self.send_response(status)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            try:
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError):
                pass

    return http.server.ThreadingHTTPServer(("127.0.0.1", free_port()), Handler)


def wait_for_log(path, needle, timeout=45):
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            with open(path, "r", errors="replace") as f:
                if needle in f.read():
                    return
        except FileNotFoundError:
            pass
        time.sleep(0.2)
    with open(path, "r", errors="replace") as f:
        tail = f.read()[-2000:]
    raise AssertionError(f"timed out waiting for {needle!r} in anchord log; tail:\n{tail}")


class AnchordEsploraTest(SpecieTestFramework):
    def setup_nodes(self):
        cp = MockBitcoin(n=1, anchor_idx=99, anchor_height=0, anchor_id=b"\x00" * 32).blocks[0]["header_hex"]
        args = ["-btcanchorcheckpoint=" + cp, "-btcanchorcheckpointheight=0",
                "-btcanchorpowlimit=" + btc_anchor.powlimit_hex()]
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i))
            node.start(args)
            self.nodes.append(node)

    def run_test(self):
        assert shutil.which("curl"), "anchord's Esplora transport execs curl; this host has none"
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 12)
        assert_equal(node.getfinalityinfo()["finality_floor"], 0)

        anchor_height = 3
        # spec: rule:btcfinality
        root_internal = bytes.fromhex(node.getanchor(node.getblockcount() - anchor_height)["id"])

        btc = MockBitcoin(n=4, anchor_idx=1, anchor_height=anchor_height, anchor_id=root_internal)
        mock = EsploraMock(btc)
        mock.mode = "oversize"
        server = make_esplora_server(mock)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        base_url = f"http://127.0.0.1:{server.server_address[1]}"

        anchord = os.path.join(repo_root(), "build", "specie-anchord")
        assert os.path.exists(anchord), f"specie-anchord not built at {anchord}"
        user, password = get_auth_cookie(node.datadir, node.chain)
        powlimit_hex = uint256_from_compact(EASY_BITS).to_bytes(32, "little").hex()
        logpath = os.path.join(node.datadir, "anchord_esplora.out")
        cmd = [anchord,
               "--esplora", base_url,
               "127.0.0.1", str(node.rpcport), f"{user}:{password}",
               "0", btc.blocks[0]["header_hex"],
               "2", "1", powlimit_hex]
        logf = open(logpath, "w")
        proc = subprocess.Popen(cmd, stdout=logf, stderr=subprocess.STDOUT)
        try:
            wait_for_log(logpath, "response exceeded")
            assert proc.poll() is None, "an oversized response must not kill the daemon"

            mock.mode = "badjson"
            wait_for_log(logpath, "btc_tracked_tip=0")

            mock.mode = "badpow"
            wait_for_log(logpath, "STALLED")
            assert_equal(node.getfinalityinfo()["finality_floor"], 0)

            mock.mode = "healthy"
            wait_until(lambda: node.getfinalityinfo()["finality_floor"] == anchor_height, timeout=60)
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
            server.shutdown()
            logf.close()

        b1 = btc.blocks[1]
        assert_equal((len(b1["txs"]), b1["anchor_pos"], len(b1["branch"])), (3, 1, 2))
        tip = node.submitbtcheaders([])
        assert_equal((tip["tip_height"], tip["tip_hash"]), (len(btc.blocks) - 1, btc.blocks[-1]["hash"]))
        assert_equal(node.getfinalityinfo()["finality_floor"], anchor_height)
        self.restart_node(0)
        assert_equal(node.getfinalityinfo()["finality_floor"], anchor_height)
        print("  anchord-esplora: survived oversize + malformed + bad-PoW, then advanced the floor to 3")


if __name__ == "__main__":
    AnchordEsploraTest().main()
