#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Producer side of Bitcoin anchoring, end to end.

Checks that the getanchor RPC returns the right commitment (height tip minus confirmations,
and its block id), cross-checked against getblockheader. Then checks that the real
specie-anchorpublishd binary, driven by getanchor, publishes an OP_RETURN to a mock Bitcoin
wallet whose payload is exactly the regtest anchor for (H, id_H). Together with the consumer
tests this closes the producer, Bitcoin, consumer, finality loop. No bitcoind is needed: the
mock stands in for the wallet RPCs (create raw, fund, sign, send).
"""
import http.server
import json
import os
import socket
import subprocess
import sys
import threading

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework import btc_anchor
from test_framework.util import (CANONICAL_OWNER, assert_equal, assert_raises_rpc_error, get_auth_cookie,
                                 repo_root, wait_until)


def free_port():
    s = socket.socket(); s.bind(("127.0.0.1", 0)); p = s.getsockname()[1]; s.close(); return p


def make_wallet_server(captured):
    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.0"

        def log_message(self, *_):
            pass

        def do_POST(self):
            req = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))))
            m, params = req["method"], req.get("params", [])
            if m == "createrawtransaction":
                captured["data"] = params[1][0]["data"]
                result = "00"
            elif m == "fundrawtransaction":
                result = {"hex": params[0], "fee": 0, "changepos": -1}
            elif m == "signrawtransactionwithwallet":
                result = {"hex": params[0], "complete": True}
            elif m == "sendrawtransaction":
                result = "aa" * 32
            else:
                result = None
            out = json.dumps({"result": result, "error": None, "id": req.get("id")}).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(out)))
            self.end_headers()
            self.wfile.write(out)

    return http.server.ThreadingHTTPServer(("127.0.0.1", free_port()), Handler)


class AnchorPublishTest(SpecieTestFramework):
    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 8)
        assert_equal(node.getblockcount(), 8)

        H = 2
        a = node.getanchor(6)
        assert_equal(a["height"], H)
        assert_equal(a["tip"], 8)
        assert_equal(a["confirmations"], 6)
        assert_equal(len(a["id"]), 64)
        # id_H is the block hash at H in internal byte order (getblockhash shows it reversed).
        bh = node.getblockhash(H)
        assert_equal(a["id"], bytes.fromhex(bh)[::-1].hex())
        assert_equal(node.getblockheader(bh)["height"], H)
        for conf in (0, 1, 8):
            a2 = node.getanchor(conf)
            assert_equal((a2["height"], a2["tip"], a2["confirmations"]), (8 - conf, 8, conf))
            assert_equal(a2["id"], bytes.fromhex(node.getblockhash(8 - conf))[::-1].hex())
        expected_id = a["id"]
        assert_equal(node.getanchor()["height"], H)
        assert_raises_rpc_error(None, None, node.getanchor, 9)

        captured = {"data": None}
        server = make_wallet_server(captured)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        btc_port = server.server_address[1]

        publishd = os.path.join(repo_root(), "build", "specie-anchorpublishd")
        assert os.path.exists(publishd), f"specie-anchorpublishd not built at {publishd}"
        user, password = get_auth_cookie(node.datadir, node.chain)
        cmd = [publishd,
               "127.0.0.1", str(node.rpcport), f"{user}:{password}",
               "127.0.0.1", str(btc_port), "mock:mock",
               "6", "1"]
        logf = open(os.path.join(node.datadir, "publishd.out"), "w")
        proc = subprocess.Popen(cmd, stdout=logf, stderr=subprocess.STDOUT)
        try:
            wait_until(lambda: captured["data"] is not None, timeout=30)
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
            server.shutdown()
            logf.close()

        id_bytes = bytes.fromhex(expected_id)
        assert_equal(len(id_bytes), 32)
        expected_payload = (btc_anchor.REGTEST_MAGIC + bytes([1]) + H.to_bytes(8, "little") + id_bytes).hex()
        assert_equal(captured["data"], expected_payload)

        print("  anchor-publish: getanchor returns id_H at tip-6 and the publisher emits the exact regtest payload")


if __name__ == "__main__":
    AnchorPublishTest().main()
