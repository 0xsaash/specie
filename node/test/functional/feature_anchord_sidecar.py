#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""The specie-anchord daemon, end to end.

Runs the real specie-anchord binary against a mock Bitcoin JSON-RPC server and a real specied.
The mock serves a small easy-PoW header chain whose block 1 carries a regtest anchor for the
node's own id_H at height 3, as the second of three transactions, so the daemon must compute a
two-level Merkle branch from display-order txids. This exercises what unit tests cannot: the live poll loop, the
Bitcoin RPC transport and getblock/getblockheader parsing, and the submitanchor call over
HTTP. Success means the node's finality floor advances to 3 on its own. No bitcoind is
needed; the mock serves the getblock verbosity-2 shape the daemon parses.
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
from test_framework.test_node import TestNode
from test_framework.messages import hash256, uint256_from_compact
from test_framework.util import (CANONICAL_OWNER, assert_equal, get_auth_cookie, repo_root, wait_until,
                                 rpc_port, p2p_port)
from test_framework import btc_anchor

EASY_BITS = 0x2000ffff


def free_port():
    s = socket.socket()
    s.bind(("127.0.0.1", 0))
    p = s.getsockname()[1]
    s.close()
    return p


def anchor_payload(height, id32):
    return btc_anchor.REGTEST_MAGIC + bytes([1]) + height.to_bytes(8, "little") + id32


def anchor_scriptpubkey(height, id32):
    payload = anchor_payload(height, id32)
    return bytes([0x6a, len(payload)]) + payload


def anchor_tx(height, id32):
    spk = anchor_scriptpubkey(height, id32)
    return (
        (2).to_bytes(4, "little") + b"\x01" + b"\x00" * 32 + (0xffffffff).to_bytes(4, "little")
        + b"\x00" + (0xffffffff).to_bytes(4, "little")
        + b"\x01" + (0).to_bytes(8, "little") + bytes([len(spk)]) + spk
        + (0).to_bytes(4, "little")
    )


def mine_header(prev32, merkleroot32, t):
    target = uint256_from_compact(EASY_BITS)
    prefix = (0x20000000).to_bytes(4, "little") + prev32 + merkleroot32 + t.to_bytes(4, "little") \
        + EASY_BITS.to_bytes(4, "little")
    nonce = 0
    while True:
        header = prefix + nonce.to_bytes(4, "little")
        if int.from_bytes(hash256(header), "little") <= target:
            return header
        nonce += 1


def merkle_branch(txids, pos):
    """Bitcoin Merkle branch (internal byte order) for txids[pos], duplicating an odd tail."""
    layer, branch = list(txids), []
    while len(layer) > 1:
        if len(layer) & 1:
            layer.append(layer[-1])
        branch.append(layer[pos ^ 1])
        layer = [hash256(layer[i] + layer[i + 1]) for i in range(0, len(layer), 2)]
        pos >>= 1
    return branch


def merkle_root(txids):
    layer = list(txids)
    while len(layer) > 1:
        if len(layer) & 1:
            layer.append(layer[-1])
        layer = [hash256(layer[i] + layer[i + 1]) for i in range(0, len(layer), 2)]
    return layer[0]


class MockBitcoin:
    """Easy-PoW header chain. Block anchor_idx holds ANCHOR_BLOCK_TXS txs with the anchor at
    ANCHOR_POS, so the daemon must build or forward a real two-level Merkle branch and get the
    txid byte order right; every other block holds one filler tx."""
    ANCHOR_BLOCK_TXS = 3
    ANCHOR_POS = 1

    def __init__(self, n, anchor_idx, anchor_height, anchor_id):
        self.blocks = []
        prev = b"\x00" * 32
        for h in range(n):
            if h == anchor_idx:
                txs = []
                for k in range(self.ANCHOR_BLOCK_TXS):
                    if k == self.ANCHOR_POS:
                        txs.append((anchor_tx(anchor_height, anchor_id),
                                    anchor_scriptpubkey(anchor_height, anchor_id).hex()))
                    else:
                        txs.append((bytes([0x02, h & 0xFF, k]) + b"\x00" * 5, "51"))
                pos = self.ANCHOR_POS
            else:
                txs = [(bytes([0x01, h & 0xFF]) + b"\x00" * 6, "51")]
                pos = 0
            txids = [hash256(tx) for tx, _ in txs]
            header = mine_header(prev, merkle_root(txids), 1000000 + h)
            blkhash = hash256(header)
            entries = [{"txid": txid[::-1].hex(), "tx_hex": tx.hex(), "spk_hex": spk}
                       for (tx, spk), txid in zip(txs, txids)]
            self.blocks.append({
                "hash": blkhash[::-1].hex(),
                "header_hex": header.hex(),
                "txs": entries,
                "anchor_pos": pos,
                "branch": [x[::-1].hex() for x in merkle_branch(txids, pos)],
                "txid": entries[pos]["txid"],
                "tx_hex": entries[pos]["tx_hex"],
                "spk_hex": entries[pos]["spk_hex"],
            })
            prev = blkhash

    def by_hash(self, disp):
        return next(b for b in self.blocks if b["hash"] == disp)

    def dispatch(self, method, params):
        if method == "getblockcount":
            return len(self.blocks) - 1
        if method == "getblockhash":
            return self.blocks[params[0]]["hash"]
        if method == "getblockheader":
            return self.by_hash(params[0])["header_hex"]
        if method == "getblock":
            b = self.by_hash(params[0])
            return {"tx": [{"txid": e["txid"], "hex": e["tx_hex"],
                            "vout": [{"scriptPubKey": {"hex": e["spk_hex"]}}]} for e in b["txs"]]}
        raise ValueError(f"unexpected method {method}")


def make_server(mock):
    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.0"

        def log_message(self, *_):
            pass

        def do_POST(self):
            body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
            req = json.loads(body)
            try:
                result, err = mock.dispatch(req["method"], req.get("params", [])), None
            except Exception as e:  # noqa
                result, err = None, {"code": -1, "message": str(e)}
            out = json.dumps({"result": result, "error": err, "id": req.get("id")}).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(out)))
            self.end_headers()
            self.wfile.write(out)

    return http.server.ThreadingHTTPServer(("127.0.0.1", free_port()), Handler)


class AnchordSidecarTest(SpecieTestFramework):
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
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 12)
        assert_equal(node.getfinalityinfo()["finality_floor"], 0)

        # spec: rule:btcfinality
        anchor_height = 3
        root_internal = bytes.fromhex(node.getanchor(node.getblockcount() - anchor_height)["id"])

        mock = MockBitcoin(n=4, anchor_idx=1, anchor_height=anchor_height, anchor_id=root_internal)
        server = make_server(mock)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        btc_port = server.server_address[1]

        anchord = os.path.join(repo_root(), "build", "specie-anchord")
        assert os.path.exists(anchord), f"specie-anchord not built at {anchord}"
        user, password = get_auth_cookie(node.datadir, node.chain)
        powlimit_hex = uint256_from_compact(EASY_BITS).to_bytes(32, "little").hex()
        cmd = [anchord,
               "127.0.0.1", str(btc_port), "mock:mock",
               "127.0.0.1", str(node.rpcport), f"{user}:{password}",
               "0", mock.blocks[0]["header_hex"],
               "2", "1", powlimit_hex]
        logf = open(os.path.join(node.datadir, "anchord.out"), "w")
        proc = subprocess.Popen(cmd, stdout=logf, stderr=subprocess.STDOUT)
        try:
            wait_until(lambda: node.getfinalityinfo()["finality_floor"] == anchor_height, timeout=30)
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
            server.shutdown()
            logf.close()

        # The anchor block is not a one-tx block: the branch has two levels and position 1.
        b1 = mock.blocks[1]
        assert_equal((len(b1["txs"]), b1["anchor_pos"], len(b1["branch"])), (3, 1, 2))
        # The node's SPV chain followed the mock to its tip.
        tip = node.submitbtcheaders([])
        assert_equal((tip["tip_height"], tip["tip_hash"]), (len(mock.blocks) - 1, mock.blocks[-1]["hash"]))
        assert_equal(node.getfinalityinfo()["finality_floor"], anchor_height)
        self.restart_node(0)
        assert_equal(node.getfinalityinfo()["finality_floor"], anchor_height)
        print("  anchord-sidecar: real daemon tracked mock Bitcoin, verified the anchor, advanced the floor to 3")


if __name__ == "__main__":
    AnchordSidecarTest().main()
