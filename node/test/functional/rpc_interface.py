#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Checks JSON-RPC authentication, error and batch semantics over the cookie-authed HTTP server.
A bad cookie gives 401, a good cookie 200, an unknown method -32601, malformed JSON HTTP 500 with
a -32700 parse error, and batched calls return one result per request, in order, with a failing
element carrying its own error while the others still succeed.
"""
import base64
import json
import os
import sys
import urllib.error
import urllib.request
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import assert_equal, assert_raises_rpc_error, get_auth_cookie

GETCOUNT = '{"method":"getblockcount","params":[]}'


def _http(node, userpass, body):
    req = urllib.request.Request(
        f"http://127.0.0.1:{node.rpcport}/", data=body.encode(),
        headers={"Authorization": "Basic " + base64.b64encode(userpass.encode()).decode(),
                 "Content-Type": "text/plain"})
    try:
        r = urllib.request.urlopen(req, timeout=10)
        return r.status, r.read()
    except urllib.error.HTTPError as e:
        return e.code, e.read()


def _http_status(node, userpass, body):
    return _http(node, userpass, body)[0]


class RpcInterfaceTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner("01" + "0" * 94, 1)
        user, pw = get_auth_cookie(node.datadir, node.chain)
        good = f"{user}:{pw}"

        assert_equal(_http_status(node, "wrong:creds", GETCOUNT), 401)
        assert_equal(_http_status(node, good, GETCOUNT), 200)

        status, body = _http(node, good, GETCOUNT)
        assert_equal(status, 200)
        assert_equal(json.loads(body)["result"], 1)

        status, body = _http(node, good, "{ not json")
        assert_equal(status, 500)
        assert_equal(json.loads(body)["error"]["code"], -32700)

        assert_raises_rpc_error(-32601, "Method not found", node.nosuchmethod)

        assert_raises_rpc_error(-8, "Block height out of range", node.getblockhash, 99999)
        assert_raises_rpc_error(-8, "Block height out of range", node.getblockhash, -1)

        tip = node.getblockhash(1)
        batch = node.rpc.batch([node.rpc.getblockcount.get_request(),
                                node.rpc.getbestblockhash.get_request()])
        assert_equal(len(batch), 2)
        assert_equal(batch[0]["result"], 1)
        assert_equal(batch[1]["result"], tip)

        status, body = _http(node, good, json.dumps([
            {"method": "getblockcount", "params": [], "id": 1},
            {"method": "nosuchmethod", "params": [], "id": 2},
            {"method": "getblockhash", "params": [1], "id": 3}]))
        assert_equal(status, 200)
        replies = json.loads(body)
        assert_equal([r["id"] for r in replies], [1, 2, 3])
        assert_equal((replies[0]["result"], replies[0]["error"]), (1, None))
        assert_equal(replies[1]["result"], None)
        assert_equal(replies[1]["error"]["code"], -32601)
        assert_equal((replies[2]["result"], replies[2]["error"]), (tip, None))


if __name__ == "__main__":
    RpcInterfaceTest().main()
