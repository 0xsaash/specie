#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the -lightserve read-only /light/ REST surface.

-lightserve exposes consensus headers, aggregates (by hash or the active-chain frontier) and
membership proofs without authentication.
The test checks no-auth GETs return correct data with Access-Control-Allow-Origin, that bad
requests give 404/400, that headers?count past the tip is cut at the tip, and the per-IP rate limits:
aggregate and headers share a budget of 8 per minute and membership has 30; the request where each
budget runs out is pinned exactly, with Retry-After: 60 on the refusal.
It also checks the admin JSON-RPC at '/' still requires cookie auth (401 without it).
"""
import json
import os
import sys
import urllib.error
import urllib.request
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework import wots
from test_framework.util import CANONICAL_OWNER, assert_equal, rpc_port, p2p_port, wait_until

AGG_LAG = 6


LIGHT_RATE_PER_MIN = 8
LIGHT_MEMBERSHIP_PER_MIN = 30


class LightServeTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        n = TestNode(0, os.path.join(self.tmpdir, "n0"), rpc_port(0), p2p_port(0))
        n.start(["-lightserve", "-provemock=1", "-servemembership"])
        self.nodes.append(n)

    def run_test(self):
        n = self.nodes[0]
        port = n.rpcport
        n.generatetoowner(CANONICAL_OWNER, 8)
        f = n.getblockcount() - AGG_LAG
        hf = n.getblockhash(f)

        # Every aggregate/headers request is recorded in order: they share one per-IP budget.
        bucket = []

        def light(path):
            try:
                r = urllib.request.urlopen(f"http://127.0.0.1:{port}/light/{path}", timeout=15)
                out = (r.status, r.headers.get("Access-Control-Allow-Origin"), r.read().decode())
                retry = r.headers.get("Retry-After")
            except urllib.error.HTTPError as e:
                out = (e.code, e.headers.get("Access-Control-Allow-Origin"), e.read().decode())
                retry = e.headers.get("Retry-After")
            if path.split("?")[0] in ("aggregate", "headers"):
                bucket.append((path, out[0], retry, out[2]))
            return out

        s, cors, body = light("blockcount")
        assert_equal(s, 200); assert_equal(cors, "*"); assert_equal(json.loads(body)["result"], 8)

        s, cors, body = light(f"blockhash?height={f}")
        assert_equal(json.loads(body)["result"], hf); assert_equal(cors, "*")

        s, cors, body = light(f"header?hash={hf}")
        hdr = json.loads(body)["result"]
        assert_equal(len(hdr) // 2, 292); assert_equal(cors, "*")

        # Polled over RPC so the wait does not spend the HTTP aggregate budget.
        wait_until(lambda: n.getaggregate(hf)["stored"], timeout=30)
        s, cors, body = light(f"aggregate?hash={hf}")
        agg_by_hash = json.loads(body)["result"]
        assert_equal(s, 200); assert_equal(cors, "*")
        assert_equal(agg_by_hash["hash"], hf)
        assert_equal(agg_by_hash["height"], f)
        assert agg_by_hash["size"] > 0

        # Bare /light/aggregate (no ?hash) serves the highest held aggregate on the active chain.
        s, cors, body = light("aggregate")
        agg_active = json.loads(body)["result"]
        assert_equal(s, 200); assert_equal(cors, "*")
        assert agg_active["height"] >= f
        assert_equal(agg_active["hash"], n.getblockhash(agg_active["height"]))
        assert agg_active["size"] > 0
        assert_equal(agg_active, n.getaggregatebytes(agg_active["hash"]))

        s, cors, body = light("headers?start=1&count=4")
        hh = json.loads(body)["result"]
        assert_equal(hh["count"], 4); assert_equal(len(hh["headers"]) // 2, 4 * 292)
        each = "".join(json.loads(light(f"header?hash={n.getblockhash(h)}")[2])["result"] for h in range(1, 5))
        assert_equal(hh["headers"], each)

        s, cors, body = light("headers?start=5&count=100")
        hh = json.loads(body)["result"]
        assert_equal(s, 200)
        assert_equal(hh["count"], 4)
        assert_equal(len(hh["headers"]) // 2, 4 * 292)
        assert_equal(hh["headers"][-2 * 292:], json.loads(light(f"header?hash={n.getblockhash(8)}")[2])["result"])

        negatives = (
            ("bogus", 404), ("header", 400), ("blockhash", 400),
            ("aggregate?hash=", 400),
            ("aggregate?hash", 400),
            (f"aggregate?blockhash={hf}", 400),
            ("sendrawtransaction", 404), ("submitblock", 404), ("stop", 404),
            ("generatetoowner", 404), ("setmocktime", 404),
            ("blockhash?height=abc", 400),
            ("blockhash?height=999999999999999999999", 400),
            ("headers?start=notanumber&count=4", 400),
        )
        for path, code in negatives:
            st, cors_hdr, _ = light(path)
            assert_equal(st, code)
            assert_equal(cors_hdr, "*")

        try:
            req = urllib.request.Request(f"http://127.0.0.1:{port}/",
                                         data=b'{"method":"getblockcount","params":[]}', method="POST")
            urllib.request.urlopen(req, timeout=15)
            raise AssertionError("admin / must require auth")
        except urllib.error.HTTPError as e:
            assert_equal(e.code, 401)

        limited = 0
        for _ in range(LIGHT_RATE_PER_MIN + 4):
            st, _, _ = light(f"aggregate?hash={hf}")
            if st == 503:
                limited += 1
        # The window is 60 s and every request above ran inside it, so exactly the first
        # LIGHT_RATE_PER_MIN aggregate/headers requests were served and every later one refused.
        assert len(bucket) > LIGHT_RATE_PER_MIN + 4
        for i, (path, st, retry, body) in enumerate(bucket):
            if i < LIGHT_RATE_PER_MIN:
                assert st != 503, f"request {i + 1} ({path}) refused inside the {LIGHT_RATE_PER_MIN}/min budget"
            else:
                assert_equal((i + 1, path, st, retry), (i + 1, path, 503, "60"))
                assert "rate limited" in body, body
        assert limited > 0, (
            f"{LIGHT_RATE_PER_MIN + 4} aggregate requests in one window and none was refused — the HTTP "
            f"surface is unthrottled while its P2P twin is bounded at {LIGHT_RATE_PER_MIN}/min")
        print(f"  lightserve: aggregate is rate-limited per IP ({limited} of "
              f"{LIGHT_RATE_PER_MIN + 4} refused with 503)")

        st, _, _ = light("blockcount")
        assert_equal(st, 200)
        print("  lightserve: cheap endpoints stay unthrottled (blockcount still 200 after the burst)")

        n.generatetoowner(CANONICAL_OWNER, 20)
        cb = n.getblock(n.getblockhash(2), 2)["coinbase"][0]
        c = wots.commit(cb["amount"], bytes.fromhex(cb["owner"]), bytes.fromhex(cb["salt"]))
        s, cors, body = light(f"membership?commitment={c.hex()}")
        assert_equal(s, 200); assert_equal(cors, "*")
        proof = json.loads(body)["result"]
        assert_equal(proof["present"], True)
        assert_equal(proof["leaf"], c.hex())
        assert_equal(len(proof["siblings"]), 30)
        assert_equal(proof, n.getmembershipproof(c.hex()))
        fake = (bytes([0xAB]) + bytes(47)).hex()
        s, _, body = light(f"membership?commitment={fake}")
        assert_equal(json.loads(body)["result"]["present"], False)
        st, cors_hdr, _ = light("membership")
        assert_equal(st, 400); assert_equal(cors_hdr, "*")
        st, _, _ = light(f"membership?commitment={c.hex()}")
        assert_equal(st, 200)

        # Membership has its own per-IP budget. Four requests above took a slot, the
        # parameterless one included, because the budget check runs before parameter parsing.
        # The budget runs out exactly after LIGHT_MEMBERSHIP_PER_MIN requests.
        served = 4
        while served < LIGHT_MEMBERSHIP_PER_MIN:
            st, _, _ = light(f"membership?commitment={c.hex()}")
            assert_equal(st, 200)
            served += 1
        st, _, body = light(f"membership?commitment={c.hex()}")
        assert_equal(st, 503)
        assert "rate limited" in body, body
        st, _, _ = light("blockcount")
        assert_equal(st, 200)
        print("  lightserve: /light/membership serves inclusion proofs (== getmembershipproof), present=false "
              "for unknowns, 400 on missing param, unthrottled after the aggregate burst")

        print("  lightserve: no-auth CORS GETs serve blockcount/blockhash/header(292)/aggregate/headers/"
              "membership; 404/400 negatives with CORS; admin / stays cookie-gated (401)")


if __name__ == "__main__":
    LightServeTest().main()
