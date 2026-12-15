#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Pins the reject-reason tokens of sendrawtransaction as a stable machine contract.

A wallet classifies a broadcast reject by matching the token exactly: the auto-replay logic treats
"missing-or-spent-input" and "txn-already-in-mempool" as benign (the tx already landed) and
anything else, such as "bad-signature", as a real failure. The test asserts the exact message per
reject class, so renaming a token fails here instead of breaking the wallet. Tokens are append-only.

Every reject also carries error.data = {reject, terminal}, where terminal says whether any later
chain progress could admit these exact bytes. It is asserted per class.

sendrawtransaction (code -26) and testmempoolaccept use different token sets for the same verdict
(e.g. missing-or-spent-input vs missing-inputs). A wallet must pick one RPC and its matching set;
this test pins the sendrawtransaction set.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import COINBASE_MATURITY, JSONRPCException, assert_equal, rpc_port, p2p_port
import json

RPC_TRANSACTION_REJECTED = -26

TOK_DUPLICATE   = "txn-already-in-mempool"
TOK_CONFLICT    = "txn-mempool-conflict"
TOK_SIGNATURE   = "bad-signature"
TOK_MEMBERSHIP  = "missing-or-spent-input"


class RpcRejectTokensTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-checkstatedb"])
        self.nodes.append(node)

    def _reject_token(self, node, rawtx):
        try:
            node.sendrawtransaction(rawtx)
        except JSONRPCException as e:
            err = e.error
            data = err.get("data")
            assert isinstance(data, dict), (
                f"reject {err.get('message')!r} carries no machine-readable error.data — a wallet is forced "
                f"back onto parsing the human string (got {data!r})")
            assert_equal(data["reject"], err["message"])
            assert isinstance(data["terminal"], bool), (
                f"error.data.terminal must be a JSON bool, got {data['terminal']!r} — a truthy string would "
                f"make every reject look terminal to a caller doing `if terminal:`")
            return err["code"], err["message"], data["terminal"]
        raise AssertionError("sendrawtransaction ACCEPTED a tx that should have been rejected")

    def run_test(self):
        node = self.nodes[0]
        fpath = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                             "test_framework", "data", "txrelay_fixture.json")
        with open(fpath) as f:
            fx = json.load(f)
        node.generatetoowner(fx["owner"], 2 + COINBASE_MATURITY)

        assert_equal(node.getrawmempool(), [])
        code, msg, terminal = self._reject_token(node, fx["bad_sig"])
        assert_equal(code, RPC_TRANSACTION_REJECTED)
        assert_equal(msg, TOK_SIGNATURE)
        assert_equal(terminal, True)
        print(f"  [signature]  {msg!r} terminal={terminal}")
        assert_equal(node.getrawmempool(), [])
        tma_sig = node.testmempoolaccept([fx["bad_sig"]])[0]
        assert_equal(tma_sig["allowed"], False)
        assert_equal(tma_sig["reject-reason"], "bad-txns-signature")

        assert_equal(node.sendrawtransaction(fx["spend"]), fx["spend_txid"])
        code, msg, terminal = self._reject_token(node, fx["spend"])
        assert_equal(code, RPC_TRANSACTION_REJECTED)
        assert_equal(msg, TOK_DUPLICATE)
        assert_equal(terminal, False)
        print(f"  [duplicate]  {msg!r} terminal={terminal}")

        code, msg, terminal = self._reject_token(node, fx["conflict"])
        assert_equal(code, RPC_TRANSACTION_REJECTED)
        assert_equal(msg, TOK_CONFLICT)
        assert_equal(terminal, False)
        print(f"  [conflict]   {msg!r} terminal={terminal}")

        code, msg, terminal = self._reject_token(node, fx["bad_sig"])
        assert_equal(code, RPC_TRANSACTION_REJECTED)
        assert_equal(msg, TOK_CONFLICT)
        assert_equal(terminal, False)
        print(f"  [fast-path]  bad-sig over a pooled coin -> {msg!r} terminal={terminal} "
              f"(conflict precedes the XMSS verify)")

        node.generateblock(fx["owner"], [fx["spend_txid"]])
        assert_equal(node.getrawmempool(), [])
        code, msg, terminal = self._reject_token(node, fx["spend"])
        assert_equal(code, RPC_TRANSACTION_REJECTED)
        assert_equal(msg, TOK_MEMBERSHIP)
        assert_equal(terminal, False)
        print(f"  [membership] {msg!r} terminal={terminal}")

        tma = node.testmempoolaccept([fx["spend"]])[0]
        assert_equal(tma["allowed"], False)
        assert tma["reject-reason"] != TOK_MEMBERSHIP, (
            "testmempoolaccept now returns the sendrawtransaction token — the two sets were unified, which "
            "silently changes the contract for whichever consumer expected the other")
        assert_equal(tma["reject-reason"], "missing-inputs")
        print(f"  [cross-set]  testmempoolaccept says {tma['reject-reason']!r}, distinct from sendraw's "
              f"{TOK_MEMBERSHIP!r} (intentional)")

        print("rpc_reject_tokens OK: sendrawtransaction reject tokens are exact + stable; the wallet can "
              "classify by equality, not by guessing spelling variants")


if __name__ == "__main__":
    RpcRejectTokensTest().main()
