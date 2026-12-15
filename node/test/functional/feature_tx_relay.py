#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the transaction-relay RPC surface on a real node, with a real signed spend.

Replays a committed pre-signed fixture (test_framework/data/txrelay_fixture.json, built offline by
gen_txrelay_fixture.py so the test does not depend on the signer). It mines the height-1 coinbase to
the fixture owner until it matures, then checks that a bad-signature tx is rejected, the valid spend
enters the mempool with the expected txid, a same-input higher-fee_max tx does not replace it (the
protocol has no replace-by-fee, so first-seen wins), a resubmission is refused as a duplicate, and
mining the survivor drains the mempool, after which the same-input tx is refused as spending a spent
coin. Every refusal is pinned to its reason token and error.data.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import (COINBASE_MATURITY, JSONRPCException, assert_equal, assert_raises_rpc_error,
                                 rpc_port, p2p_port)

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")


def send_rejected(node, tx_hex, token, terminal):
    """sendrawtransaction must fail with -26, message == token, and error.data naming the same token."""
    try:
        node.sendrawtransaction(tx_hex)
    except JSONRPCException as e:
        assert_equal(e.error["code"], -26)
        assert_equal(e.error["message"], token)
        assert_equal(e.error["data"], {"reject": token, "terminal": terminal})
        return
    raise AssertionError(f"sendrawtransaction accepted a tx that should fail with {token}")


class TxRelayTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        dd = os.path.join(self.tmpdir, "node0")
        node = TestNode(0, dd, rpc_port(0), p2p_port(0))
        node.start([])
        self.nodes.append(node)

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)
        assert_equal(node.getrawmempool(), [])

        bad = node.testmempoolaccept([fx["bad_sig"]])[0]
        assert_equal(bad["allowed"], False)
        assert_equal(bad["reject-reason"], "bad-txns-signature")
        send_rejected(node, fx["bad_sig"], "bad-signature", True)
        assert_equal(node.getrawmempool(), [])

        assert_equal(node.testmempoolaccept([fx["spend"]])[0]["allowed"], True)
        txid = node.sendrawtransaction(fx["spend"])
        assert_equal(txid, fx["spend_txid"])
        assert txid in node.getrawmempool()
        assert_equal(node.getmempoolinfo()["size"], 1)

        rbf = node.testmempoolaccept([fx["spend_rbf"]])[0]
        assert_equal(rbf["allowed"], False)
        assert_equal(rbf["reject-reason"], "txn-mempool-conflict")
        assert_raises_rpc_error(-26, "txn-mempool-conflict", node.sendrawtransaction, fx["spend_rbf"])
        send_rejected(node, fx["spend_rbf"], "txn-mempool-conflict", False)
        mp = node.getrawmempool()
        assert_equal(mp, [txid])
        assert_equal(node.getmempoolinfo()["size"], 1)

        dup = node.testmempoolaccept([fx["spend"]])[0]
        assert_equal(dup["allowed"], False)
        assert_equal(dup["reject-reason"], "txn-already-in-mempool")
        send_rejected(node, fx["spend"], "txn-already-in-mempool", False)
        assert_equal(node.getrawmempool(), [txid])

        node.generateblock(fx["owner"], [txid])
        assert_equal(node.getrawmempool(), [])
        blk = node.getblock(node.getbestblockhash(), 2)
        assert_equal([t["txid"] for t in blk["tx"] if "txid" in t], [txid])

        spent = node.testmempoolaccept([fx["spend_rbf"]])[0]
        assert_equal(spent["allowed"], False)
        assert_equal(spent["reject-reason"], "missing-inputs")
        send_rejected(node, fx["spend_rbf"], "missing-or-spent-input", False)


if __name__ == "__main__":
    TxRelayTest().main()
