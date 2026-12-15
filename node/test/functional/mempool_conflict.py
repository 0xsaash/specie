#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""mempool_conflict: a non-replacement double-spend of a mempool coin is rejected.

With a tx spending coin1 already in the mempool, a second tx spending the same coin with an equal
fee (a different output, not a higher-fee replacement) is refused as a mempool conflict, and the
mempool keeps the original. The higher-fee replacement path is covered by feature_tx_relay.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_raises_rpc_error

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")



class MempoolConflictTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)

        txid = node.sendrawtransaction(fx["spend"])
        assert_equal(node.getrawmempool(), [txid])

        res = node.testmempoolaccept([fx["conflict"]])[0]
        assert_equal(res["allowed"], False)
        assert_equal(res["reject-reason"], "txn-mempool-conflict")
        assert_raises_rpc_error(-26, "txn-mempool-conflict", node.sendrawtransaction, fx["conflict"])

        assert_equal(node.getrawmempool(), [txid])
        assert_equal(node.getmempoolinfo()["size"], 1)


if __name__ == "__main__":
    MempoolConflictTest().main()
