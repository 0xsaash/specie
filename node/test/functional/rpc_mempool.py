#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test of the mempool RPC surface on a single regtest node.
It matures a coinbase, then checks getmempoolinfo, testmempoolaccept, getrawmempool (ids and
verbose), getmempoolentry and getrawtransaction against a WOTS+-signed spend from the tx-relay
fixture. A bad signature must be rejected and the valid spend accepted without mutating the pool.
Sizes, fees and reject reasons are pinned to exact values: the pooled fee is the signed fee_max,
and the mined change is the input minus the realized fee plus the security fee.
"""
import json
import os
import struct
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.miniwallet import F_FEE, realized_fee, sec_fee, vsize
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_greater_than, assert_raises_rpc_error, chain_datadir_subdir


FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")


class MempoolRpcTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)

        assert_equal(node.getmempoolinfo()["size"], 0)
        assert_equal(node.getrawmempool(), [])

        spend_bytes = bytes.fromhex(fx["spend"])
        size = len(spend_bytes)
        fee_max = struct.unpack_from("<Q", spend_bytes, 3)[0]

        bad = node.testmempoolaccept([fx["bad_sig"]])[0]
        assert_equal(bad["allowed"], False)
        assert_equal(bad["reject-reason"], "bad-txns-signature")
        tma = node.testmempoolaccept([fx["spend"]])[0]
        assert_equal(tma["allowed"], True)
        assert_equal(tma["txid"], fx["spend_txid"])
        assert_equal(tma["vsize"], size)
        assert_equal(tma["fees"]["base"], fee_max)
        # maxfeerate caps fee_max less the security fee due at the next height, at the exact boundary. The
        # security fee is mandatory and scales with value, so a cap counting it would refuse large spends.
        sec_next = sec_fee(node.getblockcount() + 1, fx["coin1_amount"])
        rate_ok = -(-(fee_max - sec_next) * 1000 // size)
        # A cap that counted the security fee would refuse the tx at rate_ok.
        assert_greater_than(-(-fee_max * 1000 // size), rate_ok)
        assert_equal(node.testmempoolaccept([fx["spend"]], rate_ok)[0]["allowed"], True)
        low = node.testmempoolaccept([fx["spend"]], rate_ok - 1)[0]
        assert_equal(low["allowed"], False)
        assert_equal(low["reject-reason"], "max-fee-exceeded")
        assert_raises_rpc_error(None, "max-fee-exceeded", node.sendrawtransaction, fx["spend"], rate_ok - 1)
        assert_equal(node.getrawmempool(), [])

        txid = node.sendrawtransaction(fx["spend"])
        assert_equal(txid, fx["spend_txid"])

        info = node.getmempoolinfo()
        assert_equal(info["size"], 1)
        assert_equal(info["bytes"], size)
        assert_equal(info["total_fee"], fee_max)

        assert_equal(node.getrawmempool(), [txid])
        verbose = node.getrawmempool(True)
        assert_equal(list(verbose.keys()), [txid])
        entry = node.getmempoolentry(txid)
        assert_equal(entry["vsize"], size)
        assert_equal(entry["weight"], size * 4)
        assert_equal(entry["fee"], fee_max)
        assert_equal(entry["fees"]["base"], fee_max)
        assert_equal(entry["replaceable"], False)
        for k in ("vsize", "weight", "fee", "fees"):
            assert_equal(verbose[txid][k], entry[k])
        assert_raises_rpc_error(-5, "Transaction not in mempool", node.getmempoolentry, "00" * 48)
        assert_raises_rpc_error(-5, "No such transaction", node.getrawtransaction, "00" * 48)

        raw = node.getrawtransaction(txid)
        assert_equal(raw, fx["spend"])

        dup = node.testmempoolaccept([fx["spend"]])[0]
        assert_equal(dup["allowed"], False)
        assert_equal(dup["reject-reason"], "txn-already-in-mempool")

        assert_equal(len(node.testmempoolaccept([fx["spend"]] * 25)), 25)
        assert_raises_rpc_error(None, "at most 25", node.testmempoolaccept, [fx["spend"]] * 26)
        print("  [cap] testmempoolaccept accepts 25 and refuses 26 — the batch cannot be used to hog cs_main")

        node.generateblock(fx["owner"], [txid])
        assert_equal(node.getrawmempool(), [])
        for bh in (node.getbestblockhash(), node.getblockhash(1)):
            assert_equal(node.getblock(bh, 1)["size"], len(bytes.fromhex(node.getblock(bh, 0))))
        conf = node.getrawtransaction(txid, True)
        assert_equal(conf["txid"], txid)
        assert_equal(conf["blockhash"], node.getbestblockhash())
        assert_equal(conf["height"], 2 + COINBASE_MATURITY)
        assert_equal(conf["confirmations"], 1)
        assert conf["hex"] != fx["spend"], "the mined tx should carry the REALIZED-fee change, not fee_max"
        c1 = fx["coin1_amount"]
        realized = realized_fee(F_FEE, vsize(1, 1, 1)) + sec_fee(conf["height"], c1)
        assert_greater_than(fee_max, realized)
        assert_equal([o["amount"] for o in conf["vout"]], [c1 - realized])
        assert_equal(node.testmempoolaccept([fx["spend"]])[0]["reject-reason"], "missing-inputs")
        print("  [confirmed] getrawtransaction resolves a mined tx through the session index")

        mined_hex, mined_block = conf["hex"], conf["blockhash"]
        node.generatetoowner(fx["owner"], 1)
        self.restart_node(0)
        assert_equal(node.getblock(mined_block, 1)["hash"], mined_block)
        again = node.getrawtransaction(txid, True)
        assert_equal(again["hex"], mined_hex)
        assert_equal(again["blockhash"], mined_block)
        print("  [historical] getrawtransaction still resolves the tx after a restart")

        # The tip is cached at startup. The confirmed payment one block back needs a disk read.
        path = os.path.join(node.datadir, chain_datadir_subdir(node.chain), "blocks", "blk00000.dat")
        os.rename(path, path + ".saved")
        try:
            assert_raises_rpc_error(-20, "block body", node.getrawtransaction, txid)
            assert_raises_rpc_error(-5, "No such transaction", node.getrawtransaction, "00" * 48)
        finally:
            os.rename(path + ".saved", path)
        assert_equal(node.getrawtransaction(txid), mined_hex)


if __name__ == "__main__":
    MempoolRpcTest().main()
