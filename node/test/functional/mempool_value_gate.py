#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""mempool_value_gate: the consensus value gates reject bad amounts and fees.

Before signature checks, Specie enforces conservation (sum in >= sum out), the signed fee ceiling
fee_max >= the minimum fee, and the per-output amount floor for non-coinbase outputs. The test
byte-edits a valid spend so each gate trips with its own reject reason. Because the value gates
run before signature verification, the stale signature is irrelevant. Unmodified txs are accepted.

Each gate is also checked at its boundary: one unit on the passing side clears every value gate (and
reaches the signature check, bad-txns-signature, when a signed field was edited), one unit on the
failing side trips the gate. The
fee case uses a fee_max at or above F_FEE so the realized-plus-security minimum is the gate that fires.
"""
import json
import os
import struct
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal
from test_framework import wots
from test_framework.miniwallet import F_FEE, min_fee_max, realized_fee, sec_fee, vsize

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")
IN_SIZE = 8 + 48 + 48 + 4 + 4 + wots.sig_bytes()
OUT_SIZE = 8 + 48 + 48 + 4
FEEMAX_OFF = 3
HDR = 3 + 8 + 8
SPEND_OUT0 = HDR + IN_SIZE
MULTI_OUT0 = HDR + 2 * IN_SIZE
MULTI_OUT1 = MULTI_OUT0 + OUT_SIZE
_CONSTANTS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..",
                          "conformance", "consensus_constants.json")
FLOOR = json.load(open(_CONSTANTS))["floor_units"]
SIG = "bad-txns-signature"


def _set_amt(hex_str, *offs_amts):
    b = bytearray.fromhex(hex_str)
    for off, amt in offs_amts:
        struct.pack_into("<Q", b, off, amt)
    return b.hex()


class ValueGateTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 2 + COINBASE_MATURITY)
        c1, c2 = fx["coin1_amount"], fx["coin2_amount"]
        total = c1 + c2

        def reason(tx):
            return node.testmempoolaccept([tx])[0]

        assert_equal(reason(fx["spend"])["allowed"], True)
        assert_equal(reason(fx["multi"])["allowed"], True)

        over = reason(_set_amt(fx["spend"], (SPEND_OUT0, c1 + 1000)))
        assert_equal(over["allowed"], False)
        assert_equal(over["reject-reason"], "bad-txns-in-belowout")

        low = reason(_set_amt(fx["spend"], (FEEMAX_OFF, 1)))
        assert_equal(low["allowed"], False)
        assert_equal(low["reject-reason"], "min-fee-not-met")

        floor = reason(_set_amt(fx["multi"], (MULTI_OUT0, 50), (MULTI_OUT1, total - 50 - 1000)))
        assert_equal(floor["allowed"], False)
        assert_equal(floor["reject-reason"], "dust")

        # The last output is the change: its wire amount is not signed (the realized change is
        # recomputed at mining), so out == in passes every gate including the signature.
        assert_equal(reason(_set_amt(fx["spend"], (SPEND_OUT0, c1)))["allowed"], True)
        assert_equal(reason(_set_amt(fx["spend"], (SPEND_OUT0, c1 + 1)))["reject-reason"], "bad-txns-in-belowout")

        tip = node.getblockcount()
        fee_min = min_fee_max(tip + 1, c1, version=1, n_in=1, n_out=1)
        assert fee_min - 1 >= F_FEE
        assert_equal(reason(_set_amt(fx["spend"], (FEEMAX_OFF, fee_min)))["reject-reason"], SIG)
        assert_equal(reason(_set_amt(fx["spend"], (FEEMAX_OFF, fee_min - 1)))["reject-reason"], "min-fee-not-met")
        assert_equal(reason(_set_amt(fx["spend"], (FEEMAX_OFF, F_FEE)))["reject-reason"], "min-fee-not-met")

        assert_equal(reason(_set_amt(fx["multi"], (MULTI_OUT0, FLOOR), (MULTI_OUT1, total - FLOOR - 1000)))
                     ["reject-reason"], SIG)
        assert_equal(reason(_set_amt(fx["multi"], (MULTI_OUT0, FLOOR - 1), (MULTI_OUT1, total - FLOOR - 1000)))
                     ["reject-reason"], "dust")
        assert_equal(reason(_set_amt(fx["multi"], (MULTI_OUT0, total - FLOOR - 1000), (MULTI_OUT1, FLOOR - 1)))
                     ["reject-reason"], "dust")

        leaves = realized_fee(F_FEE, vsize(1, 2, 2)) + sec_fee(tip, total)
        max_fixed = total - leaves - FLOOR
        assert_equal(reason(_set_amt(fx["multi"], (MULTI_OUT0, max_fixed), (MULTI_OUT1, FLOOR)))["reject-reason"], SIG)
        assert_equal(reason(_set_amt(fx["multi"], (MULTI_OUT0, max_fixed + 1), (MULTI_OUT1, FLOOR)))["reject-reason"],
                     "change-dust")


if __name__ == "__main__":
    ValueGateTest().main()
