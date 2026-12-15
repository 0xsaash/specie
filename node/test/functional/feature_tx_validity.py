#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the canonical transaction wire deserialization contract is enforced.

Wire layout of a v1 spend: version(1) n_in(1) n_out(1) fee_max(8) expiry_height(8), then per
input amount(8) owner(48) salt(48) index(4) sig_len(4) sig, then per output amount(8) owner(48)
salt(48) index(4). Deserialization is exact. It rejects an unknown version, n_in > MAX_INPUTS (32),
n_out > MAX_OUTPUTS (32), fee_max / expiry_height / amount > A_MAX (2^32-1), a non-canonical Word
(a u32 limb >= the field modulus 0x7f000001), an index >= the ledger capacity (2^30),
sig_len > WIRE_SIG_LEN (7192), a short buffer, and trailing bytes.

Each negative changes one field of the committed valid spend and keeps the rest of the buffer
well formed, so only the check named by the case can refuse it with `TX decode failed` (RPC -22).
Each negative has a control one step inside the limit that must decode (no -22), which pins the
offset and the exact boundary. These rejections happen before any signature or consensus check.
"""
import json
import os
import struct
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, JSONRPCException, assert_equal, assert_raises_rpc_error

FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")

MAX_INPUTS = 32
MAX_OUTPUTS = 32
A_MAX = 2**32 - 1
FIELD_MODULUS = 0x7f000001
LEDGER_CAPACITY = 2**30
WIRE_SIG_LEN = 7192

OFF_VERSION, OFF_N_IN, OFF_N_OUT = 0, 1, 2
OFF_FEE_MAX, OFF_EXPIRY = 3, 11
OFF_IN0 = 19
OFF_IN0_AMOUNT = OFF_IN0
OFF_IN0_OWNER = OFF_IN0 + 8
OFF_IN0_SALT = OFF_IN0 + 56
OFF_IN0_INDEX = OFF_IN0 + 104
OFF_IN0_SIGLEN = OFF_IN0 + 108
OFF_IN0_SIG = OFF_IN0 + 112
IN_BYTES = 112 + WIRE_SIG_LEN
OUT_BYTES = 108


# Verdict on each control: it decodes, then the mempool judges it on its changed content.
# The index is the unsigned placement slot, outside the txid, so its control is accepted.
CONTROL_VERDICT = {
    "n_in > MAX_INPUTS (32)": (False, "min-fee-not-met"),
    "n_out > MAX_OUTPUTS (32)": (False, "bad-txns-in-belowout"),
    "fee_max > A_MAX": (False, "bad-txns-signature"),
    "expiry_height > A_MAX": (False, "bad-txns-signature"),
    "amount > A_MAX": (False, "min-fee-not-met"),
    "non-canonical owner Word": (False, "missing-inputs"),
    "non-canonical salt Word": (False, "missing-inputs"),
    "index >= ledger capacity": (True, None),
}


def _set(hex_str, off, val):
    b = bytearray.fromhex(hex_str)
    b[off] = val
    return b.hex()


def _put(hex_str, off, fmt, val):
    b = bytearray.fromhex(hex_str)
    struct.pack_into(fmt, b, off, val)
    return b.hex()


def _with_counts(spend_hex, n_in, n_out):
    """Repeat the spend's single input n_in times and its single output n_out times."""
    b = bytes.fromhex(spend_hex)
    assert (b[OFF_N_IN], b[OFF_N_OUT]) == (1, 1) and len(b) == OFF_IN0 + IN_BYTES + OUT_BYTES
    head = bytearray(b[:OFF_IN0])
    head[OFF_N_IN], head[OFF_N_OUT] = n_in, n_out
    inp = b[OFF_IN0:OFF_IN0 + IN_BYTES]
    out = b[OFF_IN0 + IN_BYTES:]
    return (bytes(head) + inp * n_in + out * n_out).hex()


def _long_sig(spend_hex):
    """Lengthen input 0's signature by one byte and set sig_len to match."""
    b = bytearray.fromhex(spend_hex)
    struct.pack_into("<I", b, OFF_IN0_SIGLEN, WIRE_SIG_LEN + 1)
    end = OFF_IN0_SIG + WIRE_SIG_LEN
    return (bytes(b[:end]) + b"\x00" + bytes(b[end:])).hex()


def _limb(hex_str, off, val):
    return _put(hex_str, off, "<I", val)


class TxValidityTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        fx = json.load(open(FIXTURE))
        node = self.nodes[0]
        node.generatetoowner(fx["owner"], 1 + COINBASE_MATURITY)
        spend = fx["spend"]

        b = bytes.fromhex(spend)
        assert_equal(b[OFF_VERSION], 1)
        assert_equal(struct.unpack_from("<Q", b, OFF_IN0_AMOUNT)[0], fx["coin1_amount"])
        assert_equal(b[OFF_IN0_OWNER:OFF_IN0_OWNER + 48].hex(), fx["owner"])
        assert_equal(b[OFF_IN0_SALT:OFF_IN0_SALT + 48].hex(), fx["coin1_salt"])
        assert_equal(struct.unpack_from("<I", b, OFF_IN0_SIGLEN)[0], WIRE_SIG_LEN)

        assert_equal(node.testmempoolaccept([spend])[0]["allowed"], True)

        owner_limb0 = struct.unpack_from("<I", b, OFF_IN0_OWNER)[0]
        salt_limb0 = struct.unpack_from("<I", b, OFF_IN0_SALT)[0]
        assert owner_limb0 < FIELD_MODULUS - 1 and salt_limb0 < FIELD_MODULUS - 1

        # (name, rejected buffer, control buffer one step inside the limit)
        cases = [
            ("unknown version", _set(spend, OFF_VERSION, 4), None),
            ("version 0", _set(spend, OFF_VERSION, 0), None),
            ("version 2 (bridge lock) over a v1 body", _set(spend, OFF_VERSION, 2), None),
            ("n_in > MAX_INPUTS (32)", _with_counts(spend, MAX_INPUTS + 1, 1), _with_counts(spend, MAX_INPUTS, 1)),
            ("n_out > MAX_OUTPUTS (32)", _with_counts(spend, 1, MAX_OUTPUTS + 1), _with_counts(spend, 1, MAX_OUTPUTS)),
            ("fee_max > A_MAX", _put(spend, OFF_FEE_MAX, "<Q", A_MAX + 1), _put(spend, OFF_FEE_MAX, "<Q", A_MAX)),
            ("expiry_height > A_MAX", _put(spend, OFF_EXPIRY, "<Q", A_MAX + 1), _put(spend, OFF_EXPIRY, "<Q", A_MAX)),
            ("amount > A_MAX", _put(spend, OFF_IN0_AMOUNT, "<Q", A_MAX + 1), _put(spend, OFF_IN0_AMOUNT, "<Q", A_MAX)),
            ("non-canonical owner Word", _limb(spend, OFF_IN0_OWNER, FIELD_MODULUS),
             _limb(spend, OFF_IN0_OWNER, FIELD_MODULUS - 1)),
            ("non-canonical salt Word", _limb(spend, OFF_IN0_SALT, FIELD_MODULUS),
             _limb(spend, OFF_IN0_SALT, FIELD_MODULUS - 1)),
            ("index >= ledger capacity", _put(spend, OFF_IN0_INDEX, "<I", LEDGER_CAPACITY),
             _put(spend, OFF_IN0_INDEX, "<I", LEDGER_CAPACITY - 1)),
            ("sig_len > WIRE_SIG_LEN", _long_sig(spend), None),
            ("trailing byte", spend + "00", None),
            ("short buffer", spend[:200], None),
            ("short by one byte", spend[:-2], None),
        ]
        for name, bad, control in cases:
            try:
                assert_raises_rpc_error(-22, "TX decode failed", node.testmempoolaccept, [bad])
            except AssertionError as e:
                raise AssertionError(f"{name}: not refused at decode: {e}")
            if control is None:
                continue
            try:
                r = node.testmempoolaccept([control])[0]
            except JSONRPCException as e:
                raise AssertionError(f"{name}: control one step inside the limit failed to decode: {e.error}")
            assert_equal((name, r["allowed"], r.get("reject-reason")), (name,) + CONTROL_VERDICT[name])

        assert_equal(node.getrawmempool(), [])
        assert_equal(node.testmempoolaccept([spend])[0]["allowed"], True)


if __name__ == "__main__":
    TxValidityTest().main()
