#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Offline generator for test_framework/data/txrelay_fixture.json, the pre-signed transactions used by
the tx-relay functional tests.

Deterministic and node-free: signs with the native C++ signer (via wots.py) and builds wires with
miniwallet's transaction-digest ABI. The fixture holds the owner (an XMSS root derived from a fixed
seed), the height-1 and height-2 coinbases, and these transactions: `spend` (coin1 to one output),
`spend_rbf` (same, higher fee_max), `conflict` (same input, different output salt), `multi`
(coin1 + coin2 to two outputs) and `bad_sig` (spend with one output-salt byte flipped).
Consumers pin its output salts, so change them together.
Run: python3 node/test/functional/gen_txrelay_fixture.py (needs build/libspecie_signer_shared.*)
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework import wots
from test_framework.miniwallet import Coin, MiniWallet, min_fee_max

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                   "test_framework", "data", "txrelay_fixture.json")

EMISSION = 50_000_000
OUT_DELTA = 1000
FIXTURE_SEED = bytes((0x5e + i) & 0xff for i in range(wots.WORD))


def coinbase_salt(height, index=0):
    """Returns the consensus coinbase salt for a height and output index."""
    a = height.to_bytes(4, "little") + bytes(wots.WORD - 4)
    b = index.to_bytes(4, "little") + bytes(wots.WORD - 4)
    return wots.h2(a, b)


def main():
    """Builds and signs the fixture transactions and writes the fixture JSON file."""
    signer = wots.Signer(FIXTURE_SEED)
    wallet = MiniWallet(signer)
    owner = wallet.owner

    coin1 = Coin(EMISSION, owner, coinbase_salt(1))
    coin2 = Coin(EMISSION, owner, coinbase_salt(2))

    salt42 = bytes([0x42]) + bytes(wots.WORD - 1)
    salt43 = bytes([0x43]) + bytes(wots.WORD - 1)
    salt51 = bytes([0x51]) + bytes(wots.WORD - 1)
    salt52 = bytes([0x52]) + bytes(wots.WORD - 1)

    fee_1in = min_fee_max(0, coin1.amount, version=1, n_in=1, n_out=1)
    spend, spend_txid = wallet.build_spend([coin1], [Coin(coin1.amount - OUT_DELTA, owner, salt42)])
    spend_rbf, _ = wallet.build_spend([coin1], [Coin(coin1.amount - OUT_DELTA, owner, salt42)],
                                      fee_max=fee_1in + 100000)
    conflict, conflict_txid = wallet.build_spend([coin1], [Coin(coin1.amount - OUT_DELTA, owner, salt43)])
    multi, multi_txid = wallet.build_spend(
        [coin1, coin2],
        [Coin(coin1.amount - OUT_DELTA, owner, salt51), Coin(coin2.amount, owner, salt52)])

    in_rec = 8 + wots.WORD + wots.WORD + 4 + 4 + wots.sig_bytes()
    out_salt_off = 3 + 8 + 8 + in_rec + 8 + wots.WORD
    bad = bytearray(bytes.fromhex(spend))
    assert bad[out_salt_off:out_salt_off + wots.WORD] == salt42, "bad-sig mutation is not on output salt"
    # Flip an output-salt byte, not a signature byte: this changes the digest so the txid is new
    # and the signature fails, rather than being dropped quietly as a duplicate.
    bad[out_salt_off + 5] ^= 0x01
    assert wots.tx_digest(bytes(bad)) != spend_txid, "bad-sig mutation did not move the signed digest"
    bad_sig = bad.hex()

    fx = {
        "_comment": ("tx-relay fixture; see gen_txrelay_fixture.py. owner = XMSS root from "
                     "FIXTURE_SEED. width-24: 48-B Words, 7192-B XMSS-root signatures. Pinned by "
                     "rpc_getcoin (OUT_SALT 0x42), feature_tx_multi (SALT_M1/SALT_M2 0x51/0x52), "
                     "mempool_conflict, feature_tx_relay."),
        "owner": owner.hex(),
        "coin1_amount": coin1.amount, "coin1_salt": coin1.salt.hex(),
        "coin2_amount": coin2.amount, "coin2_salt": coin2.salt.hex(),
        "spend_txid": spend_txid.hex(), "spend": spend,
        "spend_rbf": spend_rbf,
        "conflict": conflict, "conflict_txid": conflict_txid.hex(),
        "multi": multi, "multi_txid": multi_txid.hex(),
        "bad_sig": bad_sig,
    }
    with open(OUT, "w") as f:
        json.dump(fx, f, indent=1)
    print(f"wrote {OUT} (owner {owner.hex()[:16]}…, spend {len(spend)//2} B, sig {wots.sig_bytes()} B)")


if __name__ == "__main__":
    main()
