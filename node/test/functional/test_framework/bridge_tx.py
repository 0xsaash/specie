# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Builders for bridge registration and bridge lock transactions in the functional tests.

build_register makes a v3 BRIDGE_REGISTER (op-5) tx; build_lock makes a v2 BRIDGE_LOCK (op-3) tx.
The bridge blob follows fee_max and expiry, before the inputs. The registration chain_id is derived
with the same h2 fold the node uses. The tx digest comes from the node's C ABI (wots.tx_digest), so
the bridge digest is never re-implemented: the bytes are laid out and the ABI's digest is signed.

Registration parameters are four words (burn_contract, anchor_genesis, recovery_rule,
release_vk_commit) plus envelope_version and staleness_window. The only static check is
envelope_version == 1. Each tag yields a distinct chain_id.

The ad-valorem security fee (sec_fee) is included in fee_max and in the floating change, as for
ordinary spends.
"""
import struct
from test_framework import wots
from test_framework.miniwallet import Coin, WORKED_EXAMPLE_EXPIRY, sec_fee

WORD = 48
V_LOCK, V_REGISTER = 2, 3
FIELD_MODULUS = 0x7f000001
DOM_CHAIN_ID = 0x43484944
REGISTRATION_FEE = 1050000
SUPPORTED_ENVELOPE_VERSION = 1


def _word(limbs):
    b = bytearray(WORD)
    for i, v in enumerate(limbs):
        struct.pack_into("<I", b, i * 4, v % FIELD_MODULUS)
    return bytes(b)


def reg_params(tag, bad_envelope=False):
    """Return canonical registration parameters for tag; bad_envelope picks an unsupported version."""
    return dict(
        burn_contract=_word([0x1000 + tag] + [0] * 11),
        anchor_genesis=_word([0x2000 + tag] + [0] * 11),
        recovery_rule=_word([0x3000 + tag] + [0] * 11),
        release_vk_commit=_word([0x4000 + tag] + [0] * 11),
        envelope_version=(2 if bad_envelope else SUPPORTED_ENVELOPE_VERSION),
        staleness=100,
    )


def reg_params_from_words(param_words_bytes):
    """Decode the 240-byte registration parameter words into a parameter dict."""
    assert len(param_words_bytes) == 5 * WORD, f"param_words must be 240 bytes, got {len(param_words_bytes)}"
    w = [param_words_bytes[i * WORD:(i + 1) * WORD] for i in range(5)]
    cfg = w[4]
    envelope_version = struct.unpack_from("<I", cfg, 0)[0]
    staleness = struct.unpack_from("<I", cfg, 4)[0]
    return dict(burn_contract=w[0], anchor_genesis=w[1], recovery_rule=w[2], release_vk_commit=w[3],
                envelope_version=envelope_version, staleness=staleness)


def chain_id(rp):
    """Derive the bridge chain_id by folding the registration parameters with h2."""
    cfg = bytearray(WORD)
    struct.pack_into("<I", cfg, 0, rp["envelope_version"])
    struct.pack_into("<I", cfg, 4, rp["staleness"])
    acc = bytearray(WORD)
    struct.pack_into("<I", acc, 0, DOM_CHAIN_ID)
    acc = bytes(acc)
    for w in (rp["burn_contract"], rp["anchor_genesis"], rp["recovery_rule"], rp["release_vk_commit"], bytes(cfg)):
        acc = wots.h2(acc, w)
    return acc


def _blob(version, rp, lock):
    b = bytearray()
    if version == V_REGISTER:
        b += rp["burn_contract"] + rp["anchor_genesis"] + rp["recovery_rule"] + rp["release_vk_commit"]
        b += struct.pack("<I", rp["envelope_version"]) + struct.pack("<I", rp["staleness"])
    elif version == V_LOCK:
        b += lock["chain_id"] + struct.pack("<Q", lock["a_lock"]) + struct.pack("<I", lock["mint_selector"])
        b += lock["dest"] + lock["nonce"]
    return bytes(b)


def _serialize(version, inputs, outputs, sigs, fee_max, expiry, rp, lock):
    b = bytearray([version, len(inputs), len(outputs)])
    b += struct.pack("<Q", fee_max) + struct.pack("<Q", expiry)
    b += _blob(version, rp, lock)
    for c, sig in zip(inputs, sigs):
        b += struct.pack("<Q", c.amount) + c.owner + c.salt + struct.pack("<I", 0) + struct.pack("<I", len(sig)) + sig
    for c in outputs:
        b += struct.pack("<Q", c.amount) + c.owner + c.salt + struct.pack("<I", 0)
    return bytes(b)


def _build(signer, version, inputs, outputs, fee_max, expiry, rp=None, lock=None,
           network_id=wots.NET_REGTEST):
    dummy = [b"\x00" * wots.sig_bytes()] * len(inputs)
    dig = wots.tx_digest(_serialize(version, inputs, outputs, dummy, fee_max, expiry, rp, lock),
                         network_id=network_id)
    sigs = [signer.sign(dig) for _ in inputs]
    return _serialize(version, inputs, outputs, sigs, fee_max, expiry, rp, lock).hex(), dig.hex()


def build_register(signer, coin, tag, change_owner, change_salt, fee=1000, expiry=WORKED_EXAMPLE_EXPIRY,
                   bad_envelope=False, network_id=wots.NET_REGTEST):
    """Build a signed registration tx; returns (wire hex, digest hex, chain_id)."""
    rp = reg_params(tag, bad_envelope=bad_envelope)
    sec = sec_fee(0, coin.amount)
    change = Coin(coin.amount - REGISTRATION_FEE - sec - fee, change_owner, change_salt)
    wire, tid = _build(signer, V_REGISTER, [coin], [change], fee + sec, expiry, rp=rp, network_id=network_id)
    return wire, tid, chain_id(rp)


def build_register_full(signer, coin, rp, change_owner, change_salt, fee=1000, expiry=WORKED_EXAMPLE_EXPIRY,
                        network_id=wots.NET_REGTEST):
    """Build a signed registration tx from explicit parameters; returns (wire, digest, chain_id)."""
    sec = sec_fee(0, coin.amount)
    change = Coin(coin.amount - REGISTRATION_FEE - sec - fee, change_owner, change_salt)
    wire, tid = _build(signer, V_REGISTER, [coin], [change], fee + sec, expiry, rp=rp, network_id=network_id)
    return wire, tid, chain_id(rp)


def build_lock(signer, coin, cid, a_lock, dest, nonce, change_owner, change_salt, mint_selector=1,
               fee=1000, expiry=WORKED_EXAMPLE_EXPIRY, network_id=wots.NET_REGTEST):
    """Build a signed lock tx for chain cid; returns (wire hex, digest hex)."""
    lock = dict(chain_id=cid, a_lock=a_lock, mint_selector=mint_selector, dest=dest, nonce=nonce)
    sec = sec_fee(0, coin.amount)
    change = Coin(coin.amount - a_lock - sec - fee, change_owner, change_salt)
    return _build(signer, V_LOCK, [coin], [change], fee + sec, expiry, lock=lock, network_id=network_id)
