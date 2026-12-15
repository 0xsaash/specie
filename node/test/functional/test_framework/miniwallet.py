# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""A small Python wallet for the tx-relay functional tests; it builds and signs Specie spends.

It mirrors the node's canonical transaction wire and digest, and signs with the native XMSS-root
signer through the ctypes binding in wots.py. A test can mine a coinbase to the wallet's owner,
recover the coin's opening (amount, owner, salt) from getblock verbosity 2, spend it with a real
signature and submit it with sendrawtransaction, with no wallet daemon involved.

Wire: u8 version=1, u8 n_in, u8 n_out, u64 fee_max, u64 expiry_height, then n_in inputs
(u64 amount, Word owner, Word salt, u32 index, u32 sig_len, sig) and n_out outputs
(u64 amount, Word owner, Word salt, u32 index). A wallet emits index 0; the producer sets the slot.
The digest excludes signatures, so placeholder signatures of the right length suffice to compute it.
Words are 48 bytes: 12 little-endian u32 limbs, each below the field prime.
"""
import struct

from test_framework import wots

TX_VERSION = 1
MAX_INPUTS = 32
MAX_OUTPUTS = 32
WORD = 48
F_FEE = 2
NET_REGTEST = wots.NET_REGTEST


# spec: rule:validtx
WIRE_SIG_LEN = wots.sig_bytes()
WIRE_PER_INPUT = 8 + 48 + 48 + 4 + WIRE_SIG_LEN
WIRE_PER_OUTPUT = 8 + 48 + 48
WIRE_FIXED = 1 + 1 + 1 + 8 + 8
WIRE_V2_EXTRA = 48 + 8 + 4 + 48 + 48
WIRE_V3_EXTRA = 4 * 48 + 2 * 4
VSIZE_REF = WIRE_FIXED + WIRE_PER_INPUT + 2 * WIRE_PER_OUTPUT
HALVING_INTERVAL = 210000
SEC_FEE_BPS = [4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19]
SEC_FEE_BPS_MAX = 20


def vsize(version, n_in, n_out):
    """Wire size in bytes of a tx with the given version and input and output counts."""
    extra = WIRE_V2_EXTRA if version == 2 else (WIRE_V3_EXTRA if version == 3 else 0)
    return WIRE_FIXED + extra + WIRE_PER_INPUT * n_in + WIRE_PER_OUTPUT * n_out


def realized_fee(base_fee, vsz):
    """The burned congestion fee, floor(base_fee * vsize / VSIZE_REF)."""
    return base_fee * vsz // VSIZE_REF


def sec_fee(height, sum_in):
    """The security fee paid to the coinbase: input value times the epoch's basis points."""
    k = height // HALVING_INTERVAL
    bps = SEC_FEE_BPS_MAX if k >= 11 else SEC_FEE_BPS[k]
    return sum_in * bps // 10000


def min_fee_max(height, sum_in, version, n_in, n_out, base_fee=F_FEE):
    """Smallest signed fee ceiling the mempool accepts at the floor base fee."""
    return realized_fee(base_fee, vsize(version, n_in, n_out)) + sec_fee(height, sum_in)
def _b(word):
    if isinstance(word, str):
        word = bytes.fromhex(word)
    assert len(word) == WORD, f"word must be 48 bytes, got {len(word)}"
    return bytes(word)


class Coin:
    """An opening (amount, owner, salt) for a spendable coin or a transaction output."""
    def __init__(self, amount, owner, salt):
        self.amount = int(amount)
        self.owner = _b(owner)
        self.salt = _b(salt)

    def commitment(self):
        return wots.commit(self.amount, self.owner, self.salt)


# spec: def:txexpiry
WORKED_EXAMPLE_EXPIRY = 1_000_000


def txid(inputs, outputs, fee_max, expiry=WORKED_EXAMPLE_EXPIRY, version=TX_VERSION,
         network_id=NET_REGTEST, height=0):
    """Compute the native transaction digest from the wire with placeholder signatures."""
    assert len(inputs) <= MAX_INPUTS and len(outputs) <= MAX_OUTPUTS
    if version != TX_VERSION:
        raise ValueError("MiniWallet handles only v1 spends; use bridge_tx for v2/v3")
    dummy = [bytes(wots.sig_bytes()) for _ in inputs]
    wire = serialize_tx(inputs, outputs, dummy, fee_max, expiry, version)
    return wots.tx_digest(wire, network_id, height)


def serialize_tx(inputs, outputs, sigs, fee_max, expiry=WORKED_EXAMPLE_EXPIRY, version=TX_VERSION):
    """Serialize a v1 tx to canonical wire bytes, with one signature per input."""
    assert len(sigs) == len(inputs)
    if version != TX_VERSION:
        raise ValueError("MiniWallet handles only v1 spends; use bridge_tx for v2/v3")
    b = bytearray()
    b.append(version)
    b.append(len(inputs))
    b.append(len(outputs))
    b += struct.pack("<Q", fee_max)
    b += struct.pack("<Q", expiry)       # spec: def:txexpiry
    for c, sig in zip(inputs, sigs):
        b += struct.pack("<Q", c.amount)
        b += c.owner
        b += c.salt
        b += struct.pack("<I", 0)
        b += struct.pack("<I", len(sig))
        b += sig
    for c in outputs:
        b += struct.pack("<Q", c.amount)
        b += c.owner
        b += c.salt
        b += struct.pack("<I", 0)
    return bytes(b)


class MiniWallet:

    """Builds test spends under one XMSS-root owner; it keeps no durable leaf cursor."""
    def __init__(self, signer):
        self.signer = signer
        self.owner = signer.owner

    def coinbase_from_block(self, node, height, index=0):
        """Recover a coinbase coin owned by this wallet from getblock verbosity 2."""
        cb = node.getblock(node.getblockhash(height), 2)["coinbase"][index]
        coin = Coin(cb["amount"], cb["owner"], cb["salt"])
        assert coin.owner == self.owner, "coinbase owner != wallet owner (mine to wallet.owner)"
        return coin

    def build_spend(self, inputs, outputs, fee_max=None, expiry=WORKED_EXAMPLE_EXPIRY,
                    version=TX_VERSION, network_id=NET_REGTEST, height=0):
        """Build and sign a spend; return (tx_hex, digest), defaulting fee_max above the mempool floor."""
        sum_in = sum(c.amount for c in inputs)
        if fee_max is None:
            fee_max = sec_fee(height, sum_in) + realized_fee(F_FEE * 64, vsize(version, len(inputs), len(outputs)))
        assert fee_max >= F_FEE, "fee_max below F_FEE floor"
        dig = txid(inputs, outputs, fee_max, expiry, version, network_id, height)
        # Every input signs the same digest and the test signer reuses its leaf;
        # production wallets reserve a fresh leaf per signature.
        sigs = [self.signer.sign(dig) for _ in inputs]
        return serialize_tx(inputs, outputs, sigs, fee_max, expiry, version).hex(), dig
