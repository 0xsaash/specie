# Copyright (c) 2026 The Specie developers
"""Specie block body codec for functional tests: parse, edit, re-serialize and re-root a body.

The layout follows SerializeBlockBody (node/src/tx/transaction.cpp):

  n_cb(u8) ‖ n_cb × (amount u64 ‖ owner 48)
  n_matured(u32) ‖ n_matured × slot u32
  n_tx(u32) ‖ n_tx × (len u32 ‖ tx bytes)
  [n_rel(u32) ‖ n_rel × release(156) ‖ n_wit(u32) ‖ n_wit × witness]     only with releases

  release = chain_id 48 ‖ gross u64 ‖ dest 48 ‖ nf 48 ‖ index u32
  witness = b_cnt u32 ‖ proof_len u32 ‖ proof ‖ vk_len u32 ‖ vk ‖ 5 × 48 parameter words

The parser keeps every section as raw bytes, so a test can change one thing (add a release record,
split a batch witness, append a transaction) and write the body back without touching the rest.
payload_root recomputes header.payloadRoot the way ComputePayloadRoot does (RFC-6962 over SHA-256):
the coinbase leaf, the matured leaf, each transaction, then each release record followed by the
SHA-256 of the batch witness that covers it. Tests should compare it with the header of an untouched
block first, so a drift in this file shows up as a failed control rather than a misleading refusal.
"""
import hashlib
import struct

RELEASE_BYTES = 156
PARAM_WORDS_BYTES = 5 * 48


class Body:
    """A parsed block body. Sections stay raw bytes; witnesses are whole wire witnesses."""

    def __init__(self, coinbase, matured, txs, releases, witnesses):
        self.coinbase = coinbase
        self.matured = matured
        self.txs = txs
        self.releases = releases
        self.witnesses = witnesses


class _Reader:
    def __init__(self, b):
        self.b = b
        self.o = 0

    def take(self, n):
        if self.o + n > len(self.b):
            raise ValueError(f"body truncated: need {n} bytes at offset {self.o} of {len(self.b)}")
        out = self.b[self.o:self.o + n]
        self.o += n
        return out

    def u32(self):
        return struct.unpack("<I", self.take(4))[0]


def parse_body(b):
    """Parse a block body into a Body. Raises ValueError on anything it cannot read exactly."""
    r = _Reader(bytes(b))
    n_cb = r.take(1)[0]
    coinbase = bytes([n_cb]) + r.take(n_cb * (8 + 48))
    n_m = r.u32()
    matured = struct.pack("<I", n_m) + r.take(4 * n_m)
    txs = [r.take(r.u32()) for _ in range(r.u32())]
    releases, witnesses = [], []
    if r.o < len(r.b):
        releases = [r.take(RELEASE_BYTES) for _ in range(r.u32())]
        for _ in range(r.u32()):
            start = r.o
            r.u32()
            r.take(r.u32())
            r.take(r.u32())
            r.take(PARAM_WORDS_BYTES)
            witnesses.append(r.b[start:r.o])
    if r.o != len(r.b):
        raise ValueError(f"{len(r.b) - r.o} trailing bytes after the body")
    return Body(coinbase, matured, txs, releases, witnesses)


def serialize_body(body):
    """Write a Body back to its wire bytes."""
    out = bytearray(body.coinbase + body.matured)
    out += struct.pack("<I", len(body.txs))
    for t in body.txs:
        out += struct.pack("<I", len(t)) + t
    if body.releases or body.witnesses:
        out += struct.pack("<I", len(body.releases)) + b"".join(body.releases)
        out += struct.pack("<I", len(body.witnesses)) + b"".join(body.witnesses)
    return bytes(out)


def witness_b_cnt(w):
    return struct.unpack_from("<I", w, 0)[0]


def with_b_cnt(w, b_cnt):
    """The same wire witness with a different b_cnt."""
    return struct.pack("<I", b_cnt) + w[4:]


def release_gross(rec):
    return struct.unpack_from("<Q", rec, 48)[0]


def release_nf(rec):
    return rec[48 + 8 + 48:48 + 8 + 48 + 48]


def with_nf(rec, nf):
    """The same release record with another nullifier."""
    assert len(nf) == 48
    o = 48 + 8 + 48
    return rec[:o] + nf + rec[o + 48:]


def _sha(b):
    return hashlib.sha256(b).digest()


def _mth(leaves):
    if not leaves:
        return _sha(b"")
    if len(leaves) == 1:
        return _sha(b"\x00" + leaves[0])
    t = 1
    while t * 2 < len(leaves):
        t *= 2
    return _sha(b"\x01" + _mth(leaves[:t]) + _mth(leaves[t:]))


_EMPTY_WITNESS = struct.pack("<III", 1, 0, 0) + bytes(PARAM_WORDS_BYTES)


def payload_root(body):
    """header.payloadRoot for a Body, as ComputePayloadRoot derives it (32 bytes)."""
    leaves = [body.coinbase, body.matured] + list(body.txs)
    cursor = 0
    for w in body.witnesses:
        wh = _sha(w)
        end = min(len(body.releases), cursor + witness_b_cnt(w))
        for rec in body.releases[cursor:end]:
            leaves.append(rec + wh)
        cursor = end
    for rec in body.releases[cursor:]:
        leaves.append(rec + _sha(_EMPTY_WITNESS))
    return _mth(leaves)
