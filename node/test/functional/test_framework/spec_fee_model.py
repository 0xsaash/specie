# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""The base-fee update computed from raw block bytes, written from the specification only.

Nothing here imports node, prover or other test-framework code. The constants are the values the
data-structures specification prints (docs/spec/generated/consts.tex), restated with the
definition they come from:

  - parse_body: the producer body grammar (def:bodygrammar), the transaction wire encoding
    (sec:txwire, sec:bridgewire, sec:bridgeregisterwire) and the release sections (def:relayedextra).
  - occupancy: B(h) of rule:basefee and L of def:capclass.
  - base_fee_next: rule:basefee.

It is the independent expectation for feature_basefee_parent_correspondence.py and is checked
against conformance/fee_model_kats.json and conformance/occupancy_kats.json by
check_against_conformance().
"""
import struct

# rule:basefee and def:capclass.
HEADER_BYTES = 292
OFF_BASE_FEE = 284
F_FEE = 2
BASE_FEE_MAX = 4_294_967_295
BASE_FEE_MAX_CHANGE_DENOM = 8
MAX_PAYLOAD = 33_488_896
TOP_SIG_CLASS = 512
TARGET_PAYLOAD = MAX_PAYLOAD // 2
TARGET_LOAD = TOP_SIG_CLASS // 2
BODY_FRAMING_BYTES = 13
COINBASE_OUT_VBYTES = 56
RELEASE_VBYTES = 152
SEG_PER_SIG = 8

# Wire sizes (sec:txwire, sec:bridgewire, sec:bridgeregisterwire).
WORD = 48
SIG_BYTES = 7_192
TX_PREFIX = 1 + 1 + 1 + 8 + 8
V2_FIELDS = WORD + 8 + 4 + WORD + WORD
V3_FIELDS = 4 * WORD + 4 + 4
INPUT_FIXED = 8 + WORD + WORD + 4 + 4
OUTPUT_BYTES = 8 + WORD + WORD + 4
PLACEMENT_BYTES = 4
RELEASE_RECORD = WORD + 8 + WORD + WORD + 4
BATCH_PARAM_WORDS = 5


class Malformed(ValueError):
    pass


class _Cur:
    def __init__(self, data):
        self.d = data
        self.i = 0

    def take(self, n):
        if self.i + n > len(self.d):
            raise Malformed(f"short buffer at {self.i}: need {n}, have {len(self.d) - self.i}")
        out = self.d[self.i:self.i + n]
        self.i += n
        return out

    def u8(self):
        return self.take(1)[0]

    def u32(self):
        return struct.unpack("<I", self.take(4))[0]

    def u64(self):
        return struct.unpack("<Q", self.take(8))[0]


def _parse_tx(c):
    start = c.i
    version = c.u8()
    n_in = c.u8()
    n_out = c.u8()
    c.take(8 + 8)
    if version == 2:
        c.take(V2_FIELDS)
    elif version == 3:
        c.take(V3_FIELDS)
    elif version != 1:
        raise Malformed(f"tx version {version}")
    for _ in range(n_in):
        c.take(8 + WORD + WORD + 4)
        sig_len = c.u32()
        if sig_len != SIG_BYTES:
            raise Malformed(f"sig_len {sig_len}")
        c.take(sig_len)
    for _ in range(n_out):
        c.take(OUTPUT_BYTES)
    wire = c.i - start
    # def:vsize: the canonical serialized length excluding placement fields.
    vsize = wire - PLACEMENT_BYTES * (n_in + n_out)
    return {"version": version, "n_in": n_in, "n_out": n_out, "vsize": vsize}


def _parse_framed_tx(c):
    n = c.u32()
    start = c.i
    tx = _parse_tx(c)
    if c.i - start != n:
        raise Malformed(f"tx length prefix {n} != parsed {c.i - start}")
    return tx


def parse_body(body, form="producer"):
    """Parse a body; return the counts the fee rule reads.

    form="producer" is def:bodygrammar: a u64 emission first and unprefixed transactions.
    form="node" is the node's stored and relayed body (getblock verbosity 0): no emission field,
    and each transaction preceded by its u32 length. The specification does not define this
    second form; the fee reads only counts and transaction sizes, which both forms carry.
    """
    c = _Cur(body)
    if form == "producer":
        c.u64()
    elif form != "node":
        raise ValueError(form)
    n_cb = c.u8()
    c.take(n_cb * (8 + WORD))
    n_mat = c.u32()
    c.take(n_mat * 4)
    n_tx = c.u32()
    txs = [(_parse_tx if form == "producer" else _parse_framed_tx)(c) for _ in range(n_tx)]
    n_rel = 0
    witness_bytes = 0
    if c.i < len(body):
        n_rel = c.u32()
        c.take(n_rel * RELEASE_RECORD)
        w0 = c.i
        m = c.u32()
        for _ in range(m):
            c.u32()
            c.take(c.u32())
            c.take(c.u32())
            c.take(BATCH_PARAM_WORDS * WORD)
        witness_bytes = c.i - w0
    if c.i != len(body):
        raise Malformed(f"{len(body) - c.i} trailing bytes")
    return {"n_cb": n_cb, "n_mat": n_mat, "txs": txs, "n_rel": n_rel, "witness_bytes": witness_bytes}


def occupancy(n_cb, txs, n_rel):
    """B(h) of rule:basefee and the congestion load L of def:capclass."""
    B = BODY_FRAMING_BYTES + COINBASE_OUT_VBYTES * n_cb + sum(t["vsize"] for t in txs) + RELEASE_VBYTES * n_rel
    n_sig = sum(t["n_in"] for t in txs)
    s_fee = (n_cb + n_sig + sum(t["n_out"] for t in txs)
             + sum(1 for t in txs if t["version"] == 2) + sum(1 for t in txs if t["version"] == 3) + n_rel)
    L = max(n_sig, -(-s_fee // SEG_PER_SIG))
    return B, L


def node_body_to_producer(body):
    """Re-encode a node-form body in the producer form (def:bodygrammar): prepend the coinbase total
    as the emission field and drop each transaction's length prefix."""
    c = _Cur(body)
    n_cb = c.u8()
    outs = [c.take(8 + WORD) for _ in range(n_cb)]
    emission = sum(struct.unpack_from("<Q", o)[0] for o in outs)
    n_mat = c.u32()
    mats = c.take(n_mat * 4)
    n_tx = c.u32()
    txs = []
    for _ in range(n_tx):
        txs.append(c.take(c.u32()))
    tail = body[c.i:]
    return (struct.pack("<QB", emission, n_cb) + b"".join(outs) + struct.pack("<I", n_mat) + mats
            + struct.pack("<I", n_tx) + b"".join(txs) + tail)


def body_occupancy(body, form="producer"):
    p = parse_body(body, form)
    return occupancy(p["n_cb"], p["txs"], p["n_rel"])


def base_fee_next(b, B, L, target_payload=TARGET_PAYLOAD, target_load=TARGET_LOAD):
    """rule:basefee. The targets are parameters only so a control can name a wrong one."""
    if B * target_load >= L * target_payload:
        U, tau = B, target_payload
    else:
        U, tau = L, target_load
    D = BASE_FEE_MAX_CHANGE_DENOM
    if U > tau:
        c = b + max(1, b * (U - tau) // (tau * D))
    elif U < tau:
        c = b - max(1, b * (tau - U) // (tau * D))
    else:
        c = b
    return min(BASE_FEE_MAX, max(F_FEE, c))


def split_raw_block(raw):
    """getblock verbosity 0: header || CompactSize(body length) || body."""
    header = raw[:HEADER_BYTES]
    if len(header) != HEADER_BYTES:
        raise Malformed("short header")
    c = _Cur(raw)
    c.i = HEADER_BYTES
    first = c.u8()
    if first < 0xfd:
        n = first
    elif first == 0xfd:
        n = struct.unpack("<H", c.take(2))[0]
    elif first == 0xfe:
        n = c.u32()
    else:
        n = c.u64()
    body = c.take(n)
    if c.i != len(raw):
        raise Malformed("bytes after the body")
    return header, body


def header_base_fee(header):
    return struct.unpack_from("<Q", header, OFF_BASE_FEE)[0]


def check_against_conformance(conformance_dir):
    """Return the number of vectors checked; raise AssertionError on a disagreement."""
    import json
    import os
    n = 0
    kats = json.load(open(os.path.join(conformance_dir, "fee_model_kats.json")))
    for v in kats["base_fee_next"]:
        got = base_fee_next(int(v["b"]), int(v["payload_len"]), int(v["load"]))
        assert got == int(v["next"]), f"fee_model_kats {v['name']}: model {got} != {v['next']}"
        n += 1
    occ = json.load(open(os.path.join(conformance_dir, "occupancy_kats.json")))
    assert int(occ["body_framing_bytes"]) == BODY_FRAMING_BYTES
    assert int(occ["coinbase_output_vbytes"]) == COINBASE_OUT_VBYTES
    assert int(occ["release_vbytes"]) == RELEASE_VBYTES
    for v in occ["vectors"]:
        txs = []
        for t in filter(None, v["txs"].split(",")):
            ver, i, o = (int(x) for x in t.split(":"))
            extra = V2_FIELDS if ver == 2 else V3_FIELDS if ver == 3 else 0
            vs = TX_PREFIX + extra + (INPUT_FIXED + SIG_BYTES) * i + OUTPUT_BYTES * o - PLACEMENT_BYTES * (i + o)
            txs.append({"version": ver, "n_in": i, "n_out": o, "vsize": vs})
        B, L = occupancy(int(v["coinbase_outputs"]), txs, int(v["releases"]))
        assert (B, L) == (int(v["payload_vbytes"]), int(v["load"])), \
            f"occupancy_kats {v['name']}: model {(B, L)} != {(v['payload_vbytes'], v['load'])}"
        n += 1
    return n


if __name__ == "__main__":
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    print(check_against_conformance(os.path.join(here, "..", "..", "..", "..", "conformance")), "vectors agree")
