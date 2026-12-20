"""Synthetic Bitcoin SPV chain helpers for the anchoring functional tests.

submitanchor derives an anchor's confirmation depth from the node's own Bitcoin chain, which the
node verifies for proof of work and difficulty retargets. A test therefore pins a checkpoint
(-btcanchorcheckpoint) and feeds a linked header chain through submitbtcheaders.
These helpers build that chain with an easy PoW target and no retarget inside the test range, so
continuity reduces to same bits, linked parent hash and valid PoW.
"""
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
from test_framework.messages import hash256, uint256_from_compact

EASY_BITS = 0x2000ffff
RETARGET = 1_000_000
REGTEST_MAGIC = b"SPCR"
_VER = 1
_BASE_TIME = 1_000_000


def anchor_tx(height, id32, magic=REGTEST_MAGIC):
    """Build a minimal non-witness Bitcoin tx carrying the network anchor in an OP_RETURN output."""
    assert len(id32) == 32
    assert len(magic) == 4
    payload = magic + bytes([_VER]) + height.to_bytes(8, "little") + id32
    op_return = bytes([0x6a, len(payload)]) + payload
    return (
        (2).to_bytes(4, "little")
        + b"\x01"
        + b"\x00" * 32
        + (0xffffffff).to_bytes(4, "little")
        + b"\x00"
        + (0xffffffff).to_bytes(4, "little")
        + b"\x01"
        + (0).to_bytes(8, "little")
        + bytes([len(op_return)]) + op_return
        + (0).to_bytes(4, "little")
    )


def grind_header(prev32, merkle32, bits=EASY_BITS, time=_BASE_TIME):
    """Build an 80-byte Bitcoin header linking prev32 with the given merkle root, grinding the nonce."""
    target = uint256_from_compact(bits)
    prefix = (0x20000000).to_bytes(4, "little") + prev32 + merkle32 \
        + int(time).to_bytes(4, "little") + bits.to_bytes(4, "little")
    nonce = 0
    while True:
        header = prefix + nonce.to_bytes(4, "little")
        if int.from_bytes(hash256(header), "little") <= target:
            return header
        nonce += 1


def block_hash(header80):
    """Return the Bitcoin block hash (double SHA-256) in internal byte order."""
    return hash256(header80)


def powlimit_hex(bits=EASY_BITS):
    """Return the powLimit as hex of internal little-endian bytes, as -btcanchorpowlimit expects."""
    return uint256_from_compact(bits).to_bytes(32, "little").hex()


def checkpoint_header():
    """Return a valid easy-target checkpoint header for Bitcoin height 0."""
    return grind_header(b"\x00" * 32, b"\x00" * 32, time=_BASE_TIME)


def anchor_args(checkpoint80, height=0, *, retarget_interval=RETARGET):
    """Return the -btcanchor* startup args that pin the SPV chain to a checkpoint header."""
    return [
        "-btcanchorcheckpoint=" + checkpoint80.hex(),
        "-btcanchorcheckpointheight=" + str(height),
        "-btcanchorpowlimit=" + powlimit_hex(),
        "-btcanchorretarget=" + str(retarget_interval),
    ]


def build_and_feed(node, checkpoint80, anchors, burial=2, magic=REGTEST_MAGIC):
    """Feed a linked chain with one anchor tx per block plus burial blocks; return (header, tx) hex pairs."""
    subs, headers = [], []
    prev = block_hash(checkpoint80)
    t = int.from_bytes(checkpoint80[68:72], "little")
    for h, r in anchors:
        t += 600
        tx = anchor_tx(h, r, magic=magic)
        hdr = grind_header(prev, hash256(tx), time=t)
        headers.append(hdr)
        subs.append((hdr.hex(), tx.hex()))
        prev = block_hash(hdr)
    for _ in range(burial):
        t += 600
        hdr = grind_header(prev, b"\x00" * 32, time=t)
        headers.append(hdr)
        prev = block_hash(hdr)
    fed = node.submitbtcheaders([h.hex() for h in headers])
    assert fed["accepted"] == len(headers), fed
    return subs


def feed_linked_chunked(node, base_header80, base_height, count, chunk=2000):
    """Feed count linked headers in chunks, as anchord catch-up does, and check the tip advances."""
    headers, prev = [], block_hash(base_header80)
    t = int.from_bytes(base_header80[68:72], "little")
    for _ in range(count):
        t += 1
        hdr = grind_header(prev, b"\x00" * 32, time=t)
        headers.append(hdr)
        prev = block_hash(hdr)
    fed, res = 0, None
    while fed < len(headers):
        batch = headers[fed:fed + chunk]
        # submitbtcheaders rejects more than 2000 headers per call, so long gaps must be chunked.
        res = node.submitbtcheaders([h.hex() for h in batch])
        assert res["accepted"] == len(batch), res
        fed += len(batch)
    assert res["tip_height"] == base_height + count, (res, base_height, count)
    return headers[-1]
