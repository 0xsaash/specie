# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Specie block and header serialization for functional tests.

Builds a submitblock-ready block (292-byte header followed by body) from a getblocktemplate result.
The header is wider than Bitcoin's 80 bytes and carries state, ring, execution and bridge roots.

Byte order: hashPrevBlock is reversed (block-hash display order); the roots are stored as displayed.
ringRoot and executionRoot come from gbt['ringroot'] / gbt['executionroot'] (zero if absent); the
node binds both at connect, so tampering either is rejected.

Proof of work: the block id is derived from the header and every network checks real PoW, so
serialize_header grinds a valid nonce unless grind=False. Gate tests that tamper a field and expect
rejection use ungrinded or deliberately bad headers.
"""
import struct

from test_framework.pow import grind_pow

OFF_VERSION = 0
OFF_PREV = 4
OFF_PAYLOAD_ROOT = 36
OFF_TIME = 68
OFF_BITS = 72
OFF_NONCE = 76
OFF_STATE_ROOT = 80
OFF_RULES = 128
OFF_EXTRANONCE = 132
OFF_RING_ROOT = 140
OFF_EXEC_ROOT = 188
OFF_BRIDGE_ROOT = 236
OFF_BASE_FEE = 284
HEADER_BYTES = 292


def _h2b(s):
    return bytes.fromhex(s)


def _root(gbt, key):
    v = gbt.get(key)
    return _h2b(v) if v else bytes(48)


def serialize_header(gbt, *, nonce=0, extranonce=0, grind=True):
    """Serialize the 292-byte header from a block template, grinding PoW unless grind is False."""
    h = bytearray(HEADER_BYTES)
    struct.pack_into("<i", h, OFF_VERSION, 1)
    h[OFF_PREV:OFF_PREV + 32] = _h2b(gbt["previousblockhash"])[::-1]
    h[OFF_PAYLOAD_ROOT:OFF_PAYLOAD_ROOT + 32] = _h2b(gbt["payloadroot"])
    struct.pack_into("<I", h, OFF_TIME, gbt["curtime"])
    struct.pack_into("<I", h, OFF_BITS, int(gbt["bits"], 16))
    struct.pack_into("<I", h, OFF_NONCE, nonce)
    h[OFF_STATE_ROOT:OFF_STATE_ROOT + 48] = _h2b(gbt["stateroot"])
    struct.pack_into("<i", h, OFF_RULES, 1)
    struct.pack_into("<Q", h, OFF_EXTRANONCE, extranonce)
    h[OFF_RING_ROOT:OFF_RING_ROOT + 48] = _root(gbt, "ringroot")
    h[OFF_EXEC_ROOT:OFF_EXEC_ROOT + 48] = _root(gbt, "executionroot")
    h[OFF_BRIDGE_ROOT:OFF_BRIDGE_ROOT + 48] = _root(gbt, "bridgeroot")
    struct.pack_into("<Q", h, OFF_BASE_FEE, int(gbt.get("basefee", 0)))
    return grind_pow(bytes(h)) if grind else bytes(h)


def block_from_template(gbt):
    """Return the submitblock hex (header plus body) for a block template."""
    return (serialize_header(gbt) + _h2b(gbt["body"])).hex()


def cblock_from_template(gbt):
    """Build a CBlock object from a block template."""
    from io import BytesIO
    from test_framework.messages import CBlock, CBlockHeader
    hdr = CBlockHeader()
    hdr.deserialize(BytesIO(serialize_header(gbt)))
    blk = CBlock(hdr)
    blk.m_specie_body = _h2b(gbt["body"])
    return blk


def tamper_byte(block_hex, offset):
    """Flip one bit of a block byte and re-grind PoW if the byte lies in the header."""
    b = bytearray.fromhex(block_hex)
    b[offset] ^= 0x01
    if offset < HEADER_BYTES:
        b[:HEADER_BYTES] = grind_pow(bytes(b[:HEADER_BYTES]))
    return b.hex()
