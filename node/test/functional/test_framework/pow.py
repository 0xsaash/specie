# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Proof-of-work helpers for the functional tests: hash and grind block headers.

The block id is hashPow = Blake3(pow_digest), where pow_digest is a width-24 Poseidon2 fold of the
header's canonical field limbs. The header is 292 bytes and carries no stored id; the id is derived.
Every network, regtest included, verifies real PoW, so tests must grind a valid nonce before
submitblock or P2P relay.
The fold is consensus-critical and is not reimplemented here: the node's own C++ code is loaded
through the C ABI of the specie_pow_shared library (found via SPECIE_POW_DYLIB or SPECIE_BUILD_DIR).
  specie_pow_hash(header292, out32)   returns 0 ok, 1 non-canonical, 2 parse error; out = block id
  specie_pow_digest(header292, out48) same return codes; out = the 48-byte pow_digest
"""
import ctypes
import os
import struct

OFF_BITS = 72
OFF_NONCE = 76
HEADER_BYTES = 292

_LIB = None


def _dylib_path():
    direct = os.environ.get("SPECIE_POW_DYLIB")
    if direct:
        return direct
    ext = "dylib" if os.uname().sysname == "Darwin" else "so"
    repo = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
    bdir = os.environ.get("SPECIE_BUILD_DIR", "build")
    return os.path.join(repo, bdir, f"libspecie_pow_shared.{ext}")


def lib():
    global _LIB
    if _LIB is not None:
        return _LIB
    path = _dylib_path()
    if not os.path.exists(path):
        raise FileNotFoundError(
            f"specie_pow shared lib not found at {path}\n"
            f"build it: cmake --build build --target specie_pow_shared\n"
            f"(or set SPECIE_POW_DYLIB)")
    L = ctypes.CDLL(path)
    u8 = ctypes.POINTER(ctypes.c_uint8)
    L.specie_pow_hash.restype = ctypes.c_int
    L.specie_pow_hash.argtypes = [u8, u8]
    L.specie_pow_digest.restype = ctypes.c_int
    L.specie_pow_digest.argtypes = [u8, u8]
    _LIB = L
    return _LIB


def _u8p(buf):
    return (ctypes.c_uint8 * len(buf)).from_buffer_copy(bytes(buf))


def pow_hash(header292):
    """Return the 32-byte block id of a 292-byte header, or None if it is non-canonical."""
    if len(header292) != HEADER_BYTES:
        raise ValueError(f"header must be {HEADER_BYTES} bytes, got {len(header292)}")
    out = (ctypes.c_uint8 * 32)()
    rc = lib().specie_pow_hash(_u8p(header292), out)
    if rc == 0:
        return bytes(out)
    if rc == 1:
        return None
    raise ValueError(f"specie_pow_hash: parse error (rc={rc})")


def pow_digest(header292):
    """Return the 48-byte Poseidon2 pow_digest of a header, or None if non-canonical."""
    out = (ctypes.c_uint8 * 48)()
    rc = lib().specie_pow_digest(_u8p(header292), out)
    if rc == 0:
        return bytes(out)
    if rc == 1:
        return None
    raise ValueError(f"specie_pow_digest: parse error (rc={rc})")


def _target_from_nbits(nbits):
    exp = nbits >> 24
    mant = nbits & 0x007fffff
    if exp <= 3:
        return mant >> (8 * (3 - exp))
    return mant << (8 * (exp - 3))


def grind_pow(header292, *, max_nonce=1 << 32):
    """Search nNonce until the block id meets the nBits target; return the solved header."""
    h = bytearray(header292)
    nbits = struct.unpack_from("<I", h, OFF_BITS)[0]
    target = _target_from_nbits(nbits)
    L = lib()
    out = (ctypes.c_uint8 * 32)()
    for nonce in range(max_nonce):
        struct.pack_into("<I", h, OFF_NONCE, nonce)
        rc = L.specie_pow_hash(_u8p(h), out)
        if rc != 0:
            raise ValueError(f"header cannot solve PoW (rc={rc}: "
                             f"{'non-canonical Word root' if rc == 1 else 'parse error'})")
        # The 32 hash bytes are compared as a LITTLE-ENDIAN integer, as the node's CheckProofOfWork does.
        hp = bytes(out)
        if int.from_bytes(hp, "little") <= target:
            return bytes(h)
    raise RuntimeError(f"no PoW solution in {max_nonce} nonces (nBits={nbits:#010x})")
