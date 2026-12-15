# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Python binding to the node's production signer (XMSS-root scheme, 7192-byte wire signature).

The signature scheme is consensus-critical, so it is not reimplemented here. The binding loads the
node's own C++ signer library (specie_signer_shared) and calls its C ABI: keygen (seed to owner),
sign (seed and message to the on-wire signature), verify, and the hash, commitment and transaction
digest primitives. The shared library path comes from SPECIE_SIGNER_DYLIB or SPECIE_BUILD_DIR.

The scheme is stateful: an owner is an XMSS root over 2^16 one-time WOTS leaves and the wire
carries a leaf index. Each spend must use a fresh leaf, because reusing one breaks the one-time
property and allows theft; the wallet keeps a durable high-water mark for this reason.
"""
import ctypes
import os

_SIG_BYTES = None


def sig_bytes():
    """Returns the on-wire signature length, asked of the signer and cached."""
    global _SIG_BYTES
    if _SIG_BYTES is None:
        n = ctypes.c_size_t(0)
        z = _buf(size=WORD)
        # The ABI's own sizing call: only the output pointer may be NULL, so valid dummy
        # seed and message buffers are passed. Nothing is signed.
        rc = lib().specie_sig_sign(_ptr(z), _ptr(z), None, ctypes.byref(n))
        if rc < 1 or n.value == 0:
            raise RuntimeError(f"specie_sig_sign sizing call failed rc={rc}")
        _SIG_BYTES = int(n.value)
    return _SIG_BYTES
WORD = 48

_LIB = None


def _dylib_path():
    direct = os.environ.get("SPECIE_SIGNER_DYLIB")
    if direct:
        return direct
    ext = "dylib" if os.uname().sysname == "Darwin" else "so"
    repo = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
    bdir = os.environ.get("SPECIE_BUILD_DIR", "build")
    return os.path.join(repo, bdir, f"libspecie_signer_shared.{ext}")


def lib():
    """Loads the signer shared library once and declares its C function signatures."""
    global _LIB
    if _LIB is not None:
        return _LIB
    path = _dylib_path()
    if not os.path.exists(path):
        raise FileNotFoundError(
            f"specie_signer shared lib not found at {path}\n"
            f"build it: cmake --build build --target specie_signer_shared\n"
            f"(or set SPECIE_SIGNER_DYLIB)")
    L = ctypes.CDLL(path)
    u8 = ctypes.POINTER(ctypes.c_uint8)
    c = ctypes
    L.specie_hash_h2.restype = c.c_int32
    L.specie_hash_h2.argtypes = [u8, u8, u8]
    L.specie_commit.restype = c.c_int32
    L.specie_commit.argtypes = [c.c_uint64, u8, u8, u8]
    L.specie_sig_keygen.restype = c.c_int32
    L.specie_sig_keygen.argtypes = [u8, u8]
    L.specie_sig_sign.restype = c.c_int32
    L.specie_sig_sign.argtypes = [u8, u8, u8, c.POINTER(c.c_size_t)]
    L.specie_wots_verify.restype = c.c_int32
    L.specie_wots_verify.argtypes = [u8, u8, u8, c.c_size_t]
    L.specie_tx_digest.restype = c.c_int32
    L.specie_tx_digest.argtypes = [u8, c.c_size_t, c.c_uint32, c.c_uint64, u8]
    _LIB = L
    return _LIB


def _buf(data=None, size=None):
    if data is not None:
        return (ctypes.c_uint8 * len(data)).from_buffer_copy(bytes(data))
    return (ctypes.c_uint8 * size)()


def _ptr(buf):
    return ctypes.cast(buf, ctypes.POINTER(ctypes.c_uint8))


def h2(x, y):
    """Returns the two-to-one hash of two 48-byte words."""
    assert len(x) == WORD and len(y) == WORD
    out = _buf(size=WORD)
    if lib().specie_hash_h2(_ptr(_buf(x)), _ptr(_buf(y)), _ptr(out)) < 1:
        raise RuntimeError("specie_hash_h2 failed")
    return bytes(out)


def commit(amount, owner, salt):
    """Returns the coin commitment for an amount, owner and salt."""
    assert len(owner) == WORD and len(salt) == WORD
    out = _buf(size=WORD)
    rc = lib().specie_commit(amount, _ptr(_buf(owner)), _ptr(_buf(salt)), _ptr(out))
    if rc < 1:
        raise RuntimeError(f"specie_commit rc={rc}")
    return bytes(out)


NET_MAINNET = 1
NET_TESTNET = 2
NET_REGTEST = 3


def tx_digest(tx_bytes, network_id=NET_REGTEST, height=0):
    """Returns the signing digest of a serialized transaction for a network and height."""
    out = _buf(size=WORD)
    if lib().specie_tx_digest(_ptr(_buf(tx_bytes)), len(tx_bytes), network_id, height, _ptr(out)) < 1:
        raise RuntimeError("specie_tx_digest failed")
    return bytes(out)


def keygen(seed):
    """Returns the owner (XMSS root) derived from a 48-byte seed."""
    assert len(seed) == WORD
    owner = _buf(size=WORD)
    if lib().specie_sig_keygen(_ptr(_buf(seed)), _ptr(owner)) < 1:
        raise RuntimeError("specie_sig_keygen failed")
    return bytes(owner)


def sign_seed(seed, msg):
    """Signs a 48-byte message with the key derived from seed; returns the wire signature."""
    assert len(seed) == WORD and len(msg) == WORD
    size = sig_bytes()
    out = _buf(size=size)
    n = ctypes.c_size_t(size)
    rc = lib().specie_sig_sign(_ptr(_buf(seed)), _ptr(_buf(msg)), _ptr(out), ctypes.byref(n))
    if rc < 1:
        raise RuntimeError(f"specie_sig_sign rc={rc}")
    return bytes(out[:n.value])


def verify(owner, msg, sig):
    """Returns True if sig is a valid signature by owner over msg."""
    assert len(owner) == WORD and len(msg) == WORD
    return lib().specie_wots_verify(_ptr(_buf(owner)), _ptr(_buf(msg)), _ptr(_buf(sig)), len(sig)) == 1


class Signer:

    """Holds a seed and its owner and signs messages with it."""
    def __init__(self, seed):
        assert len(seed) == WORD
        self.seed = bytes(seed)
        self.owner = keygen(seed)

    def sign(self, msg):
        return sign_seed(self.seed, msg)

    def close(self):
        pass

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
