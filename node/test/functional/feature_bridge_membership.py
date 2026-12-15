#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: verify a bridge-out lock the way a destination chain would.

The header's bridgeRoot is h2(bridgeStateRoot, bridge_op_digest). It lets a foreign chain prove a
bridge-out lock happened using only the Specie header it already verifies. This test runs the
destination's side using only what getbridgemembership returns, recomputing each step in Python
over the same width-24 Poseidon2:

  1. bridge_root == h2(bridge_state_root, bridge_op_digest)
  2. folding the revealed leaves reproduces bridge_op_digest
  3. each leaf == h2([op_type, tx_index, index & 0xffff, index >> 16, 0^8], pair)
  4. the lock's pair is present among the leaves

Step 2 makes the revealed leaves binding. The chain carries a registration, a lock and a block
of two releases, so every op type is revealed. The lock's pair is rebuilt from what the locker
knows (chain_id, amount, token, destination, nonce); the registration's pair is h2(chain_id,
chain_id); a release leaf folds its gross and placement index. This is the membership half only:
it does not verify a release proof or the fold's in-circuit work, which the node inherits through
the aggregate.
"""
import os
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, CANONICAL_OWNER, assert_equal, assert_raises_rpc_error
from test_framework import bridge_tx, wots
from test_framework.miniwallet import Coin

SEED = bytes([0xC9] * 48)
OWNER = wots.keygen(SEED)
DOM_BRIDGE_MINT = 0x424D4E54
A_LOCK = 400_000


class SeedSigner:
    owner = OWNER

    def sign(self, dig):
        return wots.sign_seed(SEED, dig)


def _word(limbs):
    return b"".join(struct.pack("<I", x) for x in limbs + [0] * (12 - len(limbs)))


def _salt(n):
    b = bytearray(48)
    struct.pack_into("<Q", b, 0, n)
    return bytes(b)


def lock_pair(cid, a_lock, mint_selector, dest, nonce):
    """The lock leaf's pair as the locker computes it: h2(LockWord(a_lock), mint_commitment)."""
    mint = h2(h2(h2(_word([DOM_BRIDGE_MINT, mint_selector]), cid), dest), nonce)
    return h2(_word([a_lock & 0xFFFF, (a_lock >> 16) & 0xFFFF]), mint)


def h2(a: bytes, b: bytes) -> bytes:
    return wots.h2(a, b)


def op_word(op_type: int, tx_index: int, index: int, gross: int = 0) -> bytes:
    w = bytearray(48)
    w[0:4] = op_type.to_bytes(4, "little")
    w[4:8] = tx_index.to_bytes(4, "little")
    idx = 0 if op_type in (3, 5) else index
    w[8:12] = (idx & 0xFFFF).to_bytes(4, "little")
    w[12:16] = (idx >> 16).to_bytes(4, "little")
    if op_type == 4:
        w[16:20] = (gross & 0xFFFF).to_bytes(4, "little")
        w[20:24] = ((gross >> 16) & 0xFFFF).to_bytes(4, "little")
    return bytes(w)


def leaf_of(leaf: dict) -> bytes:
    return h2(op_word(leaf["op_type"], leaf["tx_index"], leaf_index(leaf), leaf["gross"]), bytes.fromhex(leaf["pair"]))


def leaf_index(leaf: dict) -> int:
    if "index" not in leaf:
        raise AssertionError("getbridgemembership leaf is missing `index` — stale node/schema; cannot reconstruct")
    return int(leaf["index"])


class BridgeMembershipTest(SpecieTestFramework):
    def _coin(self, node, height):
        cb = node.getblock(node.getblockhash(height), 2)["coinbase"][0]
        return Coin(cb["amount"], OWNER, bytes.fromhex(cb["salt"]))

    def run_test(self):
        node = self.nodes[0]
        owner_hex = OWNER.hex()

        node.generatetoowner(owner_hex, COINBASE_MATURITY + 2)
        sgn = SeedSigner()
        param_words = (_word([0x1011]) + _word([0x2022]) + _word([0x3033]) + _word([0x4044])
                       + _word([bridge_tx.SUPPORTED_ENVELOPE_VERSION, 100]))
        rp = bridge_tx.reg_params_from_words(param_words)
        reg_wire, _, cid = bridge_tx.build_register_full(sgn, self._coin(node, 1), rp, OWNER, _salt(0x11))
        node.sendrawtransaction(reg_wire, 0)
        reg_hash = node.generateblock(owner_hex)["hash"]

        dest, nonce = _salt(0x2001), _salt(0x7001)
        lock_wire, _ = bridge_tx.build_lock(sgn, self._coin(node, 2), cid, A_LOCK, dest, nonce, OWNER, _salt(0x12))
        node.sendrawtransaction(lock_wire, 0)
        lock_hash = node.generateblock(owner_hex)["hash"]

        rels = [{"gross": 100_000 + 70_000 * i, "dest": _word([0xD000 + i, 1]).hex(),
                 "nf": wots.h2(cid, _word([0xAA00 + i, 1])).hex()} for i in range(2)]
        res = node.submitreleaseblock(owner_hex, cid.hex(), rels[0]["gross"], rels[0]["dest"], rels[0]["nf"],
                                      "ab", "cd", param_words.hex(), 0, rels[1:], [2])
        assert_equal(res["result"], None)
        rel_hash = res["hash"]
        node.generatetoowner(CANONICAL_OWNER, 1)
        tip = node.getblockhash(node.getblockcount())

        m = node.getbridgemembership(tip)
        assert_equal(m["height"], node.getblockcount())

        br = bytes.fromhex(m["bridge_root"])
        bsr = bytes.fromhex(m["bridge_state_root"])
        bd = bytes.fromhex(m["bridge_op_digest"])
        assert len(br) == 48 and len(bsr) == 48 and len(bd) == 48, "all three roots are 48-byte Words"

        assert_equal(h2(bsr, bd).hex(), br.hex())

        acc = bytes(48)
        for leaf in m["leaves"]:
            want = leaf_of(leaf)
            assert_equal(want.hex(), leaf["leaf"])
            acc = h2(acc, want)
        assert_equal(acc.hex(), bd.hex()), "folding the revealed leaves must reproduce the committed digest"

        # The tip carries no bridge op: empty digest, and the root binds the state alone.
        assert_equal(m["leaves"], [])
        assert_equal(bd, bytes(48))
        assert_equal(h2(bsr, bytes(48)).hex(), br.hex())

        # Registration: one op-5 leaf whose pair is h2(chain_id, chain_id).
        reg = node.getbridgemembership(reg_hash)["leaves"]
        assert_equal([(l["op_type"], l["index"], l["gross"]) for l in reg], [(5, 0, 0)])
        assert_equal(reg[0]["pair"], h2(cid, cid).hex())

        # Lock: the locker finds its own pair among the leaves; a different amount is not there.
        lk = node.getbridgemembership(lock_hash)["leaves"]
        assert_equal([(l["op_type"], l["index"], l["gross"]) for l in lk], [(3, 0, 0)])
        mine = lock_pair(cid, A_LOCK, 1, dest, nonce).hex()
        assert mine in {l["pair"] for l in lk}, (mine, lk)
        assert lock_pair(cid, A_LOCK + 1, 1, dest, nonce).hex() not in {l["pair"] for l in lk}

        # Releases: two op-4 leaves folding gross and their distinct placement index.
        rl = node.getbridgemembership(rel_hash)["leaves"]
        assert_equal(sorted((l["op_type"], l["gross"], l["nf"], l["dest_owner"]) for l in rl),
                     sorted((4, r["gross"], r["nf"], r["dest"]) for r in rels))
        assert_equal(len({l["index"] for l in rl}), 2)
        for l in rl:
            assert_equal(l["index"], l["slot"])
            assert l["index"] > 0, l

        assert_raises_rpc_error(None, "not found", node.getbridgemembership, "00" * 32)

        checked = 0
        revealed = 0
        for h in range(1, node.getblockcount() + 1):
            mm = node.getbridgemembership(node.getblockhash(h))
            a, b_, d = (bytes.fromhex(mm[k]) for k in ("bridge_root", "bridge_state_root", "bridge_op_digest"))
            assert_equal(h2(b_, d).hex(), a.hex())
            fold = bytes(48)
            for leaf in mm["leaves"]:
                assert_equal(leaf_of(leaf).hex(), leaf["leaf"])
                fold = h2(fold, leaf_of(leaf))
                revealed += 1
            assert_equal(fold.hex(), d.hex())
            checked += 1
        assert_equal(revealed, 4)

        print(f"feature_bridge_membership OK: destination-side verification held for {checked} block(s) — "
              f"bridgeRoot == h2(stateRoot, digest) and the revealed leaves fold back to the digest")


if __name__ == "__main__":
    BridgeMembershipTest().main()
