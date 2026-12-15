#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
"""Functional test: a block of K releases in M batches, and the bodies one past either limit.

A block may carry at most MAX_BRIDGE_PROOFS (K = 32) bridge operations and at most
MAX_RELEASE_BATCHES (M = 4) batch witnesses. On two connected regtest nodes:

  1. node0 mines a block of 32 releases in four batches of 8 (submitreleaseblock with extra
     releases and batch sizes). node1 receives it over P2P and connects it; on both nodes every
     nullifier is spent, the reserve is debited by the total gross, and the block reveals 32 op-4
     membership leaves. The body read back has 32 records and witnesses of 8, 8, 8 and 8.
  2. The assembler refuses 33 releases and a split into 5 batches.
  3. With the K block invalidated, two edits of its body are re-rooted and re-ground on the same
     parent: the last batch split into two (5 witnesses), and a lock transaction added (33 bridge
     ops). Each is refused by submitblock on node0 and over P2P on node1, and neither tip moves. Over
     P2P the header arrives first, so it is indexed when the body is refused. A body that fails to
     parse leaves its header unmarked, which shows the 5-witness body was refused by the parser. The
     33-op header is left invalid; that block's state and bridge roots no longer match its body
     either, so this test does not show which check refused it. The ceiling alone is isolated by
     the block_shape_matrix and gbt_submit_realpow unit tests, whose 33rd op is fully valid.
  4. Reconsidering the K block restores it on both nodes.

Releases are not proof-checked at connect on regtest without a release verifier, so the batch
witnesses carry placeholder proofs; what is under test is the block shape, not the proofs.
test_framework/block_body.py recomputes payloadRoot; it is first checked against the header of the
untouched K block.
"""
import os
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework import block_body, bridge_tx, wots
from test_framework.messages import CBlock, CBlockHeader, from_hex, msg_block, msg_headers
from test_framework.miniwallet import Coin
from test_framework.p2p import P2PInterface
from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal, assert_raises_rpc_error, wait_until

K = 32
M = 4
SEED = bytes([0xC7] * 48)
OWNER = wots.keygen(SEED)
OWNER_HEX = OWNER.hex()
GROSS = 100_000
RESERVE = 5_000_000
# Sum of GROSS + i over i < 32.
TOTAL_GROSS = 3_200_496
# Release fee at 8 bps (twice the era-0 security rate) on 100,000..100,031.
RELEASE_FEE = 80
EMISSION = 50_000_000


class SeedSigner:
    owner = OWNER

    def sign(self, dig):
        return wots.sign_seed(SEED, dig)


def _word(limbs):
    assert len(limbs) == 12
    return b"".join(struct.pack("<I", x) for x in limbs)


def _salt(n):
    b = bytearray(48)
    struct.pack_into("<Q", b, 0, n)
    return bytes(b)


def _coin(node, height):
    cb = node.getblock(node.getblockhash(height), 2)["coinbase"][0]
    return Coin(cb["amount"], OWNER, bytes.fromhex(cb["salt"]))


class BridgeK32BlockTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

    def _setup_chain(self, n0):
        param_words = (_word([0x1011] + [0] * 11) + _word([0x2022] + [0] * 11) + _word([0x3033] + [0] * 11)
                       + _word([0x4044] + [0] * 11)
                       + _word([bridge_tx.SUPPORTED_ENVELOPE_VERSION, 100] + [0] * 10))
        rp = bridge_tx.reg_params_from_words(param_words)
        cid = bridge_tx.chain_id(rp)

        n0.generatetoowner(OWNER_HEX, COINBASE_MATURITY + 5)
        sgn = SeedSigner()
        reg_wire, _, reg_cid = bridge_tx.build_register_full(sgn, _coin(n0, 1), rp, OWNER, _salt(0x11))
        assert_equal(reg_cid, cid)
        n0.sendrawtransaction(reg_wire, 0)
        n0.generateblock(OWNER_HEX)
        coin2 = _coin(n0, 2)
        assert coin2.amount > RESERVE + 100_000, f"coinbase {coin2.amount} cannot fund a {RESERVE} reserve"
        lock_wire, _ = bridge_tx.build_lock(sgn, coin2, cid, RESERVE, _salt(0x2001), _salt(0x7001), OWNER, _salt(0x12))
        n0.sendrawtransaction(lock_wire, 0)
        n0.generateblock(OWNER_HEX)
        return cid, param_words, sgn

    def _releases(self, cid, n, tag):
        out = []
        for i in range(n):
            dest = _word([0xD000 + i, tag] + [0] * 10)
            nf = wots.h2(cid, _word([0xAA00 + i, tag] + [0] * 10))
            out.append({"gross": GROSS + i, "dest": dest.hex(), "nf": nf.hex()})
        return out

    def _submit_releases(self, node, cid, param_words, rels, batches):
        first = rels[0]
        return node.submitreleaseblock(OWNER_HEX, cid.hex(), first["gross"], first["dest"], first["nf"], "ab", "cd",
                                       param_words.hex(), 0, rels[1:], batches)

    def _rebuilt(self, block_hex, edit):
        blk = from_hex(CBlock(), block_hex)
        body = block_body.parse_body(blk.m_specie_body)
        edit(body)
        blk.m_specie_body = block_body.serialize_body(body)
        blk.payloadRoot = int.from_bytes(block_body.payload_root(body), "little")
        blk.grind_pow()
        return blk

    def _refused_over_p2p(self, node, blk, tip):
        """Sends the header, then the block; returns the block's getchaintips status afterwards."""
        peer = node.add_p2p_connection(P2PInterface())
        peer.send_and_ping(msg_headers([CBlockHeader(blk)]))
        assert blk.hash_hex in {t["hash"] for t in node.getchaintips()}, "the header must be indexed first"
        peer.send_without_ping(msg_block(blk))
        # The node either drops the peer for the invalid block or answers a ping after processing it.
        try:
            peer.sync_with_ping(timeout=20)
        except Exception:
            peer.wait_for_disconnect(timeout=20)
        assert_equal(node.getbestblockhash(), tip)
        node.disconnect_p2ps()
        return {t["hash"]: t["status"] for t in node.getchaintips()}.get(blk.hash_hex)

    def run_test(self):
        n0, n1 = self.nodes
        self.connect_nodes(1, 0)
        cid, param_words, sgn = self._setup_chain(n0)
        self.sync_blocks()
        parent = n0.getbestblockhash()

        rels = self._releases(cid, K, 1)
        nfs = [r["nf"] for r in rels]
        total = sum(r["gross"] for r in rels)
        assert_equal(total, TOTAL_GROSS)

        # 1. K releases in M batches connect on node0 and relay to node1.
        res = self._submit_releases(n0, cid, param_words, rels, [K // M] * M)
        assert_equal(res["result"], None)
        k_hash = res["hash"]
        self.sync_blocks()
        assert_equal(n1.getbestblockhash(), k_hash)
        for n in (n0, n1):
            e = n.getbridgeeligibility(cid.hex(), nfs)
            assert_equal(e["nullifiers_spent"], [True] * K)
            assert_equal(e["balance"], RESERVE - total)
            assert_equal(e["balance"], 1_799_504)
            leaves = [l for l in n.getbridgemembership(k_hash)["leaves"] if l.get("op_type") == 4]
            assert_equal(len(leaves), K)
            assert_equal({l["nf"] for l in leaves}, set(nfs))
            # Every release: fee to coinbase, net minted to its own destination, from this chain.
            by_nf = {r["nf"]: r for r in rels}
            for l in leaves:
                r = by_nf[l["nf"]]
                assert_equal((l["chain_id"], l["dest_owner"], l["release_fee"], l["net"]),
                             (cid.hex(), r["dest"], RELEASE_FEE, r["gross"] - RELEASE_FEE))
            assert_equal(sorted(l["slot"] for l in leaves), sorted(set(l["slot"] for l in leaves)))
            cb = n.getblock(k_hash, 2)["coinbase"]
            assert_equal(sum(c["amount"] for c in cb), EMISSION + K * RELEASE_FEE)
        k_hex = n1.getblock(k_hash, 0)
        blk = from_hex(CBlock(), k_hex)
        body = block_body.parse_body(blk.m_specie_body)
        assert_equal(len(body.releases), K)
        assert_equal([block_body.witness_b_cnt(w) for w in body.witnesses], [K // M] * M)
        assert_equal(int.from_bytes(block_body.payload_root(body), "little"), blk.payloadRoot)
        print(f"  [K] {K} releases in {M} batches connected on both nodes; reserve {RESERVE} -> {RESERVE - total}")

        # 2. The assembler refuses one release too many and one batch too many.
        more = self._releases(cid, K + 1, 2)
        assert_raises_rpc_error(None, "assembly refused", self._submit_releases, n0, cid, param_words, more, [K, 1])
        five = self._releases(cid, K, 3)
        assert_raises_rpc_error(None, "assembly refused", self._submit_releases, n0, cid, param_words, five,
                                [8, 8, 8, 4, 4])
        assert_equal(n0.getbestblockhash(), k_hash)

        # 3. One past each limit, built from the K block's own body on its parent.
        for n in (n0, n1):
            n.invalidateblock(k_hash)
            assert_equal(n.getbestblockhash(), parent)
            assert_equal(n.getbridgeeligibility(cid.hex(), nfs)["balance"], RESERVE)
            assert_equal(n.getbridgeeligibility(cid.hex(), nfs)["nullifiers_spent"], [False] * K)

        def split_last_batch(b):
            last = b.witnesses.pop()
            half = block_body.witness_b_cnt(last) // 2
            b.witnesses += [block_body.with_b_cnt(last, half), block_body.with_b_cnt(last, half)]

        lock_wire, _ = bridge_tx.build_lock(sgn, _coin(n0, 3), cid, 210_000, _salt(0x2002), _salt(0x7002), OWNER,
                                            _salt(0x13))

        def add_lock(b):
            b.txs.append(bytes.fromhex(lock_wire))

        five_batches = self._rebuilt(k_hex, split_last_batch)
        over_k = self._rebuilt(k_hex, add_lock)
        for name, bad, condemned in (("five batch witnesses", five_batches, False),
                                     ("33 bridge ops", over_k, True)):
            assert bad.hash_hex != k_hash
            assert_equal(n0.submitblock(bad.serialize().hex()), "rejected")
            assert_equal(n0.getbestblockhash(), parent)
            status = self._refused_over_p2p(n1, bad, parent)
            if condemned:
                assert_equal(status, "invalid")
            else:
                assert status != "invalid", f"{name}: a body that fails to parse must not condemn its header"
            print(f"  [refused] {name}: submitblock and P2P refuse it; the header-first copy is left {status}")

        # 4. The K block comes back.
        for n in (n0, n1):
            n.reconsiderblock(k_hash)
        wait_until(lambda: n0.getbestblockhash() == k_hash and n1.getbestblockhash() == k_hash, timeout=30)
        for n in (n0, n1):
            assert_equal(n.getbridgeeligibility(cid.hex(), nfs)["balance"], RESERVE - total)
            assert_equal(n.getbridgeeligibility(cid.hex(), nfs)["nullifiers_spent"], [True] * K)
        print("feature_bridge_k32_block OK: K releases in M batches connect and relay; K+1 ops and M+1 batches "
              "are refused by the assembler, submitblock and P2P")


if __name__ == "__main__":
    BridgeK32BlockTest().main()
