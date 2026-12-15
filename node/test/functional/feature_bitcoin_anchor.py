#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: Bitcoin-anchor intake (submitanchor) end to end against a real node.

submitanchor derives the anchor block's confirmation depth from the node's own SPV chain, which is
checked for proof of work and retargeting, rooted at -btcanchorcheckpoint and fed with
submitbtcheaders. There is no caller-attested depth, so a fabricated or unlinked header is refused.
The test builds a linked synthetic Bitcoin header chain, starts the node with its checkpoint, feeds
the chain and submits anchors on it. It covers the wire format, the self-confirmation of the
node's own block id, finality-floor advance, the inert outcomes (already-final, conflict,
not-yet-validated, awaiting-specie-depth, not-deep-enough, not-included, no-anchor) with the
Bitcoin-confirmation and Specie-depth boundaries, refusal of a tampered header, the durable
conflict alert and its acknowledgement, persistence across restart, chunked catch-up past 2000
headers, and retarget-boundary bits with and without -btcanchornoretarget. The bad-pow status is
not reachable here: the header must already be on the SPV chain, which checks PoW first.
No bitcoind is needed.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_raises_rpc_error, rpc_port, p2p_port
from test_framework import btc_anchor
from test_framework.messages import hash256

TIP = 20
# The floor rises only once the Specie tip is this far above the anchored height.
SPECIE_DEPTH = 6


def feed_txs(node, checkpoint80, txs, burial=2):
    """Feed one linked header per tx (merkle root = its txid) plus burial headers; return header hex per tx."""
    hdrs, prev, out = [], btc_anchor.block_hash(checkpoint80), []
    for tx in txs:
        hdr = btc_anchor.grind_header(prev, hash256(tx))
        hdrs.append(hdr)
        out.append(hdr.hex())
        prev = btc_anchor.block_hash(hdr)
    for _ in range(burial):
        hdr = btc_anchor.grind_header(prev, b"\x00" * 32)
        hdrs.append(hdr)
        prev = btc_anchor.block_hash(hdr)
    fed = node.submitbtcheaders([h.hex() for h in hdrs])
    assert_equal(fed["accepted"], len(hdrs))
    assert_equal(fed["tip_height"], len(hdrs))
    assert_equal(fed["tip_hash"], prev[::-1].hex())
    return out


def display_txid(tx_hex):
    return hash256(bytes.fromhex(tx_hex))[::-1].hex()


class BitcoinAnchorTest(SpecieTestFramework):
    def setup_nodes(self):
        self._checkpoint = btc_anchor.checkpoint_header()
        self._anchor_args = btc_anchor.anchor_args(self._checkpoint)
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i))
            node.start(self._anchor_args)
            self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        # spec: rule:btcfinality
        node.generatetoowner(CANONICAL_OWNER, TIP)
        assert_equal(node.getblockcount(), TIP)
        assert_equal(node.getfinalityinfo()["finality_floor"], 0)

        assert_raises_rpc_error(-8, "too many headers", node.submitbtcheaders, ["00" * 80] * 2001)

        # spec: def:hdrid
        def id_at_internal(h):
            got = bytes.fromhex(node.getanchor(node.getblockcount() - h)["id"])
            assert_equal(got, bytes.fromhex(node.getblockhash(h))[::-1])
            return got

        anchors = [
            (3,  id_at_internal(3)),
            (4,  b"\x11" * 32),
            (30, b"\x22" * 32),
            (18, id_at_internal(18)),
            (5,  id_at_internal(5)),
            (TIP - SPECIE_DEPTH + 1, id_at_internal(TIP - SPECIE_DEPTH + 1)),
            (TIP - SPECIE_DEPTH, id_at_internal(TIP - SPECIE_DEPTH)),
        ]
        txs = [btc_anchor.anchor_tx(h, r) for h, r in anchors]
        # A tx without the SPCA magic, included in its block.
        no_anchor_tx = btc_anchor.anchor_tx(6, id_at_internal(6)).replace(b"SPCA", b"XPCA")
        hdrs = feed_txs(node, self._checkpoint, txs + [no_anchor_tx])
        subs = [(hdrs[i], txs[i].hex()) for i in range(len(txs))]
        # Anchor block i sits at Bitcoin height i + 1; the tip is len(hdrs) + 2 (two burial headers).
        btc_tip = len(hdrs) + 2

        def depth(idx):
            return btc_tip - (idx + 1) + 1

        def submit(idx, min_confs=1):
            hdr, tx = subs[idx]
            res = node.submitanchor(hdr, tx, [], 0, min_confs)
            assert_equal(res["btc_txid"], display_txid(tx))
            return res

        # One confirmation short of min_confs is refused; exactly min_confs is enough.
        res = submit(0, min_confs=depth(0) + 1)
        assert_equal(res["status"], "not-deep-enough")
        assert_equal(res["advanced"], False)
        assert_equal(node.getfinalityinfo()["finality_floor"], 0)

        res = submit(0, min_confs=depth(0))
        assert_equal(res["status"], "advanced")
        assert_equal(res["advanced"], True)
        assert_equal(res["finality_floor"], 3)
        assert_equal(res["anchor_height"], 3)
        assert_equal(node.getfinalityinfo()["finality_floor"], 3)

        res = submit(0)
        assert_equal(res["status"], "already-final")
        assert_equal(res["advanced"], False)
        assert_equal(node.getfinalityinfo()["finality_floor"], 3)

        # A tx that is not in the header's merkle root, and an included tx without an anchor.
        res = node.submitanchor(subs[0][0], subs[4][1], [], 0, 1)
        assert_equal(res["status"], "not-included")
        assert_equal(res["advanced"], False)
        res = node.submitanchor(hdrs[len(txs)], no_anchor_tx.hex(), [], 0, 1)
        assert_equal(res["status"], "no-anchor")
        assert_equal(res["advanced"], False)
        assert_equal(node.getfinalityinfo()["finality_floor"], 3)

        res = submit(1)
        assert_equal(res["status"], "conflict")
        assert_equal(res["anchor_height"], 4)
        assert_equal(node.getfinalityinfo()["finality_floor"], 3)
        dbg = os.path.join(node.datadir, "regtest", "debug.log")
        if not os.path.exists(dbg):
            dbg = os.path.join(node.datadir, "debug.log")
        with open(dbg, "r", errors="replace") as f:
            assert any("ANCHOR CONFLICT" in line for line in f), "conflict must be logged (ANCHOR CONFLICT)"
        fi = node.getfinalityinfo()
        assert_equal(fi["finality_contested"], True)
        assert_equal(fi["anchor_conflict"]["height"], 4)
        assert_equal(fi["anchor_conflict"]["our_id"], id_at_internal(4).hex())
        assert_equal(fi["anchor_conflict"]["anchored_id"], "11" * 32)
        assert_equal(fi["anchor_conflict"]["btc_txid"], display_txid(subs[1][1]))
        w_conflict = node.getblockchaininfo()["warnings"]
        assert_equal(node.getmininginfo()["warnings"], w_conflict)
        assert_equal(node.getnetworkinfo()["warnings"], w_conflict)
        assert any("ANCHOR CONFLICT" in w for w in w_conflict), \
            "the conflict must surface in warnings across all info RPCs"
        assert "ANCHOR CONFLICT" in node.cli("-getinfo").send_cli(), \
            "the conflict must surface in specie-cli -getinfo"
        assert_equal(node.getfinalityinfo()["finality_floor"], 3)

        res = submit(2)
        assert_equal(res["status"], "not-yet-validated")
        assert_equal(res["anchor_height"], 30)

        # spec: rule:btcfinality
        res = submit(3)
        assert_equal(res["status"], "awaiting-specie-depth")
        assert_equal(res["advanced"], False)
        assert_equal(node.getfinalityinfo()["finality_floor"], 3)

        hdr5, tx5 = subs[4]
        bad = bytearray(bytes.fromhex(hdr5))
        bad[79] ^= 0x80
        assert_raises_rpc_error(-8, "verified Bitcoin header chain",
                                node.submitanchor, bytes(bad).hex(), tx5, [], 0, 1)
        assert_equal(node.getfinalityinfo()["finality_floor"], 3)

        res = submit(4)
        assert_equal(res["status"], "advanced")
        assert_equal(node.getfinalityinfo()["finality_floor"], 5)

        # Specie-depth boundary: tip - H = SPECIE_DEPTH - 1 waits, tip - H = SPECIE_DEPTH advances.
        res = submit(5)
        assert_equal(res["status"], "awaiting-specie-depth")
        assert_equal(node.getfinalityinfo()["finality_floor"], 5)
        res = submit(6)
        assert_equal(res["status"], "advanced")
        assert_equal(res["finality_floor"], TIP - SPECIE_DEPTH)
        floor = TIP - SPECIE_DEPTH
        assert_equal(node.getfinalityinfo()["finality_floor"], floor)

        self.restart_node(0, extra_args=self._anchor_args)
        assert_equal(node.getfinalityinfo()["finality_floor"], floor)

        fi = node.getfinalityinfo()
        assert_equal(fi["finality_contested"], True)
        assert_equal(fi["anchor_conflict"]["height"], 4)
        assert_raises_rpc_error(None, None, node.clearanchoralert, 999)
        assert_equal(node.clearanchoralert(4)["cleared"], True)
        assert_equal(node.getfinalityinfo()["finality_contested"], False)
        assert_equal(node.clearanchoralert()["cleared"], False)
        w_cleared = node.getblockchaininfo()["warnings"]
        assert_equal(node.getmininginfo()["warnings"], w_cleared)
        assert_equal(node.getnetworkinfo()["warnings"], w_cleared)
        assert not any("ANCHOR CONFLICT" in w for w in w_cleared)
        assert "ANCHOR CONFLICT" not in node.cli("-getinfo").send_cli()

        btc_anchor.feed_linked_chunked(node, self._checkpoint, 0, 2001)
        assert_equal(node.getfinalityinfo()["finality_floor"], floor)

        # Retargeting. With a 2-block interval, height 2 is a boundary; every header has the same
        # timestamp, so the expected bits there are harder and an unchanged-bits header is refused.
        # -btcanchornoretarget keeps the bits fixed, so the same header is accepted.
        retarget2 = [a for a in self._anchor_args if not a.startswith("-btcanchorretarget=")]
        retarget2.append("-btcanchorretarget=2")
        h1 = btc_anchor.grind_header(btc_anchor.block_hash(self._checkpoint), b"\x00" * 32)
        h2 = btc_anchor.grind_header(btc_anchor.block_hash(h1), b"\x00" * 32)
        self.restart_node(0, extra_args=retarget2)
        res = node.submitbtcheaders([h1.hex(), h2.hex()])
        assert_equal((res["accepted"], res["tip_height"]), (1, 1))
        assert_equal(res["tip_hash"], btc_anchor.block_hash(h1)[::-1].hex())
        self.restart_node(0, extra_args=retarget2 + ["-btcanchornoretarget"])
        res = node.submitbtcheaders([h1.hex(), h2.hex()])
        assert_equal((res["accepted"], res["tip_height"]), (2, 2))
        assert_equal(res["tip_hash"], btc_anchor.block_hash(h2)[::-1].hex())
        assert_equal(node.getfinalityinfo()["finality_floor"], floor)

        print("  bitcoin-anchor: depth DERIVED from the node's own SPV chain; advance / already-final / "
              "conflict (durable contested-finality alert + ack) / not-yet-validated / awaiting-specie-depth / "
              "not-deep-enough / not-included / no-anchor / retarget bits / not-on-verified-chain-refusal / restart-persistence / >2000-header chunked catch-up all correct")


if __name__ == "__main__":
    BitcoinAnchorTest().main()
