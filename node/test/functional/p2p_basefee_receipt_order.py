#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: header.baseFee is a function of the chain, never of block receipt order.

The required base fee is derived from the parent's stored body, and is computed as if the parent
were empty when only its header is known. If that value were enforced at receipt time, a block's
validity would depend on whether the parent's body had arrived, which would split the network.
The check is deferred until the parent's data is present and re-run at connect.

Case A delivers a child with a forged (empty-parent) baseFee while the parent is header-only,
then releases the parent body; the child must never connect. Case B is the control: the same
delivery order with the true baseFee connects. The two differ only in the last 8 header bytes.
Without B, A could pass for an unrelated rejection.
"""
import copy
import json
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CBlock, CBlockHeader, msg_block, msg_headers, from_hex
from test_framework.util import COINBASE_MATURITY, assert_equal, fee_fixture_binary

HEADER_SIZE = 292
OFF_BASEFEE = 284
FIXTURE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "test_framework", "data", "txrelay_fixture.json")


def _base_fee_next(b, payload_len, load, tau_b=2048, tau_l=512, denom=8, f_fee=2):
    """Python mirror of the consensus BaseFeeNext rule (node-only fee fixture target payload 2048)."""
    if payload_len * tau_l >= load * tau_b:
        used, tau = payload_len, tau_b
    else:
        used, tau = load, tau_l
    if used == tau:
        nxt = b
    elif used > tau:
        nxt = b + max(1, b * (used - tau) // (tau * denom))
    else:
        nxt = max(0, b - b * (tau - used) // (tau * denom))
    return max(nxt, f_fee)


def _read_basefee(raw_hex):
    b = bytes.fromhex(raw_hex)
    return int.from_bytes(b[OFF_BASEFEE:OFF_BASEFEE + 8], "little")


def _with_basefee(block, value):
    """Returns a copy of the block with header.baseFee set and its proof of work re-ground."""
    forged = copy.deepcopy(block)
    forged.baseFee = int(value)
    # baseFee is inside the PoW preimage, so the forgery must be re-mined or it is rejected for bad PoW.
    # The block must stay transaction-free so baseFee is the only defect.
    forged.grind_pow()
    return forged


class BaseFeeReceiptOrderTest(SpecieTestFramework):
    def set_test_params(self):
        self.binary = fee_fixture_binary()
        self.num_nodes = 3
        self.extra_args = [["-debug=net"]] * 3

    def run_test(self):
        a, b, d = self.nodes[0], self.nodes[1], self.nodes[2]
        with open(FIXTURE) as f:
            fx = json.load(f)
        owner = fx["owner"]

        prefix = 2 + COINBASE_MATURITY
        a.generatetoowner(owner, prefix)

        assert_equal(a.sendrawtransaction(fx["spend"]), fx["spend_txid"])
        a.generateblock(owner, [fx["spend_txid"]])
        p_height = a.getblockcount()
        p_hash = a.getblockhash(p_height)
        p_raw = a.getblock(p_hash, 0)
        assert len(bytes.fromhex(p_raw)) - HEADER_SIZE > 2048, \
            "fixture premise: P's payload must exceed the regtest base-fee target, or the two values agree"

        a.generatetoowner(owner, 1)
        c_hash = a.getblockhash(p_height + 1)
        c_raw = a.getblock(c_hash, 0)

        true_bf = _read_basefee(c_raw)
        empty_bf = _base_fee_next(_read_basefee(p_raw), 0, 0)
        assert true_bf != empty_bf, (
            f"fixture premise: the congested-parent baseFee ({true_bf}) must differ from the "
            f"empty/small-parent value ({empty_bf}), or nothing here discriminates")
        c_block = from_hex(CBlock(), c_raw)
        forged = _with_basefee(c_block, empty_bf)
        assert forged.hash_int != c_block.hash_int, "re-grinding gives the forgery its own id"
        print(f"  [setup] P payload > 2048 -> true child baseFee {true_bf}; forged commits {empty_bf}")

        prefix_blocks = [a.getblock(a.getblockhash(h), 0) for h in range(1, p_height)]
        peers = {}
        for node in (b, d):
            pr = node.add_p2p_connection(P2PInterface())
            peers[id(node)] = pr
            for raw in prefix_blocks:
                pr.send_and_ping(msg_block(from_hex(CBlock(), raw)))
            pr.wait_until(lambda n=node: n.getblockcount() == p_height - 1, timeout=30)
        assert_equal(b.getblockcount(), p_height - 1)

        peer = peers[id(b)]
        peer.send_and_ping(msg_headers([CBlockHeader(from_hex(CBlock(), p_raw))]))
        peer.send_and_ping(msg_block(forged))
        assert_equal(b.getblockcount(), p_height - 1)

        peer.send_and_ping(msg_block(from_hex(CBlock(), p_raw)))
        peer.sync_with_ping(timeout=30)

        assert b.getblockcount() <= p_height, (
            f"forged-baseFee block CONNECTED (height {b.getblockcount()} > {p_height}) — baseFee validity is "
            "still receipt-order dependent: the node accepted a block whose committed baseFee it would have "
            "rejected had the parent's body arrived first. That is a permanent chain split.")
        assert_equal(b.getbestblockhash() == forged.hash_hex, False)
        # The parent itself is valid and connects; only the forged child is refused.
        assert_equal(b.getblockcount(), p_height)
        assert_equal(b.getbestblockhash(), p_hash)
        print("  [attack]  forged child rejected even though its parent arrived body-last")

        dpeer = peers[id(d)]
        dpeer.send_and_ping(msg_headers([CBlockHeader(from_hex(CBlock(), p_raw))]))
        dpeer.send_and_ping(msg_block(from_hex(CBlock(), c_raw)))
        dpeer.send_and_ping(msg_block(from_hex(CBlock(), p_raw)))
        dpeer.wait_until(lambda: d.getblockcount() == p_height + 1, timeout=30)
        assert_equal(d.getbestblockhash(), c_hash)
        print("  [control] the SAME out-of-order delivery with the TRUE baseFee connects to height "
              f"{p_height + 1} — so the rejection above is the baseFee rule, not the ordering")

        print("p2p_basefee_receipt_order OK: header.baseFee is enforced against the chain, not against "
              "whichever body happened to arrive first")


if __name__ == "__main__":
    BaseFeeReceiptOrderTest().main()
