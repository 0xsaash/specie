#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a stored (parent body absent, unvalidated) block is not served on getdata.

Exercises the real serving path (ProcessGetBlockData -> BlockRequestAllowed). A block whose parent's
body has not arrived parks as stored and must not be served; once the parent arrives and the block
validly connects it is served with exactly the bytes the miner produced. A child with a tampered stateRoot is never served, before or after
its parent connects, because it is rejected at the deferred stateRoot check.
Node A builds the chain; node B receives the prefix, then the parent's header, then the child's body
from a mininode. A and B are never linked to each other.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import (
    CBlock, CBlockHeader, CInv, MSG_BLOCK, from_hex, msg_block, msg_getdata, msg_headers,
)
from test_framework.util import CANONICAL_OWNER, assert_equal


def _assert_not_served(peer, block_hash_int, label):
    peer.last_message.pop("block", None)
    peer.send_and_ping(msg_getdata([CInv(MSG_BLOCK, block_hash_int)]))
    served = peer.last_message.get("block")
    assert served is None or served.block.hash_int != block_hash_int, \
        f"{label}: the node SERVED an unvalidated/STORED block over getdata (BlockRequestAllowed was bypassed)"


def _assert_served(peer, block_hash_int, expected_raw, label):
    peer.last_message.pop("block", None)
    peer.send_without_ping(msg_getdata([CInv(MSG_BLOCK, block_hash_int)]))
    peer.wait_for_block(block_hash_int, timeout=20)
    assert_equal(peer.last_message["block"].block.serialize().hex(), expected_raw)
    print(f"  [serve] {label}")


class StoredBlockServingTest(SpecieTestFramework):
    """Checks stored and rejected blocks are never served, and valid connected ones are."""
    def set_test_params(self):
        self.num_nodes = 2
        self.extra_args = [["-debug=net"]] * 2

    def run_test(self):
        a, b = self.nodes[0], self.nodes[1]

        prefix = 3
        a.generatetoowner(CANONICAL_OWNER, prefix)
        p_height = a.getblockcount()
        p_raw = a.getblock(a.getblockhash(p_height), 0)
        a.generatetoowner(CANONICAL_OWNER, 1)
        c_raw = a.getblock(a.getblockhash(p_height + 1), 0)
        c_block = from_hex(CBlock(), c_raw)

        bad = from_hex(CBlock(), c_raw)
        bad.stateRoot ^= 1
        bad.grind_pow()
        assert bad.hash_int != c_block.hash_int, "the tampered child has its own id"

        prefix_blocks = [a.getblock(a.getblockhash(h), 0) for h in range(1, p_height)]
        peer = b.add_p2p_connection(P2PInterface())
        for raw in prefix_blocks:
            peer.send_and_ping(msg_block(from_hex(CBlock(), raw)))
        peer.wait_until(lambda: b.getblockcount() == p_height - 1, timeout=30)
        assert_equal(b.getblockcount(), p_height - 1)

        peer.send_and_ping(msg_headers([CBlockHeader(from_hex(CBlock(), p_raw))]))
        peer.send_and_ping(msg_block(c_block))
        assert_equal(b.getblockcount(), p_height - 1)
        _assert_not_served(peer, c_block.hash_int, "STORED honest child is not served before its parent's body")

        peer.send_and_ping(msg_block(from_hex(CBlock(), p_raw)))
        peer.wait_until(lambda: b.getblockcount() == p_height + 1, timeout=30)
        assert_equal(b.getbestblockhash(), c_block.hash_hex)
        _assert_served(peer, c_block.hash_int, c_raw, "child is served, byte-exact, once it has validly connected")
        _assert_served(peer, int(a.getblockhash(p_height), 16), p_raw, "parent is served byte-exact")

        d = b
        a.generatetoowner(CANONICAL_OWNER, 1)
        p2_height = a.getblockcount()
        p2_raw = a.getblock(a.getblockhash(p2_height), 0)
        a.generatetoowner(CANONICAL_OWNER, 1)
        c2_raw = a.getblock(a.getblockhash(p2_height + 1), 0)
        bad2 = from_hex(CBlock(), c2_raw)
        bad2.stateRoot ^= 1
        bad2.grind_pow()

        gap = [a.getblock(a.getblockhash(h), 0) for h in range(p_height + 2, p2_height)]
        for raw in gap:
            peer.send_and_ping(msg_block(from_hex(CBlock(), raw)))
        peer.wait_until(lambda: b.getblockcount() == p2_height - 1, timeout=30)

        peer.send_and_ping(msg_headers([CBlockHeader(from_hex(CBlock(), p2_raw))]))
        peer.send_and_ping(msg_block(bad2))
        assert_equal(b.getblockcount(), p2_height - 1)
        _assert_not_served(peer, bad2.hash_int, "STORED INVALID child is not served before its parent's body")

        peer.send_and_ping(msg_block(from_hex(CBlock(), p2_raw)))
        peer.wait_until(lambda: b.getblockcount() == p2_height, timeout=30)
        assert b.getbestblockhash() != bad2.hash_hex, "the invalid child must never become the tip"
        _assert_not_served(peer, bad2.hash_int, "an invalid child rejected at connect is never served")
        print("  [ok] STORED bodies (valid or invalid) are refused on getdata; served only after valid connect")


if __name__ == "__main__":
    StoredBlockServingTest().main()
