#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_outoforder_invalid_root: an out-of-order block with a bad v9 root never connects.

A block whose parent is known only as a header cannot have its parent-relative v9 roots derived, so
it is parked (body stored, not connected). When the parent body arrives, the admission-time root
check rejects a tampered ringRoot or executionRoot and candidate selection skips the block. The
active chain is not unwound. The connect-time check is covered by feature_submitblock_gates.

Scenario: B mines B1; A mines a valid chain A1-A2-A3 that outworks B1. A1's header is delivered,
then tampered children of A1, then A1's body. A1 alone ties B1, so B1 stays the tip and no tampered
child connects. The valid heavier continuation through A1 then connects and becomes the tip.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CBlock, CBlockHeader, msg_block, msg_headers, from_hex
from test_framework.util import CANONICAL_OWNER, CANONICAL_OWNER2, assert_equal


class OutOfOrderInvalidRootTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2
        self.extra_args = [["-debug=net"]] * 2

    def _capture(self, a, height):
        h = a.getblockhash(height)
        return h, from_hex(CBlock(), a.getblock(h, 0))

    def _tips(self, b):
        return {t["hash"]: t["status"] for t in b.getchaintips()}

    def run_test(self):
        a, b = self.nodes[0], self.nodes[1]
        b1 = b.generatetoowner(CANONICAL_OWNER2, 1)["blocks"][-1]
        a.generatetoowner(CANONICAL_OWNER, 3)
        peer = b.add_p2p_connection(P2PInterface())

        a1h, a1 = self._capture(a, 1)
        a2h, a2 = self._capture(a, 2)
        a3h, a3 = self._capture(a, 3)

        peer.send_and_ping(msg_headers([CBlockHeader(a1)]))
        bad = {}
        for field in ("ringRoot", "executionRoot"):
            blk = from_hex(CBlock(), a.getblock(a2h, 0))
            setattr(blk, field, getattr(blk, field) ^ 1)
            blk.grind_pow()
            assert blk.hash_hex != a2h, f"{field}: tampering must change the block id"
            peer.send_and_ping(msg_block(blk))
            bad[field] = blk.hash_hex
            assert blk.hash_hex in self._tips(b), f"{field}: out-of-order bad child was not stored/parked"
        assert_equal(b.getbestblockhash(), b1)

        peer.send_and_ping(msg_block(a1))
        peer.sync_with_ping()
        assert_equal(b.getbestblockhash(), b1)
        for field, bh in bad.items():
            assert b.getbestblockhash() != bh, f"{field}: bad child must never be the tip"
            assert bh not in {b.getblockhash(h) for h in range(1, b.getblockcount() + 1)}, \
                f"{field}: bad child must not be on the active chain"

        peer.send_and_ping(msg_block(a2))
        peer.send_and_ping(msg_block(a3))
        peer.wait_until(lambda: b.getbestblockhash() == a3h, timeout=20)
        assert_equal(b.getblockcount(), 3)
        assert_equal(b.getblock(a1h, 0)[:8], a.getblock(a1h, 0)[:8])
        on_chain = {b.getblockhash(h) for h in (1, 2, 3)}
        for field, bh in bad.items():
            assert bh not in on_chain, f"{field}: tampered child must never be on-chain"

        print("p2p_outoforder_invalid_root OK: out-of-order ring/exec-root tampers are STORED then "
              "admission-rejected (B1 held across A1's arrival, no unwind, bad children never connect); the "
              "valid parent A1 is not stranded — a strictly-heavier valid continuation through it connects")


if __name__ == "__main__":
    OutOfOrderInvalidRootTest().main()
