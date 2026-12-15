#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_block_relay: a mininode delivers a full block over P2P and the node connects it.
An honest block built from getblocktemplate and sent as a `block` message extends the chain.
A tampered block (one flipped state-root bit, with valid proof of work) is rejected, the tip stays
put, and the sending peer is penalized and disconnected. This shows the connect-path consensus
gates apply to network-relayed blocks, not only to submitblock. The wire format is the 292-byte
header followed by an opaque CompactSize-prefixed body.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_block
from test_framework.blocktools import cblock_from_template, OFF_STATE_ROOT
from test_framework.util import CANONICAL_OWNER, assert_equal, assert_not_equal


class BlockRelayTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.extra_args = [["-debug=net"]]

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 2)
        start = node.getblockcount()
        peer = node.add_p2p_connection(P2PInterface())

        gbt = node.getblocktemplate(CANONICAL_OWNER)
        blk = cblock_from_template(gbt)
        peer.send_and_ping(msg_block(blk))
        peer.wait_until(lambda: node.getblockcount() == start + 1, timeout=20)
        assert_equal(node.getbestblockhash(), blk.hash_hex)

        gbt = node.getblocktemplate(CANONICAL_OWNER)
        bad = cblock_from_template(gbt)
        bad.stateRoot ^= 1
        # Valid proof of work over the tampered header, so the node rejects it at the
        # state-root gate rather than as a proof-of-work mismatch.
        bad.grind_pow()
        assert_not_equal(bad.hash_hex, blk.hash_hex)
        with node.assert_debug_log(["rejected/parked by CommitResult::STATE_MISMATCH",
                                    "InvalidBlockFound: block %s" % bad.hash_hex[:16],
                                    "Misbehaving: peer=0"]):
            peer.send_without_ping(msg_block(bad))
            peer.wait_for_disconnect(timeout=20)
        assert_equal(node.getblockcount(), start + 1)
        tips = {t["hash"]: t["status"] for t in node.getchaintips()}
        assert_equal(tips.get(bad.hash_hex), "invalid")

        peer2 = node.add_p2p_connection(P2PInterface())
        gbt = node.getblocktemplate(CANONICAL_OWNER)
        good2 = cblock_from_template(gbt)
        peer2.send_and_ping(msg_block(good2))
        peer2.wait_until(lambda: node.getblockcount() == start + 2, timeout=20)
        assert_equal(node.getbestblockhash(), good2.hash_hex)


if __name__ == "__main__":
    BlockRelayTest().main()
