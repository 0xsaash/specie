#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_block_announce: the node announces a new tip to peers.
A plain peer receives an `inv` (MSG_BLOCK), requests the block with `getdata`, and is served the
full block. A peer that sent `sendheaders` (BIP130) receives a `headers` message carrying the new
292-byte header instead. Exercises the outbound relay path.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import (CInv, MSG_BLOCK, msg_sendheaders, msg_headers,
                                     msg_getheaders, CBlockLocator)
from test_framework.util import CANONICAL_OWNER, assert_equal


class BlockAnnounceTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 1)

        inv_peer = node.add_p2p_connection(P2PInterface())
        node.generatetoowner(CANONICAL_OWNER, 1)
        tip = node.getbestblockhash()
        tip_int = int(tip, 16)
        inv_peer.wait_for_inv([CInv(MSG_BLOCK, tip_int)])
        inv_peer.wait_for_block(tip_int, timeout=20)
        assert_equal(inv_peer.last_message["block"].block.hash_hex, tip)
        assert_equal(inv_peer.last_message["block"].block.serialize().hex(), node.getblock(tip, 0))

        # The node header-announces a block only if it believes the peer already has the parent,
        # so the peer first syncs the current tip and announces it back.
        hdr_peer = node.add_p2p_connection(P2PInterface())
        hdr_peer.send_and_ping(msg_sendheaders())
        gh = msg_getheaders()
        gh.locator = CBlockLocator()
        gh.locator.vHave = [int(node.getblockhash(0), 16)]
        gh.hashstop = 0
        hdr_peer.send_and_ping(gh)
        hdr_peer.wait_until(lambda: hdr_peer.last_message.get("headers") is not None, timeout=20)
        tip_hdr = hdr_peer.last_message["headers"].headers[-1]
        hdr_peer.send_and_ping(msg_headers([tip_hdr]))
        hdr_peer.last_message.pop("headers", None)

        node.generatetoowner(CANONICAL_OWNER, 1)
        tip2 = node.getbestblockhash()
        hdr_peer.wait_for_header(tip2, timeout=20)
        assert_equal(hdr_peer.last_message["headers"].headers[0].hash_hex, tip2)
        assert "inv" not in hdr_peer.last_message or \
            hdr_peer.last_message["inv"].inv[0].hash != int(tip2, 16)


if __name__ == "__main__":
    BlockAnnounceTest().main()
