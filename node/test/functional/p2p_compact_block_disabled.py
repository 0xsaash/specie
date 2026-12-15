#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_compact_block_disabled: a getdata(MSG_CMPCT_BLOCK) must not crash the node.
BIP152 compact blocks are disabled because a Specie block has an opaque body with no `vtx` vector,
so building a compact block would underflow and throw. The node never advertises `sendcmpct`, but a
non-compliant peer can still request one. The node must stay up and serve the full block instead.
The test also checks that an unsolicited `getblocktxn` is ignored without a reply or a penalty.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CInv, MSG_CMPCT_BLOCK, msg_getdata
from test_framework.messages import BlockTransactionsRequest, msg_getblocktxn
from test_framework.util import CANONICAL_OWNER, assert_equal


class CompactBlockDisabledTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.extra_args = [["-debug=net"]]

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 1)
        tip = node.getbestblockhash()

        peer = node.add_p2p_connection(P2PInterface())
        peer.send_without_ping(msg_getdata([CInv(MSG_CMPCT_BLOCK, int(tip, 16))]))
        peer.wait_for_block(int(tip, 16), timeout=15)
        assert_equal(peer.last_message["block"].block.serialize().hex(), node.getblock(tip, 0))

        assert "cmpctblock" not in peer.last_message
        assert_equal(node.getblockcount(), 1)
        peer.send_and_ping(msg_getdata([CInv(MSG_CMPCT_BLOCK, int(tip, 16))]))
        assert peer.is_connected

        peer.last_message.pop("blocktxn", None)
        req = BlockTransactionsRequest()
        req.blockhash = int(tip, 16)
        req.indexes = [0]
        gbt = msg_getblocktxn()
        gbt.block_txn_request = req
        # getblocktxn is the discriminating probe: an ungated node would answer with `blocktxn`,
        # while a gated node stays silent.
        peer.send_and_ping(gbt)
        assert "blocktxn" not in peer.last_message, (
            "node answered GETBLOCKTXN while compact blocks are disabled — the inbound BIP152 handlers are "
            "reachable to peers we never advertised the feature to")

        assert peer.is_connected, "an unsolicited BIP152 message must be ignored, not punished"
        assert_equal(node.getblockcount(), 1)


if __name__ == "__main__":
    CompactBlockDisabledTest().main()
