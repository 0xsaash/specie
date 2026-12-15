#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license
"""p2p_no_bloom: BIP37 bloom filtering is unsupported, and the node must not offer it.

A Specie block body is opaque, so reading a block leaves CBlock::vtx empty. Bitcoin's MERKLEBLOCK
path would build a partial Merkle tree over zero txs and read vTxid[0] out of bounds. The node must
therefore never advertise NODE_BLOOM, even when -whitelist=bloomfilter@... grants the permission.

With the permission granted, the test asserts:
  1. the node does not advertise NODE_BLOOM in its version message;
  2. a FILTERLOAD is refused (the peer is disconnected) and the node stays up.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_filterload, NODE_BLOOM
from test_framework.util import assert_equal, rpc_port, p2p_port


class NoBloomTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start(["-whitelist=bloomfilter@127.0.0.1", "-debug=net"])
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        peer = node.add_p2p_connection(P2PInterface())

        assert_equal(peer.nServices & NODE_BLOOM, 0)

        with node.assert_debug_log(["filterload received despite not offering bloom services, disconnecting peer=0"]):
            peer.send_without_ping(msg_filterload(data=b"\x00", nHashFuncs=1, nTweak=0, nFlags=0))
            peer.wait_for_disconnect(timeout=20)

        assert_equal(node.getblockcount(), 0)
        print("  no-bloom: NODE_BLOOM not advertised even with bloomfilter granted; FILTERLOAD refused, no crash")


if __name__ == "__main__":
    NoBloomTest().main()
