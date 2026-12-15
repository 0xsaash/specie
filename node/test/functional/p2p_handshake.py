#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_handshake: a Python mininode completes the version/verack handshake with the node.
Smoke test for the wire layer of the test framework: connect over v1 plaintext, exchange
version/verack, and check both sides (the node's getpeerinfo shows the test peer and subversion; the
mininode received the node's version, protocol 70017 or later). A second peer then connects and
a clean disconnect returns the node to zero peers.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface, P2P_SUBVERSION, P2P_VERSION
from test_framework.util import assert_equal, assert_greater_than_or_equal, wait_until


class P2PHandshakeTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        assert_equal(len(node.getpeerinfo()), 0)

        peer = node.add_p2p_connection(P2PInterface())

        assert peer.last_message.get("version"), "no version received from node"
        node_ver = peer.last_message["version"].nVersion
        assert_greater_than_or_equal(node_ver, 70017)

        wait_until(lambda: len(node.getpeerinfo()) == 1, timeout=20)
        info = node.getpeerinfo()[0]
        assert_equal(info["subver"], P2P_SUBVERSION)
        assert_equal(info["inbound"], True)
        assert_equal(info["version"], P2P_VERSION)

        peer2 = node.add_p2p_connection(P2PInterface())
        wait_until(lambda: len(node.getpeerinfo()) == 2, timeout=20)

        node.disconnect_p2ps()
        wait_until(lambda: len(node.getpeerinfo()) == 0, timeout=20)


if __name__ == "__main__":
    P2PHandshakeTest().main()
