#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the ban-list RPCs and manual bans.

`setban` add/remove, `listbanned` and `clearbanned` round-trip the Bitcoin shape
(address/ban_created/banned_until/duration). A `setban` of a connected peer's address drops the
peer immediately, and `clearbanned` lets the address connect again. Misbehaviour-driven
discouragement is covered by `p2p_block_relay` and `p2p_tx_relay`.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.util import assert_equal, wait_until


class BanTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]

        assert_equal(node.listbanned(), [])
        node.setban("1.2.3.4", "add")
        node.setban("10.0.0.0/24", "add")
        banned = {b["address"]: b for b in node.listbanned()}
        assert_equal(set(banned), {"1.2.3.4/32", "10.0.0.0/24"})
        entry = banned["1.2.3.4/32"]
        assert entry["banned_until"] > entry["ban_created"]
        assert entry["ban_duration"] > 0
        node.setban("1.2.3.4", "remove")
        assert_equal([b["address"] for b in node.listbanned()], ["10.0.0.0/24"])
        node.clearbanned()
        assert_equal(node.listbanned(), [])

        peer = node.add_p2p_connection(P2PInterface())
        assert_equal(node.getconnectioncount(), 1)
        node.setban("127.0.0.1", "add")
        peer.wait_for_disconnect(timeout=20)
        wait_until(lambda: node.getconnectioncount() == 0, timeout=20)

        node.clearbanned()
        assert_equal(node.listbanned(), [])
        node.add_p2p_connection(P2PInterface())
        assert_equal(node.getconnectioncount(), 1)


if __name__ == "__main__":
    BanTest().main()
