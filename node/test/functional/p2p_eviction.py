#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_eviction: the node bounds inbound connections under a flood.
Opens more inbound peers than the node's inbound slot budget. The node evicts existing peers
instead of accepting all of them, so the connection count plateaus below the number opened while
the node stays responsive. Eviction scoring is covered by the C++ unit tests; this is the
end-to-end bound.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.util import assert_equal, assert_greater_than, wait_until

OPEN = 64
# 64 automatic connections minus 8 full-relay, 2 block-relay-only and 1 feeler outbound slots.
MAX_INBOUND = 64 - 8 - 2 - 1


class EvictionTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner("01" + "0" * 94, 1)

        for _ in range(OPEN):
            node.add_p2p_connection(P2PInterface(), wait_for_verack=False)

        wait_until(lambda: node.getconnectioncount() < OPEN, timeout=20)
        count = node.getconnectioncount()
        assert_greater_than(OPEN, count)
        assert_greater_than(count, 40)
        # The plateau is the inbound slot budget exactly: each extra inbound evicts one peer.
        wait_until(lambda: node.getconnectioncount() == MAX_INBOUND, timeout=20)
        time.sleep(1)
        assert_equal(node.getconnectioncount(), MAX_INBOUND)
        assert_equal(len(node.getpeerinfo()), MAX_INBOUND)

        assert_equal(node.getblockcount(), 1)
        assert_greater_than(len(node.getpeerinfo()), 40)


if __name__ == "__main__":
    EvictionTest().main()
