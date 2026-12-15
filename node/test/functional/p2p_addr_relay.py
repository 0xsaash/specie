#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_addr_relay: the node ingests peer-gossiped addresses into its address manager.

A peer sends an `addrv2` carrying a routable address. The node files it in addrman (the new-bucket
count of getaddrmaninfo grows) and returns it from getnodeaddresses with the right
ip, port, services and network. This covers the ingestion half of address gossip; the getaddr
response runs on a ~30 s poisson relay timer, too slow to assert on here.
"""
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_addrv2, CAddress, NODE_NETWORK
from test_framework.util import CANONICAL_OWNER, assert_equal, wait_until


class AddrRelayTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 1)

        assert_equal(node.getaddrmaninfo()["all_networks"]["total"], 0)
        assert_equal(node.getnodeaddresses(0), [])

        peer = node.add_p2p_connection(P2PInterface())
        addr = CAddress()
        addr.net = CAddress.NET_IPV4
        addr.ip = "8.8.8.8"
        addr.port = 8333
        addr.nServices = NODE_NETWORK
        addr.time = int(time.time())
        m = msg_addrv2()
        m.addrs = [addr]
        peer.send_and_ping(m)

        wait_until(lambda: node.getaddrmaninfo()["ipv4"]["total"] >= 1, timeout=20)
        info = node.getaddrmaninfo()["ipv4"]
        assert_equal(info["new"], 1)
        assert_equal(info["tried"], 0)

        known = node.getnodeaddresses(0)
        assert_equal(len(known), 1)
        assert_equal(known[0]["address"], "8.8.8.8")
        assert_equal(known[0]["port"], 8333)
        assert_equal(known[0]["network"], "ipv4")
        assert_equal(known[0]["services"], NODE_NETWORK)


if __name__ == "__main__":
    AddrRelayTest().main()
