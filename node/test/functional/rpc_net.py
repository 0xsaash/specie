#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test of the network-management RPC surface on a single regtest node.
It checks getnetworkinfo, getconnectioncount, getpeerinfo, getnettotals, getaddrmaninfo and
listbanned, attaches a mininode peer to populate the peer fields, and checks that
disconnectnode(nodeid) drops that peer. Disconnecting an unknown peer id is refused with -29.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface, P2P_SUBVERSION
from test_framework.util import assert_equal, assert_greater_than, assert_raises_rpc_error, wait_until


class NetRpcTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]

        ni = node.getnetworkinfo()
        assert_equal(ni["protocolversion"], 70017)
        assert_equal((ni["connections_in"], ni["connections_out"]), (0, 0))
        assert_equal(ni["networkactive"], True)
        assert_equal(ni["connections"], 0)
        assert_equal(node.getconnectioncount(), 0)
        assert_equal(node.getpeerinfo(), [])
        assert_equal(node.listbanned(), [])
        assert_equal(node.getaddrmaninfo()["all_networks"], {"new": 0, "tried": 0, "total": 0})
        assert_raises_rpc_error(-29, "Node not found", node.disconnectnode, "", 12345)

        peer = node.add_p2p_connection(P2PInterface())
        wait_until(lambda: node.getconnectioncount() == 1, timeout=20)
        info = node.getpeerinfo()
        assert_equal(len(info), 1)
        assert_equal(info[0]["inbound"], True)
        assert_equal(info[0]["subver"], P2P_SUBVERSION)
        peer_id = info[0]["id"]
        ni = node.getnetworkinfo()
        assert_equal((ni["connections"], ni["connections_in"], ni["connections_out"]), (1, 1, 0))

        totals = node.getnettotals()
        assert_greater_than(totals["totalbytesrecv"], 0)
        assert_greater_than(totals["totalbytessent"], 0)

        assert_raises_rpc_error(-29, "Node not found", node.disconnectnode, "", peer_id + 1)
        assert_equal(node.getconnectioncount(), 1)
        node.disconnectnode("", peer_id)
        wait_until(lambda: node.getconnectioncount() == 0, timeout=20)
        assert_equal(node.getpeerinfo(), [])


if __name__ == "__main__":
    NetRpcTest().main()
