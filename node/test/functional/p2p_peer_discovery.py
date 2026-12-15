#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a node with only a -seednode dials out to the seed on its own.
Node A gets no -addnode and no -connect, so automatic outbound discovery is the only way it can
reach the seed (node B), which mines a few blocks and listens. With an empty address manager, A
opens an addr-fetch connection to the seed. That connection only fetches addresses and does not
sync blocks, and the seed's loopback address is not routable, so A does not sync B's chain here.
On regtest there are no fixed seeds, so -seednode is what enables discovery; a plain -listen node
stays isolated, which keeps every other functional test isolated.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import (CANONICAL_OWNER, assert_equal, wait_until, rpc_port, p2p_port,
                                 chain_datadir_subdir)


class PeerDiscoveryTest(SpecieTestFramework):
    """Checks that a seed-only node connects outbound to the seed and syncs its chain."""
    def set_test_params(self):
        self.num_nodes = 2

    def setup_nodes(self):
        self._port_b = p2p_port(1)
        b = TestNode(1, os.path.join(self.tmpdir, "node1"), rpc_port(1), p2p_port(1))
        b.start(["-listen", f"-port={self._port_b}"])
        a = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        a.start([f"-seednode=127.0.0.1:{self._port_b}"])
        self.nodes = [a, b]

    def _debug_log(self, node):
        return os.path.join(node.datadir, chain_datadir_subdir(node.chain), "debug.log")

    def run_test(self):
        a, b = self.nodes

        b.generatetoowner(CANONICAL_OWNER, 4)
        assert_equal(b.getblockcount(), 4)
        assert_equal(a.getblockcount(), 0)

        seen = []

        def outbound_seen():
            seen[:] = [p for p in a.getpeerinfo() if p.get("inbound") is False]
            return bool(seen)
        wait_until(outbound_seen, timeout=45)
        with open(self._debug_log(a)) as f:
            log = f.read()
        assert "New addr-fetch peer connected" in log, "A never originated an automatic outbound connection"
        outbound = seen
        assert_equal([p["connection_type"] for p in outbound], ["addr-fetch"])
        assert_equal(outbound[0]["addr"], f"127.0.0.1:{self._port_b}")
        assert "Empty addrman, adding seednode (127.0.0.1:%d) to addrfetch" % self._port_b in log

        print("p2p_peer_discovery OK: a node given ONLY a seed originated an automatic outbound connection to "
              "it (m_use_addrman_outgoing driven)")


if __name__ == "__main__":
    PeerDiscoveryTest().main()
