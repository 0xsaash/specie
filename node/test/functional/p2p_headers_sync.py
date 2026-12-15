#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_headers_sync: a mininode fetches the node's header chain with getheaders and checks it.

After mining a short chain, the mininode sends `getheaders` from genesis and checks the returned
`headers` against RPC: the count, each header's hash (equal to getblockhash at that height) and the
unbroken previous-block links. This exercises the 292-byte header wire format and headers framing
(each header is 292 bytes plus an empty-body CompactSize 0x00) end to end over P2P. A second
getheaders from the tip must return nothing new.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_getheaders, CBlockLocator
from test_framework.util import CANONICAL_OWNER, assert_equal


class HeadersSyncTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        N = 5
        node.generatetoowner(CANONICAL_OWNER, N)
        assert_equal(node.getblockcount(), N)

        peer = node.add_p2p_connection(P2PInterface())

        gh = msg_getheaders()
        gh.locator = CBlockLocator()
        gh.locator.vHave = [int(node.getblockhash(0), 16)]
        gh.hashstop = 0
        peer.send_and_ping(gh)
        peer.wait_until(lambda: peer.last_message.get("headers") is not None, timeout=20)

        headers = peer.last_message["headers"].headers
        assert_equal(len(headers), N)

        prev = node.getblockhash(0)
        for h in range(1, N + 1):
            hdr = headers[h - 1]
            assert_equal(hdr.hash_hex, node.getblockhash(h))
            assert_equal("%064x" % hdr.hashPrevBlock, prev)
            prev = hdr.hash_hex

        gh2 = msg_getheaders()
        gh2.locator = CBlockLocator()
        gh2.locator.vHave = [int(node.getblockhash(N), 16)]
        gh2.hashstop = 0
        peer.last_message.pop("headers", None)
        peer.send_and_ping(gh2)
        peer.sync_with_ping()
        new = peer.last_message.get("headers")
        assert new is None or len(new.headers) == 0, "tip locator should yield no new headers"


if __name__ == "__main__":
    HeadersSyncTest().main()
