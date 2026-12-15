#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license
"""p2p_headers_withhold: a peer announces a heavier header chain and withholds the bodies;
the node must not stall.

Headers-first sync accepts a valid-PoW header chain heavier than the tip and requests bodies. If
the announcing peer withholds them, fork choice must not wedge: the node stays on its valid chain
and keeps extending it. The unreachable heavier fork (the best header) must not block progress.

A second real node mines a heavier chain to a different owner; its raw 292-byte headers are read via
RPC and a mininode relays only those headers to the first node, then ignores the getdata.
"""
import os
import sys
from io import BytesIO

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import msg_headers, CBlockHeader
from test_framework.util import assert_equal, assert_not_equal, wait_until

OWNER_A = "01" + "0" * 94
OWNER_B = "02" + "0" * 94

HEADER_HEX_LEN = 292 * 2


class WithholdPeer(P2PInterface):
    """A peer that records getdata requests and never answers them."""
    def __init__(self):
        super().__init__()
        self.getdata_seen = False

    def on_getdata(self, message):
        self.getdata_seen = True


class HeadersWithholdTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2

    def run_test(self):
        n0, n1 = self.nodes[0], self.nodes[1]

        n0.generatetoowner(OWNER_A, 3)
        n1.generatetoowner(OWNER_B, 6)
        tip0 = n0.getbestblockhash()
        assert_equal(n0.getblockcount(), 3)
        assert_not_equal(tip0, n1.getbestblockhash())

        blob = bytes.fromhex(n1.getblockheadersbytes(1, 6)["headers"])
        assert_equal(len(blob), 6 * 292)
        headers = []
        for i in range(6):
            h = CBlockHeader()
            h.deserialize(BytesIO(blob[i * 292:(i + 1) * 292]))
            headers.append(h)

        peer = n0.add_p2p_connection(WithholdPeer())
        peer.send_without_ping(msg_headers(headers))

        wait_until(lambda: peer.getdata_seen, timeout=30)

        assert_equal(n0.getbestblockhash(), tip0)
        assert_equal(n0.getblockcount(), 3)
        n0.generatetoowner(OWNER_A, 1)
        assert_equal(n0.getblockcount(), 4)
        assert_not_equal(n0.getbestblockhash(), tip0)

        tips = n0.getchaintips()
        assert any(t.get("status") in ("headers-only", "valid-headers") and t["height"] == 6 for t in tips), \
            "the withheld heavier chain should be a headers-only tip at height 6, not the active tip"

        print("  headers-withhold: heavier chain announced + bodies withheld; node stayed on its chain, kept mining, no stall")


if __name__ == "__main__":
    HeadersWithholdTest().main()
