#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_headers_framing: the HEADERS handler rejects malformed message framing.

Each entry on the headers wire is a 292-byte header followed by an empty-body CompactSize 0x00
(a block with no transactions). The handler reads entries field by field, so a wrong per-entry
transaction count or leftover payload bytes would desync the rest of the message. The node requires
every entry's transaction count to be 0 and the payload to be fully consumed; a violation is
malformed framing and the peer is penalised and disconnected.

Checked: a well-formed entry is indexed; a non-zero transaction count, trailing bytes and an
over-long entry are each rejected with the matching misbehaviour reason, not indexed, and the peer
is disconnected; a truncated entry fails to parse and is not indexed, and the peer is kept; a valid
first entry followed by a malformed second one drops the whole batch, so neither header is indexed.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import CBlockHeader, msg_headers, ser_compact_size
from test_framework.util import CANONICAL_OWNER, assert_raises_rpc_error, wait_until


NONZERO_COUNT = "Misbehaving: peer=%(peer)d: headers message carries a non-zero transaction count (malformed framing)"
TRAILING = "Misbehaving: peer=%(peer)d: headers message has trailing bytes (malformed framing)"


class RawHeaders:
    """A `headers` message whose payload is arbitrary raw bytes, for malformed framing."""
    __slots__ = ("payload",)
    msgtype = b"headers"

    def __init__(self, payload):
        self.payload = payload

    def serialize(self):
        return self.payload

    def __repr__(self):
        return "RawHeaders(len=%d)" % len(self.payload)


class HeadersFramingTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.extra_args = [["-debug=net"]]

    def connecting_header(self, extra_nonce, prev_hash=None, prev_time=None):
        node = self.nodes[0]
        tip = node.getblockheader(node.getbestblockhash())
        h = CBlockHeader()
        h.nVersion = 1
        h.hashPrevBlock = int(prev_hash if prev_hash is not None else tip["hash"], 16)
        h.payloadRoot = h.stateRoot = h.ringRoot = h.executionRoot = h.bridgeRoot = 0
        h.nTime = (prev_time if prev_time is not None else int(tip["time"])) + 1
        h.nBits = int(tip["bits"], 16)
        h.nNonce = 0
        h.rulesVersion = 1
        h.extraNonce = extra_nonce
        h.baseFee = 0
        h.grind_pow()
        return h

    def assert_rejected(self, label, payload, hashes, reason, expect_disconnect=True):
        node = self.nodes[0]
        peer = node.add_p2p_connection(P2PInterface())
        peer_id = max(p["id"] for p in node.getpeerinfo())
        expected = [reason % {"peer": peer_id}]
        with node.assert_debug_log(expected):
            peer.send_without_ping(RawHeaders(payload))
            if expect_disconnect:
                peer.wait_for_disconnect(timeout=30)
            else:
                peer.sync_with_ping()
                assert peer.is_connected
        for hh in hashes:
            assert_raises_rpc_error(-5, "Block not found", node.getblockheader, hh)
        if not expect_disconnect and peer.is_connected:
            peer.peer_disconnect()
        print("  [PASS] rejected + not indexed: " + label)

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 1)

        good = self.connecting_header(extra_nonce=1)
        peer = node.add_p2p_connection(P2PInterface())
        peer.send_without_ping(msg_headers([good]))
        wait_until(lambda: self._indexed(good.hash_hex), timeout=30)
        node.getblockheader(good.hash_hex)
        print("  [PASS] accepted + indexed: well-formed 292-byte entry")
        peer.peer_disconnect()

        h2 = self.connecting_header(extra_nonce=2)
        self.assert_rejected("non-zero transaction count",
                             ser_compact_size(1) + h2.serialize() + ser_compact_size(1),
                             [h2.hash_hex], NONZERO_COUNT)

        h3 = self.connecting_header(extra_nonce=3)
        self.assert_rejected("trailing payload bytes",
                             ser_compact_size(1) + h3.serialize() + ser_compact_size(0) + b"\xde\xad\xbe\xef",
                             [h3.hash_hex], TRAILING)

        h4 = self.connecting_header(extra_nonce=4)
        self.assert_rejected("legacy-sized / over-long entry",
                             ser_compact_size(1) + h4.serialize() + (b"\xab" * 32) + ser_compact_size(0),
                             [h4.hash_hex], NONZERO_COUNT)

        h5 = self.connecting_header(extra_nonce=5)
        self.assert_rejected("truncated entry",
                             ser_compact_size(1) + h5.serialize()[:-40],
                             [h5.hash_hex], "ProcessMessages(headers, %d bytes): Exception" % (1 + 292 - 40),
                             expect_disconnect=False)

        a = self.connecting_header(extra_nonce=6)
        b = self.connecting_header(extra_nonce=7, prev_hash=a.hash_hex, prev_time=a.nTime)
        self.assert_rejected("valid-first + malformed-second (neither indexed)",
                             ser_compact_size(2)
                                 + a.serialize() + ser_compact_size(0)
                                 + b.serialize() + ser_compact_size(7),
                             [a.hash_hex, b.hash_hex], NONZERO_COUNT)

    def _indexed(self, h):
        try:
            self.nodes[0].getblockheader(h)
            return True
        except Exception:
            return False


if __name__ == "__main__":
    HeadersFramingTest().main()
