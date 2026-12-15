#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""p2p_invalid_messages: the node handles malformed P2P input gracefully and never crashes.

Adversarial wire bytes are injected through the mininode's raw-byte path:
  - an oversized declared length (> MAX_PROTOCOL_MESSAGE_LENGTH) is dropped at the transport and
    the peer is disconnected (memory-exhaustion guard);
  - a bad checksum and an unknown message type are tolerated: the message is discarded but the
    connection survives (a following ping/pong still round-trips);
  - throughout, the node stays up and still completes a fresh handshake with its tip intact.
"""
import hashlib
import os
import struct
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.p2p import P2PInterface
from test_framework.messages import MAGIC_BYTES
from test_framework.util import CANONICAL_OWNER, assert_equal

MAGIC = MAGIC_BYTES["regtest"]
OVERSIZED_LEN = 33_554_432 + 1000


def _sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def raw_message(command, payload=b"", *, bad_checksum=False, declared_len=None):
    """Build a raw regtest P2P message, optionally with a bad checksum or a forged declared length."""
    cmd = command + b"\x00" * (12 - len(command))
    length = declared_len if declared_len is not None else len(payload)
    checksum = bytes(4) if bad_checksum else _sha256d(payload)[:4]
    return MAGIC + cmd + struct.pack("<I", length) + checksum + payload


class InvalidMessagesTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.extra_args = [["-debug=net"]]

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 1)

        p1 = node.add_p2p_connection(P2PInterface())
        with node.assert_debug_log(["receiving message bytes failed, disconnecting peer=0"]):
            p1.send_raw_message(raw_message(b"ping", b"\x00" * 8, declared_len=OVERSIZED_LEN))
            p1.wait_for_disconnect(timeout=20)

        p2 = node.add_p2p_connection(P2PInterface())
        p2.send_raw_message(raw_message(b"ping", b"\x11" * 8, bad_checksum=True))
        p2.sync_with_ping()
        assert p2.is_connected

        p3 = node.add_p2p_connection(P2PInterface())
        p3.send_raw_message(raw_message(b"notarealcmd"))
        p3.sync_with_ping()
        assert p3.is_connected

        p4 = node.add_p2p_connection(P2PInterface())
        assert p4.last_message.get("version")
        assert_equal(node.getblockcount(), 1)
        assert_equal(len(node.getpeerinfo()), 3)


if __name__ == "__main__":
    InvalidMessagesTest().main()
