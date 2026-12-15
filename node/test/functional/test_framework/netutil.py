# Copyright (c) 2014-present The Bitcoin Core developers
# Distributed under the MIT software license.
"""Socket helper for the functional-test P2P client, trimmed from Bitcoin's test framework.
Provides set_ephemeral_port_range, the only networking utility the P2P test client (p2p.py) uses.
"""
import socket
import sys


def set_ephemeral_port_range(sock):
    """On FreeBSD, make a socket bind ports from the high ephemeral range; no-op elsewhere."""
    if sys.platform.startswith('freebsd'):
        IP_PORTRANGE = 19
        IPV6_PORTRANGE = 14
        IP_PORTRANGE_HIGH = 1
        if sock.family == socket.AF_INET6:
            sock.setsockopt(socket.IPPROTO_IPV6, IPV6_PORTRANGE, IP_PORTRANGE_HIGH)
        else:
            sock.setsockopt(socket.IPPROTO_IP, IP_PORTRANGE, IP_PORTRANGE_HIGH)
