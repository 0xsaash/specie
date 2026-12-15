#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Misbehaving-peer harness for aggregate-proof relay (node/specs/PROOF-HANDLING-SPEC.md).

The relay invariants are mostly about peers that are unhelpful rather than invalid: one that answers
nothing, one that pushes what nobody asked for, one that never announces. A cooperative mininode
cannot imitate these. Each class encodes exactly ONE deviation from a well-behaved peer, so a
failing test shows which behaviour mattered.

  SilentPeer         accepts requests, answers nothing
  NotFoundPeer       answers every pull with NOTFOUND
  UnsolicitedPusher  sends AGGPROOF that was never requested
  InvDropper         ignores every announcement it receives
  SolicitedResponder announces, waits to be asked, then answers

SilentPeer lets the pull timeout be tested: one silent peer must not hold the only acquisition
slot forever.
"""
from test_framework.messages import msg_aggproof
from test_framework.p2p import P2PInterface

MSG_AGGPROOF = 6


class AggproofPeer(P2PInterface):

    """Well-behaved baseline peer that records offers and requests and asks for nothing itself."""
    def __init__(self):
        super().__init__()
        self.aggproofs = []
        self.agg_invs = []
        self.getdata_agg = []
        self.getaggtips = []

    def on_inv(self, message):
        for i in message.inv:
            if i.type == MSG_AGGPROOF:
                self.agg_invs.append(i.hash)

    def on_getdata(self, message):
        for i in message.inv:
            if i.type == MSG_AGGPROOF:
                self.getdata_agg.append(i.hash)

    def on_getaggtip(self, message):
        self.getdata_agg.append(message.hint)
        self.getaggtips.append(message)

    def on_aggproof(self, message):
        self.aggproofs.append(message)

    def push(self, ancestor, agg):
        """Send an AGGPROOF message that nobody asked for."""
        self.send_without_ping(msg_aggproof(ancestor=ancestor, agg=agg))

    def request_agg(self, ancestor):
        """Ask the node for an aggregate with GETAGGTIP, as a real peer would."""
        from test_framework.messages import msg_getaggtip
        self.send_without_ping(msg_getaggtip(hint=ancestor))


class SilentPeer(AggproofPeer):

    """Records requests but never answers them."""
    def announce(self, ancestor):
        from test_framework.messages import CInv, msg_inv
        self.send_without_ping(msg_inv(inv=[CInv(MSG_AGGPROOF, ancestor)]))

    def on_getdata(self, message):
        super().on_getdata(message)
        pass

    def on_getaggtip(self, message):
        super().on_getaggtip(message)
        pass


class NotFoundPeer(AggproofPeer):

    """Answers every aggregate pull with NOTFOUND, the honest reply of a peer retaining nothing."""
    def on_getaggtip(self, message):
        super().on_getaggtip(message)
        from test_framework.messages import CInv, msg_notfound
        self.send_without_ping(msg_notfound(vec=[CInv(MSG_AGGPROOF, message.hint)]))


class UnsolicitedPusher(AggproofPeer):

    """Pushes AGGPROOF messages the node never requested."""
    def push_many(self, ancestor, agg, count):
        for _ in range(count):
            self.push(ancestor, agg)


class InvDropper(AggproofPeer):

    """Ignores announcements, so progress must not depend on them."""
    def on_inv(self, message):
        pass


class SolicitedResponder(AggproofPeer):

    """Announces an aggregate, waits to be asked, then answers with the staged payload."""
    def __init__(self, ancestor=None, agg=b""):
        super().__init__()
        self.reply_ancestor = ancestor
        self.reply_agg = agg
        self.pending_pulls = 0

    def announce(self, ancestor):
        from test_framework.messages import CInv, msg_inv
        self.reply_ancestor = ancestor
        self.send_without_ping(msg_inv(inv=[CInv(MSG_AGGPROOF, ancestor)]))

    def on_getdata(self, message):
        super().on_getdata(message)
        for i in message.inv:
            if i.type == MSG_AGGPROOF:
                self.send_without_ping(msg_aggproof(ancestor=i.hash, agg=self.reply_agg))

    def on_getaggtip(self, message):
        super().on_getaggtip(message)
        if self.reply_ancestor is None:
            self.pending_pulls += 1
            return
        self.send_without_ping(msg_aggproof(ancestor=self.reply_ancestor, agg=self.reply_agg))

    def solicit_and_answer(self, ancestor, agg):
        """Stage agg, then answer the node's pull (or announce and wait for one) so it is solicited."""
        self.reply_ancestor = ancestor
        self.reply_agg = agg

        if self.pending_pulls:
            self.pending_pulls = 0
            self.send_without_ping(msg_aggproof(ancestor=ancestor, agg=agg))
            return

        before = len(self.getdata_agg)
        self.announce(ancestor)
        self.wait_until(lambda: len(self.getdata_agg) > before, timeout=30, check_connected=False)
