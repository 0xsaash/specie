#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: every header base fee follows from its parent's bytes under the proof's targets.

The node derives b(h+1) from the parent header's base fee and the parent body's occupancy B and L
(rule:basefee). The block proof derives the same value from the same body with fixed targets
TARGET_PAYLOAD = MAX_PAYLOAD/2 and TARGET_LOAD = TOP_SIG_CLASS/2. This test reads each block as
raw bytes (getblock verbosity 0), recomputes B, L and the next fee with
test_framework/spec_fee_model.py, which is written from the specification and shares no code
with the node or the prover, and compares it with the child header and with getblocktemplate.

Parents mined on a live regtest chain, at the base fee each one met:
  - coinbase-only blocks (load 1, below target);
  - one registration with one input and one output: B = 7,692, L = 1, the parent measured at
    height 12 of the real-fold run, at b = 2;
  - one 1-in/2-out spend (the reference size);
  - 63 spends of 1 input and 32 outputs: L = 260, above target, so the fee rises from 2 to 3;
  - 62 such spends: S_fee = 2,047, L = 256 = TARGET_LOAD, so the fee holds at 3 (a parent below
    target would lower it to 2); then empty blocks lower it again.

Control: SPECIE_FEE_PARENT_CONTROL=1 runs the same chain on specied_fee_fixture, whose only
consensus difference is a 2,048-byte payload target. The test then requires the comparison to
fail, and every disagreement to be explained exactly by that target: the node's value equals the
model's with target_payload = 2048. The measured parent must be among them (3 instead of 2).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework import bridge_tx, spec_fee_model as spec, wots
from test_framework.miniwallet import Coin, MiniWallet, sec_fee
from test_framework.test_framework import SpecieTestFramework
from test_framework.util import COINBASE_MATURITY, assert_equal, fee_fixture_binary, repo_root

CONTROL = os.environ.get("SPECIE_FEE_PARENT_CONTROL") == "1"
# Writes the labeled parents for prover/validity/tests/basefee_parent_correspondence.rs.
DUMP = os.environ.get("SPECIE_FEE_PARENT_DUMP")
DUMP_MAX_BODY = 64 * 1024
CONTROL_TARGET_PAYLOAD = 2048
SEED = bytes((0x51 + i) & 0xff for i in range(48))
FANOUT = 32
AT_TARGET_TXS = 62
ABOVE_TARGET_TXS = 63
FEE_SLACK = 200_000
N_EMPTY_AFTER = 6


def _salt(tag, n):
    b = bytearray(48)
    b[0] = tag
    b[1:5] = n.to_bytes(4, "little")
    return bytes(b)


class BaseFeeParentCorrespondence(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        if CONTROL:
            self.binary = fee_fixture_binary()

    def run_test(self):
        # The model is the reference only while it agrees with the fee and occupancy vectors.
        n_kats = spec.check_against_conformance(os.path.join(repo_root(), "conformance"))
        print(f"  spec fee model agrees with {n_kats} conformance vectors")
        signer = wots.Signer(SEED)
        self.wallet = MiniWallet(signer)
        self.owner_hex = signer.owner.hex()
        node = self.nodes[0]
        n_coins = 2 + AT_TARGET_TXS + ABOVE_TARGET_TXS
        node.generatetoowner(self.owner_hex, n_coins + COINBASE_MATURITY + 1)
        self.coins = [self.wallet.coinbase_from_block(node, h) for h in range(1, n_coins + 1)]
        self.marks = {}

        self._mine("registration", [self._register(self.coins[0])])
        self._mine("reference_spend", [self._spend(self.coins[1], 2, 0x20)])
        # Above target first, so the at-target parent meets a fee above F_FEE: there, holding and
        # falling give different children.
        self._mine("load_above_target", [self._spend(c, FANOUT, 0x80 + i % 64, i)
                                         for i, c in enumerate(self.coins[2 + AT_TARGET_TXS:])])
        self._mine("load_at_target", [self._spend(c, FANOUT, 0x40 + i % 64, i)
                                      for i, c in enumerate(self.coins[2:2 + AT_TARGET_TXS])])
        for _ in range(N_EMPTY_AFTER):
            node.generateblock(self.owner_hex, [])

        rows = self._walk(node)
        self._report(rows)
        if CONTROL:
            self._check_control(rows)
        else:
            self._check(rows)
            if DUMP:
                self._dump(rows, DUMP)

    def _dump(self, rows, path):
        import json
        out = []
        labeled = [r for r in rows if r["label"] and r["label"] != "template"]
        empty = next(r for r in rows if r["parent"] > max(self.marks) and r["B"] == 69)
        for r in labeled + [dict(empty, label="coinbase_only")]:
            body = self.bodies[r["parent"]]
            p = spec.parse_body(body, "node")
            producer = spec.node_body_to_producer(body)
            assert spec.body_occupancy(producer) == (r["B"], r["L"])
            out.append({
                "label": r["label"], "parent_fee": r["parent_fee"], "B": r["B"], "L": r["L"], "child_fee": r["node"],
                "n_cb": p["n_cb"], "n_rel": p["n_rel"], "txs": [[t["version"], t["n_in"], t["n_out"]] for t in p["txs"]],
                "producer_body_hex": producer.hex() if len(producer) <= DUMP_MAX_BODY else None,
            })
        with open(path, "w") as f:
            json.dump({"source": "node/test/functional/feature_basefee_parent_correspondence.py "
                                 "(SPECIE_FEE_PARENT_DUMP); regtest, standard specied",
                       "parents": out}, f, indent=1)
            f.write("\n")
        print(f"  wrote {len(out)} parents to {path}")

    def _register(self, coin):
        wire, _, _ = bridge_tx.build_register(self.wallet.signer, coin, 0x51, self.wallet.owner,
                                              _salt(0x11, 0), fee=FEE_SLACK)
        return wire

    def _spend(self, coin, n_out, tag, n=0):
        share = (coin.amount - FEE_SLACK - sec_fee(0, coin.amount)) // n_out
        outs = [Coin(share, self.wallet.owner, _salt(tag, n * FANOUT + j)) for j in range(n_out)]
        wire, _ = self.wallet.build_spend([coin], outs, fee_max=FEE_SLACK + sec_fee(0, coin.amount))
        return wire

    def _mine(self, label, wires):
        node = self.nodes[0]
        txids = [node.sendrawtransaction(w, 0) for w in wires]
        node.generateblock(self.owner_hex, txids)
        h = node.getblockcount()
        _, body = spec.split_raw_block(bytes.fromhex(node.getblock(node.getblockhash(h), 0)))
        assert_equal(len(spec.parse_body(body, "node")["txs"]), len(txids))
        self.marks[h] = label

    def _walk(self, node):
        rows = []
        self.bodies = {}
        tip = node.getblockcount()
        prev_fee, prev_B, prev_L = spec.F_FEE, 0, 0
        for h in range(1, tip + 1):
            header, body = spec.split_raw_block(bytes.fromhex(node.getblock(node.getblockhash(h), 0)))
            fee = spec.header_base_fee(header)
            B, L = spec.body_occupancy(body, "node")
            self.bodies[h] = body
            rows.append(dict(parent=h - 1, parent_fee=prev_fee, B=prev_B, L=prev_L, node=fee,
                             label=self.marks.get(h - 1, "")))
            prev_fee, prev_B, prev_L = fee, B, L
        gbt = node.getblocktemplate(self.owner_hex)["basefee"]
        rows.append(dict(parent=tip, parent_fee=prev_fee, B=prev_B, L=prev_L, node=gbt,
                         label=self.marks.get(tip, "") or "template"))
        for r in rows:
            r["spec"] = spec.base_fee_next(r["parent_fee"], r["B"], r["L"])
            r["control"] = spec.base_fee_next(r["parent_fee"], r["B"], r["L"], target_payload=CONTROL_TARGET_PAYLOAD)
        return rows

    def _report(self, rows):
        for r in rows:
            if r["label"] or r["node"] != r["spec"]:
                print(f"  parent {r['parent']:>4} {r['label']:<18} b={r['parent_fee']:<6} B={r['B']:<8} "
                      f"L={r['L']:<4} node={r['node']:<6} spec={r['spec']:<6} 2048-target={r['control']}")

    def _check(self, rows):
        bad = [r for r in rows if r["node"] != r["spec"]]
        assert not bad, f"{len(bad)} child fees differ from the specification: {bad[:3]}"
        by = {r["label"]: r for r in rows if r["label"]}
        reg = by["registration"]
        assert_equal((reg["parent_fee"], reg["B"], reg["L"], reg["node"]), (2, 7692, 1, 2))
        assert_equal(by["load_at_target"]["L"], spec.TARGET_LOAD)
        assert by["load_at_target"]["parent_fee"] > spec.F_FEE, "at-target parent sits on the floor: hold == fall"
        assert_equal(by["load_at_target"]["node"], by["load_at_target"]["parent_fee"])
        above = by["load_above_target"]
        assert above["L"] > spec.TARGET_LOAD and above["node"] > above["parent_fee"], above
        assert any(r["node"] < r["parent_fee"] for r in rows), "no parent lowered the fee"
        print(f"feature_basefee_parent_correspondence OK: {len(rows)} child fees (incl. the template) "
              f"match the specification over raw parent bytes; below, at and above target exercised")

    def _check_control(self, rows):
        bad = [r for r in rows if r["node"] != r["spec"]]
        assert bad, "the control node's fees matched the proof's targets: the check has no teeth"
        unexplained = [r for r in bad if r["node"] != r["control"]]
        assert not unexplained, f"disagreements not explained by the payload target alone: {unexplained[:3]}"
        reg = next(r for r in rows if r["label"] == "registration")
        assert_equal((reg["node"], reg["spec"]), (3, 2))
        print(f"feature_basefee_parent_correspondence CONTROL OK: {len(bad)} of {len(rows)} child fees differ, "
              f"each exactly as a {CONTROL_TARGET_PAYLOAD}-byte payload target predicts; "
              f"the measured parent gives 3, not 2")


if __name__ == "__main__":
    BaseFeeParentCorrespondence().main()
