#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: the base-fee congestion regime end to end on a live regtest chain.

The node-only fee fixture uses a 2 KiB payload target so a single signed transaction raises
the next fee and a coinbase-only block lowers it. Standard regtest uses the proof's target.

Checks:
  - Climb: each tx-bearing block strictly raises the next block's base fee (getblocktemplate).
  - Recompute: the floating change coin equals sum(in) - realized fee at that block's base fee
    minus the security fee (checked live with getcoin), and shrinks as the base fee rises.
  - Fall: each empty block strictly lowers the base fee (the step is at least 1) until it
    reaches the F_FEE floor, where it stays.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import realized_fee, COINBASE_MATURITY, assert_equal, fee_fixture_binary

try:
    from test_framework import wots
    from test_framework.miniwallet import MiniWallet, Coin, sec_fee
    _HAVE_PROVER = True
except Exception:
    _HAVE_PROVER = False

F_FEE = 2
FEE_MAX = 100_000
SURPLUS_SUBMIT = 1_000
N_CLIMB = 20
N_EMPTY = 40
DECREASE_PLATEAU = 8
# Base fee before the climb and after each of the N_CLIMB tx-bearing blocks.
CLIMB_FEES = [2, 3, 4, 5, 6, 7, 9, 11, 14, 18, 23, 30, 39, 51, 67, 89, 118, 157, 209, 278, 370]
# Base fee after each of the N_EMPTY empty blocks: about -1/8 per block, at least 1, down to F_FEE.
FALL_FEES = [326, 287, 253, 223, 197, 174, 153, 135, 119, 105, 93, 82, 73, 65, 58, 51, 45, 40, 36, 32,
             29, 26, 23, 21, 19, 17, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]




class BaseFeeCongestionSoak(SpecieTestFramework):
    def set_test_params(self):
        self.binary = fee_fixture_binary()
        self.num_nodes = 1

    def _basefee(self, node, owner_hex):
        return node.getblocktemplate(owner_hex)["basefee"]

    def run_test(self):
        if not _HAVE_PROVER:
            print("feature_basefee_congestion_soak SKIP: XMSS signer dylib (libspecie_signer_shared) not available")
            return
        signer = wots.Signer(bytes((0x33 + i) & 0xff for i in range(48)))
        wallet = MiniWallet(signer)
        try:
            self._run(self.nodes[0], wallet)
        finally:
            signer.close()

    def _run(self, node, wallet):
        owner_hex = wallet.owner.hex()
        node.generatetoowner(owner_hex, N_CLIMB + COINBASE_MATURITY + 1)
        coins = [wallet.coinbase_from_block(node, h) for h in range(1, N_CLIMB + 1)]
        assert_equal(self._basefee(node, owner_hex), F_FEE)

        fees = [F_FEE]
        for i in range(N_CLIMB):
            coin = coins[i]
            salt = bytes([0x90 + (i & 0x3f)]) + bytes(47)
            placeholder = Coin(coin.amount - SURPLUS_SUBMIT, wallet.owner, salt)
            tx_hex, _ = wallet.build_spend([coin], [placeholder], fee_max=FEE_MAX)
            txid = node.sendrawtransaction(tx_hex)
            bf = self._basefee(node, owner_hex)
            node.generateblock(owner_hex, [txid])
            fees.append(self._basefee(node, owner_hex))
            change = wots.commit(coin.amount - realized_fee(bf) - sec_fee(0, coin.amount), wallet.owner, salt).hex()
            assert node.getcoin(change)["live"], \
                f"recomputed change (Σin−realized@baseFee={bf}−sec) not live at climb block {i}"

        assert fees == sorted(fees), f"baseFee not monotonically non-decreasing during the climb: {fees}"
        assert all(b > a for a, b in zip(fees, fees[1:])), f"baseFee did not rise on every tx block: {fees}"
        assert_equal(fees, CLIMB_FEES)
        assert fees[-1] > F_FEE + 5, f"baseFee did not climb meaningfully above the floor: {fees[-1]} (fees={fees})"
        peak = fees[-1]
        assert realized_fee(peak) > realized_fee(F_FEE), "realized fee did not grow with baseFee"

        prev = peak
        fall = []
        for _ in range(N_EMPTY):
            node.generateblock(owner_hex, [])
            bf = self._basefee(node, owner_hex)
            assert bf <= prev, f"baseFee rose on an empty block: {bf} > {prev}"
            assert bf < prev or bf == F_FEE, f"baseFee did not fall on an empty block above the floor: {bf}"
            fall.append(bf)
            prev = bf
        assert_equal(fall, FALL_FEES)
        settled = self._basefee(node, owner_hex)
        assert settled < peak, f"baseFee did not fall from the peak: settled {settled} vs peak {peak}"
        assert settled <= DECREASE_PLATEAU, f"baseFee did not drain to the low plateau: {settled}"
        assert_equal(settled, F_FEE)

        print(f"feature_basefee_congestion_soak OK: baseFee climbed {F_FEE}->{peak} over {N_CLIMB} tx-blocks "
              f"(floating change tracked realized {realized_fee(F_FEE)}->{realized_fee(peak)} each block), "
              f"then drained to {settled} on empty blocks")


if __name__ == "__main__":
    BaseFeeCongestionSoak().main()
