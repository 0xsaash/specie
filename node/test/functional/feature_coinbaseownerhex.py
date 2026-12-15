#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license
"""Functional test: -coinbaseownerhex makes the built-in miner pay a fixed, spendable owner.

By default the dev miner pays synthetic per-height owners that have no key, so the rewards
cannot be spent. -coinbaseownerhex=<96hex> pays one real XMSS-root owner on every block, so
the holder of the seed can spend the coinbases. This funds a wallet or transaction harness
on a non-regtest dev chain.

The test runs the real -mine loop, asserts every coinbase paid the fixed owner, then builds a
signed spend of a matured coinbase and checks that the node accepts it.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework import wots
from test_framework.miniwallet import MiniWallet, Coin
from test_framework.util import assert_equal, wait_until, rpc_port, p2p_port, COINBASE_MATURITY

SEED = bytes((0x41 + i) & 0xff for i in range(48))
NCOINS = 2


class CoinbaseOwnerHexTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1
        self.signer = wots.Signer(SEED)
        self.wallet = MiniWallet(self.signer)

    def setup_nodes(self):
        node = TestNode(0, os.path.join(self.tmpdir, "node0"), rpc_port(0), p2p_port(0))
        node.start([f"-mine={NCOINS + COINBASE_MATURITY}",
                    f"-coinbaseownerhex={self.wallet.owner.hex()}"])
        self.nodes.append(node)

    def run_test(self):
        node = self.nodes[0]
        target = NCOINS + COINBASE_MATURITY
        wait_until(lambda: node.getblockcount() >= target, timeout=90)

        coins = [self.wallet.coinbase_from_block(node, h) for h in range(1, NCOINS + 1)]
        assert all(c.owner == self.wallet.owner for c in coins)
        for h in range(1, target + 1):
            cb = node.getblock(node.getblockhash(h), 2)["coinbase"]
            assert_equal([(x["owner"], x["amount"]) for x in cb], [(self.wallet.owner.hex(), 50_000_000)])

        c = coins[0]
        out = Coin(c.amount // 2, self.wallet.owner, bytes([1]) + bytes(47))
        tx_hex, txid = self.wallet.build_spend([c], [out])
        assert_equal(node.sendrawtransaction(tx_hex, 0), txid.hex())
        assert txid.hex() in node.getrawmempool(), "the spend of a fixed-owner coinbase must accept (spendable)"

        print(f"  coinbaseownerhex: {target} coinbases paid the fixed owner; a matured one was spent + accepted")


if __name__ == "__main__":
    CoinbaseOwnerHexTest().main()
