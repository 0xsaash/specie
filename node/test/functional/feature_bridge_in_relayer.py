#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Live end-to-end regtest of specie-relayer against a specied node.
Drives the standalone relayer over HTTP JSON-RPC (cookie auth) against
specied -regtest -aggproof=1 -provemock=1 with the in-process FoldReleaseVerifier.
Checks that --network=main with mock params exits non-zero; that a chain is
registered and funded using the relayer's --print-mock-vk-commit; that a spool
of two valid burns plus one fabricated witness drops the bad record, proves
the two valid burns, and admits them with b_cnt=2; that after a node restart
(empty volatile release pool) a --once tick rebroadcasts the same batch_id
from the journal without proving again; that mining settles the batch (pool
empty, reserve debited, both nullifiers spent, two op-4 membership leaves);
and that the next tick reports Idle.
"""
import hashlib
import json
import os
import struct
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework import bridge_tx, wots
from test_framework.miniwallet import Coin
from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import TestNode
from test_framework.util import COINBASE_MATURITY, assert_equal, p2p_port, rpc_port, wait_until

AGG_LAG = 6
MATURITY = COINBASE_MATURITY
SEED = bytes([0xC4] * 48)
OWNER = wots.keygen(SEED)
OWNER_HEX = OWNER.hex()


class SeedSigner:
    owner = OWNER

    def sign(self, dig):
        return wots.sign_seed(SEED, dig)


def _word(limbs):
    assert len(limbs) == 12
    return b"".join(struct.pack("<I", x) for x in limbs)


def _salt(n):
    b = bytearray(48)
    struct.pack_into("<Q", b, 0, n & 0xFFFFFFFFFFFFFFFF)
    return bytes(b)


def _mock_source_witness(chain_id_bytes, anchor_bytes, burn_contract_bytes, burn_id_bytes, gross, dest_bytes):
    h = hashlib.sha256()
    h.update(b"SPECIE_MOCK_BURN_WITNESS_V1")
    h.update(chain_id_bytes)
    h.update(anchor_bytes)
    h.update(burn_contract_bytes)
    h.update(burn_id_bytes)
    h.update(struct.pack("<Q", gross))
    h.update(dest_bytes)
    return h.digest()


def _find_relayer_bin():
    env_bin = os.environ.get("SPECIE_RELAYER_BIN")
    if env_bin and os.path.isfile(env_bin):
        return env_bin
    repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
    for rel in (
        os.path.join("relayer", "target", "release", "specie-relayer"),
        os.path.join("relayer", "target", "debug", "specie-relayer"),
    ):
        cand = os.path.join(repo_root, rel)
        if os.path.isfile(cand):
            return cand
    raise RuntimeError(
        "specie-relayer binary not found; build with `cargo +nightly build --release --manifest-path relayer/Cargo.toml` "
        "or set SPECIE_RELAYER_BIN"
    )


def _run_relayer(relayer_bin, args, expect_ok=True):
    proc = subprocess.run(
        [relayer_bin] + args,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=180,
    )
    if expect_ok and proc.returncode != 0:
        raise AssertionError(
            f"specie-relayer failed (rc={proc.returncode})\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    if not expect_ok and proc.returncode == 0:
        raise AssertionError(
            f"specie-relayer unexpectedly succeeded (rc=0)\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc


class BridgeInRelayerTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def setup_nodes(self):
        dd = os.path.join(self.tmpdir, "node0")
        node = TestNode(0, dd, rpc_port(0), p2p_port(0))
        node.start(["-aggproof=1", "-provemock=1"])
        self.nodes.append(node)

    def run_test(self):
        n0 = self.nodes[0]
        relayer_bin = _find_relayer_bin()
        print(f"  [relayer] using binary {relayer_bin}")

        vk_proc = _run_relayer(relayer_bin, ["--network=regtest", "--prove-fri=0", "--print-mock-vk-commit"])
        vk_commit_hex = vk_proc.stdout.strip()
        assert_equal(len(vk_commit_hex), 96)
        vk_commit = bytes.fromhex(vk_commit_hex)
        print(f"  [vk] prod-FRI mock translator vk_commit={vk_commit_hex[:24]}...")

        burn_contract = _word([0x1011] + [0] * 11)
        anchor = _word([0x2022] + [0] * 11)
        recovery_rule = _word([0x3033] + [0] * 11)
        cfg_word = _word([bridge_tx.SUPPORTED_ENVELOPE_VERSION, 100] + [0] * 10)
        param_words_bytes = burn_contract + anchor + recovery_rule + vk_commit + cfg_word
        rp = bridge_tx.reg_params_from_words(param_words_bytes)
        cid = bridge_tx.chain_id(rp)
        cid_hex = cid.hex()

        mock_params_path = os.path.join(self.tmpdir, "mock_params.json")
        with open(mock_params_path, "w") as f:
            json.dump(
                {
                    "param_words": [
                        burn_contract.hex(),
                        anchor.hex(),
                        recovery_rule.hex(),
                        vk_commit.hex(),
                        cfg_word.hex(),
                    ]
                },
                f,
            )

        bad_main = _run_relayer(
            relayer_bin,
            [
                "--network=main",
                f"--mock-params-json={mock_params_path}",
                "--once",
            ],
            expect_ok=False,
        )
        assert "mainnet" in bad_main.stderr.lower(), bad_main.stderr
        print("  [mainnet-gate] MockChainBackend refused --network=main as required")

        n0.generatetoowner(OWNER_HEX, MATURITY + 5)
        h1_blk = n0.getblock(n0.getblockhash(1), 2)
        cb1 = h1_blk["coinbase"][0]
        coin1 = Coin(cb1["amount"], OWNER, bytes.fromhex(cb1["salt"]))
        h2_blk = n0.getblock(n0.getblockhash(2), 2)
        cb2 = h2_blk["coinbase"][0]
        coin2 = Coin(cb2["amount"], OWNER, bytes.fromhex(cb2["salt"]))
        sgn = SeedSigner()

        reg_wire, _reg_tid, reg_cid = bridge_tx.build_register_full(sgn, coin1, rp, OWNER, _salt(0x11))
        assert_equal(reg_cid, cid)
        n0.sendrawtransaction(reg_wire, 0)
        n0.generateblock(OWNER_HEX)

        lock_amount = 500_000
        lock_wire, _ = bridge_tx.build_lock(
            sgn, coin2, cid, lock_amount, _salt(0x2001), _salt(0x7001), OWNER, _salt(0x12)
        )
        n0.sendrawtransaction(lock_wire, 0)
        n0.generateblock(OWNER_HEX)
        assert n0.getblockcount() > AGG_LAG

        burn_id_1 = _word([0xAA01, 1] + [0] * 10)
        burn_id_2 = _word([0xAA02, 2] + [0] * 10)
        burn_id_bad = _word([0xBAD1, 3] + [0] * 10)
        dest_1 = _word([0xD001, 10] + [0] * 10)
        dest_2 = _word([0xD002, 20] + [0] * 10)
        gross_1 = 100_000
        gross_2 = 150_000

        nf_1 = wots.h2(cid, burn_id_1).hex()
        nf_2 = wots.h2(cid, burn_id_2).hex()

        elig0 = n0.getbridgeeligibility(cid_hex, [nf_1, nf_2])
        assert_equal(elig0["chain"], "regtest")
        assert_equal(elig0["registered"], True)
        assert_equal(elig0["release_height_eligible"], True)
        assert_equal(elig0["vk_commit"], vk_commit_hex)
        assert_equal(elig0["burn_contract"], burn_contract.hex())
        assert_equal(elig0["anchor"], anchor.hex())
        assert_equal(elig0["balance"], lock_amount)
        assert_equal(elig0["nullifiers_spent"], [False, False])
        print(f"  [setup] chain={cid_hex[:20]}... registered & funded (reserve={elig0['balance']})")

        spool_dir = os.path.join(self.tmpdir, "spool")
        os.makedirs(spool_dir, exist_ok=True)
        journal_path = os.path.join(self.tmpdir, "relayer_journal.json")

        wit_1 = _mock_source_witness(cid, anchor, burn_contract, burn_id_1, gross_1, dest_1)
        wit_2 = _mock_source_witness(cid, anchor, burn_contract, burn_id_2, gross_2, dest_2)
        with open(os.path.join(spool_dir, "burns.jsonl"), "w") as f:
            for rec in (
                {
                    "chain_id": cid_hex,
                    "burn_id": burn_id_1.hex(),
                    "gross": gross_1,
                    "dest_owner": dest_1.hex(),
                    "source_proof_witness_hex": wit_1.hex(),
                },
                {
                    "chain_id": cid_hex,
                    "burn_id": burn_id_bad.hex(),
                    "gross": 80_000,
                    "dest_owner": dest_1.hex(),
                    "source_proof_witness_hex": (b"\xde\xad\xbe\xef" * 8).hex(),
                },
                {
                    "chain_id": cid_hex,
                    "burn_id": burn_id_2.hex(),
                    "gross": gross_2,
                    "dest_owner": dest_2.hex(),
                    "source_proof_witness_hex": wit_2.hex(),
                },
            ):
                f.write(json.dumps(rec) + "\n")

        rpc_url = f"http://127.0.0.1:{n0.rpcport}"
        cookie_path = os.path.join(n0.datadir, "regtest", ".cookie")
        relayer_common_args = [
            "--network=regtest",
            "--prove-fri=0",
            f"--rpc-url={rpc_url}",
            f"--rpc-cookie={cookie_path}",
            f"--journal={journal_path}",
            f"--spool-dir={spool_dir}",
            f"--mock-params-json={mock_params_path}",
            "--immediate",
            "--once",
        ]

        p1 = _run_relayer(relayer_bin, relayer_common_args)
        assert "ProvedAndSubmitted" in p1.stderr, p1.stderr
        assert "dropping 1 invalid burn witness" in p1.stderr, p1.stderr
        with open(journal_path) as f:
            cached = json.load(f)["cached_batch"][cid_hex]
        batch_id_1 = cached["batch_id"]
        cached_raw_1 = cached["raw_batch_hex"]

        # The RPC can return busy while its worker continues verifying the submitted batch.
        def wait_for_admission():
            wait_until(lambda: any(b["batch_id"] == batch_id_1 for b in n0.getreleasemempool()["batches"]),
                       timeout=180, check_interval=0.25)

        if "broadcast_ok: true" not in p1.stderr:
            assert "broadcast_ok: false" in p1.stderr and "RPC error -25: busy: VerifyWaitTimeout" in p1.stderr, p1.stderr
            wait_for_admission()

        rm1 = n0.getreleasemempool()
        assert_equal(len(rm1["batches"]), 1)
        assert_equal(rm1["batches"][0]["batch_id"], batch_id_1)
        assert_equal(rm1["batches"][0]["b_cnt"], 2)
        print(f"  [prove+admit] real prod-FRI 2-burn Π_meta admitted! batch_id={batch_id_1[:20]}... ({len(cached_raw_1)//2} B)")

        n0.stop()
        n0.start(["-aggproof=1", "-provemock=1"])
        assert_equal(len(n0.getreleasemempool()["batches"]), 0)

        p2 = _run_relayer(relayer_bin, relayer_common_args)
        assert "ProvedAndSubmitted" not in p2.stderr, p2.stderr
        if "Deferred(" in p2.stderr:
            assert "rebroadcast sendreleasebatch: RPC error -25: busy: VerifyWaitTimeout" in p2.stderr, p2.stderr
            wait_for_admission()
        else:
            assert "CachedBatchHeld" in p2.stderr and "rebroadcasted: true" in p2.stderr, p2.stderr

        rm2 = n0.getreleasemempool()
        assert_equal(len(rm2["batches"]), 1)
        assert_equal(rm2["batches"][0]["batch_id"], batch_id_1)
        with open(journal_path) as f:
            j2 = json.load(f)
        assert_equal(j2["cached_batch"][cid_hex]["raw_batch_hex"], cached_raw_1)
        print(f"  [restart-recovery] volatile pool restored identically with ZERO re-proving!")

        mined = n0.generateblock(OWNER_HEX)
        blk_hash = mined["hash"]

        assert_equal(len(n0.getreleasemempool()["batches"]), 0)
        elig_after = n0.getbridgeeligibility(cid_hex, [nf_1, nf_2])
        assert_equal(elig_after["nullifiers_spent"], [True, True])
        assert_equal(elig_after["balance"], lock_amount - gross_1 - gross_2)

        mem = n0.getbridgemembership(blk_hash)
        op4_leaves = [l for l in mem.get("leaves", []) if l.get("op_type") == 4]
        assert_equal(len(op4_leaves), 2)
        assert_equal({l["nf"] for l in op4_leaves}, {nf_1, nf_2})
        # Era 0 release fee is 8 bps of gross: 80 on 100,000 and 120 on 150,000, paid to the coinbase.
        by_nf = {l["nf"]: l for l in op4_leaves}
        assert_equal((by_nf[nf_1]["dest_owner"], by_nf[nf_1]["release_fee"], by_nf[nf_1]["net"]),
                     (dest_1.hex(), 80, 99_920))
        assert_equal((by_nf[nf_2]["dest_owner"], by_nf[nf_2]["release_fee"], by_nf[nf_2]["net"]),
                     (dest_2.hex(), 120, 149_880))
        assert_equal(elig_after["balance"], 250_000)
        cb = n0.getblock(blk_hash, 2)["coinbase"]
        assert_equal(sum(c["amount"] for c in cb), 50_000_000 + 80 + 120)
        print(f"  [settled] block {blk_hash[:16]}... settled 2 op-4 releases; reserve={elig_after['balance']}")

        p3 = _run_relayer(relayer_bin, relayer_common_args)
        assert "Idle" in p3.stderr, p3.stderr
        print("feature_bridge_in_relayer OK: full live prod-FRI specied + specie-relayer e2e PASSED!")


if __name__ == "__main__":
    BridgeInRelayerTest().main()
