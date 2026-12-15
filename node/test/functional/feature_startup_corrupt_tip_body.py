#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: a damaged committed block body makes startup refuse loudly.
The block index (leveldb blockdb/) holds the tip pointer, but the bodies live in
blocks/blk*.dat. If a committed body is torn or gone, index rebuild alone would still succeed,
yet the next block to connect needs the tip body and would fail silently, leaving the node
partitioned forever. Startup recovery scans the committed records of the active blk file and
refuses to run when one is damaged. That refusal fires before the separate committed-tip
readability check, so for a damaged blk file it is the message the operator sees.
The test mines 10 blocks and stops the node, then:
  1. appends junk after the last record (an uncommitted torn tail): startup heals it and the
     node comes back on the same tip hash and can extend it;
  2. flips one byte inside the committed tip record (its length still fits the file, but its
     hash no longer matches): startup refuses with the recovery message telling the operator to
     delete the derived stores;
  3. cuts the last bytes off the committed tip record (torn tip body): startup refuses the same way;
  4. empties the newest blk file: startup refuses the same way.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import CANONICAL_OWNER, assert_equal, chain_datadir_subdir

BODY_MAGIC = 0x55434244
FRAME_HEADER = 8
FRAME_HASH = 32


def record_ends(path):
    """Return the end offset of each framed body record (magic, length, payload, sha256) in order.
    blk files are preallocated, so the records end well before the file does."""
    ends = []
    with open(path, "rb") as f:
        data = f.read()
    off = 0
    while off + FRAME_HEADER <= len(data) and int.from_bytes(data[off:off + 4], "little") == BODY_MAGIC:
        off += FRAME_HEADER + int.from_bytes(data[off + 4:off + 8], "little") + FRAME_HASH
        ends.append(off)
    return ends


REFUSAL = ("FATAL: block-body store recovery refused to truncate (I/O error, interior corruption, or a "
           "failed truncate/fsync) — refusing to run on a possibly-corrupt store; resync: delete the "
           "derived stores <datadir>/{coinstate,blockdb,blocks,bridge,frontierstate}")


class StartupCorruptTipBodyTest(SpecieTestFramework):
    def _expect_refusal(self, node, label):
        raised = False
        try:
            node.start()
        except AssertionError:
            raised = True
        proc = node.process
        node.process = None
        if not raised and proc is not None:
            proc.terminate()
            proc.wait(timeout=20)
        assert raised, f"{label}: node started over a damaged committed body instead of refusing (silent partition)"
        assert_equal(proc.returncode, 1)
        with open(os.path.join(node.datadir, "node.out")) as f:
            log = f.read()
        assert REFUSAL in log, f"{label}: expected the loud corrupt-body-store refusal, got tail:\n{log[-800:]}"
        assert "node startup failed" in log, log[-800:]
        print(f"  OK {label}: refused loudly at startup (exit 1; wipe + resync)")

    def run_test(self):
        node = self.nodes[0]
        node.generatetoowner(CANONICAL_OWNER, 10)
        assert_equal(node.getblockcount(), 10)
        tip = node.getbestblockhash()

        node.stop()
        blocks_dir = os.path.join(node.datadir, chain_datadir_subdir(node.chain), "blocks")
        blk_files = sorted(f for f in os.listdir(blocks_dir) if f.startswith("blk") and f.endswith(".dat"))
        assert blk_files, f"no blk*.dat body files under {blocks_dir}"
        newest = os.path.join(blocks_dir, blk_files[-1])
        ends = record_ends(newest)
        assert_equal(len(ends), 10)

        with open(newest, "r+b") as f:
            f.seek(ends[-1])
            f.write(bytes(range(1, 101)))
        node.start()
        assert_equal(node.getblockcount(), 10)
        assert_equal(node.getbestblockhash(), tip)
        node.generatetoowner(CANONICAL_OWNER, 1)
        assert_equal(node.getblockcount(), 11)
        assert_equal(node.getblock(node.getbestblockhash())["previousblockhash"], tip)
        tip = node.getbestblockhash()
        node.stop()
        print("  OK an uncommitted junk tail is healed at startup; the tip is unchanged and extendable")

        ends = record_ends(newest)
        assert_equal(len(ends), 11)
        flip_at = (ends[-2] + ends[-1]) // 2
        with open(newest, "r+b") as f:
            f.seek(flip_at)
            orig = f.read(1)
            f.seek(flip_at)
            f.write(bytes([orig[0] ^ 0x01]))
        self._expect_refusal(node, "corrupt byte inside the committed tip body")
        with open(newest, "r+b") as f:
            f.seek(flip_at)
            f.write(orig)

        with open(newest, "r+b") as f:
            f.truncate(ends[-1] - 10)
        self._expect_refusal(node, "torn committed tip body")

        open(newest, "wb").close()
        self._expect_refusal(node, "emptied blk file")


if __name__ == "__main__":
    StartupCorruptTipBodyTest().main()
