#!/usr/bin/env python3
"""Copy the transitive #include closure of selected Bitcoin Core sources into the node tree.
Starting from a list of seed files, copies each file and everything it includes from the pinned
upstream into node/src/bitcoin_shell/, byte-identical and at its include-relative path. Files
declared as modified are never overwritten; their local includes are scanned instead. Headers
in SKIP (the validation, mempool and coins engine boundary) are never copied or followed.
The script never edits content and can be re-run safely.

Usage: vendor_closure.py <upstream_src_dir> <dest_dir>
"""
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
#
# vendor_closure.py — copy the transitive #include closure of the Bitcoin Core
# source files from the pinned upstream into node/src/bitcoin_shell/, BYTE-IDENTICAL,
# preserving each file's include-relative path. This is the mechanical "adopt"
# step; it never edits content. Re-runnable (idempotent).
#
# Usage: vendor_closure.py <upstream_src_dir> <dest_dir>

import os, re, sys, shutil

from verify_provenance import MODIFIED_FILES

INCLUDE_RE = re.compile(rb'^\s*#\s*include\s*[<"]([^>"]+)[>"]', re.MULTILINE)

ROOT_SUBDIRS = ["", "leveldb/include", "univalue/include", "secp256k1/include",
                "minisketch/include", "crc32c/include", "leveldb", "univalue/lib"]

SKIP = {"bitcoin-build-config.h", "bitcoin-build-info.h", "port/port_config.h",
        "validation.h", "txmempool.h", "kernel/mempool_entry.h", "kernel/mempool_options.h",
        "kernel/mempool_persist.h", "kernel/mempool_removal_reason.h", "kernel/mempool_limits.h",
        "coins.h", "txdb.h", "undo.h", "node/utxo_snapshot.h", "kernel/coinstats.h",
        "node/coins_view_args.h", "kernel/coins_view_options.h",
        "node/coinscachesizes.h", "txmempool_entry.h"}

NET_PROCESSING_TRANCHE = [
    "blockencodings.h", "blockfilter.h", "deploymentstatus.h", "headerssync.h",
    "index/blockfilterindex.h", "merkleblock.h", "netmessagemaker.h",
    "node/timeoffsets.h", "node/txdownloadman.h", "node/txorphanage.h",
    "node/txreconciliation.h", "node/warnings.h", "policy/packages.h", "private_broadcast.h",
]

PRESERVE = MODIFIED_FILES

LEVELDB_CC = [f"leveldb/{p}" for p in [
    "db/builder.cc","db/db_impl.cc","db/db_iter.cc","db/dbformat.cc","db/filename.cc",
    "db/log_reader.cc","db/log_writer.cc","db/memtable.cc","db/repair.cc","db/table_cache.cc",
    "db/version_edit.cc","db/version_set.cc","db/write_batch.cc",
    "table/block.cc","table/block_builder.cc","table/filter_block.cc","table/format.cc",
    "table/iterator.cc","table/merger.cc","table/table.cc","table/table_builder.cc",
    "table/two_level_iterator.cc",
    "util/arena.cc","util/bloom.cc","util/cache.cc","util/coding.cc","util/comparator.cc",
    "util/crc32c.cc","util/env.cc","util/env_posix.cc","util/filter_policy.cc","util/hash.cc",
    "util/logging.cc","util/options.cc","util/status.cc",
    "helpers/memenv/memenv.cc",
]]

SEEDS = [
    "crypto/sha256.cpp",
    "net.cpp", "net.h",
    "protocol.cpp", "protocol.h",
    "addrman.cpp", "addrman.h",
    "banman.cpp", "banman.h",
    "netaddress.cpp", "netaddress.h",
    "netbase.cpp", "netbase.h",
    "sync.cpp", "sync.h",
    "logging.cpp", "logging.h",
    "common/args.cpp", "common/args.h",
    "scheduler.cpp", "scheduler.h",
    "random.cpp", "random.h",
    "util/time.cpp", "util/time.h",
    "util/fs.cpp", "util/fs.h",
    "util/strencodings.cpp", "util/strencodings.h",
    "clientversion.cpp", "clientversion.h",
    "validationinterface.cpp", "validationinterface.h",
    "dbwrapper.cpp", "dbwrapper.h",
    "crypto/sha512.cpp", "crypto/hex_base.cpp", "crypto/chacha20.cpp",
    "support/cleanse.cpp", "support/lockedpool.cpp",
    "util/string.cpp", "util/fs_helpers.cpp", "util/syserror.cpp", "util/threadnames.cpp",
    "util/check.cpp", "crypto/siphash.cpp",
    "logging/timer.h", "randomenv.cpp",
    "netgroup.cpp", "util/asmap.cpp", "streams.cpp", "crypto/sha3.cpp",
    "addrdb.cpp", "common/bloom.cpp", "util/threadinterrupt.cpp",
    "util/signalinterrupt.cpp", "util/tokenpipe.cpp", "util/sock.cpp", "util/chaintype.cpp",
    "chainparams.cpp", "chainparamsbase.cpp", "kernel/chainparams.cpp",
    "net_permissions.cpp", "net_types.cpp", "common/netif.cpp",
    "common/settings.cpp", "common/system.cpp", "common/args.cpp", "common/config.cpp",
    "uint256.cpp", "node/interface_ui.cpp", "deploymentinfo.cpp",
    "univalue/lib/univalue.cpp", "univalue/lib/univalue_get.cpp",
    "univalue/lib/univalue_read.cpp", "univalue/lib/univalue_write.cpp",
    "consensus/merkle.cpp", "primitives/block.cpp", "primitives/transaction.cpp",
    "script/script.cpp", "script/solver.cpp", "hash.cpp",
    "node/eviction.cpp", "node/connection_types.cpp", "common/messages.cpp",
    "i2p.cpp", "util/thread.cpp",
    "crypto/hmac_sha512.cpp", "crypto/ripemd160.cpp",
    "util/exception.cpp", "util/readwritefile.cpp",
    "httpserver.cpp", "httpserver.h",
    "httprpc.cpp", "httprpc.h", "crypto/hmac_sha256.cpp",
    "rpc/server.cpp", "rpc/server.h",
    "rpc/request.cpp", "rpc/request.h",
    "rpc/util.cpp", "rpc/util.h",
    "rpc/protocol.h",
    "rpc/register.h",
] + LEVELDB_CC + NET_PROCESSING_TRANCHE

def find_in_upstream(upstream, inc):
    """Resolve an include to its upstream file; return (absolute path, src-relative path) or (None, None)."""
    for sub in ROOT_SUBDIRS:
        cand = os.path.join(upstream, sub, inc) if sub else os.path.join(upstream, inc)
        if os.path.isfile(cand):
            return cand, os.path.relpath(cand, upstream)
    return None, None

def main():
    upstream, dest = sys.argv[1], sys.argv[2]
    queue = []
    for s in SEEDS:
        src, rel = find_in_upstream(upstream, s)
        queue.append((rel or s, src or os.path.join(upstream, s)))
    copied = {}
    missing = set()

    preserved = []
    while queue:
        rel, src = queue.pop()
        if rel in copied or rel in SKIP:
            continue
        if not src or not os.path.isfile(src):
            missing.add(rel); continue
        dst = os.path.join(dest, rel)
        preserved_here = rel in PRESERVE and os.path.isfile(dst)
        if preserved_here:
            copied[rel] = src
            preserved.append(rel)
        else:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copy2(src, dst)
            copied[rel] = src
        with open(dst if preserved_here else src, "rb") as f:
            data = f.read()
        for m in INCLUDE_RE.finditer(data):
            inc = m.group(1).decode("utf-8", "replace")
            if inc in SKIP:
                continue
            found, relpath = find_in_upstream(upstream, inc)
            if found and relpath not in copied:
                queue.append((relpath, found))
            elif not found:
                missing.add(inc)

    print(f"copied {len(copied) - len(preserved)} files into {dest}"
          + (f"; PRESERVED (patch kept): {', '.join(sorted(preserved))}" if preserved else ""))
    proj_missing = sorted(m for m in missing if "/" in m and not m.startswith(("sys/","asm/","linux/")))
    print(f"unresolved project-looking includes ({len(proj_missing)}): "
          + (", ".join(proj_missing[:40]) if proj_missing else "none"))

if __name__ == "__main__":
    main()
