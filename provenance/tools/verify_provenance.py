#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.

"""Verify imported bytes and upstream blob identities recorded in a manifest.

Check mode needs no upstream checkout. Regeneration reads the explicit upstream pin.
The complete Bitcoin-shell check also enforces directory coverage and the
fixed set of declared modifications. --subset checks only listed files.

Usage:
  verify_provenance.py check MANIFEST DEST [--subset]
  verify_provenance.py regen UPSTREAM DEST PIN MANIFEST
"""

import argparse
import hashlib
import os
import subprocess
import sys

MODIFIED_FILES = {
    "arith_uint256.cpp",
    "consensus/params.h",
    "net.cpp",
    "net.h",
    "node/txdownloadman.h",
    "dbwrapper.cpp",
    "dbwrapper.h",
    "rpc/util.cpp",
    "rpc/util.h",
    "rpc/server.cpp",
    "rpc/server.h",
    "httprpc.cpp",
    "httprpc.h",
    "headerssync.h",
    "headerssync.cpp",
    "protocol.h",
    "protocol.cpp",
    "chainparams.cpp",
    "chainparams.h",
    "kernel/chainparams.h",
    "kernel/chainparams.cpp",
    "interfaces/init.h",
    "policy/feerate.h",
    "util/fs_helpers.cpp",
    "util/fs_helpers.h",
}
# Every file in MODIFIED_FILES must contain this marker.
# MODIFIED_FILES is the declared set of intentional Bitcoin-shell patches.
MARKER = b"// SPECIE:"

def blob_sha1(path):
    """Return the git blob object id of a file's content, without needing a repository."""
    with open(path, "rb") as f:
        data = f.read()
    h = hashlib.sha1()
    h.update(b"blob %d\0" % len(data))
    h.update(data)
    return h.hexdigest()

def has_marker(path):
    """Return whether the file contains the SPECIE modification marker."""
    with open(path, "rb") as f:
        return MARKER in f.read()

def git(repo, *args):
    """Run a git command in a repository and return stripped stdout, or empty on failure."""
    result = subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else ""

def regen(upstream_repo, dest, pin, manifest):
    """Record each imported file against the upstream pin into a manifest; return 1 on problems."""
    rows, problems = [], 0
    for root, _, files in os.walk(dest):
        for fn in sorted(files):
            local = os.path.join(root, fn)
            rel = os.path.relpath(local, dest)
            up = f"src/{rel}"
            local_hash = blob_sha1(local)
            up_hash = git(upstream_repo, "rev-parse", f"{pin}:{up}")
            if not up_hash:
                status = "UNMATCHED"; problems += 1
            elif local_hash == up_hash:
                status = "identical"
            elif rel in MODIFIED_FILES:
                status = "MODIFIED"
                if not has_marker(local):
                    print(f"  ERROR {rel}: MODIFIED but no // SPECIE: marker"); problems += 1
            else:
                status = "DRIFT"; problems += 1
                print(f"  ERROR {rel}: differs from pin but is not a declared MODIFIED file")
            rows.append((rel, up if up_hash else "UNMATCHED", up_hash or "", local_hash, status))
    rows.sort()
    with open(manifest, "w") as f:
        f.write(f"# Bitcoin Core vendored manifest — pinned {pin}\n")
        f.write("local_path\tupstream_path\tupstream_blob\tlocal_blob\tstatus\n")
        for r in rows:
            f.write("\t".join(r) + "\n")
    mod = sum(1 for r in rows if r[4] == "MODIFIED")
    print(f"regen: {len(rows)} files vs {pin}; identical={sum(1 for r in rows if r[4]=='identical')} "
          f"modified={mod} problems={problems}")
    return 1 if problems else 0

def check(manifest, dest, subset=False):
    """Verify files in dest against the manifest and the declared modified set; return 1 on problems."""
    rows = []
    with open(manifest) as f:
        for number, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#") or line.startswith("local_path\t"):
                continue
            fields = line.split("\t")
            if len(fields) != 5:
                print(f"  BAD-ROW {manifest}:{number}: expected five columns")
                return 1
            rows.append(fields)

    paths = {row[0] for row in rows}
    if not rows or len(paths) != len(rows):
        print("  BAD-MANIFEST: expected a nonempty list of unique paths")
        return 1

    on_disk = set()
    if not subset:
        for root, _, files in os.walk(dest):
            for fn in files:
                on_disk.add(os.path.relpath(os.path.join(root, fn), dest))

    problems = 0
    manifest_modified = set()
    for rel, up, up_blob, local_blob, status in rows:
        if status == "identical" and up_blob != local_blob:
            print(f"  UPSTREAM-MISMATCH {rel}: upstream {up_blob}, local {local_blob}")
            problems += 1
        p = os.path.join(dest, rel)
        if not os.path.isfile(p):
            print(f"  MISSING  {rel}"); problems += 1; continue
        got = blob_sha1(p)
        if got != local_blob:
            print(f"  MISMATCH {rel}: have {got}, manifest {local_blob}"); problems += 1
        if status == "MODIFIED":
            manifest_modified.add(rel)
            if not has_marker(p):
                print(f"  NO-MARKER {rel}: MODIFIED file lacks // SPECIE: marker"); problems += 1
        elif status != "identical":
            print(f"  BAD-STATUS {rel}: {status}"); problems += 1
    extra = on_disk - paths
    for rel in sorted(extra):
        print(f"  UNTRACKED {rel} (present on disk, absent from manifest)"); problems += 1

    expected_modified = MODIFIED_FILES & paths if subset else MODIFIED_FILES
    if manifest_modified != expected_modified:
        print(f"  DECLARED-SET mismatch: manifest MODIFIED={sorted(manifest_modified)} "
              f"declared={sorted(expected_modified)}"); problems += 1

    coverage = "listed files only" if subset else f"{len(on_disk)} on disk"
    print(f"check: {len(rows)} manifest entries, {coverage}, "
          f"{len(manifest_modified)} declared-modified; problems: {problems}")
    return 1 if problems else 0

def main():
    """Parse the command line and run check or regen."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_subparsers(dest="mode", required=True)
    verify = modes.add_parser("check", help="verify recorded bytes and identities")
    verify.add_argument("manifest")
    verify.add_argument("dest")
    verify.add_argument("--subset", action="store_true", help="check listed files without requiring directory-wide coverage")
    generate = modes.add_parser("regen", help="record imports from a pinned upstream")
    for name in ("upstream", "dest", "pin", "manifest"):
        generate.add_argument(name)
    args = parser.parse_args()
    if args.mode == "check":
        return check(args.manifest, args.dest, args.subset)
    return regen(args.upstream, args.dest, args.pin, args.manifest)

if __name__ == "__main__":
    sys.exit(main())
