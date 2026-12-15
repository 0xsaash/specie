#!/usr/bin/env python3
"""Move worker-local build outputs around a clean CI checkout.

usage: build_cache.py {restore,save} [--workspace DIR] [--root DIR]

save moves the build and target directories out of the workspace into a cache directory; restore
moves them back. The cache path is keyed by the workspace path and a fingerprint of the compiler,
CMake and build-flag environment, so a toolchain change never reuses stale outputs. The cache
root must lie outside the checkout and on the same filesystem, since directories are renamed,
not copied. A restore also clears old test result files.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess

OUTPUTS = ("build", "build-san", "prover/validity/target", "prover/fold/target",
           "wallet/ui/src-tauri/target")


def fingerprint() -> dict:
    tools = {}
    for name, command in (("rust", ["rustc", "-vV"]),
                          ("cxx", [*shlex.split(os.environ.get("CXX", "c++")), "--version"]),
                          ("cmake", ["cmake", "--version"])):
        tools[name] = subprocess.check_output(command, text=True).strip()
    flags = {k: os.environ.get(k, "") for k in
             ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "CARGO_BUILD_TARGET",
              "CC", "CFLAGS", "CXXFLAGS", "LDFLAGS")}
    return dict(schema=1, tools=tools, flags=flags)


def location(workspace: Path, root: Path, identity: dict) -> Path:
    if root == workspace or workspace in root.parents:
        raise ValueError("build cache must be outside the checkout")
    workspace_key = hashlib.sha256(str(workspace).encode()).hexdigest()[:16]
    tool_key = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:16]
    return root / workspace_key / tool_key


def clear_results(workspace: Path) -> None:
    for build in ("build", "build-san"):
        for name in ("ctest-results.xml", "ctest-shard.json"):
            (workspace / build / name).unlink(missing_ok=True)
        testing = workspace / build / "Testing"
        if testing.is_dir():
            shutil.rmtree(testing)


def transfer(mode: str, workspace: Path, cache: Path) -> int:
    cache.mkdir(parents=True, exist_ok=True)
    moved = 0
    for relative in OUTPUTS:
        work = workspace / relative
        saved = cache / relative
        source, target = (saved, work) if mode == "restore" else (work, saved)
        if source.is_symlink() or target.is_symlink():
            raise ValueError(f"cache paths must be directories: {relative}")
        if mode == "restore" and target.exists():
            raise ValueError(f"checkout was not cleaned before cache restore: {target}")
        if not source.exists():
            continue
        if not source.is_dir():
            raise ValueError(f"not a build directory: {source}")
        if target.exists():
            shutil.rmtree(target)
        target.parent.mkdir(parents=True, exist_ok=True)
        source.rename(target)
        print(f"{mode}: {relative}")
        moved += 1
    if mode == "restore":
        clear_results(workspace)
    print(f"build cache {mode}: {moved} directories ({cache})")
    return moved


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("restore", "save"))
    parser.add_argument("--workspace", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--root", type=Path, default=Path.home() / ".cache/specie-ci/build")
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    identity = fingerprint()
    cache = location(workspace, args.root.resolve(), identity)
    transfer(args.mode, workspace, cache)


if __name__ == "__main__":
    main()
