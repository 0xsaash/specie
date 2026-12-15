#!/usr/bin/env python3
"""Bind a successful CTest receipt run to the binaries and source used for node evidence.

The capture is optional for ordinary node gates. A release gate passes an empty
NODE_RECEIPT_EVIDENCE_DIR, then node_evidence.py consumes receipt-run.json from that directory.
A missing, skipped, failed, stale, or changed run is never reused.

Commands: capture --build B --out D --ctest-exit N | validate --build B --manifest M | selftest
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

from release_scope import RELEASE_TREES, object_oid_at

ROOT = Path(__file__).resolve().parent.parent
TEST = "receipt_after_reorg_real_fold_test"
FILES = ("receipt_after_reorg.json", "receipt_after_reorg.log", "ctest.xml")
SCHEMA = 1


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git(root, *args):
    return subprocess.run(["git", *args], cwd=root, check=True, capture_output=True, text=True).stdout.strip()


def source_identity(root):
    """Return the HEAD commit and a digest of the release trees; refuses a dirty or untracked tree."""
    head = git(root, "rev-parse", "HEAD")
    if git(root, "status", "--porcelain", "--untracked-files=no"):
        raise ValueError("tracked source is dirty; receipt cannot be attributed to HEAD")
    untracked = git(root, "ls-files", "--others", "--exclude-standard", "--", *RELEASE_TREES)
    if untracked:
        raise ValueError("untracked release source exists; receipt cannot be attributed to HEAD")
    ids = [object_oid_at(root, "HEAD", p) for p in RELEASE_TREES]
    return {"source_head": head, "release_trees_sha256": hashlib.sha256("\n".join(ids).encode()).hexdigest()}


def binary_identity(root, build):
    """Return sha256 digests of the receipt test binary, prover daemon, fold library and both fold VKs."""
    fold = root / "prover" / "fold" / "target" / "release"
    libs = [p for suffix in (".so", ".dylib") if (p := fold / f"libspecie_fold{suffix}").is_file()]
    if len(libs) != 1:
        raise ValueError("expected exactly one in-tree libspecie_fold shared library")
    paths = {
        "receipt_exe_sha256": build / TEST,
        "proverd_sha256": fold / "specie-proverd",
        "fold_lib_sha256": libs[0],
        "fold_vk_main_sha256": root / "conformance" / "mainnet" / "fold_vk.bin",
        "fold_vk_regtest_sha256": root / "conformance" / "regtest" / "fold_vk.bin",
    }
    for label, path in paths.items():
        if not path.is_file():
            raise ValueError(f"{label} missing: {path}")
    return {label: sha(path) for label, path in paths.items()}


def junit_receipt_passed(path):
    try:
        tree = ET.parse(path)
    except ET.ParseError as e:
        raise ValueError(f"CTest JUnit is malformed: {e}") from e
    cases = [c for c in tree.iter("testcase") if c.get("name") == TEST]
    if len(cases) != 1:
        raise ValueError(f"CTest JUnit must name exactly one {TEST} case (found {len(cases)})")
    case = cases[0]
    if case.get("status") != "run" or any(case.find(k) is not None for k in ("skipped", "failure", "error")):
        raise ValueError(f"CTest receipt was skipped or failed (status={case.get('status')})")


def receipt_files(outdir):
    for name in FILES:
        if not (outdir / name).is_file():
            raise ValueError(f"receipt evidence file missing: {name}")
    junit_receipt_passed(outdir / "ctest.xml")
    try:
        fragment = json.loads((outdir / "receipt_after_reorg.json").read_text())
    except (ValueError, UnicodeError) as e:
        raise ValueError(f"receipt fragment is malformed: {e}") from e
    if fragment.get("log_sha256") != sha(outdir / "receipt_after_reorg.log"):
        raise ValueError("receipt fragment log digest differs from the captured log")
    return fragment, {name: sha(outdir / name) for name in FILES}


def capture(root, build, outdir, ctest_exit):
    """Write receipt-run.json binding a passing CTest receipt run to this source and build."""
    if ctest_exit != 0:
        raise ValueError(f"CTest exited {ctest_exit}; no successful receipt to capture")
    if (outdir / "receipt-run.json").exists():
        raise ValueError("receipt-run.json already exists; use a fresh evidence directory")
    _, files = receipt_files(outdir)
    record = {"schema": SCHEMA, "test": TEST, "ctest_exit": 0,
              **source_identity(root), **binary_identity(root, build), "files_sha256": files}
    path = outdir / "receipt-run.json"
    with open(path, "x") as f:
        json.dump(record, f, indent=2, sort_keys=True)
        f.write("\n")
    return path


def load(root, build, manifest):
    """Validate receipt-run.json against the current source and build; return the receipt fragment."""
    try:
        record = json.loads(manifest.read_text())
    except (OSError, ValueError) as e:
        raise ValueError(f"receipt-run.json missing or malformed: {e}") from e
    if record.get("schema") != SCHEMA or record.get("test") != TEST or record.get("ctest_exit") != 0:
        raise ValueError("receipt capture schema, test identity, or CTest verdict differs")
    expected = {**source_identity(root), **binary_identity(root, build)}
    for name, value in expected.items():
        if record.get(name) != value:
            raise ValueError(f"receipt capture {name} differs from this source/build")
    fragment, files = receipt_files(manifest.parent)
    if record.get("files_sha256") != files:
        raise ValueError("receipt capture files changed since the CTest run")
    return fragment


def selftest():
    with tempfile.TemporaryDirectory(prefix="specie-receipt-capture-") as td:
        d = Path(td)
        (d / "receipt_after_reorg.log").write_text("receipt proof passed\n")
        fragment = {"log_sha256": sha(d / "receipt_after_reorg.log"), "network": "regtest"}
        (d / "receipt_after_reorg.json").write_text(json.dumps(fragment))
        good = f'<testsuite><testcase name="{TEST}" status="run"/></testsuite>'
        (d / "ctest.xml").write_text(good)
        got, files = receipt_files(d)
        assert got == fragment and len(files) == 3
        for bad in (f'<testsuite><testcase name="{TEST}" status="notrun"><skipped/></testcase></testsuite>',
                    f'<testsuite><testcase name="{TEST}" status="run"><failure/></testcase></testsuite>',
                    '<testsuite><testcase name="other" status="run"/></testsuite>'):
            (d / "ctest.xml").write_text(bad)
            try:
                receipt_files(d)
            except ValueError:
                pass
            else:
                raise AssertionError("skipped, failed, or absent receipt accepted")
        (d / "ctest.xml").write_text(good)
        (d / "receipt_after_reorg.log").write_text("changed\n")
        try:
            receipt_files(d)
        except ValueError:
            pass
        else:
            raise AssertionError("changed receipt log accepted")
    with tempfile.TemporaryDirectory(prefix="specie-receipt-identity-") as td:
        root = Path(td)
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        (root / ".gitignore").write_text("build/\nprover/fold/target/\nreceipt/\n")
        for name in RELEASE_TREES:
            path = root / name
            if name == "CMakeLists.txt":
                path.write_text("fixture\n")
            else:
                path.mkdir(parents=True, exist_ok=True)
                (path / "fixture").write_text(name + "\n")
        (root / "conformance" / "mainnet").mkdir()
        (root / "conformance" / "mainnet" / "fold_vk.bin").write_text("main vk")
        (root / "conformance" / "regtest").mkdir()
        (root / "conformance" / "regtest" / "fold_vk.bin").write_text("reg vk")
        subprocess.run(["git", "add", "."], cwd=root, check=True, capture_output=True)
        subprocess.run(["git", "-c", "user.name=Receipt Test", "-c", "user.email=receipt@example.invalid",
                        "commit", "-qm", "fixture"], cwd=root, check=True)
        build = root / "build"
        build.mkdir()
        (build / TEST).write_text("receipt executable")
        fold = root / "prover" / "fold" / "target" / "release"
        fold.mkdir(parents=True)
        (fold / "specie-proverd").write_text("daemon")
        (fold / "libspecie_fold.so").write_text("fold library")
        out = root / "receipt"
        out.mkdir()
        (out / "receipt_after_reorg.log").write_text("proof ok\n")
        (out / "receipt_after_reorg.json").write_text(json.dumps({"log_sha256": sha(out / "receipt_after_reorg.log")}))
        (out / "ctest.xml").write_text(f'<testsuite><testcase name="{TEST}" status="run"/></testsuite>')
        manifest = capture(root, build, out, 0)
        assert load(root, build, manifest)["log_sha256"] == sha(out / "receipt_after_reorg.log")
        (build / TEST).write_text("different executable")
        try:
            load(root, build, manifest)
        except ValueError as e:
            assert "receipt_exe_sha256" in str(e)
        else:
            raise AssertionError("changed receipt executable accepted")
        (build / TEST).write_text("receipt executable")
        (root / "conformance" / "mainnet" / "fold_vk.bin").write_text("changed vk")
        try:
            load(root, build, manifest)
        except ValueError as e:
            assert "dirty" in str(e) or "fold_vk_main_sha256" in str(e)
        else:
            raise AssertionError("changed VK accepted")
    print("receipt capture selftest: GREEN (pass accepted; skip/failure/absence, changed log/binary/VK refused)")


def main():
    ap = argparse.ArgumentParser()
    sp = ap.add_subparsers(dest="command", required=True)
    c = sp.add_parser("capture")
    c.add_argument("--build", required=True)
    c.add_argument("--out", required=True)
    c.add_argument("--ctest-exit", required=True, type=int)
    v = sp.add_parser("validate")
    v.add_argument("--build", required=True)
    v.add_argument("--manifest", required=True)
    sp.add_parser("selftest")
    args = ap.parse_args()
    if args.command == "selftest":
        selftest()
        return 0
    try:
        build = Path(args.build).resolve()
        if args.command == "capture":
            path = capture(ROOT, build, Path(args.out).resolve(), args.ctest_exit)
            print(f"receipt capture: {path}")
        else:
            load(ROOT, build, Path(args.manifest).resolve())
            print("receipt capture: VALID for this source and build")
        return 0
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        print(f"receipt capture: REFUSED — {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
