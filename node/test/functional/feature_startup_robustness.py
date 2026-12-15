#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: specied fails gracefully on bad startup conditions and never crashes.
Checks that each case ends in a clean error exit (1) or a clean run (0), never SIGABRT or SIGSEGV:
  1. A second node on an already-bound P2P port exits 1 and reports the port in use.
  2. -datadir pointing at a missing directory exits 1 with a 'does not exist' error.
  3. With no -datadir, the default datadir is created on first run and the node exits 0.
  4. Invalid consensus/dev flags (regtest-only options elsewhere, out-of-range -port) are refused,
     and so is mainnet, which has not launched.
A process killed by SIGABRT has returncode -6, by SIGSEGV -11; the test asserts neither occurs.
"""
import os
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_framework.util import specied_binary, p2p_port  # noqa: E402

BIN = specied_binary()
SIGABRT_RC = -6
SIGSEGV_RC = -11
CRASH_RCS = (SIGABRT_RC, SIGSEGV_RC)


def _wait_for(path, needle, timeout=30):
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            with open(path) as f:
                if needle in f.read():
                    return True
        except FileNotFoundError:
            pass
        time.sleep(0.2)
    return False


def test_port_conflict():
    port = p2p_port(0)
    with tempfile.TemporaryDirectory() as ta, tempfile.TemporaryDirectory() as tb:
        log_a = os.path.join(ta, "a.log")
        with open(log_a, "w") as fa:
            a = subprocess.Popen(
                [BIN, "-chain=regtest", f"-datadir={ta}", "-listen=1", f"-port={port}"],
                stdout=fa, stderr=subprocess.STDOUT)
        try:
            assert _wait_for(log_a, "P2P listening", timeout=30), "node A never bound its P2P port"
            b = subprocess.run(
                [BIN, "-chain=regtest", f"-datadir={tb}", "-listen=1", f"-port={port}"],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=60)
        finally:
            a.terminate()
            a.wait(timeout=30)
    assert b.returncode not in CRASH_RCS, f"node B crashed (SIGABRT/SIGSEGV) on a port conflict: {b.stdout[-500:]}"
    assert b.returncode == 1, f"node B should exit 1 (clean failure) on a port conflict, got rc={b.returncode}\n{b.stdout[-500:]}"
    assert "in use" in b.stdout or "Unable to bind" in b.stdout, \
        f"expected a port-in-use error, got:\n{b.stdout[-500:]}"
    print("  OK port conflict: second node exits 1 (clean failure, no SIGABRT), reports port in use")


def test_missing_explicit_datadir():
    missing = os.path.join(tempfile.gettempdir(), "specie_does_not_exist_zzz123")
    if os.path.exists(missing):
        import shutil
        shutil.rmtree(missing)
    r = subprocess.run([BIN, "-chain=test", f"-datadir={missing}", "-getblockchaininfo"],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=30)
    assert r.returncode not in CRASH_RCS, f"crashed (SIGABRT/SIGSEGV) on a missing datadir: {r.stdout[-500:]}"
    assert r.returncode == 1, f"expected clean error exit (1), got rc={r.returncode}\n{r.stdout[-500:]}"
    assert "does not exist" in r.stdout, f"expected a 'does not exist' error, got:\n{r.stdout[-500:]}"
    print("  OK missing datadir: clean error exit (no SIGABRT)")


def test_default_datadir_created():
    with tempfile.TemporaryDirectory() as cwd:
        r = subprocess.run([BIN, "-chain=regtest", "-listen=0"],
                           cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, timeout=30)
        assert r.returncode not in CRASH_RCS, f"crashed (SIGABRT/SIGSEGV) creating the default datadir: {r.stdout[-500:]}"
        assert r.returncode == 0, f"default first-run should exit cleanly, got rc={r.returncode}\n{r.stdout[-500:]}"
        assert os.path.isdir(os.path.join(cwd, "specie-data")), "default datadir was not created"
    print("  OK default datadir: auto-created on first run")


def _refuses(args, needle, label):
    with tempfile.TemporaryDirectory() as d:
        r = subprocess.run([BIN, f"-datadir={d}"] + args,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=60)
        blob = r.stdout or ""
        for root, _dirs, files in os.walk(d):
            if "debug.log" in files:
                with open(os.path.join(root, "debug.log")) as f:
                    blob += f.read()
    assert r.returncode not in CRASH_RCS, f"{label}: crashed (SIGABRT/SIGSEGV): {blob[-500:]}"
    assert r.returncode == 1, f"{label}: expected clean error exit (1), got rc={r.returncode}\n{blob[-500:]}"
    assert needle in blob, f"{label}: expected '{needle}', got:\n{blob[-800:]}"
    print(f"  OK {label}: refused cleanly (exit 1)")


def test_flag_refusals():
    print("Testing consensus/dev flag refusals")
    _refuses(["-chain=test", "-provefri=1"], "REGTEST-ONLY", "-provefri=1 off regtest")
    _refuses(["-chain=test", "-aggproof=0"], "REGTEST-ONLY", "-aggproof=0 off regtest")
    _refuses(["-regtest", "-listen", "-port=70000"], "-port must be in [1, 65535]", "-port out of range")
    _refuses(["-chain=main", "-listen=0"], "mainnet has not launched", "-chain=main before launch")
    _refuses(["-listen=0"], "mainnet has not launched", "default chain (mainnet) before launch")


if __name__ == "__main__":
    test_port_conflict()
    test_missing_explicit_datadir()
    test_default_datadir_created()
    test_flag_refusals()
    print("PASS  StartupRobustnessTest")
