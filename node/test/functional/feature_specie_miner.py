#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Functional test: standalone specie-miner against live specied and a fault-injecting RPC server."""
import base64
import copy
import http.server
import json
import os
import signal
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.util import (
    CANONICAL_OWNER,
    assert_equal,
    assert_raises_rpc_error,
    specie_miner_binary,
)

OWNER_A = CANONICAL_OWNER
OWNER_B = "02" + "00" * 47
OWNER_C = "03" + "00" * 47


class FakeRpcServer:
    """Minimal threaded JSON-RPC server for injecting faults into specie-miner."""

    def __init__(self, handler_fn, *, expected_auth=None):
        self.handler_fn = handler_fn
        self.expected_auth = expected_auth
        self.lock = threading.Lock()
        server_ref = self

        class Handler(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"

            def log_message(self, fmt, *args):
                pass

            def handle(self):
                # The miner closes a request it has timed out on (the slow-poll case), so a reply can
                # meet a closed socket. That is expected; any other error still propagates.
                try:
                    super().handle()
                except (BrokenPipeError, ConnectionResetError):
                    pass

            def do_POST(self):
                length = int(self.headers.get("Content-Length", "0"))
                raw = self.rfile.read(length) if length > 0 else b""
                with server_ref.lock:
                    expected = server_ref.expected_auth
                if expected is not None:
                    want = "Basic " + base64.b64encode(expected.encode()).decode()
                    if self.headers.get("Authorization") != want:
                        body = b""
                        self.send_response(401)
                        self.send_header("Content-Length", "0")
                        self.send_header("Connection", "close")
                        self.end_headers()
                        self.wfile.write(body)
                        return

                req = json.loads(raw.decode())
                method = req["method"]
                params = req.get("params", [])
                outcome = server_ref.handler_fn(method, params)
                if outcome == "DROP":
                    self.close_connection = True
                    return

                payload = json.dumps({"result": outcome, "error": None, "id": req.get("id", "1")}).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(payload)))
                self.send_header("Connection", "close")
                self.end_headers()
                self.wfile.write(payload)

        self._httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.port = self._httpd.server_address[1]
        self._thread = threading.Thread(target=self._httpd.serve_forever, daemon=True)
        self._thread.start()

    def set_auth(self, auth):
        with self.lock:
            self.expected_auth = auth

    def stop(self):
        self._httpd.shutdown()
        self._httpd.server_close()
        self._thread.join(timeout=5)


class SpecieMinerTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 2
        self.extra_args = [[], ["-aggproof"]]

    def _run_fake_submit_retry_test(self, miner, base_gbt):
        submits = []
        lock = threading.Lock()

        def handle(method, params):
            if method == "getaggproofinfo":
                return {
                    "enforce": False,
                    "initialblockdownload": False,
                    "tip_height": 0,
                    "best_header_height": 0,
                    "max_connectable_height": 6,
                }
            if method == "getblocktemplate":
                return base_gbt
            if method == "getbestblockhash":
                return base_gbt["previousblockhash"]
            if method == "submitblock":
                with lock:
                    submits.append(params[0])
                    n = len(submits)
                if n == 1:
                    return "DROP"
                return "duplicate"
            raise AssertionError(f"unexpected RPC {method}")

        srv = FakeRpcServer(handle, expected_auth="u:p")
        try:
            res = subprocess.run(
                [
                    miner,
                    "-regtest",
                    f"-rpcport={srv.port}",
                    "-rpcuser=u",
                    "-rpcpassword=p",
                    f"-owner={OWNER_A}",
                    "-threads=2",
                    "-pollms=150",
                    "-maxblocks=1",
                ],
                capture_output=True,
                text=True,
                timeout=30,
            )
        finally:
            srv.stop()

        assert res.returncode == 0, f"submit retry failed: stdout={res.stdout}\nstderr={res.stderr}"
        assert_equal(len(submits), 2)
        assert_equal(submits[0], submits[1])
        assert "ACCEPTED (duplicate)" in res.stdout, res.stdout

    def _run_fake_restart_cookie_test(self, miner, base_gbt):
        fake_dir = os.path.join(self.tmpdir, "fake_restart")
        net_dir = os.path.join(fake_dir, "regtest")
        os.makedirs(net_dir, exist_ok=True)
        cookie_path = os.path.join(net_dir, ".cookie")
        with open(cookie_path, "w") as f:
            f.write("__cookie__:firstsecret")

        state = {"blocks": 0}
        lock = threading.Lock()

        def restore_cookie_later():
            time.sleep(0.5)
            with open(cookie_path, "w") as f:
                f.write("__cookie__:secondsecret")

        def handle(method, params):
            with lock:
                h = state["blocks"]
            if method == "getaggproofinfo":
                return {
                    "enforce": False,
                    "initialblockdownload": False,
                    "tip_height": h,
                    "best_header_height": h,
                    "max_connectable_height": h + 6,
                }
            if method == "getblocktemplate":
                t = copy.deepcopy(base_gbt)
                t["height"] = h + 1
                t["previousblockhash"] = f"{h:064x}"
                return t
            if method == "getbestblockhash":
                return f"{h:064x}"
            if method == "submitblock":
                with lock:
                    state["blocks"] += 1
                    new_h = state["blocks"]
                if new_h == 1:
                    if os.path.exists(cookie_path):
                        os.remove(cookie_path)
                    srv.set_auth("__cookie__:secondsecret")
                    threading.Thread(target=restore_cookie_later, daemon=True).start()
                return None
            raise AssertionError(f"unexpected RPC {method}")

        srv = FakeRpcServer(handle, expected_auth="__cookie__:firstsecret")
        try:
            res = subprocess.run(
                [
                    miner,
                    "-regtest",
                    f"-datadir={fake_dir}",
                    f"-rpcport={srv.port}",
                    f"-owner={OWNER_A}",
                    "-threads=2",
                    "-pollms=150",
                    "-maxblocks=2",
                ],
                capture_output=True,
                text=True,
                timeout=30,
            )
        finally:
            srv.stop()

        assert res.returncode == 0, f"restart recovery failed: stdout={res.stdout}\nstderr={res.stderr}"
        assert_equal(state["blocks"], 2)
        assert "RPC auth unavailable" in res.stdout, res.stdout

    def _run_fake_slow_tip_poll_test(self, miner, base_gbt):
        harder_gbt = copy.deepcopy(base_gbt)
        harder_gbt["bits"] = "1f007fff"

        tip_poll_started = threading.Event()
        tip_poll_done = threading.Event()
        submit_while_poll_in_flight = [False]
        submit_seen = [False]

        def handle(method, params):
            if method == "getaggproofinfo":
                return {
                    "enforce": False,
                    "initialblockdownload": False,
                    "tip_height": 0,
                    "best_header_height": 0,
                    "max_connectable_height": 6,
                }
            if method == "getblocktemplate":
                return harder_gbt
            if method == "getbestblockhash":
                tip_poll_started.set()
                time.sleep(4.0)
                tip_poll_done.set()
                return harder_gbt["previousblockhash"]
            if method == "submitblock":
                submit_seen[0] = True
                if tip_poll_started.is_set() and not tip_poll_done.is_set():
                    submit_while_poll_in_flight[0] = True
                return None
            raise AssertionError(f"unexpected RPC {method}")

        srv = FakeRpcServer(handle, expected_auth="u:p")
        try:
            res = subprocess.run(
                [
                    miner,
                    "-regtest",
                    f"-rpcport={srv.port}",
                    "-rpcuser=u",
                    "-rpcpassword=p",
                    f"-owner={OWNER_A}",
                    "-threads=2",
                    "-pollms=100",
                    "-maxblocks=1",
                ],
                capture_output=True,
                text=True,
                timeout=30,
            )
        finally:
            srv.stop()

        assert res.returncode == 0, f"slow tip poll test failed: stdout={res.stdout}\nstderr={res.stderr}"
        assert submit_seen[0], "expected submitblock"
        if tip_poll_started.is_set():
            assert submit_while_poll_in_flight[0], "submitblock waited for the slow getbestblockhash call"

    def _run_fake_inconclusive_backoff_test(self, miner, base_gbt):
        submits = [0]
        lock = threading.Lock()

        def handle(method, params):
            if method == "getaggproofinfo":
                return {
                    "enforce": False,
                    "initialblockdownload": False,
                    "tip_height": 0,
                    "best_header_height": 0,
                    "max_connectable_height": 6,
                }
            if method == "getblocktemplate":
                return base_gbt
            if method == "getbestblockhash":
                return base_gbt["previousblockhash"]
            if method == "submitblock":
                with lock:
                    submits[0] += 1
                return "inconclusive"
            raise AssertionError(f"unexpected RPC {method}")

        srv = FakeRpcServer(handle, expected_auth="u:p")
        proc = subprocess.Popen(
            [
                miner,
                "-regtest",
                f"-rpcport={srv.port}",
                "-rpcuser=u",
                "-rpcpassword=p",
                f"-owner={OWNER_A}",
                "-threads=2",
                "-pollms=400",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            time.sleep(1.5)
            proc.send_signal(signal.SIGTERM)
            out, err = proc.communicate(timeout=10)
        finally:
            srv.stop()

        assert_equal(proc.returncode, 0)
        assert 1 <= submits[0] <= 6, f"inconclusive did not back off (submits={submits[0]})"
        assert "INCONCLUSIVE" in out, out
        assert "REJECTED" not in out and "REJECTED" not in err, f"inconclusive reported as REJECTED: {out}\n{err}"

    def run_test(self):
        miner = specie_miner_binary()

        bad = subprocess.run(
            [miner, "-signet", f"-owner={OWNER_A}"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert bad.returncode != 0, "specie-miner must refuse -signet"

        empty_dir = os.path.join(self.tmpdir, "no_cookie_dir")
        os.makedirs(empty_dir, exist_ok=True)
        no_cookie = subprocess.run(
            [miner, "-regtest", f"-datadir={empty_dir}", f"-owner={OWNER_A}"],
            capture_output=True,
            text=True,
            timeout=15,
        )
        assert no_cookie.returncode != 0, "missing cookie at startup must fail immediately"

        # Split-owner CLI validation failures must exit non-zero before touching RPC.
        bad_split_cases = [
            [miner, "-regtest", f"-owner={OWNER_A}", f"-split-owner={OWNER_C}"],
            [miner, "-regtest", f"-owner={OWNER_A}", "-split-pct=2"],
            [miner, "-regtest", f"-owner={OWNER_A}", "-split-bps=200"],
            [miner, "-regtest", f"-owner={OWNER_A}", f"-split-owner={OWNER_C}", "-split-pct=2", "-split-bps=200"],
            [miner, "-regtest", f"-owner={OWNER_A}", f"-split-owner={OWNER_C}", "-split-pct=0"],
            [miner, "-regtest", f"-owner={OWNER_A}", f"-split-owner={OWNER_C}", "-split-pct=100"],
            [miner, "-regtest", f"-owner={OWNER_A}", f"-split-owner={OWNER_C}", "-split-bps=0"],
            [miner, "-regtest", f"-owner={OWNER_A}", f"-split-owner={OWNER_C}", "-split-bps=10000"],
            [miner, "-regtest", f"-owner={OWNER_A}", "-split-owner=deadbeef", "-split-pct=2"],
        ]
        for argv in bad_split_cases:
            res = subprocess.run(argv, capture_output=True, text=True, timeout=15)
            assert res.returncode != 0, f"expected non-zero exit for {argv}"

        bench = subprocess.run(
            [miner, "-benchmark", "-threads=2"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        assert_equal(bench.returncode, 0)
        assert "H/s" in bench.stdout, f"benchmark output missing hashrate: {bench.stdout}"

        n0 = self.nodes[0]
        base_gbt = n0.getblocktemplate(OWNER_A)

        # Fault injection through a fake RPC server: submit retry, restart with a fresh cookie, slow tip
        # polling and backoff after an inconclusive submit.
        self._run_fake_submit_retry_test(miner, base_gbt)
        self._run_fake_restart_cookie_test(miner, base_gbt)
        self._run_fake_slow_tip_poll_test(miner, base_gbt)
        self._run_fake_inconclusive_backoff_test(miner, base_gbt)

        # Live regtest mining across a miner restart verifies height-based owner rotation.
        owner_file = os.path.join(self.tmpdir, "owners.txt")
        with open(owner_file, "w") as f:
            f.write("# miner owner rotation list\n")
            f.write(f"{OWNER_A}\n")
            f.write(f"{OWNER_B}\n")

        for run_idx in range(2):
            res = subprocess.run(
                [
                    miner,
                    "-regtest",
                    f"-datadir={n0.datadir}",
                    f"-rpcport={n0.rpcport}",
                    f"-ownerfile={owner_file}",
                    "-rotateblocks=2",
                    "-threads=2",
                    "-pollms=200",
                    "-maxblocks=2",
                ],
                capture_output=True,
                text=True,
                timeout=120,
            )
            assert res.returncode == 0, f"run {run_idx} failed: stdout={res.stdout}\nstderr={res.stderr}"
        assert_equal(n0.getblockcount(), 4)

        for h in range(1, 5):
            bh = n0.getblockhash(h)
            blk = n0.getblock(bh, 1)
            hdr = n0.getblockheader(bh)
            assert_equal(hdr["hash"], hdr["hashpow"])
            expected_owner = OWNER_A if h <= 2 else OWNER_B
            assert_equal(blk["coinbase"][0]["owner"], expected_owner)

        # getblocktemplate RPC split validation, split_applied reporting, and live split mining.
        assert_equal(n0.getblocktemplate(OWNER_A)["split_applied"], False)
        assert_equal(n0.getblocktemplate(OWNER_A, OWNER_C, 200)["split_applied"], True)
        assert_equal(n0.getblocktemplate(OWNER_A, OWNER_A, 200)["split_applied"], False)
        assert_raises_rpc_error(-8, "split_owner and split_bps", n0.getblocktemplate, OWNER_A, OWNER_C)
        assert_raises_rpc_error(-8, "split_bps must be between", n0.getblocktemplate, OWNER_A, OWNER_C, 0)
        assert_raises_rpc_error(-8, "split_bps must be between", n0.getblocktemplate, OWNER_A, OWNER_C, 10000)

        for flag, expected_bps in [("-split-pct=2", 200), ("-split-bps=250", 250)]:
            res = subprocess.run(
                [
                    miner,
                    "-regtest",
                    f"-datadir={n0.datadir}",
                    f"-rpcport={n0.rpcport}",
                    f"-owner={OWNER_A}",
                    f"-split-owner={OWNER_C}",
                    flag,
                    "-threads=2",
                    "-pollms=200",
                    "-maxblocks=1",
                ],
                capture_output=True,
                text=True,
                timeout=120,
            )
            assert res.returncode == 0, f"split run ({flag}) failed: stdout={res.stdout}\nstderr={res.stderr}"
            assert "was not applied" not in res.stderr, f"unexpected split warning: {res.stderr}"
            h = n0.getblockcount()
            blk = n0.getblock(n0.getblockhash(h), 1)
            assert_equal(len(blk["coinbase"]), 2)
            total = blk["coinbase"][0]["amount"] + blk["coinbase"][1]["amount"]
            expected_sec = (total * expected_bps) // 10000
            assert_equal(blk["coinbase"][0]["owner"], OWNER_A)
            assert_equal(blk["coinbase"][0]["amount"], total - expected_sec)
            assert_equal(blk["coinbase"][1]["owner"], OWNER_C)
            assert_equal(blk["coinbase"][1]["amount"], expected_sec)

        # When split_applied is false (e.g. same owner), miner warns on stderr instead of dropping silently.
        warn_res = subprocess.run(
            [
                miner,
                "-regtest",
                f"-datadir={n0.datadir}",
                f"-rpcport={n0.rpcport}",
                f"-owner={OWNER_A}",
                f"-split-owner={OWNER_A}",
                "-split-pct=2",
                "-threads=2",
                "-pollms=200",
                "-maxblocks=1",
            ],
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert warn_res.returncode == 0, f"unapplied-split run failed: stdout={warn_res.stdout}\nstderr={warn_res.stderr}"
        assert "coinbase split (200 bps) was not applied" in warn_res.stderr, f"missing split warning: {warn_res.stderr}"
        blk = n0.getblock(n0.getblockhash(n0.getblockcount()), 1)
        assert_equal(len(blk["coinbase"]), 1)

        # Mine past regtest coinbase maturity (8 blocks) so both split outputs mature cleanly.
        n0.generatetoowner(OWNER_A, 9)
        assert_equal(n0.getblockcount(), 16)

        n1 = self.nodes[1]
        agg = n1.getaggproofinfo()
        assert_equal(agg["enforce"], True)
        lag = int(agg["max_connectable_height"])
        assert lag >= 1
        n1.generatetoowner(OWNER_A, lag)
        assert_equal(n1.getblockcount(), lag)

        proc = subprocess.Popen(
            [
                miner,
                "-regtest",
                f"-datadir={n1.datadir}",
                f"-rpcport={n1.rpcport}",
                f"-owner={OWNER_A}",
                "-threads=2",
                "-pollms=200",
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            deadline = time.monotonic() + 15.0
            paused = False
            lines = []
            while time.monotonic() < deadline:
                line = proc.stdout.readline()
                if not line:
                    break
                lines.append(line)
                if "waiting for aggregate proof coverage" in line:
                    paused = True
                    break
            assert paused, f"expected aggproof pause message, got: {''.join(lines)}"
            assert_equal(n1.getblockcount(), lag)
        finally:
            proc.send_signal(signal.SIGTERM)
            try:
                proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
        assert_equal(proc.returncode, 0)

        print("feature_specie_miner OK: submit retry, restart recovery, slow tip poll, inconclusive backoff, rotation, and aggproof pause verified")


if __name__ == "__main__":
    SpecieMinerTest().main()
