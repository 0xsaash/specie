#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Check RPC permissions and cookie rotation through the running wallet daemon."""
import base64
import contextlib
import http.client
import json
from pathlib import Path
import socket
import stat
import subprocess
import sys
import tempfile
import time


def request(method, params=()):
    return {"jsonrpc": "2.0", "id": 1, "method": method, "params": list(params)}


def post(port, cookie, body):
    headers = {"Authorization": "Basic " + base64.b64encode(cookie).decode("ascii"),
               "Content-Type": "application/json"}
    conn = http.client.HTTPConnection("127.0.0.1", port, timeout=3)
    try:
        conn.request("POST", "/", json.dumps(body), headers)
        reply = conn.getresponse()
        data = reply.read()
        return reply.status, json.loads(data) if reply.status == 200 else None
    finally:
        conn.close()


def free_port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


@contextlib.contextmanager
def daemon(binary, datadir, observer):
    port = free_port()
    args = [binary, "--chain=regtest", "--await-setup", f"--datadir={datadir}",
            f"--rpcport={port}", "--node-endpoint=127.0.0.1:1"]
    if observer:
        args.append("--observer-cookie")
    with subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) as process:
        try:
            deadline = time.monotonic() + 10
            while time.monotonic() < deadline:
                if process.poll() is not None:
                    raise RuntimeError("wallet daemon exited before readiness")
                try:
                    operator = (datadir / ".cookie").read_bytes()
                    if post(port, operator, request("listpending"))[0] == 200:
                        break
                except (OSError, http.client.HTTPException):
                    pass
                time.sleep(0.05)
            else:
                raise RuntimeError("wallet daemon did not become ready")
            yield port, operator
        finally:
            process.terminate()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()
                raise


def check(binary, datadir):
    path = datadir / ".observer.cookie"
    with daemon(binary, datadir, True) as (port, operator):
        assert path.is_file(), "enabled daemon must issue an observer cookie"
        assert stat.S_IMODE(path.stat().st_mode) == 0o600, "observer cookie must be owner-only"
        cookie = path.read_bytes()
        assert cookie != operator
        status, pending = post(port, cookie, request("listpending"))
        assert status == 200 and pending["result"] == [], "observer can list pending payments"
        for method, params in (("getbalance", []), ("gethistory", []), ("getpaymentstatus", ["order-1"]),
                               ("previewrecoverysweep", ["source", "destination"])):
            status, reply = post(port, cookie, request(method, params))
            assert status == 200 and reply["error"]["code"] == -13, f"{method} must enforce the wallet lock"
        assert post(port, cookie, request("getinfo"))[0] == 200
        protected = ("walletunlock", "walletlock", "noteactivity", "send", "rebroadcast", "exportmnemonic",
                     "vaultexport", "vaultimport", "rescan", "enroldevice", "retirehandoff", "activatehandoff",
                     "reviewrecoverysweep")
        for method in protected:
            assert post(port, cookie, request(method))[0] == 403, f"observer must be denied {method}"
        allowed = [request("listpending"), request("listpending")]
        status, replies = post(port, cookie, allowed)
        assert status == 200 and [r["result"] for r in replies] == [[], []]
        assert post(port, cookie, [request("listpending"), request("walletlock")])[0] == 403
        status, reply = post(port, operator, request("walletlock"))
        assert status == 200 and reply["result"]["locked"], "operator retains wallet control"
    assert not path.exists(), "clean shutdown removes the observer cookie"

    with daemon(binary, datadir, True) as (port, _):
        current = path.read_bytes()
        assert current != cookie, "restart rotates the observer credential"
        assert post(port, cookie, request("listpending"))[0] == 401
        assert post(port, current, request("listpending"))[0] == 200
    with daemon(binary, datadir, False) as (port, operator):
        assert not path.exists(), "observation credentials are opt-in"
        assert post(port, current, request("listpending"))[0] == 401
        assert post(port, operator, request("listpending"))[0] == 200

    path.mkdir()
    sentinel = path / "preserve"
    sentinel.touch()
    failed = subprocess.run([binary, "--chain=regtest", "--await-setup", f"--datadir={datadir}",
                             f"--rpcport={free_port()}", "--observer-cookie"],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=10)
    assert failed.returncode == 1 and b"could not issue the observer cookie" in failed.stderr
    assert sentinel.exists() and not (datadir / ".cookie").exists(), "an issuance failure must stop startup"

    failed = subprocess.run([binary, "--chain=regtest", "--await-setup", f"--datadir={datadir}",
                             "--recovery-console"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                            stderr=subprocess.PIPE, start_new_session=True, timeout=10)
    assert failed.returncode == 1 and b"RECOVERY_CONSOLE_REQUIRED" in failed.stderr, "headless startup cannot enable review"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="wallet-observer-") as directory:
        check(sys.argv[1], Path(directory))
