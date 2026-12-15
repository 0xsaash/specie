# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""One specied instance under test: start, RPC access, stop and crash.

A specied-native counterpart of Bitcoin's TestNode, which is coupled to bitcoind (bitcoin-cli,
wallet, descriptors, -daemon). The lifecycle code here is Specie's own; it drives the vendored
AuthServiceProxy for RPC and stops a node with SIGTERM, falling back to SIGKILL.
TestNodeCLI wraps the specie-cli binary, and add_p2p_connection attaches a mininode P2P peer.
"""
import contextlib
import json
import os
import subprocess
import time

from .authproxy import AuthServiceProxy
from .util import get_auth_cookie, specie_cli_binary, specied_binary, wait_until


class CliError(Exception):
    """A specie-cli call that exited non-zero, with its exit code and parsed JSON-RPC error code."""
    def __init__(self, returncode, stderr):
        self.returncode = returncode
        self.stderr = stderr.strip()
        self.error_code = None
        for line in self.stderr.splitlines():
            if line.startswith("error code:"):
                try:
                    self.error_code = int(line.split(":", 1)[1])
                except ValueError:
                    pass
        super().__init__(f"specie-cli exited {returncode}: {self.stderr}")


class TestNodeCLI:
    """Wrapper that runs specie-cli against a TestNode using cookie authentication."""
    def __init__(self, binary, datadir, rpcport, chain):
        self.binary = binary
        self.datadir = datadir
        self.rpcport = rpcport
        self.chain = chain
        self.options = []

    def __call__(self, *options):
        cli = TestNodeCLI(self.binary, self.datadir, self.rpcport, self.chain)
        cli.options = [str(o) for o in options]
        return cli

    def __getattr__(self, command):
        if command.startswith("_"):
            raise AttributeError(command)
        return lambda *args, **kwargs: self.send_cli(command, *args, **kwargs)

    def send_cli(self, command=None, *args, **kwargs):
        pos = [(str(a).lower() if isinstance(a, bool) else str(a)) for a in args]
        named = [f"{k}={'true' if v is True else 'false' if v is False else v}" for k, v in kwargs.items()]
        cmd = [self.binary, f"-datadir={self.datadir}", f"-chain={self.chain}",
               f"-rpcport={self.rpcport}"] + self.options
        if named:
            cmd += ["-named"]
        if command is not None:
            cmd += [command]
        cmd += pos + named
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode != 0:
            raise CliError(proc.returncode, proc.stderr)
        out = proc.stdout.strip()
        try:
            return json.loads(out)
        except json.JSONDecodeError:
            return out


class TestNode:
    def __init__(self, index, datadir, rpcport, p2pport, *, chain="regtest", binary=None):
        self.index = index
        self.datadir = datadir
        self.rpcport = rpcport
        self.p2pport = p2pport
        self.chain = chain
        self.binary = binary or specied_binary()
        self.process = None
        self._rpc = None
        self._cli = None
        self.timeout_factor = 1.0
        self.p2ps = []
        os.makedirs(datadir, exist_ok=True)

    @property
    def cookie_path(self):
        from .util import chain_datadir_subdir
        return os.path.join(self.datadir, chain_datadir_subdir(self.chain), ".cookie")

    @property
    def rpc(self):
        if self._rpc is None:
            user, password = get_auth_cookie(self.datadir, self.chain)
            self._rpc = AuthServiceProxy(f"http://{user}:{password}@127.0.0.1:{self.rpcport}/")
        return self._rpc

    @property
    def cli(self):
        """The specie-cli wrapper pointed at this node's datadir and RPC port."""
        if self._cli is None:
            self._cli = TestNodeCLI(specie_cli_binary(), self.datadir, self.rpcport, self.chain)
        return self._cli

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        return getattr(self.rpc, name)

    def start(self, extra_args=None, *, rpc_timeout=60):
        args = [self.binary, f"--chain={self.chain}", f"--datadir={self.datadir}",
                "--rpc", f"--rpcport={self.rpcport}", f"--port={self.p2pport}", "--listen=1"]
        if extra_args:
            args += extra_args
        self.log = open(os.path.join(self.datadir, "node.out"), "w")
        self.process = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=self.log, stderr=subprocess.STDOUT)
        self._rpc = None
        self._wait_for_rpc(rpc_timeout)

    def _wait_for_rpc(self, timeout=60):
        def ready():
            if self.process.poll() is not None:
                raise AssertionError(f"node {self.index} exited early (code {self.process.returncode}) — see {self.log.name}")
            if not os.path.exists(self.cookie_path):
                return False
            try:
                self.rpc.getblockchaininfo()
                return True
            except Exception:
                self._rpc = None
                return False
        wait_until(ready, timeout=timeout)

    def stop(self):
        """Stops the node with SIGTERM and fails if it had already died or did not exit cleanly."""
        if self.process is None:
            return
        died_early = self.process.poll()
        timed_out = False
        if died_early is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                timed_out = True
                self.process.kill()
                self.process.wait()
        rc = self.process.returncode
        self.process = None
        self._rpc = None
        if hasattr(self, "log"):
            self.log.close()
        if died_early is not None:
            raise AssertionError(f"node {self.index} died before stop (exit {rc}), see {self.log.name}")
        if timed_out:
            raise AssertionError(f"node {self.index} did not exit within 20s of SIGTERM, see {self.log.name}")
        if rc != 0:
            raise AssertionError(f"node {self.index} exited with code {rc} on SIGTERM, see {self.log.name}")

    @property
    def debug_log_path(self):
        from .util import chain_datadir_subdir
        return os.path.join(self.datadir, chain_datadir_subdir(self.chain), "debug.log")

    def debug_log_size(self):
        """Returns the current size of debug.log in bytes, 0 if it does not exist yet."""
        try:
            return os.path.getsize(self.debug_log_path)
        except OSError:
            return 0

    def debug_log_since(self, offset):
        """Returns the debug.log text written after byte offset."""
        try:
            with open(self.debug_log_path, "rb") as f:
                f.seek(offset)
                return f.read().decode("utf-8", errors="replace")
        except OSError:
            return ""

    def wait_for_debug_log(self, expected_msgs, *, offset=0, timeout=10):
        """Waits until every expected message appears in debug.log after offset."""
        def found():
            text = self.debug_log_since(offset)
            return all(m in text for m in expected_msgs)
        try:
            wait_until(found, timeout=timeout)
        except AssertionError:
            text = self.debug_log_since(offset)
            missing = [m for m in expected_msgs if m not in text]
            raise AssertionError(f"node {self.index}: expected log lines not found: {missing}")

    @contextlib.contextmanager
    def assert_debug_log(self, expected_msgs, unexpected_msgs=None, *, timeout=10):
        """Fails unless the block's run writes every expected and no unexpected message to debug.log."""
        offset = self.debug_log_size()
        yield
        if expected_msgs:
            self.wait_for_debug_log(expected_msgs, offset=offset, timeout=timeout)
        text = self.debug_log_since(offset)
        for m in unexpected_msgs or []:
            if m in text:
                raise AssertionError(f"node {self.index}: unexpected log line found: {m!r}")

    def restart(self, extra_args=None):
        self.stop()
        time.sleep(0.5)
        self.start(extra_args)

    def crash(self):
        """Kill the node with SIGKILL, modeling power loss: only fsynced data survives."""
        if self.process is None:
            return
        died_early = self.process.poll()
        if died_early is None:
            self.process.kill()
            self.process.wait()
        self.process = None
        self._rpc = None
        if hasattr(self, "log"):
            self.log.close()
        if died_early is not None:
            raise AssertionError(f"node {self.index} died before crash() (exit {died_early}), see {self.log.name}")

    def crash_and_restart(self, extra_args=None):
        self.crash()
        time.sleep(0.5)
        self.start(extra_args)

    def add_p2p_connection(self, p2p_conn, *, wait_for_verack=True, send_version=True, **kwargs):
        """Connect a P2PInterface to the node's P2P port and by default complete the v1 handshake."""
        if "dstport" not in kwargs:
            kwargs["dstport"] = self.p2pport
        if "dstaddr" not in kwargs:
            kwargs["dstaddr"] = "127.0.0.1"
        p2p_conn.p2p_connected_to_node = True
        p2p_conn.peer_connect(send_version=send_version, net=self.chain,
                              timeout_factor=self.timeout_factor, supports_v2_p2p=False, **kwargs)()
        self.p2ps.append(p2p_conn)
        p2p_conn.wait_until(lambda: p2p_conn.is_connected, check_connected=False)
        if wait_for_verack:
            p2p_conn.wait_for_verack()
            p2p_conn.sync_with_ping()
        return p2p_conn

    @property
    def p2p(self):
        assert self.p2ps, "no p2p connection attached (call add_p2p_connection first)"
        return self.p2ps[-1]

    def disconnect_p2ps(self):
        """Disconnects every mininode peer and fails if any of them hit a local receive error."""
        errors = []
        for p in self.p2ps:
            p.peer_disconnect()
        for p in self.p2ps:
            p.wait_for_disconnect(check_local_errors=False)
            errors += [repr(e) for e in getattr(p, "local_errors", [])]
        self.p2ps = []
        if errors:
            raise AssertionError(f"mininode receive errors on node {self.index}: {errors}")
