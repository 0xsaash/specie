# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Base class for specied functional tests.

Subclass SpecieTestFramework, set self.num_nodes, and implement run_test(self) using self.nodes[i],
each of which delegates RPC calls (self.nodes[0].getblockcount()). Run a test directly
(python3 feature_x.py) or through test_runner.py.
The datadir is kept on failure for diagnosis, and on success only if SPECIE_TEST_KEEP_DATADIR=1.
Modeled on Bitcoin's BitcoinTestFramework, but minimal and specied-native.
"""
import os
import shutil
import sys
import tempfile
import traceback

from .test_node import TestNode
from .util import rpc_port, p2p_port


class SpecieTestFramework:
    """Test base class: starts num_nodes nodes, runs run_test, reports PASS or FAIL, cleans up."""
    def __init__(self):
        self.num_nodes = 1
        self.extra_args = None
        self.binary = None
        self.nodes = []
        self.tmpdir = None
        self.set_test_params()

    def set_test_params(self):
        pass

    def run_test(self):
        raise NotImplementedError("functional tests must implement run_test()")

    def restart_node(self, i, extra_args=None):
        self.nodes[i].restart(extra_args)

    def connect_nodes(self, a, b):
        """Connect node a to node b over P2P with addnode."""
        self.nodes[a].addnode(f"127.0.0.1:{self.nodes[b].p2pport}", "onetry")

    def sync_blocks(self, nodes=None, *, timeout=60):
        """Wait until the given nodes (default all) agree on the best block hash."""
        from .util import wait_until
        nodes = nodes if nodes is not None else self.nodes

        def synced():
            tips = [n.getbestblockhash() for n in nodes]
            return tips.count(tips[0]) == len(tips)
        wait_until(synced, timeout=timeout)

    def main(self):
        self.tmpdir = tempfile.mkdtemp(prefix="specie_fn_")
        ok = False
        self._network_thread = None
        try:
            self.setup_nodes()
            self._start_network_thread()
            self.run_test()
            ok = True
        except Exception:
            print(f"FAIL  {type(self).__name__}", file=sys.stderr)
            traceback.print_exc()
        teardown_errors = self.teardown()
        if ok and teardown_errors:
            ok = False
            print(f"FAIL  {type(self).__name__} (teardown)", file=sys.stderr)
            for e in teardown_errors:
                print(f"  {e}", file=sys.stderr)
        if ok:
            print(f"PASS  {type(self).__name__}")
            if os.environ.get("SPECIE_TEST_KEEP_DATADIR") != "1":
                shutil.rmtree(self.tmpdir, ignore_errors=True)
        else:
            print(f"  datadir preserved for debugging: {self.tmpdir}", file=sys.stderr)
        sys.exit(0 if ok else 1)

    def _start_network_thread(self):
        from .p2p import NetworkThread
        from .util import wait_until
        self._network_thread = NetworkThread()
        self._network_thread.start()
        wait_until(lambda: NetworkThread.network_event_loop is not None
                   and NetworkThread.network_event_loop.is_running(), timeout=10)

    def setup_nodes(self):
        import os
        for i in range(self.num_nodes):
            dd = os.path.join(self.tmpdir, f"node{i}")
            node = TestNode(i, dd, rpc_port(i), p2p_port(i), binary=self.binary)
            node.start(self.extra_args[i] if self.extra_args else None)
            self.nodes.append(node)

    def teardown(self):
        """Disconnects mininodes and stops every node; returns the errors met on the way.

        A node that died during the test, failed to exit on SIGTERM or exited non-zero, and a
        mininode that hit a receive error, are each reported so the test fails.
        """
        errors = []
        for node in self.nodes:
            try:
                node.disconnect_p2ps()
            except Exception as e:
                errors.append(f"disconnect_p2ps: {e}")
        if getattr(self, "_network_thread", None) is not None:
            try:
                self._network_thread.close(timeout=5)
            except Exception:
                pass
            self._network_thread = None
        for node in self.nodes:
            try:
                node.stop()
            except Exception as e:
                errors.append(f"stop: {e}")
        return errors
