#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""interface_specie_cli: the specie-cli client drives a real specied node.

Checks the CLI's whole transport stack against a regtest node: HTTP JSON-RPC, cookie auth,
argument-to-JSON conversion, named arguments, the -getinfo batch request, -rpcwait and the
error path. The -ipcconnect option is stubbed out (no multiprocess), so the CLI must fall back
to HTTP; every call here covers that, plus one explicit -ipcconnect=auto invocation.
"""
import os
import subprocess
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from test_framework.test_framework import SpecieTestFramework
from test_framework.test_node import CliError
from test_framework.util import (
    CANONICAL_OWNER,
    assert_equal,
    assert_greater_than_or_equal,
    assert_raises,
    specie_cli_binary,
)


class SpecieCliTest(SpecieTestFramework):
    def set_test_params(self):
        self.num_nodes = 1

    def run_test(self):
        node = self.nodes[0]
        cli = node.cli

        ver = subprocess.run([specie_cli_binary(), "-version"], capture_output=True, text=True)
        assert_equal(ver.returncode, 0)
        assert "RPC client version" in ver.stdout

        assert_equal(cli.getblockcount(), node.getblockcount())

        N = 3
        node.generatetoowner(CANONICAL_OWNER, N)
        bci = cli.getblockchaininfo()
        assert_equal(bci["chain"], "regtest")
        assert_equal(bci["blocks"], N)
        assert_equal(bci["bestblockhash"], node.getbestblockhash())
        assert_equal(cli.getblockcount(), N)

        assert_equal(cli.getblockhash(2), node.getblockhash(2))

        info = node.cli("-getinfo").send_cli()
        assert isinstance(info, str)
        assert f"Blocks: {N}" in info
        assert "Chain: regtest" in info

        assert_equal(node.cli("-rpcwait").send_cli("getblockcount"), N)

        help_text = cli.help()
        assert isinstance(help_text, str)
        assert "Blockchain" in help_text

        assert_equal(node.cli("-ipcconnect=auto").send_cli("getblockcount"), N)

        def bad():
            return cli.nosuchmethod()
        assert_raises(CliError, bad)
        try:
            cli.nosuchmethod()
        except CliError as e:
            assert_equal(e.error_code, -32601)

        bad_auth = subprocess.run(
            [specie_cli_binary(), f"-datadir={node.datadir}", "-chain=regtest",
             f"-rpcport={node.rpcport}", "-rpcuser=wrong", "-rpcpassword=wrong", "getblockcount"],
            capture_output=True, text=True)
        assert_greater_than_or_equal(bad_auth.returncode, 1)
        assert "401" in (bad_auth.stderr + bad_auth.stdout) or "incorrect" in bad_auth.stderr.lower()


if __name__ == "__main__":
    SpecieCliTest().main()
