# Copyright (c) 2014-present The Bitcoin Core developers
# Distributed under the MIT software license.
"""Shared helpers for the functional test framework.

Portable pieces are taken from Bitcoin Core's test framework: the assert family, try_rpc,
wait_until, port allocation, the RPC cookie reader and JSONRPCException. Specie-specific parts are
the canonical owner constants, the wire-size constants used to predict transaction size and fee,
and the lookup of the specied and specie-cli binaries.
Bitcoin's wallet and config-writing helpers are omitted because specied has no use for them.
"""
import inspect
import logging
import os
import time
from copy import copy
from typing import Callable, Optional

logger = logging.getLogger("TestFramework.utils")


class JSONRPCException(Exception):
    """Error raised for a JSON-RPC error reply, carrying the error object and HTTP status."""
    def __init__(self, rpc_error, http_status=None):
        self.error = rpc_error
        self.http_status = http_status
        copied_error = copy(rpc_error)
        message = copied_error.pop("message")
        code = copied_error.pop("code")
        extra = f'{copied_error}' if copied_error else ''
        super().__init__(f"{message} ({code}) {extra} [http_status={http_status}]")


def assert_equal(thing1, thing2, *args):
    """Fails unless all arguments are equal."""
    if thing1 != thing2 or any(thing1 != arg for arg in args):
        raise AssertionError("not(%s)" % " == ".join(str(arg) for arg in (thing1, thing2) + args))


def assert_not_equal(thing1, thing2, *, error_message=""):
    """Fails if the two values are equal."""
    if thing1 == thing2:
        raise AssertionError(f"Both values are {thing1}{f', {error_message}' if error_message else ''}")


def assert_greater_than(thing1, thing2):
    """Fails unless thing1 is strictly greater than thing2."""
    if thing1 <= thing2:
        raise AssertionError("%s <= %s" % (str(thing1), str(thing2)))


def assert_greater_than_or_equal(thing1, thing2):
    """Fails unless thing1 is greater than or equal to thing2."""
    if thing1 < thing2:
        raise AssertionError("%s < %s" % (str(thing1), str(thing2)))


def assert_raises(exc, fun, *args, **kwds):
    """Fails unless calling fun raises exc."""
    assert_raises_message(exc, None, fun, *args, **kwds)


def assert_raises_message(exc, message, fun, *args, **kwds):
    """Fails unless fun raises exc with message in its text."""
    try:
        fun(*args, **kwds)
    except JSONRPCException:
        raise AssertionError("Use assert_raises_rpc_error() to test RPC failures")
    except exc as e:
        if message is not None and message not in str(e):
            raise AssertionError(f"Expected substring not found in error message:\nsubstring: '{message}'\nerror message: '{e}'.")
    except Exception as e:
        raise AssertionError("Unexpected exception raised: " + type(e).__name__)
    else:
        raise AssertionError("No exception raised")


def assert_raises_rpc_error(code: Optional[int], message: Optional[str], fun: Callable, *args, **kwds):
    """Fails unless fun raises a JSONRPCException matching the code and message."""
    assert try_rpc(code, message, fun, *args, **kwds), "No exception raised"


def try_rpc(code, message, fun, *args, **kwds):
    """Returns True if fun raises a matching JSONRPCException, False if it raises nothing."""
    try:
        fun(*args, **kwds)
    except JSONRPCException as e:
        if (message is not None) and (message not in e.error['message']):
            raise AssertionError("Expected substring not found in error message:\nsubstring: '{}'\nerror message: '{}'.".format(message, e.error['message']))
        if (code is not None) and (code != e.error["code"]):
            raise AssertionError("Unexpected JSONRPC error code %i" % e.error["code"])
        return True
    except Exception as e:
        raise AssertionError("Unexpected exception raised: " + type(e).__name__)
    else:
        return False


def wait_until(predicate, *, timeout=60, check_interval=0.05):
    """Polls predicate until it is true, failing after timeout seconds."""
    time_end = time.time() + timeout
    while time.time() < time_end:
        if predicate():
            return
        time.sleep(check_interval)
    raise AssertionError("Predicate not true after {}s:\n{}".format(timeout, inspect.getsource(predicate)))


def wait_until_helper_internal(predicate, *, timeout=60, lock=None, timeout_factor=1.0, check_interval=0.05):
    """Polls predicate, optionally under a lock, with a timeout scaled by timeout_factor."""
    timeout = timeout * timeout_factor
    time_end = time.time() + timeout
    while time.time() < time_end:
        if lock:
            with lock:
                if predicate():
                    return
        else:
            if predicate():
                return
        time.sleep(check_interval)
    predicate_source = "''''\n" + inspect.getsource(predicate) + "'''"
    logger.error("wait_until() failed. Predicate: {}".format(predicate_source))
    raise AssertionError("Predicate {} not true after {} seconds".format(predicate_source, timeout))


MAX_NODES = 12
PORT_MIN = 20000
PORT_RANGE = 5000


class PortSeed:
    n = None


def _seed():
    if PortSeed.n is None:
        env = os.environ.get("SPECIE_PORT_SEED")
        PortSeed.n = int(env) if env and env.lstrip("-").isdigit() else os.getpid()
    return PortSeed.n


def p2p_port(n):
    """Returns the P2P port of node n, offset by the per-run port seed."""
    assert n < MAX_NODES, f"node index {n} exceeds the per-seed port block (MAX_NODES={MAX_NODES})"
    return PORT_MIN + n + (MAX_NODES * _seed()) % (PORT_RANGE - 1 - MAX_NODES)


def rpc_port(n):
    """Returns the RPC port of node n."""
    return p2p_port(n) + PORT_RANGE


def chain_datadir_subdir(chain):
    return {"test": "testnet3", "main": "", "regtest": "regtest"}.get(chain, chain)


def get_auth_cookie(datadir, chain):
    """Reads the RPC user and password from the chain's cookie file."""
    with open(os.path.join(datadir, chain_datadir_subdir(chain), ".cookie"), "r") as f:
        user, password = f.read().split(":", 1)
    return user, password


COINBASE_MATURITY = 8

WIRE_SIG_LEN    = 7192
WIRE_PER_INPUT  = 8 + 48 + 48 + 4 + WIRE_SIG_LEN
WIRE_PER_OUTPUT = 8 + 48 + 48
WIRE_FIXED      = 1 + 1 + 1 + 8 + 8
VSIZE_REF       = WIRE_FIXED + WIRE_PER_INPUT + 2 * WIRE_PER_OUTPUT


def tx_vsize(n_in, n_out):
    """Returns the serialized size in bytes of a transaction with n_in inputs and n_out outputs."""
    return WIRE_FIXED + n_in * WIRE_PER_INPUT + n_out * WIRE_PER_OUTPUT


def realized_fee(base_fee, n_in=1, n_out=1):
    """Scales base_fee by the transaction's size relative to the reference transaction."""
    return base_fee * tx_vsize(n_in, n_out) // VSIZE_REF

CANONICAL_OWNER = "01" + "0" * 94
CANONICAL_OWNER2 = "02" + "0" * 94


def repo_root():
    return os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))


def specied_binary():
    """Returns the path of the specied binary, from SPECIED or the build directory."""
    env = os.environ.get("SPECIED")
    cand = env if env else os.path.join(repo_root(), "build", "specied")
    if not os.path.exists(cand):
        raise FileNotFoundError(f"specied not found at {cand} — build it (cmake --build build --target specied)")
    return cand


def fee_fixture_binary():
    """The fold-free congestion-test node built alongside specied."""
    return os.path.join(os.path.dirname(specied_binary()), "specied_fee_fixture")


def specie_cli_binary():
    """Returns the path of the specie-cli binary, from SPECIE_CLI or the build directory."""
    env = os.environ.get("SPECIE_CLI")
    cand = env if env else os.path.join(repo_root(), "build", "specie-cli")
    if not os.path.exists(cand):
        raise FileNotFoundError(f"specie-cli not found at {cand} — build it (cmake --build build --target specie-cli)")
    return cand


def specie_miner_binary():
    """Returns the path of the specie-miner binary, from SPECIE_MINER or the build directory."""
    env = os.environ.get("SPECIE_MINER")
    cand = env if env else os.path.join(repo_root(), "build", "specie-miner")
    if not os.path.exists(cand):
        raise FileNotFoundError(f"specie-miner not found at {cand} — build it (cmake --build build --target specie-miner)")
    return cand
