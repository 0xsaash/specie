#!/usr/bin/env python3
# Copyright (c) 2026 The Specie developers
# Distributed under the MIT software license.
"""Discover and run the specied functional tests.

  python3 node/test/functional/test_runner.py               # standard set, excludes soaks
  python3 node/test/functional/test_runner.py --extended    # everything, incl. *_soak.py tests
  python3 node/test/functional/test_runner.py feature_mining.py   # run the named tests only

Each test is a standalone script that starts its own specied processes. It runs in a subprocess
with its own port seed, so one crash cannot take down the runner. A test passes only if it exits 0
and prints its "PASS  " line. The runner exits non-zero if any test fails. If SPECIE_PORT_SEED is
set, the tests use consecutive seeds from it; otherwise a free random base is picked. The standard set excludes the slow *_soak.py tests; --extended runs the full suite.
"""
import glob
import os
import random
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


# Deferred by name: ASERT testnet mining can take very long, the aggregate-proof test needs
# the production fold verifier, which only the extended lane builds, and the parent base-fee
# correspondence mines two blocks of over 600 KB (about 11 minutes).
_EXTENDED_NAMED = {"feature_testnet_asert.py", "p2p_aggproof_consensus.py",
                   "feature_basefee_parent_correspondence.py"}

# Soaks forced into the standard set. This is the only test that kills the real specied
# with SIGKILL and checks its startup recovery, so it must not run only on request.
_STANDARD_NAMED = {"feature_crash_recovery_soak.py"}


def is_extended(name):
    """Returns True if the named test belongs only to the extended lane."""
    if name in _STANDARD_NAMED:
        return False
    return name.endswith("_soak.py") or name in _EXTENDED_NAMED


def discover(extended=False):
    """Lists the test file names to run; the standard set omits extended-lane tests."""
    tests = (glob.glob(os.path.join(HERE, "feature_*.py"))
             + glob.glob(os.path.join(HERE, "p2p_*.py"))
             + glob.glob(os.path.join(HERE, "rpc_*.py"))
             + glob.glob(os.path.join(HERE, "mempool_*.py"))
             + glob.glob(os.path.join(HERE, "interface_*.py")))
    names = sorted(os.path.basename(t) for t in tests)
    return names if extended else [n for n in names if not is_extended(n)]



def _port_free(port):
    import socket
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sk:
        try:
            sk.bind(("127.0.0.1", port))
            return True
        except OSError:
            return False


def _pick_free_port_seed_base(n_tests, probe_nodes=5, attempts=40):
    from test_framework.util import MAX_NODES, p2p_port, rpc_port, PortSeed
    saved = PortSeed.n
    try:
        for _ in range(attempts):
            base = random.randrange(1, 4987)
            ok = True
            for idx in range(n_tests):
                PortSeed.n = base + idx
                for node in range(min(probe_nodes, MAX_NODES)):
                    if not _port_free(p2p_port(node)) or not _port_free(rpc_port(node)):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return base
        print("  NOTE: no fully-free port range found after "
              f"{attempts} attempts — falling back to a random base (expect bind flakes)")
        return random.randrange(1, 4987)
    finally:
        PortSeed.n = saved


def main():
    """Runs the selected tests, prints a pass/fail summary and exits non-zero on any failure."""
    args = sys.argv[1:]
    extended = "--extended" in args
    named = [a for a in args if not a.startswith("--")]
    selected = named or discover(extended=extended)
    if not named:
        n_ext = len(discover(extended=True)) - len(discover(extended=False))
        if extended:
            print(f"running EXTENDED set (all {len(selected)} tests, incl. {n_ext} soak(s))")
        else:
            print(f"running STANDARD set ({len(selected)} tests); {n_ext} soak(s) deferred to --extended")
    env_seed = os.environ.get("SPECIE_PORT_SEED", "")
    if env_seed.isdigit():
        port_seed_base = int(env_seed)
    else:
        port_seed_base = _pick_free_port_seed_base(len(selected))
    results = []
    for idx, name in enumerate(selected):
        path = os.path.join(HERE, name)
        if not os.path.exists(path):
            print(f"  SKIP  {name} (not found)")
            continue
        start = time.time()
        env = dict(os.environ, SPECIE_PORT_SEED=str(port_seed_base + idx))
        proc = subprocess.Popen([sys.executable, path], cwd=HERE, env=env,
                                stdout=subprocess.PIPE, text=True, errors="replace")
        saw_pass = False
        for line in proc.stdout:
            sys.stdout.write(line)
            if line.startswith("PASS  "):
                saw_pass = True
        rc = proc.wait()
        if rc == 0 and not saw_pass:
            print(f"  {name} exited 0 without printing a PASS line: counted as a failure")
        results.append((name, rc == 0 and saw_pass, time.time() - start))

    print("\n=== functional test results ===")
    npass = sum(1 for _, ok, _ in results if ok)
    for name, ok, dt in results:
        print(f"  {'PASS' if ok else 'FAIL'}  {name}  ({dt:.1f}s)")
    print(f"{npass}/{len(results)} passed")
    sys.exit(0 if results and npass == len(results) else 1)


if __name__ == "__main__":
    main()
