"""Runs the paper's history theorem on the fixture used by the reference-tip audit.

Rebuilds the audit's fixture modules from the validation lane script, compiles the paper's checks
and local history theorem against them, then runs a driver and requires the three expected
height-130 application lines. A missing line or a failing build is an error.

Usage: check-height130.py ROOT           (ROOT: evidence checkout with its Lean library built)
       check-height130.py --extend-driver FILE   (add the application to the reference-tip driver)
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import textwrap

PAPER = Path(__file__).resolve().parent
EXPECTED = {"paper: joint block constraints, layouts and public bindings supplied at height 130",
            "paper: local history theorem applied at height 130",
            "paper: native checks, ring materialization and five nonzero conditions supplied at height 130"}


def shell_array(lane, name):
    return re.search(rf"^{name}=\(\n(.*?)\n\)", lane, re.M | re.S)[1].split()


def fixture_modules(root, lane):
    """Yields (module name, source) for each fixture module named in the lane script."""
    prelude = re.search(r"sed -i '1i (import [^']+)'", lane)[1].replace(r"\n", "\n")
    previous = None
    standalone = set(shell_array(lane, "SPLICE_NOMAIN"))
    for index, path in enumerate(shell_array(lane, "SOURCES")):
        if path == '"$DATA"':
            path = "formal/instances/RefChainChain130.lean"
        lines = (root / path).read_text().splitlines()
        if index:
            lines = [line for line in lines if not line.startswith(("import ", "set_option "))]
        if path in standalone:
            lines = [line for line in lines if not line.startswith(("def main : IO Unit :=", "/-- `--run` looks for `main`"))]
        name = "PaperFixture130" if path.endswith("/RefChainCompleteTip.lean") else "Paper" + Path(path).stem
        if index == 0:
            prefix = prelude
        else:
            prefix = f"import {previous}\nset_option maxRecDepth 4000000\nset_option maxHeartbeats 4000000\nset_option linter.unusedVariables false"
        yield name, prefix + "\n" + "\n".join(lines) + "\n"
        previous = name


def extend_driver(driver):
    """Inserts the local history application into the reference driver source."""
    marker = '                                    IO.eprintln "  ####  chained_to_tip APPLIED"'
    if driver.count(marker) != 1:
        raise ValueError("the reference driver's checked application has changed")
    fragment = (PAPER / "history-tip130.lean").read_text().strip()
    # `/-!` is a module docstring and would close the surrounding `def`.
    if fragment.startswith("/-!"):
        fragment = "/-" + fragment[3:]
    local = textwrap.indent(fragment, " " * 36)
    return driver.replace(marker, marker + "\n" + local)


def driver_source(lane):
    """Builds the Lean driver program that applies the history theorem at height 130."""
    driver = lane.split("<<'EOF_DRIVER'\n", 1)[1].split("\nEOF_DRIVER", 1)[0]
    ns = "namespace Specie.RefChainUniform\n"
    uniform = driver.split(ns, 1)[1]
    helpers = uniform.split("def main129V ", 1)[0]
    application = uniform[uniform.index("def main93 "):uniform.index("end Specie.RefChainUniform")]
    application = extend_driver(application)
    return ("import PaperFixture130\nimport PaperHistory\nimport PaperChecks\n"
            "set_option maxRecDepth 4000000\nset_option maxHeartbeats 4000000\n" +
            ns + helpers + application + "\nend Specie.RefChainUniform\n"
            "def main : IO Unit := Specie.RefChainUniform.main93\n")


def run(root, work):
    """Compiles the fixture and paper modules in `work`, runs the driver, checks its output."""
    formal = root / "formal"
    lane = (root / "ci/lean/validate_refchain_tip.sh").read_text()
    env = os.environ.copy()
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
    env.update(LEAN_PATH=str(work) + os.pathsep + lake_path, FULL_SWEEP="1")
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=formal, text=True).strip()

    def compile_module(name, source):
        path = work / (name + ".lean")
        print(f"Checking {name}", flush=True)
        path.write_text(source)
        subprocess.run([lean, "--root=" + str(work), "-j1", "--tstack=131072", "-o",
                        str(path.with_suffix(".olean")), str(path)], cwd=formal, env=env, check=True)

    for name, source in fixture_modules(root, lane):
        compile_module(name, source)
    compile_module("PaperChecks", (PAPER / "fixture-checks.lean").read_text())
    compile_module("PaperHistory", (PAPER / "history-local.lean").read_text())
    driver = work / "CheckHistory.lean"
    driver.write_text(driver_source(lane))
    with subprocess.Popen([lean, "-j1", "--tstack=131072", "--run", str(driver)], cwd=formal,
                          env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as proc:
        pending = EXPECTED.copy()
        for line in proc.stdout:
            print(line, end="", flush=True)
            pending.discard(line.strip())
        if proc.wait() or pending:
            raise SystemExit(f"missing or failed height-130 application: {pending}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("root", nargs="?", type=Path, help="evidence checkout with its Lean library built")
    mode.add_argument("--extend-driver", type=Path, help="add the application to the scheduled reference-tip driver")
    args = parser.parse_args()
    if args.extend_driver:
        args.extend_driver.write_text(extend_driver(args.extend_driver.read_text()))
    else:
        with tempfile.TemporaryDirectory(prefix="specie-history-") as temporary:
            run(args.root.resolve(), Path(temporary))
