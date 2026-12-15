#!/usr/bin/env python3
"""Shared machinery for the mutation runners (`ci/mutants_*.py`).

The runners differ only in what they mutate and which guard they run; everything that decides
whether a run counts as a pass lives here:
  * Exact test selection (`cargo test -- --exact <fn>`) and a nonzero executed-test count. A renamed
    or filtered-out test is NOTEST, never a pass.
  * Assertion failure vs infrastructure failure: only the named test reporting FAILED can support a
    kill. CRASHED (process died), INFRA (cargo/make could not run) and BUILDFAIL are not verdicts.
  * Every guard runs once on the unmutated tree and must be green before any mutant is scored.
  * Every expected verdict is enforced: an unreviewed survivor, an unexpected kill, or any unscored
    row fails the run. The CONTROL row only shows the harness reaches the compiled guard.
  * Provenance is kept in a run directory (`$MUTANTS_OUT` or `ci/mutants_out/<runner>/...`):
    revision, every mutation diff, every log, and `matrix.json` / `matrix.txt`.
    The mutated file must be clean at start, since `git checkout` is the restore.
"""
import datetime
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

SCORED = ("KILLED", "SURVIVED")


class HarnessError(RuntimeError):
    """Raised when the harness itself cannot produce a trustworthy result."""


def _git(args, cwd=ROOT):
    return subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True, check=True).stdout


def git_head():
    return _git(["rev-parse", "HEAD"]).strip()


EVIDENCE_PATHS = {
    "block_tx24":     ["prover/validity/src", "prover/validity/tests", "prover/validity/Cargo.toml", "prover/validity/Cargo.lock", "prover/validity/vendor", "conformance",
                       "ci/mutants_block_tx24.py", "ci/mutants_lib.py"],
    "registry_index": ["prover/validity/src", "prover/validity/tests", "prover/validity/Cargo.toml", "prover/validity/Cargo.lock", "prover/validity/vendor", "conformance",
                       "ci/mutants_registry_index.py", "ci/mutants_lib.py"],
    "requirements":   ["node/consensus", "conformance", "ci/mutants_requirements.py", "ci/mutants_lib.py"],
    "fold_step":      ["prover/fold", "prover/validity/src", "prover/validity/Cargo.toml", "prover/validity/Cargo.lock", "prover/validity/vendor", "conformance",
                       "ci/mutants_fold_step.py", "ci/mutants_lib.py"],
    "fold_release":   ["prover/fold", "prover/validity/src", "prover/validity/Cargo.toml", "prover/validity/Cargo.lock", "prover/validity/vendor", "conformance",
                       "ci/mutants_fold_release.py", "ci/mutants_lib.py"],
    "fold_bridge":    ["prover/fold", "prover/validity/src", "prover/validity/Cargo.toml", "prover/validity/Cargo.lock", "prover/validity/vendor", "conformance",
                       "ci/mutants_fold_bridge.py", "ci/mutants_lib.py"],
    "fold_wrap":      ["prover/fold", "prover/validity/src", "prover/validity/Cargo.toml", "prover/validity/Cargo.lock", "prover/validity/vendor", "conformance",
                       "ci/mutants_fold_wrap.py", "ci/mutants_lib.py"],
}


def evidence_hash(runner, commit="HEAD"):
    """Hash the git object ids of a runner's dependency paths; equal hashes mean identical trees."""
    import hashlib
    ids = [_git(["rev-parse", f"{commit}:{p}"]).strip() for p in EVIDENCE_PATHS[runner]]
    return hashlib.sha256("\n".join(ids).encode()).hexdigest()


def dirty_files():
    return [l[3:] for l in _git(["status", "--porcelain", "--untracked-files=no"]).splitlines() if l.strip()]


class RunDir:

    """One directory per run holding the revision, every mutation diff, every log and the matrix."""
    def __init__(self, runner):
        sha = git_head()
        dirty = dirty_files()
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        base = os.environ.get("MUTANTS_OUT") or os.path.join(ROOT, "ci", "mutants_out", runner)
        shard = next((a.split("=", 1)[1] if "=" in a else sys.argv[i + 1] for i, a in enumerate(sys.argv) if a == "--shard" or a.startswith("--shard=")), None)
        tag = f"-s{shard.replace('/', 'of')}" if shard else ""
        self.path = os.path.join(base, f"{stamp}-{sha[:10]}{tag}{'-dirty' if dirty else ''}")
        os.makedirs(self.path, exist_ok=True)
        gi = os.path.join(base, ".gitignore")
        if not os.path.exists(gi):
            with open(gi, "w") as f:
                f.write("*\n")
        tool = []
        for cmd in (["cargo", "--version"], ["rustc", "--version"], ["c++", "--version"], ["make", "--version"]):
            try:
                tool.append(subprocess.run(cmd, capture_output=True, text=True).stdout.splitlines()[0])
            except Exception as e:  # noqa: BLE001 — provenance only
                tool.append(f"{cmd[0]}: unavailable ({e})")
        self.write("revision.txt", "\n".join([
            f"runner: {runner}", f"head: {sha}", f"utc: {stamp}",
            "dirty (uncommitted, tracked): " + (", ".join(dirty) if dirty else "none"),
            *tool, "",
        ]))
        self.n = 0

    def write(self, name, content):
        p = os.path.join(self.path, name)
        with open(p, "w") as f:
            f.write(content)
        return p

    def slug(self, name):
        self.n += 1
        s = re.sub(r"[^A-Za-z0-9]+", "_", name).strip("_")[:48]
        return f"{self.n:02d}_{s}"


def require_clean(files):
    """Refuse to run if a file the runner will restore with git checkout has uncommitted edits."""
    rel = [os.path.relpath(f, ROOT) for f in files]
    bad = [f for f in dirty_files() if f in rel]
    if bad:
        raise HarnessError(f"mutated file(s) have uncommitted changes — commit or stash first: {', '.join(bad)}")


def mutation_diff(file):
    return _git(["diff", "--", os.path.relpath(file, ROOT)])


class TestResult:
    def __init__(self, status, detail, log, executed=0, returncode=None):
        self.status, self.detail, self.log, self.executed, self.returncode = status, detail, log, executed, returncode

    def __repr__(self):
        return f"{self.status}({self.detail})"


_SUMMARY = re.compile(r"^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored", re.M)


def named_test_status(out, test_fn):
    """Return ok/FAILED/ignored for the named test, or None if it did not run.

    rustc prints `test name ... ok` on one line when the test is silent. With --nocapture,
    prints from the test body share that line and the status word is a line of its own.
    """
    silent = re.search(r"^test " + re.escape(test_fn) + r" \.\.\. (ok|FAILED|ignored)\s*$", out, re.M)
    if silent:
        return silent.group(1)
    if re.search(r"^test " + re.escape(test_fn) + r" \.\.\.", out, re.M) is None:
        return None
    if re.search(r"^FAILED\s*$", out, re.M):
        return "FAILED"
    if re.search(r"^ok\s*$", out, re.M):
        return "ok"
    if re.search(r"^ignored\s*$", out, re.M):
        return "ignored"
    return None


def cargo_test(cwd, test_file, test_fn, log_path, timeout=None):
    """Run exactly one cargo test and classify it as PASS, FAIL, NOTEST, BUILDFAIL, CRASHED or INFRA."""
    cmd = ["cargo", "test", "--release", "--test", test_file, "--", "--exact", "--nocapture", test_fn]
    env = os.environ.copy()
    # A cached unmutated circuit would make a circuit mutant vacuous.
    env.pop("SPECIE_FOLD_CACHE_DIR", None)
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or "") + (e.stderr or "")
        with open(log_path, "w") as f:
            f.write(f"$ {' '.join(cmd)}\n[TIMEOUT after {timeout}s]\n{out}")
        return TestResult("INFRA", f"timeout {timeout}s", log_path)
    out = p.stdout + p.stderr
    with open(log_path, "w") as f:
        f.write(f"$ {' '.join(cmd)}\n[exit {p.returncode}]\n{out}")
    if re.search(r"^error(\[E\d+\])?: ", out, re.M) and ("could not compile" in out or "aborting due to" in out):
        return TestResult("BUILDFAIL", "compile error", log_path, returncode=p.returncode)
    m = _SUMMARY.search(out)
    if m is None:
        crashed = re.search(r"\(signal: \d+, SIG[A-Z]+", out) or "process didn't exit successfully" in out
        if crashed and "running " in out:
            return TestResult("CRASHED", f"test process died without a summary (exit {p.returncode})", log_path, returncode=p.returncode)
        return TestResult("INFRA", f"no harness summary (exit {p.returncode})", log_path, returncode=p.returncode)
    executed = int(m.group(2)) + int(m.group(3))
    status = named_test_status(out, test_fn)
    if executed == 0 or status is None:
        return TestResult("NOTEST", f"executed {executed}, named test {'absent' if status is None else status}",
                          log_path, executed, p.returncode)
    if status == "ignored":
        return TestResult("NOTEST", "named test ignored", log_path, executed, p.returncode)
    if status == "ok" and m.group(1) == "ok" and p.returncode == 0:
        return TestResult("PASS", f"{executed} executed", log_path, executed, p.returncode)
    if status == "FAILED":
        return TestResult("FAIL", "named test FAILED (assertion/panic)", log_path, executed, p.returncode)
    return TestResult("INFRA", f"inconsistent harness output (exit {p.returncode})", log_path, executed, p.returncode)


_MAKE_COUNTS = (
    re.compile(r"(\d+) passed, (\d+) failed"),
    re.compile(r"(\d+) checks passed, (\d+) failed"),
    re.compile(r"\*\*\* (\d+) failures? (?:is|are) detected"),
    re.compile(r"\*\*\* No errors detected"),
)


def make_target(cwd, target, log_path, timeout=None):
    """Run one make target and classify it like `cargo_test` from its harness summary."""
    cmd = ["make", target]
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return TestResult("INFRA", f"timeout {timeout}s", log_path)
    out = p.stdout + p.stderr
    with open(log_path, "w") as f:
        f.write(f"$ {' '.join(cmd)}\n[exit {p.returncode}]\n{out}")
    passed = failed = None
    for rx in _MAKE_COUNTS:
        m = rx.search(out)
        if m:
            if rx.pattern.startswith(r"\*\*\* (\d+)"):
                passed, failed = 1, int(m.group(1))
            elif "No errors" in rx.pattern:
                passed, failed = 1, 0
            else:
                passed, failed = int(m.group(1)), int(m.group(2))
            break
    if passed is None:
        if re.search(r"^[^\n]*\.(?:cpp|hpp|h):\d+:\d+: (?:fatal )?error:", out, re.M) or "ld: " in out or "undefined reference" in out:
            return TestResult("BUILDFAIL", f"compiler/linker error, exit {p.returncode}", log_path, returncode=p.returncode)
        if p.returncode != 0:
            return TestResult("CRASHED", f"harness died without a summary, exit {p.returncode}", log_path, returncode=p.returncode)
        return TestResult("INFRA", "exit 0 but no harness summary", log_path, returncode=p.returncode)
    if passed + failed == 0:
        return TestResult("NOTEST", "0 checks executed", log_path, 0, p.returncode)
    if failed == 0 and p.returncode == 0:
        return TestResult("PASS", f"{passed} checks", log_path, passed, p.returncode)
    if failed > 0:
        return TestResult("FAIL", f"{failed} check(s) failed", log_path, passed + failed, p.returncode)
    return TestResult("INFRA", f"0 failed but exit {p.returncode}", log_path, passed, p.returncode)


def expected_verdict(exp):
    """Return the verdict an expected-result string commits to: its first token."""
    tok = exp.strip().split()[0].strip("—-:(,.")
    return tok if tok.startswith("covered:") or tok == "defensive" else tok.upper()


def baseline(label, run_fn, run_dir):
    """Run a guard on the unmutated tree; it must PASS, else raise HarnessError."""
    r = run_fn(os.path.join(run_dir.path, f"00_baseline_{re.sub(r'[^A-Za-z0-9]+', '_', label)}.log"))
    print(f"  baseline {label:60} -> {r.status} ({r.detail})", flush=True)
    if r.status != "PASS":
        raise HarnessError(f"baseline {label} is {r.status} on the unmutated tree ({r.detail}; log {r.log}) — "
                           f"a mutant cannot be scored against a guard that does not pass without it")
    return r



# Token a negative test prints when a forged input was accepted; the only basis for a kill.
KILL_EVIDENCE = "MUTATION-KILL-EVIDENCE"
GUARD_ERR = "GUARD-ERR"

def guard_fail_verdict(guard, broken_marker=None, broken_detail="the guard's positive baseline failed"):
    """Classify a failed guard as KILLED, BROKEN-COMPLETENESS or GUARD-ERR from its log."""
    log = open(guard.log, errors="replace").read()
    if KILL_EVIDENCE in log:
        return "KILLED", guard.detail
    if broken_marker and broken_marker in log:
        return "BROKEN-COMPLETENESS", broken_detail
    return GUARD_ERR, "the guard failed WITHOUT kill evidence (no forged input was shown ACCEPTED) — a harness error, not a verdict"


def select_rows(mutants, argv):
    """Select rows by name-substring filters and `--shard i/n`; CONTROL is always kept."""
    filts, shard = [], None
    args = list(argv[1:])
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--shard":
            k, n = args[i + 1].split("/"); shard = (int(k), int(n)); i += 2; continue
        if a.startswith("--shard="):
            k, n = a.split("=", 1)[1].split("/"); shard = (int(k), int(n)); i += 1; continue
        filts.append(a); i += 1
    rows = [m for m in mutants
            if not filts or m[0].startswith("CONTROL") or any(f.lower() in m[0].lower() for f in filts)]
    if shard:
        k, n = shard
        assert 1 <= k <= n, f"--shard {k}/{n}: shard index out of range"
        body = [m for m in rows if not m[0].startswith("CONTROL")]
        keep = {m[0] for j, m in enumerate(body) if j % n == k - 1}
        rows = [m for m in rows if m[0].startswith("CONTROL") or m[0] in keep]
        print(f"  shard {k}/{n}: {len(rows) - 1} row(s) + CONTROL", flush=True)
    return rows

def finalize(runner, rows, run_dir, title, expected_rows=None):
    """Write matrix.json/matrix.txt and return a nonzero exit code if any row is unscored or unexpected."""
    lines = [f"==== {title} ====", f"run dir: {run_dir.path}"]
    if expected_rows is not None:
        ran = {r["name"] for r in rows}
        not_run = [n for n in expected_rows if n not in ran]
        if not_run:
            lines.append(f"SUBSET RUN: {len(rows)} of {len(expected_rows)} rows executed — {len(not_run)} not run in this invocation "
                         f"(not complete evidence on its own): " + "; ".join(n[:40] for n in not_run))
    problems = []
    for i, r in enumerate(rows):
        want = expected_verdict(r["expected"])
        lines.append(f"{r['name'][:60]:60} {r['verdict']:22} expected: {want}")
        if r["verdict"] not in SCORED and not r["verdict"].startswith("covered:") and r["verdict"] != "defensive":
            problems.append(f"{r['name']}: {r['verdict']} ({r.get('detail', '')}) — not a verdict; see {', '.join(r.get('logs', []))}")
        elif r["verdict"] != want:
            kind = "UNREVIEWED SURVIVOR" if r["verdict"] == "SURVIVED" else "UNEXPECTED VERDICT"
            problems.append(f"{r['name']}: {kind} — got {r['verdict']}, expected {want}")
        if r["name"].startswith("CONTROL") and r["verdict"] != "KILLED":
            problems.insert(0, f"CONTROL did not KILL ({r['verdict']}) — the harness is not reaching the compiled guard; nothing below is trustworthy")
    lines.append("")
    if problems:
        lines.append(f"FAIL — {len(problems)} problem(s):")
        lines.extend(f"  !! {p}" for p in problems)
    else:
        lines.append(f"PASS — CONTROL killed (validates the harness reaches the guard, nothing else); all {len(rows)} rows match their expected verdicts.")
    text = "\n".join(lines) + "\n"
    print("\n" + text)
    run_dir.write("matrix.txt", text)
    run_dir.write("matrix.json", json.dumps({"runner": runner, "head": git_head(), "evidence_hash": evidence_hash(runner), "rows": rows, "problems": problems,
                                             "expected_rows": expected_rows, "subset": expected_rows is not None and len(rows) < len(expected_rows)}, indent=2))
    return 1 if problems else 0


def main_guard(fn):
    """Run a runner's main and turn HarnessError into exit code 2."""
    try:
        return fn()
    except HarnessError as e:
        print(f"\n!! HARNESS ERROR: {e}", file=sys.stderr)
        return 2


def selftest():
    """Check the verdict classifier: a failed guard is KILLED only with the evidence token."""
    import tempfile
    from types import SimpleNamespace
    cases = [
        ("thread 'x' panicked at t.rs:1:1:\nMUTATION-KILL-EVIDENCE: the forged input was ACCEPTED — weld 6", None, "KILLED"),
        ("thread 'x' panicked at testkit.rs:2010:9:\nPI-WELD GATE: 2 unbound component public input(s):", "positive baseline", GUARD_ERR),
        ("thread 'x' panicked at t.rs:9:9:\nharness: the register builder refused to build (not a weld verdict)", None, GUARD_ERR),
        ("expected outcome 'witness-conflict (copy-constraint weld)', got 'UNEXPECTED-PANIC' — UnexpectedPanic(\"not a bool\")", None, GUARD_ERR),
        ("the honest, fully-matched burn+release MUST prove (positive baseline)", "positive baseline", "BROKEN-COMPLETENESS"),
        ("the honest, fully-matched burn+release MUST prove (positive baseline)", None, GUARD_ERR),
    ]
    for text, marker, want in cases:
        with tempfile.NamedTemporaryFile("w", suffix=".log", delete=False) as f:
            f.write(text)
        got, _ = guard_fail_verdict(SimpleNamespace(log=f.name, detail="d"), broken_marker=marker)
        os.unlink(f.name)
        assert got == want, f"guard_fail_verdict: {text[:60]!r} -> {got}, expected {want}"
    assert named_test_status("test foo ... ok\n", "foo") == "ok"
    assert named_test_status("test foo ... 1000-tx block 0: trace\nok\n", "foo") == "ok"
    assert named_test_status("test foo ... panic\nFAILED\n", "foo") == "FAILED"
    assert named_test_status("test bar ... ok\n", "foo") is None
    print(f"mutants_lib selftest: {len(cases)} verdict cases ok; named_test_status 4 cases ok")


if __name__ == "__main__":
    selftest()
