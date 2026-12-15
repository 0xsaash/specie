#!/usr/bin/env bash
# Checks that artifacts cited by the specs exist in the tree.
# For both the data-structures spec and the wallet spec, every cited source file, test pointer
# (module::function), Make target and wallet C-ABI symbol must resolve to a tracked file, a test
# function, a Makefile rule or a declaration in the wallet ABI header.
# spec_lint.sh checks values; this gate checks that cited artifacts exist. Blindness guards fail
# the run if too few references are found, and negative controls confirm each check can fire.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

python3 - "$ROOT" <<'PY'
import os, re, subprocess, sys
root = sys.argv[1]
SPECS = [("docs/spec/specie-data-structures-spec.tex", 25),   # (path, min \path{} refs — blindness guard)
         ("docs/spec/specie-wallet-spec.tex", 0)]              # the wallet spec cites with \texttt{}, see min_file_refs below
WALLET_ABI_HEADER = "wallet/core/include/specie/wallet/specie_wallet.h"

# Only files in this checkout's tracked source can support a spec citation.
# Walking the workspace also finds other worktrees and generated build files.
tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode().split("\0")
all_paths = {os.path.normpath(p) for p in tracked if p and os.path.isfile(os.path.join(root, p))}
all_bases = {os.path.basename(p) for p in all_paths}

# ---- collect \path{...} and \texttt{...} tokens, unescaping LaTeX ----
def unesc(s):
    for a, b in [(r"\_", "_"), (r"\%", "%"), (r"\#", "#"), (r"\&", "&"), (r"\$", "$"), (r"\{", "{"), (r"\}", "}")]:
        s = s.replace(a, b)
    return s.strip()
def tokens(spec):
    path_toks = {unesc(m.group(1)) for m in re.finditer(r"\\path\{([^{}]*)\}", spec)}
    toks = sorted(path_toks | {unesc(m.group(1)) for m in re.finditer(r"\\texttt\{([^{}]*)\}", spec)})
    return path_toks, toks

FILE_EXT = (".rs", ".hpp", ".h", ".cpp", ".json", ".sh", ".py", ".md", ".tex", ".bin")
DIR_PREFIX = ("conformance/", "prover/validity/", "node/consensus/", "node/src/", "wallet/", "node/test/", "cmake/",
              "prover/fold/", "ci/", "docs/")
TEST_DIRS = ("prover/validity/tests", "prover/fold/specie-fold/tests")

def file_ok(t):
    path = os.path.normpath(t)
    if os.path.isdir(os.path.join(root, path)):
        return True
    if path in all_paths:
        return True
    # Path-qualified citations must resolve at that path.
    if "/" in t:
        return False
    return os.path.basename(t) in all_bases

def sym_in(relpath, sym):
    body = open(os.path.join(root, relpath), encoding="utf-8", errors="ignore").read()
    return re.search(r"\b" + re.escape(sym) + r"\b", body) is not None

def check(toks, path_toks=frozenset()):
    fails = []
    checked = {"file": 0, "test": 0, "make": 0, "abi": 0}
    for t in toks:
        if "*" in t:          # a glob in prose (e.g. conformance/*.json) — not a literal reference
            continue
        if t.endswith("/"):   # a directory reference
            if os.path.isdir(os.path.join(root, t.rstrip("/"))):
                continue
            fails.append(f"(1) directory reference '{t}' does not exist"); continue

        # (4) wallet C-ABI symbol: specie_xxx(...) must be declared in the wallet ABI header
        m = re.match(r"^(specie_[a-z0-9_]+)\s*\(", t)
        if m:
            checked["abi"] += 1
            if not sym_in(WALLET_ABI_HEADER, m.group(1)):
                fails.append(f"(4) ABI symbol '{m.group(1)}' (cited as '{t}') is not declared in {WALLET_ABI_HEADER}")
            continue
        # (3) make target
        m = re.match(r"^make ([a-z][a-z0-9-]+)$", t)
        if m:
            checked["make"] += 1
            tgt = m.group(1)
            hit = any(os.path.basename(p) == "Makefile" and
                      re.search(r"(?m)^" + re.escape(tgt) + r":", open(os.path.join(root, p), encoding="utf-8", errors="ignore").read())
                      for p in all_paths)
            if not hit:
                fails.append(f"(3) make target '{tgt}' has no rule in any Makefile")
            continue

        if "::" in t:
            head, *rest = t.split("::")
            # (1b) file + symbol path: prover/validity/src/foo.rs::mod::fn or node/consensus/foo.hpp::sym
            if head.endswith(FILE_EXT):
                checked["file"] += 1
                if not file_ok(head):
                    fails.append(f"(1) file reference '{head}' (in '{t}') does not exist")
                elif os.path.normpath(head) in all_paths and not sym_in(os.path.normpath(head), rest[-1]):
                    fails.append(f"(2) '{t}': {head} has no symbol `{rest[-1]}`")
                continue
            # (2) test pointer  module::fn  (lowercase snake head ⇒ a test module, not a C++/Rust TYPE ref)
            if re.match(r"^[a-z][a-z0-9_]*$", head) and re.match(r"^[a-z][a-z0-9_]*$", rest[-1]):
                checked["test"] += 1
                mod, fn = head, rest[-1]
                modpath = next((os.path.normpath(os.path.join(d, f"{mod}.rs")) for d in TEST_DIRS
                                if os.path.normpath(os.path.join(d, f"{mod}.rs")) in all_paths), None)
                if modpath is None:
                    fails.append(f"(2) test pointer '{t}': no test module {mod}.rs under {'/'.join(TEST_DIRS)}")
                elif f"fn {fn}" not in open(os.path.join(root, modpath), encoding="utf-8", errors="ignore").read():
                    fails.append(f"(2) test pointer '{t}': {modpath} has no `fn {fn}`")
            # else: uppercase head (Reject::…, p3_field::…) — a TYPE ref, not a pointer; skip
            continue

        # (1) plain file reference
        if t.endswith(FILE_EXT) or (("/" in t) and t.startswith(DIR_PREFIX)):
            checked["file"] += 1
            if t in path_toks and "/" not in t and t.endswith(".json"):
                ok = os.path.isfile(os.path.join(root, "conformance", t))
            else:
                ok = file_ok(t)
            if not ok:
                fails.append(f"(1) file reference '{t}' does not exist")
    return fails, checked

fails = []; checked = {"file": 0, "test": 0, "make": 0, "abi": 0}; n_path = 0
for spec_path, min_path_refs in SPECS:
    spec = open(os.path.join(root, spec_path), encoding="utf-8").read()
    path_toks, toks = tokens(spec)
    f, c = check(toks, path_toks)
    fails += [f"{os.path.basename(spec_path)}: {x}" for x in f]
    for k in checked: checked[k] += c[k]
    n_path += len(path_toks)
    if len(path_toks) < min_path_refs:
        fails.append(f"{spec_path}: only {len(path_toks)} path references found; the path scan may be blind")
    if "wallet" in spec_path and (c["file"] < 2 or c["abi"] < 5):
        fails.append(f"{spec_path}: only {c['file']} file refs / {c['abi']} ABI refs found; the wallet scan may be blind")

# ---- NEGATIVE CONTROLS: the gate must FIRE on each defect class (else it is vacuous) ----
def must_fire(desc, extra):
    if not check([extra])[0]:
        print(f"  NEGATIVE-CONTROL VACUOUS: {desc} did not trip the gate"); return False
    return True
nc = True
nc &= must_fire("phantom file", "prover/validity/tests/zz_phantom_ref.rs")
assert "ledger.hpp" in all_bases and "ci/ledger.hpp" not in all_paths
nc &= must_fire("wrong directory, live basename", "ci/ledger.hpp")
nc &= must_fire("phantom test module", "zz_fake_module::zz_fn")
nc &= must_fire("phantom make target", "make zz-fake-target")
nc &= must_fire("phantom wallet ABI symbol", "specie_xmss_phantom(handle)")
assert sym_in(WALLET_ABI_HEADER, "specie_xmss_keygen")  # the positive control: a real symbol passes
assert not check(["specie_xmss_keygen(seed, out_root, out_handle)"])[0]

if fails or not nc:
    print("SPEC-REFS FAILED:")
    for f in fails:
        print("  " + f)
    if not nc:
        print("  (a negative control did not fire — the gate is vacuous; fix the check)")
    sys.exit(1)

print("SPEC-REFS: every file / test-pointer / make-target / wallet-ABI symbol both specs cite resolves to a real artifact ✓")
print("  checked (both specs): %d path refs, %d file refs, %d test pointers, %d make targets, %d wallet ABI symbols" %
      (n_path, checked["file"], checked["test"], checked["make"], checked["abi"]))
print("  negative controls: all 5 checks tripped the gate ✓")
PY
