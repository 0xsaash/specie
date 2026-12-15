#!/usr/bin/env bash
# Verify the factual claims in a handoff brief against the source tree.
#
# Usage: ci/check_brief_claims.sh <brief.md> [more.md ...]
# Checks cited commits exist, pinned 40-hex content hashes still match the cited file, file:line
# citations resolve, and cited symbols appear in the tree. Exit 1 if any claim is stale.
# file:line citations are reported as fragile even when correct; cite the construct instead.
# Set PEER_REPO to search a second checkout as well.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
[ $# -ge 1 ] || { echo "usage: $0 <brief.md> [...]"; exit 2; }

PEER="${PEER_REPO:-}"
python3 - "$ROOT" "$PEER" "$@" <<'PY'
import os, re, subprocess, sys
root, peer, briefs = sys.argv[1], sys.argv[2], sys.argv[3:]
roots = [root]
if peer and os.path.isdir(peer) and os.path.realpath(peer) != os.path.realpath(root):
    roots.append(peer)
def sh_in(r, *a):
    try: return subprocess.run(a, cwd=r, capture_output=True, text=True).stdout.strip()
    except Exception: return ""
def sh(*a):                      # first tree that answers
    for r in roots:
        out = sh_in(r, *a)
        if out: return out
    return ""
def commit_exists(sha):          # in EITHER repo
    return any(subprocess.run(["git","cat-file","-e",sha+"^{commit}"], cwd=r,
                              capture_output=True).returncode == 0 for r in roots)
def sym_exists(n):
    #
    # WHAT THIS IS, PRECISELY: SYMBOL PRESENCE, not declaration existence. `git grep` matches the name
    # anywhere in those files — a comment, a docstring, a string literal, a reference in another module's
    # prose — so a hit means "this name appears in code somewhere", NOT "a declaration by this name exists".
    # A name that survives only inside a comment still passes. The fabricated-name control shows the check
    # rejects a name that appears NOWHERE; it does not show the check verifies declarations. Closing that gap
    # would need the Lean environment (or a parser), not a grep.
    return any(sh_in(r, "git", "grep", "-l", n, "--", "*.rs", "*.cpp", "*.hpp", "*.h", "*.toml", "*.json",
                     "*.lean")
               for r in roots)
SKIP_DIRS = {".git", "target", "node_modules", "worktrees"}
def find_all(name):
  """every file whose repo-relative path ends with `name` — a bare basename, or a path suffix if the
  citation carried directories. Matching the SUFFIX is what makes a cited `prover/validity/src/tx_wire.rs`
  resolve to that file and not to `prover/validity/tests/tx_wire.rs`."""
  want = name.lstrip("./"); hits = []
  for base in roots:
    for d, subdirs, fs in os.walk(base):
        subdirs[:] = [x for x in subdirs if x not in SKIP_DIRS]
        for f in fs:
            full = os.path.join(d, f)
            rel = os.path.relpath(full, base)
            if rel == want or rel.endswith(os.sep + want) or ("/" not in want and f == want):
                hits.append(full)
  return sorted(hits)
def find(name):
  """Resolve a citation only when it names exactly one file."""
  hits = find_all(name)
  return hits[0] if len(hits) == 1 else None

bad = frag = 0
for b in briefs:
    if not os.path.exists(b):
        # An UNEXPANDED glob is not a stale claim: bash passes `dir/*.md` through literally when nothing
        # matches, and the gate globs two brief dirs. Failing there would be a red with no defect behind it,
        # which is how a gate loses credibility. Say it and move on; a real missing FILE still fails.
        if "*" in b: print(f"  (no briefs matched {b})"); continue
        print(f"  MISSING BRIEF {b}"); bad += 1; continue
    print(f"== {os.path.basename(b)} ==")
    txt = open(b, errors="ignore").read()

    CTX = re.compile(r'\b(commit|landed|revision|pushed|merged|cherry-pick|HEAD|checked out|as of)\b', re.I)
    cands = set()
    for line in txt.splitlines():
        if CTX.search(line): cands.update(re.findall(r'`([0-9a-f]{7,40})`', line))
    declared_shas = set()
    for m in re.findall(r'<!--\s*brief-commits-not-in-repo:([^>]*?)-->', txt):
        for entry in m.split(","):
            declared_shas.update(re.findall(r'[0-9a-f]{7,40}', entry.split("(")[0]))
    for sha in sorted(cands):
        if len(sha) == 40: continue                      # handled as a blob hash below
        if sha in declared_shas: continue
        if not commit_exists(sha):
            print(f"  UNKNOWN COMMIT   {sha} (in neither repo)"); bad += 1

    # 2. a filename + a 40-hex on the same line = a pinned content hash: re-derive it
    for line in txt.splitlines():
        hs = re.findall(r'\b[0-9a-f]{40}\b', line)
        fs = re.findall(r'((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+\.(?:hpp|cpp|rs|json|tsv|bin)|\bVERSION\b)', line)
        if not (hs and fs): continue
        p = find(fs[0])
        if not p:
            n_hits = len(find_all(fs[0]))
            kind = f"AMBIGUOUS ({n_hits} copies; cite the path)" if n_hits > 1 else "not found"
            print(f"  UNRESOLVED FILE  {fs[0]} (hash cited) — {kind}"); bad += 1; continue
        cur = sh_in(os.path.dirname(p), "git", "hash-object", p)
        if cur and cur != hs[0]:
            print(f"  STALE HASH       {fs[0]}  brief={hs[0][:12]}  now={cur[:12]}"); bad += 1

    # 3. file:line citations — verify AND flag as fragile
    for ref in sorted(set(re.findall(r'((?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+\.(?:cpp|hpp|rs|tsv)):(\d+)', txt))):
        p = find(ref[0])
        if not p:
            n_hits = len(find_all(ref[0]))
            kind = f"AMBIGUOUS ({n_hits} copies; cite the path)" if n_hits > 1 else "not found"
            print(f"  UNRESOLVED FILE  {ref[0]}:{ref[1]} — {kind}"); bad += 1; continue
        n = len(open(p, errors="ignore").readlines())
        if int(ref[1]) > n:
            print(f"  BAD LINE REF     {ref[0]}:{ref[1]} (file has {n} lines)"); bad += 1
        else:
            print(f"  fragile          {ref[0]}:{ref[1]} — prefer citing the construct, line refs rot"); frag += 1

    declared = set()
    for m in re.findall(r'<!--\s*brief-symbols-not-in-code:([^>]*?)-->', txt):
        for entry in m.split(","):
            head = entry.split("(")[0]
            declared.update(re.findall(r'[A-Za-z_][A-Za-z0-9_:]{2,}', head))
    syms = set(re.findall(r'`([A-Z][A-Za-z0-9_]*::[a-z_][A-Za-z0-9_]*)\(?\)?`', txt)) | \
           set(re.findall(r'`([A-Z][A-Za-z0-9_]{3,})`', txt))
    for sym in sorted(syms):
        needle = sym.split("::")[0]
        if needle in declared or sym in declared: continue
        if not sym_exists(needle):
            print(f"  UNKNOWN SYMBOL   {sym} — not found in the tree (phantom citation?)"); bad += 1

print(f"\n  {bad} stale/unknown claim(s), {frag} fragile line-ref(s)")
sys.exit(1 if bad else 0)
PY
rc=$?
[ $rc -eq 0 ] && echo "==== brief claims: VERIFIED ====" || echo "==== brief claims: STALE CLAIMS FOUND ===="
exit $rc
