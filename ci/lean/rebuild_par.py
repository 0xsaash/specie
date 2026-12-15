#!/usr/bin/env python3
"""Recompile every Lean module downstream of ROOTMOD in parallel, with early cutoff.

Usage: rebuild_par.py [--force] [--plan]   (env: ROOTMOD, JOBS, REBUILD_CACHE, SPECIE_ROOT)
Modules whose imports are all finished compile concurrently (JOBS at a time, default 10).
A module is rebuilt only if the hash of its source or of any transitive import source differs
from its last green build; unchanged compiled interfaces are not trusted, because definitional
unfolding reaches through transitive imports.
The cache ($REBUILD_CACHE, default ~/.rebuild_cache.json) records the key and olean hash of
each green build; a missing entry is dirty. --force dirties the closure; --plan only lists it.
Scheduling stops at the first failure; running compiles finish and their verdicts print.
"""
import collections, concurrent.futures as cf, hashlib, json, os, re, subprocess, sys, threading

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal", "Specie")
OLEAN = os.path.join(ROOT, "formal", ".lake", "build", "lib", "Specie")
CACHE = os.environ.get("REBUILD_CACHE", os.path.expanduser("~/.rebuild_cache.json"))
ROOTMOD = os.environ.get("ROOTMOD", "Specie.Machines.ColBuilder")
JOBS = int(os.environ.get("JOBS", "10"))
FORCE = "--force" in sys.argv


def sha(p):
    """SHA-256 hex digest of a file, or None if it does not exist."""
    try:
        return hashlib.sha256(open(p, "rb").read()).hexdigest()
    except FileNotFoundError:
        return None


def mod_rel(m):
    """Converts a module name to its path under the source directory, without extension."""
    return m[len("Specie."):].replace(".", os.sep)


imports = {}
for dp, _, fns in os.walk(D):
    for fn in sorted(fns):
        if fn.endswith(".lean"):
            p = os.path.join(dp, fn)
            mod = "Specie." + os.path.relpath(p, D)[:-5].replace(os.sep, ".")
            imports[mod] = set(re.findall(r"^import (Specie\.[A-Za-z0-9_.]+)\s*$",
                                          open(p).read(), re.M))
assert ROOTMOD in imports, "%s not found" % ROOTMOD
rdeps = collections.defaultdict(set)
for m, ims in imports.items():
    for i in ims:
        rdeps[i].add(m)
want, stack = {ROOTMOD}, [ROOTMOD]
while stack:
    m = stack.pop()
    for d in rdeps.get(m, ()):
        if d not in want:
            want.add(d); stack.append(d)

cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
src_sha = lambda m: sha(os.path.join(D, mod_rel(m) + ".lean"))
_key = {}


def key(m):
    """Hash of a module source and the keys of all its imports, transitively."""
    if m not in _key:
        h = hashlib.sha256((src_sha(m) or "").encode())
        for i in sorted(imports.get(m, ())):
            h.update(key(i).encode())
        _key[m] = h.hexdigest()
    return _key[m]

olean_sha = lambda m: sha(os.path.join(OLEAN, mod_rel(m) + ".olean"))

print("closure of %s: %d modules, JOBS=%d%s" % (ROOTMOD, len(want), JOBS, " (FORCE)" if FORCE else ""))
if "--plan" in sys.argv:
    sys.exit(0)

lock = threading.Lock()
changed = {}
done = set()
failed = []
remaining = set(want)


def dirty(m):
    """True if the module must be rebuilt: forced, uncached, key changed, or olean missing."""
    return FORCE or m not in cache or cache[m].get("key") != key(m) or olean_sha(m) is None


def build(m):
    """Compiles one module with the single-file checker and returns its verdict."""
    rel = "Specie/%s.lean" % mod_rel(m).replace(os.sep, "/")
    before = olean_sha(m)
    r = subprocess.run([os.path.join(ROOT, "ci/lean/check1.sh"), rel], capture_output=True, text=True, cwd=ROOT)
    out = (r.stdout + r.stderr).strip().splitlines()
    verdict = next((l for l in out if l.startswith(("GREEN", "RED", "SORRY"))), "NO VERDICT")
    return m, verdict, out, before


def ready(m):
    """True once every import of the module inside the closure has finished."""
    return all((i not in want) or (i in done) for i in imports[m])


with cf.ThreadPoolExecutor(JOBS) as ex:
    running = {}
    while (remaining or running):
        if not failed:
            for m in sorted(remaining):
                if len(running) >= JOBS:
                    break
                if ready(m):
                    remaining.discard(m)
                    if dirty(m):
                        running[ex.submit(build, m)] = m
                    else:
                        changed[m] = False
                        done.add(m)
                        print("CLEAN %s (source and imports unchanged)" % m, flush=True)
        if not running:
            if remaining and not failed:
                continue
            break
        fin, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
        for f in fin:
            m = running.pop(f)
            _, verdict, out, before = f.result()
            print(verdict, flush=True)
            if verdict.startswith("GREEN"):
                after = olean_sha(m)
                changed[m] = True
                cache[m] = {"key": key(m), "olean": after}
                json.dump(cache, open(CACHE, "w"))
                done.add(m)
            else:
                failed.append(m)
                print("STOPPING: %s did not come back green; nothing after it is scheduled" % m)
                for l in out[:12]:
                    print("   %s" % l[:160])
if failed:
    sys.exit(1)
print("CLOSURE COMPLETE")
