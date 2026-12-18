#!/usr/bin/env bash
# Gate for switches annotated EXHAUSTIVE in node sources.
# Checks that (1) each annotated translation unit is compiled with -Wswitch live, (2) no
# annotated switch body has a default: branch, which would silence the missing-case warning,
# and (3) the compiler still turns -Wno-everything -Werror=switch into an error on a
# non-exhaustive switch (Clang only; other compilers skip this probe).
#
# Usage: ci/switch_tripwire.sh [build-dir]   (default: build; runs standalone or via node-gate)
set -uo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD="${1:-$ROOT/build}"

[ -f "$BUILD/compile_commands.json" ] || {
  cmake -S "$ROOT" -B "$BUILD" -DCMAKE_EXPORT_COMPILE_COMMANDS=ON >/dev/null || {
    echo "FAIL: configure"; exit 1; }
}

GUARDED="$(cd "$ROOT" && git grep -l "EXHAUSTIVE" -- 'node/src/*.cpp' 'node/src/**/*.cpp' | sort -u)"

SPECIE_GUARDED="$GUARDED" python3 - "$BUILD/compile_commands.json" <<'PY'
import json, os, sys, shlex
db = json.load(open(sys.argv[1]))
by_file = {}
for e in db:
    cmd = e.get('command') or ' '.join(e.get('arguments', []))
    by_file.setdefault(e['file'], shlex.split(cmd))

guarded = [l.strip() for l in os.environ.get('SPECIE_GUARDED', '').splitlines() if l.strip()]
if len(guarded) < 5:
    print(f"FAIL: only {len(guarded)} EXHAUSTIVE-annotated source(s) found; expected at least 5 "
          f"(node/peer_stack.cpp, rpc/node_rpc.cpp, chainstate/coin_state_commit_sink_graft.cpp, "
          f"chainstate/chainstate_manager.cpp, chainstate/block_commit.cpp). "
          f"The file list is not being produced.")
    sys.exit(1)
fail = 0
for rel in guarded:
    hits = [f for f in by_file if f.endswith('/' + rel) or f.endswith(rel)]
    if not hits:
        print(f"FAIL: {rel} carries an EXHAUSTIVE switch but is in no compile command — untested by this gate")
        fail = 1
        continue
    for f in hits:
        argv = by_file[f]
        # -w is absolute on Clang/GCC: nothing after it re-enables a warning.
        if '-w' in argv:
            print(f"FAIL: {rel} builds with -w, which disarms its EXHAUSTIVE switch "
                  f"(use ${{SPECIE_QUIET_EXCEPT_SWITCH}} or -Wswitch -Werror=switch instead of -w)")
            fail = 1
            continue
        if '-Werror=switch' not in argv:
            print(f"FAIL: {rel} carries an EXHAUSTIVE switch but does not build with -Werror=switch")
            fail = 1
            continue
        if '-Wno-everything' in argv:
            i = argv.index('-Wno-everything')
            if '-Werror=switch' not in argv[i+1:]:
                print(f"FAIL: {rel} builds with -Wno-everything and nothing re-enables -Werror=switch after it")
                fail = 1
                continue
        else:
            compiler = os.path.basename(argv[0]).lower() if argv else ''
            if 'clang' not in compiler and '-Wswitch' not in argv and '-Wall' not in argv:
                print(f"FAIL: {rel} builds with non-Clang ({compiler}) without -Wswitch or -Wall; "
                      f"-Werror=switch alone does not enable -Wswitch on GCC")
                fail = 1
                continue
print(f"switch_tripwire: {len(guarded)} annotated TU(s) checked" if not fail else "switch_tripwire: FAILED")
sys.exit(fail)
PY
rc=$?
[ $rc -eq 0 ] || exit $rc

ANNOTATED_SRC="$(cd "$ROOT" && git grep -l "EXHAUSTIVE" -- \
  'node/src/*.cpp' 'node/src/**/*.cpp' 'node/src/*.h' 'node/src/**/*.h' 'node/src/*.hpp' 'node/src/**/*.hpp' | sort -u)"
SPECIE_ANNOTATED="$ANNOTATED_SRC" SPECIE_ROOT="$ROOT" python3 - <<'PY'
import os, re, sys
root = os.environ['SPECIE_ROOT']
files = [l.strip() for l in os.environ.get('SPECIE_ANNOTATED','').splitlines() if l.strip()]
if len(files) < 3:
    print(f"FAIL: only {len(files)} EXHAUSTIVE-annotated file(s) for the no-default scan; expected >= 3 — "
          f"the annotation was renamed or the glob stopped matching (a gate that scans nothing must fail).")
    sys.exit(1)

def clean_lines(raw):
    # A code-only view (block + line comments and string/char literals stripped), 1:1 with raw line numbers,
    # so fmt "{}" placeholders and any brace-in-a-string cannot skew the brace count or hide a `default:`.
    out, in_block = [], False
    for ln in raw:
        s, i = '', 0
        while i < len(ln):
            if in_block:
                e = ln.find('*/', i)
                if e < 0: i = len(ln); continue
                in_block = False; i = e + 2; continue
            if ln.startswith('//', i): break
            if ln.startswith('/*', i): in_block = True; i += 2; continue
            c = ln[i]
            if c in '"\'':
                q = c; i += 1
                while i < len(ln):
                    if ln[i] == '\\': i += 2; continue
                    if ln[i] == q: i += 1; break
                    i += 1
                continue
            s += c; i += 1
        out.append(s)
    return out

sw_re  = re.compile(r'\bswitch\s*\(')
def_re = re.compile(r'\bdefault\s*:')
fail = checked = 0
for rel in files:
    try: raw = open(os.path.join(root, rel), encoding='utf-8', errors='replace').read().splitlines()
    except OSError as e:
        print(f"FAIL: cannot read {rel}: {e}"); fail = 1; continue
    code = clean_lines(raw)
    for j, cl in enumerate(code):
        if not sw_re.search(cl): continue                                   # a real switch (not one in a comment)
        if not any('EXHAUSTIVE' in raw[t] for t in range(max(0, j - 10), j)):
            continue                                                        # unannotated switch — legitimately free to have a default
        depth = 0; started = False; has_default = False; k = j
        while k < len(code):
            for ch in code[k]:
                if ch == '{': depth += 1; started = True
                elif ch == '}' and started: depth -= 1
            # Check for `default:` AFTER updating `started`, so a same-line `switch (x) { default: ... }` is
            # caught: on that line the `{` is only seen in the loop above, so a pre-loop check would run with
            # started == False and miss it (the opening-line default gap).
            if started and def_re.search(code[k]): has_default = True
            if started and depth == 0: break                                # back to the switch's own close
            k += 1
        checked += 1
        if has_default:
            print(f"FAIL: the EXHAUSTIVE switch at {rel}:{j+1} carries a `default:` — a default DEFEATS the "
                  f"-Wswitch missing-case enforcement the annotation exists for: a newly-added enumerator is "
                  f"swallowed by the fall-through polarity instead of breaking the build. Remove the default and "
                  f"classify every enumerator; put the fail-safe pole AFTER the closing brace (as DispositionOf does).")
            fail = 1
if checked < 7:
    print(f"FAIL: the no-default scan matched only {checked} annotated switch(es) (expected >= 7 across "
          f"block_submit_outcome.h / coin_state_commit_sink_graft.cpp / chainstate_manager.cpp / "
          f"block_commit.cpp / rpc/node_rpc.cpp). The switch<-annotation "
          f"association has regressed — the gate would silently check nothing.")
    fail = 1
print(f"switch_tripwire no-default: {checked} annotated switch body(ies) scanned, none carry a default"
      if not fail else "switch_tripwire no-default: FAILED")
sys.exit(fail)
PY
rc=$?
[ $rc -eq 0 ] || exit $rc

TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
cat > "$TMP/sw.cpp" <<'EOF'
enum class E { A, B, C };
int f(E e) { switch (e) { case E::A: return 0; case E::B: return 1; } return 2; }
EOF
probe() { "${CXX:-c++}" -c "$@" "$TMP/sw.cpp" -o /dev/null 2>&1 || true; }

if "${CXX:-c++}" --version 2>/dev/null | grep -qi clang; then
  if probe -w -Werror=switch | grep -q 'not handled in switch'; then
    echo "TRIPWIRE NOTE: '-w -Werror=switch' now fires on this toolchain — -w no longer wins."
    echo "  SPECIE_QUIET_EXCEPT_SWITCH's -Wno-everything dance may be obsolete. Re-measure and simplify."
    echo "  (Not a failure: the invariant is still enforced, just possibly over-engineered.)"
  fi

  if ! probe -Wno-everything -Werror=switch | grep -q 'error:.*not handled in switch'; then
    echo "TRIPWIRE FAIL: '-Wno-everything -Werror=switch' no longer produces an ERROR on a non-exhaustive"
    echo "  switch. SPECIE_QUIET_EXCEPT_SWITCH is silently inert and every EXHAUSTIVE switch is unguarded."
    exit 1
  fi
else
  if ! probe -Wswitch -Werror=switch | grep -qE 'error:.*not handled in switch'; then
    echo "TRIPWIRE FAIL: '-Wswitch -Werror=switch' did not produce an ERROR on a non-exhaustive switch"
    echo "  (CXX=${CXX:-c++}). EXHAUSTIVE switches are unguarded."
    exit 1
  fi
fi

echo "switch_tripwire: OK"
