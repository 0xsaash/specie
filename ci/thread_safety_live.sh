#!/usr/bin/env bash
# Guards the compile-time proof that cs_main-guarded state is accessed under the lock.
# Fails if the global -Werror=thread-safety option is removed from the build files, if a
# COMPILE_OPTIONS string pairs -w with a thread-safety flag (-w wins and silently disables the
# analysis), or if a guarded chainstate source file is compiled with -w.
# On Clang it also compiles a known guarded-by violation and requires the flag to reject it.
# Run standalone or via ci/node-gate.sh.
set -uo pipefail
cd "$(dirname "$0")/.."
fail=0

if ! grep -q 'add_compile_options(-Werror=thread-safety)' CMakeLists.txt cmake/*.cmake node/CMakeLists.txt node/test/CMakeLists.txt; then
  echo "TRIPWIRE FAIL: global -Werror=thread-safety is gone from CMakeLists.txt — the compile-time cs_main"
  echo "  lock proof has been removed. Restore it or justify the removal."
  fail=1
fi

if grep -nE 'COMPILE_OPTIONS[^)]*-w[^)]*thread-safety|COMPILE_OPTIONS[^)]*thread-safety[^)]*-w' CMakeLists.txt cmake/*.cmake node/CMakeLists.txt node/test/CMakeLists.txt; then
  echo "^ TRIPWIRE FAIL: a COMPILE_OPTIONS string pairs -w with -W*thread-safety. The -w WINS (proven"
  echo "  below) — this DISABLES the proof while looking like it enforces it. Drop one: either remove -w"
  echo "  (keep the compile-time proof) or remove the thread-safety token (be honest it's off; rely on the"
  echo "  runtime AssertLockHeld). See chainindex review."
  fail=1
fi

if python3 - <<'PY'
import re, sys
from pathlib import Path
build_files = [Path('CMakeLists.txt'), *Path('cmake').glob('*.cmake'),
               Path('node/CMakeLists.txt'), Path('node/test/CMakeLists.txt')]
src = chr(10).join(p.read_text() for p in build_files)
guarded = {'chainstate_manager.cpp', 'coin_state_commit_sink_graft.cpp',
           'chain_persistence_graft.cpp', 'consensus_graft.cpp',
           'chain.cpp', 'block_manager.cpp',
           'vendored_chainstate.cpp', 'block_manager_adapter.cpp',
           'node_context.cpp', 'bridge_state.cpp', 'block_commit.cpp'}
bad = set()
for m in re.finditer(r'set_source_files_properties\((.*?)PROPERTIES\s+COMPILE_OPTIONS\s+"([^"]*)"', src, re.S):
    files, opts = m.group(1), m.group(2)
    listed = {f.split('/')[-1] for f in re.findall(r'(?:\$\{PROJECT_SOURCE_DIR\}/)?node/src/\S+\.cpp', files)}
    if (listed & guarded) and re.search(r'(^|;|\s)-w(;|\s|$)', opts):
        bad |= (listed & guarded)
for m in re.finditer(r'target_compile_options\(\s*(specie_chainstate|specie_node)\b([^)]*)\)', src, re.S):
    target, opts = m.group(1), m.group(2)
    if re.search(r'(^|\s)-w(\s|$)', opts):
        bad.add(f'target:{target}')
if bad:
    print("  guarded brain TUs carrying -w: " + ", ".join(sorted(bad)))
    sys.exit(1)
sys.exit(0)
PY
then :; else
  echo "^ TRIPWIRE FAIL: cs_main-guarded chainstate brain TUs are compiled with -w — this silently disables"
  echo "  the compile-time lock proof. Remove -w; if a real warning surfaces, suppress it with"
  echo "  a targeted -Wno-<specific> flag."
  fail=1
fi

CXX="${CXX:-c++}"
if "$CXX" --version 2>/dev/null | grep -qi clang; then
  probe="$(mktemp -t ts_probe_XXXXXX).cpp"
  cat > "$probe" <<'EOF'
struct __attribute__((capability("mutex"))) M {};
static M mu;
static int x __attribute__((guarded_by(mu)));
int rd() { return x; }   // reads x without holding mu -> a thread-safety violation
EOF
  if "$CXX" -std=c++20 -Werror=thread-safety -c "$probe" -o /dev/null 2>/dev/null; then
    echo "TRIPWIRE FAIL: -Werror=thread-safety did NOT reject a known guarded-by violation — the analysis"
    echo "  is not effective on this toolchain (CXX=$CXX). The lock proof is a no-op."
    fail=1
  fi
  # Expected today: -w suppresses the diagnostic even when the flag follows it. If a toolchain
  # re-arms the flag after -w, that is only reported as a note, not a failure.
  if ! "$CXX" -std=c++20 -w -Werror=thread-safety -c "$probe" -o /dev/null 2>/dev/null; then
    echo "NOTE: '-w -Werror=thread-safety' now REJECTS the violation on this toolchain (CXX=$CXX) — the -w"
    echo "  no longer wins. The graft TUs could regain the compile-time proof by re-appending the flag;"
    echo "  update CMakeLists + finding-D notes. (Not a failure — a landscape change worth acting on.)"
  fi
  rm -f "$probe"
else
  echo "thread_safety_live: non-Clang CXX ($CXX) — skipping the toolchain probe (analysis is Clang-only)."
fi

if [ "$fail" -eq 0 ]; then
  echo "thread_safety_live: OK — global -Werror=thread-safety present; no -w/thread-safety re-arm lie."
fi
exit "$fail"
