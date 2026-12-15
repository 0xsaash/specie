#!/usr/bin/env bash
# Wire attestation audit stage.
#
# `formal/wire/integration/verify_repo_state.sh` builds the wire track's proof files from the repo,
# in dependency order, against the Aeneas-generated oleans, and checks that every theorem listed in
# expected_theorems.txt exists. This wrapper runs it on every audit, with no stamp or carry-forward.
# It adds: local or ssh execution (WIRE_REMOTE=<host>, which requires WIRE_HOME and WIRE_GD);
# a scratch directory per run; evidence checks beyond the exit code (every module `ok`, manifest
# theorem count matches, no FAIL line, axiom sets match the pin); and a selftest against stub
# verify scripts, one per way of failing, which must pass before the real run is trusted.
# Paths (overridable): WIRE_HOME ($HOME/.cache/specie-wire), WIRE_AENEAS ($WIRE_HOME/aeneas),
# WIRE_COEXIST ($WIRE_HOME/coexist, built by ci/assemble_wire_coexist.sh), WIRE_GD (this repo).
#
# Usage: check_wire_attestation.sh [--selftest]   (no argument: selftest, then the real run)
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

VERIFY="${WIRE_VERIFY_SCRIPT:-formal/wire/integration/verify_repo_state.sh}"

WIRE_HOME_SET="${WIRE_HOME:+1}"
WIRE_GD_SET="${WIRE_GD:+1}"
WIRE_HOME="${WIRE_HOME:-$HOME/.cache/specie-wire}"
WIRE_GD="${WIRE_GD:-$ROOT}"
WIRE_COEXIST="${WIRE_COEXIST:-$WIRE_HOME/coexist}"
WIRE_AENEAS="${WIRE_AENEAS:-$WIRE_HOME/aeneas}"

wire_remote() { echo "${WIRE_REMOTE:-local}"; }

# Fails remote mode unless WIRE_HOME and WIRE_GD were set explicitly.
remote_preflight() {
  [ "$(wire_remote)" = local ] && return 0
  [ -n "$WIRE_HOME_SET" ] || { echo "wire attestation: WIRE_REMOTE=$(wire_remote) requires WIRE_HOME to be set to a path on that host"; return 1; }
  [ -n "$WIRE_GD_SET" ] || { echo "wire attestation: WIRE_REMOTE=$(wire_remote) requires WIRE_GD to be set to a checkout on that host"; return 1; }
}

# Checks the log for module ok lines, the manifest count and FAIL lines; returns the problem count.
evidence_check() {
  local log="$1" script="$2" dir mods m n want got=0
  dir="$(dirname "$script")"
  mods=$(sed -n 's/^MODULES="\(.*\)"$/\1/p' "$script")
  if [ -z "$mods" ]; then echo "  no MODULES line in $script: nothing to verify the build against"; return 1; fi
  for m in $mods; do
    grep -qE "^ok +$m\$" "$log" || { echo "  no 'ok' line for module $m"; got=$((got + 1)); }
  done
  if [ -f "$dir/expected_theorems.txt" ]; then
    want=$(grep -v '^#' "$dir/expected_theorems.txt" | grep -v '^[[:space:]]*$' | wc -l | tr -d ' ')
    n=$(sed -n 's/^ok   manifest (\([0-9]*\) theorems present).*/\1/p' "$log" | head -1)
    if [ -z "$n" ]; then echo "  no manifest line: the claimed theorems were not checked"; got=$((got + 1))
    elif [ "$n" != "$want" ]; then echo "  manifest line reports $n theorems, the manifest file has $want"; got=$((got + 1)); fi
  else
    echo "  no expected_theorems.txt next to the script: the claimed theorems are not checked"; got=$((got + 1))
  fi
  if grep -qE '^FAIL' "$log"; then echo "  the log contains a FAIL line:"; grep -E '^FAIL' "$log" | head -5 | sed 's/^/    /'; got=$((got + 1)); fi
  return "$got"
}

# Runs the verify script once in a scratch directory; passes only with rc 0 and full evidence.
real_run() {
  local script="$1" remote dst log rc probs
  if [ ! -f "$script" ]; then echo "wire attestation: no such script: $script"; return 1; fi
  remote="$(wire_remote)"
  dst="$WIRE_HOME/verify.audit.$$"
  log="$(mktemp "${TMPDIR:-/tmp}/wire-attestation.XXXXXX")"
  echo "wire attestation: remote=$remote scratch=$dst script=$script"
  if [ -n "$WIRE_GD_SET" ] && [ -z "${WC_CORPUS:-}" ]; then
    WC_VERIFY_DST="$dst" WC_CORPUS="$WIRE_GD/formal" bash "$script" "$remote" > "$log" 2>&1; rc=$?
  else
    WC_VERIFY_DST="$dst" bash "$script" "$remote" > "$log" 2>&1; rc=$?
  fi
  cat "$log"
  if [ "$remote" = local ]; then rm -rf "$dst"; else ssh "$remote" "rm -rf $dst" >/dev/null 2>&1 || true; fi
  if [ "$rc" -ne 0 ]; then echo "wire attestation: FAILED — the script exited $rc"; rm -f "$log"; return 1; fi
  probs=$(evidence_check "$log" "$script"); n=$?
  if [ "$n" -ne 0 ]; then echo "wire attestation: FAILED — exit 0 but the evidence is incomplete:"; echo "$probs"; return 1; fi
  if ! python3 "$ROOT/ci/lean/check_wire_axioms.py" "$log" --beside "$(dirname "$script")"; then
    echo "wire attestation: FAILED — the claimed theorems assume a different axiom set"
    rm -f "$log"; return 1
  fi
  rm -f "$log"
  echo "wire attestation: PASS"
  return 0
}

# One shared ssh session avoids sshd dropping connections past MaxStartups. The short path
# stays under the macOS unix-socket limit (~104 bytes).
WIRE_CM=(-o ControlMaster=auto -o "ControlPath=/tmp/wcms.%C" -o ControlPersist=600 -o BatchMode=yes)

# Checks that the corpus, build tree and Aeneas toolchain exist and the corpus matches this tree.
deps_preflight() {
  local remote here probe out rc bad=0 mod rel mine theirs
  remote="$(wire_remote)"
  here="$(cd "$(dirname "$0")/.." && pwd)"

  probe='for P in '"$WIRE_GD"'/formal/lakefile.toml '"$WIRE_COEXIST"'/FullV2W '"$WIRE_AENEAS"'/tools/backends/lean; do
            if [ -e "$P" ]; then echo "PRESENT $P"; else echo "MISSING $P"; fi
          done'
  for mod in $(grep -h '^import Specie' "$here"/formal/wire/integration/*.lean 2>/dev/null \
                 | sed 's/^import //' | LC_ALL=C sort -u); do
    rel="formal/$(echo "$mod" | tr '.' '/').lean"
    probe="$probe"'
          echo "HASH '"$mod"' $(shasum -a 256 '"$WIRE_GD/$rel"' 2>/dev/null | cut -c1-16)"'
  done
  probe="$probe"'
          cd '"$WIRE_GD"' 2>/dev/null && echo "TREE $(git rev-parse --short HEAD 2>/dev/null) $(git status --porcelain 2>/dev/null | wc -l | tr -d " ")"
          echo "PROBE_END"'
  if [ "$remote" = local ]; then out=$( bash -c "$probe" 2>/dev/null ); else out=$( ssh "${WIRE_CM[@]}" "$remote" "$probe" 2>/dev/null ); fi
  rc=$?

  if ! printf '%s' "$out" | grep -q '^PROBE_END$'; then
    echo "  FAIL wire deps: could not probe the dependencies (remote=$remote, rc=$rc) — this is not a"
    echo "       statement about the dependencies; re-run, and if it persists fix access first"
    return 1
  fi

  while read -r kind rest; do
    case "$kind" in
      PRESENT) echo "  ok   dep present: $rest" ;;
      MISSING) echo "  FAIL wire dependency missing: $rest — run ci/provision_wire_deps.sh"; bad=1 ;;
      HASH)
        mod="${rest%% *}"; theirs="${rest#* }"
        rel="formal/$(echo "$mod" | tr '.' '/').lean"
        mine=$( [ -f "$here/$rel" ] && shasum -a 256 "$here/$rel" | cut -c1-16 )
        if [ -n "$mine" ] && [ "$mine" = "$theirs" ]; then echo "  ok   corpus dep $mod ($mine)"
        else
          echo "  FAIL corpus drift: $mod differs — re-sync $WIRE_GD from the current tree"
          echo "       tree under test: ${mine:-<missing>}"
          echo "       $WIRE_GD:        ${theirs:-<missing>}"
          bad=1
        fi ;;
      TREE) echo "  corpus tree: head=${rest%% *} dirty=${rest#* }" ;;
    esac
  done <<< "$out"
  [ "$bad" -eq 0 ]
}

# Checks the Aeneas toolchain against ci/wire_deps.pin.
pin_preflight() {
  local remote here rc out
  remote="$(wire_remote)"
  here="$(cd "$(dirname "$0")/.." && pwd)"
  [ -x "$here/ci/provision_wire_deps.sh" ] || {
    echo "  FAIL ci/provision_wire_deps.sh absent — the toolchain cannot be checked against its pin"
    return 1
  }
  if [ "$remote" = local ]; then
    out=$( WIRE_AENEAS="$WIRE_AENEAS" bash "$here/ci/provision_wire_deps.sh" --check 2>&1 ); rc=$?
  else
    ssh "${WIRE_CM[@]}" "$remote" "mkdir -p /tmp/wire-pin-check/ci" >/dev/null 2>&1
    scp -q "${WIRE_CM[@]}" "$here/ci/provision_wire_deps.sh" "$here/ci/wire_deps.pin" "$remote:/tmp/wire-pin-check/ci/" >/dev/null 2>&1
    out=$( ssh "${WIRE_CM[@]}" "$remote" "cd /tmp/wire-pin-check && WIRE_AENEAS='$WIRE_AENEAS' bash ci/provision_wire_deps.sh --check 2>&1" ); rc=$?
  fi
  printf '%s\n' "$out" | sed 's/^/  /'
  return "$rc"
}

# Checks the assembled build tree against what ci/assemble_wire_coexist.sh would produce.
assembly_preflight() {
  local remote here rc out
  remote="$(wire_remote)"
  here="$(cd "$(dirname "$0")/.." && pwd)"
  [ -x "$here/ci/assemble_wire_coexist.sh" ] || {
    echo "  FAIL ci/assemble_wire_coexist.sh absent — the build tree cannot be checked against the repo"
    return 1
  }
  if [ "$remote" = local ]; then
    out=$( bash "$here/ci/assemble_wire_coexist.sh" --check "$WIRE_COEXIST" 2>&1 ); rc=$?
  else
    ssh "${WIRE_CM[@]}" "$remote" "mkdir -p /tmp/wire-asm-check/ci /tmp/wire-asm-check/formal/wire" >/dev/null 2>&1
    scp -q "${WIRE_CM[@]}" "$here/ci/assemble_wire_coexist.sh" "$remote:/tmp/wire-asm-check/ci/" >/dev/null
    scp -qr "${WIRE_CM[@]}" "$here/formal/wire/integration" "$remote:/tmp/wire-asm-check/formal/wire/" >/dev/null
    out=$( ssh "${WIRE_CM[@]}" "$remote" "cd /tmp/wire-asm-check && bash ci/assemble_wire_coexist.sh --check '$WIRE_COEXIST' 2>&1" ); rc=$?
  fi
  printf '%s\n' "$out" | sed 's/^/  /'
  return "$rc"
}

# Runs the stage against stub scripts and fixtures, one per failure mode plus passing cases.
selftest() {
  local T bad=0 out rc npass=0 nfail=0 here_root nsrc
  T="$(mktemp -d "${TMPDIR:-/tmp}/wire-attestation-selftest.XXXXXX")"
  here_root="$(cd "$(dirname "$0")/.." && pwd)"
  mkdir -p "$T/ok" ; printf 'Thm.a\nThm.b\n' > "$T/expected_theorems.txt"
  stub() {
    mkdir -p "$T/$1"; cp "$T/expected_theorems.txt" "$T/$1/expected_theorems.txt"
    printf "Thm.a\tpropext\nThm.b\tQuot.sound, propext\n" > "$T/$1/expected_axioms.txt"
    { echo '#!/bin/bash'; echo 'MODULES="A B"'; echo ': > "$(dirname "$0")/ran"   # proves this stub ran, not the real script'; echo 'mkdir -p "$WC_VERIFY_DST"   # the real script creates its scratch directory'
      printf 'printf "%%b" %q\n' "$2"; echo "exit $3"; } > "$T/$1/verify_repo_state.sh"
  }
  expect() {
    rm -f "$T/$1/ran"
    out=$( WIRE_REMOTE=local real_run "$T/$1/verify_repo_state.sh" 2>&1 ); rc=$?
    [ -f "$T/$1/ran" ] || { echo "  FAIL selftest $1: the stub did not run (the case did not test what it says)"; bad=$((bad + 1)); }
    if [ "$2" = pass ]; then
      [ "$rc" -eq 0 ] && { echo "  ok   selftest $1: passes"; npass=$((npass + 1)); } || { echo "  FAIL selftest $1: should pass, rc=$rc"; echo "$out" | sed 's/^/        /'; bad=$((bad + 1)); }
    else
      if [ "$rc" -ne 0 ] && printf '%s' "$out" | grep -qF -- "$3"; then echo "  ok   selftest $1: fails, naming '$3'"; nfail=$((nfail + 1))
      else echo "  FAIL selftest $1: should fail naming '$3', rc=$rc"; echo "$out" | sed 's/^/        /'; bad=$((bad + 1)); fi
    fi
    ls -d "$WIRE_HOME"/verify.audit.* >/dev/null 2>&1 && { echo "  FAIL selftest $1: left a scratch directory behind"; bad=$((bad + 1)); }
  }
  stub good   'ok   A\nok   B\nok   manifest (2 theorems present)\nAXIOMS \x27Thm.a\x27 depends on axioms: [propext]\nAXIOMS \x27Thm.b\x27 depends on axioms: [propext, Quot.sound]\n' 0
  stub failing 'ok   A\nFAIL B\nerror: x\n' 1
  stub silent ''                                                  0
  stub nomanifest 'ok   A\nok   B\n'                             0
  stub wrongcount 'ok   A\nok   B\nok   manifest (1 theorems present)\n' 0
  stub swallowed 'ok   A\nFAIL B\nok   manifest (2 theorems present)\n' 0
  stub noaxioms 'ok   A\nok   B\nok   manifest (2 theorems present)\n' 0
  stub axiomdrift 'ok   A\nok   B\nok   manifest (2 theorems present)\nAXIOMS \x27Thm.a\x27 depends on axioms: [propext, tx_wire.parse_tx]\nAXIOMS \x27Thm.b\x27 depends on axioms: [propext, Quot.sound]\n' 0
  stub missingmod 'ok   A\nok   manifest (2 theorems present)\n' 0
  expect good pass
  expect failing fail "the script exited 1"
  expect silent fail "no 'ok' line for module A"
  expect nomanifest fail "no manifest line"
  expect wrongcount fail "manifest line reports 1 theorems, the manifest file has 2"
  expect swallowed fail "the log contains a FAIL line"
  expect noaxioms   fail "no 'AXIOMS' report"
  expect axiomdrift fail "the axiom set CHANGED"
  expect missingmod fail "no 'ok' line for module B"
  dep_case() {
    local out rc
    out=$( eval "( $2 WIRE_REMOTE=local; deps_preflight )" 2>&1 ); rc=$?
    if [ -z "$3" ]; then
      if [ "$rc" -eq 0 ]; then echo "  ok   selftest $1: passes"; npass=$((npass + 1))
      else echo "  FAIL selftest $1: should pass, rc=$rc"; echo "$out" | sed 's/^/        /'; bad=$((bad + 1)); fi
    elif [ "$rc" -ne 0 ] && printf '%s' "$out" | grep -qF -- "$3"; then
      echo "  ok   selftest $1: fails, naming '$3'"; nfail=$((nfail + 1))
    else
      echo "  FAIL selftest $1: should fail naming '$3', rc=$rc"; echo "$out" | sed 's/^/        /'; bad=$((bad + 1))
    fi
  }
  mkdir -p "$T/deps/gd/formal/Specie/Block" "$T/deps/coexist/FullV2W" "$T/deps/aeneas/tools/backends/lean"
  : > "$T/deps/gd/formal/lakefile.toml"
  cp "$(dirname "$0")/../formal/Specie/Block/BodyWireDecode.lean" "$T/deps/gd/formal/Specie/Block/" 2>/dev/null
  cp -r "$T/deps/gd" "$T/deps/gd-drifted"
  printf 'not the audited content\n' > "$T/deps/gd-drifted/formal/Specie/Block/BodyWireDecode.lean"
  OK_DEPS="WIRE_COEXIST=$T/deps/coexist WIRE_AENEAS=$T/deps/aeneas"
  dep_case deps_ok      "WIRE_GD=$T/deps/gd          $OK_DEPS" ""
  dep_case deps_deleted "WIRE_GD=$T/absent-corpus    $OK_DEPS" "wire dependency missing"
  dep_case deps_drifted "WIRE_GD=$T/deps/gd-drifted  $OK_DEPS" "corpus drift"
  mkdir -p "$T/deps/aeneas-wrong/tools/backends/lean"
  echo 'not the pinned backend' > "$T/deps/aeneas-wrong/tools/backends/lean/Aeneas.lean"
  out=$( WIRE_REMOTE=local WIRE_AENEAS="$T/deps/aeneas-wrong" pin_preflight 2>&1 ); rc=$?
  if [ "$rc" -ne 0 ] && printf '%s' "$out" | grep -qF -- "does NOT match the pin"; then
    echo "  ok   selftest pin_mismatch: fails, naming 'does NOT match the pin'"; nfail=$((nfail + 1))
  else
    echo "  FAIL selftest pin_mismatch: should fail naming 'does NOT match the pin', rc=$rc"
    printf '%s\n' "$out" | sed 's/^/        /'; bad=$((bad + 1))
  fi
  mkdir -p "$T/asm"
  out=$( bash "$here_root/ci/assemble_wire_coexist.sh" "$T/asm/tree" 2>&1 )
  nsrc=$( printf '%s' "$out" | grep -c "matches the repo" )
  if [ "$nsrc" -eq 4 ] && ! printf '%s' "$out" | grep -qF -- "differs from"; then
    echo "  ok   selftest asm_ok: assembles from the repo, all 4 sources match"; npass=$((npass + 1))
  else
    echo "  FAIL selftest asm_ok: assembling should make 4 sources match, got $nsrc"
    printf '%s\n' "$out" | sed 's/^/        /'; bad=$((bad + 1))
  fi
  printf 'not the repo content\n' > "$T/asm/tree/FullV2W/Types.lean"
  out=$( WIRE_REMOTE=local WIRE_COEXIST="$T/asm/tree" assembly_preflight 2>&1 ); rc=$?
  if [ "$rc" -ne 0 ] && printf '%s' "$out" | grep -qF -- "differs from"; then
    echo "  ok   selftest asm_drifted: fails, naming 'differs from'"; nfail=$((nfail + 1))
  else
    echo "  FAIL selftest asm_drifted: should fail naming 'differs from', rc=$rc"
    printf '%s\n' "$out" | sed 's/^/        /'; bad=$((bad + 1))
  fi
  cp "$here_root/formal/wire/integration/Types_Template.lean" "$T/asm/tree/FullV2W/Types.lean"
  rm -rf "$T/asm/tree/.lake"
  out=$( WIRE_REMOTE=local WIRE_COEXIST="$T/asm/tree" assembly_preflight 2>&1 ); rc=$?
  if [ "$rc" -ne 0 ] && printf '%s' "$out" | grep -qF -- "not built"; then
    echo "  ok   selftest asm_unbuilt: fails, naming 'not built'"; nfail=$((nfail + 1))
  else
    echo "  FAIL selftest asm_unbuilt: should fail naming 'not built', rc=$rc"
    printf '%s\n' "$out" | sed 's/^/        /'; bad=$((bad + 1))
  fi
  rm -rf "$T/asm/tree/FullV2W"
  out=$( WIRE_REMOTE=local WIRE_COEXIST="$T/asm/tree" assembly_preflight 2>&1 ); rc=$?
  if [ "$rc" -ne 0 ] && printf '%s' "$out" | grep -qF -- "not assembled"; then
    echo "  ok   selftest asm_absent: fails, naming 'not assembled'"; nfail=$((nfail + 1))
  else
    echo "  FAIL selftest asm_absent: should fail naming 'not assembled', rc=$rc"
    printf '%s\n' "$out" | sed 's/^/        /'; bad=$((bad + 1))
  fi
  rm -rf "$T"
  if [ "$bad" -eq 0 ]; then
    echo "wire attestation selftest: every case behaved ($npass pass, $nfail distinct failures caught)"
    return 0
  fi
  echo "wire attestation selftest: $bad case(s) did not behave"; return 1
}

case "${1:-}" in
  --selftest) selftest; exit $? ;;
  "")         selftest || { echo "wire attestation: the stage's own selftest failed — the real run cannot be trusted"; exit 1; }
              remote_preflight || exit 1
              deps_preflight || { echo "wire attestation: FAILED — the external dependencies are missing or drifted"; exit 1; }
              pin_preflight  || { echo "wire attestation: FAILED — the Aeneas toolchain does not match ci/wire_deps.pin"; exit 1; }
              assembly_preflight || { echo "wire attestation: FAILED — the track's build tree differs from the repo; run ci/assemble_wire_coexist.sh"; exit 1; }
              real_run "$VERIFY"; exit $? ;;
  *)          echo "usage: $0 [--selftest]"; exit 2 ;;
esac
