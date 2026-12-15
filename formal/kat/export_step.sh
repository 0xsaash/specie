# Shared export step for the KAT runners; sourced, not executable on its own.
# `run_export` deletes the old artifacts and checks the deletion, runs the cargo exporter, requires
# the expected number of passing tests, and requires every artifact to exist afterwards.
# A cargo filter that matches nothing still exits 0, and a stale artifact would otherwise pass.
# A built-in self-check exercises these failure modes when the file is sourced.

run_export() {
  local dir="$1" want="$2"; shift 2
  local arts=() out="" a
  while [ "${1:-}" != "--" ]; do
    [ -n "${1:-}" ] || { echo "run_export: no -- separator in the argument list"; return 1; }
    arts+=("$1"); shift
  done
  shift
  [ "${#arts[@]}" -gt 0 ] || { echo "run_export: no artifact named"; return 1; }
  rm -f "${arts[@]}" || {
    echo "FAIL: could not remove the previous export artifacts — a stale one would be accepted as current"
    return 1
  }
  if ! out="$(cd "$dir" && cargo "$@" 2>&1)"; then
    echo "FAIL: the export step did not pass"
    printf '%s\n' "$out" | tail -20 | sed 's/^/     /'
    return 1
  fi
  printf '%s\n' "$out" | grep -qE "^test result: ok\. $want passed" || {
    echo "FAIL: expected exactly $want passing test(s) — a filtered, renamed or ignored test exits 0 too"
    printf '%s\n' "$out" | grep -E '^test result' | sed 's/^/     /'
    return 1
  }
  for a in "${arts[@]}"; do
    [ -s "$a" ] || { echo "FAIL: $a was not written by the export step"; return 1; }
  done
  printf '%s\n' "$out" | grep -E '^test result' | sed 's/^/   /'
  return 0
}

_export_step_selfcheck() {
  local d rc out
  d="$(mktemp -d)" || return 1
  printf '#!/bin/sh\necho "test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 1 filtered out"\n' > "$d/cargo"
  chmod +x "$d/cargo"
  : > "$d/art"
  out="$(PATH="$d:$PATH" run_export "$d" 1 "$d/art" -- test --filtered-away 2>&1)" && rc=0 || rc=1
  if [ "$rc" -eq 0 ]; then echo "FATAL: export self-check (1) — a 0-passed run was accepted"; rm -rf "$d"; return 1; fi
  if [ -e "$d/art" ]; then echo "FATAL: export self-check (1) — the stale artifact was not removed"; rm -rf "$d"; return 1; fi

  printf '#!/bin/sh\necho "test result: ok. 1 passed; 0 failed"\n' > "$d/cargo"
  out="$(PATH="$d:$PATH" run_export "$d" 1 "$d/art" -- test 2>&1)" && rc=0 || rc=1
  if [ "$rc" -eq 0 ]; then echo "FATAL: export self-check (2) — a run that wrote nothing was accepted"; rm -rf "$d"; return 1; fi

  mkdir -p "$d/ro" && echo stale > "$d/ro/art" && chmod 500 "$d/ro" || { echo "FATAL: export self-check (3) could not be set up"; rm -rf "$d"; return 1; }
  out="$(PATH="$d:$PATH" run_export "$d" 1 "$d/ro/art" -- test 2>&1)" && rc=0 || rc=1
  chmod 700 "$d/ro" 2>/dev/null || true
  if [ "$rc" -eq 0 ]; then echo "FATAL: export self-check (3) — a stale artifact that could not be deleted was accepted"; rm -rf "$d"; return 1; fi
  case "$out" in *"could not remove the previous export artifacts"*) : ;;
    *) echo "FATAL: export self-check (3) — rejected, but not for the un-deletable artifact: $out"; rm -rf "$d"; return 1 ;;
  esac

  printf '#!/bin/sh\necho data > "$ART"\necho "test result: ok. 1 passed; 0 failed"\n' > "$d/cargo"
  out="$(ART="$d/art" PATH="$d:$PATH" run_export "$d" 1 "$d/art" -- test 2>&1)" && rc=0 || rc=1
  if [ "$rc" -ne 0 ]; then echo "FATAL: export self-check (4) — a correct run was REJECTED: $out"; rm -rf "$d"; return 1; fi
  rm -rf "$d"
  return 0
}
_export_step_selfcheck || { echo "==== the export step's own guard is broken — fix it before trusting any run ===="; exit 1; }
