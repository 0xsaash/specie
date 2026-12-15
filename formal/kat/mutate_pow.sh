#!/usr/bin/env bash
# Source-mutation control for the proof-of-work fold comparison.
#
# Mutates formal/kat/PowEval.lean, the source the harness actually uses, and requires the proof-free
# driver PowMutDriver.lean to fail. The driver is PowKat with its theorems removed, so only the
# executed comparison can break. Mutations: seed (drop first word), order (reverse tail), skip (drop
# one application) and bytes (big-endian digest limbs). A mutation that still passes means the
# comparison does not read what it claims to.
set -uo pipefail
cd "$(dirname "$0")/../.."
BAK=$(mktemp -d); cp formal/kat/PowEval.lean "$BAK/"
restore() { cp "$BAK/PowEval.lean" formal/kat/PowEval.lean; python3 ci/lean/pow_kat_gen.py >/dev/null; }
trap 'restore; rm -rf "$BAK"' EXIT

harness_verdict() {
  local log="$1" rc
  (cd formal && timeout 900 lake env lean --tstack=1048576 --run kat/PowMutDriver.lean) >"$log" 2>&1
  rc=$?
  case $rc in
    0)   echo pass;        return;;
    124) echo timeout;     return;;
    127) echo no-toolchain;return;;
    134) echo stack;       return;;
    137) echo oom;         return;;
  esac
  if grep -qE "^error:|error: unknown|elaboration" "$log"; then echo elab; return; fi
  if [ "$rc" -ne 1 ]; then echo "crash-$rc"; return; fi
  if ! grep -q "PoW fold check(s) FAILED" "$log"; then echo no-verdict; return; fi
  if ! grep -qE "^  FAIL  " "$log"; then echo no-stage; return; fi
  echo detected
}

run_mutant() {
  local name="$1" sedexpr="$2" log v
  cp "$BAK/PowEval.lean" formal/kat/PowEval.lean
  if ! sed -i'''''' -e "$sedexpr" formal/kat/PowEval.lean 2>/dev/null; then
    sed -i -e "$sedexpr" formal/kat/PowEval.lean
  fi
  if diff -q "$BAK/PowEval.lean" formal/kat/PowEval.lean >/dev/null; then
    echo "  CONTROL MALFORMED  $name: the mutation changed NOTHING (the pattern no longer matches)"
    return 1
  fi
  if ! python3 ci/lean/pow_kat_gen.py >"$BAK/gen_$name.log" 2>&1; then
    echo "  CONTROL MALFORMED  $name: pow_kat_gen.py FAILED, so the vectors are stale:"
    tail -5 "$BAK/gen_$name.log" | sed "s/^/      /"
    return 1
  fi
  log="$BAK/mutant_$name.log"
  v=$(harness_verdict "$log")
  case "$v" in
    detected)
      echo "  ok       control $name: detected (comparison FAILED, as a mutated fold must)"
      return 0;;
    pass)
      echo "  DEAD     $name: the harness still PASSES with a mutated fold — it is not reading PowEval"
      return 1;;
    timeout|stack|oom|no-toolchain|elab|no-verdict|no-stage|crash-*)
      echo "  NOT A DETECTION  $name: the harness did not reach the comparison ($v):"
      case "$v" in
        timeout)      echo "      timed out after 900s — raise the budget or reduce the vector set";;
        stack)        echo "      stack overflow (rc 134) — raise --tstack";;
        oom)          echo "      killed (rc 137) — the run was OOM-killed, not a comparison failure";;
        no-toolchain) echo "      rc 127: lake/lean not on PATH — nothing ran";;
        elab)         echo "      the MUTATED source does not elaborate, so no comparison was made;"
                      echo "      this mutation is malformed as a control, not evidence of sensitivity";;
        no-verdict)   echo "      exit 1 WITHOUT \"PoW fold check(s) FAILED\" — it failed before main";;
        no-stage)     echo "      the verdict line is present but no \"  FAIL  <stage>\" line is";;
        *)            echo "      unexpected exit status";;
      esac
      tail -8 "$log" | sed "s/^/      /"
      return 1;;
  esac
}

bad=0
run_mutant seed  's|(r.map toA12).foldl pzA (toA12 w)|(r.map toA12).foldl pzA (toA12 (r.headD w))|' || bad=1
run_mutant order 's|(r.map toA12).foldl pzA (toA12 w)|(r.reverse.map toA12).foldl pzA (toA12 w)|' || bad=1
run_mutant skip  's|(r.map toA12).foldl pzA (toA12 w)|(r.tail.map toA12).foldl pzA (toA12 w)|' || bad=1
run_mutant bytes 's|256 \^ (k % 4)|256 ^ (3 - k % 4)|' || bad=1

restore
pos=$(harness_verdict "$BAK/positive.log")
if [ "$pos" = pass ]; then
  echo "  ok       positive control: the unmutated harness passes"
else
  echo "  CONTROL FAILED  the UNMUTATED harness does not pass ($pos) — every 'detected' above is VOID:"
  head -10 "$BAK/positive.log" | sed 's/^/      /'
  bad=1
fi
[ $bad -eq 0 ] && echo "  ok       PoW fold: source mutations detected (4), unmutated clean" || exit 1
