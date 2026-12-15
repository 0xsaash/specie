#!/usr/bin/env bash
# Prove that each critical CI gate can still fail.
# A gate that passes on every input protects nothing. For each gate this script applies a small
# mutation to the gate's input (a provenance hash, generated header, genesis pin, source file or
# document row), runs the gate, and requires a failing verdict, with the expected diagnostic where
# one is given. A gate that still passes, or a mutation that changes no bytes, is reported as vacuous.
# Every mutated file is restored by an exit trap and verified byte-identical at the end.
set -uo pipefail
cd "$(dirname "$0")/.."

BAK=$(mktemp -d)
declare -a SAVED=()
restore_all() {
  for rel in "${SAVED[@]:-}"; do
    [ -n "${rel:-}" ] && [ -f "$BAK/$(echo "$rel" | tr '/' '_')" ] && cp -p "$BAK/$(echo "$rel" | tr '/' '_')" "$rel"
  done
  rm -rf "$BAK"
}
trap restore_all EXIT

save() { cp -p "$1" "$BAK/$(echo "$1" | tr '/' '_')"; SAVED+=("$1"); }

pass=0; fail=0
probe() {
  local name="$1" file="$2" perturb="$3" check="$4"
  save "$file"
  if ! eval "$perturb" || cmp -s "$file" "$BAK/$(echo "$file" | tr '/' '_')"; then
    echo "  ✗ VACUOUS: $name mutation failed or changed no bytes"
    fail=$((fail+1))
  elif eval "$check" >"$BAK/check.log" 2>&1; then
    echo "  ✗ VACUOUS: $name did NOT fail on a broken input — this gate is not protecting anything"
    fail=$((fail+1))
  elif [ -n "${5:-}" ] && ! grep -qF -- "$5" "$BAK/check.log"; then
    echo "  ✗ $name failed without its expected diagnostic: $5"
    cat "$BAK/check.log"
    fail=$((fail+1))
  else
    echo "  ✓ $name correctly goes RED on a broken input"
    pass=$((pass+1))
  fi
  cp -p "$BAK/$(echo "$file" | tr '/' '_')" "$file"
}

break_upstream_hash() {
  python3 - "$1" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
lines = p.read_text().splitlines(keepends=True)
for i, line in enumerate(lines):
    fields = line.rstrip("\n").split("\t")
    if len(fields) == 5 and fields[4] == "identical":
        fields[2] = "0" * 40
        lines[i] = "\t".join(fields) + "\n"
        break
else:
    sys.exit("no identical provenance row to mutate")
p.write_text("".join(lines))
PY
}

echo "== negative controls: each gate must go RED when its input is broken =="

python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-bitcoin-shell.tsv node/src/bitcoin_shell || exit 1
python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-rpc-net.tsv . --subset || exit 1

probe "Bitcoin-shell upstream blob identity" \
      "provenance/PROVENANCE-bitcoin-shell.tsv" \
      'break_upstream_hash provenance/PROVENANCE-bitcoin-shell.tsv' \
      'python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-bitcoin-shell.tsv node/src/bitcoin_shell' \
      '  UPSTREAM-MISMATCH '

probe "RPC upstream blob identity" \
      "provenance/PROVENANCE-rpc-net.tsv" \
      'break_upstream_hash provenance/PROVENANCE-rpc-net.tsv' \
      'python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-rpc-net.tsv . --subset' \
      '  UPSTREAM-MISMATCH '

probe "RPC imported bytes" \
      "node/src/rpc/vendored/net.cpp" \
      'printf "\n// negative-control perturbation\n" >> node/src/rpc/vendored/net.cpp' \
      'python3 provenance/tools/verify_provenance.py check provenance/PROVENANCE-rpc-net.tsv . --subset' \
      '  MISMATCH node/src/rpc/vendored/net.cpp:'

probe "surface_closure (missing provenance row)" \
      "provenance/PROVENANCE-bitcoin-shell.tsv" \
      'grep -v "^addrdb.cpp" provenance/PROVENANCE-bitcoin-shell.tsv > /tmp/nc.tsv && mv /tmp/nc.tsv provenance/PROVENANCE-bitcoin-shell.tsv' \
      'bash ci/surface_closure.sh'

probe "consensus_constants.h drift" \
      "node/src/consensus/consensus_constants.h" \
      'printf "\n// negative-control perturbation\n" >> node/src/consensus/consensus_constants.h' \
      'python3 cmake/gen_consensus_constants.py conformance/consensus_constants.json /tmp/nc-cc.h && diff -q node/src/consensus/consensus_constants.h /tmp/nc-cc.h'

probe "fold_vk.gen.h drift (embedded VK pin)" \
      "node/src/consensus/fold/fold_vk.gen.h" \
      'printf "\n// negative-control perturbation\n" >> node/src/consensus/fold/fold_vk.gen.h' \
      'python3 cmake/gen_fold_vk.py conformance/mainnet/fold_vk.bin conformance/mainnet/fold_vk.json /tmp/nc-fvk.h conformance/regtest/fold_vk.bin conformance/regtest/fold_vk.json && diff -q node/src/consensus/fold/fold_vk.gen.h /tmp/nc-fvk.h'

probe "node genesis vs fold base-step pin" \
      "prover/fold/specie-fold/src/network_pins.rs" \
      "perl -0pi -e 's/(REGTEST_GENESIS_ID_HEX: &str = \")6/\${1}7/' prover/fold/specie-fold/src/network_pins.rs" \
      'python3 ci/check_genesis_network_pins.py --source-only'

probe "durable_write_ordering (new unregistered multi-write op)" \
      "node/src/chainstate/chainstate_manager.cpp" \
      'printf "\nnamespace specie::chainstate {\nvoid ChainstateManager::NegControlProbe() {\n  CommitTip({});\n  MarkFailedAtomic({}, {});\n}\n}\n" >> node/src/chainstate/chainstate_manager.cpp' \
      'bash ci/durable_write_ordering.sh'

probe "durable_write_ordering (missing document row)" \
      "node/specs/DURABLE-WRITE-ORDERING.md" \
      'sed "/block_commit.cpp::Connect/d" node/specs/DURABLE-WRITE-ORDERING.md > "$BAK/mutated" && mv "$BAK/mutated" node/specs/DURABLE-WRITE-ORDERING.md' \
      'bash ci/durable_write_ordering.sh'

echo "== restore check: the working tree must be exactly as we found it =="
restored=1
for rel in "${SAVED[@]}"; do
  cmp -s "$rel" "$BAK/$(echo "$rel" | tr '/' '_')" || { echo "  ✗ $rel differs from its entry snapshot"; restored=0; }
done
if [ "$restored" -eq 1 ]; then
  echo "  ✓ all perturbed files restored"
else
  fail=$((fail+1))
fi

echo
if [ "$fail" -ne 0 ]; then
  echo "FAILED: $fail gate(s) are vacuous (passed on input they should have rejected), $pass sound."
  exit 1
fi
echo "OK: $pass gate(s) proven able to fail."
