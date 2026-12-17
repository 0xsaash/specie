#!/usr/bin/env bash
# Negative controls for the prover gate: each critical check is fed deliberately broken input and must
# go RED, after which the input is restored. A check that cannot be made to fail protects nothing,
# however green the pipeline looks.
# VACUOUS means the check stayed green on broken input, or the probe changed no bytes. Confirm the
# mutation landed before blaming the check. Run from anywhere; it changes into the repo root.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
BK=$(mktemp -d)
active_file=""
active_rebuild=0
restore_input() {
  if [ "$active_rebuild" = 1 ]; then
    cp -f "$BK/$(basename "$active_file").bak" "$active_file"
  else
    cp -p "$BK/$(basename "$active_file").bak" "$active_file"
  fi
}
cleanup() {
  if [ -n "$active_file" ]; then
    restore_input
  fi
  rm -rf "$BK"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
pass=0; vac=0

# Mutates one file, requires the given gate command to fail, then restores the file.
probe() {
  local name="$1" f="$2" brk="$3" gate="$4"
  cp -p "$f" "$BK/$(basename "$f").bak"
  active_file="$f"
  active_rebuild="${5:-0}"
  if ! eval "$brk" || cmp -s "$f" "$BK/$(basename "$f").bak"; then
    printf "  VACUOUS  %-38s mutation failed or changed no bytes\n" "$name"; vac=$((vac+1))
  elif eval "$gate" >/dev/null 2>&1; then printf "  VACUOUS  %-38s gate stayed GREEN with broken input\n" "$name"; vac=$((vac+1))
  else printf "  ok       %-38s goes RED when broken\n" "$name"; pass=$((pass+1)); fi
  restore_input
  active_file=""
}

echo "==== negative controls ===="
probe "width invariants (partial widen)" "node/consensus/wots.hpp" \
      'python3 -c "p=\"node/consensus/wots.hpp\";s=open(p).read();s=s.replace(\"using specie_core::W12;\",\"using W12 = std::array<uint32_t, 16>;\",1);open(p,\"w\").write(s)"' \
      '(cd node/consensus && make check-width-invariants)'

probe "journal KAT (pinned wrong_revert_root)" "node/test/fixtures/journal.json" \
      'python3 -c "import json;p=\"node/test/fixtures/journal.json\";s=open(p).read();v=json.loads(s)[\"negative_effects_buffer_revert\"][\"wrong_revert_root\"];open(p,\"w\").write(s.replace(v,\"f\"+v[1:]))"' \
      '(cd prover/validity && cargo test --release --test conformance v3_conformance_journal_kats)' 1

probe "surface closure (ungated harness)" "node/consensus/Makefile" \
      'python3 -c "import re;p=\"node/consensus/Makefile\";s=open(p).read();s=re.sub(r\"(?m)^check: .*$\", lambda m: m.group(0).replace(\" check-hash-w24\",\"\"), s, count=1);open(p,\"w\").write(s)"' \
      './ci/prover_checks/surface_closure.sh'

_tb="$(mktemp -t brief.XXXXXX.md)"; printf 'Fix `NoSuchSymbolXyz` in the prover.\n' > "$_tb"
if ./ci/check_brief_claims.sh "$_tb" >/dev/null 2>&1; then
  printf "  VACUOUS  %-38s gate stayed GREEN with broken input\n" "brief claims (phantom symbol)"; vac=$((vac+1))
else
  printf "  ok       %-38s goes RED when broken\n" "brief claims (phantom symbol)"; pass=$((pass+1))
fi
rm -f "$_tb"

_tb="$(mktemp -t brief.XXXXXX.md)"
printf 'The pin is `prover/validity/src/digest_w24.rs` at `%s`.\n' "0000000000000000000000000000000000000000" > "$_tb"
_out="$(./ci/check_brief_claims.sh "$_tb" 2>&1 || true)"
if printf '%s' "$_out" | grep -q "STALE HASH"; then
  printf "  ok       %-38s goes RED when broken\n" "brief claims (stale pinned hash)"; pass=$((pass+1))
else
  printf "  VACUOUS  %-38s no STALE HASH report (did the file fail to RESOLVE?)\n" "brief claims (stale pinned hash)"; vac=$((vac+1))
fi
rm -f "$_tb"

_tb="$(mktemp -t brief.XXXXXX.md)"
printf 'Pinned: `tx_wire.rs` at `%s`.\n' "$(git hash-object prover/validity/src/tx_wire.rs)" > "$_tb"
_out="$(./ci/check_brief_claims.sh "$_tb" 2>&1 || true)"
if printf '%s' "$_out" | grep -q "AMBIGUOUS"; then
  printf "  ok       %-38s goes RED when broken\n" "brief claims (ambiguous basename)"; pass=$((pass+1))
else
  printf "  VACUOUS  %-38s no AMBIGUOUS report (resolved by walk order?)\n" "brief claims (ambiguous basename)"; vac=$((vac+1))
fi
rm -f "$_tb"

_tb="$(mktemp -t brief.XXXXXX.md)"
printf 'See `digest_w24.rs:999999` for the fold.\n' > "$_tb"
_out="$(./ci/check_brief_claims.sh "$_tb" 2>&1 || true)"
if printf '%s' "$_out" | grep -q "BAD LINE REF"; then
  printf "  ok       %-38s goes RED when broken\n" "brief claims (line ref past EOF)"; pass=$((pass+1))
else
  printf "  VACUOUS  %-38s no BAD LINE REF report (did the file fail to RESOLVE?)\n" "brief claims (line ref past EOF)"; vac=$((vac+1))
fi
rm -f "$_tb"

probe "disabled caps (cap activated)" "prover/validity/src/bridge_release.rs" \
      "printf '\npub const RELEASE_EPOCH_CAP: u64 = 10;\n' >> prover/validity/src/bridge_release.rs" \
      'python3 docs/spec/tools/check_disabled_caps.py'

probe "disabled caps (Lean subdir)" "formal/Specie/Protocol/ValidBlock.lean" \
      "printf '\ndef RELEASE_EPOCH_CAP : Nat := 10\n' >> formal/Specie/Protocol/ValidBlock.lean" \
      'python3 docs/spec/tools/check_disabled_caps.py'

probe "disabled caps (node/src)" "node/src/chainstate/bridge_state.cpp" \
      "printf '\nstatic constexpr uint64_t RELEASE_EPOCH_CAP = 10;\n' >> node/src/chainstate/bridge_state.cpp" \
      'python3 docs/spec/tools/check_disabled_caps.py'

probe "reject-reason channels (dropped reason)" "docs/reject-reasons.md" \
      "perl -0pi -e 's/CoinbaseBadSalt/xx_removed_xx/g' docs/reject-reasons.md" \
      './ci/check_reject_channels.sh'

probe "bridge fold bindings (missing marker)" "prover/fold/specie-fold/tests/release_bridged_effect_binding.rs" \
      "perl -0pi -e 's/burn\.dest != coin\.dest REJECTED/dropped/' prover/fold/specie-fold/tests/release_bridged_effect_binding.rs" \
      './ci/check_fold_weld_faithfulness.sh'

probe "bounded-parse (eager alloc DoS)" "prover/validity/src/tx_wire.rs" \
      "perl -0pi -e 's/let mut txs = Vec::new\(\);/let mut txs = Vec::with_capacity(n_tx);/' prover/validity/src/tx_wire.rs" \
      'python3 -m unittest discover -s ci/prover_checks -p test_source_guards.py'

probe "outcome matrix (untracked variant)" "prover/validity/src/bridge_release.rs" \
      "perl -0pi -e 's/(pub enum ReleaseError \{)/\$1\n    ProbeUntrackedOutcome,/' prover/validity/src/bridge_release.rs" \
      './ci/check_outcome_matrix.sh'

probe "leaf-field census (golden drift)" "formal/extracted/component_field_coverage.txt" \
      "perl -0pi -e 's/min-refs 25/min-refs 26/' formal/extracted/component_field_coverage.txt" \
      '(cd prover/validity && cargo test --release --test component_field_census component_leaf_field_census)' 1

probe "KAT consumer map (phantom checker)" "conformance/KAT-CONSUMERS.md" \
      "perl -0pi -e 's/(## Reference consumers[^\n]*\n)/\$1\nphantom cites check_doesnotexist_kats.cpp\n/' conformance/KAT-CONSUMERS.md" \
      './ci/check_kat_independence.sh'

mutate_coinbase_salt() {
  python3 - <<'PY'
from pathlib import Path
import re

path = Path("conformance/coinbase_kats.json")
source = path.read_text()
mutated, count = re.subn(
    r'("salt": ")([0-9a-f])',
    lambda match: match[1] + ("1" if match[2] == "0" else "0"),
    source,
    count=1,
)
assert count == 1 and mutated != source
path.write_text(mutated)
PY
}
probe "coinbase-salt KAT (corrupted salt)" "conformance/coinbase_kats.json" \
      'mutate_coinbase_salt' \
      '(cd node/consensus && make check-coinbase-kats)'

probe "emission-supply direct test (corrupted terminal)" "node/test/consensus/reference/check_emission_supply.cpp" \
      "perl -0pi -e 's/20999947480000ULL/20999947480001ULL/' node/test/consensus/reference/check_emission_supply.cpp" \
      '(cd node/consensus && make check-emission-supply)'

mutate_bridge_sample_coin() {
  python3 - <<'PY'
import json
from pathlib import Path
p = Path("conformance/bridge_mint_kats.json")
d = json.loads(p.read_text())
coin = d["sample_release"]["released_coin"]
d["sample_release"]["released_coin"] = ("1" if coin[0] == "0" else "0") + coin[1:]
p.write_text(json.dumps(d, indent=2) + "\n")
PY
}

probe "bridge-mint KAT (corrupted coin)" "conformance/bridge_mint_kats.json" \
      'mutate_bridge_sample_coin' \
      '(cd node/consensus && make check-bridge-mint-kats)'

probe "state KAT (corrupted r1)" "conformance/state_kats.json" \
      "perl -0pi -e 's/(\"r1\": \")([0-9a-f])/\$1.(\$2 eq q(0)?q(1):q(0))/e' conformance/state_kats.json" \
      '(cd node/consensus && make check-state-kats)'

probe "wallet-recovery KAT (owner dedup conflict)" "conformance/wallet_kats.json" \
      "perl -0pi -e 's/(\"recovery\":.*?)(1f442f6d24740be32df27de74d923a54580e89955a12e8de37830f2d66954dfb10288eec7a8413d669821e437e6851c1)/\$1.\"3bb592551593b5a7358e89033cec047c401b9c853a18d88151853bb929c14329295a76d5433b239b32468270787e7a20\"/se' conformance/wallet_kats.json" \
      '(cd node/consensus && make check-recover-kats)'

probe "panic=unwind guard (panic=abort injected)" "prover/fold/Cargo.toml" \
      'perl -0pi -e "s/(\[profile\.test\]\n)/\$1panic = \"abort\"\n/" prover/fold/Cargo.toml' \
      './ci/check_panic_unwind.sh'

probe "gate self-check (unparseable ci script)" "ci/check_reject_channels.sh" \
      'printf "\nif [ 1 = 1 ]\n" >> ci/check_reject_channels.sh' \
      './ci/check_gate_parses.sh'

probe "lean span pin (grouping gate drift)" "prover/validity/src/air/block_tx24.rs" \
      "perl -i -pe 's/one\.clone\(\) - prevdel\.clone\(\)/one.clone() - anydel.clone()/ if /stxs\.clone\(\) - sdel\.clone\(\)/' prover/validity/src/air/block_tx24.rs" \
      './ci/lean_span_pin.sh'

echo ""
echo "  $pass gate(s) proven able to fail; $vac VACUOUS"
[ $vac -eq 0 ] || { echo "==== NEGATIVE CONTROLS FAILED — a gate is not protecting anything ===="; exit 1; }
echo "==== negative controls: GREEN ===="
