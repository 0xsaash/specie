#!/usr/bin/env bash
# Checks that every OP_*/DOM_* consensus constant declared in the prover crates is classified.
#
# The manifest maps each name to one of: exported in consensus_constants.json (cc:), pinned by
# value in a KAT, pinned through a KAT-pinned root, wallet-layer (pinned in wallet_kats.json),
# unused, dead, or a fold-daemon socket opcode. Unclassified names, missing export keys,
# ambiguous declarations and values absent from the conformance files fail the gate.
# Value freshness is checked separately.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

CC=conformance/consensus_constants.json

manifest() {
  case "$1" in
    OP_INPUT_DELETE)            echo "cc:op_input_delete" ;;
    OP_OUTPUT_INSERT)           echo "cc:op_output_insert" ;;
    OP_COINBASE_INSERT)         echo "cc:op_coinbase_insert" ;;
    OP_BRIDGE_LOCK_RESERVE)     echo "cc:op_bridge_lock_reserve" ;;
    OP_BRIDGE_RELEASE_INSERT)   echo "cc:op_bridge_release" ;;
    OP_BRIDGE_REGISTER_INSERT)  echo "cc:op_bridge_register" ;;
    DOM_BRIDGE_MINT)            echo "cc:dom_bridge_mint" ;;
    DOM_LAST_OUTPUT)            echo "cc:dom_last_output" ;;
    DOM_VK_COMMIT)              echo "cc:dom_vk_commit" ;;
    DOM_BURN_BATCH)             echo "cc:dom_burn_batch" ;;
    DOM_TREE)                   echo "cc:dom_tree" ;;
    DOM_HIST_LEAF)              echo "cc:dom_hist_leaf" ;;
    DOM_HIST_NODE)              echo "cc:dom_hist_node" ;;
    DOM_HIST_BAG)               echo "cc:dom_hist_bag" ;;
    DOM_CHAIN_ID|DOM_DIGEST|DOM_REGISTRY|DOM_NULLIFIER|DOM_BRIDGE_SALT|DOM_CHAIN|DOM_PK) echo "kat" ;;
    DOM_BRIDGE_COIN) echo "retired" ;;
    DOM_BRIDGE_ROOT) echo "root" ;;
    DOM_POW)                    echo "cc:pow_dom" ;;
    DOM_POW_OUTER)              echo "cc:pow_dom_outer" ;;
    DOM_EXEC|DOM_TXROOT) echo "dead" ;;
    # Fold-daemon socket tags only; they appear in no block or signed message.
    # A consensus op must never be added here to silence this gate.
    OP_PROVE|OP_RESET|OP_VK|OP_SHUTDOWN|OP_VERIFY|OP_STATUS|OP_REGENESIS|OP_SCREEN_RELEASE|OP_PROVE_BUNDLE|OP_PROTO_VERSION)
      echo "foldrpc" ;;
    DOM_WSK|DOM_WKP|DOM_DRV|DOM_SALT|DOM_BNCE|DOM_RSALT|DOM_VLT) echo "wallet" ;;
    *) echo "UNCLASSIFIED" ;;
  esac
}

const_hex() {
  local decls; decls=$(grep -rhE "pub const $1: u32 *=" prover/validity/src prover/fold/specie-fold/src --include='*.rs' 2>/dev/null)
  if [ "$(printf '%s\n' "$decls" | grep -c .)" -gt 1 ]; then
    echo "AMBIGUOUS"; return
  fi
  printf '%s\n' "$decls" \
    | sed -E 's/.*=[[:space:]]*//; s/;.*//; s/0x//; s/_//g; s/[[:space:]]//g' | tr 'A-F' 'a-f'
}

names=$(grep -rhoE "pub const (OP|DOM)_[A-Z_0-9]+" prover/validity/src prover/fold/specie-fold/src --include='*.rs' 2>/dev/null | awk '{print $3}' | sort -u)
fail=0
for n in $names; do
  cls=$(manifest "$n")
  case "$cls" in
    UNCLASSIFIED)
      echo "  UNCLASSIFIED: $n has no manifest entry — export it to $CC (cc:), or record its KAT (kat/wallet)."
      fail=1 ;;
    cc:*)
      key="${cls#cc:}"
      grep -qE "\"$key\"" "$CC" || { echo "  MISSING: $n -> \"$key\" is not in consensus_constants.json"; fail=1; } ;;
    kat)
      hx=$(const_hex "$n")
      if [ "$hx" = AMBIGUOUS ]; then
        echo "  AMBIGUOUS: $n is declared in more than one module — one consensus constant, one owning module"; fail=1
      elif [ -z "$hx" ] || ! grep -riqE "$hx" conformance/*.json; then
        echo "  UNBOUND: $n (0x$hx) — its value is in NO conformance file (classify cc: and export, or add a KAT)"; fail=1
      fi ;;
    root|dead|retired|foldrpc)
      : ;;
    wallet)
      hx=$(const_hex "$n")
      if [ "$hx" = AMBIGUOUS ]; then
        echo "  AMBIGUOUS: $n is declared in more than one module — one consensus constant, one owning module"; fail=1
      elif [ -z "$hx" ] || ! grep -riqE "$hx" conformance/wallet_kats.json; then
        echo "  WALLET-UNBOUND: $n (0x$hx) not in wallet_kats.json"; fail=1
      fi ;;
  esac
done

if [ "$fail" -ne 0 ]; then
  echo "FAIL: a consensus constant is not exported / not classified. See lines above."
  exit 1
fi
echo "EXPORT-COMPLETENESS: every consensus OP_*/DOM_* is exported or classified-bindable ✓"
