#!/bin/bash
# Re-translate the full twin of the wire decoder with the field modules opaque.
# The design keeps the field interpretation abstract, so Aeneas must not build MontyField31's
# trait instances; doing so demands a body for `MONTY_MASK.default` and fails on an unresolved
# KoalaBear instance. Runs charon, then aeneas, on a pilot checkout of this repository.
# Overridable paths: WIRE_HOME, WIRE_AENEAS, WIRE_PILOT.
set -uo pipefail
WIRE_HOME="${WIRE_HOME:-$HOME/.cache/specie-wire}"
PILOT="${WIRE_PILOT:-$WIRE_HOME/pilot}"
export PATH="${WIRE_AENEAS:-$WIRE_HOME/aeneas}/tools:$HOME/.cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
cd "$PILOT/prover/validity"
nice -n 15 charon cargo --preset=aeneas \
  --start-from "crate::tx_wire::producer_body_v2_rec" \
  --opaque "crate::tx_wire::parse_tx" \
  --opaque "crate::tx_wire::parse_releases" \
  --opaque "crate::tx_wire::parse_matured" \
  --opaque "crate::tx_wire::parse_release_witnesses" \
  --opaque "crate::tx_wire::word_from_bytes_12" \
  --opaque "crate::tx_wire::word_from_bytes_checked_12" \
  --opaque "crate::tx_wire::is_canonical_word12_bytes" \
  --opaque "p3_monty_31::*" \
  --opaque "p3_koala_bear::*" \
  --opaque "crate::poseidon2::*" \
  --opaque "crate::poseidon2_w24::*" \
  --dest-file "$PILOT/full_v2_w.llbc" -- --lib 2>&1 | tail -3
nice -n 15 aeneas "$PILOT/full_v2_w.llbc" -backend lean -split-files -sequential \
  -dest "$PILOT/lean-full-w" 2>&1 | tr '\r' '\n' | grep -aE "^\[Error\]|^Source:|Generated:" | head -10
echo DONE
