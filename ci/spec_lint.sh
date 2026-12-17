#!/usr/bin/env bash
# Spec-lint gate: keeps the LaTeX specs bound to their machine-readable sources.
# It catches drift that a clean compile does not. The nine checks are: generated constants and
# conformance-export agreement, spec version agreement, compile hygiene of both specs,
# control characters in the source, no literal header offsets in prose, domain-tag registry
# agreement, wallet-spec version pin, format-version pin, and launch-disabled bridge caps.
#
# Usage: ci/spec_lint.sh   (needs python3 and pdflatex)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
red(){ printf '\033[31m%s\033[0m\n' "$*"; }
grn(){ printf '\033[32m%s\033[0m\n' "$*"; }
fail(){ red "SPEC-LINT FAILED: $*"; exit 1; }

spec="docs/spec/specie-data-structures-spec.tex"
cc="conformance/consensus_constants.json"
tex_out="$(mktemp -d "${TMPDIR:-/tmp}/specie-spec-lint.XXXXXX")"
trap 'rm -rf "$tex_out"' EXIT

echo "== [1/9] consts.tex single-sourced from the conformance export =="
python3 docs/spec/tools/gen_spec_consts.py --check \
  || fail "docs/spec/generated/consts.tex is stale — run 'python3 docs/spec/tools/gen_spec_consts.py' and commit"
grn "  consts.tex matches conformance/consensus_constants.json"
python3 docs/spec/tools/check_reject_ordinals.py --selftest > /dev/null \
  || fail "the explicit reject-ordinal checker failed its self-test"
python3 docs/spec/tools/check_reject_ordinals.py \
  || fail "explicit reject ordinals or reserved-table rows disagree with the conformance export"
python3 docs/spec/tools/check_spec_genesis_roots.py --selftest > /dev/null \
  || fail "the App:kat genesis-root check does not detect a perturbed root (the check itself is broken)"
python3 docs/spec/tools/check_spec_genesis_roots.py \
  || fail "an App:kat genesis root disagrees with the conformance export (see above)"
python3 docs/spec/tools/gen_spec_artifacts.py \
  || fail "spec artifact bundle or source-derived limits are stale — review and re-pin the bundle"
python3 docs/spec/tools/check_poseidon2_w24_profile.py \
  || fail "width-24 Poseidon2 profile differs from its KAT or production Rust pins"
python3 docs/spec/tools/check_spec_proof_pis.py --selftest > /dev/null \
  || fail "proof PI checker failed its negative controls"
python3 docs/spec/tools/check_spec_proof_pis.py \
  || fail "spec proof PI counts or offsets differ from source and pinned fold keys"
python3 docs/spec/tools/check_release_profile.py \
  || fail "the designated verifier snapshot, artifacts or recorded acceptance evidence disagree"

echo "== [2/9] spec version agreement (spec <-> VERSION <-> export) =="
sv_spec="$(grep -oE '\\date\{v[0-9]+\.[0-9]+' "$spec" | head -1 | grep -oE '[0-9]+\.[0-9]+')"
sv_ver="$(grep -oE '"spec_version"[^,]*' conformance/VERSION | grep -oE '[0-9]+\.[0-9]+')"
sv_cc="$(grep -oE '"spec_version"[^,]*' "$cc" | grep -oE '[0-9]+\.[0-9]+')"
[ -n "$sv_spec" ] || fail "could not parse spec version from $spec \\date"
[ "$sv_spec" = "$sv_ver" ] && [ "$sv_spec" = "$sv_cc" ] \
  || fail "spec version mismatch: spec=$sv_spec VERSION=$sv_ver export=$sv_cc"
grn "  spec = VERSION = export = v$sv_spec"

echo "== [3/9] compile hygiene (undefined refs / control seqs / duplicate labels) =="
for doc in specie-data-structures-spec specie-wallet-spec; do
  log="$tex_out/$doc.log"
  ( cd docs/spec && for i in 1 2 3; do
      pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$tex_out" "$doc.tex" >/dev/null 2>&1 \
        || { red "  pdflatex $doc pass $i failed"; tail -30 "$log"; exit 1; }
    done ) || fail "pdflatex did not compile $doc"
  grep -qE 'Reference .* undefined|Citation .* undefined|LaTeX Warning: There were undefined references' "$log" \
    && fail "$doc: undefined references/citations (run pdflatex and inspect the .log)"
  grep -qE 'Undefined control sequence' "$log" && fail "$doc: undefined control sequence"
  grep -qE 'multiply defined|multiply-defined' "$log" && fail "$doc: multiply-defined labels"
done
grn "  no undefined refs / control sequences / duplicate labels"

echo "== [4/9] source hygiene (no stray control chars) =="
if LC_ALL=C grep -nP '[\x00-\x08\x0b\x0d\x1b]' "$spec" >/dev/null 2>&1; then
  LC_ALL=C grep -nP '[\x00-\x08\x0b\x0d\x1b]' "$spec" | head
  fail "control characters in $spec (perl-escape corruption?)"
fi
grn "  no control characters in the source"

echo "== [5/9] no literal header offsets in prose (must use \\valOff* macros) =="
if grep -nE 'offset[~ ]+\$?[0-9]' "$spec" >/dev/null; then
  grep -nE 'offset[~ ]+\$?[0-9]' "$spec"
  fail "literal header offset in the spec — use the \\valOff* macro (\S ref to def:header)"
fi
grn "  no literal header offsets outside the \\valOff* macros"

echo "== [6/9] domain-tag registry agreement (MUST-agree clause) =="
python3 docs/spec/tools/check_domain_tags.py --selftest > /dev/null \
  || fail "the domain-tag checker does not detect a perturbed registry/production pair (the check itself is broken)"
python3 docs/spec/tools/check_domain_tags.py \
  || fail "a DOM_* tag disagrees with the registry, with production, or has no registry row (\S domainsep)"

echo "== [7/9] wallet-spec version pin (data-structures spec <-> companion wallet spec) =="
ws="docs/spec/specie-wallet-spec.tex"
wsv_pin="$(grep -oE '\\newcommand\{\\walletspecver\}\{[0-9.]+\}' "$spec" | grep -oE '[0-9]+\.[0-9]+')"
wsv_doc="$(grep -oE '\\date\{v[0-9]+\.[0-9]+' "$ws" | grep -oE '[0-9]+\.[0-9]+')"
[ -n "$wsv_pin" ] || fail "could not parse \\walletspecver from $spec"
[ -n "$wsv_doc" ] || fail "could not parse the wallet spec version from $ws"
[ "$wsv_pin" = "$wsv_doc" ] \
  || fail "wallet-spec pin v$wsv_pin != companion $ws v$wsv_doc — update \\walletspecver"
grn "  wallet-spec pin v$wsv_pin matches $ws"

echo "== [8/9] formatVersion pin =="
hdr="docs/spec/specie-data-structures-spec.tex"
rs="prover/validity/src/header.rs"
cpp="node/src/chainstate/validation.hpp"
fv_spec="$(grep -oE '\\newcommand\{\\specFormatVersion\}\{[0-9]+\}' "$hdr" | grep -oE '[0-9]+')"
fv_code="$(grep -oE 'pub const FORMAT_VERSION: u32 = [0-9]+' "$rs" | grep -oE '[0-9]+$')"
fv_cpp="$(grep -oE 'static constexpr int32_t BLOCK_FORMAT_VERSION = [0-9]+' "$cpp" | grep -oE '[0-9]+$')"
[ -n "$fv_spec" ] || fail "could not parse \\specFormatVersion from $hdr"
[ -n "$fv_code" ] || fail "could not parse FORMAT_VERSION from $rs"
[ -n "$fv_cpp" ] || fail "could not parse BLOCK_FORMAT_VERSION from $cpp"
[ "$fv_spec" = "$fv_code" ] \
  || fail "\\specFormatVersion = $fv_spec but $rs FORMAT_VERSION = $fv_code"
[ "$fv_spec" = "$fv_cpp" ] \
  || fail "\\specFormatVersion = $fv_spec but $cpp BLOCK_FORMAT_VERSION = $fv_cpp"
grn "  \\specFormatVersion = $fv_spec == $rs FORMAT_VERSION == $cpp BLOCK_FORMAT_VERSION"

echo
echo "== [9/9] launch-disabled bridge caps stay disabled =="
python3 docs/spec/tools/check_disabled_caps.py \
  || fail "a launch-disabled bridge cap looks activated — schedule the model obligations first"

grn "SPEC-LINT GREEN — spec bound to the export, versions aligned, compile + source clean, offsets/tags/wallet-pin/formatVersion consistent."
