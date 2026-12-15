#!/usr/bin/env bash
# Lint gate for the wallet specification (docs/spec/specie-wallet-spec.tex).
# Runs four checks: the worked example and tags match conformance/wallet_kats.json,
# the TeX compiles with no undefined references, control sequences or duplicate labels,
# the source has no stray control characters, and the replay-blob layout and the consensus
# spec's canonical-digest expiry limbs that the wallet spec refers to are present.
# Requires python3 and pdflatex. Exits non-zero on the first failure.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
red(){ printf '\033[31m%s\033[0m\n' "$*"; }
grn(){ printf '\033[32m%s\033[0m\n' "$*"; }
fail(){ red "WALLET-SPEC-LINT FAILED: $*"; exit 1; }

spec="docs/spec/specie-wallet-spec.tex"
tex_out="$(mktemp -d "${TMPDIR:-/tmp}/specie-wallet-spec-lint.XXXXXX")"
trap 'rm -rf "$tex_out"' EXIT

echo "== [1/4] worked example + tags bound to conformance/wallet_kats.json =="
python3 docs/spec/tools/check_wallet_spec.py \
  || fail "wallet spec drifted from wallet_kats.json (see above) — reconcile the copied values"

echo "== [2/4] compile hygiene (undefined refs / control seqs / duplicate labels) =="
log="$tex_out/specie-wallet-spec.log"
( cd docs/spec && for i in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$tex_out" specie-wallet-spec.tex >/dev/null 2>&1 \
      || { red "  pdflatex pass $i failed"; tail -30 "$log"; exit 1; }
  done ) || fail "pdflatex did not compile"
grep -qE 'Reference .* undefined|Citation .* undefined|LaTeX Warning: There were undefined references' "$log" \
  && fail "undefined references/citations"
grep -qE 'Undefined control sequence' "$log" && fail "undefined control sequence"
grep -qE 'multiply defined|multiply-defined' "$log" && fail "multiply-defined labels"
grn "  no undefined refs / control sequences / duplicate labels"

echo "== [3/4] source hygiene (no stray control chars) =="
if LC_ALL=C grep -nP '[\x00-\x08\x0b\x0d\x1b]' "$spec" >/dev/null 2>&1; then
  LC_ALL=C grep -nP '[\x00-\x08\x0b\x0d\x1b]' "$spec" | head
  fail "control characters in $spec (perl-escape corruption?)"
fi
grn "  no control characters in the source"

echo "== [4/4] structural layout/formula sentinels (the expiry-drift class) =="
grep -qF 'fee\_max} \,\Vert\, \texttt{u64 } \mathit{expiry\_height}' "$spec" \
  || fail "replay_blob layout must carry 'u64 expiry_height' after fee_max (wallet_kdf.rs encode_replay_blob)"
python3 - <<'PY' || fail "wallet canonical-digest reference or consensus expiry limbs are missing"
from pathlib import Path
wallet = Path('docs/spec/specie-wallet-spec.tex').read_text()
main = Path('docs/spec/specie-data-structures-spec.tex').read_text()
assert r'Def.\ \emph{Canonical digest}' in wallet
section = main.split(r'\begin{definition}[Canonical digest]\label{def:digest}', 1)[1].split(r'\end{definition}', 1)[0]
assert r'$(e_0,e_1)$' in section and r'those of $\mathit{expiry\_height}$' in section
assert r'W_0=[' in section and 'f_0,f_1,e_0,e_1,' in section
PY
grn "  replay_blob expiry and the referenced canonical expiry limbs are present"

echo
grn "WALLET-SPEC-LINT GREEN — wallet spec bound to wallet_kats.json, compile + source + structure clean."
