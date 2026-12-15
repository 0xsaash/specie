#!/usr/bin/env bash
# Mutation census: runs the constraint mutation sweep over every AIR listed in tools/air_tests.toml.
# Each manifest line is `air_file | test1,test2`. For each AIR it calls tools/mutation_run.sh and
# collects the killed and surviving constraint counts.
#
# Usage: tools/mutation_census.sh [air_file_substr]
#   The optional argument keeps only AIRs whose path contains it.
#
# Outputs: /tmp/mut_census.txt (table) and /tmp/mut_census.json
# ([{air, constraints, killed, survived:[K...]}]); per-AIR progress goes to stdout.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
MANIFEST=tools/air_tests.toml
FILTER="${1:-}"
OUT_TXT=/tmp/mut_census.txt
OUT_JSON=/tmp/mut_census.json

: >"$OUT_TXT"
echo "[" >"$OUT_JSON"
first=1

while IFS= read -r line; do
  line="${line%%#*}"
  line="$(echo "$line" | xargs)"
  [ -z "$line" ] && continue
  air="$(echo "$line" | cut -d'|' -f1 | xargs)"
  tests_csv="$(echo "$line" | cut -d'|' -f2 | xargs)"
  [ -n "$FILTER" ] && case "$air" in *"$FILTER"*) ;; *) continue ;; esac
  IFS=',' read -r -a tests <<< "$tests_csv"

  echo "==================================================================="
  echo ">>> $air   tests: ${tests[*]}"
  log="/tmp/mut_census_$(basename "$air" .rs).log"
  bash tools/mutation_run.sh "$air" "${tests[@]}" 2>&1 | tee "$log"

  rep=$(grep -E 'constraints: [0-9]+ \| killed:' "$log" | tail -1)
  n=$(echo "$rep"  | sed -nE 's/.*constraints: ([0-9]+).*/\1/p')
  k=$(echo "$rep"  | sed -nE 's/.*killed: ([0-9]+).*/\1/p')
  s=$(grep -E '^SURVIVORS' "$log" | sed -nE 's/.*: (.*)$/\1/p')
  [ -z "$n" ] && { n=0; k=0; }
  sj="[]"; [ -n "${s:-}" ] && sj="[$(echo "$s" | tr ' ' ',')]"
  printf "%-30s constraints=%-4s killed=%-4s survivors=[%s]\n" "$(basename "$air")" "$n" "$k" "${s:-}" >>"$OUT_TXT"

  [ $first -eq 0 ] && echo "," >>"$OUT_JSON"
  first=0
  printf '  {"air": "%s", "constraints": %s, "killed": %s, "survived": %s}' "$(basename "$air")" "${n:-0}" "${k:-0}" "$sj" >>"$OUT_JSON"
done < "$MANIFEST"

echo "" >>"$OUT_JSON"
echo "]" >>"$OUT_JSON"

echo
echo "==== CENSUS COMPLETE ===="
cat "$OUT_TXT"
echo
echo "table: $OUT_TXT   json: $OUT_JSON"
