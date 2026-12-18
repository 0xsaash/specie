#!/usr/bin/env bash
# Run the release record's mutation matrices across clean checkouts of one commit, then merge
# their evidence directories for release assembly.
#
# Usage: ci/mutants_shards.sh <commit> <checkout> <checkout> [<checkout>...]   (at least 2 checkouts)
#
# This tree must be at <commit>; dirty checkouts are refused. The two fold matrices are sharded
# across all checkouts and the short runners are spread round-robin.
# Exit 1 unless every runner passes.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
[ $# -ge 3 ] || { echo "usage: $0 <commit> <checkout> <checkout> [<checkout>...]"; exit 2; }
RC=$1; shift; CHECKOUTS=("$@"); N=${#CHECKOUTS[@]}
FULL=$(git -C "$ROOT" rev-parse --verify "$RC^{commit}")
SHORT=${FULL:0:10}
[ "$(git -C "$ROOT" rev-parse HEAD)" = "$FULL" ] || { echo "this tree ($(git -C "$ROOT" rev-parse --short HEAD)) is not at $RC — the record binds HEAD"; exit 1; }

echo "== fast-forwarding $N checkouts to $SHORT"
for d in "${CHECKOUTS[@]}"; do
  [ -z "$(git -C "$d" status --porcelain --untracked-files=no)" ] || { echo "  $d is DIRTY — refusing (a -dirty run is not evidence)"; exit 1; }
  git -C "$d" fetch -q "$ROOT" HEAD && git -C "$d" merge -q --ff-only "$FULL" && echo "  $d @ $(git -C "$d" rev-parse --short HEAD)"
done

# Runners run serially per checkout: the fold build compiles the prover crate, so a concurrent
# mutation there would leak into the fold baseline.
SHORT_RUNNERS=(block_tx24 requirements fold_bridge fold_wrap registry_index)
echo "== launching $N checkout scripts"
for i in $(seq 1 "$N"); do
  d=${CHECKOUTS[$((i-1))]}
  jobs="fold_step:--shard=$i/$N fold_release:--shard=$i/$N"
  for k in "${!SHORT_RUNNERS[@]}"; do [ $(( k % N )) -eq $(( i - 1 )) ] && jobs="$jobs ${SHORT_RUNNERS[$k]}:"; done
  cat > "/tmp/mutants_c$i.sh" <<EOF
source ~/.cargo/env 2>/dev/null || true
cd $d
for job in $jobs; do
  r=\${job%%:*}; args=\${job#*:}
  echo "=== \$r c$i START \$(date) @ \$(git rev-parse --short HEAD)"
  python3 ci/mutants_\$r.py \$args > /tmp/raw_mutants_\${r}_c$i.log 2>&1
  echo "=== \$r c$i exit \$? \$(date)"
  grep -E "MATRIX|PASS —|FAIL —|!!|Traceback|HARNESS" /tmp/raw_mutants_\${r}_c$i.log | cut -c1-200
done
echo "=== checkout $i DONE \$(date)"
EOF
  (setsid nohup bash "/tmp/mutants_c$i.sh" > "/tmp/mutants_c$i.log" 2>&1 < /dev/null &)
  echo "  c$i ($d): $jobs"
done

echo "== waiting"
sleep 5
while pgrep -f "bash /tmp/mutants_c[0-9]" > /dev/null; do sleep 120; done
for f in /tmp/mutants_c*.log; do echo "--- $f"; grep -E "^=== |PASS —|FAIL —|!!" "$f" | cut -c1-160; done

echo "== merging run dirs at $SHORT into $ROOT/ci/mutants_out"
for d in "${CHECKOUTS[@]}"; do
  for r in "$d"/ci/mutants_out/*/*-"$SHORT"*/; do
    [ -f "$r/matrix.json" ] || continue
    case "$r" in *-dirty/) echo "  skip dirty $r"; continue;; esac
    runner=$(basename "$(dirname "$r")"); name=$(basename "$r")
    mkdir -p "$ROOT/ci/mutants_out/$runner"
    [ -e "$ROOT/ci/mutants_out/$runner/$name" ] || { cp -r "$r" "$ROOT/ci/mutants_out/$runner/$name" && echo "  merged $runner/$name"; }
  done
done

echo "== record status per runner @ $SHORT"
cd "$ROOT" && python3 - "$FULL" <<'EOF'
import sys; sys.path.insert(0, "ci"); import release_record as rr
m = rr.mutation_matrices(sys.argv[1]); bad = 0
for k, v in m.items():
    extra = v.get("missing_rows") or v.get("why") or ""
    print(f"  {k:16} {v['status']:11} rows={v.get('rows','-')} runs={len(v.get('runs', []))} {extra}")
    bad += v["status"] != "PASS"
sys.exit(1 if bad else 0)
EOF
