# Run every Lean generator twice, in dependency order, and report whether the output is stable.
#
# The generator list comes from check_perm_complete_gen_fresh.py plus a fixed set of extra
# generators. Pass 2 should leave the formal/ diff identical to pass 1; a changed checksum
# means a generator reads another generator's output and the chain has not converged.
# Set SPECIE_ROOT to override the repository root.

cd "${SPECIE_ROOT:-$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/../.." && pwd)}" || exit 1
export SPECIE_ROOT="${SPECIE_ROOT:-$PWD}"
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
LIST=$(grep -o '"ci/lean/gen_[a-z_0-9]*\.py"' ci/lean/check_perm_complete_gen_fresh.py | tr -d '"')
EXTRA="ci/lean/gen_lane_txmsg.py ci/lean/gen_lane_sat.py ci/lean/gen_lane_range.py ci/lean/gen_lane_reset.py ci/lean/gen_shape_sat.py ci/lean/gen_ident_sat.py ci/lean/gen_zero_sat.py ci/lean/gen_hb_of.py ci/lean/gen_hb_masks.py ci/lean/gen_col_congr.py ci/lean/gen_wired_inst.py ci/lean/gen_perm_windows.py"
echo "$LIST" | grep -c . 
for pass in 1 2; do
  echo "== pass $pass"
  for g in $LIST $EXTRA; do
    nice -n 12 python3 $g > "${TMPDIR:-/tmp}/chain_$$.out" 2>&1; rc=$?
    echo "$g rc=$rc"
    [ $rc -ne 0 ] && tail -3 "${TMPDIR:-/tmp}/chain_$$.out"
  done
  git diff --stat -- formal | tail -1
  git diff -- formal | md5sum
done
echo CHAINDONE
