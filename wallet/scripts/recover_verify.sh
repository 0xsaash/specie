#!/usr/bin/env bash
# recover_verify.sh: live acceptance for the seed-only recovery flow behind the UI's Restore screen.
# Runs specied and two walletd instances that share ONE seed but keep SEPARATE keychains, which
# models restoring the same seed into a fresh wallet. A rotates to a non-trivial address and is
# funded; B knows nothing of that address until it runs `rescan` (the RPC the UI calls after
# importmnemonic). Checks that B sees nothing before rescan and recovers the funds after it.
# Usage: wallet/scripts/recover_verify.sh (expects binaries under $ROOT/build)
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SPECIED="$ROOT/build/specied"; WALLETD="$ROOT/build/wallet/walletd/specie-walletd"
NODE_DD=/tmp/uc-rec-node.$$; A_DD=/tmp/uc-rec-a.$$; B_DD=/tmp/uc-rec-b.$$
NCK="$NODE_DD/regtest/.cookie"
free_port(){ local p; while :; do p=$(( (RANDOM % 20000) + 20000 )); case " $* " in *" $p "*) continue;; esac
             (exec 3<>"/dev/tcp/127.0.0.1/$p") 2>/dev/null || { echo "$p"; return; }; done; }
NP=$(free_port); AP=$(free_port "$NP"); BP=$(free_port "$NP" "$AP")
SEED="42$(printf '0%.0s' {1..126})"
fail=0
ok(){ printf '  [PASS] %s\n' "$1"; }
no(){ printf '  [FAIL] %s\n' "$1"; fail=1; }
cleanup(){ pkill -f "datadir=$NODE_DD" 2>/dev/null||true; pkill -f "datadir=$A_DD" 2>/dev/null||true; pkill -f "datadir=$B_DD" 2>/dev/null||true; }
trap cleanup EXIT INT TERM
cleanup; sleep 1
rm -rf "$NODE_DD" "$A_DD" "$B_DD"; mkdir -p "$NODE_DD" "$A_DD" "$B_DD"

echo "== launch specied + walletd A + walletd B (same seed, separate keychains) =="
"$SPECIED" --chain=regtest --datadir="$NODE_DD" --rpc --rpcport=$NP >/tmp/rec-node.log 2>&1 &
until [ -s "$NCK" ]; do sleep 0.5; done
"$WALLETD" --chain=regtest --datadir="$A_DD" --rpcport=$AP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --seed-hex="$SEED" >/tmp/rec-a.log 2>&1 &
"$WALLETD" --chain=regtest --datadir="$B_DD" --rpcport=$BP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --seed-hex="$SEED" >/tmp/rec-b.log 2>&1 &
until grep -q listening /tmp/rec-a.log && grep -q listening /tmp/rec-b.log; do sleep 1; done; sleep 1

CKA=$(cat "$A_DD/.cookie"); CKB=$(cat "$B_DD/.cookie")
A(){ curl -s --user "$CKA" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$AP/; }
B(){ curl -s --user "$CKB" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$BP/; }
jget(){ echo "$1" | sed "s/.*\"$2\":\"\([^\"]*\)\".*/\1/"; }
jnum(){ echo "$1" | sed "s/.*\"$2\":\([0-9-]*\).*/\1/"; }

echo "== 1. A's receiving address is STATIC + reusable (XMSS tree; rotation is retirement-driven, not per-call) =="
A0=$(jget "$(A getaddress)" address)
NA=$(A getnewaddress); A1=$(jget "$NA" address); IDX=$(jnum "$NA" address_index)
[ -n "$A1" ] && [ "$A1" = "$A0" ] && ok "getnewaddress returns the stable active address (index $IDX, reusable)" || no "expected the stable reusable active address (a0=$A0 a1=$A1 idx=$IDX)"

echo "== 2. fund A's active (index $IDX) address: minetowallet past maturity =="
MR=$(A minetowallet '[129]'); TIP=$(jnum "$MR" height)
BAL_A=$(jnum "$(A getbalance)" confirmed_units)
[ "${TIP:-0}" -ge 129 ] && [ "${BAL_A:-0}" -gt 0 ] && ok "A funded at index $IDX: confirmed $BAL_A units (tip $TIP)" || no "A funding (tip=$TIP bal=$BAL_A; $MR)"

echo "== 3. B (fresh restore, same seed) sees NOTHING before rescan =="
BAL_B0=$(jnum "$(B getbalance)" confirmed_units)
[ "${BAL_B0:-0}" -eq 0 ] && ok "B balance before rescan = 0 (the funded address is beyond B's known set)" || no "B should be empty pre-rescan (got $BAL_B0)"

echo "== 4. B runs rescan WITH restore=true (the RPC the UI's Restore screen calls) =="
RS=$(B rescan '[true]'); SC=$(jnum "$RS" spendable_coins); RB=$(jnum "$RS" balance_units); HRI=$(jnum "$RS" highest_receive_index)
if echo "$RS" | grep -q '"error"'; then no "rescan errored: $RS"; else
  [ "${SC:-0}" -gt 0 ] && [ "${RB:-0}" -eq "${BAL_A:-0}" ] && ok "rescan recovered $SC coin(s), balance $RB units == A ($BAL_A), highest receive index $HRI" \
    || no "rescan result (coins=$SC bal=$RB vs A=$BAL_A; $RS)"
fi

echo "== 5. B balance AFTER rescan matches A (funds rediscovered + tracked) =="
BAL_B1=$(jnum "$(B getbalance)" confirmed_units)
[ "${BAL_B1:-0}" -eq "${BAL_A:-0}" ] && ok "B balance after rescan = $BAL_B1 units == A" || no "B post-rescan balance $BAL_B1 != A $BAL_A"

echo "== 6. marker + SETTLING hold: B's restore armed the marker; pre-restore coins are HELD =="
RM=$(jnum "$RS" recovered_marker)
[ "${RM:-0}" -ge 1 ] && ok "rescan(restore=true) armed the recovery marker at tip $RM" || no "recovery marker not armed (got: $RS)"
LCB=$(B listcoins)
echo "$LCB" | grep -q '"pre_recovery":true' && ok "B listcoins flags the recovered coin pre_recovery:true" || no "B coin not flagged pre_recovery (got: $LCB)"
echo "$LCB" | grep -q '"status":"settling"' && ok "B's reappeared coin is SETTLING (held so an in-flight spend can re-confirm)" || no "B coin not settling right after restore (got: $LCB)"
CIDB=$(echo "$LCB" | grep -o '"coinId":"[0-9a-f]*"' | sed -n '1{s/.*:"//;s/"$//;p;}')
SS=$(B send "[\"$A1\",500000,[\"$CIDB\"],2]")
echo "$SS" | grep -q 'COIN_SETTLING' && ok "spending a settling coin is REFUSED (COIN_SETTLING) — automatic, no judgment" || no "settling coin spend NOT refused (got: $SS)"

echo "== 6b. after the settle window: coin is spendable, recovery WARNING is the backstop =="
A minetowallet '[129]' >/dev/null
LCB2=$(B listcoins)
echo "$LCB2" | grep -q '"status":"settling"' && no "coin still settling after the window (got: $LCB2)" || ok "coin cleared settling after RECOVERY_SETTLE_BLOCKS"
BTB=$(B buildtx "[\"$A1\",500000,[\"$CIDB\"]]")
{ echo "$BTB" | grep -q 'recovery_warning' && echo "$BTB" | grep -q 'RECOVERY_RISK'; } \
  && ok "B buildtx of the now-spendable pre-restore coin surfaces recovery_warning + RECOVERY_RISK" || no "B buildtx missing recovery warning (got: $BTB)"

echo "== 7. NO false positive: A (never restored) does not warn =="
LCA=$(A listcoins)
echo "$LCA" | grep -q '"pre_recovery":true' && no "A wrongly flagged pre_recovery — A never restored!" || ok "A coins are NOT pre_recovery (the marker only arms on a restore)"
CIDA=$(echo "$LCA" | grep -o '"coinId":"[0-9a-f]*"' | sed -n '1{s/.*:"//;s/"$//;p;}')
BTA=$(A buildtx "[\"$A0\",500000,[\"$CIDA\"]]")
echo "$BTA" | grep -q 'recovery_warning' && no "A buildtx wrongly warns (got: $BTA)" || ok "A buildtx has NO recovery warning (no false positive)"

echo; [ $fail -eq 0 ] && echo "OK: live recovery flow green (restore -> rescan -> funds recovered + warning)" || echo "FAILED"
exit $fail
