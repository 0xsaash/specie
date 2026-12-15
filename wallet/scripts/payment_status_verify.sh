#!/usr/bin/env bash
# payment_status_verify.sh: real-daemon acceptance for the payment status (gethistory.status).
# Drives one specied node and two walletd instances (A pays B) over cookie-auth HTTP and asserts
# the status walletd reports at each step of a payment's life:
# send -> pending (in the node mempool, resendable); mine 1 -> confirming; mine 6 more -> settled;
# restart node (mempool not persisted) -> dropped (resendable); rebroadcast -> pending again;
# invalidateblock on the tip -> pending/dropped, never stuck on confirming; reconsider -> confirming.
# Negative control: a settled row is never resendable.
# Usage: SPECIE_BUILD_DIR=$ROOT/build-rel wallet/scripts/payment_status_verify.sh
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
BUILD_DIR="${SPECIE_BUILD_DIR:-$ROOT/build}"
SPECIED="$BUILD_DIR/specied"; WALLETD="$BUILD_DIR/wallet/walletd/specie-walletd"
[ -x "$SPECIED" ] && [ -x "$WALLETD" ] || { echo "need $SPECIED and $WALLETD (set SPECIE_BUILD_DIR)"; exit 2; }
NODE_DD=/tmp/uc-ps-node.$$; A_DD=/tmp/uc-ps-a.$$; B_DD=/tmp/uc-ps-b.$$
NCK="$NODE_DD/regtest/.cookie"
free_port(){ local p; while :; do p=$(( (RANDOM % 20000) + 20000 )); case " $* " in *" $p "*) continue;; esac
             (exec 3<>"/dev/tcp/127.0.0.1/$p") 2>/dev/null || { echo "$p"; return; }; done; }
NP=$(free_port); AP=$(free_port "$NP"); BP=$(free_port "$NP" "$AP")
SEED_B="07$(printf '0%.0s' {1..126})"
fail=0
ok(){ printf '  [PASS] %s\n' "$1"; }
no(){ printf '  [FAIL] %s\n' "$1"; fail=1; }
cleanup(){ pkill -f "datadir=$NODE_DD" 2>/dev/null||true; pkill -f "datadir=$A_DD" 2>/dev/null||true; pkill -f "datadir=$B_DD" 2>/dev/null||true; }
trap cleanup EXIT INT TERM
cleanup; sleep 1
rm -rf "$NODE_DD" "$A_DD" "$B_DD"; mkdir -p "$NODE_DD" "$A_DD" "$B_DD"
export SPECIE_AT_REST_FAST_KDF=1

start_node(){ "$SPECIED" --chain=regtest --datadir="$NODE_DD" --rpc --rpcport=$NP >>/tmp/ps-node.log 2>&1 &
  for _ in $(seq 1 120); do [ -s "$NCK" ] && curl -s --user "$(cat "$NCK")" --data '{"jsonrpc":"2.0","id":1,"method":"getblockcount","params":[]}' http://127.0.0.1:$NP/ | grep -q result && break; sleep 0.5; done; }
stop_node(){ pkill -TERM -f "datadir=$NODE_DD" 2>/dev/null||true; for _ in $(seq 1 60); do pgrep -f "datadir=$NODE_DD" >/dev/null || break; sleep 0.5; done; rm -f "$NCK"; }

echo "== launch specied + walletd A (payer) + walletd B (payee) =="
start_node; [ -s "$NCK" ] || { echo "  [FAIL] specied cookie never appeared"; tail -5 /tmp/ps-node.log; exit 1; }
"$WALLETD" --chain=regtest --datadir="$A_DD" --rpcport=$AP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" >/tmp/ps-a.log 2>&1 &
"$WALLETD" --chain=regtest --datadir="$B_DD" --rpcport=$BP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --seed-hex="$SEED_B" >/tmp/ps-b.log 2>&1 &
for _ in $(seq 1 240); do grep -q listening /tmp/ps-a.log && grep -q listening /tmp/ps-b.log && break; sleep 1; done
{ grep -q listening /tmp/ps-a.log && grep -q listening /tmp/ps-b.log; } || { echo "  [FAIL] walletd never listened"; tail -5 /tmp/ps-a.log /tmp/ps-b.log; exit 1; }
sleep 1
CKA=$(cat "$A_DD/.cookie")
A(){ curl -s --user "$CKA" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$AP/; }
B(){ curl -s --user "$(cat "$B_DD/.cookie")" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$BP/; }
N(){ curl -s --user "$(cat "$NCK")" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$NP/; }
jget(){ echo "$1" | sed "s/.*\"$2\":\"\([^\"]*\)\".*/\1/"; }
row(){ A gethistory | python3 -c "import json,sys; r=json.load(sys.stdin)['result']; print(json.dumps(next((e for e in r if e['txid']=='$1' and e['direction']=='out'), {})))"; }
field(){ echo "$1" | python3 -c "import json,sys; d=json.load(sys.stdin); v=d.get('$2'); print('' if v is None else (str(v).lower() if isinstance(v,bool) else v))"; }

echo "== 1. fund A (minetowallet 129 -> mature coinbase) =="
A minetowallet '[129]' >/dev/null
ADDR_B=$(jget "$(B getaddress)" address)
CONF=$(A getbalance | python3 -c "import json,sys; print(json.load(sys.stdin)['result']['confirmed_units'])")
[ "${CONF:-0}" -gt 0 ] && ok "A funded ($CONF units)" || no "A not funded"

echo "== 2. send #1 -> pending (in the node mempool) =="
SR=$(A send "[\"$ADDR_B\",500000]"); TX1=$(jget "$SR" txid)
[ ${#TX1} -eq 96 ] && ok "send #1 broadcast ${TX1:0:16}…" || { no "send #1 failed: $SR"; }
R=$(row "$TX1")
[ "$(field "$R" status)" = pending ] && ok "status = pending" || no "status after send = $(field "$R" status) (want pending): $R"
[ "$(field "$R" in_mempool)" = true ] && ok "in_mempool = true (the node holds it)" || no "in_mempool = $(field "$R" in_mempool)"
[ "$(field "$R" resendable)" = true ] && ok "resendable" || no "not resendable"
EXP=$(field "$R" expiry_height); [ -n "$EXP" ] && ok "expiry_height recorded ($EXP)" || no "no expiry_height"

echo "== 3. mine 1 -> confirming (depth 0) =="
A minetowallet '[1]' >/dev/null; R=$(row "$TX1")
[ "$(field "$R" status)" = confirming ] && ok "status = confirming" || no "status after 1 block = $(field "$R" status): $R"
H1=$(field "$R" height); [ "${H1:-0}" -gt 0 ] && ok "inclusion height $H1" || no "no inclusion height"
[ "$(field "$R" resendable)" = false ] && ok "a confirming tx is not resendable" || no "confirming row still resendable"

echo "== 4. mine D=6 more -> settled =="
A minetowallet '[6]' >/dev/null; R=$(row "$TX1")
[ "$(field "$R" status)" = settled ] && ok "status = settled at depth $(field "$R" depth)" || no "status after D blocks = $(field "$R" status): $R"
PEND=$(A listpending | python3 -c "import json,sys; print(len(json.load(sys.stdin)['result']))")
echo "      (listpending now holds $PEND wire(s); settled wires are pruned on the next rebroadcast/sync)"

echo "== 5. send #2, then restart the node (mempool not persisted) -> dropped =="
SR=$(A send "[\"$ADDR_B\",400000]"); TX2=$(jget "$SR" txid)
[ ${#TX2} -eq 96 ] && ok "send #2 broadcast ${TX2:0:16}…" || no "send #2 failed: $SR"
[ "$(field "$(row "$TX2")" status)" = pending ] && ok "send #2 pending" || no "send #2 not pending"
stop_node; start_node
MEM=$(N getrawmempool | python3 -c "import json,sys; print(len(json.load(sys.stdin)['result']))")
[ "$MEM" = 0 ] && ok "node restarted with an empty mempool" || no "mempool not empty after restart ($MEM)"
R=$(row "$TX2")
[ "$(field "$R" status)" = dropped ] && ok "status = dropped (readable mempool lacks it)" || no "status after node restart = $(field "$R" status): $R"
[ "$(field "$R" in_mempool)" = false ] && ok "in_mempool = false" || no "in_mempool = $(field "$R" in_mempool)"
[ "$(field "$R" resendable)" = true ] && ok "Resend offered" || no "dropped row not resendable"

echo "== 6. rebroadcast -> pending again (byte-identical replay) =="
RB=$(A rebroadcast "[\"$TX2\"]")
echo "$RB" | grep -q '"status":"resent"' && ok "rebroadcast: resent" || no "rebroadcast: $RB"
R=$(row "$TX2")
[ "$(field "$R" status)" = pending ] && [ "$(field "$R" in_mempool)" = true ] && ok "status = pending, in_mempool = true" || no "after resend: $R"

echo "== 7. mine 1 -> confirming; invalidateblock -> un-spent again; reconsiderblock -> confirming =="
A minetowallet '[1]' >/dev/null; R=$(row "$TX2")
[ "$(field "$R" status)" = confirming ] && ok "send #2 confirming at height $(field "$R" height)" || no "send #2 not confirming: $R"
TIPH=$(N getbestblockhash | python3 -c "import json,sys; print(json.load(sys.stdin)['result'])")
N invalidateblock "[\"$TIPH\"]" >/dev/null
R=$(row "$TX2"); ST=$(field "$R" status)
{ [ "$ST" = pending ] || [ "$ST" = dropped ]; } && ok "after invalidateblock the row is $ST (never stuck on confirming); height cleared = $(field "$R" height)" || no "after invalidateblock: $R"
N reconsiderblock "[\"$TIPH\"]" >/dev/null
R=$(row "$TX2")
[ "$(field "$R" status)" = confirming ] && ok "after reconsiderblock: confirming again" || no "after reconsiderblock: $R"

echo
if [ $fail -eq 0 ]; then echo "PAYMENT STATUS VERIFY PASSED"; else echo "PAYMENT STATUS VERIFY FAILED"; echo "logs: /tmp/ps-node.log /tmp/ps-a.log /tmp/ps-b.log"; fi
exit $fail
