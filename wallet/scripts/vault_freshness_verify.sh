#!/usr/bin/env bash
# vault_freshness_verify.sh: real-daemon acceptance for the vault freshness gate (wallet spec
# sec:vault). One specied and two walletd over cookie-auth HTTP, one seed on two devices, W = 2016.
#   A alone (whole tree) pays, also across a restart; A enrols B (enroldevice) and pays in-window;
#   mine W+1 with no peer write -> A refused (stale), also after restart and after re-importing
#   its own replica; B with a copied replica holds its grant, first payment uses its one boot grace;
#   after W+1 B is refused, also after restart; A imports B's replica -> pays, then is refused again.
# Negative controls: each refusal is checked for the freshness error text, not just for failure.
# Usage: SPECIE_BUILD_DIR=$ROOT/build-rel wallet/scripts/vault_freshness_verify.sh
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
BUILD_DIR="${SPECIE_BUILD_DIR:-$ROOT/build}"
SPECIED="$BUILD_DIR/specied"; WALLETD="$BUILD_DIR/wallet/walletd/specie-walletd"
[ -x "$SPECIED" ] && [ -x "$WALLETD" ] || { echo "need $SPECIED and $WALLETD (set SPECIE_BUILD_DIR)"; exit 2; }
W=2016
NODE_DD=/tmp/uc-vf-node.$$; A_DD=/tmp/uc-vf-a.$$; B_DD=/tmp/uc-vf-b.$$
NCK="$NODE_DD/regtest/.cookie"
free_port(){ local p; while :; do p=$(( (RANDOM % 20000) + 20000 )); case " $* " in *" $p "*) continue;; esac
             (exec 3<>"/dev/tcp/127.0.0.1/$p") 2>/dev/null || { echo "$p"; return; }; done; }
NP=$(free_port); AP=$(free_port "$NP"); BP=$(free_port "$NP" "$AP")
SEED="6a$(printf '6a%.0s' {1..63})"
fail=0
ok(){ printf '  [PASS] %s\n' "$1"; }
no(){ printf '  [FAIL] %s\n' "$1"; fail=1; }
cleanup(){ pkill -f "datadir=$NODE_DD" 2>/dev/null||true; pkill -f "datadir=$A_DD" 2>/dev/null||true; pkill -f "datadir=$B_DD" 2>/dev/null||true; }
trap cleanup EXIT INT TERM
cleanup; sleep 1
rm -rf "$NODE_DD" "$A_DD" "$B_DD"; mkdir -p "$NODE_DD" "$A_DD" "$B_DD"
: > /tmp/vf-node.log; : > /tmp/vf-a.log; : > /tmp/vf-b.log
export SPECIE_AT_REST_FAST_KDF=1

start_node(){ "$SPECIED" --chain=regtest --datadir="$NODE_DD" --rpc --rpcport=$NP >>/tmp/vf-node.log 2>&1 &
  for _ in $(seq 1 120); do [ -s "$NCK" ] && break; sleep 0.5; done; }
start_w(){
  local n0; n0=$(wc -l < "$4" 2>/dev/null || echo 0)
  "$WALLETD" --chain=regtest --datadir="$2" --rpcport=$3 --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --seed-hex="$SEED" >>"$4" 2>&1 &
  for _ in $(seq 1 240); do tail -n +"$((n0+1))" "$4" | grep -q listening && [ -s "$2/.cookie" ] && break; sleep 0.5; done
  tail -n +"$((n0+1))" "$4" | grep -q listening && [ -s "$2/.cookie" ] || { echo "  [FAIL] walletd $1 never listened"; tail -5 "$4"; exit 1; }; sleep 1; }
stop_w(){ pkill -TERM -f "datadir=$1" 2>/dev/null||true; for _ in $(seq 1 60); do pgrep -f "datadir=$1" >/dev/null || break; sleep 0.5; done; }
rpc(){ curl -s --user "$(cat "$1/.cookie")" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$3\",\"params\":${4:-[]}}" http://127.0.0.1:$2/; }
A(){ rpc "$A_DD" $AP "$1" "${2:-[]}"; }
B(){ rpc "$B_DD" $BP "$1" "${2:-[]}"; }
res(){ python3 -c "import json,sys; d=json.load(sys.stdin); r=d.get('result'); e=d.get('error'); print(json.dumps(r) if e is None else 'ERROR:'+e.get('message',''))"; }
pay(){
  local out; out=$($1 send "[\"$DEST\",1000000]" | res); case "$out" in ERROR:*) echo "$out";; *) echo OK;; esac; }
is_stale(){ case "$1" in *stale*|*fresh*) return 0;; *) return 1;; esac; }
tip(){ A getbalance | python3 -c "import json,sys; print(json.load(sys.stdin)['result']['tip'])"; }
MAXM=500
mine(){ local want=$1 before after; before=$(tip); local left=$want
  while [ "$left" -gt 0 ]; do local n=$(( left > MAXM ? MAXM : left )); A minetowallet "[$n]" >/dev/null; left=$(( left - n )); done
  for _ in $(seq 1 60); do after=$(tip); [ $(( after - before )) -ge "$want" ] && break; sleep 0.5; done
  [ $(( after - before )) -ge "$want" ] || { no "mine $want: tip moved only $(( after - before )) ($before -> $after)"; }; }

echo "== launch specied + walletd A (seed-hex) =="
start_node; [ -s "$NCK" ] || { echo "  [FAIL] specied cookie never appeared"; tail -5 /tmp/vf-node.log; exit 1; }
start_w A "$A_DD" $AP /tmp/vf-a.log
DEST="rspc1$(A getaddress | python3 -c "import json,sys; print(json.load(sys.stdin)['result']['address'][5:])")"
echo "== 1. fund A: minetowallet 129 (mature coinbase); then A pays, alone =="
t0=$(date +%s); mine 129; echo "  (129 blocks in $(( $(date +%s) - t0 )) s)"
r=$(pay A); [ "$r" = OK ] && ok "A pays at $(tip), alone" || no "A refused alone: $r"
echo "== 2. A alone across a restart: never refused (the W+1-alone control lives in walletd_freshness_blackbox_test) =="
stop_w "$A_DD"; start_w A "$A_DD" $AP /tmp/vf-a.log
r=$(pay A); [ "$r" = OK ] && ok "A pays after a restart (own checkpoint reloaded), alone" || no "A refused after restart, alone: $r"

echo "== 3. enrol device B from A (production RPC); A pays inside its window =="
start_w B "$B_DD" $BP /tmp/vf-b.log
BID=$(cat "$B_DD/keys/device_id" 2>/dev/null || true); [ -n "$BID" ] && ok "B's device id minted at boot (${BID:0:8}…)" || no "no device id for B"
stop_w "$B_DD"
g=$(A enroldevice "[\"$BID\",65280]" | res); case "$g" in ERROR:*) no "enroldevice: $g";; *) ok "A granted B two branch slices (B holds [256, 2^H))";; esac
r=$(pay A); [ "$r" = OK ] && ok "A pays inside its window with a peer enrolled" || no "A refused inside its window: $r"
HA=$(tip)

echo "== 4. INVARIANT on A: past the window, no writer path pays without peer evidence =="
mine $((W+1))
r=$(pay A); is_stale "$r" && ok "time alone: A refused (${r#ERROR:})" || no "A past the window NOT refused by freshness: $r"
stop_w "$A_DD"; start_w A "$A_DD" $AP /tmp/vf-a.log
r=$(pay A); is_stale "$r" && ok "restart (autoload of the OWN replica): still refused" || no "after restart: $r"
OWN=$(xxd -p "$A_DD/vault.bin" | tr -d '\n')
im=$(A vaultimport "[\"$OWN\"]" | res); echo "$im" | grep -q '"added": *0' && ok "re-importing the own replica adopts nothing" || no "own re-import: $im"
r=$(pay A); is_stale "$r" && ok "after re-importing its own replica: still refused" || no "after own re-import: $r"

echo "== 5. B comes up with A's replica: holds its grant, ONE boot grace, then nothing =="
cp "$A_DD/vault.bin" "$B_DD/vault.bin"
BLOG0=$(wc -l < /tmp/vf-b.log)
start_w B "$B_DD" $BP /tmp/vf-b.log
tail -n +"$((BLOG0+1))" /tmp/vf-b.log | grep -q 'WHOLE-TREE SELF-ENROL' && no "B self-enrolled the whole tree over A's claims" || ok "B did NOT self-enrol the whole tree (replica read first)"
tail -n +"$((BLOG0+1))" /tmp/vf-b.log | grep -q 'LEAF-RANGE CONFLICT' && no "range conflict on B's autoload" || ok "no range conflict on B"
B minetowallet '[1]' >/dev/null 2>&1 || true
mine 135
r=$(pay B); [ "$r" = OK ] && ok "B's first payment: its one boot grace" || no "B's first payment: $r"
mine $((W+1))
r=$(pay B); is_stale "$r" && ok "B past its grace window: refused" || no "B past the window: $r"
stop_w "$B_DD"; start_w B "$B_DD" $BP /tmp/vf-b.log
r=$(pay B); is_stale "$r" && ok "B restart: still refused (grace not renewed)" || no "B after restart: $r"

echo "== 6. EVIDENCE: A imports B's replica (carries B's binding) -> A pays; W+1 later refused again =="
PEER=$(xxd -p "$B_DD/vault.bin" | tr -d '\n')
im=$(A vaultimport "[\"$PEER\"]" | res); echo "$im" | grep -q '"added": *[1-9]' && ok "A adopted B's binding ($im)" || no "A import of B's replica: $im"
r=$(pay A); [ "$r" = OK ] && ok "A pays right after the evidence import" || no "A after evidence: $r"
mine $((W+1))
r=$(pay A); is_stale "$r" && ok "A past the window again: refused (evidence does not carry over)" || no "A after W+1 post-evidence: $r"

echo; [ $fail = 0 ] && echo "VAULT-FRESHNESS WALKTHROUGH PASSED" || { echo "VAULT-FRESHNESS WALKTHROUGH FAILED"; exit 1; }
