#!/usr/bin/env bash
# indexer_verify.sh: acceptance test for specie-indexer, the explorer backend.
# Starts specied and two walletd instances (A spender, B recipient), mines coinbase blocks to A and
# sends A->B. The send stays in the mempool (regtest mining here is coinbase-only), so the indexer is
# checked against the confirmed chain: block count, coins and UTXOs, and per-address balances.
# Usage: wallet/scripts/indexer_verify.sh (needs a built tree under build/; exits non-zero on failure)
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SPECIED="$ROOT/build/specied"; WALLETD="$ROOT/build/wallet/walletd/specie-walletd"; IDX="$ROOT/build/wallet/indexer/specie-indexer"
ND=/tmp/uc-ix-node; A_DD=/tmp/uc-ix-a; B_DD=/tmp/uc-ix-b; NP=18465; AP=18666; BP=18667
NCK="$ND/regtest/.cookie"
SEED_B="09$(printf '0%.0s' {1..126})"
fail=0
ok(){ printf '  [PASS] %s\n' "$1"; }
no(){ printf '  [FAIL] %s\n' "$1"; fail=1; }
cleanup(){ for d in "$ND" "$A_DD" "$B_DD"; do pkill -f "datadir=$d" 2>/dev/null||true; done; [ -n "${IXPID:-}" ] && kill "$IXPID" 2>/dev/null||true; [ -n "${IXPID2:-}" ] && kill "$IXPID2" 2>/dev/null||true; }
trap cleanup EXIT INT TERM
cleanup; sleep 1; rm -rf "$ND" "$A_DD" "$B_DD"; mkdir -p "$ND" "$A_DD" "$B_DD"

echo "== launch specied + walletd A,B (keygen ~45s x2 first run) =="
"$SPECIED" --chain=regtest --datadir="$ND" --rpc --rpcport=$NP >/tmp/ix-node.log 2>&1 &
until [ -s "$NCK" ]; do sleep 0.5; done
"$WALLETD" --chain=regtest --datadir="$A_DD" --rpcport=$AP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" >/tmp/ix-a.log 2>&1 &
"$WALLETD" --chain=regtest --datadir="$B_DD" --rpcport=$BP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --seed-hex="$SEED_B" >/tmp/ix-b.log 2>&1 &
until grep -q listening /tmp/ix-a.log && grep -q listening /tmp/ix-b.log; do sleep 1; done; sleep 1
CKA=$(cat "$A_DD/.cookie"); CKB=$(cat "$B_DD/.cookie")
A(){ curl -s --user "$CKA" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$AP/; }
B(){ curl -s --user "$CKB" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$BP/; }
jget(){ echo "$1" | sed "s/.*\"$2\":\"\([^\"]*\)\".*/\1/"; }
ADDR_A=$(jget "$(A getaddress)" address); ADDR_B=$(jget "$(B getaddress)" address)

echo "== fund A, send A->B (1 coin), confirm into a block =="
A minetowallet '[130]' >/dev/null
SR=$(A send "[\"$ADDR_B\",1000000]"); TXID=$(jget "$SR" txid)
echo "$SR" | grep -q '"txid"' && ok "A built+broadcast a send to B (txid ${TXID:0:16}…)" || no "send failed: $SR"
N(){ curl -s --user "$(cat "$NCK")" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$NP/; }
echo "$(N getrawmempool)" | grep -q "$TXID" && ok "send is in the node mempool (unconfirmed; generatetoowner is coinbase-only)" || no "send not in mempool"

echo "== run specie-indexer against the node (independent reconstruction) =="
OUT=$("$IDX" --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --chain=regtest --address="$ADDR_A")
echo "$OUT" | sed 's/^/    /'
TIP=$(echo "$OUT" | sed -n 's/.*tip=\([0-9]*\).*/\1/p' | head -1)
COINS=$(echo "$OUT" | sed -n 's/.*coins=\([0-9]*\).*/\1/p' | head -1)
SUPPLY=$(echo "$OUT" | sed -n 's/.*unspent_supply=\([0-9]*\).*/\1/p' | head -1)
ABAL=$(echo "$OUT" | sed -n 's/.*\[addr '"$ADDR_A"'\] balance=\([0-9]*\).*/\1/p' | head -1)
[ "${TIP:-0}" -ge 130 ] && ok "indexer reached tip $TIP" || no "indexer tip too low ($TIP)"
[ "${COINS:-0}" -gt 100 ] && ok "indexer reconstructed $COINS coins from block bodies" || no "too few coins ($COINS)"
[ "${ABAL:-0}" = "6500000000" ] && ok "indexer computed A's address balance = 6500 coin from 130 coinbase outputs (body-scan)" || no "A balance wrong (got ${ABAL:-none}, expected 6500000000)"
[ "${ABAL:-0}" = "${SUPPLY:-x}" ] && ok "A owns the whole unspent supply ($SUPPLY units) — address rollup == chain supply" || no "A balance != unspent supply ($ABAL vs $SUPPLY)"

echo "== REST API: serve (poller thread) + query over HTTP =="
"$IDX" --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --chain=regtest --serve=18690 --bind=127.0.0.1 --poll=2 >/tmp/ix-serve.log 2>&1 &
IXPID=$!; sleep 4
STATS=$(curl -s http://127.0.0.1:18690/stats); echo "    GET /stats -> $STATS"
echo "$STATS" | grep -q '"unspent_supply":6500000000' && ok "GET /stats reports supply = 6500 coin" || no "/stats wrong ($STATS)"
TIPJ=$(curl -s http://127.0.0.1:18690/tip); echo "    GET /tip -> $TIPJ"
echo "$TIPJ" | grep -q '"height":130' && ok "GET /tip height = 130" || no "/tip wrong ($TIPJ)"
ABAL=$(curl -s "http://127.0.0.1:18690/address/$ADDR_A"); echo "    GET /address/A -> $ABAL"
echo "$ABAL" | grep -q '"balance":6500000000' && ok "GET /address/{A} balance = 6500 coin" || no "/address wrong ($ABAL)"
BLK=$(curl -s http://127.0.0.1:18690/block/130); echo "    GET /block/130 -> $BLK"
echo "$BLK" | grep -q '"height":130' && ok "GET /block/130 returns the block" || no "/block wrong ($BLK)"
B404=$(curl -s -o /dev/null -w '%{http_code}' http://127.0.0.1:18690/block/999999)
[ "$B404" = "404" ] && ok "GET /block/{unknown} -> HTTP 404" || no "/block 404 wrong ($B404)"
kill "$IXPID" 2>/dev/null || true

echo "== persistence: snapshot survives restart (no DB) =="
IXDD=/tmp/uc-ix-snap; rm -rf "$IXDD"; mkdir -p "$IXDD"
"$IDX" --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --chain=regtest --datadir="$IXDD" >/dev/null 2>&1
[ -s "$IXDD/index.dat" ] && ok "snapshot written ($(wc -c <"$IXDD/index.dat" | tr -d ' ') bytes)" || no "no snapshot file"
OUT2=$("$IDX" --node-endpoint=127.0.0.1:19999 --node-cookie="$NCK" --chain=regtest --datadir="$IXDD" 2>/dev/null)
echo "$OUT2" | sed 's/^/    /'
echo "$OUT2" | grep -q 'tip=130' && ok "reloaded snapshot (tip 130) with no node reachable — no rescan" || no "snapshot reload failed ($OUT2)"

echo "== confirmed spend: generateblock mines the mempool send -> indexer reflects it (NON-coinbase) =="
OWNER_A=$(jget "$(A getaddress)" owner_root_hex)
echo "    OWNER_A=${OWNER_A:0:20}… (len ${#OWNER_A})  TXID=${TXID:0:16}…"
echo "    node count before: $(N getblockcount)   mempool before: $(N getrawmempool)"
GBR=$(N generateblock "[\"$OWNER_A\"]"); echo "    generateblock -> $GBR"
echo "    node count after:  $(N getblockcount)   mempool after:  $(N getrawmempool)"
"$IDX" --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --chain=regtest --serve=18691 --bind=127.0.0.1 --poll=2 >/tmp/ix-serve2.log 2>&1 &
IXPID2=$!; sleep 5
BB=$(curl -s "http://127.0.0.1:18691/address/$ADDR_B"); echo "    GET /address/B -> $BB"
echo "$BB" | grep -q '"balance":1000000' && ok "indexer sees B's 1-coin payment (NON-coinbase output, confirmed via generateblock)" || no "B payment not indexed ($BB)"
TX=$(curl -s "http://127.0.0.1:18691/tx/$TXID"); echo "    GET /tx/{send} -> $TX"
echo "$TX" | grep -q '"coinbase":false' && ok "indexer indexed the spend tx (non-coinbase)" || no "send tx not indexed ($TX)"
echo "$TX" | grep -qE '"fee":[1-9][0-9]*' && ok "indexer computed the spend's fee (Σin − Σout)" || no "no fee on the spend tx ($TX)"
kill "$IXPID2" 2>/dev/null || true; IXPID2=""

echo; [ $fail -eq 0 ] && echo "OK: indexer reconstructs the chain, serves it, persists, and reflects a confirmed spend" || echo "FAILED"
exit $fail
