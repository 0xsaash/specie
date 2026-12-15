#!/usr/bin/env bash
# mine_verify.sh: acceptance test for the walletd mine-to-wallet passthrough.
# Drives the full lifecycle through walletd, not the node directly, with the key held:
# resolve owner -> minetowallet (node generatetoowner) -> balance reflects the coin via
# coinbase body scan -> spend it (signed over dig(tx)) -> send to a second owner -> mempool accepts.
# Negative control: a bad cookie on the mine path fails closed.
# Uses one specied and two walletd instances (A spender, B recipient) over cookie-auth HTTP, on random
# free ports and PID-tagged datadirs.
# Usage: wallet/scripts/mine_verify.sh (needs a built tree under build/; exits non-zero on failure)
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SPECIED="$ROOT/build/specied"; WALLETD="$ROOT/build/wallet/walletd/specie-walletd"
NODE_DD=/tmp/uc-mv-node.$$; A_DD=/tmp/uc-mv-a.$$; B_DD=/tmp/uc-mv-b.$$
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
rm -f "$NODE_DD/.cookie" "$A_DD/.cookie" "$B_DD/.cookie"

echo "== launch specied + two walletd (B may keygen ~45s first run) =="
"$SPECIED" --chain=regtest --datadir="$NODE_DD" --rpc --rpcport=$NP >/tmp/mv-node.log 2>&1 &
for _ in $(seq 1 120); do [ -s "$NCK" ] && break; sleep 0.5; done
[ -s "$NCK" ] || { echo "  [FAIL] specied cookie never appeared (see /tmp/mv-node.log)"; tail -5 /tmp/mv-node.log; exit 1; }
"$WALLETD" --chain=regtest --datadir="$A_DD" --rpcport=$AP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" >/tmp/mv-a.log 2>&1 &
"$WALLETD" --chain=regtest --datadir="$B_DD" --rpcport=$BP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --seed-hex="$SEED_B" >/tmp/mv-b.log 2>&1 &
for _ in $(seq 1 180); do grep -q listening /tmp/mv-a.log && grep -q listening /tmp/mv-b.log && break; sleep 1; done
{ grep -q listening /tmp/mv-a.log && grep -q listening /tmp/mv-b.log; } || { echo "  [FAIL] walletd A/B never listened"; tail -5 /tmp/mv-a.log /tmp/mv-b.log; exit 1; }
sleep 1

CKA=$(cat "$A_DD/.cookie"); CKB=$(cat "$B_DD/.cookie")
A(){ curl -s --user "$CKA" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$AP/; }
B(){ curl -s --user "$CKB" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$BP/; }
N(){ curl -s --user "$(cat "$NCK")" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$NP/; }
jget(){ echo "$1" | sed "s/.*\"$2\":\"\([^\"]*\)\".*/\1/"; }
jnum(){ echo "$1" | sed "s/.*\"$2\":\([0-9]*\).*/\1/"; }

echo "== 1. resolve owners =="
ADDR_A=$(jget "$(A getaddress)" address); OWNER_A=$(jget "$(A getaddress)" owner_root_hex)
ADDR_B=$(jget "$(B getaddress)" address)
[ -n "$ADDR_A" ] && [ -n "$ADDR_B" ] && [ "$ADDR_A" != "$ADDR_B" ] && ok "two distinct owners (A=${ADDR_A:0:18}… B=${ADDR_B:0:18}…)" || no "owner resolution"

echo "== 2. minetowallet THROUGH walletd (node generatetoowner, INSERT-AT-H) =="
MR=$(A minetowallet '[129]'); TIP=$(jnum "$MR" height)
[ "${TIP:-0}" -ge 129 ] && ok "mined to tip $TIP via passthrough (owner $(jget "$MR" owner | cut -c1-16)…)" || no "minetowallet (got: $MR)"

echo "== 3. balance reflects the coin (coinbase body-scan + maturity) =="
BAL=$(A getbalance); CONF=$(jnum "$BAL" confirmed_units)
[ "${CONF:-0}" -gt 0 ] && ok "confirmed balance $CONF units (matured coinbase discovered via body-scan)" || no "balance not funded (got: $BAL)"
LC=$(A listcoins); echo "$LC" | grep -q '"commitment"' && ok "listcoins shows spendable coin(s)" || no "no spendable coins (got: $LC)"

echo "== 4. coin control: estimatefee + buildtx preview (UNGATED, no broadcast) =="
CID=$(echo "$LC" | grep -o '"coinId":"[0-9a-f]*"' | sed -n '1{s/.*:"//;s/"$//;p;}')
EF=$(A estimatefee '[1,2]')
echo "$EF" | grep -q '"vsize":7527' && ok "estimatefee 1-in/2-out -> vsize 7527 (VSIZE_REF), fee $(jget "$EF" fee)" || no "estimatefee (got: $EF)"
BT=$(A buildtx "[\"$ADDR_B\",500000,[\"$CID\"]]")
if echo "$BT" | grep -q '"error"'; then no "buildtx errored: $BT"; else
  { echo "$BT" | grep -q "\"coinId\":\"$CID\"" && echo "$BT" | grep -q '"txidPreview"' && echo "$BT" | grep -q '"change"'; } \
    && ok "buildtx preview: input=${CID:0:12}… + fee/change/txidPreview (no broadcast)" || no "buildtx preview shape (got: $BT)"
fi
PFEE=$(jget "$BT" fee)

echo "== 5. coin-control SEND (coins[]+fee) -> build+sign over dig(tx)+broadcast =="
SR=$(A send "[\"$ADDR_B\",500000,[\"$CID\"],${PFEE:-2590}]"); TXID=$(jget "$SR" txid); STATUS=$(jget "$SR" status)
if echo "$SR" | grep -q '"error"'; then no "coin-control send errored: $SR"; else
  [ -n "$TXID" ] && ok "coin-control send broadcast: txid ${TXID:0:18}… status='$STATUS'" || no "send returned no txid ($SR)"
fi

echo "== 6. node mempool ACCEPTED the coin-control spend (key held -> signature passes) =="
MP=$(N getrawmempool)
echo "$MP" | grep -q "$TXID" && ok "txid present in node getrawmempool (consensus-validated, accepted)" || no "txid not in mempool (got: $MP)"

echo "== 6b. one-time-key guard: re-spending the SAME coin is REFUSED (no second signature -> no key disclosure, wr:bind) =="
SR2=$(A send "[\"$ADDR_B\",400000,[\"$CID\"],${PFEE:-4442}]")
echo "$SR2" | grep -qE 'COIN_ALREADY_COMMITTED|COIN_FROZEN' && ok "re-spend of an already-signed coin refused by a one-time-key guard: $(echo "$SR2" | sed 's/.*"message":"\([^"]*\)".*/\1/' | cut -c1-60)…" || no "re-spend NOT refused by a key-safety guard — KEY DISCLOSURE RISK (got: $SR2)"

echo "== 6c. wr:bind REPLAY: the broadcast tx's signed wire is persisted for safe re-broadcast =="
LP=$(A listpending)
echo "$LP" | grep -q "$TXID" && ok "listpending shows a pending wire for ${TXID:0:18}…" || no "no pending wire persisted (got: $LP)"

echo "== 6d. replay while UNCONFIRMED: re-broadcasting the BYTE-IDENTICAL tx is accepted (never re-signs) =="
RB=$(A rebroadcast "[\"$TXID\"]")
{ echo "$RB" | grep -qE '"status":"(resent|pending)"' && ! echo "$RB" | grep -q '"status":"failed"'; } \
  && ok "replayed identical wire, status=$(echo "$RB" | sed 's/.*"status":"\([^"]*\)".*/\1/' | head -1) (no re-sign)" \
  || no "replay not accepted — should be resent/pending (got: $RB)"

echo "== 6e. confirm the spend (mine 1 block incl. the mempool send) =="
MR2=$(A minetowallet '[1]'); TIP2=$(jnum "$MR2" height)
[ "${TIP2:-0}" -gt "${TIP:-0}" ] && ok "mined to height $TIP2 — the send is now confirmed" || no "mine-to-confirm failed (got: $MR2)"

echo "== 6f. reorg-safe wire lifecycle: KEPT at shallow depth, pruned only when DEEP-spent (depth >= D=6) =="
MP2=$(N getrawmempool)
echo "$MP2" | grep -q "$TXID" && no "send still in mempool — not confirmed (mine didn't drain pool)" || ok "send left the mempool (confirmed in a block)"
# The node emits the SAME ambiguous "missing-or-spent-input" for a SETTLED spend and a reorg-TRANSIENT one,
# so a 1-confirmation spend is deliberately KEPT (reorg-safe), NOT pruned — pruning waits for the deep-spend
# oracle (settled_spend_txids: every input spent to depth >= CONFIRM_DEPTH_D). First: at shallow depth the
# wire must still be held (a wrongly-pruned wire loses the only safe way to move the frozen coin).
RB2=$(A rebroadcast "[\"$TXID\"]" 2>&1 || true)
A listpending | grep -q "$TXID" && ok "wire KEPT at shallow depth (reorg-safe; rebroadcast status=$(echo "$RB2" | sed 's/.*"status":"\([^"]*\)".*/\1/' | head -1))" \
  || no "wire pruned too early at depth 1 — a reorg could strand the coin with no safe replay (got: $RB2)"
A minetowallet '[6]' >/dev/null
RB3=$(A rebroadcast "[\"$TXID\"]" 2>&1 || true)
A listpending | grep -q "$TXID" && no "wire NOT pruned after deep-spend (depth >= 6) — prune oracle didn't fire (got: $RB3)" \
  || ok "wire pruned after deep-spend (depth >= 6) — reorg-safe prune-on-settle"

echo "== 7. negative control: mine path with a BAD cookie fails closed =="
CODE=$(curl -s -o /dev/null -w '%{http_code}' --user "__cookie__:deadbeef" -H 'content-type: application/json' \
  --data '{"jsonrpc":"2.0","id":1,"method":"minetowallet","params":[1]}' http://127.0.0.1:$AP/)
[ "$CODE" = "401" ] && ok "bad cookie -> HTTP 401 (no fixture fallback)" || no "bad cookie -> $CODE (expected 401)"

echo; [ $fail -eq 0 ] && echo "OK: passthrough lifecycle green" || echo "FAILED"
exit $fail
