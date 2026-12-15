#!/usr/bin/env bash
# seed_explorer.sh: stand up the full explorer stack on regtest in one command.
# Starts a persistent specied seeded with coinbase maturity and one confirmed non-coinbase spend
# (real vin/vout), plus specie-indexer (Electrum + REST, including /tx/<txid>/input-provenance),
# for pointing btc-rpc-explorer (and BTCEXP_SPECIE_INDEXER_URL) at. Re-runnable.
# Temporary walletds are torn down; the node and indexer are left running (nohup).
#   wallet/scripts/seed_explorer.sh            fresh seed, leave node and indexer up
#   BLOCKS=200 wallet/scripts/seed_explorer.sh override coinbase depth (must exceed maturity)
#   wallet/scripts/seed_explorer.sh --stop     stop node, indexer and walletds
# Env: NODE_PORT ELEC_PORT SERVE_PORT A_PORT B_PORT NODE_DD WA_DD WB_DD BLOCKS SEND_UNITS FEE_UNITS
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SPECIED="$ROOT/build/specied"; WALLETD="$ROOT/build/wallet/walletd/specie-walletd"; INDEXER="$ROOT/build/wallet/indexer/specie-indexer"
DD="${NODE_DD:-/tmp/uc-explorer-node}"; WA="${WA_DD:-/tmp/uc-explorer-wa}"; WB="${WB_DD:-/tmp/uc-explorer-wb}"
NP="${NODE_PORT:-19443}"; AP="${A_PORT:-19445}"; BP="${B_PORT:-19446}"
ELEC="${ELEC_PORT:-50001}"; SERVE="${SERVE_PORT:-18690}"
BLOCKS="${BLOCKS:-200}"; SEND_UNITS="${SEND_UNITS:-2500000}"; FEE_UNITS="${FEE_UNITS:-2590}"
NCK="$DD/regtest/.cookie"
SEED_B="0b$(printf '0%.0s' {1..126})"

stop_all(){
  pkill -f "specie-indexer.*--serve=$SERVE" 2>/dev/null || true
  pkill -f "datadir=$DD" 2>/dev/null || true; pkill -f "datadir=$WA" 2>/dev/null || true; pkill -f "datadir=$WB" 2>/dev/null || true
}
if [ "${1:-}" = "--stop" ]; then stop_all; echo "stopped node + indexer + walletds ($DD)"; exit 0; fi

stop_all; sleep 1; rm -rf "$DD" "$WA" "$WB"; mkdir -p "$DD" "$WA" "$WB"

WAPID=""; WBPID=""
cleanup(){ [ -n "$WAPID" ] && kill "$WAPID" 2>/dev/null || true; [ -n "$WBPID" ] && kill "$WBPID" 2>/dev/null || true; }
trap cleanup EXIT INT TERM

echo "== launch PERSISTENT specied (regtest, RPC :$NP) =="
nohup "$SPECIED" --chain=regtest --datadir="$DD" --rpc --rpcport=$NP >/tmp/uc-explorer-node.log 2>&1 &
disown
until [ -s "$NCK" ]; do sleep 0.5; done

echo "== walletds A (spender) + B (recipient) — keygen ~45s x2 (parallel) =="
"$WALLETD" --chain=regtest --datadir="$WA" --rpcport=$AP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" >/tmp/uc-explorer-wa.log 2>&1 & WAPID=$!
"$WALLETD" --chain=regtest --datadir="$WB" --rpcport=$BP --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --seed-hex="$SEED_B" >/tmp/uc-explorer-wb.log 2>&1 & WBPID=$!
until grep -q listening /tmp/uc-explorer-wa.log && grep -q listening /tmp/uc-explorer-wb.log; do sleep 1; done; sleep 1
CKA=$(cat "$WA/.cookie"); CKB=$(cat "$WB/.cookie")
A(){ curl -s --user "$CKA" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$AP/; }
B(){ curl -s --user "$CKB" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$BP/; }
N(){ curl -s --user "$(cat "$NCK")" -H 'content-type: application/json' --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":${2:-[]}}" http://127.0.0.1:$NP/; }
jget(){ echo "$1" | sed "s/.*\"$2\":\"\([^\"]*\)\".*/\1/"; }
jnum(){ echo "$1" | sed "s/.*\"$2\":\([0-9]*\).*/\1/"; }

ADDR_A=$(jget "$(A getaddress)" address); OWNER_A=$(jget "$(A getaddress)" owner_root_hex); ADDR_B=$(jget "$(B getaddress)" address)
echo "== mine $BLOCKS coinbase blocks to A (matures the spend input) =="
N generatetoowner "[\"$OWNER_A\",$BLOCKS]" >/dev/null
echo "== coin-control spend A->B ($SEND_UNITS units, fee $FEE_UNITS) + confirm via generateblock =="
CID=$(A listcoins | grep -o '"coinId":"[0-9a-f]*"' | head -1 | sed 's/.*:"//;s/"$//')
SR=$(A send "[\"$ADDR_B\",$SEND_UNITS,[\"$CID\"],$FEE_UNITS]")
echo "$SR" | grep -q '"error"' && { echo "SEND FAILED: $SR"; exit 1; }
N generateblock "[\"$OWNER_A\"]" >/dev/null
HEIGHT=$(jnum "$(N getblockcount)" result)
BH=$(jget "$(N getblockhash "[$HEIGHT]")" result)
TXID=$(N getblock "[\"$BH\",2]" | grep -oE '"txid":"[0-9a-f]{64}"' | head -1 | sed 's/.*"\([0-9a-f]*\)"$/\1/')

cleanup; trap - EXIT INT TERM

echo "== launch specie-indexer (Electrum :$ELEC + REST :$SERVE, with input-provenance) =="
nohup "$INDEXER" --node-endpoint=127.0.0.1:$NP --node-cookie="$NCK" --chain=regtest --electrum=$ELEC --serve=$SERVE --poll=3 >/tmp/uc-explorer-indexer.log 2>&1 &
disown
for _ in $(seq 1 40); do T=$(curl -s http://127.0.0.1:$SERVE/tip 2>/dev/null | sed 's/.*"height":\([0-9-]*\).*/\1/'); [ "${T:-0}" = "$HEIGHT" ] && break; sleep 1; done

RXE=$(N getblockheader "[\"$BH\"]" | grep -oE '"rx_epoch":[0-9]+' | grep -oE '[0-9]+' || echo n/a)
RXS=$(N getblockheader "[\"$BH\"]" | sed 's/.*"rx_seedhash":"\([0-9a-f]*\)".*/\1/')
cat <<INFO

============================================================
  Specie regtest explorer stack SEEDED  (node + indexer RUNNING)
============================================================
  node RPC      : 127.0.0.1:$NP   cookie: $NCK
  indexer REST  : http://127.0.0.1:$SERVE   (/stats /tip /mempool /block /tx /address /tx/<txid>/input-provenance)
  indexer Electrum : tcp://127.0.0.1:$ELEC
  chain tip     : $HEIGHT   (coinbase 1..$BLOCKS to A; spend confirmed in block $HEIGHT)
  units         : 1 coin = 1e6 base units

  Confirmed NON-coinbase tx (vin/vout + resolvable input provenance):
    txid        : $TXID
    sender   A  : $ADDR_A
    recipient B : $ADDR_B
  node header fields (new): rx_epoch=$RXE  rx_seedhash=${RXS:0:16}…
  indexer /stats : $(curl -s http://127.0.0.1:$SERVE/stats)
  provenance     : $(curl -s "http://127.0.0.1:$SERVE/tx/$TXID/input-provenance")

  Explorer env : BTCEXP_BITCOIND_HOST=127.0.0.1 BTCEXP_BITCOIND_PORT=$NP BTCEXP_BITCOIND_COOKIE=$NCK
                 BTCEXP_SPECIE_INDEXER_URL=http://127.0.0.1:$SERVE
  Stop all     : wallet/scripts/seed_explorer.sh --stop
============================================================
INFO
