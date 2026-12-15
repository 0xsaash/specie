#!/usr/bin/env bash
# specie wallet demo: one command launches the whole live stack on regtest:
#   specied (RPC) -> specie-walletd (cookie-auth HTTP) -> Tauri GUI (real backend).
# It builds if needed, starts both daemons, prints a CLI proof (real tip plus a fail-closed control),
# then opens the GUI against the real daemon. Ctrl-C or quitting the GUI tears everything down.
# Usage: wallet/scripts/demo.sh [--rebuild] [--no-gui] [--keep-node-data] [--debug] [--lock] [--setup]
#   --debug: verbose walletd logging (per RPC, node calls, body scan); log in /tmp/specie-demo-logs
#   --lock : boot the daemon locked (encrypted seed); the GUI prompts (passphrase specie-demo)
#   --setup: fresh first run; wipes the wallet datadir and boots --await-setup (no wallet), so the GUI
#            shows create-or-restore onboarding
# Env: SPECIE_BUILD_DIR ($ROOT/build), NODE_PORT (29591), WALLET_PORT (18645), NODE_DATADIR,
#      WALLET_DATADIR
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
BUILD_DIR="${SPECIE_BUILD_DIR:-$ROOT/build}"
SPECIED="$BUILD_DIR/specied"
WALLETD="$BUILD_DIR/wallet/walletd/specie-walletd"
UI_DIR="$ROOT/wallet/ui"

NODE_PORT="${NODE_PORT:-29591}"
WALLET_PORT="${WALLET_PORT:-18645}"
NODE_DATADIR="${NODE_DATADIR:-/tmp/specie-demo-node}"
WALLET_DATADIR="${WALLET_DATADIR:-$HOME/.specie-demo-wallet}"
NODE_COOKIE="$NODE_DATADIR/regtest/.cookie"
LOGDIR="/tmp/specie-demo-logs"

for _dd_name in NODE_DATADIR WALLET_DATADIR; do
  eval "_dd=\${$_dd_name}"
  case "$_dd" in
    "")               echo "ERROR: $_dd_name is empty — refusing (rm -rf / pkill would be catastrophic)" >&2; exit 1;;
    /|"$HOME"|"$HOME"/) echo "ERROR: $_dd_name='$_dd' is your home/root — refusing" >&2; exit 1;;
    /*)               ;;
    *)                echo "ERROR: $_dd_name='$_dd' must be an absolute path" >&2; exit 1;;
  esac
  case "${_dd#/}" in */*) ;; *) echo "ERROR: $_dd_name='$_dd' is too shallow (need /a/b…) — refusing rm -rf" >&2; exit 1;; esac
done

REBUILD=0; NO_GUI=0; KEEP_NODE=0; DEBUG=0; LOCKMODE=0; SETUP=0
for a in "$@"; do case "$a" in
  --rebuild) REBUILD=1;;
  --no-gui) NO_GUI=1;;
  --keep-node-data) KEEP_NODE=1;;
  --debug) DEBUG=1;;
  --lock) LOCKMODE=1;;
  --setup) SETUP=1;;
  -h|--help) sed -n '2,15p' "$0"; exit 0;;
  *) echo "unknown option: $a (try --help)"; exit 1;;
esac; done
if [ "$SETUP" = 1 ] && [ "$LOCKMODE" = 1 ]; then echo "use --setup OR --lock, not both"; exit 1; fi
WD_DEBUG=""; [ "$DEBUG" = 1 ] && WD_DEBUG="--debug"
WD_SETUP=""; [ "$SETUP" = 1 ] && WD_SETUP="--await-setup"
DEMO_PASS="specie-demo"

c(){ printf '\033[%sm%s\033[0m\n' "$1" "$2"; }
say(){ c "1;36" "==> $*"; }
die(){ c "1;31" "ERROR: $*"; exit 1; }

NODE_PID=""; WD_PID=""
cleanup(){
  c "1;33" "tearing down…"
  [ -n "$WD_PID" ]   && kill "$WD_PID"   2>/dev/null || true
  [ -n "$NODE_PID" ] && kill "$NODE_PID" 2>/dev/null || true
  wait 2>/dev/null || true
}
trap cleanup EXIT INT TERM

if [ "$REBUILD" = 1 ] || [ ! -x "$SPECIED" ] || [ ! -x "$WALLETD" ]; then
  say "building (cmake --build)…"
  cmake -S "$ROOT" -B "$BUILD_DIR" >/dev/null
  cmake --build "$BUILD_DIR" -j8 --target specied specie-walletd
fi
[ -x "$SPECIED" ]  || die "specied not built at $SPECIED"
[ -x "$WALLETD" ] || die "specie-walletd not built at $WALLETD"

say "preflight: clearing ports $NODE_PORT + $WALLET_PORT and stale daemons…"
pkill -f "datadir=$NODE_DATADIR"   2>/dev/null || true
pkill -f "datadir=$WALLET_DATADIR" 2>/dev/null || true
for p in "$NODE_PORT" "$WALLET_PORT"; do
  pids="$(lsof -nP -ti ":$p" -sTCP:LISTEN 2>/dev/null || true)"
  if [ -n "$pids" ]; then
    c "1;33" "    port $p was held by PID(s) $pids — freeing"
    kill $pids 2>/dev/null || true
  fi
done
sleep 1
for p in "$NODE_PORT" "$WALLET_PORT"; do
  if lsof -nP -i ":$p" -sTCP:LISTEN >/dev/null 2>&1; then
    die "port $p is still in use after preflight (another process owns it). Free it or set NODE_PORT/WALLET_PORT."
  fi
done
c "0;32" "    ports clear"
mkdir -p "$LOGDIR" "$WALLET_DATADIR"
if [ "$SETUP" = 1 ]; then
  say "--setup: wiping wallet datadir $WALLET_DATADIR (fresh first-run)"
  rm -rf "$WALLET_DATADIR"; mkdir -p "$WALLET_DATADIR/keys"
fi
[ "$KEEP_NODE" = 1 ] || rm -rf "$NODE_DATADIR"
mkdir -p "$NODE_DATADIR"
rm -f "$NODE_DATADIR/.cookie" "$WALLET_DATADIR/.cookie"

wait_cookie(){
  for _ in $(seq 1 120); do
    grep -q 'FATAL' "$3" 2>/dev/null && { c "1;31" "$4 FATAL:"; tail -5 "$3"; exit 1; }
    kill -0 "$2" 2>/dev/null || { c "1;31" "$4 exited:"; tail -8 "$3"; exit 1; }
    [ -s "$1" ] && return 0
    sleep 1
  done
  die "$4 did not write its cookie in time (see $3)"
}

say "starting specied (regtest, RPC :$NODE_PORT)  log: $LOGDIR/specied.log"
"$SPECIED" --chain=regtest --datadir="$NODE_DATADIR" --rpc --rpcport="$NODE_PORT" \
  >"$LOGDIR/specied.log" 2>&1 &
NODE_PID=$!
wait_cookie "$NODE_COOKIE" "$NODE_PID" "$LOGDIR/specied.log" "specied"
c "0;32" "    specied up (tip 0)"

if [ -z "$(ls -A "$WALLET_DATADIR/keys" 2>/dev/null)" ]; then
  c "0;33" "    (first run: specie-walletd will generate an XMSS key, ~45s)"
fi

WALLETD_PASSARG=""
if [ "$LOCKMODE" = 1 ]; then
  if [ ! -f "$WALLET_DATADIR/seed.enc" ]; then
    say "provisioning encrypted seed (--lock; first run keygens ~45s)…"
    "$WALLETD" --chain=regtest --datadir="$WALLET_DATADIR" --rpcport="$WALLET_PORT" \
      --node-endpoint="127.0.0.1:$NODE_PORT" --node-cookie="$NODE_COOKIE" \
      --passphrase="$DEMO_PASS" >"$LOGDIR/walletd-provision.log" 2>&1 &
    PV=$!
    for _ in $(seq 1 120); do
      grep -qi 'listening' "$LOGDIR/walletd-provision.log" && break
      kill -0 "$PV" 2>/dev/null || break
      sleep 1
    done
    kill "$PV" 2>/dev/null || true; wait "$PV" 2>/dev/null || true
    rm -f "$WALLET_DATADIR/.cookie"
    c "0;32" "    seed.enc provisioned"
  fi
fi

say "starting specie-walletd (:$WALLET_PORT -> node :$NODE_PORT)  log: $LOGDIR/walletd.log"
"$WALLETD" --chain=regtest --datadir="$WALLET_DATADIR" --rpcport="$WALLET_PORT" \
  --node-endpoint="127.0.0.1:$NODE_PORT" --node-cookie="$NODE_COOKIE" $WD_DEBUG $WD_SETUP \
  >"$LOGDIR/walletd.log" 2>&1 &
WD_PID=$!
wait_cookie "$WALLET_DATADIR/.cookie" "$WD_PID" "$LOGDIR/walletd.log" "specie-walletd"
if [ "$LOCKMODE" = 1 ]; then c "1;35" "    🔒 booted LOCKED — in the GUI, unlock with passphrase: $DEMO_PASS"
elif [ "$SETUP" = 1 ]; then c "1;35" "    🌱 booted with NO wallet — the GUI will create or restore one"
else c "0;32" "    specie-walletd up"; fi

CK="$(cat "$WALLET_DATADIR/.cookie")"
post(){ curl -s --user "$1" -H 'content-type: application/json' \
  --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$2\",\"params\":[]}" \
  "http://127.0.0.1:$WALLET_PORT/"; }
echo
say "wallet RPC proof (real walletd -> live specied):"
echo "  getinfo    : $(post "$CK" getinfo)"
if [ "$SETUP" = 1 ]; then
  echo "  (no wallet yet: getinfo.needs_setup=true — the GUI shows create-or-restore onboarding)"
elif [ "$LOCKMODE" = 1 ]; then
  echo "  (locked: getaddress/getbalance return -13 until you unlock in the GUI with '$DEMO_PASS')"
  echo "  getaddress : $(post "$CK" getaddress)"
else
  echo "  getaddress : $(post "$CK" getaddress)"
  echo "  getbalance : $(post "$CK" getbalance)"
fi
BAD=$(curl -s -o /dev/null -w '%{http_code}' --user "__cookie__:deadbeef" \
  -H 'content-type: application/json' \
  --data '{"jsonrpc":"2.0","id":1,"method":"getinfo","params":[]}' \
  "http://127.0.0.1:$WALLET_PORT/")
if [ "$BAD" = "401" ]; then c "0;32" "  neg control : bad cookie -> HTTP 401 (fails closed, no fixture)"
else c "1;31" "  neg control : bad cookie -> HTTP $BAD (EXPECTED 401)"; fi

COOKIE_PATH="$WALLET_DATADIR/.cookie"

if [ "$NO_GUI" = 1 ]; then
  echo
  say "daemons running (--no-gui). For the UI:"
  echo "    export VITE_WALLETD_COOKIE=\"$COOKIE_PATH\""
  c "1;33" "Press Ctrl-C to stop both daemons."
  wait "$WD_PID"
  exit 0
fi

[ -d "$UI_DIR/node_modules" ] || { say "installing UI deps (npm install)…"; (cd "$UI_DIR" && npm install); }
echo
say "launching the Tauri GUI wired to the real daemon…"
c "1;33" "  Expect: DEV badge GONE · Settings data source = walletd · tip = real (0, climbing) not 128,400."
c "1;33" "  Quitting the GUI (or Ctrl-C here) shuts down both daemons."
echo
cd "$UI_DIR"
VITE_WALLETD_COOKIE="$COOKIE_PATH" VITE_WALLETD_ENDPOINT="127.0.0.1:$WALLET_PORT" npm run tauri dev
