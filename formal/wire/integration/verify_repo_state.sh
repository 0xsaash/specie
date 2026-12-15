#!/bin/bash
# Build the repo's wire proof files and check that every claimed theorem exists.
#
# The files are taken from this working tree, copied into a scratch copy of the assembled build
# tree (see ci/assemble_wire_coexist.sh), and built in dependency order. A missing or stale file
# fails here. Usage: verify_repo_state.sh [remote]; `local` (default, or $WIRE_REMOTE) runs here,
# any other value is an ssh host and requires WIRE_HOME and WC_CORPUS to be set explicitly.
# Overridable paths: WIRE_HOME, WIRE_COEXIST, WIRE_AENEAS, WC_VERIFY_DST, WC_CORPUS.
set -uo pipefail
REMOTE="${1:-${WIRE_REMOTE:-local}}"
if [ "$REMOTE" != "local" ]; then
  [ -n "${WIRE_HOME:-}" ] || { echo "FAIL remote mode ($REMOTE) requires WIRE_HOME to be set to a path on that host"; exit 1; }
  [ -n "${WC_CORPUS:-}" ] || { echo "FAIL remote mode ($REMOTE) requires WC_CORPUS to be set to a formal/ tree on that host"; exit 1; }
fi
WIRE_HOME="${WIRE_HOME:-$HOME/.cache/specie-wire}"
if [ "$REMOTE" = "local" ]; then
  rsh() { bash -c "$1"; }
  rcp() { cp "$1" "$2"; }
else
  _CM=(-o ControlMaster=auto -o "ControlPath=/tmp/wcmv.%C" -o ControlPersist=600 -o BatchMode=yes)
  rsh() { ssh "${_CM[@]}" "$REMOTE" "$1"; }
  rcp() { scp -q "${_CM[@]}" "$1" "$REMOTE:$2"; }
fi
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC="${WIRE_COEXIST:-$WIRE_HOME/coexist}"
DST="${WC_VERIFY_DST:-$WIRE_HOME/verify}"
MODULES="Adm Invert LeBridge CursorPf Coinbase Canon Decoder Compose Accept Adapter Verify"

REPO_ROOT="$(cd "$HERE/../../.." && pwd)"
if [ -n "${WC_CORPUS:-}" ]; then
  CORPUS="$WC_CORPUS"
  echo "corpus tree: $CORPUS (explicitly borrowed via WC_CORPUS)"
elif [ -d "$REPO_ROOT/formal/.lake/build/lib/lean/Specie" ]; then
  CORPUS="$REPO_ROOT/formal"
else
  echo "FAIL this clone's formal/.lake is not primed, so the corpus cannot be built from it."
  echo "     Prime it (see ci/lean_deps_preflight.sh: 'lake exe cache get' in formal/, or rsync"
  echo "     .lake/packages from a built clone), or name a tree to borrow explicitly:"
  echo "         WC_CORPUS=/path/to/formal $0 $*"
  echo "     A borrowed tree is checked against this one for drift."
  exit 1
fi
corpus_deps() { grep -h '^import Specie' "$HERE"/*.lean 2>/dev/null | sed 's/^import //' | sort -u; }
rsh "cd $CORPUS/.. 2>/dev/null && echo \"  head=\$(git rev-parse --short HEAD 2>/dev/null) dirty=\$(git status --porcelain 2>/dev/null | wc -l | tr -d ' ')\"" || true
cdep_bad=0
for mod in $(corpus_deps); do
  rel="formal/$(echo "$mod" | tr '.' '/').lean"
  mine=$( [ -f "$REPO_ROOT/$rel" ] && shasum -a 256 "$REPO_ROOT/$rel" | cut -c1-16 )
  theirs=$( rsh "shasum -a 256 $CORPUS/${rel#formal/} 2>/dev/null | cut -c1-16" )
  if [ -z "$mine" ] || [ -z "$theirs" ] || [ "$mine" != "$theirs" ]; then
    echo "FAIL corpus dependency differs: $mod"
    echo "     under test: ${mine:-<missing>}"
    echo "     $CORPUS:    ${theirs:-<missing>}"
    cdep_bad=1
  else
    echo "ok   corpus dep $mod ($mine)"
  fi
done
[ "$cdep_bad" = 0 ] || { echo "FAIL the corpus tree this gate builds against does not match the tree under test"; exit 1; }

rsh "rm -rf $DST && mkdir -p \$(dirname $DST) && cp -r $SRC $DST && rm -f $DST/FullV2W/{$(echo $MODULES | tr ' ' ',')}.lean" || exit 1
for m in $MODULES; do
  rcp "$HERE/$m.lean" "$DST/FullV2W/" || exit 1
done

# Every listed theorem is checked with `#print axioms`: a commented-out theorem still compiles,
# so the module build alone cannot detect it.
MANIFEST="$HERE/expected_theorems.txt"
if [ -f "$MANIFEST" ]; then
  AUDIT=$(mktemp)
    { for m in $MODULES; do echo "import FullV2W.$m"; done
    grep -v '^#' "$MANIFEST" | grep -v '^[[:space:]]*$' | sed 's/^/#print axioms /'
  } > "$AUDIT"
  rcp "$AUDIT" "$DST/FullV2W/GateAudit.lean" || exit 1
  rm -f "$AUDIT"
fi

AENEAS="${WIRE_AENEAS:-$WIRE_HOME/aeneas}"
rsh "cd $DST && A=$AENEAS/tools/backends/lean; C=$CORPUS
  export PATH=\$HOME/.elan/bin:\$PATH
  P=\"\$A/.lake/build/lib/lean:\$C/.lake/build/lib/lean:$DST/.lake/build/lib/lean\"
  for pkg in mathlib batteries aesop Qq proofwidgets importGraph plausible Cli LeanSearchClient; do
    P=\"\$P:\$C/.lake/packages/\$pkg/.lake/build/lib/lean\"
  done
  export LEAN_PATH=\"\$P\"
  rc=0
  # remove the oleans first: otherwise a module that fails to build leaves its previous olean in
  # place and everything downstream, including the manifest check, reads that instead.
  for m in $MODULES; do rm -f .lake/build/lib/lean/FullV2W/\$m.olean; done
  for m in $MODULES; do
    out=\$(nice -n 15 timeout 1800 lean --tstack=262144 \\
             -o .lake/build/lib/lean/FullV2W/\$m.olean FullV2W/\$m.lean 2>&1)
    # Lean's own warning is the check for a hole, not a source scan: a source scan matches the word
    # inside docstrings and misses admit and a sorryAx reached through a helper. The pattern is
    # 'uses .sorry' with a regex dot because Lean writes the word in backticks.
    if echo \"\$out\" | grep -qE \"error|uses .sorry|sorryAx\"; then
      echo \"FAIL \$m\"; echo \"\$out\" | grep -E \"error|uses .sorry|sorryAx\" | head -5; rc=1
    else
      echo \"ok   \$m\"
    fi
  done
  # The pattern is case-insensitive and covers both wordings, since Lean writes 'Unknown constant'
  # with a capital U. Run only when every module built: otherwise a stale olean from a previous
  # build would report the theorems as present.
  if [ \$rc -eq 0 ] && [ -f FullV2W/GateAudit.lean ]; then
    out=\$(nice -n 15 timeout 1800 lean --tstack=262144 FullV2W/GateAudit.lean 2>&1)
    if echo \"\$out\" | grep -qiE 'unknown (constant|identifier)'; then
      echo 'FAIL claimed theorem(s) absent:'
      echo \"\$out\" | grep -iE 'unknown (constant|identifier)' | head -10; rc=1
    else
      echo \"ok   manifest (\$(grep -c '#print axioms' FullV2W/GateAudit.lean) theorems present)\"
      echo \"\$out\" | awk '
        /depends on axioms:/ { joining=1; line=\$0 }
        joining==1 && !/depends on axioms:/ { line=line \" \" \$0 }
        joining==1 && /\\]/ { gsub(/[ \\t]+/, \" \", line); print \"AXIOMS \" line; joining=0 }
        /does not depend on any axioms/ { print \"AXIOMS \" \$0 }'
    fi
  fi
  exit \$rc"
