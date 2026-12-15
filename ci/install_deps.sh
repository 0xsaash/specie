#!/usr/bin/env bash
# Installs the dependencies for building, testing and documenting this repository, so a fresh
# machine builds without hand setup. Developers, CI workers and ci/Dockerfile share its lists.
#
# Usage: ci/install_deps.sh [--check] [GROUP...]
#   build   (default) compilers, CMake, Python, libsodium, Boost and the Rust toolchain
#   docs    TeX Live for the specifications and papers
#   ui      Node.js and the Tauri libraries for the wallet desktop UI
#   formal  Lean and the wire-track toolchain
#   all     every group;  --check lists what is missing and installs nothing
# Supported: Ubuntu 22.04, 24.04 and 26.04 (apt) and macOS (Homebrew).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"

NODE_VERSION=v24.24.0
NODE_SHA256_linux_x64=e18f625c59096773a08eabc889e41a9b44a265478ca3ad36441b66f8216dde17
NODE_SHA256_linux_arm64=1d72b6c0f94bed300f455af7a57c373b1b899cf6768c51176b336a200db5de31
NODE_SHA256_darwin_arm64=b44dda7ea8b483f634fc68905757ce3f75f20a52467d748a12dfc364eb605960
NODE_SHA256_darwin_x64=9f749d88dc6e897408052afabe47634f9543b3f79a1e019324cbc8adba4c4862
NODE_PREFIX="${SPECIE_NODE_PREFIX:-$HOME/.local/specie-node}"

APT_BUILD="build-essential ca-certificates curl git python3 cmake ninja-build pkg-config xz-utils
  libsodium-dev libboost-dev libboost-test-dev"
APT_DOCS="texlive-latex-base texlive-latex-recommended texlive-latex-extra texlive-fonts-recommended
  texlive-fonts-extra texlive-pictures texlive-science texlive-plain-generic poppler-utils"
APT_UI="file libwebkit2gtk-4.1-dev libgtk-3-dev librsvg2-dev libayatana-appindicator3-dev libxdo-dev
  libssl-dev"
BREW_BUILD="cmake:cmake pkg-config:pkg-config python:python3 libsodium:pc=libsodium boost:boost"
BREW_DOCS="poppler:pdftotext"

CHECK=0; SELECTED=()
for a in "$@"; do case "$a" in
  --check) CHECK=1 ;;
  build|docs|ui|formal) SELECTED+=("$a") ;;
  all) SELECTED+=(build docs ui formal) ;;
  -h|--help) sed -n '2,11p' "$0"; exit 0 ;;
  *) echo "install_deps: unknown argument '$a' (see --help)" >&2; exit 2 ;;
esac; done
[ ${#SELECTED[@]} -gt 0 ] || SELECTED=(build)

missing=()
sha256_of() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d" " -f1; }
note() { printf '  %s\n' "$*"; }

OS=$(uname -s)
if [ "$OS" = Linux ]; then
  [ -r /etc/os-release ] && . /etc/os-release
  case "${ID:-}:${VERSION_ID:-}" in
    ubuntu:22.04|ubuntu:24.04|ubuntu:26.04) ;;
    *) echo "install_deps: untested distribution ${PRETTY_NAME:-unknown}; continuing with apt" >&2 ;;
  esac
  SUDO=""; [ "$(id -u)" = 0 ] || SUDO=sudo
elif [ "$OS" != Darwin ]; then
  echo "install_deps: unsupported system $OS" >&2; exit 2
fi

apt_missing() { local p; for p in $*; do dpkg-query -W -f='${Status}' "$p" 2>/dev/null | grep -q 'ok installed' || echo "$p"; done; }
apt_install() {
  local want; want=$(apt_missing "$@")
  [ -z "$want" ] && return 0
  if [ "$CHECK" = 1 ]; then for p in $want; do missing+=("$p (apt)"); done; return 0; fi
  $SUDO env DEBIAN_FRONTEND=noninteractive apt-get update -qq
  $SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends $want
}
brew_install() {
  command -v brew >/dev/null || { missing+=("Homebrew (https://brew.sh)"); return 0; }
  local entry formula probe want=()
  for entry in "$@"; do
    formula=${entry%%:*}; probe=${entry#*:}
    case "$probe" in
      pc=*) pkg-config --exists "${probe#pc=}" 2>/dev/null && continue ;;
      boost) [ -f "$(brew --prefix)/include/boost/version.hpp" ] && continue ;;
      *) command -v "$probe" >/dev/null && continue ;;
    esac
    want+=("$formula")
  done
  [ ${#want[@]} -eq 0 ] && return 0
  if [ "$CHECK" = 1 ]; then for p in "${want[@]}"; do missing+=("$p (brew)"); done; return 0; fi
  brew install "${want[@]}"
}

gcc13_ubuntu2204() {
  command -v g++-13 >/dev/null && return 0
  if [ "$CHECK" = 1 ]; then missing+=("g++-13 (ppa:ubuntu-toolchain-r/test)"); return 0; fi
  apt_install software-properties-common gnupg
  $SUDO add-apt-repository -y ppa:ubuntu-toolchain-r/test
  $SUDO env DEBIAN_FRONTEND=noninteractive apt-get update -qq
  $SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends gcc-13 g++-13
}

rust_toolchain() {
  export PATH="${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"
  if ! command -v rustup >/dev/null; then
    if [ "$CHECK" = 1 ]; then missing+=("rustup (https://rustup.rs)"); return 0; fi
    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none
  fi
  local want; want=$(sed -n 's/^channel *= *"\(.*\)"/\1/p' "$ROOT/rust-toolchain.toml")
  if rustup toolchain list | grep -q "^$want"; then return 0; fi
  if [ "$CHECK" = 1 ]; then missing+=("Rust $want (rustup)"); return 0; fi
  (cd "$ROOT" && rustup toolchain install)
}

group_build() {
  echo "== build"
  if [ "$OS" = Linux ]; then
    apt_install $APT_BUILD
    [ "${VERSION_ID:-}" = 22.04 ] && gcc13_ubuntu2204
  else
    xcode-select -p >/dev/null 2>&1 || missing+=("Xcode command line tools (xcode-select --install)")
    brew_install $BREW_BUILD
  fi
  rust_toolchain
}

group_docs() {
  echo "== docs"
  if [ "$OS" = Linux ]; then apt_install $APT_DOCS; else
    brew_install $BREW_DOCS
    command -v pdflatex >/dev/null || missing+=("pdflatex (brew install --cask mactex-no-gui)")
  fi
}

group_ui() {
  echo "== ui"
  [ "$OS" = Linux ] && apt_install $APT_UI
  local os arch key; os=$(uname -s | tr 'A-Z' 'a-z'); arch=$(uname -m)
  case "$arch" in x86_64) arch=x64 ;; aarch64|arm64) arch=arm64 ;; esac
  key="NODE_SHA256_${os}_${arch}"
  [ -n "${!key:-}" ] || { echo "install_deps: no pinned Node.js build for $os-$arch" >&2; exit 2; }
  local dir="$NODE_PREFIX/node-$NODE_VERSION-$os-$arch"
  if [ -x "$dir/bin/node" ]; then note "Node.js $NODE_VERSION at $dir/bin"; return 0; fi
  if [ "$CHECK" = 1 ]; then missing+=("Node.js $NODE_VERSION (into $NODE_PREFIX)"); return 0; fi
  local tmp; tmp=$(mktemp -d)
  curl -sSf -o "$tmp/node.tar.xz" "https://nodejs.org/dist/$NODE_VERSION/node-$NODE_VERSION-$os-$arch.tar.xz"
  sha256_of "$tmp/node.tar.xz" | grep -qx "${!key}" || { echo "install_deps: Node.js checksum mismatch" >&2; exit 1; }
  mkdir -p "$NODE_PREFIX" && tar -xJf "$tmp/node.tar.xz" -C "$NODE_PREFIX" && rm -rf "$tmp"
  note "Node.js $NODE_VERSION installed; add $dir/bin to PATH"
}

group_formal() {
  echo "== formal"
  export PATH="$HOME/.elan/bin:$PATH"
  if ! command -v elan >/dev/null; then
    if [ "$CHECK" = 1 ]; then missing+=("elan (Lean toolchain manager)"); else
      curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
    fi
  fi
  local wire=1
  [ "$OS" = Linux ] && [ "$(uname -m)" = x86_64 ] || { wire=0; note "the wire-track toolchain is published for Linux x86-64 only; skipping it"; }
  if [ "$CHECK" = 1 ]; then
    bash "$ROOT/ci/provision_lean_host.sh" --check >/dev/null 2>&1 || missing+=("Lean dependencies (ci/provision_lean_host.sh --prime)")
    [ "$wire" = 0 ] || bash "$ROOT/ci/provision_wire_deps.sh" --check >/dev/null 2>&1 || missing+=("wire toolchain (ci/provision_wire_deps.sh)")
    return 0
  fi
  bash "$ROOT/ci/provision_lean_host.sh" --prime
  [ "$wire" = 1 ] || return 0
  # The first step ends with a readiness check that fails until --packages has run.
  bash "$ROOT/ci/provision_wire_deps.sh" || true
  bash "$ROOT/ci/provision_wire_deps.sh" --packages
  bash "$ROOT/ci/provision_wire_deps.sh" --check
  bash "$ROOT/ci/assemble_wire_coexist.sh" --build
}

for g in "${SELECTED[@]}"; do "group_$g"; done

if [ ${#missing[@]} -gt 0 ]; then
  echo "missing:"; for m in "${missing[@]}"; do note "$m"; done
  [ "$CHECK" = 1 ] && echo "run ci/install_deps.sh ${SELECTED[*]} to install them"
  exit 1
fi
echo "install_deps: ${SELECTED[*]} ready"
