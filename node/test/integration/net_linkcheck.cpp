// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Link check for the specie_net library (the net_processing message handler and its shims).
// Taking the address of PeerManager::make forces the linker to pull in net_processing.cpp.o and
// resolve its whole symbol closure against the chainstate, so a successful link proves
// link-completeness for real. It does not start the P2P stack.
// Any edit that breaks the net symbol surface fails the build here.

#include <net_processing.h>

#include <cstdio>

int main() {
  auto* fp = &PeerManager::make;
  std::printf("specie_net link-check OK: PeerManager::make @ %p\n", reinterpret_cast<void*>(fp));
  return 0;
}
