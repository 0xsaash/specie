// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// specied: entry point of the Specie full node.
// main() only forwards to specie::node::NodeMain, which parses command-line arguments and specie.conf,
// optionally daemonizes, runs the initialization phases, serves, and shuts down. The logic lives in
// node/init.cpp, structured after Bitcoin Core's init.cpp, as bitcoind's main() is a thin wrapper too.

#include <node/init.hpp>

int main(int argc, char** argv) {
  return specie::node::NodeMain(argc, argv);
}
