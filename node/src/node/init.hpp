// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Declares the Specie daemon entry point, structured to mirror Bitcoin's init.cpp and bitcoind.cpp
// so divergence from upstream is auditable.
// NodeMain() parses arguments and specie.conf, optionally daemonizes, runs the AppInit phases,
// serves, and shuts down; main() forwards to it.
// Vendored from Bitcoin unchanged: ArgsManager, config files, the datadir lock, logging,
// GetDataDirNet, SignalInterrupt and the -daemon fork. Specie-specific: AppInitMain's body
// assembles the Specie node (coin state and chainstate) rather than a coins-engine node.

#ifndef SPECIE_NODE_INIT_HPP
#define SPECIE_NODE_INIT_HPP

namespace specie::node {

// Runs the Specie node and returns the process exit code.
int NodeMain(int argc, char** argv);

}

#endif
