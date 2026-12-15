// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Shim for <validation.h> in the vendored net RPC code.
//
// The vendored net RPCs include <validation.h> only for the global cs_main lock, taken in
// getnetworkinfo. Bitcoin's own header pulls in the whole chainstate and coins engine, so this
// shim exposes just the cs_main declaration (defined in node/cs_main.cpp).

#ifndef SPECIE_RPC_SHIM_VALIDATION_H
#define SPECIE_RPC_SHIM_VALIDATION_H

#include <kernel/cs_main.h>

#endif
