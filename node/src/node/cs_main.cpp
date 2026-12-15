// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Single definition of the global ::cs_main lock.
// The kernel header declares the lock as an extern and never defines it; this file does. The block-
// index
// codec, the commit sink, chain persistence and the node-context genesis commit all take
// LOCK(::cs_main).
// It is the one serialization lock of the chain layer: there is no separate chainstate-manager mutex
// behind it.

#include <sync.h>

RecursiveMutex cs_main;
