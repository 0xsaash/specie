// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Test-only subclass of ChainstateManager used by the net test suites.
// It exposes JumpOutOfIbd() and ResetIbd(), which pass through to the coin state's
// initial-block-download latch. It adds no data members, so a static_cast from the node's
// chainman to TestChainstateManager reinterprets the same object.
#ifndef SPECIE_TEST_UTIL_VALIDATION_H
#define SPECIE_TEST_UTIL_VALIDATION_H

#include <validation.h>

struct TestChainstateManager : public ChainstateManager {};

#endif
