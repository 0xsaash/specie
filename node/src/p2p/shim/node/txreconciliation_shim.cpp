// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Inert stub of TxReconciliationTracker (BIP330 set reconciliation, Erlay).
// Bitcoin's txreconciliation.cpp depends on minisketch. Reconciliation is a pure tx-relay feature,
// and -txreconciliation is not a registered option in the node, so it is never enabled or negotiated.
// To avoid the dependency, the pimpl Impl is empty and every method returns a neutral value.

#include <node/txreconciliation.h>

#include <memory>

class TxReconciliationTracker::Impl {};

TxReconciliationTracker::TxReconciliationTracker(uint32_t)
    : m_impl{std::make_unique<TxReconciliationTracker::Impl>()} {}
TxReconciliationTracker::~TxReconciliationTracker() = default;

uint64_t TxReconciliationTracker::PreRegisterPeer(NodeId) {
  return 0;
}

ReconciliationRegisterResult TxReconciliationTracker::RegisterPeer(NodeId, bool, uint32_t, uint64_t) {
  return ReconciliationRegisterResult::NOT_FOUND;
}

void TxReconciliationTracker::ForgetPeer(NodeId) {}
bool TxReconciliationTracker::IsPeerRegistered(NodeId) const {
  return false;
}
