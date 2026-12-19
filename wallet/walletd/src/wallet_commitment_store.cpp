// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Persist used inputs and paid invoice commitments with the same strict set encoding.
#include "wallet_state_files.hpp"
#include "wallet_rpc.hpp"
#include "specie/wallet/atomic_file.h"
#include <algorithm>
#include <limits>
#include <set>

namespace specie::walletd {
using namespace specie::wallet;
namespace {
constexpr char USED_MAGIC[8] = {'S', 'P', 'C', 'U', 'S', 'E', 'D', '1'};
constexpr char INVOICE_MAGIC[8] = {'S', 'P', 'C', 'I', 'N', 'V', 'P', '1'};

void write_set(const WalletContext& w, const std::string& path, const char magic[8], const std::set<Hash>& items) {
  if (items.size() > UINT32_MAX)
    throw std::runtime_error("wallet commitment count exceeds the file format");
  const auto count = static_cast<uint32_t>(items.size());
  std::vector<uint8_t> payload;
  for (int i = 0; i < 4; ++i)
    payload.push_back(uint8_t(count >> (8 * i)));
  for (const auto& commitment : items)
    payload.insert(payload.end(), commitment.begin(), commitment.end());
  marker_frame_write(path, magic, payload, marker_seed_for(w));
}

std::set<Hash> read_set(const WalletContext& w, const std::string& path, const char magic[8]) {
  if (path.empty())
    return {};
  std::vector<uint8_t> bytes;
  const auto status = read_file_status(path, bytes);
  if (status == ReadStatus::Absent)
    return {};
  if (status != ReadStatus::Ok)
    throw std::runtime_error(path + " is UNREADABLE; restore an authenticated copy");
  if (!w.km)
    return {};
  const auto payload = marker_frame_read(std::move(bytes), magic, marker_seed_for(w));
  if (!payload || payload->size() < 4)
    throw std::runtime_error(path + " has an invalid frame or keyed MAC; restore an authenticated copy");
  uint32_t count = 0;
  for (int i = 0; i < 4; ++i)
    count |= uint32_t((*payload)[i]) << (8 * i);
  if (payload->size() - 4 != uint64_t(count) * Hash{}.size())
    throw std::runtime_error(path + ": incorrect record count or trailing bytes");
  std::set<Hash> result;
  auto it = payload->begin() + 4;
  for (uint32_t i = 0; i < count; ++i) {
    Hash commitment;
    std::copy_n(it, commitment.size(), commitment.begin());
    it += commitment.size();
    if (!result.insert(commitment).second)
      throw std::runtime_error(path + ": duplicate commitment");
  }
  return result;
}
}

void persist_used(const WalletContext& w) {
  persist_used(w, w.used_coins);
}
void persist_used(const WalletContext& w, const std::set<Hash>& used) {
  if (w.used_path.empty())
    return;
  if (!w.km)
    throw std::runtime_error("cannot persist used coins while locked");
  write_set(w, w.used_path, USED_MAGIC, used);
}
std::set<Hash> read_used_coins(const WalletContext& w) {
  return read_set(w, w.used_path, USED_MAGIC);
}
void load_used(WalletContext& w) {
  w.used_coins = read_used_coins(w);
}
void persist_invoices(const WalletContext& w) {
  if (!w.invoices_path.empty() && w.km)
    write_set(w, w.invoices_path, INVOICE_MAGIC, w.paid_invoices);
}
std::set<Hash> read_paid_invoices(const WalletContext& w) {
  return read_set(w, w.invoices_path, INVOICE_MAGIC);
}
void load_invoices(WalletContext& w) {
  w.paid_invoices = read_paid_invoices(w);
}
}
