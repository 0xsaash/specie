// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// In-memory address trees for signer tests that exercise the durable binding journal separately.

#ifndef SPECIE_WALLET_TESTUTIL_BINDING_TREES_H
#define SPECIE_WALLET_TESTUTIL_BINDING_TREES_H

#include "specie/wallet/binding.h"

namespace specie::wallet::test {

class SignerWithTrees : public BindOnceSigner {
public:
  SignerWithTrees(std::function<Seed(const Path&)> seed_for, std::string store)
      : BindOnceSigner(seed_for, std::move(store)) {
    set_tree_provider(
        [this, seed_for](uint32_t branch, uint32_t index) -> XmssTree& {
          const auto address = std::make_pair(branch, index);
          auto it = trees_.find(address);
          if (it == trees_.end())
            it = trees_.try_emplace(address, seed_for({branch, index, 0})).first;
          return it->second;
        },
        [](uint32_t, uint32_t, const std::vector<uint8_t>&) {});
    set_freshness([] { return true; });
  }

private:
  std::map<std::pair<uint32_t, uint32_t>, XmssTree> trees_;
};

}

#endif
