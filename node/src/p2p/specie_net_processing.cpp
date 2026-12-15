// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Definition of SpecieMessageProcessor::ProcessMessage, which handles no message and returns false.
// It is not the dispatch path; see specie_net_processing.h.

#include <p2p/specie_net_processing.h>

namespace specie {

bool SpecieMessageProcessor::ProcessMessage(const std::string&) {
  (void)m_validation;
  return false;
}

}
