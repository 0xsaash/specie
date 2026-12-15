// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Specie P2P message processor: an early adaptation surface that is not wired up.
// Nothing names SpecieMessageProcessor or the netmsg constants, and ProcessMessage always returns
// false. Real message handling is the vendored net_processing.cpp, driven by node/peer_stack.cpp
// through PeerManager::make. This unit is still compiled into specie_net, so it links and looks
// live; it is not the dispatch path.

#ifndef SPECIE_P2P_SPECIE_NET_PROCESSING_H
#define SPECIE_P2P_SPECIE_NET_PROCESSING_H

#include <chainstate/specie_validation_interface.h>

#include <string>

namespace specie {

// Specie wire message command names, following Bitcoin's naming.
namespace netmsg {
inline constexpr const char* HEADERS = "headers";
inline constexpr const char* GETHEADERS = "getheaders";
inline constexpr const char* BLOCK = "block";
inline constexpr const char* TX = "tx";
}

// Inbound message entry point for the net layer; it handles no command and returns false.
class SpecieMessageProcessor {
public:
  explicit SpecieMessageProcessor(SpecieValidationInterface& validation) : m_validation(validation) {}

  bool ProcessMessage(const std::string& command);

private:
  SpecieValidationInterface& m_validation;
};

}

#endif
