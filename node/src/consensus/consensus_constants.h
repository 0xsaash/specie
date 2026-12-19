// AUTO-GENERATED from conformance/consensus_constants.json — DO NOT EDIT.
// Regenerate: python3 cmake/gen_consensus_constants.py \
//   conformance/consensus_constants.json node/src/consensus/consensus_constants.h
#ifndef SPECIE_CONSENSUS_CONSTANTS_H
#define SPECIE_CONSENSUS_CONSTANTS_H

#include <cstdint>
#include <string_view>

namespace specie::consensus {

inline constexpr std::string_view SPEC_VERSION = "1.7";
inline constexpr std::string_view PARAMETER_DIGEST_SHA256 = "3e655afa2a31236862dc2b12444a5e9fcf5e723a65cc0d8020503d5536d583a8";

inline constexpr int64_t RULES_VERSION = 1;
inline constexpr int64_t MAX_INPUTS = 32;
inline constexpr int64_t MAX_OUTPUTS = 32;
inline constexpr int64_t UNITS_PER_COIN = 1000000;
inline constexpr int64_t A_MAX = 4294967295;
inline constexpr int64_t F_FEE_UNITS = 2;
inline constexpr int64_t FLOOR_UNITS = 21000;
inline constexpr int64_t EMISSION_INITIAL_UNITS = 50000000;
inline constexpr int64_t HALVING_INTERVAL_BLOCKS = 210000;
inline constexpr int64_t BLOCK_INTERVAL_SECONDS = 600;
inline constexpr int64_t ASERT_HALFLIFE_SECONDS = 172800;
inline constexpr int64_t TREE_DEPTH = 30;
inline constexpr int64_t RING_SLOTS = 128;
inline constexpr int64_t RING_DEPTH = 7;
inline constexpr int64_t COINBASE_MATURITY_BLOCKS = 128;
inline constexpr int64_t HEADER_BYTES = 292;
inline constexpr int64_t PREFIX_BYTES = 292;
inline constexpr int64_t POW_DOM = 1397772375;
inline constexpr int64_t POW_DOM_OUTER = 1397772367;
inline constexpr int64_t POW_WORDS = 9;
inline constexpr int64_t POW_LIMBS = 99;
inline constexpr int64_t POW_DIGEST_BYTES = 48;
inline constexpr int64_t MAX_RELEASE_AMOUNT_UNITS = 1000000000;
inline constexpr uint32_t DOM_LAST_OUTPUT = 0x4c415354;

inline constexpr std::size_t OFF_N_VERSION = 0;
inline constexpr std::size_t OFF_HASH_PREV_BLOCK = 4;
inline constexpr std::size_t OFF_PAYLOAD_ROOT = 36;
inline constexpr std::size_t OFF_N_TIME = 68;
inline constexpr std::size_t OFF_N_BITS = 72;
inline constexpr std::size_t OFF_N_NONCE = 76;
inline constexpr std::size_t OFF_STATE_ROOT = 80;
inline constexpr std::size_t OFF_RULES_VERSION = 128;
inline constexpr std::size_t OFF_EXTRA_NONCE = 132;
inline constexpr std::size_t OFF_RING_ROOT = 140;
inline constexpr std::size_t OFF_EXECUTION_ROOT = 188;
inline constexpr std::size_t OFF_BRIDGE_ROOT = 236;
inline constexpr std::size_t OFF_BASE_FEE = 284;

inline constexpr std::string_view R_GENESIS_HEX = "0b0d385d50091c12003c74d130a81da81614843263228c4e42d42ae64908ac2f5fc32e7b371ab14f0c2abd9e34b2270d";
inline constexpr std::string_view Q_GENESIS_HEX = "7d4c31d106a60a1731fa077e5db28ce02f25ab6d628bcf68354847186281a3160b83cc2f2df9fd613a4b80a54be0d65c";

inline constexpr uint8_t  TX_VERSION_BRIDGE_LOCK = 2;
inline constexpr uint32_t OP_BRIDGE_LOCK_RESERVE = 3;
inline constexpr uint32_t DOM_BRIDGE_MINT = 0x424d4e54;  // "BMNT"
inline constexpr uint32_t OP_INPUT_DELETE = 0;
inline constexpr uint32_t OP_OUTPUT_INSERT = 1;
inline constexpr uint32_t OP_COINBASE_INSERT = 2;
inline constexpr uint8_t  TX_VERSION_BRIDGE_REGISTER = 3;
inline constexpr uint32_t OP_BRIDGE_RELEASE = 4;
inline constexpr uint32_t OP_BRIDGE_REGISTER = 5;
inline constexpr int64_t  BRIDGE_MATURITY_HEADERS = 128;

inline constexpr int64_t MAX_PAYLOAD_BYTES = 33488896;
inline constexpr int64_t RELEASE_VBYTES = 152;

inline constexpr int64_t TARGET_PAYLOAD_BYTES = 16744448;
inline constexpr int64_t BASE_FEE_MAX_CHANGE_DENOM = 8;
inline constexpr int64_t BASE_FEE_MAX = 4294967295;
inline constexpr int64_t BASE_FEE_GENESIS = 2;
inline constexpr int64_t VSIZE_REF = 7527;
inline constexpr int64_t WIRE_SIG_LEN = 7192;
inline constexpr int64_t SEC_FEE_BPS_TERMINAL = 20;
inline constexpr int64_t SEC_FEE_BPS_BY_EPOCH[] = {4, 4, 4, 4, 4, 4, 4, 12, 16, 18, 19};
inline constexpr uint32_t DOM_HIST_LEAF = 0x484c4546;
inline constexpr uint32_t DOM_HIST_NODE = 0x484e4f44;
inline constexpr uint32_t DOM_HIST_BAG = 0x48424147;

inline constexpr int64_t REGISTRATION_FEE_UNITS = 210000;

inline constexpr uint32_t DOM_VK_COMMIT = 0x564b434d;
// Maximum total bridge operations per block (locks, registrations and releases).
inline constexpr int64_t MAX_BRIDGE_PROOFS = 32;
// Maximum independent Π_meta release batch proofs per block.
inline constexpr int64_t MAX_RELEASE_BATCHES = 4;
// Minimum v2 BRIDGE_LOCK amount.
inline constexpr int64_t MIN_LOCK_AMOUNT_UNITS = 21084;
inline constexpr uint32_t DOM_BURN_BATCH = 0x42424154;
// Release anchor window; 1 requires equality with the registry anchor.
inline constexpr int64_t ANCHOR_WINDOW = 1;

inline constexpr uint32_t ENV_RELEASE_TRACE_WIDTH = 936;
inline constexpr uint32_t ENV_RELEASE_NUM_PIS = 57;
inline constexpr uint32_t ENV_MIN_LOG_BLOWUP = 1;
inline constexpr uint32_t ENV_MIN_NUM_QUERIES = 216;
inline constexpr uint32_t ENV_MIN_POW_BITS = 16;

inline constexpr int64_t AGG_LAG = 6;
inline constexpr int64_t MAX_AGG_SIZE = 524288;
inline constexpr int64_t SEG_PER_SIG_EQUIV = 8;
inline constexpr int64_t TOP_SIG_CLASS = 512;
inline constexpr int64_t SIG_CLASSES[] = {128, 256, 512};


}  // namespace specie::consensus

#endif  // SPECIE_CONSENSUS_CONSTANTS_H
