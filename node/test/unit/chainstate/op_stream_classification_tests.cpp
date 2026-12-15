// Copyright (c) 2026 The Specie developers
// Distributed under the MIT software license.
// Pins the op-type by consumer classification matrix through the public op-stream API.
// Several node-side consumers classify each execution or bridge op and must agree with the vendored
// authority (exec_root.hpp, bridge_release.hpp) and with each other. If they diverge, a block's state
// (effects batch) and proof (executionRoot, bridgeRoot) describe different blocks, which can admit an
// unbacked mint. The matrix records, per op type, whether it is an SMT effect, folds into the bridge
// digest, and is ramp-gated (height <= AGG_LAG); a ramp-height release is gated at the source.
// A new op type or per-op gate must be gated at the source (BuildBlockOps), so one op stream feeds
// both the effects batch and the digest.

#include <chainstate/block_transition.hpp>
#include <consensus/consensus_constants.h>
#include <consensus/exec_root.hpp>

#include <boost/test/unit_test.hpp>

#include <vector>

using specie::chainstate::TransitionOp;
using specie::chainstate::SerializeEffects;
using specie::chainstate::ComputeExecutionRoot;
using specie::chainstate::ComputeBridgeOpDigest;
using specie::tx::Word;

static_assert(specie::consensus::OP_INPUT_DELETE == 0 && specie::consensus::OP_OUTPUT_INSERT == 1 &&
                  specie::consensus::OP_COINBASE_INSERT == 2 && specie::consensus::OP_BRIDGE_LOCK_RESERVE == 3 &&
                  specie::consensus::OP_BRIDGE_RELEASE == 4 && specie::consensus::OP_BRIDGE_REGISTER == 5,
              "op-type set changed — re-audit every op-stream consumer and update this matrix + the classifications");

static_assert(specie_exec::OP_INPUT_DELETE == specie::consensus::OP_INPUT_DELETE &&
                  specie_exec::OP_OUTPUT_INSERT == specie::consensus::OP_OUTPUT_INSERT &&
                  specie_exec::OP_COINBASE_INSERT == specie::consensus::OP_COINBASE_INSERT &&
                  specie_exec::OP_BRIDGE_LOCK_RESERVE == specie::consensus::OP_BRIDGE_LOCK_RESERVE &&
                  specie_exec::OP_BRIDGE_RELEASE_INSERT == specie::consensus::OP_BRIDGE_RELEASE &&
                  specie_exec::OP_BRIDGE_REGISTER_INSERT == specie::consensus::OP_BRIDGE_REGISTER,
              "vendored specie_exec op-type codes diverged from the generated consensus authority — reconcile "
              "node/consensus/exec_root.hpp with conformance/consensus_constants.json before proceeding");

namespace {
TransitionOp Op(uint32_t t) {
  TransitionOp o;
  o.op_type = t;
  o.commitment = Word{};
  o.tx_index = 0;
  return o;
}
bool IsSmtEffect(uint32_t t) {
  std::vector<uint8_t> out;
  SerializeEffects({Op(t)}, out);
  return out.size() >= 4 && (out[0] | out[1] | out[2] | out[3]) != 0;
}
bool IsBridgeOp(uint32_t t) {
  const Word with = ComputeBridgeOpDigest({Op(t)}, nullptr);
  const Word none = ComputeBridgeOpDigest({}, nullptr);
  return with != none;
}
}

BOOST_AUTO_TEST_SUITE(op_stream_classification)

BOOST_AUTO_TEST_CASE(smt_effect_membership_matches_the_matrix) {
  BOOST_CHECK(IsSmtEffect(specie::consensus::OP_INPUT_DELETE));
  BOOST_CHECK(IsSmtEffect(specie::consensus::OP_OUTPUT_INSERT));
  BOOST_CHECK(IsSmtEffect(specie::consensus::OP_COINBASE_INSERT));
  BOOST_CHECK_MESSAGE(
      IsSmtEffect(specie::consensus::OP_BRIDGE_RELEASE),
      "the released coin IS an SMT insert — dropping it from the effects batch while the digest folds it is ");
  BOOST_CHECK_MESSAGE(!IsSmtEffect(specie::consensus::OP_BRIDGE_LOCK_RESERVE),
                      "lock-reserve is registry-only, not an SMT effect");
  BOOST_CHECK_MESSAGE(!IsSmtEffect(specie::consensus::OP_BRIDGE_REGISTER),
                      "register is registry-only, not an SMT effect");
}

BOOST_AUTO_TEST_CASE(bridge_digest_membership_matches_the_matrix) {
  BOOST_CHECK(IsBridgeOp(specie::consensus::OP_BRIDGE_LOCK_RESERVE));
  BOOST_CHECK(IsBridgeOp(specie::consensus::OP_BRIDGE_RELEASE));
  BOOST_CHECK(IsBridgeOp(specie::consensus::OP_BRIDGE_REGISTER));
  BOOST_CHECK(!IsBridgeOp(specie::consensus::OP_INPUT_DELETE));
  BOOST_CHECK(!IsBridgeOp(specie::consensus::OP_OUTPUT_INSERT));
  BOOST_CHECK(!IsBridgeOp(specie::consensus::OP_COINBASE_INSERT));
}

BOOST_AUTO_TEST_CASE(a_ramp_release_folds_nothing_into_execution_root) {
  const auto ramp = static_cast<uint64_t>(specie::consensus::AGG_LAG);
  const auto post = static_cast<uint64_t>(specie::consensus::AGG_LAG) + 1;
  const std::vector<TransitionOp> with_release{Op(specie::consensus::OP_BRIDGE_RELEASE)};
  const std::vector<TransitionOp> empty{};
  BOOST_CHECK_MESSAGE(
      ComputeExecutionRoot(with_release, ramp) == ComputeExecutionRoot(empty, ramp),
      "at ramp height a release folds nothing — else the digest and the (source-gated) effects diverge");
  BOOST_CHECK_MESSAGE(
      ComputeExecutionRoot(with_release, post) != ComputeExecutionRoot(empty, post),
      "post-ramp the SAME release DOES fold — proving the ramp skip is the height gate, not a dropped op");
}

BOOST_AUTO_TEST_SUITE_END()
