// Differential check of the C++ executionRoot against the conformance known-answer vectors.
// The root is a boundary-aware fold of per-operation digests (not a Merkle tree). The vectors come
// from the Rust prover's exec_root and its conformance test.
// Covers op leaves for coinbase, input, output and bridge lock/release/register, placement and
// tx_index sensitivity, interleaved versus trailing bridge locks, empty blocks, and the release
// exclusion at heights up to AGG_LAG.
#include <cstdio>
#include <string>
#include <vector>
#include "exec_root.hpp"
using namespace specie_exec;

static std::string hex(const W12& w) {
  char b[97];
  for (int i = 0; i < 12; i++)
    snprintf(b + i * 8, 9, "%08x", w[i]);
  return std::string(b, 96);
}
static W12 unhex(const std::string& s) {
  W12 w{};
  for (int i = 0; i < 12; i++)
    w[i] = (uint32_t)strtoul(s.substr(i * 8, 8).c_str(), nullptr, 16);
  return w;
}

int main() {
  int pass = 0, fail = 0;
  auto chk = [&](const char* n, bool ok) {
    if (ok) {
      pass++;
      printf("  OK   %s\n", n);
    } else {
      fail++;
      printf("  FAIL %s\n", n);
    }
  };

  std::vector<ExecOp> ops = {
      {OP_COINBASE_INSERT,
       0,
       50000002,
       unhex("1f3779b01f3779b11f3779b21f3779b31f3779b41f3779b51f3779b61f3779b71f3779b81f3779b91f3779ba1f3779bb"),
       {},
       7},
      {OP_INPUT_DELETE,
       1,
       1000,
       unhex("3c6ef3623c6ef3633c6ef3643c6ef3653c6ef3663c6ef3673c6ef3683c6ef3693c6ef36a3c6ef36b3c6ef36c3c6ef36d"),
       {},
       3},
      {OP_OUTPUT_INSERT,
       1,
       998,
       unhex("5ba66d125ba66d135ba66d145ba66d155ba66d165ba66d175ba66d185ba66d195ba66d1a5ba66d1b5ba66d1c5ba66d1d"),
       {},
       9},
  };
  const char* leaves[] = {
      "0ffb99432a7382b36705c9fe2ed7bd8a6e4ca9c06c16fb823967bcc454a8239b6ce91dfc31520ea105b8ca4a3db1d23e",
      "3ef7c30b0855c5450302302042f8b1901100ca5e11e0f4803d12bdfd408d0f17224ee9751cac40a05096838314a9baa6",
      "435da58967fa075d68fcc98f6c553cd76eb4466c1226c8717da56d971afa4ef37c25a8543035422c7829d0097ec77b98",
  };
  for (size_t i = 0; i < ops.size(); i++) {
    char n[40];
    snprintf(n, sizeof n, "op leaf[%zu] vs KAT", i);
    chk(n, hex(op_leaf(ops[i])) == leaves[i]);
  }
  chk("executionRoot (MD-fold) vs KAT",
      hex(execution_digest_postramp(ops)) ==
          "7eb8fea868fe62481e29ece442b51bc27b7e474771eb02dc56401a3b39f919f6185f14e80a9117da516aee4350ac80d2");
  {
    std::vector<ExecOp> alt = ops;
    for (auto& o : alt)
      o.index += 1;
    chk("executionRoot at the alternate placement vs KAT",
        hex(execution_digest_postramp(alt)) ==
            "6a758c6616adaa862001081e4c62935c264626cf3da76f9d03c8904d0a6d344e5edab7232ad4512b69eaa9c0107fc21b");
    chk("placement changes the executionRoot (KAT not vacuous)",
        hex(execution_digest_postramp(alt)) != hex(execution_digest_postramp(ops)));
  }
  chk("empty executionRoot == ZERO12",
      hex(execution_digest_postramp({})) ==
          "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");

  W12 bb_lockw =
      unhex("0000525c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
  W12 bb_mint =
      unhex("0dc5c6981d34198662b11cbc1e5e116b30aff6b8237039384f3948105752acc86f14e94474ec9f270190832957c339d4");
  W12 bb_chain =
      unhex("1f3779b01f3779b11f3779b21f3779b31f3779b41f3779b51f3779b61f3779b71f3779b81f3779b91f3779ba1f3779bb");
  W12 bb_dest =
      unhex("2e2ac0ea2e2ac0eb2e2ac0ec2e2ac0ed2e2ac0ee2e2ac0ef2e2ac0f02e2ac0f12e2ac0f22e2ac0f32e2ac0f42e2ac0f5");
  W12 bb_nonce =
      unhex("4d623a9a4d623a9b4d623a9c4d623a9d4d623a9e4d623a9f4d623aa04d623aa14d623aa24d623aa34d623aa44d623aa5");
  {
    W12 m;
    specie_core::mint_commitment_12(bb_chain.data(), 7, bb_dest.data(), bb_nonce.data(), m.data());
    chk("mint_commitment(chain,7,dest,nonce) vs KAT", hex(m) == hex(bb_mint));
  }
  chk("op-type-3 pair = h2(lock_word,mint) vs KAT",
      hex(h2(bb_lockw, bb_mint)) ==
          "2c16303e5d911e69161ecf063d2500ff28b1987e00bbcd307803f4a96a60eae21d3b868078f0128d10987cc36f44fa99");
  ExecOp bb{OP_BRIDGE_LOCK_RESERVE, 1, 21084, bb_lockw, bb_mint};
  chk("op-type-3 leaf vs KAT",
      hex(op_leaf(bb)) ==
          "593ab56f435e8d8e4b6bf27d04a87ba667926b880408666b419741116ba67a006524e05f5f9da9213ed7a1046d78eee8");
  {
    ExecOp bb_ix = bb;
    bb_ix.index = 99;
    chk("op-type-3 leaf ignores a stray index (zero slot limbs)", hex(op_leaf(bb_ix)) == hex(op_leaf(bb)));
  }

  W12 rel_coin =
      unhex("5c5581d45c5581d55c5581d65c5581d75c5581d85c5581d95c5581da5c5581db5c5581dc5c5581dd5c5581de5c5581df");
  W12 rel_nf =
      unhex("7b8cfb847b8cfb857b8cfb867b8cfb877b8cfb887b8cfb897b8cfb8a7b8cfb8b7b8cfb8c7b8cfb8d7b8cfb8e7b8cfb8f");
  chk("op-type-4 pair = h2(C,nf) vs KAT",
      hex(h2(rel_coin, rel_nf)) ==
          "5a8b859870acb0e53de8e62b2ff8e7fd1ab8a3ed567f1d9e220377c03c81782a0426a12867679a5b618af1c92d6a8dfe");
  ExecOp rel{OP_BRIDGE_RELEASE_INSERT, 1, 21249, rel_coin, rel_nf, 11};
  chk("op-type-4 leaf (gross=21249) vs KAT",
      hex(op_leaf(rel)) ==
          "3886d76e69d917842961f55a2c41a0a15a898d0760f3c598427eae5f2b64fa325d2cb8494333eef722b7d3c85c34e313");
  {
    ExecOp rel_b = rel;
    rel_b.amount = 21250;
    chk("op-type-4 leaf rounding pair (gross=21250) vs KAT",
        hex(op_leaf(rel_b)) ==
            "526329a84e1c9e4844286d5759c68151655cf77b2d81812424657103240bc5e44d2c5196230179fe56a5e3b35dc6be27");
    chk("op-type-4 rounding pair (21249 vs 21250) produces distinct leaves", hex(op_leaf(rel_b)) != hex(op_leaf(rel)));
  }
  {
    ExecOp rel0 = rel;
    rel0.index = 0;
    chk("op-type-4 leaf binds the release slot (index 0 differs)", hex(op_leaf(rel0)) != hex(op_leaf(rel)));
  }

  W12 reg_chain =
      unhex("5c222b7012c765aa01ed484a1b6986c4780269e76adea1a26963ebe94559a9d63fc43f897831bd3d5b92242652c323e8");
  chk("op-type-5 pair = h2(chain_id,chain_id) vs KAT",
      hex(h2(reg_chain, reg_chain)) ==
          "2c17e1cb7e1ccd1325577d0827f81d03063f5e0f54c98254167c6e1b17f45c510a77557260fbef12788185367bf7bd80");
  ExecOp reg{OP_BRIDGE_REGISTER_INSERT, 1, 0, reg_chain, reg_chain};
  chk("op-type-5 leaf vs KAT",
      hex(op_leaf(reg)) ==
          "77b7c7876cd2427206d3bf8e12bb8685751079fc159515772732a6d310ac31b77415aabc3cc6c2fb69a880d164959b18");
  {
    ExecOp reg_ix = reg;
    reg_ix.index = 99;
    chk("op-type-5 leaf ignores a stray index (zero slot limbs)", hex(op_leaf(reg_ix)) == hex(op_leaf(reg)));
  }
  {
    ExecOp reg_tx2 = reg;
    reg_tx2.tx_index = 2;
    chk("op-type-5 leaf binds tx_index (same payload, same slot, tx 1 vs 2)",
        hex(op_leaf(reg_tx2)) != hex(op_leaf(reg)));
  }
  {
    ExecOp reg_as_lock = reg;
    reg_as_lock.op_type = OP_BRIDGE_LOCK_RESERVE;
    chk("op-type-5 leaf binds op_type (same payload and tx_index, op 5 vs 3)",
        hex(op_leaf(reg_as_lock)) != hex(op_leaf(reg)));
  }

  W12 md1 = unhex("0b8042bd0b8042be0b8042bf0b8042c00b8042c10b8042c20b8042c30b8042c40b8042c50b8042c60b8042c70b8042c8");
  W12 mo1 = unhex("28b7bc6f28b7bc7028b7bc7128b7bc7228b7bc7328b7bc7428b7bc7528b7bc7628b7bc7728b7bc7828b7bc7928b7bc7a");
  W12 md2 = unhex("47ef361f47ef362047ef362147ef362247ef362347ef362447ef362547ef362647ef362747ef362847ef362947ef362a");
  W12 mo2 = unhex("6526afd16526afd26526afd36526afd46526afd56526afd66526afd76526afd86526afd96526afda6526afdb6526afdc");
  ExecOp m_del1{OP_INPUT_DELETE, 1, 0, md1, {}, 4}, m_out1{OP_OUTPUT_INSERT, 1, 0, mo1, {}, 12};
  ExecOp m_del2{OP_INPUT_DELETE, 2, 0, md2, {}, 5}, m_out2{OP_OUTPUT_INSERT, 2, 0, mo2, {}, 13};
  ExecOp m_lock1{OP_BRIDGE_LOCK_RESERVE, 1, 21084, bb_lockw, bb_mint};
  ExecOp m_lockN{OP_BRIDGE_LOCK_RESERVE, 2, 21084, bb_lockw, bb_mint};
  std::vector<ExecOp> interleaved = {m_del1, m_out1, m_lock1, m_del2, m_out2};
  std::vector<ExecOp> trailing = {m_del1, m_out1, m_del2, m_out2, m_lockN};
  std::string mtx_root =
      "6da075e425bc5be7685be7a675aa23335d882f9d290c9d080a6206fa1433a3432bd829121eac2cf1389fca792a7bafd6";
  std::string mtx_wrong =
      "2ff713dd4956b751797776673ef6cb9c44404d6c128c4265281ac603194f0ad43749074538a2f31b1cab47bc3c9d6cd0";
  chk("multitx INTERLEAVED executionRoot vs KAT", hex(execution_digest_postramp(interleaved)) == mtx_root);
  chk("multitx TRAILING root == wrong_trailing_root (negative control)",
      hex(execution_digest_postramp(trailing)) == mtx_wrong);
  chk("multitx interleaved != trailing (KAT not vacuous)", mtx_root != mtx_wrong);

  W12 ram_co =
      unhex("56e27d5956e27d5a56e27d5b56e27d5c56e27d5d56e27d5e56e27d5f56e27d6056e27d6156e27d6256e27d6356e27d64");
  std::vector<ExecOp> ramp = {ExecOp{OP_OUTPUT_INSERT, 1, 0, ram_co, {}, 6},
                              ExecOp{OP_BRIDGE_RELEASE_INSERT, 1, 21249, rel_coin, rel_nf, 11}};
  std::string ramp_in =
      "171cf09170ed3cdf60909ff55f60ecc10303728f5263a77b192a1a8a0794544c4891f16f6a7e992d15e69b3f23f8c412";
  std::string ramp_out =
      "4a1f74e66feab9d55d0bce3b7bebf9650d9c848323ff5bb04d3ca5aa5bd3cf200a5322df4a4e59e3705ecba45d3ebb78";
  chk("ramp included (height > AGG_LAG folds op-4) vs KAT", hex(execution_digest(ramp, AGG_LAG + 1)) == ramp_in);
  chk("ramp excluded (height <= AGG_LAG drops op-4) vs KAT", hex(execution_digest(ramp, AGG_LAG)) == ramp_out);
  chk("ramp included != excluded (KAT not vacuous)", ramp_in != ramp_out);

  printf("==== C++ executionRoot vs conformance KAT: %d passed, %d failed ====\n", pass, fail);
  return fail == 0 ? 0 : 1;
}
