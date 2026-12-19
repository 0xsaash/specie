// C binding for libspecie_fold.a; must match prover/fold/specie-fold/src/abi.rs exactly.
// Verify half: check an aggregate proof and bind its public inputs (genesis constants, tip header,
// cumulative work, height); check history receipts; screen batched bridge releases statelessly.
// Verify codes: 0 ok, 1 null or empty args, 2 VK decode, 3 aggregate decode, 4 proof rejected,
// 5 public-input mismatch; receipts add 7 claim_height out of range, 8 path shape, 9 wrong header.
// Produce half (node -prove): build the recursive fold circuit once into an opaque handle and reuse
// it per block. Produce codes: 0 ok, 2 malformed or null, 3 load_class not a SIG_CLASSES member,
// 4 prove failed, 6 out buffer too small (*out_len set to the size needed).
// fri_mode 0 is production FRI with the pinned VK; 1 is dev FRI, which has a different VK.
// Pointers are borrowed for the call only; nothing is retained.
#ifndef SPECIE_FOLD_H
#define SPECIE_FOLD_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// Verifies an aggregate under the fold VK and binds its inputs; 0 ok, 1-5 failure classes.
int32_t specie_verify_aggregate(const uint8_t* vk_bytes,
                                size_t vk_len,
                                const uint8_t* header,
                                uint64_t height,
                                const uint8_t* cum_work_be,
                                const uint8_t* genesis_root48,
                                const uint8_t* genesis_id32,
                                const uint8_t* agg_bytes,
                                size_t agg_len);

// Verifies the aggregate, then a membership receipt for `claim_height` against its frontier.
int32_t specie_verify_history_receipt(const uint8_t* vk_bytes,
                                      size_t vk_len,
                                      const uint8_t* tip_header,
                                      uint64_t height,
                                      const uint8_t* cum_work_be,
                                      const uint8_t* genesis_root48,
                                      const uint8_t* genesis_id32,
                                      const uint8_t* agg_bytes,
                                      size_t agg_len,
                                      uint64_t claim_height,
                                      const uint8_t* claim_header,
                                      const uint8_t* path_words,
                                      size_t path_len,
                                      uint8_t* out_id32);

// Stateless accept screen for one batch proof of 1..=32 releases; 0 accepts.
// network_id is the signing-domain network (1 mainnet, 2 testnet, 3 regtest).
int32_t specie_accept_batch_release_stateless(uint32_t network_id,
                                              uint64_t height,
                                              const uint8_t* releases_bytes,
                                              size_t releases_len,
                                              const uint8_t* proof_bytes,
                                              size_t proof_len,
                                              const uint8_t* vk_bytes,
                                              size_t vk_len,
                                              const uint8_t* param_words,
                                              const uint8_t* reg_vk_commit,
                                              const uint8_t* reg_burn_contract,
                                              const uint8_t* reg_anchor);

// Builds a cached fold prover at the mainnet ring depth (expensive); NULL on failure.
void* specie_fold_prover_new(uint32_t network_id, uint32_t fri_mode);
// As above with a per-network ring of 2^ring_depth slots; depth 0 returns NULL.
void* specie_fold_prover_new_with_ring_depth(uint32_t network_id, uint32_t fri_mode, uint32_t ring_depth);
// Frees a prover handle.
void specie_fold_prover_free(void* prover);

// After prove returns 6 the step is proved and the tip advanced; the aggregate is held.
// Take it here; do not reset or re-mine.
// Takes the aggregate held after a prove returned 6; 0 written, 1 none held, 2 null, 6 too small.
int32_t specie_fold_take_last_aggregate(void* prover, uint8_t* out, size_t* out_len);

// Sets the FRI mode of the stateless accept screen once (0 production, 1 dev), overriding the env.
// Returns 0 on success (newly set or already equal), or 1 if a conflicting mode was already frozen.
int32_t specie_fold_set_fri_mode(uint32_t fri_mode);
// A value-bearing node should assert this equals its pinned mode before serving: a
// production node on the dev common rejects every valid production release.
// Returns the FRI mode the accept screen uses: override, else env, else dev.
uint32_t specie_fold_active_fri_mode(void);
// Computes the active release verifier profile pin (32-byte SHA-256 of canonical batch-burn
// common data and 8 canonical u32 elements of D_release). Returns 0 ok, 1 null, 2 error.
int32_t specie_fold_release_profile_pin(uint8_t* out_common_sha256, uint32_t* out_d_release_u32);

// Proves one fold step; `prev_len == 0` is the base step producing agg(1).
int32_t specie_fold_prove(void* prover,
                          const uint8_t* prev_agg,
                          size_t prev_len,
                          const uint8_t* header,
                          const uint8_t* body,
                          size_t body_len,
                          uint64_t load_class,
                          const uint8_t* r_genesis48,
                          const uint8_t* genesis_id32,
                          uint8_t* out,
                          size_t* out_len);

#ifdef __cplusplus
}
#endif

#endif
