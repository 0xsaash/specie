//! Differential test suite cross-checking every Verus-verified model in `formal/verus/`
//! directly against the unmodified production crates (`specie-prover`, `specie-fold`,
//! `specie-relayer`) across boundary cases and deterministic PRNG fuzzing.

use std::collections::{BTreeMap, BTreeSet};

use p3_field::{AbstractField, PrimeField32};

use specie_fold::canonicity::{HIST_OFF_CLASSED, NET_LIMBS, NET_OFF_CLASSED};
use specie_fold::encoding::{AGG_HEADER_LEN, AGG_MAGIC, AGG_VERSION, MAX_AGG_SIZE};
use specie_fold::network_pins::{
    genesis_network_table_is_well_formed_in, network_of_genesis, REGTEST_GENESIS_ID_HEX,
    TESTNET_GENESIS_ID_HEX,
};
use specie_fold::screen::ReleaseScreenVerdict;

use specie_prover::bridge_release::{apply_releases_12, Release12, ReleaseError};
use specie_prover::difficulty::{asert_target, U256, U512};
use specie_prover::digest_w24::message_digits;
use specie_prover::hash::A_MAX;
use specie_prover::header::{
    meets_target, nbits_from_target, target_from_nbits, Header, DOM_POW, HEADER_LEN, POW_LIMBS,
    POW_WORDS, PW_OFF_BASEFEE, PW_OFF_BRIDGEROOT, PW_OFF_EXECROOT, PW_OFF_HASHPREV, PW_OFF_NBITS,
    PW_OFF_NVERSION, PW_OFF_RINGROOT, PW_OFF_RULESVERSION, PW_OFF_STATEROOT, ROOT_LEN,
    RULES_VERSION,
};
use specie_prover::history_w24::{
    Frontier, HistError, HIST_MAX_COUNT, HIST_MAX_HEIGHT, HIST_PEAKS,
};
use specie_prover::indexed_tree_w24::{Allocator, Event, Reject, CAPACITY};
use specie_prover::nullifier_w24::{is_infinity_12, word_lt_12, word_of, Nullifier};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::Registry;
use specie_prover::ring_w24::{CoinbaseRing, RING_DEPTH, RING_SLOTS};
use specie_prover::signing_domain::{fork_id_at_in, Network};
use specie_prover::state_machine::{
    block_capacity_class, block_capacity_load, block_capacity_segs, block_segment_count,
    check_release_amount, coinbase_outputs_valid, emission, realized_fee, release_fee,
    release_fee_bps, sec_fee, sec_fee_bps, vsize, AGG_LAG, EMISSION_INITIAL, FLOOR, F_FEE,
    HALVING_INTERVAL, MAXCB, MAX_RELEASE_AMOUNT, MIN_LOCK_AMOUNT, VSIZE_REF,
};
use specie_prover::tx_wire::{
    deserialize, word_from_bytes_checked_12, word_to_bytes_12, LockFields, RegParams, TxError,
    WireInput, WireOutput, WireTx, P, WORD_BYTES,
};
use specie_prover::wots_w24::{self, CHAINS, KP as WKP};
use specie_prover::wallet_kdf::{
    decode_address, derive_address_seed, encode_address, HRP_MAINNET, HRP_REGTEST, HRP_TESTNET,
};
use specie_prover::xmss_sig::{self, XmssSignature, XMSS_SIG_BYTES};
use specie_prover::xmss_w24::{H as XMSS_H, KP as XKP};

use specie_relayer::backend::BurnRecord;
use specie_relayer::journal::{CachedBatch, RelayerJournal};
use specie_relayer::wire::{
    compute_batch_id, encode_unplaced, hex_to_word, word_to_hex, UnplacedReleaseItem,
    MAX_BRIDGE_PROOFS, MAX_RELEASE_BATCH_WIRE_BYTES, MAX_RELEASE_PROOF_BYTES,
    MAX_RELEASE_VK_BYTES,
};

struct SplitMix64(u64);
impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }
    fn next_word12(&mut self) -> Word12 {
        core::array::from_fn(|_| F::from_canonical_u32(self.next_u32() % P))
    }
    fn next_bytes32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for chunk in out.chunks_exact_mut(8) {
            chunk.copy_from_slice(&self.next_u64().to_le_bytes());
        }
        out
    }
}

// =========================================================================
// 1. relayer_wire: RELBATCH wire framing & Word12 canonicality
// =========================================================================
#[test]
fn diff_01_relayer_wire() {
    let mut rng = SplitMix64(0x1001);
    let pws: [Word12; 5] = core::array::from_fn(|_| rng.next_word12());

    // Empty and > MAX_BRIDGE_PROOFS rejected.
    assert!(encode_unplaced(&[], &[1], &[1], &pws).is_err());
    let over: Vec<UnplacedReleaseItem> = (0..=MAX_BRIDGE_PROOFS)
        .map(|i| UnplacedReleaseItem {
            chain_id: word_of(1),
            gross: 25_000 + i as u64,
            dest: word_of(10 + i as u32),
            nf: word_of(100 + i as u32),
        })
        .collect();
    assert!(encode_unplaced(&over, &[1], &[1], &pws).is_err());

    // 1..=32 items match exact Verus total formula and produce distinct batch_ids.
    let mut seen_ids = BTreeSet::new();
    for n in [1usize, 2, 7, 16, MAX_BRIDGE_PROOFS] {
        let items: Vec<UnplacedReleaseItem> = (0..n)
            .map(|_| UnplacedReleaseItem {
                chain_id: rng.next_word12(),
                gross: rng.next_u64() % MAX_RELEASE_AMOUNT,
                dest: rng.next_word12(),
                nf: rng.next_word12(),
            })
            .collect();
        let proof = vec![0xAAu8; n * 3 + 1];
        let vk = vec![0x55u8; n + 5];
        let raw = encode_unplaced(&items, &proof, &vk, &pws).expect("valid batch");
        let expected_total = 4 + n * 152 + 4 + proof.len() + 4 + vk.len() + 5 * WORD_BYTES;
        assert_eq!(raw.len(), expected_total);
        assert!(seen_ids.insert(compute_batch_id(&raw)));
    }

    // Empty proof/vk, per-field caps, and exact wire-size ceiling.
    let one = vec![UnplacedReleaseItem {
        chain_id: word_of(1),
        gross: 30_000,
        dest: word_of(2),
        nf: word_of(3),
    }];
    assert!(encode_unplaced(&one, &[], &[1], &pws).is_err());
    assert!(encode_unplaced(&one, &[1], &[], &pws).is_err());
    let max_proof = vec![0u8; MAX_RELEASE_PROOF_BYTES];
    assert!(encode_unplaced(&one, &max_proof, &[1], &pws).is_ok());
    let over_proof = vec![0u8; MAX_RELEASE_PROOF_BYTES + 1];
    assert!(encode_unplaced(&one, &over_proof, &[1], &pws).is_err());
    let max_vk = vec![0u8; MAX_RELEASE_VK_BYTES];
    assert!(encode_unplaced(&one, &[1], &max_vk, &pws).is_ok());
    let over_vk = vec![0u8; MAX_RELEASE_VK_BYTES + 1];
    assert!(encode_unplaced(&one, &[1], &over_vk, &pws).is_err());
    let full = vec![one[0].clone(); MAX_BRIDGE_PROOFS];
    let max_batch = encode_unplaced(&full, &max_proof, &max_vk, &pws).expect("max batch encodes");
    assert_eq!(max_batch.len(), MAX_RELEASE_BATCH_WIRE_BYTES);

    // Word12 canonicality round-trip & limb == P rejection.
    for _ in 0..100 {
        let w = rng.next_word12();
        let h = word_to_hex(&w);
        assert_eq!(h.len(), 96);
        assert_eq!(hex_to_word(&h).unwrap(), w);
    }
    let mut bad = [0u8; WORD_BYTES];
    bad[44..48].copy_from_slice(&P.to_le_bytes());
    assert!(word_from_bytes_checked_12(&bad).is_none());
    assert!(hex_to_word(&hex::encode(bad)).is_err());
}

// =========================================================================
// 2. fold_abi: SAGG constants, PI offsets, C-ABI fail-closed null/size checks
// =========================================================================
#[test]
fn diff_02_fold_abi() {
    assert_eq!(AGG_MAGIC, *b"SAGG");
    assert_eq!(AGG_VERSION, 1);
    assert_eq!(MAX_AGG_SIZE, 524_288);
    assert_eq!(AGG_HEADER_LEN, 5);
    assert_eq!(NET_OFF_CLASSED, 149);
    assert_eq!(NET_LIMBS, 2);
    assert_eq!(HIST_OFF_CLASSED, 151);
    assert_eq!(HIST_PEAKS, 24);
    assert_eq!(HIST_OFF_CLASSED + 12 + 12 * HIST_PEAKS, 451);

    // Exercise C-ABI aggregate verifier fail-closed behavior on null/empty inputs (returns 1).
    let rc = unsafe {
        specie_fold::abi::specie_verify_aggregate(
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            std::ptr::null(),
            std::ptr::null(),
            std::ptr::null(),
            0,
        )
    };
    assert_eq!(rc, 1, "null/empty C-ABI inputs must fail closed with code 1");
}

// =========================================================================
// 3. tx_wire: v1/v2/v3 canonical codec, trailing bytes, caps, non-canonical limbs
// =========================================================================
#[test]
fn diff_03_tx_wire() {
    let mut rng = SplitMix64(0x3003);

    // 1. Round-trip v1, v2 (BRIDGE_LOCK), v3 (BRIDGE_REGISTER).
    for version in [1u8, 2, 3] {
        for _ in 0..25 {
            let n_in = (rng.next_u32() as usize) % 4;
            let n_out = if version == 1 {
                1 + (rng.next_u32() as usize) % 4
            } else {
                1
            };
            let inputs: Vec<WireInput> = (0..n_in)
                .map(|_| WireInput {
                    amount: (rng.next_u64() % A_MAX),
                    owner: rng.next_word12(),
                    salt: rng.next_word12(),
                    idx: (rng.next_u32() as u64 % CAPACITY) as u32,
                    sig: vec![0x42u8; (rng.next_u32() as usize) % 32],
                })
                .collect();
            let outputs: Vec<WireOutput> = (0..n_out)
                .map(|_| WireOutput {
                    amount: (rng.next_u64() % A_MAX),
                    owner: rng.next_word12(),
                    salt: rng.next_word12(),
                    idx: (rng.next_u32() as u64 % CAPACITY) as u32,
                })
                .collect();
            let fee_max = rng.next_u64() % A_MAX;
            let expiry = rng.next_u64() % A_MAX;
            let tx = match version {
                1 => WireTx::v1(fee_max, expiry, inputs, outputs),
                2 => WireTx::bridge_lock(
                    fee_max,
                    expiry,
                    inputs,
                    outputs,
                    LockFields {
                        chain_id: rng.next_word12(),
                        a_lock: rng.next_u64() % A_MAX,
                        mint_selector: rng.next_u32() % P,
                        dest: rng.next_word12(),
                        nonce: rng.next_word12(),
                    },
                ),
                _ => WireTx::bridge_register(
                    fee_max,
                    expiry,
                    inputs,
                    outputs,
                    RegParams {
                        burn_contract: rng.next_word12(),
                        anchor_genesis: rng.next_word12(),
                        recovery_rule: rng.next_word12(),
                        release_vk_commit: rng.next_word12(),
                        envelope_version: rng.next_u32() % P,
                        staleness_window: rng.next_u32() % P,
                    },
                ),
            };
            let bytes = tx.try_serialize().expect("valid tx serializes");
            assert_eq!(deserialize(&bytes).unwrap(), tx);

            // Trailing byte rejected.
            let mut trailing = bytes.clone();
            trailing.push(0);
            assert_eq!(deserialize(&trailing), Err(TxError::Trailing));

            // Truncated rejected.
            assert_eq!(deserialize(&bytes[..bytes.len() - 1]), Err(TxError::Short));
        }
    }

    // 2. Bad versions, non-canonical mint_selector, out-of-range idx, v2/v3 output count != 1.
    let valid_v1 = WireTx::v1(10, 100, vec![], vec![]).serialize();
    let mut bad_ver = valid_v1.clone();
    bad_ver[0] = 4;
    assert_eq!(deserialize(&bad_ver), Err(TxError::BadVersion));
    bad_ver[0] = 0;
    assert_eq!(deserialize(&bad_ver), Err(TxError::BadVersion));

    let mut bad_idx = WireTx::v1(
        10,
        100,
        vec![],
        vec![WireOutput {
            amount: 100,
            owner: ZERO12,
            salt: ZERO12,
            idx: CAPACITY as u32,
        }],
    )
    .serialize();
    assert_eq!(deserialize(&bad_idx), Err(TxError::IndexOutOfRange));
    bad_idx[0] = 2;
    assert!(deserialize(&bad_idx).is_err());

    let mut bad_v2 = WireTx::bridge_lock(
        10,
        100,
        vec![],
        vec![WireOutput { amount: 100, owner: ZERO12, salt: ZERO12, idx: 0 }],
        LockFields {
            chain_id: ZERO12,
            a_lock: 25_000,
            mint_selector: P,
            dest: ZERO12,
            nonce: ZERO12,
        },
    )
    .serialize();
    assert_eq!(deserialize(&bad_v2), Err(TxError::NonCanonicalWord));
    bad_v2[2] = 2; // n_out = 2 on v2
    assert_eq!(deserialize(&bad_v2), Err(TxError::BridgeLockInvalidOutputs));

    let oversized_sig = WireTx::v1(
        10,
        100,
        vec![WireInput {
            amount: 100,
            owner: ZERO12,
            salt: ZERO12,
            idx: 0,
            sig: vec![0x07; specie_prover::state_machine::WIRE_SIG_LEN as usize + 1],
        }],
        vec![WireOutput { amount: 90, owner: ZERO12, salt: ZERO12, idx: 1 }],
    )
    .serialize();
    assert_eq!(deserialize(&oversized_sig), Err(TxError::TooLong));
}

// =========================================================================
// 4. fold_screen: exhaustive 256-code verdict bijection + check_release_amount
// =========================================================================
#[test]
fn diff_04_fold_screen() {
    for x in 0u8..=255 {
        match ReleaseScreenVerdict::from_code(x) {
            Some(v) => {
                assert!(x <= 9);
                assert_eq!(v.code(), x);
                assert_eq!(x == 0, v == ReleaseScreenVerdict::Foldable);
            }
            None => assert!(x > 9),
        }
    }

    for epoch in 0u64..=15 {
        let h = epoch * HALVING_INTERVAL;
        assert!(check_release_amount(h, MIN_LOCK_AMOUNT).is_ok());
        assert!(check_release_amount(h, MAX_RELEASE_AMOUNT).is_ok());
        assert!(check_release_amount(h, MAX_RELEASE_AMOUNT + 1).is_err());
        assert!(check_release_amount(h, u32::MAX as u64 + 1).is_err());
        if epoch >= 11 {
            assert!(check_release_amount(h, MIN_LOCK_AMOUNT - 1).is_err());
        }
    }
}

// =========================================================================
// 5. history_mmr: 24-peak Frontier occupancy, covering_peak, proof verify
// =========================================================================
#[test]
fn diff_05_history_mmr() {
    let c = Consts24::frozen();
    let mut f = Frontier::empty();
    let mut leaves = Vec::new();
    let mut rng = SplitMix64(0x5005);

    for step in 0u64..128 {
        let leaf = rng.next_word12();
        leaves.push(leaf);
        f.append(&c, &leaf).expect("append within HIST_MAX_HEIGHT");
        assert_eq!(f.count, step + 1);

        // Occupancy invariant: slot i is ZERO12 iff bit i of count is 0.
        for i in 0..HIST_PEAKS {
            let bit = ((f.count >> i) & 1) == 1;
            assert_eq!(f.occupied(i), bit);
            if !bit {
                assert_eq!(f.peaks[i], ZERO12);
            }
        }

        // covering_peak covers every height 0..count with disjoint aligned intervals.
        for h in 0..f.count {
            let (k, start) = f.covering_peak(h).expect("height in frontier");
            assert!(f.occupied(k));
            let size = 1u64 << k;
            assert!(start <= h && h < start + size);
            assert_eq!(start % size, 0);
        }
        assert_eq!(f.covering_peak(f.count), Err(HistError::HeightNotInFrontier));
    }

    // Out-of-range guards matching Verus model.
    assert_eq!(
        Frontier::from_authenticated([ZERO12; HIST_PEAKS], HIST_MAX_COUNT + 1),
        Err(HistError::OutOfRange)
    );
    let mut full = Frontier::from_authenticated([ZERO12; HIST_PEAKS], HIST_MAX_COUNT).unwrap();
    assert_eq!(full.append(&c, &word_of(1)), Err(HistError::OutOfRange));
    assert_eq!(HIST_MAX_HEIGHT, HIST_MAX_COUNT - 1);
}

// =========================================================================
// 6. state_machine_econ: 26-era 21M supply, fees, coinbase, vsize, classes
// =========================================================================
#[test]
fn diff_06_state_machine_econ() {
    let mut total: u128 = 0;
    for era in 0u64..30 {
        let e = emission(era * HALVING_INTERVAL);
        assert_eq!(e == 0, era >= 26);
        assert!(e <= EMISSION_INITIAL);
        total += (HALVING_INTERVAL as u128) * (e as u128);
    }
    assert_eq!(total, 20_999_997_480_000u128);
    assert!(total <= 21_000_000_000_000u128);

    // Fee monotonicity & calibration.
    let mut prev_bps = 0u64;
    for era in 0u64..15 {
        let h = era * HALVING_INTERVAL;
        let bps = sec_fee_bps(h);
        assert!(bps >= prev_bps && (4..=20).contains(&bps));
        assert_eq!(release_fee_bps(h), 2 * bps);
        assert_eq!(sec_fee(h, 100_000), 100_000 * bps / 10_000);
        assert!(release_fee(h, 0) == F_FEE);
        prev_bps = bps;
    }

    // Coinbase outputs validation vs Verus model spec.
    assert!(!coinbase_outputs_valid(&[], 0));
    assert!(coinbase_outputs_valid(&[50_000_000], 50_000_000));
    assert!(coinbase_outputs_valid(&[A_MAX, A_MAX], 2 * A_MAX));
    assert!(!coinbase_outputs_valid(&[A_MAX + 1], A_MAX + 1));
    assert!(!coinbase_outputs_valid(&[1, 1, 1], 3));
    assert_eq!(MAXCB, 2);

    // vsize & realized_fee calibration.
    assert_eq!(vsize(1, 1, 2), VSIZE_REF);
    for b in [F_FEE, 100, 21_000, A_MAX] {
        assert_eq!(realized_fee(b, VSIZE_REF), b);
    }

    // Capacity load & classes.
    assert_eq!(block_segment_count(1, 2, 3, 4, 5, 6), 21);
    assert_eq!(block_capacity_segs(1, 2, 3, 4, 5, 7, 6), 28);
    assert_eq!(block_capacity_load(1, 2, 3, 4, 5, 7, 6), 4);
    for load in 0u64..=600 {
        let expected = if load <= 128 {
            Some(128)
        } else if load <= 256 {
            Some(256)
        } else if load <= 512 {
            Some(512)
        } else {
            None
        };
        assert_eq!(block_capacity_class(load), expected);
    }
}

// =========================================================================
// 7. header_pow: 292B bijection, pow_words offsets/canonicality, nBits, meets_target
// =========================================================================
#[test]
fn diff_07_header_pow() {
    let mut rng = SplitMix64(0x7007);
    assert_eq!(HEADER_LEN, 292);
    assert_eq!(POW_LIMBS, 99);
    assert_eq!(POW_WORDS, 9);

    for _ in 0..100 {
        let h = Header {
            n_version: rng.next_u32(),
            hash_prev: rng.next_bytes32(),
            payload_root: rng.next_bytes32(),
            n_time: rng.next_u32(),
            n_bits: rng.next_u32(),
            n_nonce: rng.next_u32(),
            state_root: word_to_bytes_12(&rng.next_word12()),
            rules_version: RULES_VERSION,
            extra_nonce: rng.next_u64(),
            ring_root: word_to_bytes_12(&rng.next_word12()),
            execution_root: word_to_bytes_12(&rng.next_word12()),
            bridge_root: word_to_bytes_12(&rng.next_word12()),
            base_fee: rng.next_u64(),
        };
        let raw = h.serialize();
        assert_eq!(raw.len(), HEADER_LEN);
        assert_eq!(Header::deserialize(&raw), h);

        let w = h.pow_words().expect("canonical roots yield pow_words");
        let limb = |i: usize| w[i / 12][i % 12].as_canonical_u32();
        assert_eq!(limb(0), DOM_POW);
        assert_eq!(limb(PW_OFF_NVERSION), h.n_version & 0xFFFF);
        assert_eq!(limb(PW_OFF_NBITS), h.n_bits & 0xFFFF);
        assert_eq!(limb(PW_OFF_RULESVERSION), h.rules_version & 0xFFFF);
        assert_eq!(limb(PW_OFF_BASEFEE), (h.base_fee & 0xFFFF) as u32);
        let _ = (PW_OFF_HASHPREV, PW_OFF_STATEROOT, PW_OFF_RINGROOT, PW_OFF_EXECROOT, PW_OFF_BRIDGEROOT);
        for i in POW_LIMBS..POW_WORDS * 12 {
            assert_eq!(limb(i), 0);
        }

        // Non-canonical root must return None.
        let mut h_bad = h.clone();
        h_bad.state_root[0..4].copy_from_slice(&P.to_le_bytes());
        assert!(h_bad.pow_words().is_none());
    }

    // nBits <-> target round-trip and negative/overflow rejects.
    for exp in 0u32..=35 {
        let neg = (exp << 24) | 0x0080_0001;
        assert!(target_from_nbits(neg).is_none());
        let pos = (exp << 24) | 0x0012_3456;
        let t = target_from_nbits(pos);
        if exp <= 32 {
            let t = t.expect("exp <= 32 decodes");
            if exp >= 3 {
                assert_eq!(nbits_from_target(&t), pos);
            }
        } else {
            assert!(t.is_none());
        }
    }

    // meets_target exact reversed big-endian comparison.
    for _ in 0..200 {
        let hp = rng.next_bytes32();
        let tgt = rng.next_bytes32();
        let mut rev = hp;
        rev.reverse();
        assert_eq!(meets_target(&hp, &tgt), rev <= tgt);
    }
}

// =========================================================================
// 8. difficulty_asert: U256/U512 ops and asert_target [1, max_target] bounds
// =========================================================================
#[test]
fn diff_08_difficulty_asert() {
    let mut rng = SplitMix64(0x8008);
    let max_t = target_from_nbits(0x1f00_ffff).unwrap();
    let max_u = U256::from_be_bytes(&max_t);
    let one_b = U256::ONE.to_be_bytes();

    // U256 / U512 round-trip and widen/narrow.
    for _ in 0..200 {
        let b = rng.next_bytes32();
        let u = U256::from_be_bytes(&b);
        assert_eq!(u.to_be_bytes(), b);
        assert!(U512::widen(&u).narrow() == u);
    }

    // asert_target bounds across extreme negative, on-schedule, and extreme positive deltas.
    let deltas = [
        -50_000_000i64,
        -1_000_000,
        -172_800,
        -600,
        0,
        600,
        172_800,
        1_000_000,
        50_000_000,
    ];
    for &dt in &deltas {
        let out = asert_target(1, 1_700_000_000, &max_t, 2, 1_700_000_000 + dt, &max_t);
        let out_u = U256::from_be_bytes(&out);
        assert!(!out_u.is_zero(), "target must be >= 1");
        assert!(!out_u.gt(&max_u), "target must be <= max_target");
        if dt == 0 {
            assert_eq!(out, max_t, "on-schedule exponent == 0 preserves anchor target");
        }
        if dt == -50_000_000 {
            assert_eq!(out, one_b, "extreme fast blocks floor to 1");
        }
        if dt == 50_000_000 {
            assert_eq!(out, max_t, "extreme slow blocks saturate to max_target");
        }
    }

    for _ in 0..300 {
        let dh = (rng.next_u64() % 10_000) as u64;
        let dt = (rng.next_u64() % 20_000_000) as i64 - 10_000_000;
        let out = asert_target(1, 1_700_000_000, &max_t, 1 + dh, 1_700_000_000 + dt, &max_t);
        let out_u = U256::from_be_bytes(&out);
        assert!(!out_u.is_zero());
        assert!(!out_u.gt(&max_u));
    }
}

// =========================================================================
// 9. xmss_wots: WOTS+ anti-forgery incomparability & 7,192B XMSS codec
// =========================================================================
#[test]
fn diff_09_xmss_wots() {
    let c = Consts24::frozen();
    let mut rng = SplitMix64(0x9009);
    assert_eq!(XMSS_SIG_BYTES, 7_192);

    // WOTS+ checksum anti-forgery incomparability across 200 distinct message pairs.
    for _ in 0..200 {
        let m1 = rng.next_word12();
        let mut m2 = rng.next_word12();
        if m1 == m2 {
            m2[0] = F::from_canonical_u32((m2[0].as_canonical_u32() + 1) % P);
        }
        let d1 = message_digits(&c, &m1);
        let d2 = message_digits(&c, &m2);
        if d1[..128] != d2[..128] {
            assert!(
                (0..CHAINS).any(|i| d2[i] < d1[i]),
                "WOTS+ forgery prevention: distinct message must decrease at least one chain digit"
            );
            assert!(
                (0..CHAINS).any(|i| d1[i] < d2[i]),
                "WOTS+ forgery prevention must hold symmetrically"
            );
        }
    }

    // 7,192B XMSS serialize <-> deserialize round-trip and strict rejections.
    let sig = XmssSignature {
        wots: wots_w24::Signature {
            sigma: core::array::from_fn(|_| rng.next_word12()),
            kp: core::array::from_fn(|_| F::from_canonical_u32(rng.next_u32() % P)),
        },
        auth: (0..XMSS_H).map(|_| rng.next_word12()).collect(),
        leaf_index: (1u32 << XMSS_H) - 1,
        kp_tree: core::array::from_fn(|_| F::from_canonical_u32(rng.next_u32() % P)),
    };
    let raw = xmss_sig::serialize(&sig);
    assert_eq!(raw.len(), XMSS_SIG_BYTES);
    assert_eq!(xmss_sig::deserialize(&raw).unwrap(), sig);

    // Wrong length rejected.
    assert!(xmss_sig::deserialize(&raw[..XMSS_SIG_BYTES - 1]).is_none());
    let mut long = raw.clone();
    long.push(0);
    assert!(xmss_sig::deserialize(&long).is_none());

    // leaf_index == 2^H rejected.
    let mut bad_leaf = raw.clone();
    let leaf_off = CHAINS * 48 + WKP * 4 + XMSS_H * 48;
    bad_leaf[leaf_off..leaf_off + 4].copy_from_slice(&(1u32 << XMSS_H).to_le_bytes());
    assert!(xmss_sig::deserialize(&bad_leaf).is_none());

    // Non-canonical limb == P in kp_tree rejected.
    let mut bad_kp = raw.clone();
    let kp_off = XMSS_SIG_BYTES - XKP * 4;
    bad_kp[kp_off..kp_off + 4].copy_from_slice(&P.to_le_bytes());
    assert!(xmss_sig::deserialize(&bad_kp).is_none());
}

// =========================================================================
// 10. domain_and_order: signing domains, genesis pins, word_lt_12, maturity ring
// =========================================================================
#[test]
fn diff_10_domain_and_order() {
    let c = Consts24::frozen();
    let mut rng = SplitMix64(0xA00A);

    for id in 0u32..=10 {
        match Network::from_id(id) {
            Some(n) => assert_eq!(n.network_id(), id),
            None => assert!(id == 0 || id > 3),
        }
    }
    assert_ne!(Network::Mainnet.domain_limbs(0), Network::Testnet.domain_limbs(0));
    assert_ne!(Network::Testnet.domain_limbs(0), Network::Regtest.domain_limbs(0));

    let sched = [(0u64, 0u32), (100, 1), (500, 7)];
    assert_eq!(fork_id_at_in(&sched, 0), 0);
    assert_eq!(fork_id_at_in(&sched, 99), 0);
    assert_eq!(fork_id_at_in(&sched, 100), 1);
    assert_eq!(fork_id_at_in(&sched, 499), 1);
    assert_eq!(fork_id_at_in(&sched, 500), 7);
    assert_eq!(fork_id_at_in(&sched, u64::MAX), 7);

    // Genesis pins fail-closed.
    assert!(genesis_network_table_is_well_formed_in(&[
        (Network::Mainnet, None),
        (Network::Testnet, Some(TESTNET_GENESIS_ID_HEX)),
        (Network::Regtest, Some(REGTEST_GENESIS_ID_HEX)),
    ])
    .is_ok());
    assert!(genesis_network_table_is_well_formed_in(&[
        (Network::Mainnet, Some(TESTNET_GENESIS_ID_HEX)),
        (Network::Testnet, Some(TESTNET_GENESIS_ID_HEX)),
        (Network::Regtest, Some(REGTEST_GENESIS_ID_HEX)),
    ])
    .is_err());
    assert_eq!(network_of_genesis(&[0u8; 32]), None);

    // word_lt_12 strict total order & ZERO12 minimality.
    assert!(is_infinity_12(&ZERO12));
    for _ in 0..200 {
        let a = rng.next_word12();
        let b = rng.next_word12();
        let d = rng.next_word12();
        assert!(!word_lt_12(&a, &a));
        assert!(!word_lt_12(&a, &ZERO12));
        assert!(!(word_lt_12(&a, &b) && word_lt_12(&b, &a)));
        assert!(word_lt_12(&a, &b) || word_lt_12(&b, &a) || a == b);
        if word_lt_12(&a, &b) && word_lt_12(&b, &d) {
            assert!(word_lt_12(&a, &d));
        }
    }

    // CoinbaseRing maturity window collision freedom.
    assert_eq!(RING_DEPTH, 7);
    assert_eq!(RING_SLOTS, 128);
    for depth in 1usize..=8 {
        let ring = CoinbaseRing::new_with_depth(c.clone(), depth);
        let slots = ring.slots() as u64;
        assert_eq!(slots, 1u64 << depth);
        let base = 10_000u64;
        let mut seen = BTreeSet::new();
        for offset in 0..slots {
            assert!(seen.insert(ring.slot_of(base + offset)));
        }
        assert_eq!(ring.slot_of(base), ring.slot_of(base + slots));
    }
}

// =========================================================================
// 11. state_allocator_journal: Allocator vs BTreeSet oracle + RelayerJournal::ingest_burn
// =========================================================================
#[test]
fn diff_11_state_allocator_journal() {
    // 1. Differential test of real Allocator vs reference BTreeSet oracle over 1,000 steps.
    let mut rng = SplitMix64(0xB00B);
    let mut alloc = Allocator::default();
    let mut live: BTreeSet<u64> = BTreeSet::new();
    let mut pending: BTreeSet<u64> = BTreeSet::new();

    for _ in 0..1000 {
        let op = rng.next_u32() % 10;
        if op < 5 {
            // Reference minimum available slot: smallest i >= 0 not in live and not in pending.
            let mut expected = 0u64;
            while live.contains(&expected) || pending.contains(&expected) {
                expected += 1;
            }
            assert_eq!(alloc.next_free(), Some(expected));
            let ev = alloc.allocate().expect("not exhausted");
            let got = match ev {
                Event::Fresh(i) | Event::Recycled(i) => i,
                Event::Freed(_) => unreachable!(),
            };
            assert_eq!(got, expected);
            assert!(live.insert(got));
        } else if op < 8 && !live.is_empty() {
            let pick = (rng.next_u32() as usize) % live.len();
            let slot = *live.iter().nth(pick).unwrap();
            alloc.defer_free(slot);
            assert!(live.remove(&slot));
            assert!(pending.insert(slot));
        } else {
            alloc.commit_frees();
            pending.clear();
        }
    }

    // Exhaustion check.
    let mut full = Allocator {
        h: CAPACITY,
        free: BTreeSet::new(),
        holes: BTreeMap::new(),
        pending: BTreeSet::new(),
    };
    assert_eq!(full.next_free(), None);
    assert_eq!(full.allocate(), Err(Reject::CapacityExhausted));

    // 2. Differential test of real RelayerJournal::ingest_burn invariants.
    let tmp_path = std::env::temp_dir().join(format!(
        "specie_verus_diff_journal_{}.json",
        std::process::id()
    ));
    let _ = std::fs::remove_file(&tmp_path);
    let mut j = RelayerJournal::load_or_create(&tmp_path).unwrap();
    let cid = word_of(7);
    let cid_hex = word_to_hex(&cid);
    let rec1 = BurnRecord {
        chain_id: cid,
        burn_id: word_of(42),
        gross: 50_000,
        dest_owner: word_of(99),
        source_proof_witness: vec![1, 2, 3],
        domain: specie_prover::signing_domain::Network::Regtest.domain_limbs(0),
    };
    let nf_hex = word_to_hex(&rec1.derived_nf());

    // Fresh insert returns true and sets ingested_unix = 1000, first_seen_spent_unix = None.
    assert!(j.ingest_burn(&rec1, 1000));
    let entry = j.burn_mut(&cid_hex, &nf_hex).unwrap().clone();
    assert_eq!(entry.ingested_unix, 1000);
    assert_eq!(entry.first_seen_spent_unix, None);

    // Idempotent re-ingest returns false and keeps ingested_unix = 1000.
    assert!(!j.ingest_burn(&rec1, 2000));
    assert_eq!(j.burn_mut(&cid_hex, &nf_hex).unwrap().ingested_unix, 1000);

    // Unspent & uncached payload update returns true and preserves ingested_unix = 1000.
    let mut rec2 = rec1.clone();
    rec2.source_proof_witness = vec![4, 5, 6];
    assert!(j.ingest_burn(&rec2, 3000));
    let entry2 = j.burn_mut(&cid_hex, &nf_hex).unwrap().clone();
    assert_eq!(entry2.ingested_unix, 1000);
    assert_eq!(entry2.record.source_proof_witness_hex, hex::encode(&[4u8, 5, 6]));

    // Cached-batch membership makes the burn immutable.
    j.set_cached_batch(
        cid_hex.clone(),
        CachedBatch {
            batch_id: "00".repeat(32),
            raw_batch_hex: String::new(),
            proved_anchor: word_to_hex(&ZERO12),
            proved_vk_commit: word_to_hex(&ZERO12),
            proved_burn_contract: word_to_hex(&ZERO12),
            member_nfs: vec![nf_hex.clone()],
            last_broadcast_unix: 3500,
        },
    );
    let mut rec3 = rec1.clone();
    rec3.source_proof_witness = vec![7, 8, 9];
    assert!(!j.ingest_burn(&rec3, 4000));
    assert_eq!(
        j.burn_mut(&cid_hex, &nf_hex).unwrap().record.source_proof_witness_hex,
        hex::encode(&[4u8, 5, 6])
    );

    // Clear cache, mark spent -> still strictly immutable.
    j.clear_cached_batch(&cid_hex);
    j.burn_mut(&cid_hex, &nf_hex).unwrap().first_seen_spent_unix = Some(4500);
    assert!(!j.ingest_burn(&rec3, 5000));
    assert_eq!(
        j.burn_mut(&cid_hex, &nf_hex).unwrap().first_seen_spent_unix,
        Some(4500)
    );
    let _ = std::fs::remove_file(&tmp_path);
}

// =========================================================================
// 12. bridge_release: real Registry + Nullifier Merkle trees vs Verus oracle
// =========================================================================
#[test]
fn diff_12_bridge_release() {
    let c = Consts24::frozen();
    let cid_a = word_of(0xA1);
    let cid_b = word_of(0xB2);
    let cid_unreg = word_of(0xFF);

    let mut reg = Registry::seeded();
    reg.register(&cid_a, &ZERO12).unwrap();
    reg.register(&cid_b, &ZERO12).unwrap();
    reg.credit(&cid_a, 300_000).unwrap();
    reg.credit(&cid_b, 250_000).unwrap();
    let mut nul = Nullifier::seeded();

    // Oracle mirroring the Verus specification of apply_releases_12.
    let mut ref_bal: BTreeMap<u32, u64> = BTreeMap::from([(0xA1, 300_000), (0xB2, 250_000)]);
    let mut ref_nfs: BTreeSet<(u32, u32)> = BTreeSet::new();

    let mut check_block = |height: u64, rels: &[(u32, u64, u32)]| {
        let pre_reg_root = reg.root(&c);
        let pre_nul_root = nul.root(&c);
        let pre_bal_a = reg.balance(&cid_a);
        let pre_bal_b = reg.balance(&cid_b);

        let prod_rels: Vec<Release12> = rels
            .iter()
            .map(|&(cid, amt, nf)| Release12 {
                chain_id: word_of(cid),
                amount: amt,
                nf: word_of(nf),
            })
            .collect();
        let prod_res = apply_releases_12(&c, &mut reg, &mut nul, &prod_rels, height);
        assert_ne!(prod_res, Err(ReleaseError::InactivePool));

        // Reference oracle decision (exact Verus `all_valid_releases` + ramp height rule).
        let oracle_ok = if height <= AGG_LAG {
            true
        } else {
            let mut sums: BTreeMap<u32, u64> = BTreeMap::new();
            let mut ok = true;
            for &(cid, amt, _) in rels {
                if !ref_bal.contains_key(&cid) {
                    ok = false;
                    break;
                }
                *sums.entry(cid).or_insert(0) += amt;
            }
            if ok {
                for (&cid, &s) in &sums {
                    if ref_bal[&cid] < s {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                let mut block_nfs = BTreeSet::new();
                for &(cid, _, nf) in rels {
                    if ref_nfs.contains(&(cid, nf)) || !block_nfs.insert((cid, nf)) {
                        ok = false;
                        break;
                    }
                }
            }
            ok
        };

        assert_eq!(prod_res.is_ok(), oracle_ok, "height={height}, rels={rels:?}");
        if height <= AGG_LAG || prod_res.is_err() {
            assert_eq!(reg.root(&c), pre_reg_root, "registry root must roll back atomically");
            assert_eq!(nul.root(&c), pre_nul_root, "nullifier root must roll back atomically");
            assert_eq!(reg.balance(&cid_a), pre_bal_a);
            assert_eq!(reg.balance(&cid_b), pre_bal_b);
        } else {
            for &(cid, amt, nf) in rels {
                *ref_bal.get_mut(&cid).unwrap() -= amt;
                assert!(ref_nfs.insert((cid, nf)));
            }
            assert_eq!(reg.balance(&cid_a), ref_bal[&0xA1]);
            assert_eq!(reg.balance(&cid_b), ref_bal[&0xB2]);
        }
    };

    // 1. Ramp heights 0..=AGG_LAG are no-ops even with unregistered, underflowing, or duplicate
    //    releases.
    for h in 0..=AGG_LAG {
        check_block(h, &[(0xFF, 999_999, 1), (0xFF, 999_999, 1)]);
    }
    // 2. Unregistered rejects & rolls back.
    check_block(AGG_LAG + 1, &[(0xA1, 10_000, 1), (0xFF, 10_000, 2)]);
    // 3. Multi-chain valid block (matches KAT): A=300k->265k, B=250k->210k.
    check_block(AGG_LAG + 1, &[(0xA1, 25_000, 11), (0xB2, 40_000, 22), (0xA1, 10_000, 33)]);
    // 4. Intra-block duplicate nullifier after an earlier valid debit rolls back BOTH trees!
    check_block(AGG_LAG + 2, &[(0xA1, 50_000, 44), (0xB2, 10_000, 55), (0xA1, 10_000, 44)]);
    // 5. Cross-block replayed nullifier rolls back!
    check_block(AGG_LAG + 3, &[(0xB2, 10_000, 66), (0xA1, 5_000, 11)]);
    // 6. Per-chain aggregate underflow by 1 rolls back!
    check_block(AGG_LAG + 4, &[(0xA1, 200_000, 77), (0xA1, 65_001, 78)]);
    // 7. Exact balance drain succeeds to 0!
    check_block(AGG_LAG + 5, &[(0xA1, 200_000, 77), (0xA1, 65_000, 78)]);
    // 8. Any further release on drained chain underflows & rolls back.
    check_block(AGG_LAG + 6, &[(0xA1, 1, 79)]);

    assert_eq!(reg.balance(&cid_a), 0);
    // Confirm unregistered constant still unused.
    assert!(!reg.contains(&cid_unreg));
    assert!(FLOOR == 21_000);
    let _ = ROOT_LEN;
}

// =========================================================================
// 13. wallet_kdf: Bech32m address bijection, case/checksum/padding rejects, HD path
// =========================================================================
#[test]
fn diff_13_wallet_kdf() {
    let c = Consts24::frozen();
    let mut rng = SplitMix64(0xD00D);

    // 1. Round-trip & injectivity across 100 random canonical owners and all 3 HRPs.
    let mut seen_addrs = BTreeSet::new();
    for hrp in [HRP_MAINNET, HRP_TESTNET, HRP_REGTEST] {
        for _ in 0..40 {
            let owner = rng.next_word12();
            let addr = encode_address(&owner, hrp);
            assert_eq!(addr.len(), hrp.len() + 84);
            assert!(seen_addrs.insert(addr.clone()));

            // Exact lowercase round-trip.
            let (got_hrp, got_owner) = decode_address(&addr).expect("valid address decodes");
            assert_eq!(got_hrp, hrp);
            assert_eq!(got_owner, owner);

            // Pure uppercase decodes identically.
            let upper = addr.to_ascii_uppercase();
            let (u_hrp, u_owner) = decode_address(&upper).expect("all-uppercase decodes");
            assert_eq!(u_hrp, hrp);
            assert_eq!(u_owner, owner);

            // Mixed case strictly rejected.
            let mut mixed = addr.clone().into_bytes();
            mixed[0] = mixed[0].to_ascii_uppercase();
            assert!(decode_address(&String::from_utf8(mixed).unwrap()).is_none());

            // Any single-character substitution in data/checksum rejected by BIP-350 polymod.
            let pos = hrp.len() + 1 + ((rng.next_u32() as usize) % 83);
            let mut flipped = addr.clone().into_bytes();
            flipped[pos] = if flipped[pos] == b'q' { b'p' } else { b'q' };
            assert!(decode_address(&String::from_utf8(flipped).unwrap()).is_none());
        }
    }

    // 2. Non-zero trailing pad bit (quintet 76 bit 0 == 1) with VALID Bech32m checksum rejected!
    // Recompute a valid BIP-350 checksum over 77 zero quintets with quintet[76] = 1 (non-zero pad bit).
    let hrp = HRP_MAINNET;
    let mut data77 = [0u8; 77];
    data77[76] = 1u8;
    let charset = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
    let polymod = |vals: &[u8]| -> u32 {
        const GEN: [u32; 5] = [0x3b6a_57b2, 0x2650_8e6d, 0x1ea1_19fa, 0x3d42_33dd, 0x2a14_62b3];
        let mut chk: u32 = 1;
        for &v in vals {
            let top = chk >> 25;
            chk = ((chk & 0x01ff_ffff) << 5) ^ (v as u32);
            for (i, &g) in GEN.iter().enumerate() {
                if ((top >> i) & 1) == 1 {
                    chk ^= g;
                }
            }
        }
        chk
    };
    let mut vals: Vec<u8> = hrp.bytes().map(|b| b >> 5).collect();
    vals.push(0);
    vals.extend(hrp.bytes().map(|b| b & 31));
    vals.extend_from_slice(&data77);
    vals.extend_from_slice(&[0u8; 6]);
    let pm = polymod(&vals) ^ 0x2bc8_30a3;
    let mut malleable = String::from(hrp);
    malleable.push('1');
    for &q in &data77 {
        malleable.push(charset[q as usize] as char);
    }
    for i in 0..6 {
        malleable.push(charset[((pm >> (5 * (5 - i))) & 31) as usize] as char);
    }
    assert!(
        decode_address(&malleable).is_none(),
        "non-zero trailing pad bit must be rejected even with a valid Bech32m checksum"
    );

    // 3. HD path determinism and distinctness across (account, change, index).
    let seed = [0x33u8; 64];
    let s0 = derive_address_seed(&c, &seed, 0, 0, 0);
    let s1 = derive_address_seed(&c, &seed, 0, 0, 1);
    let s2 = derive_address_seed(&c, &seed, 0, 1, 0);
    let s3 = derive_address_seed(&c, &seed, 1, 0, 0);
    assert_eq!(s0, derive_address_seed(&c, &seed, 0, 0, 0));
    let distinct: BTreeSet<[u8; 48]> = [s0, s1, s2, s3].into_iter().collect();
    assert_eq!(distinct.len(), 4);
}
