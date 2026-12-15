//! Executes the maturation-count merge shape against the block AIR to show it is rejected.
//! Claim: a ring slot holding two coinbase commitments [x, y] could be matured as one segment whose
//! leaf is h2(x, y), so the popped-leaf weld passes with has2_mat = 0 and the two coins vanish.
//! The witness builder forges exactly that trace with everything downstream honest.
//! Result: the merge premise holds, but the block is rejected by the commit-row-0 amount-word shape
//! alone (the amount word must have ten zero high limbs). Neutralising that gate makes it accepted.
//! The shape is therefore excluded by a sparse-output event (about 2^-310), not by the wire count.
//! The coinbase owner is ground offline (an ignored test). Constraint level only, no FRI.
//! Run with --release.
mod common;
use p3_field::{AbstractField, PrimeField32};
use specie_prover::air::block_tx24::{self as block, BlockAir, Op, Seg};
use specie_prover::hash::{amount_word_12, commitment_of_12};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, N2};

const DEPTH: usize = 14;
const EMISSION: u64 = 50;

fn w(seed: u32) -> Word12 { core::array::from_fn(|i| F::new(seed.wrapping_mul(2654435761).wrapping_add(i as u32 + 1))) }
fn owner_from_seed(seed: u64) -> Word12 {
    core::array::from_fn(|i| F::new((seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left((i * 5) as u32) as u32) & 0x7FFF_FFFF))
}
fn old_coinbase(seed: u64) -> ((u64, Word12, Word12), (u64, Word12, Word12)) {
    ((40_000_000u64, owner_from_seed(seed), w(0x5A10)), (10_000_000u64, w(0x0A71), w(0x5A11)))
}

#[test]
#[ignore]
fn grind_owner_for_merge_witness() {
    use std::sync::atomic::{AtomicU64, Ordering};
    let c = Consts24::frozen();
    let a0 = 40_000_000u64;
    let found = AtomicU64::new(u64::MAX);
    let threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8) as u64;
    std::thread::scope(|sc| {
        for t in 0..threads {
            let c = &c; let found = &found;
            sc.spawn(move || {
                let mut seed = 1u64 + t;
                while found.load(Ordering::Relaxed) == u64::MAX {
                    let wd = hash_two_n12(c, &amount_word_12(a0), &owner_from_seed(seed));
                    if wd[0].as_canonical_u32() < 65536 && wd[1].as_canonical_u32() < 65536 {
                        found.store(seed, Ordering::Relaxed);
                        break;
                    }
                    seed += threads;
                }
            });
        }
    });
    let seed = found.load(Ordering::Relaxed);
    let wd = hash_two_n12(&c, &amount_word_12(a0), &owner_from_seed(seed));
    println!("GRIND FOUND seed = {seed} : limbs {} {}", wd[0].as_canonical_u32(), wd[1].as_canonical_u32());
}

const GROUND_SEED: Option<u64> = Some(814214048);

fn merge_block(seed: u64) -> (bool, Word12, F, Word12) {
    let c = Consts24::frozen();
    let ((a0, own0, salt0), (a1, own1, salt1)) = old_coinbase(seed);
    let x = commitment_of_12(&c, a0, &own0, &salt0);
    let y = commitment_of_12(&c, a1, &own1, &salt1);
    let word0 = hash_two_n12(&c, &amount_word_12(a0), &own0);
    let amount = (word0[0].as_canonical_u32() & 0xFFFF) as u64 + 65536 * (word0[1].as_canonical_u32() & 0xFFFF) as u64;
    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: EMISSION, owner: w(0x1), salt: block::standalone_cb_salt(&c, 0) },
        Seg { op: Op::MaturedCoinbaseInsert, amount, owner: salt0, salt: y },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let prev = block::set_forge_matured_word_for_test(Some(word0));
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (trace, r_old, r_new) = block::build_trace(&c, DEPTH, EMISSION, &segs);
        let pis = block::public_inputs(&c, &r_old, &r_new, EMISSION, &segs);
        let seg_c = block::seg_commitment(&c, &segs[1]);
        (trace, pis, seg_c)
    }));
    block::set_forge_matured_word_for_test(prev);
    let (trace, pis, seg_c) = match built { Ok(x) => x, Err(e) => panic!("the merge witness must BUILD (seam on): {}", common::panic_msg(e)) };
    assert_eq!(seg_c, hash_two_n12(&c, &x, &y), "the forged segment's leaf must be h2(x, y)");
    let mcb0: Word12 = core::array::from_fn(|i| pis[block::PI_MATURED + i]);
    let has2 = pis[block::PI_HAS2MAT];
    let air = BlockAir { c: c.clone(), depth: DEPTH, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 };
    (common::constraint_rejects(&air, &trace, &pis), mcb0, has2, seg_c)
}

#[test]
fn merge_witness_unground_premise_holds_and_rejected() {
    let (rejected, mcb0, has2, seg_c) = merge_block(0xC0FFEE);
    assert_eq!(mcb0, seg_c, "mcb0 = the forged segment's leaf = h2(x, y)");
    assert_eq!(has2, F::zero(), "one matured segment ⇒ has2_mat = 0: the fold's leaf_old weld would accept h2(x, y)");
    common::assert_rejects!(rejected, "the merge witness must be REJECTED by the block constraints");
}

#[test]
fn merge_witness_rejected_by_amount_tail_mutation_proven() {
    let seed = GROUND_SEED.expect("run grind_owner_for_merge_witness (ignored) and record GROUND_SEED");
    let c = Consts24::frozen();
    let ((a0, own0, _), _) = old_coinbase(seed);
    let wd = hash_two_n12(&c, &amount_word_12(a0), &own0);
    assert!(wd[0].as_canonical_u32() < 65536 && wd[1].as_canonical_u32() < 65536, "the ground owner's low limbs are 16-bit");
    assert!((2..N2).any(|i| wd[i].as_canonical_u32() != 0), "…and its tail is not all-zero (the sparse-output event did not occur)");
    let (rejected, mcb0, has2, seg_c) = merge_block(seed);
    assert_eq!(mcb0, seg_c);
    assert_eq!(has2, F::zero());
    common::assert_rejects!(rejected, "the ground merge witness must be REJECTED (amount-word tail gate)");
}
