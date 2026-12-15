//! Lane-level test that a height-limb alias is rejected by the production classed fold.
//! The fold binds the selected block's two 16-bit height public inputs to the canonical bits of
//! `new_height`. A plain field equality would pin the pair only modulo p; since p = 65536*32512 + 1,
//! the pair (1 + h, 32512) equals h in the field but differs as an integer. The gadget-level test
//! `height_limb_binding.rs` covers the composition; this file drives it through the real lane.
//! A coinbase-only block is used because no row range-constrains the limbs individually there.
//! Attribution comes from a matched control: an honest recursive second step from an identical parent,
//! two provers sharing one baked key, and a check that the forged pair is field-equal to the
//! true height.
//! Configuration: dev FRI, ring depth 3 (regtest), class 128. Not a check of the shipping key.

mod common;
use common::{assert_outcome, classify, FoldOutcome};

use p3_field::PrimeField32;
use specie_fold::config::{C, D, NHO};
use specie_fold::testkit::Sm;
use specie_fold::*;
type Proof = plonky2::plonk::proof::ProofWithPublicInputs<p3_koala_bear::KoalaBear, C, D, NHO>;
use specie_prover::air::block_tx24::{forge_height_pi_for_test, PI_HEIGHT};
use specie_prover::poseidon2_w24::Word12;
use specie_prover::state_machine::{BASE_FEE_GENESIS, EMISSION_INITIAL};
use specie_prover::tx_wire;

const CLASS: usize = 128;
const RING_DEPTH: usize = 3;
const P: u64 = 2_130_706_433;

fn alias_limbs(h: u64) -> (u32, u32) {
    assert!(1 + h < 65536, "the alias construction needs 1 + h to fit the low limb");
    ((1 + h) as u32, 32512)
}

fn dummy_header() -> [u8; specie_prover::header::HEADER_LEN] {
    let mut d = [0u8; specie_prover::header::HEADER_LEN];
    d[specie_prover::header::off::BASE_FEE..specie_prover::header::off::BASE_FEE + 8].copy_from_slice(&BASE_FEE_GENESIS.to_le_bytes());
    d
}

fn coinbase_only_body(prover: &FoldProver, owner: Word12) -> Vec<u8> {
    let body = tx_wire::serialize_producer_body(&[(EMISSION_INITIAL, owner)], &[]);
    prover.place_body(&body, CLASS).expect("reference placement")
}

fn step(
    prover: &FoldProver,
    prev: Option<&Proof>,
    wrap: &Proof,
    ring: &Proof,
    hdr: &specie_prover::header::Header,
    genesis: Option<(&[p3_koala_bear::KoalaBear], &[u8; 32])>,
) -> FoldOutcome {
    let hook = std::panic::take_hook();
    if std::env::var("SPECIE_CLASSIFY_LOUD").is_err() {
        std::panic::set_hook(Box::new(|_| {}));
    }
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        prover.prove_step(prev, wrap, ring, &hdr.pow_words().unwrap(), 0, genesis)
    }));
    std::panic::set_hook(hook);
    classify(r, |p| prover.verify(p))
}

fn honest_block1(prover: &mut FoldProver) -> (Proof, specie_prover::header::Header) {
    let mut r = Sm(0x1E01_B10C);
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();
    let body1 = coinbase_only_body(prover, r.word());
    let (wrap1, ring1) = prover
        .build_block_from_body(&dummy_header(), &body1, CLASS)
        .expect("honest coinbase-only block 1 builds");
    let h1 = (
        wrap1.public_inputs[PI_HEIGHT].as_canonical_u32(),
        wrap1.public_inputs[PI_HEIGHT + 1].as_canonical_u32(),
    );
    assert_eq!(h1, (1, 0), "the honest block-1 height limbs are (1, 0)");
    let hdr1 = mine_canonicity_header_ring(
        genesis_id,
        word_bytes12_kb(&prover.tree_root()),
        word_bytes12_kb(&prover.ring_root()),
        word_bytes12_kb(&wrap1.public_inputs[42..54]),
        0,
    );
    let gen = (&genesis_root[..], &genesis_id);
    assert_outcome("control: the honest coinbase-only block 1 (base step)", &step(prover, None, &wrap1, &ring1, &hdr1, Some(gen)), "proves");
    let p1 = prover
        .prove_step(None, &wrap1, &ring1, &hdr1.pow_words().unwrap(), 0, Some(gen))
        .expect("base step agg(1)");
    (p1, hdr1)
}

#[test]
fn height_limb_alias_rejected_at_the_lane_dev_fri() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    use std::path::PathBuf;

    assert_eq!(P, 65536 * 32512 + 1, "the alias construction rests on this factorization of p");
    for h in [1u64, 2, 3] {
        let (lo, hi) = alias_limbs(h);
        assert_eq!(lo as u64 + 65536 * hi as u64, P + h, "the alias reconstructs to p + h as an INTEGER");
        assert_eq!((lo as u64 + 65536 * hi as u64) % P, h % P, "and to h in the FIELD");
    }

    let dir: PathBuf = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "specie_ie1_alias_cache.{}.{}",
        std::process::id(),
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    std::env::set_var("SPECIE_FOLD_CACHE_DIR", &dir);
    let foldbake = |d: &PathBuf| -> Option<PathBuf> {
        std::fs::read_dir(d).ok()?.flatten().map(|e| e.path()).find(|p| p.extension().is_some_and(|x| x == "foldbake"))
    };
    assert!(foldbake(&dir).is_none(), "a fresh per-process cache dir must hold no .foldbake — isolation failed");

    let t0 = std::time::Instant::now();
    let mut arm_honest = FoldProver::new_with_ring_depth(1, RING_DEPTH);
    let t_build = t0.elapsed();
    let vk = arm_honest.vk_digest();
    let vk_hex: String = vk.iter().map(|b| format!("{b:02x}")).collect();
    eprintln!("circuit: vk_digest={vk_hex} ring_depth={RING_DEPTH} class={CLASS} construction={t_build:?}");
    let baked = foldbake(&dir).map(|p| std::fs::metadata(&p).unwrap().modified().unwrap());

    let mut arm_alias = FoldProver::new_with_ring_depth(1, RING_DEPTH);
    assert_eq!(vk, arm_alias.vk_digest(), "both arms must run the SAME circuit");
    if let (Some(before), Some(path)) = (baked, foldbake(&dir)) {
        let after = std::fs::metadata(&path).unwrap().modified().unwrap();
        assert_eq!(before, after, "arm B re-baked instead of loading — the two arms may not share a circuit");
        eprintln!("cache: one bake, arm B loaded it (mtime unchanged) — both arms share this circuit");
    } else {
        eprintln!("cache: no .foldbake (unpinned depth ⇒ no cache); both arms baked independently, vk digests equal");
    }

    let (p1_a, hdr1_a) = honest_block1(&mut arm_honest);
    let mut ra = Sm(0x1E01_C0DE);
    let body2_a = coinbase_only_body(&arm_honest, ra.word());
    let (wrap2_a, ring2_a) = arm_honest
        .build_block_from_body(&dummy_header(), &body2_a, CLASS)
        .expect("honest coinbase-only block 2 builds");
    assert_eq!(
        (
            wrap2_a.public_inputs[PI_HEIGHT].as_canonical_u32(),
            wrap2_a.public_inputs[PI_HEIGHT + 1].as_canonical_u32()
        ),
        (2, 0),
        "the honest block-2 height limbs are (2, 0)"
    );
    let hdr2_a = mine_canonicity_header_ring(
        hdr1_a.id(),
        word_bytes12_kb(&arm_honest.tree_root()),
        word_bytes12_kb(&arm_honest.ring_root()),
        word_bytes12_kb(&wrap2_a.public_inputs[42..54]),
        1,
    );
    let t1 = std::time::Instant::now();
    let ctrl = step(&arm_honest, Some(&p1_a), &wrap2_a, &ring2_a, &hdr2_a, None);
    let t_prove = t1.elapsed();
    assert_outcome(
        "control: the honest coinbase-only block 2 on a RECURSIVE second step (MATCHED to the negative)",
        &ctrl,
        "proves",
    );
    eprintln!(
        "control: the honest RECURSIVE second step proves — the recursive path is sound here ✓ \
         (construction={t_build:?} recursive_prove_step={t_prove:?})"
    );

    let (p1_b, hdr1_b) = honest_block1(&mut arm_alias);
    assert_eq!(hdr1_a.id(), hdr1_b.id(), "both arms must reach the SAME parent state (same block 1)");
    let mut rb = Sm(0x1E01_C0DE);
    let body2_b = coinbase_only_body(&arm_alias, rb.word());
    let (alo, ahi) = alias_limbs(2);
    let built = {
        let _forge = forge_height_pi_for_test((alo, ahi));
        arm_alias.build_block_from_body(&dummy_header(), &body2_b, CLASS)
    };

    let (wrap2_b, ring2_b) = match built {
        None => panic!(
            "FINDING: build_block_from_body REJECTED the aliased height PI on a COINBASE-ONLY block. \
             The lane's binding was never reached, and CV-1's premise that such a block leaves the limbs \
             unconstrained needs revisiting — find which block constraint rejected it (SPECIE_FOLD_DEBUG=1 \
             names the row) before reading this test as evidence either way."
        ),
        Some(v) => v,
    };

    let f_lo = wrap2_b.public_inputs[PI_HEIGHT].as_canonical_u32();
    let f_hi = wrap2_b.public_inputs[PI_HEIGHT + 1].as_canonical_u32();
    assert_eq!((f_lo, f_hi), (alo, ahi), "the forge seam must have reached the block's height PI");
    assert_eq!(
        (f_lo as u64 + 65536 * f_hi as u64) % P,
        2,
        "the aliased limbs must be FIELD-equivalent to the real height 2 — otherwise a field equality \
         would reject them and this would not isolate the bit binding"
    );
    assert_ne!(f_lo as u64 + 65536 * f_hi as u64, 2, "and integer-distinct from it");

    let hdr2_b = mine_canonicity_header_ring(
        hdr1_b.id(),
        word_bytes12_kb(&arm_alias.tree_root()),
        word_bytes12_kb(&arm_alias.ring_root()),
        word_bytes12_kb(&wrap2_b.public_inputs[42..54]),
        1,
    );
    let outcome = step(&arm_alias, Some(&p1_b), &wrap2_b, &ring2_b, &hdr2_b, None);
    assert_outcome(
        "a coinbase-only block whose height PI is the h + p limb alias, recursive second step",
        &outcome,
        "witness-conflict (copy-constraint weld)",
    );
    if let FoldOutcome::WitnessConflict(m) = &outcome {
        eprintln!("NEG ok: the lane REJECTS the h + p height alias — {m}");
    }
    eprintln!(
        "summary: dev FRI, ring depth {RING_DEPTH}, class {CLASS}, one shared test bake (vk {}); NOT \
         the shipping pinned key. The MATCHED honest recursive step proved; the field-equivalent aliased \
         pair was rejected by a copy-constraint weld on the same step from the same parent. WHICH weld is \
         named by the paired field-only baseline — ci/mutants_fold_step.py row \"height limbs\" — not \
         by this run alone.",
        vk[..4].iter().map(|b| format!("{b:02x}")).collect::<String>()
    );
    let _ = std::fs::remove_dir_all(&dir);
}
