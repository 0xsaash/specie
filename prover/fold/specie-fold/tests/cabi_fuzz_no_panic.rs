//! Test: robustness fuzz over the C-ABI specie_fold_prove.
//!
//! Invariant: no input drives the entry point to a caught panic (rc 4) or a poisoned handle (rc 7).
//! Every input resolves to a documented code: 0 (proved), 2 (malformed), 3 (bad class), or 5 (a
//! precondition guard). rc 4 can only arise inside prove_step, so one means a weld that no guard pre-
//! checks.
//!
//! One dev-FRI prover is baked and a valid base-step input built. Each iteration resets to genesis,
//! applies a weighted mutation, and calls the ABI; most mutations hit the fast early guards. Any rc 4
//! or 7 is saved under fold/repro/ and fails the test. Env: FUZZ_ITERS (120), FUZZ_SEED (1). Dev FRI.
//! Run with --release.

use specie_fold::abi::specie_fold_prove;
use specie_fold::prove::FoldProver;
use specie_fold::*;
use specie_prover::header::HEADER_LEN;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Word12;
use specie_prover::tx_wire;

const RING_DEPTH: usize = 3;
const CLASS: u64 = 128;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn env_u64(k: &str, default: u64) -> u64 {
    std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn save_bad(tag: &str, hdr: &[u8], body: &[u8], groot: &[u8], gid: &[u8], class: u64) {
    let dir = format!("{}/../repro/fuzz_bad_{tag}", env!("CARGO_MANIFEST_DIR"));
    let _ = std::fs::create_dir_all(&dir);
    let _ = std::fs::write(format!("{dir}/hdr.bin"), hdr);
    let _ = std::fs::write(format!("{dir}/body.bin"), body);
    let _ = std::fs::write(format!("{dir}/groot.bin"), groot);
    let _ = std::fs::write(format!("{dir}/gid.bin"), gid);
    let _ = std::fs::write(format!("{dir}/class.txt"), class.to_string());
}

#[test]
fn cabi_fuzz_never_panics_or_poisons() {
    let _dom = specie_fold::TraceDomainGuard::set(specie_prover::signing_domain::Network::Regtest, 1);
    let iters = env_u64("FUZZ_ITERS", 120);
    let mut rng = Rng(env_u64("FUZZ_SEED", 1));

    let mut prover = FoldProver::new_with_ring_depth(1, RING_DEPTH);
    let genesis_root = prover.seed_genesis(&[]);
    let genesis_id = specie_fold::network_pins::fixture_genesis_id();

    let cb_owner: Word12 = { let mut w = [F::new(0); 12]; w[0] = F::new(1); w };
    let base_body = tx_wire::serialize_producer_body(&[(50_000_000u64, cb_owner)], &[]);

    let dummy = [0u8; HEADER_LEN];
    let (dry_wrap, _) = prover.build_block_from_body(&dummy, &base_body, CLASS as usize).expect("dry-run block");
    let base_execroot = word_bytes12_kb(&dry_wrap.public_inputs[42..54]);
    let (r_new, q_new) = (prover.tree_root(), prover.ring_root());
    prover.reset_to_empty_genesis();
    let base_hdr = mine_canonicity_header_ring(genesis_id, word_bytes12_kb(&r_new), word_bytes12_kb(&q_new), base_execroot, 0).serialize();
    let base_groot = word_bytes12_kb(&genesis_root);
    let base_gid = genesis_id;

    let p: *mut FoldProver = &mut prover;
    let mut tally = [0u64; 8];
    let t0 = std::time::Instant::now();

    for i in 0..iters {
        prover.reset_to_empty_genesis();

        let mut hdr = base_hdr;
        let mut body = base_body.clone();
        let mut groot = base_groot;
        let mut gid = base_gid;
        let mut class = CLASS;

        match rng.below(100) {
            0..=3 => {}
            4..=48 => {
                for _ in 0..1 + rng.below(4) {
                    let o = rng.below(HEADER_LEN as u64) as usize;
                    hdr[o] ^= 1 << rng.below(8);
                }
            }
            49..=68 => {
                for _ in 0..1 + rng.below(4) {
                    let o = rng.below(48) as usize;
                    groot[o] ^= 1 << rng.below(8);
                }
            }
            69..=78 => {
                let o = rng.below(32) as usize;
                gid[o] ^= 1 << rng.below(8);
            }
            79..=90 => {
                class = rng.next();
            }
            91..=97 => {
                if body.is_empty() || rng.below(2) == 0 {
                    let o = rng.below(body.len().max(1) as u64) as usize;
                    if o < body.len() { body[o] ^= 1 << rng.below(8); }
                } else {
                    let cut = rng.below(body.len() as u64) as usize;
                    body.truncate(cut);
                }
            }
            _ => {
            }
        }

        let mut out = vec![0u8; 512 * 1024];
        let mut outlen = out.len();
        let rc = unsafe {
            specie_fold_prove(
                p,
                std::ptr::null(),
                0,
                hdr.as_ptr(),
                if body.is_empty() { hdr.as_ptr() } else { body.as_ptr() },
                body.len(),
                class,
                groot.as_ptr(),
                gid.as_ptr(),
                out.as_mut_ptr(),
                &mut outlen,
            )
        };

        if rc == 4 || rc == 7 || !(0..=5).contains(&rc) {
            let tag = format!("seed{}_iter{i}_rc{rc}", env_u64("FUZZ_SEED", 1));
            save_bad(&tag, &hdr, &body, &groot, &gid, class);
            panic!(
                "FUZZ FOUND A PANIC/POISON: iter {i} rc {rc} (expected 0/2/3/5). \
                 Input saved to fold/repro/fuzz_bad_{tag}/ — this is an un-guarded weld to convert to a clean rc 5."
            );
        }
        tally[rc as usize % 8] += 1;

        if (i + 1) % 10 == 0 {
            eprintln!(
                "fuzz {}/{} @ {:.0}s — rc0={} rc2={} rc3={} rc5={}",
                i + 1, iters, t0.elapsed().as_secs_f64(), tally[0], tally[2], tally[3], tally[5]
            );
        }
    }

    println!(
        "FUZZ CLEAN: {iters} iterations, NO rc 4/7. distribution rc0={} rc2={} rc3={} rc5={} (in {:.0}s)",
        tally[0], tally[2], tally[3], tally[5], t0.elapsed().as_secs_f64()
    );
    assert!(tally[5] + tally[2] + tally[3] > 0, "the fuzz exercised no guard rejections — mutations too weak");
    assert!(tally[0] > 0, "the fuzz never reached a successful prove (no prove_step coverage)");
}
