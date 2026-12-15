//! Dumps the golden known-answer values (KATs) for the width-24, 372-bit consensus digest.
//! The same values feed the spec KAT appendix, the conformance export and the C++ three-way gate.
//! Covers the round-constant digest, a two-to-one hash, the empty-subtree ladder (ring and state
//! tree genesis roots), a commitment, the nullifier sentinel and a state root after one insert.
//! Pinned asserts fail if any value drifts.
//! Run: cargo test --release --test pq_w24_kat_dump -- --nocapture

use p3_field::{AbstractField, PrimeField32};
use sha2::{Digest, Sha256};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, pend_out, perm_block, Consts24, Word12, W2, ZERO12};

/// Formats a 12-limb word as 96 hex chars, each limb as big-endian u32.
fn hexw(w: &Word12) -> String {
    w.iter().map(|l| format!("{:08x}", l.as_canonical_u32())).collect()
}

#[test]
fn dump_w24_kats() {
    let c = Consts24::frozen();

    let mut bytes = Vec::new();
    for k in 0..4 { for i in 0..W2 { bytes.extend_from_slice(&c.beg[k][i].as_canonical_u32().to_le_bytes()); } }
    for k in 0..23 { bytes.extend_from_slice(&c.part[k].as_canonical_u32().to_le_bytes()); }
    for k in 0..4 { for i in 0..W2 { bytes.extend_from_slice(&c.end[k][i].as_canonical_u32().to_le_bytes()); } }
    assert_eq!(bytes.len(), 215 * 4, "215 constants × 4 bytes = 860");
    let pd: String = Sha256::digest(&bytes).iter().map(|b| format!("{:02x}", b)).collect();

    let mut a = ZERO12; a[0] = F::one();
    let mut b = ZERO12; b[0] = F::from_canonical_u32(2);
    let htwo_12 = hash_two_n12(&c, &a, &b);

    let mut z = ZERO12;
    let mut ladder: Vec<(usize, String)> = Vec::new();
    for k in 1..=30usize {
        z = hash_two_n12(&c, &z, &z);
        if [1usize, 5, 7, 15, 30].contains(&k) {
            ladder.push((k, hexw(&z)));
        }
    }

    let (blk, _) = perm_block(&c, &[F::zero(); W2]);
    let perm_zero: String = (0..W2).map(|i| format!("{:08x}", blk[pend_out(i)].as_canonical_u32())).collect();

    let mut owner = ZERO12;
    owner[0] = F::from_canonical_u32(7);
    let cc = specie_prover::hash::commitment_of_12(&c, 1_000_000, &owner, &ZERO12);

    let z1 = hash_two_n12(&c, &ZERO12, &ZERO12);
    let nf_sentinel = hash_two_n12(&c, &ZERO12, &z1);

    let mut tree = specie_prover::indexed_tree_w24::IndexedTree::with_depth(c.clone(), 30);
    tree.insert_at(0, cc);
    let root_after = tree.root();

    println!("\n==== width-24 (372-bit) mainnet consensus KATs ====");
    println!("PD_24 (SHA-256 over 215 round constants, 860 bytes) = {pd}");
    println!("htwo_n12([1,0^11],[2,0^11]) = {}", hexw(&htwo_12));
    for (k, v) in &ladder {
        let tag = match k {
            7 => "   (Q_genesis, empty depth-7 ring)",
            30 => "   (R_genesis, empty depth-30 state tree)",
            _ => "",
        };
        println!("z_{k:<2}                       = {v}{tag}");
    }
    println!("perm_block(0^24) [24 lanes] = {perm_zero}");
    println!("C(10^6,[7,0^11],0)          = {}", hexw(&cc));
    println!("nullifier sentinel h2(0,z_1)= {}", hexw(&nf_sentinel));
    println!("state root after insert@0   = {}", hexw(&root_after));
    println!();

    let z = |k: usize| ladder.iter().find(|(kk, _)| *kk == k).map(|(_, v)| v.as_str()).unwrap();
    assert_eq!(pd, "3e655afa2a31236862dc2b12444a5e9fcf5e723a65cc0d8020503d5536d583a8", "PD_24 drift");
    assert_eq!(hexw(&htwo_12), "738c3c9810be77c517b471a22b34e17b52ac11585331683d042c98126e6683736411fc5a0168ba32427cb2b8384d174b", "htwo_n12 KAT drift");
    assert_eq!(z(1), "7e0a11c67e77534f1b899de45a4b1e9a2dd6de4f1d0c957e01a366ed1dc623b2499f177f313f4e4e576f0d174d861b49", "z_1 drift");
    assert_eq!(z(5), "55647c00428450e970a266350f6801ac519768bd3691bd315eff815667af81c408e50bb127cc1bc73d723476502a0ae8", "z_5 drift");
    assert_eq!(z(7), "1d28153b5047aff754fcddb173f4f6ee1e155572400114ab73a774bc2af3821d26b33ae452aed7b87986b95e5487f09d", "Q_genesis (z_7) drift");
    assert_eq!(z(15), "1ed8c0bd007a169672e537962fbd004f1e6232b147da248d2cc1e812471fc8a62b5aa0481050551b0a30c0ec2491623d", "z_15 drift");
    assert_eq!(z(30), "0b0d385d50091c12003c74d130a81da81614843263228c4e42d42ae64908ac2f5fc32e7b371ab14f0c2abd9e34b2270d", "R_genesis (z_30) drift");
    assert_eq!(hexw(&cc), "3cce10e4746d7737507d64802ed69c5077ceb37365dc18447222f5032979ebb41dfc0e6a504ffdd32b3cec5f18dad46c", "C(10^6,[7,0^11],0) drift");
    assert_eq!(hexw(&nf_sentinel), "391386b0473e8bcd0873e002052bc5d008aa3cfb082453997ba48a4c611e50ac6cfc401d083d759106ba31df0d317a58", "nullifier sentinel drift");
    assert_eq!(hexw(&root_after), "15bfd7d8718277ae6ea54ef8640fda3253f04ef60deb9f5d20bfaacc31a9f2190ec4921112ce465e59ab94f1406ade84", "state root after insert@0 drift");
}
