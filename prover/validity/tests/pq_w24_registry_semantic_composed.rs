//! Width-24 registry composition test: balance and monotonic welds bound to the leaf transition.
//! The balance_weld24 and mono_advance24 welds are tied to the real leaf update through
//! registry_leaf24, which decodes a leaf into its balance and mono limbs, and registry_transition24,
//! the Merkle fold. With the welds composed, a registry over-credit is unprovable: decoded balances
//! are pinned to the leaves and the balance weld rejects bal_new != bal_old + a_lock.
//! Run with --release.

use p3_field::{AbstractField, PrimeField32};
use p3_uni_stark::{prove, verify};
use specie_prover::air::{balance_weld24 as bw, mono_advance24 as ma, registry_leaf24 as rl, registry_transition24 as rt};
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::registry_w24::{leaf_hash, Entry, Registry};

fn cw(b: u32) -> Word12 {
    core::array::from_fn(|i| F::from_canonical_u32(b + i as u32))
}
fn bits_of(index: u64) -> Vec<bool> {
    (0..specie_prover::registry_w24::DEPTH).map(|l| (index >> l) & 1 == 1).collect()
}

fn leaf_decode_verifies(c: &Consts24, e: &Entry) -> bool {
    let cfg = make_config();
    let air = rl::RegistryLeaf24Air { c: c.clone() };
    let pis = rl::public_inputs(c, &e.chain_id, &e.anchor_state, e.mono, e.balance, &e.next_value, e.next_index as u32);
    let trace = rl::build_trace(c, &e.chain_id, &e.anchor_state, e.mono, e.balance, &e.next_value, e.next_index as u32, 2);
    let p = prove(&cfg, &air, trace, &pis);
    verify(&cfg, &air, &p, &pis).is_ok()
}

fn balance_verifies(bal_old: u64, bal_new: u64, amount: u64, is_debit: bool) -> bool {
    let cfg = make_config();
    let air = bw::BalanceWeld24Air;
    let pis = bw::public_inputs(bal_old, bal_new, amount, is_debit);
    let trace = bw::build_trace(bal_old, bal_new, amount, is_debit, 2);
    verify(&cfg, &air, &prove(&cfg, &air, trace, &pis), &pis).is_ok()
}

#[test]
fn registry_credit_composition_closes_over_credit() {
    let c = Consts24::frozen();
    let a_lock = 50_000u64;

    let mut reg = Registry::seeded();
    let chain = cw(10);
    let ia = reg.register(&chain, &cw(1)).unwrap();
    reg.credit(&chain, 100_000).unwrap();
    let e_old = reg.leaves[&ia].clone();
    let old_root = reg.root(&c);
    let path = reg.path(&c, ia);
    let bits = bits_of(ia);

    let mut e_new = e_old.clone();
    e_new.balance = e_old.balance + a_lock;
    e_new.mono = e_old.mono + 1;
    let leaf_old = leaf_hash(&c, &e_old);
    let leaf_new = leaf_hash(&c, &e_new);

    assert!(leaf_decode_verifies(&c, &e_old), "leaf_old decodes to bal=100k, mono");
    assert!(leaf_decode_verifies(&c, &e_new), "leaf_new decodes to bal=150k, mono+1");
    assert!(balance_verifies(e_old.balance, e_new.balance, a_lock, false), "honest credit verifies");
    assert!(!balance_verifies(e_old.balance, e_old.balance + a_lock + 1_000_000_000_000, a_lock, false),
        "OVER-CREDIT (bal_new != bal_old + a_lock) is UNPROVABLE");
    let cfg = make_config();
    let ma_air = ma::MonoAdvance24Air;
    let ma_pis = ma::public_inputs(e_old.mono, e_new.mono);
    let ma_tr = ma::build_trace(e_old.mono, e_new.mono, 2);
    assert!(verify(&cfg, &ma_air, &prove(&cfg, &ma_air, ma_tr, &ma_pis), &ma_pis).is_ok(), "mono advance verifies");
    let rt_air = rt::RegistryTransition24Air { c: c.clone() };
    let (o, n) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
    assert_eq!(o, old_root, "leaf_old folds to the registry root");
    let rt_pis = rt::public_inputs(&leaf_old, &leaf_new, &o, &n, &bits);
    let rt_tr = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
    assert!(verify(&cfg, &rt_air, &prove(&cfg, &rt_air, rt_tr, &rt_pis), &rt_pis).is_ok(), "honest credit fold verifies");

    let _ = e_new;
}
