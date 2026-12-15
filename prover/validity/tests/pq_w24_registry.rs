//! Width-24 bridge registry tests: 372-bit words made of 12 field limbs.
//! Checks the seeded genesis registry root, register splice with duplicate rejection, credit and debit
//! with underflow rejection, advance with non-monotone rejection, and that revert restores the root.
//! Also gates each registry AIR in circuit: an honest trace proves and verifies, and a perturbed
//! public input is unprovable.
//! Run with --release: debug check_constraints panics on the intentional soundness negatives.

use p3_field::AbstractField;
use p3_uni_stark::{check_constraints, prove, verify};

use specie_prover::air::{registry_leaf24 as rl, registry_transition24 as rt};
use specie_prover::config::make_config;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12, ZERO12};
use specie_prover::registry_w24::{
    hexw, leaf_hash, word_of, Entry, Registry, RegistryError, Undo, DEPTH,
};
mod common;

fn cw(t: u32) -> Word12 {
    core::array::from_fn(|i| F::new(t.wrapping_mul(2654435761).wrapping_add(i as u32)))
}
fn bits_of(index: u64) -> Vec<bool> {
    (0..DEPTH).map(|l| (index >> l) & 1 == 1).collect()
}

#[test]
fn pq_w24_registry_genesis_root() {
    let c = Consts24::frozen();
    let t = Registry::seeded();
    let root = t.root(&c);
    println!("\nwidth-24 registryRoot_genesis = {}\n", hexw(&root));

    let z = specie_prover::registry_w24::zero_ladder(&c);
    assert_ne!(root, z[DEPTH], "sentinel-seeded registry != empty-tree R_genesis");

    assert_eq!(
        hexw(&root),
        "7a975ed46dcd43d43676e0f57791b95a5801d12976e10b3a11398bfb35236c2d46e083be1fac7c610a7ffe583a7ba0ef",
        "width-24 registryRoot_genesis drift"
    );
}

#[test]
fn pq_w24_registry_register_splice() {
    let c = Consts24::frozen();
    let mut t = Registry::seeded();
    t.register(&word_of(10), &word_of(0xA0)).unwrap();
    t.register(&word_of(30), &word_of(0xB0)).unwrap();
    let r_before_interior = t.root(&c);
    t.register(&word_of(20), &word_of(0xC0)).unwrap();
    assert!(t.contains(&word_of(20)));
    assert!(!t.contains(&word_of(99)));
    assert_ne!(t.root(&c), r_before_interior, "the interior splice moved the root");

    let r = t.root(&c);
    assert_eq!(
        t.register(&word_of(10), &word_of(0xFF)),
        Err(RegistryError::DuplicateRegistration)
    );
    assert_eq!(t.root(&c), r, "a rejected duplicate leaves the root untouched");
}

#[test]
fn pq_w24_registry_credit_debit_underflow() {
    let c = Consts24::frozen();
    let _ = c;
    let mut t = Registry::seeded();
    t.register(&word_of(7), &word_of(0)).unwrap();
    t.credit(&word_of(7), 1000).unwrap();
    assert_eq!(t.balance(&word_of(7)), 1000);
    t.credit(&word_of(7), 500).unwrap();
    t.debit(&word_of(7), 300).unwrap();
    assert_eq!(t.balance(&word_of(7)), 1200);
    assert_eq!(t.balance(&word_of(9)), 0);
    assert_eq!(t.debit(&word_of(7), 5000), Err(RegistryError::ReserveUnderflow));
    assert_eq!(t.balance(&word_of(7)), 1200);
    assert_eq!(t.credit(&word_of(9), 1), Err(RegistryError::NotRegistered));
    assert_eq!(t.debit(&word_of(9), 1), Err(RegistryError::NotRegistered));
}

#[test]
fn pq_w24_registry_advance_monotone() {
    let c = Consts24::frozen();
    let _ = c;
    let mut t = Registry::seeded();
    t.register(&word_of(5), &word_of(0x10)).unwrap();
    assert_eq!(t.anchor(&word_of(5)), Some((word_of(0x10), 0)));
    t.advance(&word_of(5), &word_of(0x11), 3).unwrap();
    assert_eq!(t.anchor(&word_of(5)), Some((word_of(0x11), 3)));
    assert_eq!(t.advance(&word_of(5), &word_of(0x12), 3), Err(RegistryError::NonMonotone));
    assert_eq!(t.advance(&word_of(5), &word_of(0x12), 2), Err(RegistryError::NonMonotone));
    assert_eq!(t.anchor(&word_of(5)), Some((word_of(0x11), 3)));
    assert_eq!(t.advance(&word_of(8), &word_of(1), 1), Err(RegistryError::NotRegistered));
}

#[test]
fn pq_w24_registry_revert_root_exact() {
    let c = Consts24::frozen();
    let mut t = Registry::seeded();
    t.register(&word_of(10), &word_of(0xA0)).unwrap();
    t.register(&word_of(30), &word_of(0xB0)).unwrap();
    t.credit(&word_of(10), 1000).unwrap();
    let tip = t.root(&c);
    let cp = t.checkpoint();
    t.register(&word_of(20), &word_of(0xC0)).unwrap();
    t.credit(&word_of(30), 555).unwrap();
    t.advance(&word_of(10), &word_of(0xD0), 4).unwrap();
    assert_ne!(t.root(&c), tip);
    t.revert_to(cp);
    assert_eq!(t.root(&c), tip, "disconnect restores the exact prior registryRoot");
    assert!(!t.contains(&word_of(20)));
    assert_eq!(t.balance(&word_of(30)), 0);
    assert_eq!(t.anchor(&word_of(10)), Some((word_of(0xA0), 0)));
}

#[test]
fn pq_w24_registry_leaf_circuit_sound() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let air = rl::RegistryLeaf24Air { c: c.clone() };

    let chain_id = cw(1);
    let anchor_state = cw(2);
    let mono = 0x0001_2345u32;
    let balance = 0x0000_ABCD_1234_5678u64;
    let next_value = cw(3);
    let next_index = 7u32;

    let e = Entry { chain_id, anchor_state, mono, balance, next_value, next_index: next_index as u64 };
    let native = leaf_hash(&c, &e);
    let pis = rl::public_inputs(&c, &chain_id, &anchor_state, mono, balance, &next_value, next_index);
    assert_eq!(&pis[pis.len() - 12..], &native[..], "circuit leaf PI == native leaf_hash");

    let trace = rl::build_trace(&c, &chain_id, &anchor_state, mono, balance, &next_value, next_index, 2);
    let p = prove(&cfg, &air, trace.clone(), &pis);
    assert!(verify(&cfg, &air, &p, &pis).is_ok(), "honest registry leaf must verify");

    let rejects = |bad: &Vec<F>| common::constraint_rejects(&air, &trace, bad);
    let mut bad = pis.clone();
    *bad.last_mut().unwrap() += F::one();
    assert!(rejects(&bad), "tampered leaf PI must be rejected");

    let mut bad_bal = pis.clone();
    bad_bal[12 + 12 + 2] += F::one();
    assert!(rejects(&bad_bal), "tampered balance field must be rejected");

    let mut bad_anchor = pis.clone();
    bad_anchor[12] += F::one();
    assert!(rejects(&bad_anchor), "tampered anchor_state must be rejected");
}

#[test]
fn pq_w24_registry_transition_circuit_sound() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let air = rt::RegistryTransition24Air { c: c.clone() };

    let mut reg = Registry::seeded();
    let (a, b, cc) = (cw(10), cw(20), cw(30));
    let ia = reg.register(&a, &cw(1)).unwrap();
    reg.register(&b, &cw(2)).unwrap();
    reg.register(&cc, &cw(3)).unwrap();
    reg.credit(&a, 100_000).unwrap();

    let old_root = reg.root(&c);
    let leaf_old = leaf_hash(&c, &reg.leaves[&ia]);
    let path = reg.path(&c, ia);
    let bits = bits_of(ia);
    assert_eq!(path.len(), DEPTH);

    reg.credit(&a, 50_000).unwrap();
    let new_root = reg.root(&c);
    let leaf_new = leaf_hash(&c, &reg.leaves[&ia]);
    assert_ne!(leaf_old, leaf_new, "the update changed A's leaf");

    let (o, n) = rt::roots(&c, &leaf_old, &leaf_new, &path, &bits);
    assert_eq!(o, old_root, "old fold == real registryRoot(before)");
    assert_eq!(n, new_root, "new fold == real registryRoot(after)");

    let pis = rt::public_inputs(&leaf_old, &leaf_new, &old_root, &new_root, &bits);
    let trace = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
    let p = prove(&cfg, &air, trace.clone(), &pis);
    assert!(verify(&cfg, &air, &p, &pis).is_ok(), "honest registry update fold must verify");

    let rejects = |bad: &Vec<F>| common::constraint_rejects(&air, &trace, bad);
    let mut bad = pis.clone();
    bad[3 * 12] += F::one();
    assert!(rejects(&bad), "tampered new_root must be rejected");

    let mut bad2 = pis.clone();
    bad2[2 * 12] += F::one();
    assert!(rejects(&bad2), "tampered old_root must be rejected");

    let wrong = rt::public_inputs(&cw(99), &leaf_new, &old_root, &new_root, &bits);
    assert!(rejects(&wrong), "wrong leaf_old must be rejected");

    {
        const CNT_COL: usize = 1;
        let interior = 10usize;
        let mut t = rt::build_trace(&c, &leaf_old, &leaf_new, &path, &bits);
        t.values[interior * rt::WIDTH + CNT_COL] += F::one();
        common::assert_constraint_rejected(
            "interior cnt corruption must be rejected (fold-length accumulator constraint)",
            common::constraint_outcome(&air, &t, &pis),
        );
    }
}

#[test]
fn pq_w24_registry_register_splice_circuit() {
    let c = Consts24::frozen();
    let cfg = make_config();
    let air = rt::RegistryTransition24Air { c: c.clone() };

    let mut reg = Registry::seeded();
    reg.register(&cw(100), &cw(1)).unwrap();
    reg.register(&cw(300), &cw(2)).unwrap();
    reg.register(&cw(500), &cw(3)).unwrap();

    let pre = reg.clone();
    let pre_root = pre.root(&c);
    let x = cw(400);
    let ag = cw(7);
    let j = reg.register(&x, &ag).unwrap();
    let post_root = reg.root(&c);

    let (low_index, low_prev_next_index, low_prev_next_value) = match reg.journal.last().unwrap() {
        Undo::Register { new_index, low_index, low_prev_next_index, low_prev_next_value } => {
            assert_eq!(*new_index, j);
            (*low_index, *low_prev_next_index, *low_prev_next_value)
        }
        _ => panic!("expected a Register undo"),
    };

    let l_old = pre.leaves[&low_index].clone();
    let l_new = reg.leaves[&low_index].clone();
    let n = reg.leaves[&j].clone();
    assert_eq!(n.next_index, low_prev_next_index, "N takes L's old next_index");
    assert_eq!(n.next_value, low_prev_next_value, "N takes L's old next_value");

    let leaf_l_old = leaf_hash(&c, &l_old);
    let leaf_l_new = leaf_hash(&c, &l_new);
    let leaf_n = leaf_hash(&c, &n);

    let path_l = pre.path(&c, low_index);
    let bits_l = bits_of(low_index);
    let (t1_old, r1) = rt::roots(&c, &leaf_l_old, &leaf_l_new, &path_l, &bits_l);
    assert_eq!(t1_old, pre_root, "folds L_old to the real pre_root");

    let mut mid = pre.clone();
    *mid.leaves.get_mut(&low_index).unwrap() = l_new.clone();
    assert_eq!(mid.root(&c), r1, "== the real registryRoot after the L repoint");

    let path_j = mid.path(&c, j);
    let bits_j = bits_of(j);
    let (t2_old, t2_new) = rt::roots(&c, &ZERO12, &leaf_n, &path_j, &bits_j);
    assert_eq!(t2_old, r1, "folds EMPTY to R1 (index j was vacant)");
    assert_eq!(t2_new, post_root, "reaches the real post_root");

    let pis1 = rt::public_inputs(&leaf_l_old, &leaf_l_new, &pre_root, &r1, &bits_l);
    let pis2 = rt::public_inputs(&ZERO12, &leaf_n, &r1, &post_root, &bits_j);
    let trace2 = rt::build_trace(&c, &ZERO12, &leaf_n, &path_j, &bits_j);
    let p1 = prove(&cfg, &air, rt::build_trace(&c, &leaf_l_old, &leaf_l_new, &path_l, &bits_l), &pis1);
    let p2 = prove(&cfg, &air, trace2.clone(), &pis2);
    assert!(verify(&cfg, &air, &p1, &pis1).is_ok(), "(low-leaf repoint) must verify");
    assert!(verify(&cfg, &air, &p2, &pis2).is_ok(), "(new-leaf insert) must verify");

    assert_eq!(&pis1[36..48], &pis2[24..36], "chains T1.new_root -> T2.old_root");

    let mut bad = pis2.clone();
    bad[36] += F::one();
    let rejected = common::constraint_rejects(&air, &trace2, &bad);
    assert!(rejected, "forged post_root must be rejected");
}
