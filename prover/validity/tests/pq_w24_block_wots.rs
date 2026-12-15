//! Tests the combined block AIR with embedded WOTS+ signature verification (BlockWotsAir, width 24).
//! One proof composes the block state transition with the batched WOTS verify. Two welds bind them:
//! the block's owner digest equals the root set of the XMSS trees whose verified leaf keys signed,
//! and the block's message digest equals the batch's signed-message set.
//! Valid blocks verify; forged signatures, a wrong-leaf fold, a bare leaf as owner, and a varying
//! tree randomizer are unprovable. The negative controls are built so each fails for exactly one
//! reason, so they cannot pass vacuously. Run in release mode.

#![recursion_limit = "256"]
mod common;
use p3_field::AbstractField;
use p3_uni_stark::{prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed};
use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};

use specie_prover::air::block_tx24::{standalone_cb_salt, BlockAir, Op, Seg};
use specie_prover::air::block_wots24::{
    build_trace_wots, spend_owner_root_degenerate, xmss_root_from_leaf, BlockWotsAir,
};
use specie_prover::air::multi_wots_batch24 as mb;
use specie_prover::config::{make_config, V3Config};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{hash_two_n12, Consts24, Word12, ZERO12};
use specie_prover::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::wots_w24::{chain, endpoint, pk_tag, KpSeed, CHAINS};
use specie_prover::dummy_bridge_chain::valid_digits;

fn nd12(r: &mut SmallRng) -> Word12 {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}
fn leaf_pk(c: &Consts24, sigma: &[Word12; CHAINS], digits: &[u32; CHAINS], kp: &KpSeed) -> Word12 {
    let mut acc = ZERO12;
    for r in 0..CHAINS {
        let e = endpoint(c, &sigma[r], digits[r], kp, r as u32);
        acc = if r == 0 { e } else { hash_two_n12(c, &acc, &e) };
    }
    hash_two_n12(c, &acc, &pk_tag(kp))
}

fn owner_root(c: &Consts24, sigma: &[Word12; CHAINS], digits: &[u32; CHAINS], kp: &KpSeed) -> Word12 {
    spend_owner_root_degenerate(c, sigma, digits, kp)
}

/// Re-encodes the XMSS outer-digest accumulator after a hand repair of the auth-path region.
fn reencode_outer_digest(c: &Consts24, v: &mut [F], bind_row: usize) {
    use specie_prover::air::block_wots24::{WOTS_WIDTH, XMSS_BASE};
    use specie_prover::poseidon2_w24::{pend_out, perm_block, N2, PB2, W2};
    const A_OPERM_OFF: usize = 12 + 12 + 1 + 1 + 1 + 4 + W2 + PB2;
    const A_RSDL: usize = A_OPERM_OFF + PB2;
    const A_RSDP: usize = A_RSDL + N2;
    let forced = v.len() / WOTS_WIDTH;
    let mut acc = ZERO12;
    for row in 0..forced {
        let b = row * WOTS_WIDTH + XMSS_BASE;
        let outer_out: Word12 = core::array::from_fn(|i| v[b + A_OPERM_OFF + pend_out(i)]);
        v[b + A_RSDL..b + A_RSDL + N2].copy_from_slice(&acc);
        let mut rin = [F::zero(); W2];
        rin[..N2].copy_from_slice(&acc);
        rin[N2..].copy_from_slice(&outer_out);
        let (rp, rout) = perm_block(c, &rin);
        v[b + A_RSDP..b + A_RSDP + PB2].copy_from_slice(&rp);
        if row == bind_row {
            acc = rout;
        }
    }
}

#[test]
fn w24_sigs_native_block_verifies() {
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0x24_B0C5);

    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let digits = valid_digits(&mut r);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));
    let ed = owner_root(&c, &sigma, &digits, &kp);

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: ed, salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let sigmas = vec![sigma];
    let digits_v = vec![digits];
    let kps = vec![kp];

    let (trace, r_old, r_new) = build_trace_wots(&c, depth, emission, &segs, &sigmas, &digits_v, &kps);
    let n_tx = 1usize;
    let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx };
    let rows = core::cmp::max(segs.len() * (depth + 2), n_tx * mb::GROUP).next_power_of_two();
    let db = rows.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();

    let msgs = vec![mb::sig_message(&c, &digits)];
    let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    {
        use specie_prover::air::block_tx24::compact::pack_trace;
        use specie_prover::air::block_wots24::CompactBlockWotsAir;
        let compact = CompactBlockWotsAir(&air);
        let packed = pack_trace(&air.inner, trace.clone());
        assert_eq!(packed.width, 6274);
        let (data, key) = setup_preprocessed::<V3Config, _>(&cfg, &compact, db).unwrap();
        let proof = prove_with_preprocessed(&cfg, &compact, packed, &pis, Some(&data));
        assert!(verify_with_preprocessed(&cfg, &compact, &proof, &pis, Some(&key)).is_ok());
    }
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "valid sigs-native width-24 block (state transition + batched WOTS verify, welded) must verify"
    );

    let mut bad_sigma = sigmas[0];
    bad_sigma[0][0] += F::one();
    let (t2, _, _) = build_trace_wots(&c, depth, emission, &segs, &[bad_sigma], &digits_v, &kps);
    let p2 = prove_with_preprocessed(&cfg, &air, t2, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &p2, &pis, Some(&vk)).is_err(),
        "a forged signature must be UNPROVABLE (owner_digest != root_set)"
    );
}

/// One class verification key accepts blocks with any number of real spends up to the class size.
#[test]
fn w24_class_ceiling_any_load() {
    use specie_prover::air::block_wots24::{build_trace_wots_nreal, WOTS_WIDTH};
    use specie_prover::wots_w24::{keygen, sign};
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let class = 2usize;
    let a_in = 100u64;

    let mut ops = vec![Op::CoinbaseInsert];
    for _ in 0..class { ops.push(Op::InputDelete); ops.push(Op::OutputInsert); }
    let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: 1 + 2 * class, ops, economics: true, derive_emission: false, height: 0 }, n_tx: class };
    let rows = core::cmp::max((1 + 2 * class) * (depth + 2), class * mb::GROUP).next_power_of_two();
    let db = rows.trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();

    for n_real in [0usize, 1, 2] {
        let mut r = SmallRng::seed_from_u64(0x2400 + n_real as u64);
        let mut sigmas = Vec::new(); let mut digits = Vec::new(); let mut kps = Vec::new(); let mut owners = Vec::new();
        for _ in 0..class {
            let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
            let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
            let kpr = keygen(&c, sk, kp);
            let d = valid_digits(&mut r);
            let sg = sign(&c, &kpr, &d).sigma;
            owners.push(xmss_root_from_leaf(&c, &kpr.owner, 0, &[F::zero(); 4], &vec![ZERO12; specie_prover::xmss_w24::H]));
            sigmas.push(sg); digits.push(d); kps.push(kp);
        }
        let mut segs = vec![Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) }];
        for j in 0..class {
            if j < n_real {
                segs.push(Seg { op: Op::InputDelete, amount: a_in, owner: owners[j], salt: nd12(&mut r) });
                segs.push(Seg { op: Op::OutputInsert, amount: a_in - rfee, owner: nd12(&mut r), salt: nd12(&mut r) });
            } else {
                segs.push(Seg { op: Op::InputDelete, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
                segs.push(Seg { op: Op::OutputInsert, amount: 0, owner: nd12(&mut r), salt: nd12(&mut r) });
            }
        }
        let (trace, r_old, r_new) = build_trace_wots_nreal(&c, depth, emission, &segs, &sigmas, &digits, &kps, n_real, None);
        assert_eq!(trace.values.len() / WOTS_WIDTH, rows, "trace height == class VK height for n_real={n_real}");
        let msgs: Vec<Word12> = digits.iter().take(n_real).map(|d| mb::sig_message(&c, d)).collect();
        let active: Vec<bool> = segs.iter().enumerate().map(|(si, _)| si == 0 || (si - 1) / 2 < n_real).collect();
        let pis = specie_prover::air::block_tx24::public_inputs_msgs_active(&c, &r_old, &r_new, emission, &segs, &msgs, &active);
        let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
        assert!(verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
            "class={class} block with n_real={n_real} welded spends MUST verify against the single class VK");
    }
}

#[test]
fn w24_native_compress_pk_owner_spends_through_block() {
    use specie_prover::wots_w24::{keygen, sign, verify};
    let cfg = make_config();
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0x24_C0DE);

    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let kpr = keygen(&c, sk, kp);
    let digits = valid_digits(&mut r);
    let sig = sign(&c, &kpr, &digits);
    assert!(verify(&c, &kpr.owner, &sig, &digits), "native verify accepts the real owner");

    let zero_auth = vec![ZERO12; specie_prover::xmss_w24::H];
    let root_from_native = xmss_root_from_leaf(&c, &kpr.owner, 0, &[F::zero(); 4], &zero_auth);
    let root_from_sig = spend_owner_root_degenerate(&c, &sig.sigma, &digits, &sig.kp);
    assert_eq!(
        root_from_sig, root_from_native,
        "the circuit's XMSS LEAF must be the native wots_w24 compress_pk owner"
    );

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner: root_from_native, salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let (trace, r_old, r_new) = build_trace_wots(&c, depth, emission, &segs, &[sig.sigma], &[digits], &[sig.kp]);
    let air = BlockWotsAir { inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 }, n_tx: 1 };
    let db = core::cmp::max(segs.len() * (depth + 2), mb::GROUP).next_power_of_two().trailing_zeros() as usize;
    let (pd, vk) = setup_preprocessed::<V3Config, _>(&cfg, &air, db).unwrap();
    let msgs = vec![mb::sig_message(&c, &digits)];
    let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
    let proof = prove_with_preprocessed(&cfg, &air, trace, &pis, Some(&pd));
    assert!(
        verify_with_preprocessed(&cfg, &air, &proof, &pis, Some(&vk)).is_ok(),
        "a coin owned by the XMSS root above the REAL wots_w24 compress_pk leaf MUST spend through the block AIR"
    );
}

/// Leaf-binding negative control: a fold from a leaf other than the verified key is unprovable.
#[test]
fn w24_xmss_seam_leaf_pk_binding_is_not_vacuous() {
    use specie_prover::air::block_wots24::{
        fill_xmss_region, xmss_root_from_leaf, WOTS_WIDTH, XMSS_CONSTRAIN, XMSS_INLINE_PAD,
    };
    use specie_prover::xmss_w24::H;
    assert!(
        XMSS_CONSTRAIN && XMSS_INLINE_PAD != 0,
        "SEAM 1 cannot be validated with the inline XMSS constraints disabled \
         (XMSS_CONSTRAIN={XMSS_CONSTRAIN}, XMSS_INLINE_PAD={XMSS_INLINE_PAD})"
    );
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0x5eaa);
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));

    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let digits = valid_digits(&mut r);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));

    let real_leaf = leaf_pk(&c, &sigma, &digits, &kp);
    let mut wrong_leaf = real_leaf;
    wrong_leaf[0] += F::one();
    let zero_auth = vec![ZERO12; H];
    let kp_tree: specie_prover::xmss_w24::KpSeed = [F::zero(); 4];
    let owner_real = xmss_root_from_leaf(&c, &real_leaf, 0, &kp_tree, &zero_auth);
    let owner_wrong = xmss_root_from_leaf(&c, &wrong_leaf, 0, &kp_tree, &zero_auth);
    let (cb_owner, del_salt, out_owner, out_salt) =
        (nd12(&mut r), nd12(&mut r), nd12(&mut r), nd12(&mut r));
    let n_tx = 1usize;
    let msgs = vec![mb::sig_message(&c, &digits)];
    let bind_row = CHAINS + H - 1;
    let repaired = |owner: Word12, leaf: &Word12| -> common::Outcome {
        let segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: cb_owner, salt: standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: 100, owner, salt: del_salt },
            Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: out_owner, salt: out_salt },
        ];
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let air = BlockWotsAir {
            inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 },
            n_tx,
        };
        let (mut trace, r_old, r_new) =
            build_trace_wots(&c, depth, emission, &segs, &[sigma], &[digits], &[kp]);
        fill_xmss_region(&mut trace.values, WOTS_WIDTH, 0, &c, leaf, 0, &kp_tree, &zero_auth);
        reencode_outer_digest(&c, &mut trace.values, bind_row);
        let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_proves(
        "control: the same fill_xmss_region + outer-digest repair from the REAL leaf must prove",
        repaired(owner_real, &real_leaf),
    );
    common::assert_constraint_rejected(
        "a CONSISTENT fold starting from a leaf that no signature verifies to MUST be rejected — \
         without SEAM 1 a prover could prove tree membership of a key nobody signed with",
        repaired(owner_wrong, &wrong_leaf),
    );
}

/// Root-weld negative control: recording the bare leaf key as owner is unprovable.
#[test]
fn w24_xmss_root_weld_rejects_the_pre_seam2_owner() {
    use specie_prover::air::block_wots24::{XMSS_CONSTRAIN, XMSS_INLINE_PAD};
    assert!(
        XMSS_CONSTRAIN && XMSS_INLINE_PAD != 0,
        "SEAM 2 cannot be validated with the inline XMSS constraints disabled \
         (XMSS_CONSTRAIN={XMSS_CONSTRAIN}, XMSS_INLINE_PAD={XMSS_INLINE_PAD})"
    );

    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0x5EA_2);

    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let digits = valid_digits(&mut r);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));

    let leaf = leaf_pk(&c, &sigma, &digits, &kp);
    let root = owner_root(&c, &sigma, &digits, &kp);
    assert_ne!(leaf, root, "leaf and root must differ, or this control proves nothing");

    let n_tx = 1usize;
    let ops = vec![Op::CoinbaseInsert, Op::InputDelete, Op::OutputInsert];
    let air = BlockWotsAir {
        inner: BlockAir { c: c.clone(), depth, segs: 3, ops, economics: true, derive_emission: false, height: 0 },
        n_tx,
    };
    let msgs = vec![mb::sig_message(&c, &digits)];

    let cb_salt = standalone_cb_salt(&c, 0);
    let (cb_owner, del_salt, out_owner, out_salt) =
        (nd12(&mut r), nd12(&mut r), nd12(&mut r), nd12(&mut r));
    let mk = |owner: Word12| {
        vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: cb_owner, salt: cb_salt },
            Seg { op: Op::InputDelete, amount: 100, owner, salt: del_salt },
            Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: out_owner, salt: out_salt },
        ]
    };
    let attempt = |segs: &[Seg]| -> common::Outcome {
        let (trace, r_old, r_new) =
            build_trace_wots(&c, depth, emission, segs, &[sigma], &[digits], &[kp]);
        let pis = specie_prover::air::block_tx24::public_inputs_msgs(
            &c, &r_old, &r_new, emission, segs, &msgs,
        );
        common::constraint_outcome(&air, &trace, &pis)
    };

    common::assert_proves("the XMSS ROOT owner MUST spend — seam 2 positive", attempt(&mk(root)));
    common::assert_constraint_rejected(
        "the PRE-owner (compress_pk, the bare WOTS pk) MUST be rejected now that owner_digest \
         binds the ROOT-set — if this passes, the root weld is vacuous and the auth path proves nothing",
        attempt(&mk(leaf)),
    );
}

/// A tree randomizer that varies between fold levels is unprovable.
#[test]
fn w24_xmss_tree_kp_must_not_vary_across_the_fold() {
    use specie_prover::air::block_wots24::{WOTS_WIDTH, XMSS_BASE, XMSS_CONSTRAIN, XMSS_INLINE_PAD};
    use specie_prover::poseidon2_w24::{perm_block, N2, PB2, W2};
    assert!(
        XMSS_CONSTRAIN && XMSS_INLINE_PAD != 0,
        "cannot validate kp_tree constancy with the inline XMSS constraints disabled"
    );
    let c = Consts24::frozen();
    let mut r = SmallRng::seed_from_u64(0xC0FFEE);
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));

    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let digits = valid_digits(&mut r);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));

    const A_NODE: usize = 0;
    const A_SIB: usize = N2;
    const A_BIT: usize = A_SIB + N2;
    const A_GIDX: usize = A_BIT + 1;
    const A_PIDX: usize = A_GIDX + 1;
    const A_KPX: usize = A_PIDX + 1;
    const XKP: usize = 4;
    const A_IN: usize = A_KPX + XKP;
    const A_IPERM: usize = A_IN + W2;
    const A_OPERM: usize = A_IPERM + PB2;

    let write_fold = |v: &mut [F], leaf: &Word12, kpx_at: &dyn Fn(usize) -> specie_prover::xmss_w24::KpSeed| -> Word12 {
        let mut node = *leaf;
        for ht in 0..specie_prover::xmss_w24::H {
            let row = CHAINS + ht;
            let b = row * WOTS_WIDTH + XMSS_BASE;
            let sib = [F::zero(); N2];
            let kpx_ht = kpx_at(ht);
            let mut iin = [F::zero(); W2];
            iin[..N2].copy_from_slice(&node);
            iin[N2..].copy_from_slice(&sib);
            let (ip, iout) = perm_block(&c, &iin);
            let tw = specie_prover::xmss_w24::tree_tweak(&kpx_ht, ht as u32, 0);
            let mut oin = [F::zero(); W2];
            oin[..N2].copy_from_slice(&iout);
            oin[N2..].copy_from_slice(&tw);
            let (op, oout) = perm_block(&c, &oin);
            v[b + A_NODE..b + A_NODE + N2].copy_from_slice(&node);
            v[b + A_SIB..b + A_SIB + N2].copy_from_slice(&sib);
            v[b + A_BIT] = F::zero();
            v[b + A_GIDX] = F::zero();
            v[b + A_PIDX] = F::zero();
            v[b + A_KPX..b + A_KPX + XKP].copy_from_slice(&kpx_ht);
            v[b + A_IN..b + A_IN + W2].copy_from_slice(&iin);
            v[b + A_IPERM..b + A_IPERM + PB2].copy_from_slice(&ip);
            v[b + A_OPERM..b + A_OPERM + PB2].copy_from_slice(&op);
            node = oout;
        }
        node
    };
    let zero_kpx = |_ht: usize| -> specie_prover::xmss_w24::KpSeed { [F::zero(); 4] };
    let varying_kpx = |ht: usize| -> specie_prover::xmss_w24::KpSeed {
        core::array::from_fn(|i| F::new((ht as u32 + 1) * 7 + i as u32))
    };

    let leaf_pk = {
        let ends: [Word12; CHAINS] = core::array::from_fn(|i| {
            specie_prover::wots_w24::chain(&c, &sigma[i], &kp, i as u32, digits[i],
                                              specie_prover::wots_w24::L as u32)
        });
        specie_prover::wots_w24::compress_pk(&c, &ends, &kp)
    };
    let width = (CHAINS + specie_prover::xmss_w24::H) * WOTS_WIDTH;
    let honest_root = write_fold(&mut vec![F::zero(); width], &leaf_pk, &zero_kpx);
    let bogus_root = write_fold(&mut vec![F::zero(); width], &leaf_pk, &varying_kpx);
    let (cb_owner, del_salt, out_owner, out_salt) =
        (nd12(&mut r), nd12(&mut r), nd12(&mut r), nd12(&mut r));
    let n_tx = 1usize;
    let msgs = vec![mb::sig_message(&c, &digits)];
    let bind_row = CHAINS + specie_prover::xmss_w24::H - 1;
    let repaired = |owner: Word12, kpx_at: &dyn Fn(usize) -> specie_prover::xmss_w24::KpSeed| -> common::Outcome {
        let segs = vec![
            Seg { op: Op::CoinbaseInsert, amount: emission, owner: cb_owner, salt: standalone_cb_salt(&c, 0) },
            Seg { op: Op::InputDelete, amount: 100, owner, salt: del_salt },
            Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: out_owner, salt: out_salt },
        ];
        let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
        let air = BlockWotsAir {
            inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 },
            n_tx,
        };
        let (mut trace, r_old, r_new) =
            build_trace_wots(&c, depth, emission, &segs, &[sigma], &[digits], &[kp]);
        let _ = write_fold(&mut trace.values, &leaf_pk, kpx_at);
        reencode_outer_digest(&c, &mut trace.values, bind_row);
        let pis = specie_prover::air::block_tx24::public_inputs_msgs(&c, &r_old, &r_new, emission, &segs, &msgs);
        common::constraint_outcome(&air, &trace, &pis)
    };
    common::assert_proves(
        "control: the same fold writer with a constant kp_tree must prove",
        repaired(honest_root, &zero_kpx),
    );
    common::assert_constraint_rejected(
        "a SELF-CONSISTENT fold using a different kp_tree per level MUST be rejected — the wire carries \
         one kp_tree per signature and the native verifier applies it at every level",
        repaired(bogus_root, &varying_kpx),
    );
}

#[test]
fn w24_xmss_non_degenerate_auth_path_verifies_and_binds_position() {
    use specie_prover::air::block_wots24::{
        build_trace_wots_nreal, xmss_root_from_leaf, XmssWitness, XMSS_CONSTRAIN, XMSS_INLINE_PAD,
    };
    use specie_prover::xmss_w24::H;
    assert!(
        XMSS_CONSTRAIN && XMSS_INLINE_PAD != 0,
        "non-degenerate auth-path coverage is meaningless with the inline XMSS constraints disabled"
    );
    let c = Consts24::frozen();
    let depth = 14usize;
    let emission = 50u64;
    let rfee = realized_fee(BASE_FEE_GENESIS, vsize(1, 1, 1));
    let mut r = SmallRng::seed_from_u64(0xA47F_5AFE);

    let kp: KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let sk: [Word12; CHAINS] = core::array::from_fn(|_| nd12(&mut r));
    let digits = valid_digits(&mut r);
    let sigma: [Word12; CHAINS] = core::array::from_fn(|i| chain(&c, &sk[i], &kp, i as u32, 0, digits[i]));
    let leaf_pk = leaf_pk(&c, &sigma, &digits, &kp);

    let auth: Vec<Word12> = (0..H).map(|_| nd12(&mut r)).collect();
    let kp_tree: specie_prover::xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.random::<u32>() | 1));
    let leaf_index: u32 = 0b1011_0110_1001_101 & ((1u32 << H) - 1);
    assert_eq!(leaf_index & 1, 1, "the index must be odd or level 0 never swaps");

    let owner = xmss_root_from_leaf(&c, &leaf_pk, leaf_index, &kp_tree, &auth);

    let segs = vec![
        Seg { op: Op::CoinbaseInsert, amount: emission, owner: nd12(&mut r), salt: standalone_cb_salt(&c, 0) },
        Seg { op: Op::InputDelete, amount: 100, owner, salt: nd12(&mut r) },
        Seg { op: Op::OutputInsert, amount: 100 - rfee, owner: nd12(&mut r), salt: nd12(&mut r) },
    ];
    let ops: Vec<Op> = segs.iter().map(|s| s.op).collect();
    let n_tx = 1usize;
    let air = BlockWotsAir {
        inner: BlockAir { c: c.clone(), depth, segs: segs.len(), ops, economics: true, derive_emission: false, height: 0 },
        n_tx,
    };
    let msgs = vec![mb::sig_message(&c, &digits)];

    let attempt = |idx: u32| -> common::Outcome {
        let auths = vec![auth.clone()];
        let idxs = vec![idx];
        let kps_t = vec![kp_tree];
        let w = XmssWitness { auths: &auths, leaf_indices: &idxs, kps: &kps_t };
        let (trace, r_old, r_new) = build_trace_wots_nreal(
            &c, depth, emission, &segs, &[sigma], &[digits], &[kp], 1, Some(&w),
        );
        let pis = specie_prover::air::block_tx24::public_inputs_msgs(
            &c, &r_old, &r_new, emission, &segs, &msgs,
        );
        common::constraint_outcome(&air, &trace, &pis)
    };

    common::assert_proves("a REAL auth path at an odd index MUST verify in-circuit", attempt(leaf_index));
    common::assert_constraint_rejected(
        "the same auth path under a neighbouring leaf_index MUST be rejected — ordering and the \
         per-level tweak both bind position",
        attempt(leaf_index ^ 1),
    );
}
