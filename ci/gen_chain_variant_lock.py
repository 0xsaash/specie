#!/usr/bin/env python3
"""Generate the bridge-lock chain producer from the bridge-register producer by anchored edits.

Writes prover/validity/tests/tier1_chain_lock_produce.rs: the register chain plus block 131, a
v2 BRIDGE_LOCK of the coin created by block 130's register output. The height-2 coin cannot be
spent because its owner has no known key and changing it would alter block 2 and the whole
shared prefix. So block 130's single output is paid to a second signing identity (another leaf
of the same XMSS tree), and block 131 spends it. Blocks 0..129 stay shared with the baseline and
the register chain. Every edit asserts its anchor occurs exactly once; the register producer is
not modified.
usage: gen_chain_variant_lock.py [repo root]
"""
import pathlib, sys



R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
src = (R / "prover/validity/tests/tier1_chain_register_produce.rs").read_text()
s = src


def one(old, new):
    global s
    assert s.count(old) == 1, (old[:90], s.count(old))
    s = s.replace(old, new)


one(r'''//! **REGISTER VARIANT OF THE 131-BLOCK CHAIN: the tip transaction is a v3 BRIDGE_REGISTER.**''',
    r'''//! **lock variant: the register chain (block 130 = a v3 BRIDGE_REGISTER) PLUS block 131 = a v2 BRIDGE_LOCK.**
//!
//! GENERATED from `tier1_chain_register_produce.rs` by `ci/gen_chain_variant_lock.py`; writes to its OWN output
//! (`formal/kat/chain131_lock_vectors.json`, 132 headers). Heights 0 to 129 are reproduced from the baseline (nonces reused, ids
//! re-checked). Block 130 is the register variant's register with ONE change: its single output is paid to a second signing identity (leaf `LOCK_LEAF`),
//! because the coin block 131 spends must be one this file can sign for (the height-2 coin matures into the state at 130 and is spendable
//! at 131, but its owner has no known key and changing it would change block 2). Block 131 locks `A_LOCK` of that output to the chain
//! block 130 registered: one input (the register's output, spendable at 131), ONE floating change output, the lock fields on the wire,
//! the reserve credited, the header's `bridge_root` carrying the post-lock registry and the op-3 digest, the op table carrying the op-3
//! leaf at the lock tx's own position, and the coinbase paying `emission + sec_fee(131, input)`. Block 131 also matures height 3's
//! coinbase.
//!
//! register variant DOC FOLLOWS.
//!
//! **REGISTER VARIANT OF THE 131-BLOCK CHAIN: the tip transaction is a v3 BRIDGE_REGISTER.**''')

one("use specie_prover::state_machine::{emission, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS};",
    "use specie_prover::state_machine::{base_fee_next, block_load, emission, payload_vbytes, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, F_FEE, FLOOR};")
one("use specie_prover::exec_root::{OP_BRIDGE_REGISTER_INSERT, OP_COINBASE_INSERT, OP_INPUT_DELETE, OP_OUTPUT_INSERT};",
    "use specie_prover::exec_root::{OP_BRIDGE_LOCK_RESERVE, OP_BRIDGE_REGISTER_INSERT, OP_COINBASE_INSERT, OP_INPUT_DELETE, OP_OUTPUT_INSERT};")

one("const SPEND_LEAF: u32 = 4_242;\n",
    r'''const SPEND_LEAF: u32 = 4_242;
/// the lock block (lock variant)
const LOCK_H: u64 = 131;
/// the one-time leaf the LOCK input is signed at: the owner of block 130's register output
const LOCK_LEAF: u32 = 4_243;
/// the amount the lock moves into the chain's reserve (a legal a_lock: >= F_FEE + FLOOR, <= A_MAX)
const A_LOCK: u64 = 10_000_000;
''')

one("fn w48(w: &Word12) -> [u8; ROOT_LEN] {",
    r'''/// the child's base fee. The fixture's own `base_fee_for_child` prices a COINBASE-ONLY parent; block 131's parent (130) carries one
/// v3 transaction, so its occupancy and load are the tx-bearing ones (the same two functions the consensus rule reads).
fn child_base_fee(parent_base_fee: u64, parent_height: u64, parent_cb_outs: u64) -> u64 {
    if parent_height == TIP {
        base_fee_next(parent_base_fee,
                      payload_vbytes(1, [(tx_wire::TX_VERSION_V3, 1usize, 1usize)], 0),
                      block_load(1, 1, 1, 0, 1, 0))
    } else {
        fixture_fee::base_fee_for_child(parent_base_fee, parent_cb_outs)
    }
}

fn w48(w: &Word12) -> [u8; ROOT_LEN] {''')

one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_register_vectors.SMOKE.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain131_lock_vectors.SMOKE.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_register_vectors.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain131_lock_vectors.json")')
one("fn chain_to_tip_is_built_and_checked_by_one_run()", "fn chain_to_height_131_is_built_and_checked_by_one_run()")
one('#[ignore = "mines 131 blocks at the anchor difficulty; run explicitly to regenerate the chain fixture"]',
    '#[ignore = "mines 132 blocks at the anchor difficulty (131 reused with SPECIE_REUSE_NONCES); run explicitly to regenerate the lock chain fixture"]')

one('''    assert_ne!(spend_leaf_hash, spend_owner, "the tree layer must do work");
''', r'''    assert_ne!(spend_leaf_hash, spend_owner, "the tree layer must do work");
    // the SECOND one-time leaf, fixed before the coin it will spend exists (block 130's register output)
    let (lock_leaf_hash, lock_owner) = root_of(&c, &sk_seed, &kp_tree, LOCK_LEAF, &auth);
    assert_ne!(lock_owner, spend_owner, "the lock identity is a different owner from the register's input owner");
''')

one('''    let mut tip_reg_js: Option<String> = None;
''', r'''    let mut tip_reg_js: Option<String> = None;
    // what block 131 needs from block 130 (the registry, the chain id, the nullifier root) and what it hands the export
    let mut chain_registry: Option<Registry> = None;
    let mut chain_cid: Option<Word12> = None;
    let mut chain_nul_root: Word12 = exec_empty;
    let mut lock_bridge_root: Word12 = bridge_empty;
    let mut lock_out: Option<(u64, Word12, Word12)> = None;
    let mut lock_dig: Option<Word12> = None;
    let mut lock_js_prefix: Option<String> = None;
    let mut lock_js: Option<String> = None;
''')

one("    for h in 1..=tip {\n", "    for h in 1..=LOCK_H {\n")

one('''        assert_eq!(parent_body.len() as u64,
                   fixture_fee::body_len(parent_cb_outs) + 4 * parent_matured,
                   "the parent body IS the occupancy metric plus the placement overhead the metric excludes");''',
    r'''        let parent_txs_placement: u64 = if parent_height == TIP { 4 * (1 + 1) } else { 0 };
        let parent_occupancy: u64 = if parent_height == TIP {
            payload_vbytes(1, [(tx_wire::TX_VERSION_V3, 1usize, 1usize)], 0)
        } else {
            fixture_fee::occupancy(parent_cb_outs)
        };
        assert_eq!(parent_body.len() as u64,
                   parent_occupancy + 4 + 4 * parent_matured + parent_txs_placement,
                   "the parent body IS the occupancy metric plus the placement overhead the metric excludes");''')

one('''                realized_fee(fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs),
                             vsize(tx_wire::TX_VERSION_V3, 1, 1)),
                sec_fee(h, sum_in),
            )
        } else {
            (0, 0)
        };''', r'''                realized_fee(child_base_fee(parent_hdr.base_fee, parent_height, parent_cb_outs),
                             vsize(tx_wire::TX_VERSION_V3, 1, 1)),
                sec_fee(h, sum_in),
            )
        } else if h == LOCK_H {
            // the lock spends block 130's register output
            let sum_in = spend_outs[0].0;
            (
                realized_fee(child_base_fee(parent_hdr.base_fee, parent_height, parent_cb_outs),
                             vsize(tx_wire::TX_VERSION_V2, 1, 1)),
                sec_fee(h, sum_in),
            )
        } else {
            (0, 0)
        };''')

one("            let o0_owner = owner_at(1_000 + h);\n", "            let o0_owner = lock_owner; // block 131 spends this coin, so it must be signable\n")
one('''            assert_ne!(tip_bridge_root, bridge_empty, "the tip's bridge root must differ from the empty one");
''', r'''            assert_ne!(tip_bridge_root, bridge_empty, "the tip's bridge root must differ from the empty one");
            chain_registry = Some(registry.clone());
            chain_cid = Some(cid);
            chain_nul_root = nul_root;
''')

one('''        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------
''', r'''        if h == LOCK_H {
            let registry = chain_registry.as_mut().expect("block 130 registered the chain");
            let cid = chain_cid.expect("the registered chain id");
            let (in_amount, in_owner, in_salt) = spend_outs[0];
            assert_eq!(in_owner, lock_owner, "the lock's input is the register's output, owned by the lock identity");
            let in_cm = commitment_of_12(&c, in_amount, &in_owner, &in_salt);
            // the state ENTERING 131 holds block 130's output (outputs enter the state at once; only a coinbase waits)
            let in_slot = slot_of(&st, &in_cm);
            let lock_fee = tip_realized_fee;
            let lock_sec = tip_sec_fee;
            assert_eq!(lock_sec, sec_fee(h, in_amount), "the security fee this block's coinbase was paid is the one the lock owes");
            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + lock_sec, "Sigma-cb must be emission(height) + Sigma sec_fee");
            let a_lock = A_LOCK;
            assert!(a_lock >= F_FEE + FLOOR && a_lock <= specie_prover::hash::A_MAX, "a legal a_lock");
            assert!(in_amount > a_lock + lock_fee + lock_sec, "the input must cover the lock, the congestion fee and the security fee");
            // ONE floating change output; the lock itself is NOT an output: it credits the reserve
            let out0 = in_amount - a_lock - lock_fee - lock_sec;
            assert!(out0 > 0, "the single change output must carry a real amount");
            assert_eq!(in_amount - out0 - a_lock, lock_fee + lock_sec,
                       "Sigma-in minus Sigma-out minus a_lock must be exactly congestion + security");
            let o_owner = owner_at(1_000 + h);
            let o_salt = coinbase_salt_12(&c, 1_000 + h, 0);
            lock_out = Some((out0, o_owner, o_salt));
            state_txs.push(StTx {
                inputs: vec![in_cm],
                outputs: vec![commitment_of_12(&c, out0, &o_owner, &o_salt)],
            });
            let lf = tx_wire::LockFields {
                chain_id: cid,
                a_lock,
                mint_selector: r.u32() % 1_000_000,
                dest: r.word(),
                nonce: r.word(),
            };
            let mint = lf.mint_commitment(&c);
            assert_ne!(mint, exec_empty, "the derived mint commitment is not the zero sentinel");

            // APPLY THE LOCK to the registry block 130 produced: op-3 credits the chain's reserve, touches nothing in S
            let reg_root_before = registry.root(&c);
            let bal_before = registry.balance(&cid);
            assert_eq!(bal_before, 0, "a freshly registered pool holds nothing");
            registry.credit(&cid, a_lock).expect("the reserve credit must be accepted for a registered chain");
            let reg_root_after = registry.root(&c);
            assert_ne!(reg_root_before, reg_root_after, "the registry must have moved (the reserve is part of the leaf)");
            assert_eq!(registry.balance(&cid), a_lock, "the reserve rose by exactly a_lock");
            assert_eq!(registry.anchor(&cid), Some((spend_anchor_of(&chain_cid_anchor), 0)).map(|_| registry.anchor(&cid).unwrap()),
                       "the anchor and mono are untouched by a credit");

            // the bridge-op digest of THIS block: the production fold over the lock tx's segments, cross-checked against the op-3 leaf
            // built from the exec-root's own definition (pair = h2(lock_word, mint_commitment))
            let segs = vec![
                Seg { op: Op::InputDeleteLock, amount: in_amount, owner: in_owner, salt: in_salt },
                Seg { op: Op::OutputInsert, amount: out0, owner: o_owner, salt: o_salt },
                Seg { op: Op::BridgeLock, amount: a_lock, owner: mint, salt: exec_empty },
            ];
            let bridge_op_digest = bridge_op_digest_of_slots(&c, &segs, &[], &[in_slot as u32, 0, 0]);
            let lock_leaf = exec_leaf_12_txbound(&c, OP_BRIDGE_LOCK_RESERVE, 1, 0,
                                                 &hash_two_n12(&c, &digest_w24::lock_word(a_lock), &mint));
            assert_eq!(bridge_op_digest, hash_two_n12(&c, &exec_empty, &lock_leaf),
                       "the circuit's bridge-op digest is the one-leaf fold of the op-3 leaf at tx_index 1");
            lock_bridge_root = bridge_root_12(&c, &reg_root_after, &chain_nul_root, &bridge_op_digest);
            assert_ne!(lock_bridge_root, tip_bridge_root, "the lock block's bridge root must move");

            let mut wtx = tx_wire::WireTx {
                version: tx_wire::TX_VERSION_V2,
                fee_max: lock_fee + lock_sec,
                expiry_height: LOCK_H + 10,
                inputs: vec![tx_wire::WireInput { amount: in_amount, owner: in_owner, salt: in_salt, idx: in_slot as u32, sig: Vec::new() }],
                outputs: vec![tx_wire::WireOutput { amount: out0, owner: o_owner, salt: o_salt, idx: 0 }],
                lock: Some(lf),
                reg_params: None,
            };
            let dig = tx_wire::dig(&c, &wtx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the lock digest must compute");
            lock_dig = Some(dig);
            let sig = xmss_sig::sign(&c, &sk_seed, &kp_tree, LOCK_LEAF, &dig, &auth);
            assert_eq!(xmss_sig::leaf_of(&c, &dig, &sig), lock_leaf_hash,
                       "the leaf recovered from the lock's signature is not the leaf fixed for the lock identity");
            assert!(xmss_sig::verify(&c, &lock_owner, &dig, &sig), "production's own verifier must accept the lock's signature");
            wtx.inputs[0].sig = xmss_sig::serialize(&sig);
            assert_eq!(tx_wire::deserialize(&wtx.serialize()).ok().as_ref(), Some(&wtx),
                       "the lock tx round-trips through the production parser");
            assert_eq!(tx_wire::fee_of(&wtx).expect("fee_of"), lock_fee + lock_sec,
                       "the wire surplus (sin - sout - a_lock) is exactly congestion + security");

            let digits = digest_w24::message_digits(&c, &dig);
            let words = digest_w24::expand_seed_to_message(&c, &dig);
            lock_js_prefix = Some(format!(
                "{{\n    \"in_slot\": {},\n    \"in_amount\": {},\n    \"in_owner\": {},\n    \"in_salt\": {},\n    \
                 \"a_lock\": {},\n    \"fee\": {},\n    \"sec_fee\": {},\n    \"fee_max\": {},\n    \"expiry\": {},\n    \
                 \"chain_id\": {},\n    \"mint_selector\": {},\n    \"dest\": {},\n    \"nonce\": {},\n    \"mint_commitment\": {},\n    \
                 \"change\": {{\"amount\":{},\"owner\":{},\"salt\":{}}},\n    \
                 \"digest\": {},\n    \"leaf_index\": {},\n    \"tx_index\": 1,\n    \"op_type\": {},\n    \
                 \"state_entering\": [[{}, {}]],\n    \
                 \"registry_root_before\": {},\n    \"registry_root_after\": {},\n    \"nullifier_root\": {},\n    \
                 \"reserve_before\": {},\n    \"reserve_after\": {},\n    \
                 \"bridge_op_digest\": {},\n    \"bridge_root_before\": {},\n    \"bridge_root_after\": {},\n    \
                 \"witness\": {{\n      \"owner_root\": {},\n      \"seed\": {},\n      \"leaf\": {},\n      \"leaf_index\": {},\n      \
                 \"kp\": {},\n      \"kp_tree\": {},\n      \"digits\": {},\n      \"expansion_words\": {},\n      \
                 \"sigma\": [\n        {}\n      ],\n      \"auth\": [\n        {}\n      ]\n    }}",
                in_slot, in_amount, js_u64(&limbs(&in_owner)), js_u64(&limbs(&in_salt)),
                a_lock, lock_fee, lock_sec, lock_fee + lock_sec, LOCK_H + 10,
                js_u64(&limbs(&cid)), lf.mint_selector, js_u64(&limbs(&lf.dest)), js_u64(&limbs(&lf.nonce)), js_u64(&limbs(&mint)),
                out0, js_u64(&limbs(&o_owner)), js_u64(&limbs(&o_salt)),
                js_u64(&limbs(&dig)), LOCK_LEAF, OP_BRIDGE_LOCK_RESERVE,
                in_slot, js_u64(&limbs(&in_cm)),
                js_u64(&limbs(&reg_root_before)), js_u64(&limbs(&reg_root_after)), js_u64(&limbs(&chain_nul_root)),
                bal_before, a_lock,
                js_u64(&limbs(&bridge_op_digest)), js_u64(&limbs(&tip_bridge_root)), js_u64(&limbs(&lock_bridge_root)),
                js_u64(&limbs(&lock_owner)), js_u64(&limbs(&dig)), js_u64(&limbs(&lock_leaf_hash)), LOCK_LEAF,
                js32(&sig.wots.kp.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
                js32(&sig.kp_tree.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
                js32(&digits),
                js32(&words.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
                jwords(&sig.wots.sigma), jwords(&sig.auth),
            ));
            wire_txs.push(wtx);
        }

        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------
''')

one('''        // the maturing coin's slot, READ from the allocator rather than assumed
''', r'''        if h == LOCK_H {
            let (amt, own, slt) = lock_out.expect("the lock's change output");
            let cm = commitment_of_12(&c, amt, &own, &slt);
            let a = slot_of(&st, &cm) as u32;
            wire_txs[0].outputs[0].idx = a;
            assert_eq!(wire_txs[0].outputs.len(), 1, "a v2 lock has exactly one output");
            assert_eq!(popped.len(), 1, "block 131 matures height 3's coinbase");
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot, "the output slot collides with the matured insert's: writtenSlots would repeat");
            let d2 = tx_wire::dig(&c, &wire_txs[0], specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest must still compute");
            assert_eq!(d2, lock_dig.expect("the lock digest"), "patching the output slot CHANGED dig: placement is not outside the digest");
            lock_js = Some(format!("{},\n    \"out_slot\": {}\n  }}", lock_js_prefix.take().expect("the lock record"), a));
        }

        // the maturing coin's slot, READ from the allocator rather than assumed
''')

one('''                ops.push((OP_BRIDGE_REGISTER_INSERT, (k + 1) as u32, 0, hash_two_n12(&c, &cid, &cid)));
            }
''', r'''                ops.push((OP_BRIDGE_REGISTER_INSERT, (k + 1) as u32, 0, hash_two_n12(&c, &cid, &cid)));
            }
            if let Some(l) = &t.lock {
                ops.push((OP_BRIDGE_LOCK_RESERVE, (k + 1) as u32, 0,
                          hash_two_n12(&c, &digest_w24::lock_word(l.a_lock), &l.mint_commitment(&c))));
            }
''')

one('''        let base_fee = fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs);
''', r'''        let base_fee = child_base_fee(parent_hdr.base_fee, parent_height, parent_cb_outs);
        if h == LOCK_H {
            assert_eq!(tip_realized_fee, realized_fee(base_fee, vsize(tx_wire::TX_VERSION_V2, 1, 1)),
                       "the lock's congestion fee is the header's own base fee priced at the v2 1-in/1-out vsize");
        }
''')

one("bridge_root: w48(&if h == TIP { tip_bridge_root } else { bridge_empty }),",
    "bridge_root: w48(&if h == LOCK_H { lock_bridge_root } else if h == tip { tip_bridge_root } else { bridge_empty }),")

one('assert_eq!(hdrs.len() as u64, tip + 1, "every height from 0 to {tip} is present");',
    'assert_eq!(hdrs.len() as u64, LOCK_H + 1, "every height from 0 to {LOCK_H} is present");')
one('assert_eq!(cb_coin.len(), tip as usize, "expected {} coinbase coins, got {}", tip, cb_coin.len());',
    'assert_eq!(cb_coin.len(), LOCK_H as usize, "expected {} coinbase coins, got {}", LOCK_H, cb_coin.len());')
one('assert_eq!(bodies.len(), (tip + 1) as usize, "expected {} bodies, got {}", tip + 1, bodies.len());',
    'assert_eq!(bodies.len(), (LOCK_H + 1) as usize, "expected {} bodies, got {}", LOCK_H + 1, bodies.len());')
one('assert_eq!(bodies[bodies.len() - 3].0, tip - 2, "the grandparent body is not height {}", tip - 2);',
    'assert_eq!(bodies[bodies.len() - 3].0, LOCK_H - 2, "the grandparent body is not height {}", LOCK_H - 2);')
one('assert_eq!(bodies[bodies.len() - 2].0, tip - 1, "the parent body is not height {}", tip - 1);',
    'assert_eq!(bodies[bodies.len() - 2].0, LOCK_H - 1, "the parent body is not height {}", LOCK_H - 1);')
one('assert_eq!(bodies[bodies.len() - 1].0, tip, "the tip body is not height {tip}");',
    'assert_eq!(bodies[bodies.len() - 1].0, LOCK_H, "the tip body is not height {LOCK_H}");')
one('''        if smoke() { "true" } else { "false" },
        tip,
''', '''        if smoke() { "true" } else { "false" },
        LOCK_H,
''')
one(r'''\"witness\": {},\n  \"register\": {}\n}}\n",''',
    r'''\"witness\": {},\n  \"register\": {},\n  \"lock\": {}\n}}\n",''')
one('''        tip_reg_js.expect("the tip registered a chain"),
    );''', '''        tip_reg_js.expect("block 130 registered a chain"),
        lock_js.expect("block 131 locked into the registered chain"),
    );''')
one('''eprintln!("wrote {} ({} headers, tip at height {tip}, ring depth {depth})",
              path.display(), hdrs.len());''',
    '''eprintln!("wrote {} ({} headers, tip at height {LOCK_H}, ring depth {depth})",
              path.display(), hdrs.len());''')

one('''            assert_eq!(registry.anchor(&cid), Some((spend_anchor_of(&chain_cid_anchor), 0)).map(|_| registry.anchor(&cid).unwrap()),
                       "the anchor and mono are untouched by a credit");
''', '''            assert_eq!(registry.anchor(&cid).map(|a| a.1), Some(0), "the mono is untouched by a credit");
''')

out = R / "prover/validity/tests/tier1_chain_lock_produce.rs"
out.write_text(s)
print("wrote", out, "-", s.count("\n"), "lines")
