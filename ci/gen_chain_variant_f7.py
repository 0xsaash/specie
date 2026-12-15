#!/usr/bin/env python3
"""Generate the two-input-spend chain producer from the baseline producer by anchored edits.

Writes prover/validity/tests/tier1_chain_two_input_spend_produce.rs. The baseline chain (heights
0..130) is reproduced byte for byte and extended to height 261, whose last block is a v1 spend
with two inputs. Height 261 is the first block that can spend the coinbases of heights 131 and
132 (maturity 128, spendable one block later); the baseline's other coinbases belong to owners
with no known key, so the two inputs must be extension coinbases paid to two new signing
identities. Every edit asserts its anchor occurs exactly once; the baseline producer is not
modified.
usage: gen_chain_variant_f7.py [repo root]
"""
import pathlib, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent
src = (R / "prover/validity/tests/tier1_chain_produce.rs").read_text()
s = src


def one(old, new, n=1):
    global s
    assert s.count(old) == n, (old[:80], s.count(old))
    s = s.replace(old, new)


one("//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a",
    """//! **two-input-spend variant: the 131-block chain EXTENDED to height 261, whose last block is a 2-INPUT spend.**
//!
//! GENERATED from `tier1_chain_produce.rs` by `ci/gen_chain_variant_f7.py`; the baseline producer is untouched and this file writes to
//! its OWN output (`formal/kat/chain261_two_input_spend_vectors.json`). Heights 0 to 130 are REPRODUCED from the baseline (every nonce reused and
//! its header id re-checked against the baseline's recorded one), so the first 131 blocks are byte-identical:
//! `ci/check_chain_fixture_prefix.py --diverges-at 131` (the baseline length: a pure EXTENSION) is the mechanical proof.
//! Heights 131 to 261 are new, really mined. The coinbases of 131 and 132 are paid to two NEW signing identities (the baseline's other
//! coinbases belong to `owner_at(h)`, whose secret nobody holds), and block 261 = 132 + 129 is the first that can spend both: a v1
//! transaction with TWO inputs (each signed by its own owner over the one digest) and two outputs.
//!
//! BASELINE DOC FOLLOWS.
//!
//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a""")

one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.SMOKE.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain261_two_input_spend_vectors.SMOKE.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain261_two_input_spend_vectors.json")')

one(".filter(|_| ops.is_empty())", ".filter(|_| h <= TIP)")

one("use specie_prover::state_machine::{emission, sec_fee, BASE_FEE_GENESIS, FLOOR};",
    "use specie_prover::state_machine::{base_fee_next, block_load, emission, payload_vbytes, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, FLOOR};")

one("const SPEND_LEAF: u32 = 4_242;\n", """const SPEND_LEAF: u32 = 4_242;
/// the tip of the chain this variant is built on. The baseline derives its tip from the ring depth
/// (`let tip = maturity + 2`) and no longer makes it a constant; every variant pins its own, as all
/// six F-numbered producers do.
const TIP: u64 = 130;
/// the last block, the 2-input spend; its inputs are the coinbases of F7_A and F7_B, spendable from F7_A + 129 and F7_B + 129
const END: u64 = 261;
const F7_A: u64 = 131;
const F7_B: u64 = 132;
const F7_LEAF_A: u32 = 4_243;
const F7_LEAF_B: u32 = 4_244;
""")

one("fn hex(b: &[u8]) -> String {", """/// the child's base fee from the parent's fee, its coinbase-output count and its transactions' shapes (version, inputs, outputs). For
/// a coinbase-only parent this is `fixture_fee::base_fee_for_child` (asserted at every such height); the baseline helper cannot take a
/// parent that carries a transaction, which block 131 (parent 130) and block 262 would need.
fn child_base_fee(parent_base_fee: u64, n_cb: u64, txs: &[(u8, usize, usize)]) -> u64 {
    let occ = payload_vbytes(n_cb, txs.iter().copied(), 0);
    let ti: u64 = txs.iter().map(|t| t.1 as u64).sum();
    let to: u64 = txs.iter().map(|t| t.2 as u64).sum();
    base_fee_next(parent_base_fee, occ, block_load(n_cb, ti, to, 0, 0, 0))
}

/// the witness in the shape `gen_txsigkat.py` reads, for ONE input's signature over `dig`
fn witness_js(c: &Consts24, owner: &Word12, dig: &Word12, leaf_hash: &Word12, leaf: u32, sig: &xmss_sig::XmssSignature) -> String {
    let digits = digest_w24::message_digits(c, dig);
    let words = digest_w24::expand_seed_to_message(c, dig);
    format!(
        "{{\\n    \\"owner_root\\": {},\\n    \\"seed\\": {},\\n    \\"leaf\\": {},\\n    \\
         \\"leaf_index\\": {},\\n    \\"kp\\": {},\\n    \\"kp_tree\\": {},\\n    \\
         \\"digits\\": {},\\n    \\"expansion_words\\": {},\\n    \\
         \\"sigma\\": [\\n      {}\\n    ],\\n    \\"auth\\": [\\n      {}\\n    ]\\n  }}",
        js_u64(&limbs(owner)),
        js_u64(&limbs(dig)),
        js_u64(&limbs(leaf_hash)),
        leaf,
        js32(&sig.wots.kp.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js32(&sig.kp_tree.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        js32(&digits),
        js32(&words.iter().map(|x| x.as_canonical_u32()).collect::<Vec<_>>()),
        jwords(&sig.wots.sigma),
        jwords(&sig.auth),
    )
}

fn hex(b: &[u8]) -> String {""")

one("""    assert_ne!(spend_leaf_hash, spend_owner, "the tree layer must do work");
""", """    assert_ne!(spend_leaf_hash, spend_owner, "the tree layer must do work");
    // two further identities, drawn after the baseline's own three draws, so spend_owner is unchanged
    let f7_ids: Vec<(Word12, xmss_w24::KpSeed, u32, Vec<Word12>, Word12, Word12)> = [F7_LEAF_A, F7_LEAF_B]
        .iter()
        .map(|&leaf| {
            let sk: Word12 = r.word();
            let kp: xmss_w24::KpSeed = core::array::from_fn(|_| F::new(r.u32() % 2_130_706_433));
            let au: Vec<Word12> = (0..XMSS_H).map(|_| r.word()).collect();
            let (lh, ow) = root_of(&c, &sk, &kp, leaf, &au);
            assert_ne!(lh, ow, "the tree layer must do work");
            (sk, kp, leaf, au, lh, ow)
        })
        .collect();
    assert_ne!(f7_ids[0].5, f7_ids[1].5, "the two inputs have different owners");
    assert!(f7_ids[0].5 != spend_owner && f7_ids[1].5 != spend_owner);
""")

one("    let mut tip_dig_preplacement: Option<Word12> = None;\n", """    let mut tip_dig_preplacement: Option<Word12> = None;
    // state: per-height tx shapes (the fee rule reads the parent's), and the 2-input block's data
    let mut txs_by_height: Vec<Vec<(u8, usize, usize)>> = vec![vec![]];
    let mut f7_ring_entering: Vec<Vec<Word12>> = Vec::new();
    let mut f7_state_entering: Vec<(u64, Word12)> = Vec::new();
    let mut f7_in: Vec<(u64, u64, Word12, Word12, u32)> = Vec::new(); // (coin height, amount, owner, salt, slot)
    let mut f7_outs: Vec<(u64, Word12, Word12, u32)> = Vec::new(); // (amount, owner, salt, slot)
    let mut f7_tx: Option<tx_wire::WireTx> = None;
    let mut f7_sigs: Vec<xmss_sig::XmssSignature> = Vec::new();
    let mut f7_fee: u64 = 0;
    let mut f7_sec_fee: u64 = 0;
""")

one("    for h in 1..=tip {\n", "    for h in 1..=END {\n")

one("                fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs),\n",
    "                child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs),\n")
one("        let base_fee = fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs);\n",
    "        let base_fee = child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs);\n")
one("""        let parent_matured: u64 = matured_counts[parent_height as usize];
        assert_eq!(parent_body.len() as u64,
                   fixture_fee::body_len(parent_cb_outs) + 4 * parent_matured,
                   "the parent body IS the occupancy metric plus the placement overhead the metric excludes");
""", """        let parent_matured: u64 = matured_counts[parent_height as usize];
        let parent_txs: Vec<(u8, usize, usize)> = txs_by_height[parent_height as usize].clone();
        assert_eq!(parent_body.len() as u64,
                   payload_vbytes(parent_cb_outs, parent_txs.iter().copied(), 0) + 4 + 4 * parent_matured
                       + 4 * parent_txs.iter().map(|t| (t.1 + t.2) as u64).sum::<u64>(),
                   "the parent body IS the occupancy metric plus the placement overhead the metric excludes (matured count + slots, and one slot per tx input and output)");
        if parent_txs.is_empty() {
            assert_eq!(child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs),
                       fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs),
                       "for a coinbase-only parent the generalised fee helper IS the baseline's");
        }
""")

one("""        } else {
            (0, 0)
        };
""", """        } else if h == END {
            let sum_in = cb_coin[(F7_A - 1) as usize].0 + cb_coin[(F7_B - 1) as usize].0;
            (
                realized_fee(child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs), vsize(1, 2, 2)),
                sec_fee(h, sum_in),
            )
        } else {
            (0, 0)
        };
""")

one("        let owner = if h == 1 { spend_owner } else { owner_at(h) };\n",
    """        let owner = if h == 1 { spend_owner }
                    else if h == F7_A { f7_ids[0].5 }
                    else if h == F7_B { f7_ids[1].5 }
                    else { owner_at(h) };
""")

one("        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------\n",
"""        // ---- the TWO-INPUT spend at END ------------------------------------------------------------
        if h == END {
            for k in 0..ring.slots() {
                f7_ring_entering.push(ring.slot(k).to_vec());
            }
            let mut ins: Vec<tx_wire::WireInput> = Vec::new();
            let mut sum_in: u64 = 0;
            for (j, ch) in [F7_A, F7_B].iter().enumerate() {
                let (amt, own, slt) = cb_coin[(*ch - 1) as usize];
                assert_eq!(own, f7_ids[j].5, "input {j} is the coin its own identity can sign for");
                let cm = commitment_of_12(&c, amt, &own, &slt);
                // the coin must be LIVE in the state ENTERING this block: popped at ch + 128, spendable from ch + 129
                assert!(h >= *ch + 129, "the coinbase of {ch} is not spendable before {}", *ch + 129);
                let sl = slot_of(&st, &cm);
                f7_state_entering.push((sl, cm));
                f7_in.push((*ch, amt, own, slt, sl as u32));
                ins.push(tx_wire::WireInput { amount: amt, owner: own, salt: slt, idx: sl as u32, sig: Vec::new() });
                sum_in += amt;
            }
            assert_ne!(f7_in[0].4, f7_in[1].4, "the two inputs are DISTINCT live coins in distinct slots");
            assert_ne!(f7_state_entering[0].1, f7_state_entering[1].1, "two distinct commitments");
            f7_fee = tip_realized_fee;
            f7_sec_fee = tip_sec_fee;
            assert_eq!(f7_sec_fee, sec_fee(h, sum_in), "the security fee the coinbase was paid is the one this spend owes");
            assert_eq!(f7_fee, realized_fee(child_base_fee(parent_hdr.base_fee, parent_cb_outs, &parent_txs), vsize(1, 2, 2)),
                       "the congestion fee is production's realized_fee at the 2-in/2-out vsize");
            assert!(vsize(1, 2, 2) > specie_prover::state_machine::VSIZE_REF, "a 2-input tx is larger than the reference tx");
            assert!(sum_in > f7_fee + f7_sec_fee + 2 * FLOOR, "the inputs must cover both fees and two floors");
            let out0 = FLOOR;
            let out1 = sum_in - f7_fee - f7_sec_fee - out0;
            assert!(out1 >= FLOOR, "both outputs must clear the floor");
            assert_eq!(sum_in - (out0 + out1), f7_fee + f7_sec_fee,
                       "Sigma-in minus Sigma-out must be exactly the congestion fee plus the security fee");
            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + f7_sec_fee, "Sigma-cb must be emission(height) + Sigma sec_fee");
            let o0_owner = owner_at(1_000 + h);
            let o1_owner = owner_at(2_000 + h);
            let o0_salt = coinbase_salt_12(&c, 1_000 + h, 0);
            let o1_salt = coinbase_salt_12(&c, 2_000 + h, 1);
            f7_outs = vec![(out0, o0_owner, o0_salt, 0), (out1, o1_owner, o1_salt, 0)];
            state_txs.push(StTx {
                inputs: f7_state_entering.iter().map(|(_, cm)| *cm).collect(),
                outputs: vec![
                    commitment_of_12(&c, out0, &o0_owner, &o0_salt),
                    commitment_of_12(&c, out1, &o1_owner, &o1_salt),
                ],
            });
            let mut wtx = tx_wire::WireTx {
                version: 1,
                fee_max: f7_fee + f7_sec_fee,
                expiry_height: END + 10,
                inputs: ins,
                outputs: vec![
                    tx_wire::WireOutput { amount: out0, owner: o0_owner, salt: o0_salt, idx: 0 },
                    tx_wire::WireOutput { amount: out1, owner: o1_owner, salt: o1_salt, idx: 0 },
                ],
                lock: None,
                reg_params: None,
            };
            let dig = tx_wire::dig(&c, &wtx, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest computes");
            for (j, id) in f7_ids.iter().enumerate() {
                let sig = xmss_sig::sign(&c, &id.0, &id.1, id.2, &dig, &id.3);
                assert_eq!(xmss_sig::leaf_of(&c, &dig, &sig), id.4, "input {j}: the recovered leaf is the one fixed at its coinbase");
                assert!(xmss_sig::verify(&c, &id.5, &dig, &sig), "production's verifier must accept input {j}'s signature");
                wtx.inputs[j].sig = xmss_sig::serialize(&sig);
                f7_sigs.push(sig);
            }
            // each signature is over the SAME digest and does not verify under the OTHER input's owner
            assert!(!xmss_sig::verify(&c, &f7_ids[1].5, &dig, &f7_sigs[0]), "input 0's signature must not satisfy input 1's owner");
            assert!(!xmss_sig::verify(&c, &f7_ids[0].5, &dig, &f7_sigs[1]), "input 1's signature must not satisfy input 0's owner");
            f7_tx = Some(wtx.clone());
            wire_txs.push(wtx);
        }

        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------
""")

one("        // the maturing coin's slot, READ from the allocator rather than assumed\n",
"""        if h == END {
            let mut slots: Vec<u32> = Vec::new();
            for (j, (amt, own, slt, _)) in f7_outs.clone().iter().enumerate() {
                let cm = commitment_of_12(&c, *amt, own, slt);
                let sl = slot_of(&st, &cm) as u32;
                wire_txs[0].outputs[j].idx = sl;
                f7_outs[j].3 = sl;
                slots.push(sl);
            }
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert_ne!(slots[0], slots[1], "the allocator must give the two outputs DISTINCT slots");
            assert!(slots[0] != matured_slot && slots[1] != matured_slot,
                    "an output slot collides with the matured insert's: writtenSlots would repeat");
            let d2 = tx_wire::dig(&c, &wire_txs[0], specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("the digest must still compute");
            let want = tx_wire::dig(&c, f7_tx.as_ref().unwrap(), specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).unwrap();
            assert_eq!(d2, want, "patching the output slots CHANGED dig: placement is not outside the digest");
            for (j, id) in f7_ids.iter().enumerate() {
                assert!(xmss_sig::verify(&c, &id.5, &d2, &f7_sigs[j]), "input {j}'s signature still verifies after the placement patch");
            }
            f7_tx = Some(wire_txs[0].clone());
        }

        // the maturing coin's slot, READ from the allocator rather than assumed
""")

one("        matured_counts.push(matured_slots.len() as u64);\n",
    """        matured_counts.push(matured_slots.len() as u64);
        txs_by_height.push(wire_txs.iter().map(|t| (t.version, t.inputs.len(), t.outputs.len())).collect());
""")

one('assert_eq!(hdrs.len() as u64, tip + 1, "every height from 0 to {tip} is present");',
    'assert_eq!(hdrs.len() as u64, END + 1, "every height from 0 to {END} is present");')
one('assert_eq!(cb_coin.len(), tip as usize, "expected {} coinbase coins, got {}", tip, cb_coin.len());',
    'assert_eq!(cb_coin.len(), END as usize, "expected {} coinbase coins, got {}", END, cb_coin.len());')
one('assert_eq!(bodies.len(), (tip + 1) as usize, "expected {} bodies, got {}", tip + 1, bodies.len());',
    'assert_eq!(bodies.len(), (END + 1) as usize, "expected {} bodies, got {}", END + 1, bodies.len());')
one("bodies.len() - 3", "(TIP as usize) - 2", 3)
one("bodies.len() - 2", "(TIP as usize) - 1", 2)
one("bodies.len() - 1].0, tip,", "TIP as usize].0, TIP,")
one("hex(&bodies[bodies.len() - 1].1)", "hex(&bodies[TIP as usize].1)")
one("        tip,\n        hdr_js.join", "        END,\n        hdr_js.join")

one("""    let cb_js: Vec<String> = cb_commits.iter().map(|w| js_u64(&limbs(w))).collect();""",
"""    let cb_js: Vec<String> = cb_commits.iter().map(|w| js_u64(&limbs(w))).collect();
    // ---- export: the 2-input block (height END) ----
    let f7t = f7_tx.expect("block END carries the 2-input transaction");
    assert_eq!(f7t.inputs.len(), 2);
    let f7_dig = tx_wire::dig(&c, &f7t, specie_prover::signing_domain::Network::Mainnet.domain_limbs(0)).expect("f7 digest");
    let f7_in_js: Vec<String> = f7_in.iter().enumerate().map(|(j, (ch, amt, own, slt, sl))| format!(
        "{{\\"coin_height\\":{},\\"slot\\":{},\\"amount\\":{},\\"owner\\":{},\\"salt\\":{},\\"leaf_index\\":{}}}",
        ch, sl, amt, js_u64(&limbs(own)), js_u64(&limbs(slt)), f7_ids[j].2)).collect();
    let f7_out_js: Vec<String> = f7_outs.iter().map(|(a, o, sl, slot)| format!(
        "{{\\"amount\\":{},\\"owner\\":{},\\"salt\\":{},\\"slot\\":{}}}", a, js_u64(&limbs(o)), js_u64(&limbs(sl)), slot)).collect();
    let f7_ring_js: Vec<String> = f7_ring_entering.iter().map(|slot| {
        format!("[{}]", slot.iter().map(|w| js_u64(&limbs(w))).collect::<Vec<_>>().join(","))
    }).collect();
    let f7_wit_js: Vec<String> = f7_ids.iter().enumerate()
        .map(|(j, id)| witness_js(&c, &id.5, &f7_dig, &id.4, id.2, &f7_sigs[j])).collect();
    let f7_state_js: Vec<String> = f7_state_entering.iter()
        .map(|(sl, cm)| format!("[{}, {}]", sl, js_u64(&limbs(cm)))).collect();
    let f7_js = format!(
        "{{\\n    \\"height\\": {},\\n    \\"inputs\\": [{}],\\n    \\"outputs\\": [{}],\\n    \\"fee\\": {},\\n    \\"sec_fee\\": {},\\n    \\
         \\"fee_max\\": {},\\n    \\"expiry\\": {},\\n    \\"digest\\": {},\\n    \\"state_entering\\": [{}],\\n    \\
         \\"witnesses\\": [{}],\\n    \\"ring_entering\\": [\\n      {}\\n    ],\\n    \\
         \\"grandparent_body\\": \\"{}\\",\\n    \\"parent_body\\": \\"{}\\",\\n    \\"tip_body\\": \\"{}\\"\\n  }}",
        END, f7_in_js.join(","), f7_out_js.join(","), f7_fee, f7_sec_fee, f7_fee + f7_sec_fee, END + 10, js_u64(&limbs(&f7_dig)),
        f7_state_js.join(", "), f7_wit_js.join(","), f7_ring_js.join(",\\n      "),
        hex(&bodies[(END - 2) as usize].1), hex(&bodies[(END - 1) as usize].1), hex(&bodies[END as usize].1));""")
one('''         \\"cb_commits\\": [\\n    {}\\n  ],\\n  \\
         \\"grandparent_body\\"''', '''         \\"cb_commits\\": [\\n    {}\\n  ],\\n  \\
         \\"f7\\": {},\\n  \\
         \\"grandparent_body\\"''')
one("""        cb_js.join(",\\n    "),
""", """        cb_js.join(",\\n    "),
        f7_js,
""")

one('''eprintln!("wrote {} ({} headers, tip at height {tip}, ring depth {depth})",
              path.display(), hdrs.len());''',
    '''eprintln!("wrote {} ({} headers, tip at height {END}, ring depth {depth})",
              path.display(), hdrs.len());''')
out = R / "prover/validity/tests/tier1_chain_two_input_spend_produce.rs"
out.write_text(s)
print("wrote", out, "-", s.count("\n"), "lines")
