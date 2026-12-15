#!/usr/bin/env python3
"""Generate the bridge-register chain producer from the baseline producer by anchored edits.

Writes prover/validity/tests/tier1_chain_register_produce.rs: the tip transaction (height 130)
is a v3 BRIDGE_REGISTER spending block 1's coinbase with exactly one output, burning the
registration fee on top of the congestion and security fees. The registration is applied to the
registry as production does, the tip header's bridge_root commits the state after it, and the
tip's op table carries the register leaf at the transaction's own position, matching the C++
node, the Rust exec root and the Lean model. Every edit asserts its anchor occurs exactly once,
so a baseline change fails the generator instead of silently producing a different variant. The
baseline producer is not modified.
"""
import pathlib, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
src = (R / "prover/validity/tests/tier1_chain_produce.rs").read_text()
s = src


def one(old, new):
    global s
    assert s.count(old) == 1, (old[:80], s.count(old))
    s = s.replace(old, new)


def between(start, end, new):
    """Replaces the text from start up to end; both anchors must occur once, in order."""
    global s
    assert s.count(start) == 1, ("start", start[:80], s.count(start))
    assert s.count(end) == 1, ("end", end[:80], s.count(end))
    i, j = s.index(start), s.index(end)
    assert i < j, ("anchors out of order", start[:60], end[:60])
    s = s[:i] + new + s[j:]


one("//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a",
    """//! **REGISTER VARIANT OF THE 131-BLOCK CHAIN: the tip transaction is a v3 BRIDGE_REGISTER.**
//!
//! GENERATED from `tier1_chain_produce.rs` by `ci/gen_chain_variant_register.py`; the baseline producer is untouched and this file writes to
//! its OWN output (`formal/kat/chain130_register_vectors.json`), never to the baseline's. Heights 0 to 129 are REPRODUCED from the
//! baseline (every nonce reused and its header id re-checked against the baseline's recorded one), so the first 130 blocks are
//! byte-identical; `ci/check_chain_fixture_prefix.py --diverges-at 130` is the mechanical proof. At height 130 the 1-in/2-out v1 spend
//! becomes a 1-in/1-out v3 BRIDGE_REGISTER: five registration words (burn contract, anchor genesis, recovery rule, release vk commit,
//! config) whose `chain_id` fold is registered, the exact `REGISTRATION_FEE` burned beside the congestion and security fees, the header's
//! `bridge_root` carrying the post-registration registry, and the op table carrying the op-5 leaf. The coinbase, the ring and the
//! timestamps do not move.
//!
//! BASELINE DOC FOLLOWS.
//!
//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a""")

one("use specie_prover::state_machine::{emission, sec_fee, BASE_FEE_GENESIS, FLOOR};",
    """use specie_prover::state_machine::{emission, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS};
use specie_prover::air::block_tx24::{bridge_op_digest_of_slots, Op, Seg};
use specie_prover::bridge_register::{apply_registrations_12, Registration12, REGISTRATION_FEE, SUPPORTED_ENVELOPE_VERSIONS};
use specie_prover::exec_root::exec_root_w24::exec_leaf_12_txbound;""")
one("use specie_prover::exec_root::{OP_COINBASE_INSERT, OP_INPUT_DELETE, OP_OUTPUT_INSERT};",
    "use specie_prover::exec_root::{OP_BRIDGE_REGISTER_INSERT, OP_COINBASE_INSERT, OP_INPUT_DELETE, OP_OUTPUT_INSERT};")

one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.SMOKE.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_register_vectors.SMOKE.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_register_vectors.json")')

one(".filter(|_| ops.is_empty())", ".filter(|_| h < TIP)")

one("""    let mut tip_dig_preplacement: Option<Word12> = None;
""", """    let mut tip_dig_preplacement: Option<Word12> = None;
    // the bridge root the tip's header carries (post-registration) and the registration record for the export
    let mut tip_bridge_root: Word12 = bridge_empty;
    let mut tip_reg_js: Option<String> = None;
""")

one("""                fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs),
                sec_fee(h, sum_in),""",
    """                realized_fee(fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs),
                             vsize(tx_wire::TX_VERSION_V3, 1, 1)),
                sec_fee(h, sum_in),""")
one("""        let base_fee = fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs);
""", """        let base_fee = fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs);
        if h == TIP {
            assert_eq!(spend_fee, realized_fee(base_fee, vsize(tx_wire::TX_VERSION_V3, 1, 1)),
                       "the register's congestion fee is the header's own base fee priced at the v3 1-in/1-out vsize");
        }
""")

between("            assert!(in_amount > spend_fee + spend_sec_fee + 2 * FLOOR,",
        "            let dig = tx_wire::dig(",
        """            // ONE floating output (the floor exemption of a single-output tx applies); the surplus is the congestion fee, the
            // security fee AND the exact REGISTRATION_FEE (validate_bridge_register: `sum(in) - sum(out) - REGISTRATION_FEE ==
            // realized + sec`).
            assert!(in_amount > spend_fee + spend_sec_fee + REGISTRATION_FEE,
                    "the coinbase must cover the congestion fee, the security fee and the registration fee");
            let out0 = in_amount - spend_fee - spend_sec_fee - REGISTRATION_FEE;
            assert!(out0 > 0, "the single output must carry a real amount");
            assert_eq!(in_amount - out0, spend_fee + spend_sec_fee + REGISTRATION_FEE,
                       "Sigma-in minus Sigma-out must be exactly congestion + security + REGISTRATION_FEE");
            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + spend_sec_fee,
                       "Sigma-cb must be emission(height) + Sigma sec_fee");

            let o0_owner = owner_at(1_000 + h);
            let o0_salt = coinbase_salt_12(&c, 1_000 + h, 0);
            spend_outs = vec![(out0, o0_owner, o0_salt)];

            // the state-machine view: one input commitment deleted, ONE output commitment created
            state_txs.push(StTx {
                inputs: vec![commitment_of_12(&c, in_amount, &in_owner, &in_salt)],
                outputs: vec![commitment_of_12(&c, out0, &o0_owner, &o0_salt)],
            });

            // the five registration words, drawn from the fixture's own deterministic stream AFTER the signing identity
            // (so the identity above is unchanged); the envelope version is an ADMITTED one, read from the repo's list
            let reg_params = tx_wire::RegParams {
                burn_contract: r.word(),
                anchor_genesis: r.word(),
                recovery_rule: r.word(),
                release_vk_commit: r.word(),
                envelope_version: SUPPORTED_ENVELOPE_VERSIONS[0],
                staleness_window: r.u32() % 100_000,
            };
            let reg_words = reg_params.param_words();
            let cid = reg_params.chain_id(&c);
            assert_eq!(cid, specie_prover::bridge_register::chain_id_12(&c, &reg_words),
                       "the chain id is the repo's own fold over the five param words");

            // APPLY THE REGISTRATION the way production's reference path does (envelope, duplicate, fee), on the registry the
            // parent's header commits to; the burned value is what the conservation above actually leaves, not the constant
            let mut registry = Registry::default();
            let reg_root_before = registry.root(&c);
            let nul_root = Nullifier::default().root(&c);
            assert_eq!(bridge_root_12(&c, &reg_root_before, &nul_root, &exec_empty), bridge_empty,
                       "the registry this registration applies to IS the one the parent header's bridge root commits to");
            assert_eq!(w48(&bridge_empty), hdrs[hdrs.len() - 1].1.bridge_root, "the parent header carries that bridge root");
            let fee_burned = in_amount - out0 - spend_fee - spend_sec_fee;
            assert_eq!(fee_burned, REGISTRATION_FEE, "the surplus beyond the two fees is exactly the registration fee");
            apply_registrations_12(&c, &mut registry, &[Registration12 {
                chain_id: cid,
                anchor_genesis: reg_params.anchor_genesis,
                envelope_version: reg_params.envelope_version,
                fee_burned,
            }]).expect("production's registration rules must accept this registration");
            let reg_root_after = registry.root(&c);
            assert_ne!(reg_root_before, reg_root_after, "the registry must have moved");
            assert!(registry.contains(&cid), "the chain is registered");
            assert_eq!(registry.anchor(&cid), Some((reg_params.anchor_genesis, 0)), "registered with its anchor genesis, mono 0");
            assert_eq!(registry.balance(&cid), 0, "a fresh pool holds nothing");

            // the bridge-op digest of THIS block: the production fold over the block's segments (delete, insert, register),
            // cross-checked against the op-5 leaf built from the exec-root's own definition
            let segs = vec![
                Seg { op: Op::InputDelete, amount: in_amount, owner: in_owner, salt: in_salt },
                Seg { op: Op::OutputInsert, amount: out0, owner: o0_owner, salt: o0_salt },
                Seg { op: Op::BridgeRegister, amount: 0, owner: cid, salt: exec_empty },
            ];
            let bridge_op_digest = bridge_op_digest_of_slots(&c, &segs, &[], &[in_slot as u32, 0, 0]);
            let reg_leaf = exec_leaf_12_txbound(&c, OP_BRIDGE_REGISTER_INSERT, 1, 0, &hash_two_n12(&c, &cid, &cid));
            assert_eq!(bridge_op_digest, hash_two_n12(&c, &exec_empty, &reg_leaf),
                       "the circuit's bridge-op digest is the one-leaf fold of the op-5 leaf at tx_index 1");
            tip_bridge_root = bridge_root_12(&c, &reg_root_after, &nul_root, &bridge_op_digest);
            assert_ne!(tip_bridge_root, bridge_empty, "the tip's bridge root must differ from the empty one");
            tip_reg_js = Some(format!(
                "{{\\n    \\"burn_contract\\": {},\\n    \\"anchor_genesis\\": {},\\n    \\"recovery_rule\\": {},\\n    \\
                 \\"release_vk_commit\\": {},\\n    \\"config\\": {},\\n    \\"envelope_version\\": {},\\n    \\
                 \\"staleness_window\\": {},\\n    \\"chain_id\\": {},\\n    \\
                 \\"registry_root_before\\": {},\\n    \\"registry_root_after\\": {},\\n    \\"nullifier_root\\": {},\\n    \\
                 \\"bridge_op_digest\\": {},\\n    \\"bridge_root_before\\": {},\\n    \\"bridge_root_after\\": {},\\n    \\
                 \\"registration_fee\\": {},\\n    \\"fee_burned\\": {},\\n    \\"tx_index\\": 1,\\n    \\"op_type\\": {}\\n  }}",
                js_u64(&limbs(&reg_params.burn_contract)), js_u64(&limbs(&reg_params.anchor_genesis)),
                js_u64(&limbs(&reg_params.recovery_rule)), js_u64(&limbs(&reg_params.release_vk_commit)),
                js_u64(&limbs(&reg_words[specie_prover::tx_wire::pw::CFG])),
                reg_params.envelope_version, reg_params.staleness_window, js_u64(&limbs(&cid)),
                js_u64(&limbs(&reg_root_before)), js_u64(&limbs(&reg_root_after)), js_u64(&limbs(&nul_root)),
                js_u64(&limbs(&bridge_op_digest)), js_u64(&limbs(&bridge_empty)), js_u64(&limbs(&tip_bridge_root)),
                REGISTRATION_FEE, fee_burned, OP_BRIDGE_REGISTER_INSERT,
            ));

            // the WIRE view, which is what the digest and the signature are over
            let mut wtx = tx_wire::WireTx {
                version: tx_wire::TX_VERSION_V3,
                // the signed ceiling covers the congestion and security halves (production's `FeeCeilingExceeded`); the
                // registration fee leaves the surplus beside them, not through the ceiling
                fee_max: spend_fee + spend_sec_fee,
                expiry_height: TIP + 10,
                inputs: vec![tx_wire::WireInput {
                    amount: in_amount,
                    owner: in_owner,
                    salt: in_salt,
                    idx: in_slot as u32,
                    sig: Vec::new(),
                }],
                outputs: vec![tx_wire::WireOutput { amount: out0, owner: o0_owner, salt: o0_salt, idx: 0 }],
                lock: None,
                reg_params: Some(reg_params.clone()),
            };
""")

between("            let a = wire_txs[0].outputs[0].idx;",
        "            // **PLACEMENT IS OUTSIDE THE DIGEST",
        """            let a = wire_txs[0].outputs[0].idx;
            assert_eq!(wire_txs[0].outputs.len(), 1, "a v3 register has exactly one output");
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot, "the output slot collides with the matured insert's: writtenSlots would repeat");
""")

one("""                ops.push((OP_OUTPUT_INSERT, (k + 1) as u32, o.idx,
                          commitment_of_12(&c, o.amount, &o.owner, &o.salt)));
            }
""", """                ops.push((OP_OUTPUT_INSERT, (k + 1) as u32, o.idx,
                          commitment_of_12(&c, o.amount, &o.owner, &o.salt)));
            }
            if let Some(p) = &t.reg_params {
                let cid = p.chain_id(&c);
                ops.push((OP_BRIDGE_REGISTER_INSERT, (k + 1) as u32, 0, hash_two_n12(&c, &cid, &cid)));
            }
""")

one("""            bridge_root: w48(&bridge_empty),
            base_fee,""", """            bridge_root: w48(&if h == TIP { tip_bridge_root } else { bridge_empty }),
            base_fee,""")

one("""\\"state_entering_tip\\": [[{}, {}]],\\n  \\"witness\\": {}\\n}}\\n",""",
    """\\"state_entering_tip\\": [[{}, {}]],\\n  \\"witness\\": {},\\n  \\"register\\": {}\\n}}\\n",""")
one("""        witness,
    );""", """        witness,
        tip_reg_js.expect("the tip registered a chain"),
    );""")

one("""const SPEND_LEAF: u32 = 4_242;""",
    """const SPEND_LEAF: u32 = 4_242;
/// the tip of the chain this variant is built on; the baseline's is depth-derived and not a constant
const TIP: u64 = 130;""")

out = R / "prover/validity/tests/tier1_chain_register_produce.rs"
out.write_text(s)
print("wrote", out, "-", s.count("\n"), "lines")
