#!/usr/bin/env python3
"""Generate the three-output-spend variant of the 131-block reference chain producer.

Reads prover/validity/tests/tier1_chain_produce.rs and writes
prover/validity/tests/tier1_chain_three_output_spend_produce.rs by anchored edits. In the
variant, the tip block (height 130) spends block 1's coinbase with a 1-input, 3-output v1
transaction instead of the baseline's 1-in/2-out. The three outputs are each at least FLOOR, the
congestion fee is the production realized_fee(base_fee, vsize(1, 1, 3)), and conservation stays
exact. Every edit asserts that its anchor occurs exactly once, so a change to the baseline
producer makes this script fail rather than silently produce a different variant. The baseline
producer is not modified; the variant writes to its own output path. Usage:
gen_chain_variant_three_output_spend.py [repo_root]
"""
import pathlib, sys

R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
src = (R / "prover/validity/tests/tier1_chain_produce.rs").read_text()
s = src


def one(old, new):
    global s
    assert s.count(old) == 1, (old[:80], s.count(old))
    s = s.replace(old, new)


one("//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a",
    """//! **THREE OUTPUT SPEND VARIANT OF THE 131-BLOCK CHAIN: the tip transaction has THREE outputs.**
//!
//! GENERATED from `tier1_chain_produce.rs` by `ci/gen_chain_variant_three_output_spend.py`; the baseline producer is untouched and this file writes to
//! its OWN output (`formal/kat/chain130_three_output_spend_vectors.json`), never to the baseline's. Heights 0 to 129 are REPRODUCED from the baseline
//! (every nonce reused and its header id re-checked against the baseline's recorded one), so the first 130 blocks are byte-identical;
//! `ci/check_chain_fixture_prefix.py --diverges-at 130` is the mechanical proof. At height 130 the spend of block 1's coinbase has
//! 1 input and THREE outputs, each at least FLOOR. A 1-in/3-out transaction is not `VSIZE_REF` bytes, so its burned congestion fee is the
//! production `realized_fee(base_fee, vsize(1, 1, 3))`, not the header base fee; conservation is still exact against that figure plus the
//! security fee. The coinbase (single output, emission + security fee) is the baseline's. The three output slots are read from the
//! allocator after the block applies, pairwise distinct and distinct from the matured insert's, and stay outside the signed digest.
//!
//! BASELINE DOC FOLLOWS.
//!
//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a""")

one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.SMOKE.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_three_output_spend_vectors.SMOKE.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_three_output_spend_vectors.json")')

one(".filter(|_| ops.is_empty())", ".filter(|_| h < TIP)")

one("use specie_prover::state_machine::{emission, sec_fee, BASE_FEE_GENESIS, FLOOR};",
    "use specie_prover::state_machine::{emission, realized_fee, sec_fee, vsize, BASE_FEE_GENESIS, FLOOR, VSIZE_REF};")

one("                fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs),\n",
    """                // a 1-in/3-out v1 tx; its vsize is NOT VSIZE_REF, so the burned fee is production's `realized_fee`
                realized_fee(fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs), vsize(1, 1, 3)),
""")

one("""            assert!(in_amount > spend_fee + spend_sec_fee + 2 * FLOOR,
                    "the coinbase must cover both fees and two floors");
            let out0 = FLOOR;
            let out1 = in_amount - spend_fee - spend_sec_fee - out0;
            assert!(out1 >= FLOOR, "both outputs must clear the floor: the rule binds at two outputs");
            // EXACT conservation, the rule `ValidTx.conservation` states: the surplus IS the burned
            // congestion fee plus the security fee, with nothing left over and nothing missing.
            assert_eq!(in_amount - (out0 + out1), spend_fee + spend_sec_fee,
                       "Sigma-in minus Sigma-out must be exactly the congestion fee plus the security fee");
""", """            // restated for THREE outputs. The vsize is the 3-output shape's, so the congestion fee is
            // `realized_fee(base_fee, vsize)`, which equals the header base fee only at VSIZE_REF.
            let tip_base_fee = fixture_fee::base_fee_for_child(parent_hdr.base_fee, parent_cb_outs);
            assert_eq!(vsize(1, 1, 2), VSIZE_REF, "the baseline's 1-in/2-out shape IS the reference size");
            assert!(vsize(1, 1, 3) > VSIZE_REF, "a 3-output tx is larger than the reference tx");
            assert_eq!(spend_fee, realized_fee(tip_base_fee, vsize(1, 1, 3)),
                       "the congestion fee is production's realized_fee at the 3-output vsize");
            assert!(spend_fee >= tip_base_fee, "a larger-than-reference tx cannot pay less than the base fee");
            assert!(in_amount > spend_fee + spend_sec_fee + 3 * FLOOR,
                    "the coinbase must cover both fees and three floors");
            let out0 = FLOOR;
            let out1 = 2 * FLOOR;
            let out2 = in_amount - spend_fee - spend_sec_fee - out0 - out1;
            assert!(out0 >= FLOOR && out1 >= FLOOR && out2 >= FLOOR,
                    "all three outputs must clear the floor: the rule binds at two or more outputs");
            // EXACT conservation, the rule `ValidTx.conservation` states: the surplus IS the burned
            // congestion fee plus the security fee, with nothing left over and nothing missing.
            assert_eq!(in_amount - (out0 + out1 + out2), spend_fee + spend_sec_fee,
                       "Sigma-in minus Sigma-out must be exactly the congestion fee plus the security fee");
""")
one("""            let o1_salt = coinbase_salt_12(&c, 2_000 + h, 1);
            spend_outs = vec![(out0, o0_owner, o0_salt), (out1, o1_owner, o1_salt)];
""", """            let o1_salt = coinbase_salt_12(&c, 2_000 + h, 1);
            let o2_owner = owner_at(4_000 + h);
            let o2_salt = coinbase_salt_12(&c, 4_000 + h, 2);
            spend_outs = vec![(out0, o0_owner, o0_salt), (out1, o1_owner, o1_salt), (out2, o2_owner, o2_salt)];
""")
one("""                    commitment_of_12(&c, out1, &o1_owner, &o1_salt),
                ],""", """                    commitment_of_12(&c, out1, &o1_owner, &o1_salt),
                    commitment_of_12(&c, out2, &o2_owner, &o2_salt),
                ],""")
one("""                    tx_wire::WireOutput { amount: out1, owner: o1_owner, salt: o1_salt, idx: 0 },
""", """                    tx_wire::WireOutput { amount: out1, owner: o1_owner, salt: o1_salt, idx: 0 },
                    tx_wire::WireOutput { amount: out2, owner: o2_owner, salt: o2_salt, idx: 0 },
""")

one("""            let b = wire_txs[0].outputs[1].idx;
            assert_ne!(a, b, "the allocator must give the two outputs DISTINCT slots");
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot && b != matured_slot,
                    "an output slot collides with the matured insert's: writtenSlots would repeat");""",
    """            let b = wire_txs[0].outputs[1].idx;
            let d = wire_txs[0].outputs[2].idx;
            assert_eq!(wire_txs[0].outputs.len(), 3, "the tip transaction has three outputs");
            assert!(a != b && a != d && b != d, "the allocator must give the three outputs PAIRWISE DISTINCT slots");
            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot && b != matured_slot && d != matured_slot,
                    "an output slot collides with the matured insert's: writtenSlots would repeat");""")

one("""const SPEND_LEAF: u32 = 4_242;""",
    """const SPEND_LEAF: u32 = 4_242;
/// the tip of the chain this variant is built on; the baseline's is depth-derived and not a constant
const TIP: u64 = 130;""")

out = R / "prover/validity/tests/tier1_chain_three_output_spend_produce.rs"
out.write_text(s)
print("wrote", out, "-", s.count("\n"), "lines")
