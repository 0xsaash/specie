#!/usr/bin/env python3
"""Generate the two-matured-coins variant of the 131-block reference chain producer.

Reads prover/validity/tests/tier1_chain_produce.rs and writes
prover/validity/tests/tier1_chain_two_matured_coins_produce.rs by anchored edits. In the
variant, block 2 pays two coinbase outputs, so the block that pops its ring slot (height 2 + 128
= 130) matures two coins at once: two coinbase inserts, two matured slots, a two-commitment ring
slot. Height 2 is chosen because the baseline tip spends height 1's coin; a second output there
would change the spend arithmetic. Only genesis and block 1 are reproduced; blocks 2 to 130 are
re-mined. Coinbase outputs are exempt from FLOOR and at most 2 are allowed, so the amounts need
only sum to emission(2). Every edit asserts that its anchor occurs exactly once; the baseline
producer is not modified. Usage: gen_chain_variant_two_matured_coins.py [repo_root]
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
    """//! **TWO MATURED COINS VARIANT OF THE 131-BLOCK CHAIN: block 2 pays TWO coinbase outputs, so the tip matures TWO coins at once.**
//!
//! GENERATED from `tier1_chain_produce.rs` by `ci/gen_chain_variant_two_matured_coins.py`; the baseline producer is untouched and this file writes to
//! its OWN output (`formal/kat/chain130_two_matured_coins_vectors.json`). Only genesis and block 1 are reproduced from the baseline (their
//! nonces reused, ids re-checked); block 2 differs (its coinbase is `emission - 20000` and a second output of 20000, `coinbase_salt_12(2, 1)`)
//! and so does every block above it, all RE-MINED. `ci/check_chain_fixture_prefix.py --diverges-at 2` is the mechanical proof of the
//! shared two blocks. Ring slot 2 holds two commitments; the tip (130) pops it: two matured coinbase inserts, then the spend of block 1's
//! coin (unchanged) in the same block.
//!
//! BASELINE DOC FOLLOWS.
//!
//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a""")

one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.SMOKE.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_two_matured_coins_vectors.SMOKE.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_two_matured_coins_vectors.json")')

one("const SPEND_LEAF: u32 = 4_242;\n", """const SPEND_LEAF: u32 = 4_242;
/// the tip of the chain this variant is built on. The baseline derives its tip from the ring depth
/// (`let tip = maturity + 2`) and no longer makes it a constant; every variant pins its own, as all
/// six F-numbered producers do.
const TIP: u64 = 130;
/// the height whose coinbase has TWO outputs; the second one's amount (the first is emission(h) minus it)
const CB2H: u64 = 2;
const CB2_SECOND: u64 = 20_000;
""")

one(".filter(|_| ops.is_empty())", ".filter(|_| h < CB2H)")

one("        let parent_cb_outs: u64 = if parent_height == 0 { 0 } else { 1 };\n",
    "        let parent_cb_outs: u64 = if parent_height == 0 { 0 } else if parent_height == CB2H { 2 } else { 1 };\n")

one("    let mut tip_dig_preplacement: Option<Word12> = None;\n", """    let mut tip_dig_preplacement: Option<Word12> = None;
    // block CB2H's SECOND coinbase output (amount, owner, salt)
    let mut cb2_saved: Option<(u64, Word12, Word12)> = None;
""")

one("""        let amount = emission(h) + tip_sec_fee;
        let owner = if h == 1 { spend_owner } else { owner_at(h) };
        let salt = coinbase_salt_12(&c, h, 0);
        cb_coin.push((amount, owner, salt));
""", """        let amount = if h == CB2H { emission(h) - CB2_SECOND } else { emission(h) + tip_sec_fee };
        let owner = if h == 1 { spend_owner } else { owner_at(h) };
        let salt = coinbase_salt_12(&c, h, 0);
        cb_coin.push((amount, owner, salt));
        let cb_second: Option<(u64, Word12, Word12)> =
            if h == CB2H { Some((CB2_SECOND, owner_at(3_000 + h), coinbase_salt_12(&c, h, 1))) } else { None };
        if h == CB2H {
            cb2_saved = cb_second;
            assert_eq!(amount + CB2_SECOND, emission(h), "the two outputs sum to the emission");
        }
""")

one("        // ---- the state and the ring ENTERING this block, captured for the tip ------------------------\n",
"""        if h == TIP {
            let (a2, o2, s2) = cb2_saved.expect("block CB2H ran");
            assert_eq!(popped.len(), 2, "the tip pops block {CB2H}'s TWO coinbase commitments (hmat2)");
            assert_eq!(popped[0], commitment_of_12(&c, cb_coin[(CB2H - 1) as usize].0, &cb_coin[(CB2H - 1) as usize].1, &cb_coin[(CB2H - 1) as usize].2),
                       "the first popped commitment is block {CB2H}'s first coinbase output");
            assert_eq!(popped[1], commitment_of_12(&c, a2, &o2, &s2), "the second popped commitment is block {CB2H}'s second output");
            assert_ne!(popped[0], popped[1], "two distinct matured coins");
        }

        // ---- the state and the ring ENTERING this block, captured for the tip ------------------------
""")

one("""            let matured_slot = slot_of(&st, &popped[0]) as u32;
            assert!(a != matured_slot && b != matured_slot,
                    "an output slot collides with the matured insert's: writtenSlots would repeat");""",
"""            let m0 = slot_of(&st, &popped[0]) as u32;
            let m1 = slot_of(&st, &popped[1]) as u32;
            assert_ne!(m0, m1, "the two matured inserts get DISTINCT slots");
            assert!(a != m0 && b != m0 && a != m1 && b != m1,
                    "an output slot collides with a matured insert's: writtenSlots would repeat");""")

one("""        ring.push(slot, &[commitment_of_12(&c, amount, &owner, &salt)]);""",
    """        let mut cb_commits_here: Vec<Word12> = vec![commitment_of_12(&c, amount, &owner, &salt)];
        if let Some((a1, o1, s1)) = cb_second {
            cb_commits_here.push(commitment_of_12(&c, a1, &o1, &s1));
        }
        ring.push(slot, &cb_commits_here);""")

one("""        let body = serialize_producer_body_v2(&[(amount, owner)], &matured_slots, &wire_txs);
        let mut leaves: Vec<Vec<u8>> = vec![coinbase_leaf(&[(amount, owner)]), tx_wire::matured_leaf(&matured_slots)];  // The matured item""",
    """        let mut cb_wire: Vec<(u64, Word12)> = vec![(amount, owner)];
        if let Some((a1, o1, _)) = cb_second {
            cb_wire.push((a1, o1));
        }
        let body = serialize_producer_body_v2(&cb_wire, &matured_slots, &wire_txs);
        let mut leaves: Vec<Vec<u8>> = vec![coinbase_leaf(&cb_wire), tx_wire::matured_leaf(&matured_slots)];  // The matured item""")

one("""    let cb_js: Vec<String> = cb_commits.iter().map(|w| js_u64(&limbs(w))).collect();""",
    """    let cb_js: Vec<String> = cb_commits.iter().map(|w| js_u64(&limbs(w))).collect();
    let (cb2_amount, cb2_owner, cb2_salt) = cb2_saved.expect("block CB2H has a second coinbase output");
    let cb2_commit = commitment_of_12(&c, cb2_amount, &cb2_owner, &cb2_salt);
    // the ring slot the tip pops (slot CB2H) holds the two commitments, first output first
    assert_eq!(ring_entering_tip[CB2H as usize], vec![cb_commits[(CB2H - 1) as usize], cb2_commit],
               "the ring slot entering the tip holds block CB2H's two coinbase commitments");
    let cb2_js = format!(
        "{{\\"height\\":{},\\"first\\":{{\\"amount\\":{},\\"owner\\":{},\\"salt\\":{}}},\\"second\\":{{\\"amount\\":{},\\"owner\\":{},\\"salt\\":{}}},\\"second_commit\\":{}}}",
        CB2H,
        cb_coin[(CB2H - 1) as usize].0, js_u64(&limbs(&cb_coin[(CB2H - 1) as usize].1)), js_u64(&limbs(&cb_coin[(CB2H - 1) as usize].2)),
        cb2_amount, js_u64(&limbs(&cb2_owner)), js_u64(&limbs(&cb2_salt)), js_u64(&limbs(&cb2_commit)));""")
one('''         \\"cb_commits\\": [\\n    {}\\n  ],\\n  \\
         \\"grandparent_body\\"''', '''         \\"cb_commits\\": [\\n    {}\\n  ],\\n  \\
         \\"cb2\\": {},\\n  \\
         \\"grandparent_body\\"''')
one("""        cb_js.join(",\\n    "),
""", """        cb_js.join(",\\n    "),
        cb2_js,
""")

out = R / "prover/validity/tests/tier1_chain_two_matured_coins_produce.rs"
out.write_text(s)
print("wrote", out, "-", s.count("\n"), "lines")
