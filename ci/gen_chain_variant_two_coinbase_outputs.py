#!/usr/bin/env python3
"""Generate the two-coinbase-output variant of the 131-block reference chain producer.

Reads prover/validity/tests/tier1_chain_produce.rs and writes
prover/validity/tests/tier1_chain_two_coinbase_outputs_produce.rs by anchored edits. In the
variant, the tip block (height 130) pays two coinbase outputs, the emission and the security fee
as a separate fee output, which sum to exactly what the baseline's single output paid.
Everything else is the baseline: the same 130 blocks below it, the same spend, the same roots.
Every edit asserts that its anchor occurs exactly once, so a change to the baseline producer
makes this script fail rather than silently produce a different variant. The baseline producer
is not modified; the variant writes to its own output path. Usage:
gen_chain_variant_two_coinbase_outputs.py [repo_root]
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
    """//! **TWO COINBASE OUTPUTS VARIANT OF THE 131-BLOCK CHAIN: the tip pays TWO coinbase outputs.**
//!
//! GENERATED from `tier1_chain_produce.rs` by `ci/gen_chain_variant_two_coinbase_outputs.py`; the baseline producer is untouched and this file writes to
//! its OWN output (`formal/kat/chain130_two_coinbase_outputs_vectors.json`), never to the baseline's. Heights 0 to 129 are REPRODUCED from the baseline
//! (every nonce reused and its header id re-checked against the baseline's recorded one), so the first 130 blocks are byte-identical;
//! `ci/check_chain_fixture_prefix.py --diverges-at 130` is the mechanical proof. At height 130 the single coinbase output
//! (`emission + security fee`) becomes TWO: the emission, and the security fee as a separate fee output (`coinbase_salt_12(h, 1)`), which
//! sum to the same total. The ring slot the tip pushes now holds two commitments; the payload root and the ring root move; the state and
//! execution roots do not (a coinbase is not a state op).
//!
//! BASELINE DOC FOLLOWS.
//!
//! **THE MATURITY-PLUS-TWO CHAIN — heights 0 to `1<<depth + 1`, so a TRANSACTION can be inside a""")

one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.SMOKE.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_two_coinbase_outputs_vectors.SMOKE.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_vectors.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain130_two_coinbase_outputs_vectors.json")')

one(".filter(|_| ops.is_empty())", ".filter(|_| h < TIP)")

one("""        let amount = emission(h) + tip_sec_fee;
        let owner = if h == 1 { spend_owner } else { owner_at(h) };
        let salt = coinbase_salt_12(&c, h, 0);
        cb_coin.push((amount, owner, salt));
""", """        // at the tip the coinbase is TWO outputs, the emission and (separately) the security fee it is paid
        let amount = if h == TIP { emission(h) } else { emission(h) + tip_sec_fee };
        let owner = if h == 1 { spend_owner } else { owner_at(h) };
        let salt = coinbase_salt_12(&c, h, 0);
        cb_coin.push((amount, owner, salt));
        let cb_second: Option<(u64, Word12, Word12)> =
            if h == TIP { Some((tip_sec_fee, owner_at(3_000 + h), coinbase_salt_12(&c, h, 1))) } else { None };
        if h == TIP {
            assert!(tip_sec_fee > 0, "the second coinbase output must carry a real amount");
        }
""")
one("""            assert_eq!(cb_coin[cb_coin.len() - 1].0, emission(h) + spend_sec_fee,
                       "Sigma-cb must be emission(height) + Sigma sec_fee");""",
    """            assert_eq!(cb_coin[cb_coin.len() - 1].0 + tip_sec_fee, emission(h) + spend_sec_fee,
                       "Sigma-cb (the two outputs) must be emission(height) + Sigma sec_fee");""")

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

one("""    let mut tip_dig_preplacement: Option<Word12> = None;
""", """    let mut tip_dig_preplacement: Option<Word12> = None;
    // the tip's SECOND coinbase output (amount, owner, salt)
    let mut tip_cb_second: Option<(u64, Word12, Word12)> = None;
""")
one("""        // ---- the ring step: this block's coinbase replaces the slot it popped""",
    """        if h == TIP {
            tip_cb_second = cb_second;
        }

        // ---- the ring step: this block's coinbase replaces the slot it popped""")

one("""    let cb_js: Vec<String> = cb_commits.iter().map(|w| js_u64(&limbs(w))).collect();""",
    """    let cb_js: Vec<String> = cb_commits.iter().map(|w| js_u64(&limbs(w))).collect();
    let (cb2_amount, cb2_owner, cb2_salt) = tip_cb_second.expect("the tip has a second coinbase output");
    let cb2_commit = commitment_of_12(&c, cb2_amount, &cb2_owner, &cb2_salt);
    // the tip's ring slot, as the producer pushed it: BOTH commitments, first output first
    assert_eq!(ring.slot(ring.slot_of(TIP)).to_vec(), vec![cb_commits[(TIP - 1) as usize], cb2_commit],
               "the ring slot the tip pushed holds the two coinbase commitments");
    let tip_cb_js = format!(
        "[{{\\"amount\\":{},\\"owner\\":{},\\"salt\\":{}}},{{\\"amount\\":{},\\"owner\\":{},\\"salt\\":{}}}]",
        cb_coin[(TIP - 1) as usize].0, js_u64(&limbs(&cb_coin[(TIP - 1) as usize].1)), js_u64(&limbs(&cb_coin[(TIP - 1) as usize].2)),
        cb2_amount, js_u64(&limbs(&cb2_owner)), js_u64(&limbs(&cb2_salt)));""")
one('''         \\"cb_commits\\": [\\n    {}\\n  ],\\n  \\
         \\"grandparent_body\\"''', '''         \\"cb_commits\\": [\\n    {}\\n  ],\\n  \\
         \\"tip_coinbase\\": {},\\n  \\"tip_cb2_commit\\": {},\\n  \\
         \\"grandparent_body\\"''')
one("""        cb_js.join(",\\n    "),
""", """        cb_js.join(",\\n    "),
        tip_cb_js,
        js_u64(&limbs(&cb2_commit)),
""")

out = R / "prover/validity/tests/tier1_chain_two_coinbase_outputs_produce.rs"

one("""const SPEND_LEAF: u32 = 4_242;""",
    """const SPEND_LEAF: u32 = 4_242;
/// the tip of the chain this variant is built on; the baseline's is depth-derived and not a constant
const TIP: u64 = 130;""")

out.write_text(s)
print("wrote", out, "-", s.count("\n"), "lines;", sum(1 for a, b in zip(src.splitlines(), s.splitlines()) if a != b), "differing lines in the common prefix")
