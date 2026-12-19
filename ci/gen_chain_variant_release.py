#!/usr/bin/env python3
"""Generate the bridge-release chain producer from the bridge-lock producer by anchored edits.

Writes prover/fold/specie-fold/tests/tier1_chain_release_produce.rs: register at 130, lock at
131, and block 132, a BRIDGE_RELEASE of the reserve the lock funded, with a real wrapped burn
proof accepted by the production stateless accept gate. The producer lives in the fold crate
because only it can build the wrap proof carried by the release witness. Block 130 differs from
the lock chain's: the registered release-VK commitment must be the real wrap-VK commitment, so
the shared prefix ends at height 129. Every edit asserts its anchor occurs exactly once.
usage: gen_chain_variant_release.py [repo root]
"""
import pathlib, sys



R = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1]
src = (R / "prover/validity/tests/tier1_chain_lock_produce.rs").read_text()
s = src


def one(old, new):
    global s
    assert s.count(old) == 1, (old[:90], s.count(old))
    s = s.replace(old, new)


one(r'''//! **lock variant: the register chain (block 130 = a v3 BRIDGE_REGISTER) PLUS block 131 = a v2 BRIDGE_LOCK.**''',
    r'''//! **release variant: block 130 = a v3 BRIDGE_REGISTER of a chain whose release VK is the REAL wrap VK, block 131 = a v2 BRIDGE_LOCK into it,
//! block 132 = a BRIDGE_RELEASE with a REAL wrapped burn proof the production accept gate returns `Foldable` for.**
//!
//! GENERATED from `tier1_chain_lock_produce.rs` by `ci/gen_chain_variant_release.py`; lives in the fold crate because only it can build the
//! release witness. Writes `formal/kat/chain132_release_vectors.json` (133 headers). Heights 0 to 129 are reproduced from the baseline.
//! Block 132 has NO ordinary transaction: coinbase (paying emission plus the release fee at height 132), the matured insert
//! (height 4's coin) and ONE op-4 release. The released coin enters the state at the allocator's slot, the registry reserve is debited by
//! the gross amount, the nullifier is consumed, the op table carries the op-4 leaf at `tx_index = txs.len() = 0`, the header's
//! `bridge_root` carries the post-release registry, nullifier root and op-4 digest, and `payloadRoot` commits `batch_release_leaf(statement,
//! witness)`. The body carries the batch witness, including the wrap proof and its verifier key.
//!
//! lock variant DOC FOLLOWS.
//!
//! **lock variant: the register chain (block 130 = a v3 BRIDGE_REGISTER) PLUS block 131 = a v2 BRIDGE_LOCK.**''')

one('#[path = "common/fixture_fee.rs"]', '#[path = "../../../validity/tests/common/fixture_fee.rs"]')
one('include_str!("../../../conformance/difficulty_kats.json")', 'include_str!("../../../../conformance/difficulty_kats.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain131_lock_vectors.SMOKE.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/kat/chain132_release_vectors.SMOKE.json")')
one('concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/chain131_lock_vectors.json")',
    'concat!(env!("CARGO_MANIFEST_DIR"), "/../../../formal/kat/chain132_release_vectors.json")')
one("fn chain_to_height_131_is_built_and_checked_by_one_run()", "fn chain_to_height_132_is_built_and_checked_by_one_run()")
one('#[ignore = "mines 132 blocks at the anchor difficulty (131 reused with SPECIE_REUSE_NONCES); run explicitly to regenerate the lock chain fixture"]',
    '#[ignore = "mines 133 blocks at the anchor difficulty (130 reused with SPECIE_REUSE_NONCES) and bakes a real wrap burn proof (SPECIE_FOLD_PROD=1); run explicitly to regenerate the release chain fixture"]')

one("use specie_prover::exec_root::exec_root_w24::exec_leaf_12_txbound;",
    "use specie_prover::exec_root::exec_root_w24::{exec_leaf_12_release, exec_leaf_12_txbound};")
one("use specie_prover::tx_wire::{self, coinbase_leaf, serialize_producer_body_v2, word_to_bytes_12};",
    "use specie_prover::tx_wire::{self, coinbase_leaf, batch_release_leaf, serialize_producer_body_batch_v2, serialize_producer_body_v2, word_to_bytes_12, WireReleaseGross, WireBatchWitness};")
one("use specie_prover::xmss_sig;\n", r'''use specie_prover::xmss_sig;
use specie_fold::screen::{accept_batch_release_stateless, ReleaseScreenVerdict};
use specie_fold::pipeline::{canonical_batch_burn_common, make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_fold::{wrap_vk_commit_field, ReleaseWitness};
use specie_prover::bridge_release::{apply_releases_12, Release12};
use specie_prover::bridge_verify::{conformant_cfg_word, expected_nf, BatchBurnWitness, ENVELOPE_VERSION_V1};
use specie_prover::signing_domain::Network;
use specie_prover::hash::{bridge_derived_salt_12, bridge_released_coin_12};
use specie_prover::state_machine::{release_fee, AGG_LAG, MAX_RELEASE_AMOUNT};
''')
one("use specie_prover::exec_root::{OP_BRIDGE_LOCK_RESERVE, OP_BRIDGE_REGISTER_INSERT,",
    "use specie_prover::exec_root::{OP_BRIDGE_RELEASE_INSERT, OP_BRIDGE_LOCK_RESERVE, OP_BRIDGE_REGISTER_INSERT,")

one("const A_LOCK: u64 = 10_000_000;\n", r'''const A_LOCK: u64 = 10_000_000;
/// the release block
const RELEASE_H: u64 = 132;
/// Gross burn amount in the placed record. The inclusion height determines the minted net.
const RELEASE_GROSS: u64 = 4_000_002;

/// a deterministic Word from a seed (the same shape the fold crate's own release bake uses)
fn wd(s: u32) -> Word12 {
    core::array::from_fn(|i| F::new(s.wrapping_add(i as u32)))
}

/// everything block 132's header, body and export need from the release, gathered before the block applies
struct RelPending {
    release: WireReleaseGross,
    wit: WireBatchWitness,
    coin: Word12,
    gross: u64,
    burn_id: Word12,
    reg_root_before: Word12,
    reg_root_after: Word12,
    nul_root_before: Word12,
    nul_root_after: Word12,
    bal_before: u64,
    bal_after: u64,
    verdict: String,
    /// THE PROOF'S OWN public inputs, read off the wrapped proof rather than rebuilt from the
    /// expected release. This distinction matters: public inputs reconstructed from the
    /// release would make the comparison circular.
    burn_pi: Vec<u32>,
    /// the commitment computed from the WITNESS's verification key (`wrap_vk_commit_field` over the
    /// proof's own verifier data), kept separate from the chain's REGISTERED commitment so the two
    /// can be matched rather than assumed equal.
    witness_vk_commit: Word12,
}
''')

one('''    } else {
        fixture_fee::base_fee_for_child(parent_base_fee, parent_cb_outs)
    }''', r'''    } else if parent_height == LOCK_H {
        base_fee_next(parent_base_fee,
                      payload_vbytes(1, [(tx_wire::TX_VERSION_V2, 1usize, 1usize)], 0),
                      block_load(1, 1, 1, 1, 0, 0))
    } else {
        fixture_fee::base_fee_for_child(parent_base_fee, parent_cb_outs)
    }''')

one('''        let parent_txs_placement: u64 = if parent_height == TIP { 4 * (1 + 1) } else { 0 };
        let parent_occupancy: u64 = if parent_height == TIP {
            payload_vbytes(1, [(tx_wire::TX_VERSION_V3, 1usize, 1usize)], 0)
        } else {''', r'''        let parent_txs_placement: u64 = if parent_height == TIP || parent_height == LOCK_H { 4 * (1 + 1) } else { 0 };
        let parent_occupancy: u64 = if parent_height == TIP {
            payload_vbytes(1, [(tx_wire::TX_VERSION_V3, 1usize, 1usize)], 0)
        } else if parent_height == LOCK_H {
            payload_vbytes(1, [(tx_wire::TX_VERSION_V2, 1usize, 1usize)], 0)
        } else {''')

one("        let amount = emission(h) + tip_sec_fee;\n",
    "        let amount = emission(h) + tip_sec_fee + if h == RELEASE_H { release_fee(h, RELEASE_GROSS) } else { 0 };\n")

one('''    assert_ne!(lock_owner, spend_owner, "the lock identity is a different owner from the register's input owner");
''', r'''    assert_ne!(lock_owner, spend_owner, "the lock identity is a different owner from the register's input owner");
    // the registered chain's release-VK commitment is the REAL wrap VK commitment, as the fold crate's own release bake derives it
    let (key_bundle, _) = make_batch_burn_bundle(wd(1), wd(2), wd(3),
        &[BatchBurnWitness::new(RELEASE_GROSS, wd(4), wd(6) )]);
    let vk_commit = wrap_vk_commit_field(wrap_real_batch_burn_cached(&key_bundle).0);
    eprintln!("the real release-VK commitment is computed");
''')
one('''                release_vk_commit: r.word(),
                envelope_version: SUPPORTED_ENVELOPE_VERSIONS[0],
                staleness_window: r.u32() % 100_000,
''', '''                release_vk_commit: vk_commit,
                envelope_version: ENVELOPE_VERSION_V1,
                staleness_window: { let _ = r.u32(); 100 },
''')
one("            let reg_words = reg_params.param_words();\n", r'''            let reg_words = reg_params.param_words();
            assert!(SUPPORTED_ENVELOPE_VERSIONS.contains(&ENVELOPE_VERSION_V1), "the release verifier's profile is an admitted envelope");
            assert_eq!(reg_words[specie_prover::tx_wire::pw::CFG], conformant_cfg_word(100),
                       "the registered config word is the conformant one the release gate pins");
''')

one("    let mut lock_js: Option<String> = None;\n", r'''    let mut lock_js: Option<String> = None;
    let mut chain_reg_params: Option<tx_wire::RegParams> = None;
    let mut rel_pending: Option<RelPending> = None;
    let mut release_bridge_root: Word12 = bridge_empty;
    let mut release_js: Option<String> = None;
''')
one("            chain_nul_root = nul_root;\n", "            chain_nul_root = nul_root;\n            chain_reg_params = Some(reg_params.clone());\n")

one("    for h in 1..=LOCK_H {\n", "    for h in 1..=RELEASE_H {\n")

one('''        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------
''', r'''        if h == RELEASE_H {
            let registry = chain_registry.as_mut().expect("block 130 registered the chain");
            let cid = chain_cid.expect("the registered chain id");
            let rp = chain_reg_params.clone().expect("the registration params");
            let gross = RELEASE_GROSS;
            let net = gross - release_fee(h, gross);
            assert!(h > AGG_LAG, "a release below the aggregation lag is a ramp no-op");
            assert!(net >= FLOOR && gross <= MAX_RELEASE_AMOUNT, "a legal gross release amount");
            let dest = owner_at(1_000 + h);
            let burn_id = wd(0x7004);
            let nf = expected_nf(&c, &cid, &burn_id);
            let (bundle, _) = make_batch_burn_bundle(cid, rp.anchor_genesis, rp.burn_contract,
                &[BatchBurnWitness { gross_amount: gross, dest_owner: dest, burn_id,
            domain: Network::Regtest.domain_limbs(h),
        }]);
            let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
            let burn_pi: Vec<u32> = bp.public_inputs.iter().map(|f| f.as_canonical_u32()).collect();
            assert_eq!(burn_pi.len(), specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS);
            let witness_vk_commit = wrap_vk_commit_field(bd);
            assert_eq!(wrap_vk_commit_field(bd), vk_commit, "the burn's wrap VK is the one the chain registered at block 130");
            let wit = ReleaseWitness { burn_vo: bd.verifier_only.clone(), burn_proof: bp, param_words: rp.param_words().try_into().expect("five param words") }
                .to_batch_wire(1)
                .expect("the release witness serializes to its wire form");
            let release = WireReleaseGross { chain_id: cid, gross, dest, nf, idx: 0 };
            // THE PRODUCTION ACCEPT GATE: statement + witness against the registered root of trust
            let verdict = accept_batch_release_stateless(&c, &canonical_batch_burn_common(), Network::Regtest, h, &[release], &wit, &vk_commit, &rp.burn_contract, &rp.anchor_genesis);
            assert_eq!(verdict, ReleaseScreenVerdict::Foldable, "the production release accept gate must return Foldable");
            // the registry reserve and the nullifier, applied exactly as the native reference does
            let mut nullifier = Nullifier::default();
            let nul_root_before = nullifier.root(&c);
            assert_eq!(nul_root_before, chain_nul_root, "no nullifier has been consumed before the release");
            let reg_root_before = registry.root(&c);
            let bal_before = registry.balance(&cid);
            assert_eq!(bal_before, A_LOCK, "the reserve block 131's lock funded");
            apply_releases_12(&c, registry, &mut nullifier, &[Release12 { chain_id: cid, amount: gross, nf }], h)
                .expect("the native release apply must accept");
            let bal_after = registry.balance(&cid);
            assert_eq!(bal_after, A_LOCK - gross, "the reserve is debited by the GROSS amount");
            let reg_root_after = registry.root(&c);
            assert_ne!(reg_root_before, reg_root_after, "the registry must have moved");
            let nul_root_after = nullifier.root(&c);
            assert_ne!(nul_root_before, nul_root_after, "the nullifier root must have moved");
            let coin = bridge_released_coin_12(&c, net, &dest, &nf);
            assert_eq!(coin, commitment_of_12(&c, net, &dest, &bridge_derived_salt_12(&c, &nf)),
                       "the released coin is the commitment over the derived salt");
            assert!(wire_txs.is_empty(), "block 132 carries no ordinary transaction");
            rel_pending = Some(RelPending {
                release, wit, coin, gross, burn_id,
                reg_root_before, reg_root_after, nul_root_before, nul_root_after, bal_before, bal_after,
                verdict: format!("{:?}", verdict),
                burn_pi, witness_vk_commit,
            });
        }

        // ---- EXECUTE: deletes first, then matured inserts, then tx outputs -------------------------
''')

one('''        .expect("the block must apply");
        st.commit();
''', '''        .expect("the block must apply");
        if h == RELEASE_H {
            st.create(rel_pending.as_ref().expect("the release was prepared").coin).expect("the released coin must enter S");
        }
        st.commit();
''')

one('''        // the maturing coin's slot, READ from the allocator rather than assumed
''', r'''        if h == RELEASE_H {
            let p = rel_pending.as_mut().expect("the release was prepared");
            let slot = slot_of(&st, &p.coin) as u32;
            p.release.idx = slot;
            assert_eq!(popped.len(), 1, "block 132 matures height 4's coinbase");
            assert!(slot != slot_of(&st, &popped[0]) as u32, "the released coin's slot collides with the matured insert's");
            let segs = vec![Seg { op: Op::BridgeRelease(p.release.nf, p.gross), amount: p.gross - release_fee(h, p.gross), owner: p.release.dest,
                                  salt: bridge_derived_salt_12(&c, &p.release.nf) }];
            let bridge_op_digest = bridge_op_digest_of_slots(&c, &segs, &[], &[slot]);
            let txi = wire_txs.len() as u32;
            let leaf = exec_leaf_12_release(&c, txi, slot, p.gross, &hash_two_n12(&c, &p.coin, &p.release.nf));
            assert_eq!(bridge_op_digest, hash_two_n12(&c, &exec_empty, &leaf),
                       "the circuit's bridge-op digest is the one-leaf fold of the op-4 leaf at tx_index = txs.len()");
            release_bridge_root = bridge_root_12(&c, &p.reg_root_after, &p.nul_root_after, &bridge_op_digest);
            assert_ne!(release_bridge_root, lock_bridge_root, "the release block's bridge root must move");
            release_js = Some(format!(
                "{{\n    \"chain_id\": {},\n    \"net\": {},\n    \"gross\": {},\n    \"dest\": {},\n    \"nf\": {},\n    \"burn_id\": {},\n    \
                 \"idx\": {},\n    \"coin\": {},\n    \"derived_salt\": {},\n    \"tx_index\": {},\n    \"op_type\": {},\n    \
                 \"witness_proof_bytes\": {},\n    \"witness_vk_bytes\": {},\n    \"release_vk_commit\": {},\n    \
                     \"witness_vk_commit\": {},\n    \"burn_pi\": {},\n    \"burn_pi_len\": {},\n    \
                 \"accept_verdict\": \"{}\",\n    \"fold_prod\": {},\n    \
                 \"registry_root_before\": {},\n    \"registry_root_after\": {},\n    \"nullifier_root_before\": {},\n    \"nullifier_root_after\": {},\n    \
                 \"reserve_before\": {},\n    \"reserve_after\": {},\n    \
                 \"bridge_op_digest\": {},\n    \"bridge_root_before\": {},\n    \"bridge_root_after\": {},\n    \"coinbase_fee_component\": {}\n  }}",
                js_u64(&limbs(&p.release.chain_id)), p.gross - release_fee(h,p.gross), p.gross, js_u64(&limbs(&p.release.dest)),
                js_u64(&limbs(&p.release.nf)), js_u64(&limbs(&p.burn_id)),
                slot, js_u64(&limbs(&p.coin)), js_u64(&limbs(&bridge_derived_salt_12(&c, &p.release.nf))), txi, OP_BRIDGE_RELEASE_INSERT,
                p.wit.proof_bytes.len(), p.wit.vk_bytes.len(), js_u64(&limbs(&vk_commit)),
                js_u64(&limbs(&p.witness_vk_commit)),
                format!("[{}]", p.burn_pi.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")),
                p.burn_pi.len(),
                p.verdict, std::env::var("SPECIE_FOLD_PROD").is_ok(),
                js_u64(&limbs(&p.reg_root_before)), js_u64(&limbs(&p.reg_root_after)),
                js_u64(&limbs(&p.nul_root_before)), js_u64(&limbs(&p.nul_root_after)),
                p.bal_before, p.bal_after,
                js_u64(&limbs(&bridge_op_digest)), js_u64(&limbs(&lock_bridge_root)), js_u64(&limbs(&release_bridge_root)), release_fee(h,p.gross),
            ));
        }

        // the maturing coin's slot, READ from the allocator rather than assumed
''')

one("        let execution_root = exec_digest_12_txbound(&c, &ops);\n", r'''        let mut execution_root = exec_digest_12_txbound(&c, &ops);
        if let Some(p) = &rel_pending {
            let pair = hash_two_n12(&c, &p.coin, &p.release.nf);
            let leaf = exec_leaf_12_release(&c, wire_txs.len() as u32, p.release.idx, p.gross, &pair);
            execution_root = hash_two_n12(&c, &execution_root, &leaf);
        }
''')

one("assert_eq!(ops.is_empty(), execution_root == exec_empty,",
    "assert_eq!(ops.is_empty() && rel_pending.is_none(), execution_root == exec_empty,")
one("assert_eq!(ops.is_empty(), h < maturity + 1,",
    "assert_eq!(ops.is_empty() && rel_pending.is_none(), h < maturity + 1,")

one("        let body = serialize_producer_body_v2(&[(amount, owner)], &matured_slots, &wire_txs);\n", r'''        let (rel_stmts, rel_wits): (Vec<WireReleaseGross>, Vec<WireBatchWitness>) = match &rel_pending {
            Some(p) => (vec![p.release], vec![p.wit.clone()]),
            None => (Vec::new(), Vec::new()),
        };
        let body = serialize_producer_body_batch_v2(&[(amount, owner)], &matured_slots, &wire_txs, &rel_stmts, &rel_wits);
''')
one('''        for t in &wire_txs {
            leaves.push(t.serialize());
        }
''', '''        for t in &wire_txs {
            leaves.push(t.serialize());
        }
        for (rs, rw) in rel_stmts.iter().zip(rel_wits.iter()) {
            leaves.push(batch_release_leaf(rs, rw));
        }
''')

one("bridge_root: w48(&if h == LOCK_H { lock_bridge_root } else if h == tip { tip_bridge_root } else { bridge_empty }),",
    "bridge_root: w48(&if h == RELEASE_H { release_bridge_root } else if h == LOCK_H { lock_bridge_root } else if h == TIP { tip_bridge_root } else { bridge_empty }),")

for old, new in [
    ('assert_eq!(hdrs.len() as u64, LOCK_H + 1, "every height from 0 to {LOCK_H} is present");',
     'assert_eq!(hdrs.len() as u64, RELEASE_H + 1, "every height from 0 to {RELEASE_H} is present");'),
    ('assert_eq!(cb_coin.len(), LOCK_H as usize, "expected {} coinbase coins, got {}", LOCK_H, cb_coin.len());',
     'assert_eq!(cb_coin.len(), RELEASE_H as usize, "expected {} coinbase coins, got {}", RELEASE_H, cb_coin.len());'),
    ('assert_eq!(bodies.len(), (LOCK_H + 1) as usize, "expected {} bodies, got {}", LOCK_H + 1, bodies.len());',
     'assert_eq!(bodies.len(), (RELEASE_H + 1) as usize, "expected {} bodies, got {}", RELEASE_H + 1, bodies.len());'),
    ('assert_eq!(bodies[bodies.len() - 3].0, LOCK_H - 2, "the grandparent body is not height {}", LOCK_H - 2);',
     'assert_eq!(bodies[bodies.len() - 3].0, RELEASE_H - 2, "the grandparent body is not height {}", RELEASE_H - 2);'),
    ('assert_eq!(bodies[bodies.len() - 2].0, LOCK_H - 1, "the parent body is not height {}", LOCK_H - 1);',
     'assert_eq!(bodies[bodies.len() - 2].0, RELEASE_H - 1, "the parent body is not height {}", RELEASE_H - 1);'),
    ('assert_eq!(bodies[bodies.len() - 1].0, LOCK_H, "the tip body is not height {LOCK_H}");',
     'assert_eq!(bodies[bodies.len() - 1].0, RELEASE_H, "the tip body is not height {RELEASE_H}");'),
    ('''        if smoke() { "true" } else { "false" },
        LOCK_H,
''', '''        if smoke() { "true" } else { "false" },
        RELEASE_H,
'''),
    (r'''\"lock\": {}\n}}\n",''', r'''\"lock\": {},\n  \"release\": {}\n}}\n",'''),
    ('''        lock_js.expect("block 131 locked into the registered chain"),
    );''', '''        lock_js.expect("block 131 locked into the registered chain"),
        release_js.expect("block 132 released from the funded reserve"),
    );'''),
    ('''eprintln!("wrote {} ({} headers, tip at height {LOCK_H}, ring depth {depth})",
              path.display(), hdrs.len());''',
     '''eprintln!("wrote {} ({} headers, tip at height {RELEASE_H}, ring depth {depth})",
              path.display(), hdrs.len());'''),
]:
    one(old, new)

out = R / "prover/fold/specie-fold/tests/tier1_chain_release_produce.rs"
out.write_text(s)
print("wrote", out, "-", s.count("\n"), "lines")
