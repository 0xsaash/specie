#!/usr/bin/env python3
"""Mutation matrix for the fold's permissionless bridge-release welds.

Each row neutralizes one weld (a connect or connect_word, or a range check) in the fold sources
under prover/fold/specie-fold/src (testkit, screen, abi, fold_core) and runs the guard test that
forges the matching mismatch, with every component proof valid for the forged choice. KILLED
means the weld is the sole rejector; SURVIVED names a backstopping weld and is recorded as such.
Rows may be anchored to a source marker so only the intended copy of a repeated weld is changed.
Run: python3 ci/mutants_fold_release.py [name-filter]; shared harness in ci/mutants_lib.py.
"""

import os
import re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutants_lib import ROOT, RunDir, HarnessError, baseline, cargo_test, finalize, guard_fail_verdict, main_guard, mutation_diff, require_clean, select_rows
import subprocess

FOLD = os.path.join(ROOT, "prover/fold/specie-fold")
SRC = os.path.join(FOLD, "src/testkit.rs")
SRC_SCREEN = os.path.join(FOLD, "src/screen.rs")
SRC_ABI = os.path.join(FOLD, "src/abi.rs")
SRC_CORE = os.path.join(FOLD, "src/fold_core.rs")
MUTABLE = [SRC, SRC_SCREEN, SRC_ABI, SRC_CORE]

EFFECT = "release_bridged_effect_binding"
EFFECT_FN = "burn_effect_bindings_reject_every_field_mismatch"
COMPONENT = "release_bridged_component"
COMPONENT_FN = "bridged_release_binds_burn_to_registered_chain"

ANCHOR_WELDS = "// ---- the ORIGINAL five-part release welds (identical to wrap_composed_release) ----"

MUTANTS = [
    ("CONTROL amount==GROSS (inflation)",
     [("b.connect(bp.public_inputs[PI_AMOUNT], gross_lo);", "b.connect(gross_lo, gross_lo);"),
      ("b.connect(bp.public_inputs[PI_AMOUNT + 1], gross_hi);", "b.connect(gross_hi, gross_hi);")],
     EFFECT, EFFECT_FN, "KILLED (harness self-check — the amount!=GROSS inflation forgery must be caught by this weld alone)"),

    ("lock op-fold idx_lo == 0 (PI 38)",
     [("b.connect(bo.public_inputs[38], zero_slot);", "b.connect(zero_slot, zero_slot);")],
     "bridge_opfold_slot_pins", "lock_opfold_with_a_slot_is_unprovable", "KILLED — a lock op word carrying a low-limb slot proves without the pin"),
    ("lock op-fold idx_hi == 0 (PI 39)",
     [("b.connect(bo.public_inputs[39], zero_slot);", "b.connect(zero_slot, zero_slot);")],
     "bridge_opfold_slot_pins", "lock_opfold_with_a_high_slot_is_unprovable", "KILLED — a lock op word carrying a high-limb slot proves without the pin"),
    ("register op-fold idx_lo == 0 (PI 38)",
     [("b.connect(of.public_inputs[38], zero_slot);", "b.connect(zero_slot, zero_slot);")],
     "bridge_opfold_slot_pins", "register_opfold_with_a_slot_is_unprovable", "KILLED — a register op word carrying a low-limb slot proves without the pin"),
    ("register op-fold idx_hi == 0 (PI 39)",
     [("b.connect(of.public_inputs[39], zero_slot);", "b.connect(zero_slot, zero_slot);")],
     "bridge_opfold_slot_pins", "register_opfold_with_a_high_slot_is_unprovable", "KILLED — a register op word carrying a high-limb slot proves without the pin"),

    ("vk_commit == param5 (witnessed VK is the registered one)",
     [("crate::pi_view::connect_word(&mut b, commit_w, cfv.release_vk_commit());", "")],
     COMPONENT, COMPONENT_FN, "KILLED — the sole block on substituting a rogue release-verifier VK"),

    ("burn.dest == coin.dest (fund theft)",
     [("crate::pi_view::connect_word(&mut b, burn.dest_owner(), coin_v.dest_owner());", "")],
     EFFECT, EFFECT_FN, "KILLED — verify a burn for dest X, pay attacker Y"),

    ("burn.nf == coin.nf (double-release)",
     [("crate::pi_view::connect_word(&mut b, burn.nf(), coin_v.nf());", "")],
     EFFECT, EFFECT_FN, "KILLED — spend one burn under two nullifiers"),

    ("burn.anchor == param3 (stale anchor)",
     [("crate::pi_view::connect_word(&mut b, burn.anchored_head(), cfv.anchor_genesis());", "")],
     EFFECT, EFFECT_FN, "KILLED — burn attests a head != the registered anchor"),

    ("burn.contract == param2 (wrong contract)",
     [("crate::pi_view::connect_word(&mut b, burn.burn_contract(), cfv.burn_contract());", "")],
     EFFECT, EFFECT_FN, "KILLED — burn from an unregistered contract"),

    ("chain_id == burn.chain (cross-chain containment)",
     [("crate::pi_view::connect_word(&mut b, cfv.chain_id(), burn.remote_chain_id());", "")],
     EFFECT, EFFECT_FN, "KILLED — the weld 2 case changes only recovery_rule to isolate cfp.chain==burn.chain."),

    ("burn.chain == debit.chain (cross-chain containment)",
     [("b.connect(bp.public_inputs[PI_CHAIN + i], dw.public_inputs[24 + i]);", "b.connect(bp.public_inputs[PI_CHAIN + i], bp.public_inputs[PI_CHAIN + i]);")],
     "rogue_translator_cross_chain_release", "rogue_translator_cross_chain_release_is_unprovable",
     "KILLED — the sole cross-chain containment weld. The rogue translator test decouples burn chain X from nullifier chain Z while satisfying the other welds; neutralizing this weld permits a debit from chain Z against chain X."),

    ("weld-1 coin.nf == null.nf (mint-here / retire-there)",
     [("b.connect(co.public_inputs[24 + i], nw.public_inputs[24 + i]);", "b.connect(co.public_inputs[24 + i], co.public_inputs[24 + i]);")],
     "release_bridged_digest_welds", "weld1_coin_nf_ne_null_nf_is_unprovable",
     "KILLED (confirmed) — the SOLE link coin.nf==null.nf; mint a coin for nf_A but retire nullifier nf_B without it.",
     ANCHOR_WELDS),

    ("weld-2 coin.nf == pair.b (digest lane commits the coin nf)",
     [("b.connect(co.public_inputs[24 + i], pr.public_inputs[12 + i]);", "b.connect(co.public_inputs[24 + i], co.public_inputs[24 + i]);")],
     "release_bridged_digest_welds", "weld2_coin_nf_ne_pair_b_is_unprovable",
     "KILLED (confirmed) — the SOLE link pair.b==coin.nf; the op-digest lane would commit a nf other than the coin's.",
     ANCHOR_WELDS),

    ("weld-3 coin.coin(RC) == pair.a (digest lane commits the coin RC)",
     [("b.connect(co.public_inputs[36 + i], pr.public_inputs[i]);", "b.connect(co.public_inputs[36 + i], co.public_inputs[36 + i]);")],
     "release_bridged_digest_welds", "weld3_coin_rc_ne_pair_a_is_unprovable",
     "KILLED (confirmed) — the SOLE link pair.a==coin.RC; the op-digest lane would commit a RC other than the coin's.",
     ANCHOR_WELDS),

    ("weld-4 pair.pair == opfold.pair (op-fold folds THIS pair)",
     [("b.connect(pr.public_inputs[24 + i], of.public_inputs[14 + i]);", "b.connect(pr.public_inputs[24 + i], pr.public_inputs[24 + i]);")],
     "release_bridged_digest_welds", "weld4_pair_ne_opfold_pair_is_unprovable",
     "KILLED (confirmed) — the SOLE link opfold.pair==pair.pair; the folded op-digest would be decoupled from the coin/pair.",
     ANCHOR_WELDS),

    ("weld-6 debit.chain_id == null.chain_id (debit and retire the SAME chain)",
     [("b.connect(dw.public_inputs[24 + i], nw.public_inputs[36 + i]);", "b.connect(dw.public_inputs[24 + i], dw.public_inputs[24 + i]);")],
     "release_bridged_digest_welds", "weld6_debit_chain_ne_null_chain_is_unprovable",
     "KILLED (confirmed) — the SOLE link debit.chain==null.chain; debit chain X's reserve while retiring chain Y's nullifier without it.",
     ANCHOR_WELDS),

    ("in-circuit suffix pin (bp PI[84,92) connected to the designated commitment)",
     [("b.connect(bp.public_inputs[specie_prover::bridge_verify::NUM_PIS + k], want);", None)],
     "release_bridged_component", "bridged_release_refuses_a_forged_preprocessed_table",
     "KILLED — with the suffix connects neutralized the aggregate COMPOSES a release whose inner proof authenticates a table the chain never designated, which is the whole of the suffix pin interface defect.",
     ANCHOR_WELDS),
    ("native suffix pin (accept_release_stateless requires PI[84,92) == D_release)",
     [(SRC_SCREEN,
       "    if !(suffix_ok\n        && eq(PI_AMOUNT, &want_amount)",
       "    if !(true // MUTATION: the suffix comparison neutralized\n        && eq(PI_AMOUNT, &want_amount)")],
     "release_preproc_pin", "a_forged_preprocessed_table_is_refused_by_native_acceptance",
     "KILLED — the native comparison is the only thing between a verified-but-differently-tabled proof and acceptance; without it the forged release returns Foldable.",
     None),
    ("floor gate net >= FLOOR (the 16-bit range check on net_hi - borrow)",
     [("let _ = b.split_le(hi, 16);", "let _ = hi;")],
     "release_bridged_component", "bridged_release_binds_burn_to_registered_chain",
     "KILLED — the range check on `net_hi − borrow` is the SOLE in-circuit enforcement of net ≥ FLOOR; without it the sub-FLOOR release PROVES and the guard's negative flips.",
     ANCHOR_WELDS),
    ("nullifier authentic predecessor (nonmem.leaf_old == A.leaf_old)",
     [("b.connect(no.public_inputs[i], fa.public_inputs[i]);", "b.connect(no.public_inputs[i], no.public_inputs[i]);")],
     "indexed_insert_obligations", "nullifier_insert_fake_predecessor_is_a_witness_conflict",
     "KILLED expected — the fabricated-predecessor decode (successor index +1, real low leaf folded) is rejected by this weld alone",
     "pub fn wrap_composed_release_nullifier("),
    ("nullifier valid gap (nullifier_leaf.v == nonmem.key)",
     [("b.connect(nl.public_inputs[37 + i], no.public_inputs[24 + i]);", "b.connect(nl.public_inputs[37 + i], nl.public_inputs[37 + i]);")],
     "indexed_insert_obligations", "nullifier_insert_distinct_key_is_a_witness_conflict",
     "KILLED expected — the distinct-key forgery (gap proven for B, the present A inserted) is rejected by this weld alone",
     "pub fn wrap_composed_release_nullifier("),
    ("nullifier preserved predecessor (spliced.leaf == A.leaf_new)",
     [("b.connect(nls.public_inputs[25 + i], fa.public_inputs[12 + i]);", "b.connect(nls.public_inputs[25 + i], nls.public_inputs[25 + i]);")],
     "indexed_insert_obligations", "nullifier_insert_broken_spliced_leaf_is_a_witness_conflict",
     "KILLED expected — the written predecessor (index +1) vs the honest decode is rejected by this weld alone",
     "pub fn wrap_composed_release_nullifier("),
    ("nullifier root continuity (A.new_root == B.old_root)",
     [("b.connect(fa.public_inputs[36 + i], fb.public_inputs[24 + i]);", "b.connect(fa.public_inputs[36 + i], fa.public_inputs[36 + i]);")],
     "indexed_insert_obligations", "nullifier_insert_root_discontinuity_is_a_witness_conflict",
     "KILLED expected — fold B over the pre-splice tree (opening also in the old root, so opening-root weld holds) is rejected by this weld alone",
     "pub fn wrap_composed_release_nullifier("),
    ("register inherited successor (new leaf fields 30..43 == low's original)",
     [("for i in 30..43 { b.connect(rl.public_inputs[i], rlo.public_inputs[i]); }", "for i in 30..43 { b.connect(rl.public_inputs[i], rl.public_inputs[i]); }")],
     "indexed_insert_obligations", "register_wrong_successor_is_a_witness_conflict",
     "KILLED expected — the +∞ successor (index honest) is rejected by this weld alone",
     "pub fn wrap_composed_register("),

    ("inherited successor next_value (new.next_value == nonmem.low_next)",
     [("b.connect(nl.public_inputs[24 + i], no.public_inputs[36 + i]);", "b.connect(nl.public_inputs[24 + i], nl.public_inputs[24 + i]);")],
     "indexed_insert_obligations", "nullifier_insert_wrong_successor_is_a_witness_conflict",
     "KILLED — the value-only witness (index honest) is rejected by this weld alone: without it a new leaf with successor +∞ composes (the true successor is orphaned ⇒ replay).",
     "pub fn wrap_composed_release_nullifier("),
    ("inherited successor next_index (new.next_index == nonmem.low_next_index)",
     [("b.connect(nl.public_inputs[36], no.public_inputs[48]);", "b.connect(nl.public_inputs[36], nl.public_inputs[36]);")],
     "indexed_insert_obligations", "nullifier_insert_wrong_successor_index_is_a_witness_conflict",
     "KILLED — the index-only witness (value honest) is rejected by this weld alone. (The first run forged BOTH fields in one witness and both rows SURVIVED — each weld backstopped the other; the witnesses were split so each weld is the sole rejector.)",
     "pub fn wrap_composed_release_nullifier("),
    ("empty destination (nullifier: B.leaf_old == ZERO12)",
     [("b.connect(fb.public_inputs[i], zero);                            // B.leaf_old == EMPTY (ZERO12)", "b.connect(fb.public_inputs[i], fb.public_inputs[i]);")],
     "indexed_insert_obligations", "nullifier_insert_occupied_destination_is_a_witness_conflict",
     "KILLED — without it fold B may overwrite an existing nullifier leaf (un-consuming it) with a root that still chains.",
     "pub fn wrap_composed_release_nullifier("),
    ("empty destination (register: B.leaf_old == ZERO12)",
     [("for i in 0..12 { b.connect(fb.public_inputs[i], zero); }", "for i in 0..12 { b.connect(fb.public_inputs[i], fb.public_inputs[i]); }")],
     "indexed_insert_obligations", "register_occupied_destination_is_a_witness_conflict",
     "KILLED — without it a register may overwrite an existing chain's leaf.",
     "pub fn wrap_composed_register("),
    ("index linkage (nullifier: B.index == spliced.next_index)",
     [("b.connect(fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], nls.public_inputs[24]);", "b.connect(nls.public_inputs[24], nls.public_inputs[24]);")],
     "indexed_insert_obligations", "nullifier_insert_wrong_index_is_a_witness_conflict",
     "KILLED — without it fold B may write a slot the predecessor does not point at (a root the native authority never computes).",
     "pub fn wrap_composed_release_nullifier("),
    ("index linkage (register: B.index == spliced.next_index)",
     [("b.connect(fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], rls.public_inputs[42]);", "b.connect(rls.public_inputs[42], rls.public_inputs[42]);")],
     "indexed_insert_obligations", "register_wrong_index_is_a_witness_conflict",
     "KILLED — as the nullifier row, on the register side.",
     "pub fn wrap_composed_register("),
    ("allocation opening root (nullifier: opening(index-1) in the new root)",
     [("for i in 0..12 { b.connect(prev_root[i], fb.public_inputs[24 + i]); } // opening(index − 1) ∈ the prior root (allocation, nullifier)",
       "for i in 0..12 { b.connect(prev_root[i], prev_root[i]); }")],
     "indexed_insert_obligations", "nullifier_insert_forged_predecessor_opening_is_a_witness_conflict",
     "KILLED — without the root weld a forged non-EMPTY opening of slot h passes the occupancy assert and the skipped-slot insert composes.",
     "pub fn wrap_composed_release_nullifier("),
    ("allocation occupancy (nullifier: leaf(index-1) != EMPTY)",
     [("b.assert_zero(prev_all_zero.target);                                // slot index − 1 is OCCUPIED (allocation, nullifier)",
       "let _ = prev_all_zero;")],
     "indexed_insert_obligations", "nullifier_insert_skipped_slot_is_a_witness_conflict",
     "KILLED — without the occupancy assert the truthful (EMPTY) opening of slot h is accepted and the insert at h+1 composes (slot h skipped).",
     "pub fn wrap_composed_release_nullifier("),
    ("allocation opening root (register: opening(index-1) in the new root)",
     [("for i in 0..12 { b.connect(prev_root[i], fb.public_inputs[24 + i]); } // opening(index − 1) ∈ the prior root (allocation, register)",
       "for i in 0..12 { b.connect(prev_root[i], prev_root[i]); }")],
     "indexed_insert_obligations", "register_forged_predecessor_opening_is_a_witness_conflict",
     "KILLED — as the nullifier row, on the register side.",
     "pub fn wrap_composed_register("),
    ("allocation occupancy (register: leaf(index-1) != EMPTY)",
     [("b.assert_zero(prev_all_zero.target);                                // slot index − 1 is OCCUPIED (allocation, register)",
       "let _ = prev_all_zero;")],
     "indexed_insert_obligations", "register_skipped_slot_is_a_witness_conflict",
     "KILLED — as the nullifier row, on the register side.",
     "pub fn wrap_composed_register("),
    ("balance direction (debit: is_debit == 1 — a release cannot be proven as a credit)",
     [("b.connect(bw.public_inputs[10], dir_debit);                       // is_debit == 1 (a release DEBITS the reserve)",
       "b.connect(bw.public_inputs[10], bw.public_inputs[10]);")],
     "balance_direction_obligations", "release_debit_proven_as_credit_is_a_witness_conflict",
     "KILLED — without the weld the credited entry + an is_debit=0 balance proof compose as a release: the reserve grows by gross while net is minted (the index linkage minting direction).",
     "pub fn wrap_composed_debit("),
    ("balance direction (lock: is_debit == 0 — a lock cannot be proven as a debit)",
     [("b.connect(bw.public_inputs[10], dir_credit);                      // is_debit == 0 (a lock CREDITS the reserve)",
       "b.connect(bw.public_inputs[10], bw.public_inputs[10]);")],
     "balance_direction_obligations", "lock_proven_as_debit_is_a_witness_conflict",
     "KILLED — without the weld the debited entry + an is_debit=1 balance proof compose as a lock.",
     "pub fn wrap_composed_lock("),
    ("B3.2 mint chain (mc.cid == lo.cid — a lock cannot credit one chain while its mint opens to another)",
     [("for i in 0..12 { b.connect(mc.public_inputs[i], lo.public_inputs[i]); }          // mc.committed chain_id == credited leaf chain_id (regleaf CHAIN_ID = PI[0..12])",
       "for i in 0..12 { b.connect(mc.public_inputs[i], mc.public_inputs[i]); }")],
     "mint_chain_weld_obligations", "lock_mint_over_another_chain_is_a_witness_conflict",
     "KILLED — without the weld the honest credit of `cid` composes with a mint (and digest) opening to `other_cid`: the foreign minter reads a chain the lock never funded.",
     "pub fn wrap_composed_lock_with_opfold_slot("),
    ("B3.2 mint output (mc.C == lp.mint — the folded mint is the commitment derived over the credited chain)",
     [("for i in 0..12 { b.connect(mc.public_inputs[37 + i], lp.public_inputs[2 + i]); } // mc.C == lock pair's mint (lockpair MINT = PI[2..14]) ⇒ the folded mint provably opens to the credited chain",
       "for i in 0..12 { b.connect(mc.public_inputs[37 + i], mc.public_inputs[37 + i]); }")],
     "mint_chain_weld_obligations", "lock_pair_mint_not_the_commitment_is_a_witness_conflict",
     "KILLED — without the weld the mint component is decorative: the pair (and digest) fold any word.",
     "pub fn wrap_composed_lock_with_opfold_slot("),
    ("balance amount (lock: lockpair.a_lock == balance.amount — a lock cannot credit more than its a_lock)",
     [("for i in 0..2 { b.connect(lp.public_inputs[i], bw.public_inputs[8 + i]); }       // lockpair.a_lock == balance.amount",
       "for i in 0..2 { b.connect(lp.public_inputs[i], lp.public_inputs[i]); }")],
     "balance_direction_obligations", "lock_amount_decoupled_from_lock_pair_is_a_witness_conflict",
     "KILLED — without the weld an entry credited a_lock+1 with a valid balance proof of a_lock+1 composes as a lock of a_lock (reserve from nothing).",
     "pub fn wrap_composed_lock_with_opfold_slot("),
    ("balance amount (release weld-7: debit.amount == net + F_FEE — a release cannot debit less than gross)",
     [("    b.connect(dw.public_inputs[36], gross_lo);\n", "    b.connect(dw.public_inputs[36], dw.public_inputs[36]);\n"),
      ("    b.connect(dw.public_inputs[37], gross_hi);\n", "    b.connect(dw.public_inputs[37], dw.public_inputs[37]);\n")],
     "release_bridged_digest_welds", "weld7_debit_amount_ne_gross_is_unprovable",
     "KILLED — without the weld a reserve debited gross−1 with a valid balance proof of gross−1 assembles under a burn attesting gross.",
     ANCHOR_WELDS),
    ("op4 op_type == 4 (the folded op is a RELEASE)",
     [("b.connect(of.public_inputs[12], four);", "b.connect(of.public_inputs[12], of.public_inputs[12]);")],
     "release_bridged_digest_welds", "optype_not_4_is_unprovable",
     "KILLED (confirmed) — the SOLE in-fold check that the folded op is op-4; an op-5 op-fold composes as a release without it.",
     ANCHOR_WELDS),

    ("PL1 prev-aggregate decode precedes the state advance (specie_fold_prove)",
     [(SRC_ABI, "        let prev_slice;",
       "        let mut bad_prev = false; // MUTATION: the decode's refusal deferred past the advance\n        let prev_slice;"),
      (SRC_ABI, "            let p = prover.decode_aggregate(prev_slice).ok()?;\n            // Shape before index. Everything below reads this vector at fixed offsets (R_latest\n            // at 12, id_latest at 40, and the welds that follow); a DECODABLE but short vector would\n            // make one of those an out-of-range index, i.e. a panic, which this entry can only map to\n            // its halt-class rc 4 + poison. A malformed caller blob would then read as a chain halt. The\n            // length check makes it what it is: malformed INPUT, rc 2, on an unchanged tip.\n            if p.public_inputs.len() < crate::fold_core::AGG_MIN_PIS {\n                if dbg { eprintln!(\"[fold_prove rc2] prev aggregate decoded but carries {} public inputs, below the {} a well-shaped aggregate has \u2014 malformed prev, not a halt.\", p.public_inputs.len(), crate::fold_core::AGG_MIN_PIS); }\n                return None;\n            }\n            Some(p)\n",
       "            // MUTATION: the refusal is DEFERRED past the advance \u2014 prev_proof becomes None, the welds\n            // below compare against genesis and pass, the block proves and the tip moves, and only then\n            // does the `bad_prev` check fire. This is the shape the defect had.\n            let decoded = prover.decode_aggregate(prev_slice).ok()\n                .filter(|p| p.public_inputs.len() >= crate::fold_core::AGG_MIN_PIS);\n            if decoded.is_none() { bad_prev = true; }\n            decoded\n"),
      (SRC_ABI, "        let r_new = prover.tree_root();",
       "        if bad_prev { return None } // MUTATION: refuse only AFTER the tree/ring/height advanced\n        let r_new = prover.tree_root();")],
     "cabi_network_and_atomicity", "a_malformed_prev_aggregate_leaves_a_usable_handle_on_an_unchanged_tip",
     "KILLED — with the refusal deferred past the advance the guard sees rc 2 on a tip that MOVED (and the handle poisoned by the state_advanced guard), which is the node-desync defect; the ordering is the sole thing preventing it.",
     None),
    ("PL1 undesignated network_id is refused, never defaulted (both C constructors)",
     [(SRC_ABI, "        None => return core::ptr::null_mut(), // not a designated network \u21d2 refuse, never default",
       "        None => specie_prover::signing_domain::Network::Mainnet, // MUTATION: default instead of refusing"),
      (SRC_ABI, "        None => return core::ptr::null_mut(), // not a designated network \u21d2 refuse, never default",
       "        None => specie_prover::signing_domain::Network::Mainnet, // MUTATION: default instead of refusing")],
     "cabi_network_and_atomicity", "an_undesignated_network_id_is_refused_by_both_constructors",
     "KILLED — with the refusal replaced by a default, network_id 0 (what an un-updated caller sends when fri_mode is 0) builds a MAINNET prover, and the guard's first id is accepted.",
     None),

    ("PL2 FoldCore::fold establishes its own signing context",
     [(SRC_CORE, "        let _dom = crate::TraceDomainGuard::set(net, entering_height(prev_agg));",
       "        // MUTATION: the signing-context guard removed from the trace-building entry")],
     "cabi_network_and_atomicity", "the_stateless_fold_builds_under_its_own_network_domain",
     "KILLED — with the guard gone from the trace-building entry, a fold driven under a foreign ambient domain attests digests for a network this chain never authorized, and the wrapper's guard cannot see it.",
     None),
    ("PL2 prev-aggregate PI count is checked before the indexed reads",
     [(SRC_ABI,
       "            if p.public_inputs.len() < crate::fold_core::AGG_MIN_PIS {",
       "            if false { // MUTATION: the shape check removed, so a short vector reaches an indexed read")],
     "cabi_network_and_atomicity", "a_malformed_prev_aggregate_leaves_a_usable_handle_on_an_unchanged_tip",
     "KILLED — the guard now feeds a decoded envelope whose public-input vector is shorter than "
     "AGG_MIN_PIS (rewritten from a real aggregate). Without the count check an indexed read panics "
     "into rc 4 and poisons the handle; with it the call is rc 2 on an unchanged tip.",
     None),
    ("PL2 rc 6 holds the completed aggregate",
     [(SRC_ABI, "        prover.hold_aggregate(encoded);",
       "        // MUTATION: the completed aggregate is DROPPED instead of held")],
     "cabi_network_and_atomicity", "a_too_small_output_buffer_holds_the_aggregate_instead_of_losing_it",
     "KILLED — without the hold the take reports nothing held, so the block's proof is gone on a tip that already advanced and the node's only route forward is a reset and a re-mine of work it had already done.",
     None),
]

def restore():
    """Reverts all mutable fold sources with git checkout."""
    subprocess.run(["git", "checkout", "--", *MUTABLE], cwd=ROOT, check=True)

def apply(pairs, anchor=None):
    """Applies replacements (after the anchor if given) to all files, or none; false on a miss."""
    by_file = {}
    for pr in pairs:
        f, find, repl = (SRC, pr[0], pr[1]) if len(pr) == 2 else pr
        by_file.setdefault(f, []).append((find, repl))
    staged = {}
    for f, edits in by_file.items():
        s = open(f).read()
        start = 0
        if anchor is not None:
            i = s.find(anchor)
            if i >= 0:
                start = i
            elif f == SRC:
                return False
        for find, repl in edits:
            j = s.find(find, start)
            if j < 0:
                return False
            repl = neutralize(find) if ("b.connect(" in find or "connect_word(" in find) else repl
            s = s[:j] + repl + s[j + len(find):]
        staged[f] = s
    for f, s in staged.items():
        open(f, "w").write(s)
    return True

CONNECT_RE = re.compile(r"b\.connect\(([^,]+),\s*([^()]+)\);")
CONNECT_WORD_RE = re.compile(r"(?:crate::pi_view::)?connect_word\((&mut )?b,\s*([^,]+),\s*(.+?)\);")
def neutralize(find):
    """Rewrites connect statements so both sides stay wired to fresh unconstrained targets."""
    def sub(m):
        x, y = m.group(1).strip(), m.group(2).strip()
        return ("{ let __mx = b.add_virtual_target(); b.connect(%s, __mx); "
                "let __my = b.add_virtual_target(); b.connect(%s, __my); }" % (x, y))
    def sub_word(m):
        bref, x, y = m.group(1) or "", m.group(2).strip(), m.group(3).strip()
        return ("{ for __t in %s.limbs() { let __m = b.add_virtual_target(); b.connect(__t, __m); } "
                "for __t in %s.limbs() { let __m = b.add_virtual_target(); b.connect(__t, __m); } }" % (x, y))
    if "connect_word(" in find:
        out, n = CONNECT_WORD_RE.subn(sub_word, find)
        assert n >= 1, f"neutralize: no connect_word statement in {find!r}"
        return out
    out, n = CONNECT_RE.subn(sub, find)
    assert n >= 1, f"neutralize: no connect statement in {find!r}"
    return out

def main():
    selected = select_rows(MUTANTS, sys.argv)
    require_clean(MUTABLE)
    rd = RunDir("fold_release")
    restore()
    for tf, fn in sorted({(e[2], e[3]) for e in selected}):
        baseline(f"guard {tf}::{fn}", lambda log, tf=tf, fn=fn: cargo_test(FOLD, tf, fn, log), rd)
    rows = []
    for entry in selected:
        name, pairs, tf, fn, exp = entry[:5]
        anchor = entry[5] if len(entry) > 5 else None
        slug = rd.slug(name)
        row = {"name": name, "expected": exp, "logs": [], "diff": None}
        if not apply(pairs, anchor):
            restore()
            row.update(verdict="APPLY-ERR", detail="a find string (or its anchor) is absent from the source"); rows.append(row)
            print(f"  {name:52} -> APPLY-ERR", flush=True); continue
        row["diff"] = rd.write(f"{slug}.diff", "".join(mutation_diff(f) for f in MUTABLE))
        guard = cargo_test(FOLD, tf, fn, os.path.join(rd.path, f"{slug}.guard.log"))
        row["logs"].append(guard.log)
        restore()
        if guard.status == "PASS":
            v, d = "SURVIVED", guard.detail
        elif guard.status == "FAIL":
            v, d = guard_fail_verdict(guard, broken_marker="positive baseline")
        else:
            v, d = guard.status, guard.detail
        row.update(verdict=v, detail=d); rows.append(row)
        print(f"  {name:52} -> {v}", flush=True)
    return finalize("fold_release", rows, rd, "FOLD RELEASE-WELD MUTATION MATRIX", expected_rows=[e[0] for e in MUTANTS])

if __name__ == "__main__":
    raise SystemExit(main_guard(main))
