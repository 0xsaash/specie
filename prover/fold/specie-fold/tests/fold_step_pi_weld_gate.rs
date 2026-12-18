//! Static gate that every security public input of the production fold circuit is welded.
//!
//! The fold step circuit built by `build_cyclic_ivc_canonicity_classed` (canonicity.rs) fixes the
//! consensus fold verifying key. A dropped `builder.connect` there leaves a public input bound to
//! nothing, and neither the bridge weld gate nor the Lean proofs reach fold connects.
//! This gate reads source without proving and checks that each security public input has its connect
//! fragment, that the virtual proofs the circuit verifies match a manifest, that the native precheck
//! equalities exist, and that production reaches the classed builder rather than a demo one. It is
//! registered-tier evidence: a present fragment shows the weld was not silently dropped or reworded.
//! Fragments are distinctive source substrings, so a reworded connect needs its manifest row updated.

use std::fs;
use std::path::PathBuf;

fn read_src(rel: &str) -> String {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(rel);
    let raw = fs::read_to_string(&p).unwrap_or_else(|e| panic!("cannot read {}: {e}", p.display()));
    raw.lines()
        .map(|l| match l.find("//") {
            Some(i) => &l[..i],
            None => l,
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Returns the body of `pub fn func(` up to the first `end_marker` after it.
fn body_of<'a>(src: &'a str, func: &str, end_marker: &str) -> &'a str {
    let start = src
        .find(&format!("pub fn {func}("))
        .unwrap_or_else(|| panic!("{func} not found"));
    let after = &src[start..];
    let end = after
        .find(end_marker)
        .unwrap_or_else(|| panic!("{func}: end marker `{end_marker}` not found"));
    &after[..end]
}

/// Returns the classed production builder body, up to the end of its weld emission.
fn classed_body(canon: &str) -> &str {
    body_of(canon, "build_cyclic_ivc_canonicity_classed", "builder.try_build_with_options")
}

const CONNECTS: &[(&str, &str)] = &[
    ("builder.connect(sel_sum, one)", "class one-hot: exactly one class VK selected (Σ sel == 1)"),
    ("builder.connect(pow_words[PW_OFF_STATEROOT + i], new_root[i])", "R′: header stateRoot == selected-class new_root"),
    ("builder.connect(pow_words[PW_OFF_RINGROOT + i], ring_q_new[i])", "Q′: header ringRoot == ring wrap q_new"),
    ("builder.connect(pow_words[PW_OFF_EXECROOT + i], op_digest[i])", "executionRoot == selected-class boundary-aware op-digest"),
    ("builder.connect(pow_words[PW_OFF_BRIDGEROOT + i], z)", "bridgeRoot zero-pinned on the v1 (bridge=None) fold"),
    ("builder.connect(pow_words[PW_OFF_BRIDGEROOT + i], bridge_root[i])", "bridgeRoot == c_bridge_fold_weld output when bridge=Some"),
    ("builder.connect(pow_words[PW_OFF_BASEFEE + i], acc)", "baseFee: header baseFee == selected-class PI_FEE"),
    ("let tgt_pi = c_nbits_to_target(", "work target: c_nbits_to_target(nBits) decoded"),
    ("builder.connect(tgt_pi[s], work.statement()[specie_prover::air::work24::PI_TARGET + s])", "work target: decoded nBits WELDED to work.PI_TARGET"),
    ("builder.assert_one(le)", "PoW ≤ target: LE hashPow ≤ target scan"),
    ("builder.sub(id_in, pow_words[PW_OFF_HASHPREV + g])", "hashPrev: id_in − header hashPrev (asserted zero below)"),
    ("builder.connect(height, new_height)", "chain height == inner_height + 1 (or 0 on BASE)"),
    ("builder.connect(ring_slot, slot_expected)", "ring slot == new_height mod 2^ring_depth (no early maturity)"),
    ("builder.connect(ring_leaf_new[i], leaf_new_fold[i])", "coinbase → ring: this block's coinbase slot leaf (two-lane, absent lane masked) enters the ring"),
    ("builder.connect(ring_leaf_old[i], leaf_old_fold[i])", "matured leaf: popped ring slot == the (two-lane) coin(s) maturing into S"),
    ("builder.connect(network[l], inner_network[l])", "preservation: the carried network is the inner step's"),
    ("let net_sel = c_pin_network_from_genesis(&mut builder, &id_initial, &network)", "base case: the network is decided from the genesis table"),
    ("builder.connect(network[l], acc)", "block weld: the selected class proof's PI_NETWORK IS the carried network"),
    ("let hcanon_bits = crate::gadgets::c_canonical_msg_word(&mut builder, new_height)",
     "tx-expiry H, link 1/3: the height bits are the CANONICAL decomposition of new_height (not free bits)"),
    ("crate::gadgets::c_bind_height_limbs(&mut builder, &hcanon_bits, h_lo, h_hi)",
     "tx-expiry H, link 2/3: the selected-class PI_HEIGHT limbs are bound to those canonical bits"),
    ("builder.connect(r_latest[i], new_root[i])", "R thread: r_latest == new_root"),
    ("builder.connect(initial_root[i], inner_initial[i])", "R thread: initial_root == inner R_initial"),
    ("specie_prover::ring_w24::q_genesis_at(&c24, ring_depth)", "Q genesis: q_initial pinned to the empty-ring genesis root"),
    ("builder.connect(q_initial[i], inner_q_initial[i])", "Q thread: q_initial == inner q_initial"),
    ("builder.connect(reg_initial[i], inner_reg_initial[i])", "bridge thread: reg_initial == inner reg_initial"),
    ("builder.connect(reg_latest[i], reg_latest_out[i])", "bridge thread: reg_latest == weld output"),
    ("builder.connect(null_initial[i], inner_null_initial[i])", "bridge thread: null_initial == inner null_initial"),
    ("builder.connect(null_latest[i], null_latest_out[i])", "bridge thread: null_latest == weld output"),
    ("c_bridge_fold_weld(", "bridge weld: aggregate threaded + bd_out welded (callee, see HELPER_WELDS)"),
    ("c_pow_hash_combiner(&mut builder, &c24, &pow_words)", "PoW combiner reconstructed in-circuit from pow_words"),
    ("builder.sub(r_in, old_root[i])", "R thread ENTERING weld: (condition?inner_latest:initial_root) == block old_root"),
    ("builder.sub(q_in, ring_q[i])", "Q thread ENTERING weld: (condition?inner_q_latest:q_initial) == ring entering root Q"),
    ("builder.connect(id_latest[g], id_groups[g])", "id_latest exposed == in-circuit id_groups (this block's header id)"),
    ("builder.connect(q_latest[i], ring_q_new[i])", "q_latest exposed == ring wrap q_new (Q′)"),
    ("builder.connect(cum_latest[g], lo)", "cum_latest exposed == running cumulative work (low 16 bits per group)"),
    ("builder.connect(sel_witnessed, sel_canonical)", "block preprocessed commitment pinned to canonical (per selected class)"),
    ("lab_selected_block_key(&mut builder, &class_sel, &class_set.block_wrap_vds)", "the class VK mux is built from the BAKED class VKs (the keys themselves are pinned by d1b, which this body cannot see)"),
    ("builder.constant_verifier_data::<C>(bi.agg_vd)", "bridge aggregate VK BAKED (constant)"),
];

const HELPER_WELDS: &[(&str, &str, &str, &str)] = &[
    (
        "src/gadgets.rs",
        "c_bind_height_limbs",
        "b.connect(h_lo, lo_expected)",
        "tx-expiry H: the LOW height limb is connected to le_sum(hcanon_bits[0..16])",
    ),
    (
        "src/gadgets.rs",
        "c_bind_height_limbs",
        "b.connect(h_hi, hi_expected)",
        "tx-expiry H: the HIGH height limb is connected to le_sum(hcanon_bits[16..32])",
    ),
    (
        "src/gadgets.rs",
        "c_bridge_fold_weld",
        "let d_bd_out = b.sub(agg_pis[60 + i], block_digest[i])",
        "bd_out (conditional): bridge_sel · (aggregate.bd_out - block PI_BRIDGE_OP_DIGEST) == 0",
    ),
    (
        "src/gadgets.rs",
        "c_bridge_fold_weld",
        "let g_bd_in = b.mul(bridge_sel.target, agg_pis[24 + i])",
        "bd_in (conditional): bridge_sel · aggregate.bd_in == 0",
    ),
    (
        "src/gadgets.rs",
        "c_bridge_fold_weld",
        "let d_in = b.sub(x_entering, agg_pis[in_off + i])",
        "bridge thread (conditional): bridge_sel · (x_entering - aggregate.x_in) == 0",
    ),
    (
        "src/gadgets.rs",
        "c_bridge_fold_weld",
        "latest[i] = b.select(bridge_sel, agg_pis[out_off + i], x_entering)",
        "bridge output select: latest = bridge_sel ? aggregate.x_out : x_entering",
    ),
    (
        "src/gadgets.rs",
        "c_bridge_fold_weld",
        "b.sub(initial[i], gc)",
        "bridge genesis-pin: carried reg/null initial == genesis constant (assert_zero d0)",
    ),
    (
        "src/canonicity.rs",
        "c_pin_network_from_genesis",
        "builder.connect(sel_sum, one)",
        "base case: exactly one genesis-table row is selected (one-hot)",
    ),
    (
        "src/canonicity.rs",
        "c_pin_network_from_genesis",
        "let t = builder.mul(sel.target, d)",
        "base case: sel · (id_initial − row's genesis) == 0 — the selected row IS this chain's genesis",
    ),
    (
        "src/canonicity.rs",
        "c_pin_network_from_genesis",
        "let d_lo = builder.sub(network[0], net_lo)",
        "base case: the carried network == the selected row's network_id (assert_zero, not connect)",
    ),
];

const VPROOF_SLOTS: &[(&str, &str)] = &[
    ("builder.add_virtual_proof_with_pis(&class_commons[0])", "the class slot: ONE slot verified against a one-hot mux of the baked class VKs"),
    ("builder.add_virtual_proof_with_pis(bi.agg_common)", "bridge aggregate (optional; iff bridge=Some)"),
    ("builder.add_virtual_proof_with_pis(&common)", "inner cyclic proof (conditionally_verify_cyclic)"),
];
const EXPECTED_VPROOF_COUNT: usize = 3;

const VPROOF_VERIFIES: &[(&str, &str)] = &[
    ("builder.verify_proof::<C>(&p, &chosen, &class_commons[0])", "the class slot verified against the MUXED class VK — `chosen` is a mux over CONSTANTS, so the key is still baked, not witnessed"),
    ("builder.verify_proof::<C>(&agg, &agg_vd, bi.agg_common)", "bridge aggregate verified"),
    ("builder.conditionally_verify_cyclic_proof_or_dummy::<C>(condition, &inner, &common)", "inner cyclic verified"),
];

const NATIVE_PRECHECKS: &[(&str, &str, &str)] = &[
    ("src/abi.rs", "!specie_prover::header::meets_target(&recomputed_hashpow, &target)", "specie_fold_prove hashPow ≤ target (LE meets_target) → rc 5"),
    ("src/abi.rs", "specie_prover::header::target_from_nbits(hdr.n_bits)", "specie_fold_prove: nBits canonical (target_from_nbits None) → rc 5"),
    ("src/abi.rs", "genesis_root.to_vec() != r_old.to_vec()", "specie_fold_prove BASE entry weld: passed genesis_root == producer tip r_old → rc 5"),
    ("src/abi.rs", "prev_r_latest != r_old.to_vec()", "specie_fold_prove FOLD entry weld: prev aggregate R_latest == producer tip r_old → rc 5"),
    ("src/abi.rs", "if hdr_state_root != r_new", "specie_fold_prove EXIT: header stateRoot == tree_root() after build → rc 5 + poison"),
    ("src/abi.rs", "if hdr_ring_root != q_new", "specie_fold_prove EXIT: header ringRoot == ring_root() → rc 5 + poison"),
    ("src/abi.rs", "if hdr_exec_root != op_digest", "specie_fold_prove EXIT: header executionRoot == block-wrap op-digest → rc 5 + poison"),
    ("src/abi.rs", "if hp_groups != expected_prev", "specie_fold_prove: hashPrev == BASE genesis id / FOLD prev id_latest → rc 5"),
    ("src/abi.rs", "network_of_genesis(gid_arr).ok_or(5)?", "verify_aggregate_impl: the pinned genesis names a network → rc 5 (fail-closed)"),
    ("src/abi.rs", "if pis[NET_OFF_CLASSED + l].as_canonical_u32() != want[l]", "verify_aggregate_impl: the aggregate's network limbs == that network → rc 5"),
    ("src/fold_core.rs", "return Err(ProveError::ClassOutOfRange)", "prove_step: class_index in range → Err"),
    ("src/fold_core.rs", "return Err(ProveError::BaseFoldMismatch)", "prove_step: BASE ⇔ prev=None & genesis=Some → Err"),
    ("src/fold_core.rs", "ProveError::MissingGenesis", "prove_step: BASE requires genesis (root,id) → Err"),
    ("src/fold_core.rs", "ok_or(ProveError::UnpinnedGenesis)?", "prove_step: the chain's genesis is a PINNED table row → Err (fail-closed; no network to decide)"),
    ("src/fold_core.rs", "block_network_id(&block_wrap_proof.public_inputs) != Some(net_id)", "prove_step: the block proof's PI_NETWORK == the network the chain's genesis names → Err (a block built under another trace domain)"),
    ("src/fold_core.rs", "return Err(ProveError::NetworkMismatch)", "prove_step: the CONFIGURED network == the one the chain's genesis names → Err (the blocks' digests already carry the configured one)"),
    ("src/fold_core.rs", "!= crate::screen::ReleaseScreenVerdict::Foldable", "fold(): pre-prove release π-gate (accept_batch_release_self_cert != Foldable) → graceful StateRootUnreachable"),
];

#[test]
fn the_class_key_mux_is_built_only_from_constants() {
    let canon = read_src("src/canonicity.rs");
    let mux = body_of(&canon, "lab_selected_block_key", "\n}\n");
    for needle in ["builder.constant_verifier_data::<C>(&keys[0])", "builder.constant_verifier_data::<C>(key)"] {
        assert!(
            mux.contains(needle),
            "lab_selected_block_key no longer bakes its keys via `{needle}`: a muxed key that is \
             WITNESSED lets the prover pick the key that verifies its proof",
        );
    }
    for forbidden in ["add_virtual_verifier_data", "add_virtual_target"] {
        assert!(
            !mux.contains(forbidden),
            "lab_selected_block_key introduced `{forbidden}`: every value it muxes must be a constant",
        );
    }
    assert!(
        mux.contains("class keys disagree on cap height"),
        "the cap-height agreement assert is gone: a zip would then silently mux only the shared prefix",
    );
}

#[test]
fn every_classed_security_pi_is_welded() {
    let canon = read_src("src/canonicity.rs");
    let body = classed_body(&canon);
    let mut missing: Vec<String> = Vec::new();

    for (substr, desc) in CONNECTS {
        if !body.contains(substr) {
            missing.push(format!("CONNECT `{substr}` — {desc}"));
        }
    }
    for (file, func, substr, desc) in HELPER_WELDS {
        let helper_src = read_src(file);
        let start = ["pub fn ", "pub(crate) fn ", "fn "]
            .iter()
            .filter_map(|kw| helper_src.find(&format!("{kw}{func}(")))
            .min()
            .unwrap_or_else(|| panic!("{func} not found in {file} (tried pub/pub(crate)/private)"));
        let after = &helper_src[start + 1..];
        let end = ["\npub fn ", "\npub(crate) fn ", "\nfn "]
            .iter()
            .filter_map(|m| after.find(m))
            .min()
            .map(|e| e + 1)
            .unwrap_or(after.len());
        let helper_body = &after[..end];
        if !helper_body.contains(substr) {
            missing.push(format!("HELPER {func} `{substr}` — {desc}"));
        }
    }

    assert!(
        missing.is_empty(),
        "fold-step PI-weld gate: {} security public input(s) of the CONSENSUS fold circuit are no longer \
         connected — a free fold-step PI can ship green (B3.2 class on the fold step):\n  - {}",
        missing.len(),
        missing.join("\n  - ")
    );
}

/// The three entering welds (R, Q, hashPrev) each keep their enforcing `assert_zero(delta)`.
#[test]
fn entering_weld_assert_zero_halves_present() {
    let canon = read_src("src/canonicity.rs");
    let body = classed_body(&canon);
    let n = body.matches("builder.assert_zero(delta)").count();
    assert!(
        n >= 3,
        "entering-weld enforcement gate: found {n} `builder.assert_zero(delta)` in the classed body, expected \
         ≥ 3 (R / Q / hashPrev entering threads). An entering weld computes its `delta` but no longer ASSERTS \
         it zero — the IVC continuity for that thread is unenforced (a free entering root)."
    );
    assert!(
        body.contains("builder.assert_zero(carry)"),
        "cumulative-work carry no longer asserted zero — cum_latest could overflow the 16-bit-per-group packing."
    );
}

#[test]
fn d2a_virtual_proof_manifest_complete_and_closed() {
    let canon = read_src("src/canonicity.rs");
    let body = classed_body(&canon);
    let mut failures: Vec<String> = Vec::new();

    for (substr, desc) in VPROOF_SLOTS {
        if !body.contains(substr) {
            failures.push(format!("MISSING virtual-proof slot `{substr}` — {desc}"));
        }
    }
    for (substr, desc) in VPROOF_VERIFIES {
        if !body.contains(substr) {
            failures.push(format!("MISSING verify `{substr}` — {desc} (a slot's PIs accepted without proving it)"));
        }
    }
    let actual = body.matches("add_virtual_proof_with_pis").count();
    if actual != EXPECTED_VPROOF_COUNT {
        failures.push(format!(
            "virtual-proof COUNT drifted: found {actual} `add_virtual_proof_with_pis`, manifest declares \
             {EXPECTED_VPROOF_COUNT}. A proof slot entered/left the classed circuit without updating the \
             manifest — classify its PIs (D1) or remove it."
        ));
    }

    assert!(failures.is_empty(), "fold-step virtual-proof manifest:\n  - {}", failures.join("\n  - "));
}

#[test]
fn d2b_native_prechecks_present() {
    let mut missing: Vec<String> = Vec::new();
    for (file, substr, desc) in NATIVE_PRECHECKS {
        let s = read_src(file);
        if !s.contains(substr) {
            missing.push(format!("{file}: `{substr}` — {desc}"));
        }
    }
    assert!(
        missing.is_empty(),
        "fold-step NATIVE-PRECHECK gate: {} fail-closed guard(s) missing — dropping one turns an rc 5 \
         precondition-mismatch into an opaque prove-path panic / rc 4:\n  - {}",
        missing.len(),
        missing.join("\n  - ")
    );
}

/// The prove_step guard rows point at the file that defines prove_step's body.
#[test]
fn prove_step_guards_track_their_file() {
    const GUARD_FILE: &str = "src/fold_core.rs";
    for (file, _substr, desc) in NATIVE_PRECHECKS {
        if desc.starts_with("prove_step:") {
            assert_eq!(
                *file, GUARD_FILE,
                "a prove_step guard row points at `{file}`, not `{GUARD_FILE}` — prove_step's body relocated; \
                 re-point every prove_step row (and GUARD_FILE) to its new home."
            );
        }
    }
    assert!(
        read_src(GUARD_FILE).contains("fn prove_step("),
        "`{GUARD_FILE}` no longer defines prove_step — it relocated; move the NATIVE_PRECHECKS prove_step rows \
         and GUARD_FILE to wherever `fn prove_step(`'s body (with its ProveError guards) now lives."
    );
}

/// The classed builder pins both 16-bit limbs of header.rulesVersion to RULES_VERSION.
#[test]
fn classed_builder_pins_both_rules_version_limbs() {
    let canon = read_src("src/canonicity.rs");
    let start = canon
        .find("pub fn build_cyclic_ivc_canonicity_classed(")
        .expect("build_cyclic_ivc_canonicity_classed not found in canonicity.rs");
    let after = &canon[start..];
    let end = after[1..].find("\npub fn ").map(|e| e + 1).unwrap_or(after.len());
    let body = &after[..end];
    assert!(
        body.contains("c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION], RULES_VERSION & 0xFFFF)"),
        "the classed builder no longer pins the LOW limb of header.rulesVersion to RULES_VERSION"
    );
    assert!(
        body.contains("c_pin_header_limb(&mut builder, pow_words[PW_OFF_RULESVERSION + 1], RULES_VERSION >> 16)"),
        "the classed builder no longer pins the HIGH limb of header.rulesVersion. With the launch value the \
         high limb is ZERO, so a low-limb-only pin admits every 1 + k*2^16 re-label of the same rule set."
    );
    assert!(
        body.contains("c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION], FORMAT_VERSION & 0xFFFF)")
            && body.contains("c_pin_header_limb(&mut builder, pow_words[PW_OFF_NVERSION + 1], FORMAT_VERSION >> 16)"),
        "the classed builder no longer pins both limbs of header.nVersion to FORMAT_VERSION"
    );
}

#[test]
fn production_reaches_the_classed_builder_not_a_demo() {
    let prove = read_src("src/prove.rs");
    assert!(
        prove.contains("FoldCore::new("),
        "FoldProver::new_with_ring_depth no longer delegates to FoldCore::new — the production VK-side bake \
         chain is broken; production may build a different (demo) circuit than this gate pins."
    );
    let core = read_src("src/fold_core.rs");
    assert!(
        core.contains("derive_fold_fixed_point_classed"),
        "FoldCore::new no longer references derive_fold_fixed_point_classed — production may have switched to \
         a demo fold circuit (the classed manifest above would then guard nothing)."
    );
    let vk = read_src("src/vk.rs");
    let derive_start = vk
        .find("pub fn derive_fold_fixed_point_classed(")
        .expect("derive_fold_fixed_point_classed not found in vk.rs");
    let derive_after = &vk[derive_start..];
    let derive_end = derive_after[1..].find("\npub fn ").map(|e| e + 1).unwrap_or(derive_after.len());
    assert!(
        derive_after[..derive_end].contains("build_cyclic_ivc_canonicity_classed("),
        "derive_fold_fixed_point_classed no longer builds build_cyclic_ivc_canonicity_classed — the \
         production fold VK is derived from a different (unguarded) circuit."
    );
}

/// Removing any single link of the height binding is detected by the gate's containment check.
#[test]
fn height_binding_links_are_each_detected_when_removed() {
    let canon = read_src("src/canonicity.rs");
    let body = classed_body(&canon).to_string();
    let gadgets = read_src("src/gadgets.rs");

    for link in [
        "let hcanon_bits = crate::gadgets::c_canonical_msg_word(&mut builder, new_height)",
        "crate::gadgets::c_bind_height_limbs(&mut builder, &hcanon_bits, h_lo, h_hi)",
    ] {
        assert!(
            CONNECTS.iter().any(|(sub, _)| *sub == link),
            "this control mutates `{link}`, which CONNECTS no longer lists — it would be checking a link \
             the gate does not look for"
        );
        assert!(body.contains(link), "fixture precondition: `{link}` is present on HEAD");
        let mutated = body.replace(link, "/* link deleted by the non-vacuity fixture */");
        assert!(
            !mutated.contains(link),
            "NON-VACUITY BROKEN: deleting `{link}` left the classed body still matching — d1 would pass \
             with the height binding gone"
        );
    }

    for link in ["b.connect(h_lo, lo_expected)", "b.connect(h_hi, hi_expected)"] {
        assert!(
            HELPER_WELDS.iter().any(|(file, func, sub, _)| {
                *file == "src/gadgets.rs" && *func == "c_bind_height_limbs" && *sub == link
            }),
            "this control mutates `{link}`, which HELPER_WELDS no longer lists for c_bind_height_limbs"
        );
        assert!(gadgets.contains(link), "fixture precondition: `{link}` is present on HEAD");
        let mutated = gadgets.replace(link, "/* link deleted by the non-vacuity fixture */");
        assert!(
            !mutated.contains(link),
            "NON-VACUITY BROKEN: deleting `{link}` left gadgets.rs still matching — the helper could be \
             gutted while the call site keeps d1 green"
        );
    }
}

/// Deleting either ring-weld manifest row stops the circuit body matching, so the gate goes red.
#[test]
fn ring_weld_links_are_each_detected_when_removed() {
    let canon = read_src("src/canonicity.rs");
    let body = classed_body(&canon).to_string();
    for link in [
        "builder.connect(ring_leaf_new[i], leaf_new_fold[i])",
        "builder.connect(ring_leaf_old[i], leaf_old_fold[i])",
    ] {
        assert!(
            CONNECTS.iter().any(|(sub, _)| *sub == link),
            "this control mutates `{link}`, which CONNECTS no longer lists — it would be checking a weld \
             the gate does not look for (exactly how these rows went stale before)"
        );
        assert!(body.contains(link), "fixture precondition: `{link}` is present on HEAD");
        let mutated = body.replace(link, "/* ring weld deleted by the consensus-layer non-vacuity fixture */");
        assert!(
            !mutated.contains(link),
            "NON-VACUITY BROKEN: deleting `{link}` left the classed body still matching — d1 would pass \
             with the ring leaf weld gone"
        );
    }
}

/// Production never calls the field-only height binding or carries an inline modulo-p copy.
#[test]
fn production_does_not_call_the_field_only_height_twin() {
    fn has_inline_weak_height_binding(src: &str) -> bool {
        let code: String = src
            .lines()
            .map(|l| l.split("//").next().unwrap_or(""))
            .collect::<Vec<_>>()
            .join("\n");
        if code.contains("c_bind_height_limbs_field_only_for_test(") {
            return true;
        }
        let lines: Vec<&str> = code.lines().collect();
        for (i, line) in lines.iter().enumerate() {
            if !line.contains("PI_HEIGHT") {
                continue;
            }
            let start = i.saturating_sub(3);
            let end = (i + 6).min(lines.len());
            let window = lines[start..end].join("\n");
            let has_shift = window.contains("1 << 16") || window.contains("two16");
            let has_recon = window.contains("mul_add(") && window.contains("two16");
            if has_shift && has_recon {
                return true;
            }
        }
        false
    }

    let canon = read_src("src/canonicity.rs");
    let classed = classed_body(&canon);
    assert!(
        !has_inline_weak_height_binding(classed),
        "build_cyclic_ivc_canonicity_classed uses a field-only height binding (named or inline)"
    );
    for f in ["src/fold_core.rs", "src/prove.rs", "src/vk.rs", "src/pipeline.rs"] {
        let src = read_src(f);
        assert!(
            !has_inline_weak_height_binding(&src),
            "{f} uses a field-only height binding (named or inline)"
        );
    }
    // The three legacy unclassed builders in canonicity.rs (and vk::derive_fold_fixed_point,
    // which wraps the direct demo builder) retain inline field-only copies; ensure no production
    // fold module or the production classed builder invokes them.
    for f in ["src/fold_core.rs", "src/prove.rs", "src/pipeline.rs", "src/abi.rs"] {
        let src = read_src(f);
        for legacy in [
            "build_cyclic_ivc_transition_bridge_n12",
            "build_cyclic_ivc_transition_n12",
            "build_cyclic_ivc_canonicity_direct",
            "derive_fold_fixed_point",
        ] {
            for line in src.lines() {
                let code = line.split("//").next().unwrap_or("");
                if code.contains(&format!("{legacy}(")) && !code.contains(&format!("fn {legacy}")) {
                    panic!("{f} calls legacy non-production builder {legacy}");
                }
            }
        }
    }
    for legacy in [
        "build_cyclic_ivc_transition_bridge_n12",
        "build_cyclic_ivc_transition_n12",
        "build_cyclic_ivc_canonicity_direct",
        "derive_fold_fixed_point",
    ] {
        assert!(
            !classed.contains(&format!("{legacy}(")),
            "build_cyclic_ivc_canonicity_classed calls legacy non-production builder {legacy}"
        );
    }
    // Negative control: an inline copy of the weak reconstruction must trigger the detector.
    let inline_mutant = "let two16 = builder.constant(KoalaBear::from_canonical_u32(1 << 16));\n\
                         let ph = specie_prover::air::block_tx24::PI_HEIGHT;\n\
                         let recon = builder.mul_add(block.public_inputs[ph + 1], two16, block.public_inputs[ph]);\n\
                         builder.connect(recon, new_height);\n";
    assert!(
        has_inline_weak_height_binding(inline_mutant),
        "negative control failed: detector did not catch an inline modulo-p PI_HEIGHT reconstruction"
    );
}

/// The height-forging test seam sits entirely behind the `test-fixtures` feature.
#[test]
fn the_height_forge_seam_is_gated_behind_the_test_feature() {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validity/src/air/block_tx24.rs");
    let raw = fs::read_to_string(&p).unwrap_or_else(|e| panic!("cannot read {}: {e}", p.display()));
    let lines: Vec<&str> = raw.lines().collect();
    const GATE: &str = "#[cfg(feature = \"test-fixtures\")]";
    for decl in [
        "static FORGE_HEIGHT_PI",
        "pub fn set_forge_height_pi_for_test",
        "pub struct ForgeHeightPiGuard",
        "impl Drop for ForgeHeightPiGuard",
        "pub fn forge_height_pi_for_test",
        "static FORGE_FORK_PAIRS",
        "pub fn set_forge_fork_pairs_for_test",
        "pub struct ForgeForkPairsGuard",
        "impl Drop for ForgeForkPairsGuard",
        "pub fn forge_fork_pairs_for_test",
    ] {
        let i = lines.iter().position(|l| l.trim_start().starts_with(decl) || l.contains(decl)).unwrap_or_else(
            || panic!("the forge seam declaration `{decl}` is gone from block_tx24.rs — update this gate with it"),
        );
        assert!(i > 0 && lines[i - 1].trim() == GATE, "`{decl}` (line {}) is NOT gated by {GATE}", i + 1);
    }
    assert!(
        raw.contains("#[cfg(not(feature = \"test-fixtures\"))]\n    let (lo, hi) = honest;"),
        "`set_height_pi` has no ungated honest branch — a feature-off build would not compile, or worse would \
         read the override"
    );
    for f in ["src/canonicity.rs", "src/fold_core.rs", "src/prove.rs", "src/vk.rs", "src/pipeline.rs"] {
        let src = read_src(f);
        for name in ["forge_height_pi_for_test", "set_forge_height_pi_for_test", "FORGE_HEIGHT_PI",
                     "forge_fork_pairs_for_test", "set_forge_fork_pairs_for_test", "FORGE_FORK_PAIRS"] {
            assert!(!src.contains(name), "{f} reaches for the TEST-ONLY height forge seam `{name}`");
        }
    }
    for f in ["src/fold_core.rs", "src/prove.rs"] {
        let src = read_src(f);
        assert!(src.contains("set_height_pi(&mut pis,"), "{f} no longer sets the height PI through set_height_pi");
        assert!(
            !src.contains("pis[PI_HEIGHT]"),
            "{f} writes the height limb directly — the production height PI has a single writer"
        );
    }
}

#[test]
fn non_vacuity_dropping_a_connect_or_adding_a_slot_is_red() {
    let canon = read_src("src/canonicity.rs");
    let body = classed_body(&canon).to_string();

    let (drop_substr, _) = CONNECTS[1];
    assert!(body.contains(drop_substr), "fixture precondition: substring present on HEAD");
    let mutated = body.replace(drop_substr, "/* weld deleted by non-vacuity fixture */");
    assert!(
        !mutated.contains(drop_substr),
        "non-vacuity BROKEN: deleting the stateRoot weld did not change the body — the gate would pass \
         vacuously (substring too generic to detect removal)."
    );

    let with_extra = format!("{body}\n    let rogue = builder.add_virtual_proof_with_pis(&common);");
    let extra_count = with_extra.matches("add_virtual_proof_with_pis").count();
    assert_eq!(
        extra_count,
        EXPECTED_VPROOF_COUNT + 1,
        "non-vacuity BROKEN: injecting a 6th add_virtual_proof_with_pis did not raise the count — the \
         closure check would not catch an undeclared verified proof."
    );
}
