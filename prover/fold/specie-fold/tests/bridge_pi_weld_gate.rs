//! Gate: every security public input of each bridge composition is welded to something.
//! Composing an AIR into a circuit is not enough; its exposed public inputs (for example the
//! committed chain id of a mint commitment) must be connected to the rest of the circuit.
//! For each `wrap_composed_*` function in the test kit this checks that (a) every required weld
//! appears in its source as a distinctive `b.connect(..)` substring, (b) the set of verified local
//! components matches a declared manifest, and (c) every verified proof's verifying key is pinned
//! as a constant, not witnessed. Removing a weld or adding an unclassified component fails the test.

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;

struct Composition {
    func: &'static str,
    components: Option<&'static [&'static str]>,
    welds: &'static [(&'static str, &'static str)],
    witnessed_vd_ok: bool,
}

const COMPOSITIONS: &[Composition] = &[
    Composition {
        func: "wrap_composed_lock",
        components: Some(&["f", "lo", "ln", "bw", "lp", "bo", "mc"]),
        witnessed_vd_ok: false,
        welds: &[
            ("mc.public_inputs[i], lo.public_inputs[i]", "B3.2: mint's committed chain_id == credited registry leaf chain_id"),
            ("mc.public_inputs[37 + i], lp.public_inputs[2 + i]", "mint commitment C == lock pair's mint (the mint folded into bridgeRoot)"),
            ("lp.public_inputs[i], bw.public_inputs[8 + i]", "a_lock == the balance delta credited to the reserve"),
            ("lp.public_inputs[14 + i], bo.public_inputs[14 + i]", "lock pair == bridge-op-fold pair (binds a_lock+mint to the op digest)"),
            ("f.public_inputs[i], lo.public_inputs[43 + i]", "fold.leaf_old == decode(old).leaf"),
            ("lo.public_inputs[26 + i], bw.public_inputs[i]", "credited balance_old == the balance weld"),
            ("bo.public_inputs[12], three", "op_type == 3 (no op-type confusion)"),
            ("bw.public_inputs[10], dir_credit", "balance weld direction == CREDIT (a lock cannot be proven as a debit)"),
        ],
    },
    Composition {
        func: "wrap_composed_credit",
        components: Some(&["f", "lo", "ln", "bw"]),
        witnessed_vd_ok: false,
        welds: &[
            ("f.public_inputs[i], lo.public_inputs[43 + i]", "fold.leaf_old == decode(old).leaf"),
            ("lo.public_inputs[26 + i], bw.public_inputs[i]", "balance_old == weld"),
            ("(0..26).chain(30..43)", "every leaf field but balance welded old==new (no silent anchor/pointer rewrite)"),
            ("bw.public_inputs[10], dir_claim", "balance weld direction == the composition's declared direction (index linkage)"),
        ],
    },
    Composition {
        func: "wrap_composed_debit",
        components: Some(&["f", "lo", "ln", "bw"]),
        witnessed_vd_ok: false,
        welds: &[
            ("f.public_inputs[i], lo.public_inputs[43 + i]", "fold.leaf_old == decode(old).leaf"),
            ("lo.public_inputs[26 + i], bw.public_inputs[i]", "balance_old == weld"),
            ("(0..26).chain(30..43)", "every leaf field but balance welded old==new (no silent anchor/pointer rewrite)"),
            ("bw.public_inputs[10], dir_debit", "balance weld direction == DEBIT (a release cannot be proven as a credit — the minting direction)"),
        ],
    },
    Composition {
        func: "wrap_composed_insert",
        components: Some(&["fa", "fb", "no"]),
        witnessed_vd_ok: false,
        welds: &[
            ("fa.public_inputs[36 + i], fb.public_inputs[24 + i]", "A.new_root == B.old_root (the two folds chain)"),
            ("no.public_inputs[i], fa.public_inputs[i]", "nonmem.leaf_old == A.leaf_old (the gap is proven in THE tree)"),
        ],
    },
    Composition {
        func: "wrap_composed_release_nullifier",
        components: Some(&["fa", "fb", "no", "nl", "nls"]),
        witnessed_vd_ok: false,
        welds: &[
            ("fa.public_inputs[36 + i], fb.public_inputs[24 + i]", "A.new_root == B.old_root"),
            ("no.public_inputs[i], fa.public_inputs[i]", "nonmem.leaf_old == A.leaf_old"),
            ("nl.public_inputs[37 + i], no.public_inputs[24 + i]", "nullifier_leaf.v == nonmem.key (chain-separated key = h2(chain_id, nf))"),
            ("nl.public_inputs[49 + i], fb.public_inputs[12 + i]", "nullifier_leaf.leaf == B.leaf_new (the inserted leaf is the proven one)"),
            ("nls.public_inputs[i], no.public_inputs[12 + i]", "spliced.v == nonmem.low_v (low key unchanged by the splice)"),
            ("nls.public_inputs[12 + i], no.public_inputs[24 + i]", "spliced.next_value == nonmem.key (repoint to the inserted key — sorted list intact)"),
            ("nls.public_inputs[25 + i], fa.public_inputs[12 + i]", "spliced.leaf == A.leaf_new"),
            ("fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], nls.public_inputs[24]", "B.index == spliced.next_index (index linkage, successor linkage)"),
            ("prev_root[i], fb.public_inputs[24 + i]", "opening(index−1) ∈ R1 (deterministic allocation)"),
        ],
    },
    Composition {
        func: "wrap_composed_release",
        components: Some(&["nw", "dw", "co", "pr", "of"]),
        witnessed_vd_ok: false,
        welds: &[
            ("co.public_inputs[24 + i], nw.public_inputs[24 + i]", "released coin's nf == the nullifier inserted"),
            ("co.public_inputs[36 + i], pr.public_inputs[i]", "released coin == the op-leaf pair's a"),
            ("pr.public_inputs[24 + i], of.public_inputs[14 + i]", "pair == bridge-op-fold pair"),
            ("dw.public_inputs[24 + i], nw.public_inputs[36 + i]", "reserve-debit chain_id == the nullifier's chain_id (chain separation)"),
            ("of.public_inputs[12], four", "op_type == 4"),
        ],
    },
    Composition {
        func: "wrap_composed_register",
        components: Some(&["fa", "fb", "no", "rlo", "rls", "rl", "cf", "pr", "of"]),
        witnessed_vd_ok: false,
        welds: &[
            ("rlo.public_inputs[43 + i], fa.public_inputs[i]", "the low leaf is really in the tree (A.leaf_old)"),
            ("rl.public_inputs[i], no.public_inputs[24 + i]", "new leaf chain_id == the non-membership inserted key"),
            ("rl.public_inputs[i], pr.public_inputs[i]", "chain_id == the op-leaf pair's a"),
            ("pr.public_inputs[24 + i], of.public_inputs[14 + i]", "pair == bridge-op-fold pair"),
            ("chain_id_fold24::CHAIN_ID_OFF + i], rl.public_inputs[i]", "chain_id_fold.chain_id == the new leaf chain_id (self-certifying key)"),
            ("of.public_inputs[12], five", "op_type == 5"),
            ("fb.public_inputs[specie_prover::air::registry_transition24::PI_INDEX], rls.public_inputs[42]", "B.index == spliced.next_index (index linkage, successor linkage)"),
            ("prev_root[i], fb.public_inputs[24 + i]", "opening(index−1) ∈ R1 (deterministic allocation)"),
        ],
    },
    Composition {
        func: "wrap_composed_release_bridged",
        components: Some(&["nw", "dw", "co", "pr", "of"]),
        witnessed_vd_ok: true,
        welds: &[
            ("connect_word(&mut b, commit_w, cfv.release_vk_commit())", "witnessed burn VK == registered release_vk_commit (param5) — no VK swap"),
            ("connect_word(&mut b, cfv.chain_id(), burn.remote_chain_id())", "cfold.chain_id == burn.remote_chain_id (params bound to the burn's chain)"),
            ("b.connect(bp.public_inputs[PI_CHAIN + i], dw.public_inputs[24 + i])", "burn.remote_chain_id == debit.chain_id — NO CROSS-CHAIN DRAIN"),
            ("connect_word(&mut b, burn.dest_owner(), coin_v.dest_owner())", "burn.dest == released coin.dest — no fund theft"),
            ("connect_word(&mut b, burn.nf(), coin_v.nf())", "burn.nf == coin.nf — no double-release"),
            ("connect_word(&mut b, burn.anchored_head(), cfv.anchor_genesis())", "burn.anchored_head == registered anchor (param3)"),
            ("connect_word(&mut b, burn.burn_contract(), cfv.burn_contract())", "burn.burn_contract == registered contract (param2)"),
            ("b.connect(bp.public_inputs[PI_AMOUNT], gross_lo)", "burn.amount == GROSS (net+F_FEE) — NO INFLATION"),
        ],
    },
    Composition {
        func: "wrap_uniform_op",
        components: None,
        witnessed_vd_ok: false,
        welds: &[
            ("b.connect(ssum, one)", "one-hot: exactly one of {lock,release,register,identity} selected (Σ sel == 1)"),
            ("b.constant_verifier_data::<C>(&lock.0.verifier_only)", "lock op-wrap VK BAKED (constant, not witnessed)"),
            ("b.constant_verifier_data::<C>(&release.0.verifier_only)", "release op-wrap VK BAKED (constant)"),
            ("b.constant_verifier_data::<C>(&register.0.verifier_only)", "register op-wrap VK BAKED (constant)"),
            ("weld(&mut b, s[0].target, lk_p.public_inputs[i], reg_in_t[i])", "sel=lock: lock.reg_old == slot reg_in"),
            ("weld(&mut b, s[1].target, rl_p.public_inputs[24 + i], reg_in_t[i])", "sel=release: release.reg_old == slot reg_in"),
            ("weld(&mut b, s[1].target, rl_p.public_inputs[i], null_in_t[i])", "sel=release: release.null_old == slot null_in"),
            ("weld(&mut b, s[1].target, rl_p.public_inputs[48 + i], bd_in_t[i])", "sel=release: release.bd_in == slot bd_in"),
            ("weld(&mut b, s[2].target, rg_p.public_inputs[i], reg_in_t[i])", "sel=register: register.reg_old == slot reg_in"),
        ],
    },
    Composition {
        func: "wrap_bridge_aggregate_uniform",
        components: None,
        witnessed_vd_ok: false,
        welds: &[
            ("b.constant_verifier_data::<C>(&slots[0].0.verifier_only)", "slot VK BAKED (constant) — one VK verifies every slot"),
            ("b.connect(ps[k].public_inputs[36 + i], ps[k + 1].public_inputs[i])", "chain: slot_k.out (reg‖null‖bd) == slot_{k+1}.in — no root discontinuity between slots"),
        ],
    },
];

fn testkit_src() -> String {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/testkit.rs");
    let raw = fs::read_to_string(&p).unwrap_or_else(|e| panic!("cannot read {}: {e}", p.display()));
    raw.lines()
        .map(|l| match l.find("//") {
            Some(i) => &l[..i],
            None => l,
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn body_of<'a>(src: &'a str, func: &str) -> &'a str {
    let start = src.find(&format!("pub fn {func}(")).unwrap_or_else(|| panic!("{func} not found in testkit.rs"));
    let after = &src[start..];
    let end = after.find("let data = b.build").unwrap_or_else(|| panic!("{func}: no `let data = b.build` end marker"));
    &after[..end]
}

fn pinned_component_vars(body: &str) -> BTreeSet<String> {
    body.lines()
        .filter(|l| l.contains("= verify_pinned_component(&mut b"))
        .filter_map(|l| {
            let a = l.find("let ")? + 4;
            let rest = &l[a..];
            let eq = rest.find(" =")?;
            Some(rest[..eq].trim().to_string())
        })
        .collect()
}

#[test]
fn every_composed_component_security_pi_is_welded() {
    let src = testkit_src();
    let mut failures: Vec<String> = Vec::new();

    for comp in COMPOSITIONS {
        let body = body_of(&src, comp.func);

        for (substr, desc) in comp.welds {
            if !body.contains(substr) {
                failures.push(format!(
                    "{}: MISSING security weld `{}` — {}. A security public input is no longer connected.",
                    comp.func, substr, desc
                ));
            }
        }

        if let Some(declared_list) = comp.components {
            let actual = pinned_component_vars(body);
            let declared: BTreeSet<String> = declared_list.iter().map(|s| s.to_string()).collect();
            if actual != declared {
                let added: Vec<_> = actual.difference(&declared).cloned().collect();
                let removed: Vec<_> = declared.difference(&actual).cloned().collect();
                failures.push(format!(
                    "{}: verified-component set drifted (added: {:?}, removed: {:?}). A component entered/left this \
                     composition without updating the PI-weld manifest — declare (or remove) its security welds.",
                    comp.func, added, removed
                ));
            }
        }

        if !comp.witnessed_vd_ok && body.contains("add_virtual_verifier_data") {
            failures.push(format!(
                "{}: a component VK is WITNESSED (`add_virtual_verifier_data`) — the 1 VK-axis hole. Pin it with \
                 `constant_verifier_data` / `verify_pinned_component`, or set witnessed_vd_ok if it is a foreign VK.",
                comp.func
            ));
        }
    }

    assert!(
        failures.is_empty(),
        "PI-weld gate found unbound security public inputs:\n  - {}",
        failures.join("\n  - ")
    );
}
