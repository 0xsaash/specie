//! Exports production bridge-relation vectors for comparison against the Lean model.
//!
//! Covers the state-mutation and derivation layer: `bridge_release::apply_releases_12` (the batch
//! applicator that the C++ `apply_releases` mirrors), the `registry_w24` and `nullifier_w24` leaf and
//! root encodings, `bridge_register::chain_id_12`, `hash::bridge_root_12`,
//! `hash::bridge_released_coin_12` and `air::bridge_op_fold24::fold_step`.
//!
//! Not covered: the release accept decision (`fold::screen::accept_release_stateless`, in the fold
//! crate) and the node-side `BridgeState::ApplyBlock` orchestration. Both remain open items.

use p3_field::AbstractField;
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_release::{apply_releases_12, Release12};
use specie_prover::nullifier_w24::{self, Nullifier};
use specie_prover::poseidon2_w24::{hash_two_n12, hexw, Consts24, Word12, ZERO12};
use specie_prover::registry_w24::{self, Registry};
use specie_prover::tx_wire::RegParams;

type F = specie_prover::poseidon2::F;

const H_APPLY: u64 = specie_prover::state_machine::AGG_LAG + 1;

fn wq(w: &Word12) -> String {
    format!("\"{}\"", hexw(w))
}
fn sample(x: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::from_canonical_u32(x);
    w
}

fn reg_json(c: &Consts24, r: &Registry) -> String {
    let rows: Vec<String> = r
        .leaves
        .iter()
        .map(|(&i, e)| {
            format!(
                "{{\"i\":{i},\"chain_id\":{},\"anchor\":{},\"mono\":{},\"balance\":{},\"next_index\":{},\"next_value\":{},\"leaf\":{}}}",
                wq(&e.chain_id),
                wq(&e.anchor_state),
                e.mono,
                e.balance,
                e.next_index,
                wq(&e.next_value),
                wq(&registry_w24::leaf_hash(c, e))
            )
        })
        .collect();
    format!("{{\"h\":{},\"slots\":[{}],\"root\":{}}}", r.h, rows.join(","), wq(&r.root(c)))
}

fn null_json(c: &Consts24, n: &Nullifier) -> String {
    let rows: Vec<String> = n
        .leaves
        .iter()
        .map(|(&i, l)| {
            format!(
                "{{\"i\":{i},\"v\":{},\"next_index\":{},\"next_value\":{},\"leaf\":{}}}",
                wq(&l.v),
                l.next_index,
                wq(&l.next_value),
                wq(&nullifier_w24::leaf_hash(c, l))
            )
        })
        .collect();
    format!("{{\"h\":{},\"slots\":[{}],\"root\":{}}}", n.h, rows.join(","), wq(&n.root(c)))
}

fn state_json(c: &Consts24, r: &Registry, n: &Nullifier) -> String {
    format!("{{\"reg\":{},\"null\":{}}}", reg_json(c, r), null_json(c, n))
}

fn params_of(tag: u32) -> RegParams {
    RegParams {
        burn_contract: sample(0x3000 + tag),
        anchor_genesis: sample(0x4000 + tag),
        recovery_rule: sample(0x5000 + tag),
        release_vk_commit: sample(0x6000 + tag),
        envelope_version: 1,
        staleness_window: 7 + tag,
    }
}

struct Rel {
    nf: Word12,
    dest: Word12,
    gross: u64,
    slot: u32,
}

#[test]
fn export_bridge_vectors_for_the_lean_comparison() {
    let c = Consts24::frozen();
    let f_fee = specie_prover::state_machine::F_FEE;
    let mut out = String::from("{\n");

    out.push_str(&format!(
        "\"consts\": {{\"DOM_REGISTRY\":{},\"DOM_NULLIFIER\":{},\"DOM_CHAIN_ID\":{},\"DOM_BRIDGE_ROOT\":{},\
         \"DOM_BRIDGE_SALT\":{},\"F_FEE\":{},\"FLOOR\":{},\"REGISTRATION_FEE\":{},\
         \"DEPTH\":{},\"AGG_LAG\":{}}},\n",
        registry_w24::DOM_REGISTRY,
        nullifier_w24::DOM_NULLIFIER,
        specie_prover::bridge_register::DOM_CHAIN_ID,
        specie_prover::hash::DOM_BRIDGE_ROOT,
        specie_prover::hash::DOM_BRIDGE_SALT,
        f_fee,
        specie_prover::state_machine::FLOOR,
        specie_prover::bridge_register::REGISTRATION_FEE,
        registry_w24::DEPTH,
        specie_prover::state_machine::AGG_LAG,
    ));

    let mut cid_rows = Vec::new();
    let mut ps = Vec::new();
    for tag in [1u32, 2] {
        let p = params_of(tag);
        let pw = p.param_words();
        assert_eq!(
            pw.len(), specie_prover::tx_wire::pw::COUNT,
            "enc(params) arity must match pw::COUNT — the Lean RegParams structure has one field per Word, \
             so an arity change here is a Lean-side structure change and must not be exported silently"
        );
        let cid = chain_id_12(&c, &pw);
        assert_eq!(cid, p.chain_id(&c), "the two production entry points must agree");
        cid_rows.push(format!(
            "{{\"param_words\":[{}],\"chain_id\":{},\"envelope_version\":{},\"staleness_window\":{}}}",
            pw.iter().map(wq).collect::<Vec<_>>().join(","),
            wq(&cid),
            p.envelope_version,
            p.staleness_window
        ));
        ps.push((p, cid));
    }
    assert_ne!(ps[0].1, ps[1].1, "two distinct parameter sets must give distinct chain ids");
    out.push_str(&format!("\"chain_id\": [{}],\n", cid_rows.join(",")));

    let mut reg = Registry::seeded();
    let mut nul = Nullifier::seeded();
    let mut steps: Vec<String> = Vec::new();

    for (p, cid) in &ps {
        let before = state_json(&c, &reg, &nul);
        let low = reg.low_leaf(cid);
        let j = reg.register(cid, &p.anchor_genesis).expect("a fresh chain registers");
        steps.push(format!(
            "{{\"kind\":\"register\",\"chain_id\":{},\"anchor_genesis\":{},\"low\":{low},\"new_index\":{j},\
              \"before\":{before},\"after\":{}}}",
            wq(cid),
            wq(&p.anchor_genesis),
            state_json(&c, &reg, &nul)
        ));
    }

    let cid1 = ps[0].1;
    let lock_amount: u64 = 630_000;
    {
        let before = state_json(&c, &reg, &nul);
        reg.credit(&cid1, lock_amount).expect("a registered chain credits");
        steps.push(format!(
            "{{\"kind\":\"bridge_lock\",\"chain_id\":{},\"amount\":{lock_amount},\"before\":{before},\"after\":{}}}",
            wq(&cid1),
            state_json(&c, &reg, &nul)
        ));
    }

    let rels = [
        Rel { nf: sample(0xF1), dest: sample(0xD1), gross: 50_000, slot: 11 },
        Rel { nf: sample(0xF2), dest: sample(0xD2), gross: 70_000, slot: 29 },
    ];
    for r in &rels {
        let before = state_json(&c, &reg, &nul);
        let v = nullifier_w24::nf_key(&c, &cid1, &r.nf);
        let low = nul.low_leaf(&v);
        let gross = r.gross;
        apply_releases_12(&c, &mut reg, &mut nul, &[Release12 { chain_id: cid1, amount: gross, nf: r.nf }], H_APPLY)
            .expect("the funded, active, fresh release applies");
        let net = r.gross - specie_prover::state_machine::release_fee(H_APPLY, r.gross);
        let coin = specie_prover::hash::bridge_released_coin_12(&c, net, &r.dest, &r.nf);
        steps.push(format!(
            "{{\"kind\":\"release\",\"chain_id\":{},\"nf\":{},\"nf_key\":{},\"net\":{},\"gross\":{gross},\
              \"dest\":{},\"slot\":{},\"coin\":{},\"low\":{low},\"before\":{before},\"after\":{}}}",
            wq(&cid1),
            wq(&r.nf),
            wq(&v),
            net,
            wq(&r.dest),
            r.slot,
            wq(&coin),
            state_json(&c, &reg, &nul)
        ));
    }
    out.push_str(&format!("\"bridge_steps\": [{}],\n", steps.join(",")));

    let rr_pre = reg.root(&c);
    let nr_pre = nul.root(&c);
    let mut rejects: Vec<String> = Vec::new();
    let mut reject = |name: &str, rel: Release12, h: u64, reg: &mut Registry, nul: &mut Nullifier| {
        let e = apply_releases_12(&c, reg, nul, &[rel], h);
        assert!(e.is_err(), "{name} must be rejected");
        assert_eq!(reg.root(&c), rr_pre, "{name}: a rejected release must not move the registry root");
        assert_eq!(nul.root(&c), nr_pre, "{name}: a rejected release must not move the nullifier root");
        rejects.push(format!("{{\"case\":\"{name}\",\"verdict\":\"{:?}\"}}", e.unwrap_err()));
    };
    reject(
        "duplicate nullifier",
        Release12 { chain_id: cid1, amount: rels[0].gross, nf: rels[0].nf },
        H_APPLY,
        &mut reg,
        &mut nul,
    );
    reject(
        "unknown chain",
        Release12 { chain_id: sample(0xDEAD), amount: f_fee + 1, nf: sample(0xF9) },
        H_APPLY,
        &mut reg,
        &mut nul,
    );
    reject(
        "insufficient reserve",
        Release12 { chain_id: cid1, amount: reg.balance(&cid1) + 1, nf: sample(0xFA) },
        H_APPLY,
        &mut reg,
        &mut nul,
    );
    reject(
        "unfunded pool",
        Release12 { chain_id: ps[1].1, amount: 1, nf: sample(0xFB) },
        H_APPLY,
        &mut reg,
        &mut nul,
    );
    out.push_str(&format!("\"reject_cases\": [{}],\n", rejects.join(",")));

    {
        let r = apply_releases_12(
            &c,
            &mut reg,
            &mut nul,
            &[Release12 { chain_id: cid1, amount: f_fee + 1, nf: sample(0xFC) }],
            specie_prover::state_machine::AGG_LAG,
        );
        assert_eq!(r, Ok(()), "a ramp-height release returns Ok");
        assert_eq!(reg.root(&c), rr_pre, "and applies nothing to the registry");
        assert_eq!(nul.root(&c), nr_pre, "and nothing to the nullifier");
        out.push_str(&format!(
            "\"ramp_noop\": {{\"height\":{},\"verdict\":\"Ok\",\"registry_root\":{},\"nullifier_root\":{}}},\n",
            specie_prover::state_machine::AGG_LAG,
            wq(&rr_pre),
            wq(&nr_pre)
        ));
    }

    let mut bd = ZERO12;
    let mut leaves: Vec<String> = Vec::new();
    let mut push = |bd: &mut Word12, op: u32, txi: u32, slot: u32, gross: u64, pair: Word12| {
        let next = if op == 4 {
            let leaf = specie_prover::exec_root::exec_root_w24::exec_leaf_12_release(&c, txi, slot, gross, &pair);
            hash_two_n12(&c, bd, &leaf)
        } else {
            specie_prover::air::bridge_op_fold24::fold_step(&c, bd, op, txi, &pair, slot)
        };
        leaves.push(format!(
            "{{\"op_type\":{op},\"tx_index\":{txi},\"slot\":{slot},\"gross\":{gross},\"pair\":{},\"bd_in\":{},\"bd_out\":{}}}",
            wq(&pair),
            wq(bd),
            wq(&next)
        ));
        *bd = next;
    };
    push(&mut bd, 5, 1, 0, 0, hash_two_n12(&c, &cid1, &cid1));
    let mint = sample(0xACE);
    push(&mut bd, 3, 2, 0, 0, hash_two_n12(&c, &specie_prover::hash::amount_word_12(lock_amount), &mint));
    for r in &rels {
        let net = r.gross - specie_prover::state_machine::release_fee(H_APPLY, r.gross);
        let coin = specie_prover::hash::bridge_released_coin_12(&c, net, &r.dest, &r.nf);
        push(&mut bd, 4, 2, r.slot, r.gross, hash_two_n12(&c, &coin, &r.nf));
    }
    out.push_str(&format!("\"op_leaves\": [{}],\n\"mint_commitment\": {},\n", leaves.join(","), wq(&mint)));

    out.push_str(&format!(
        "\"bridge_root\": {{\"registry_root\":{},\"nullifier_root\":{},\"op_digest\":{},\"zero_digest_root\":{},\"op_digest_root\":{}}}\n}}\n",
        wq(&rr_pre),
        wq(&nr_pre),
        wq(&bd),
        wq(&specie_prover::hash::bridge_root_12(&c, &rr_pre, &nr_pre, &ZERO12)),
        wq(&specie_prover::hash::bridge_root_12(&c, &rr_pre, &nr_pre, &bd))
    ));

    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal/kat/bridge_vectors.json");
    std::fs::write(path, &out).expect("write bridge_vectors.json");
    eprintln!("wrote {path} ({} bytes)", out.len());
}
