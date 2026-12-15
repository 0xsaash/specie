//! Known-answer test for the witness-bundle codec with a bridge witness.
//! Pins the byte-exact `encode_bundle` output for a bundle carrying each bridge op tag
//! (lock, register, release). The node's `witness_bundle.cpp` must reproduce these bytes exactly
//! when it emits `bridge_flag = 1`. The bundle carries only the registry/nullifier Merkle witnesses;
//! the foreign burn proof lives in the block body, so the fixtures are pure data and nothing is proved.
//! Layout: prover/fold/docs/fold-prover-interface.md section 5.3.1. Pinned bytes are in
//! `conformance/witness_bundle_v1.json`.
//! The three fixtures share one v1 envelope and body, so they differ exactly by the bridge tail;
//! dropping the bridge reproduces the v1 prefix byte for byte.

use specie_fold::bundle::{
    decode_bundle, encode_bundle, AuthPath, BridgeWitness, NullPath, NullSplice, RegEntry, RegPath, RegSplice,
    RingSlot, SlotOpening, WitnessBundle,
};
use specie_prover::poseidon2_w24::{Word12, F, ZERO12};

const STATE_DEPTH: usize = 30;
const RING_DEPTH: usize = 7;

fn word(seed: u32) -> Word12 {
    core::array::from_fn(|i| F::new(seed + i as u32))
}
fn w0(v: u32) -> Word12 {
    let mut w = ZERO12;
    w[0] = F::new(v);
    w
}

fn sample_auth_path(seed: u32) -> AuthPath {
    AuthPath { index: seed as u64, leaf: word(seed + 1000), siblings: (0..STATE_DEPTH).map(|i| word(seed + i as u32)).collect() }
}
fn sample_ring_slot() -> RingSlot {
    RingSlot { index: 5, leaf_old: w0(9), siblings: (0..RING_DEPTH).map(|i| word((i + 100) as u32)).collect() }
}
fn sample_reg_entry(seed: u32) -> RegEntry {
    RegEntry {
        chain_id: word(seed), anchor_state: word(seed + 1), mono: seed,
        balance: 1_000_000 + seed as u64, next_index: seed as u64 + 3, next_value: word(seed + 2),
    }
}
fn sample_reg_path(seed: u32) -> RegPath {
    RegPath { index: seed as u64, entry: sample_reg_entry(seed), siblings: (0..STATE_DEPTH).map(|i| word(seed + i as u32)).collect() }
}
fn sample_reg_splice(seed: u32) -> RegSplice {
    RegSplice {
        low: sample_reg_path(seed), new_index: seed as u64 + 100,
        new_siblings: (0..STATE_DEPTH).map(|i| word(seed + 500 + i as u32)).collect(),
        prev: SlotOpening { leaf: word(seed + 900), siblings: (0..STATE_DEPTH).map(|i| word(seed + 600 + i as u32)).collect() },
    }
}
fn sample_null_splice(seed: u32) -> NullSplice {
    NullSplice {
        low: NullPath {
            low_index: seed as u64, low_key: word(seed), low_next_value: word(seed + 1000),
            low_next_index: seed as u64 + 7, siblings: (0..STATE_DEPTH).map(|i| word(seed + i as u32)).collect(),
        },
        new_index: seed as u64 + 200,
        new_siblings: (0..STATE_DEPTH).map(|i| word(seed + 700 + i as u32)).collect(),
        prev: SlotOpening { leaf: word(seed + 950), siblings: (0..STATE_DEPTH).map(|i| word(seed + 800 + i as u32)).collect() },
    }
}

fn bridge_bundle(bridge: BridgeWitness) -> WitnessBundle {
    WitnessBundle {
        state_depth: STATE_DEPTH as u8,
        ring_depth: RING_DEPTH as u8,
        s_paths: vec![sample_auth_path(1)],
        ring_slot: sample_ring_slot(),
        matured: vec![],
        bridge: vec![bridge],
    }
}

fn lock_bundle() -> WitnessBundle {
    bridge_bundle(BridgeWitness::Lock(sample_reg_path(7)))
}
fn register_bundle() -> WitnessBundle {
    bridge_bundle(BridgeWitness::Register(sample_reg_splice(11)))
}
fn release_bundle() -> WitnessBundle {
    bridge_bundle(BridgeWitness::Release { reg: sample_reg_path(13), null: sample_null_splice(17) })
}

fn pinned() -> serde_json::Value {
    serde_json::from_str(include_str!("../../../../conformance/witness_bundle_v1.json"))
        .expect("witness_bundle_v1.json parses")
}

fn check(name: &str, b: &WitnessBundle) {
    let bytes = encode_bundle(b);
    let hex = hex_of(&bytes);
    eprintln!("[bundle_bridge_conformance] {name}.bytes_hex ({} bytes) = {hex}", bytes.len());

    let want = pinned()["bridge_v3"][name]["bytes_hex"].as_str().unwrap_or("").to_string();
    assert_eq!(
        hex, want,
        "{name}.bytes_hex != encode_bundle — regenerate conformance/witness_bundle_v1.json if the codec \
         legitimately changed (the node's witness_bundle.cpp MUST reproduce this)"
    );

    let back = decode_bundle(&bytes, STATE_DEPTH as u8, RING_DEPTH as u8).expect("bridge bundle decodes");
    assert_eq!(&back, b, "{name} decode != original struct");
    assert_eq!(encode_bundle(&back), bytes, "{name} decode→re-encode not byte-stable");
}

fn hex_of(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

#[test]
fn bridge_lock_bundle_matches_pinned_kat() {
    check("bridge_lock", &lock_bundle());
}

#[test]
fn bridge_register_bundle_matches_pinned_kat() {
    check("bridge_register", &register_bundle());
}

#[test]
fn bridge_release_bundle_matches_pinned_kat() {
    check("bridge_release", &release_bundle());
}

#[test]
fn bridge_fixtures_share_the_v1_prefix() {
    let mut v1 = lock_bundle();
    v1.bridge = Vec::new();
    let v1_bytes = encode_bundle(&v1);
    for b in [lock_bundle(), register_bundle(), release_bundle()] {
        let full = encode_bundle(&b);
        assert_eq!(
            &full[..v1_bytes.len() - 1],
            &v1_bytes[..v1_bytes.len() - 1],
            "a bridge fixture's v1 prefix diverged from the flag=0 encoding"
        );
        assert_eq!(full[v1_bytes.len() - 1], 1, "bridge fixture must set bridge_flag = 1 at the v1 boundary");
    }
}
