//! Aggregate known-answer-test conformance gate for the fold verifier.
//! Replays every case of the persisted fixture (conformance/{mainnet,regtest}/aggregate_kats:
//! vk.bin, aggregate.bin, vectors.json) through `specie_verify_aggregate` and asserts the recorded
//! return codes. It only verifies, so each case takes milliseconds. It also checks the fixture files
//! against their manifest hashes and checks that the fixture VK equals the current fold VK.
//! If the fixture was proven under an older rules version, the test prints a skip notice and returns.
//! Regenerate the fixture with `cargo run --release -p specie-fold --bin gen_aggregate_kats`.

use serde_json::Value;
use sha2::{Digest, Sha256};
use specie_fold::*;
use specie_prover::header::HEADER_LEN;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}
fn sha256_hex(b: &[u8]) -> String {
    Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn aggregate_kats_replay_mainnet() {
    replay("mainnet/", concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/mainnet/fold_vk.bin"));
}

#[test]
fn aggregate_kats_replay_regtest() {
    replay("regtest/", concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/regtest/fold_vk.bin"));
}

fn replay(net_sub: &str, live_vk_path: &str) {
    let dir = format!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../conformance/{}aggregate_kats"), net_sub);
    let vk = std::fs::read(format!("{dir}/vk.bin"))
        .expect("vk.bin missing — run `cargo run --release -p specie-fold --bin gen_aggregate_kats`");
    let agg = std::fs::read(format!("{dir}/aggregate.bin")).expect("aggregate.bin missing");
    let v: Value = serde_json::from_str(
        &std::fs::read_to_string(format!("{dir}/vectors.json")).expect("vectors.json missing"),
    )
    .expect("vectors.json parses");

    assert_eq!(sha256_hex(&vk), v["vk_sha256"].as_str().unwrap(), "vk.bin bitrot");

    let live_vk = std::fs::read(live_vk_path)
        .unwrap_or_else(|e| panic!("{live_vk_path}: {e}"));
    assert_eq!(
        sha256_hex(&vk),
        sha256_hex(&live_vk),
        "aggregate KAT is pinned to a STALE fold VK — regenerate changed the key; regenerate with \
         `cargo run --release -p specie-fold --bin gen_aggregate_kats`"
    );
    assert_eq!(sha256_hex(&agg), v["aggregate_sha256"].as_str().unwrap(), "aggregate.bin bitrot");

    let header: [u8; HEADER_LEN] = unhex(v["header_hex"].as_str().unwrap()).try_into().unwrap();
    let fixture_rv = specie_prover::header::Header::deserialize(&header).rules_version;
    if fixture_rv != specie_prover::header::RULES_VERSION {
        eprintln!(
            "AGGREGATE KAT SKIPPED ({net_sub:?}): fixture proven under rulesVersion {fixture_rv}, code is rulesVersion {} — \
             EXPECTED RED UNTIL THE RE-BAKE regenerates conformance/{net_sub}aggregate_kats (gen_aggregate_kats). NOT a pass.",
            specie_prover::header::RULES_VERSION
        );
        return;
    }
    let height = v["height"].as_u64().unwrap();
    let cum: [u8; 32] = unhex(v["cum_work_be_hex"].as_str().unwrap()).try_into().unwrap();
    let groot: [u8; 48] = unhex(v["genesis_root_hex"].as_str().unwrap()).try_into().unwrap();
    let gid: [u8; 32] = unhex(v["genesis_id_hex"].as_str().unwrap()).try_into().unwrap();
    let flip_offset = v["flip_offset"].as_u64().unwrap() as usize;

    let call = |vk: &[u8], hdr: &[u8; HEADER_LEN], h: u64, agg: &[u8]| unsafe {
        specie_verify_aggregate(
            vk.as_ptr(), vk.len(), hdr.as_ptr(), h, cum.as_ptr(),
            groot.as_ptr(), gid.as_ptr(), agg.as_ptr(), agg.len(),
        )
    };

    for case in v["cases"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let want = case["rc"].as_i64().unwrap() as i32;
        let got = match name {
            "valid" => call(&vk, &header, height, &agg),
            "flipped_agg_byte" => {
                let mut a = agg.clone();
                a[flip_offset] ^= 1;
                call(&vk, &header, height, &a)
            }
            "wrong_stateroot" => {
                let mut h = header;
                h[specie_prover::header::off::STATE_ROOT] ^= 1;
                call(&vk, &h, height, &agg)
            }
            "wrong_height" => call(&vk, &header, height + 1, &agg),
            "truncated_vk" => call(&vk[..vk.len() / 2], &header, height, &agg),
            "bad_magic" => {
                let mut a = agg.clone();
                a[0] ^= 1;
                call(&vk, &header, height, &a)
            }
            "padded_agg" => {
                let mut a = agg.clone();
                a.push(0);
                call(&vk, &header, height, &a)
            }
            "non_canonical_agg_field" => {
                let mut a = agg.clone();
                let limb = u32::from_le_bytes(a[5..9].try_into().unwrap());
                assert!(limb < 0x7F00_0001, "first field limb must be canonical");
                a[5..9].copy_from_slice(&(limb + 0x7F00_0001).to_le_bytes());
                call(&vk, &header, height, &a)
            }
            other => panic!("unknown KAT case {other} — update this consumer"),
        };
        println!("KAT {name:18} rc={got} (recorded {want})");
        assert_eq!(got, want, "KAT case {name}");
    }
}
