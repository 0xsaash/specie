//! Tests the canonical transaction wire format.
//!
//! Covers serialize/deserialize round-trips, strict rejection of non-canonical encodings (bad
//! version, too many inputs or outputs, trailing or missing bytes, amount overflow, field limbs
//! at or above the prime), and the transaction digest: it excludes signatures and floating
//! change amounts and depends on the input openings, outputs and fee ceiling.
//! Also covers the effects layout, the specie_tx_digest FFI, and the conformance tx_kats.json
//! vectors, which the node's C++ fold must match.

use std::fs;

use serde_json::Value;

use p3_field::PrimeField32;

use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::signing_domain::Network as NET;
use specie_prover::state_machine::vsize;
use specie_prover::tx_wire::{self, deserialize, dig, effects, fee_of, specie_tx_digest, word_to_bytes_12, TxError, WireOutput, WireTx};

fn conf(name: &str) -> String {
    fs::read_to_string(format!("{}/../../conformance/{}", env!("CARGO_MANIFEST_DIR"), name)).unwrap()
}

fn word_hex12(w: &Word12) -> String { w.iter().map(|f| format!("{:08x}", f.as_canonical_u32())).collect() }

#[test]
fn tx_roundtrip_and_strict_rejects() {
    let tx = tx_wire::worked_example();
    let bytes = tx.serialize();
    assert_eq!(deserialize(&bytes).unwrap(), tx, "round-trip");
    assert_eq!(bytes.len() as u64, vsize(1, 2, 2) + 4 * 4, "2-in/2-out serialized length == vsize + placement bytes");

    let mut b = bytes.clone(); b[0] = 4;
    assert_eq!(deserialize(&b), Err(TxError::BadVersion));
    let mut b = bytes.clone(); b[1] = 33;
    assert_eq!(deserialize(&b), Err(TxError::TooManyInputs));
    let mut b = bytes.clone(); b[2] = 33;
    assert_eq!(deserialize(&b), Err(TxError::TooManyOutputs));
    let mut b = bytes.clone(); b.push(0xAB);
    assert_eq!(deserialize(&b), Err(TxError::Trailing), "exact encoding: no trailing bytes");
    assert_eq!(deserialize(&bytes[..bytes.len() - 1]), Err(TxError::Short));
    let mut b = bytes.clone();
    b[3..11].copy_from_slice(&(1u64 << 32).to_le_bytes());
    assert_eq!(deserialize(&b), Err(TxError::AmountOverflow), "fee_max > A_MAX rejected");
    // spec: def:txexpiry
    let mut b = bytes.clone();
    b[11..19].copy_from_slice(&(1u64 << 32).to_le_bytes());
    assert_eq!(deserialize(&b), Err(TxError::AmountOverflow), "expiry_height > A_MAX rejected");
    let mut b = bytes.clone();
    b[27] = 0x01; b[28] = 0x00; b[29] = 0x00; b[30] = 0x7f;
    assert_eq!(deserialize(&b), Err(TxError::NonCanonicalWord), "limb == p rejected");
    let mut b = bytes.clone();
    b[19..27].copy_from_slice(&(1u64 << 32).to_le_bytes());
    assert_eq!(deserialize(&b), Err(TxError::AmountOverflow));
}

#[test]
fn tx_v3_regparams_reject_noncanonical_u32() {
    let p = 0x7f00_0001u32;
    let tx = tx_wire::worked_example_bridge_register();
    assert!(deserialize(&tx.serialize()).is_ok(), "canonical v3 round-trips");
    let mut t = tx.clone();
    t.reg_params.as_mut().unwrap().envelope_version = 1 + p;
    assert_eq!(deserialize(&t.serialize()), Err(TxError::NonCanonicalWord), "ev >= p rejected at parse");
    let mut t = tx.clone();
    t.reg_params.as_mut().unwrap().staleness_window = p;
    assert_eq!(deserialize(&t.serialize()), Err(TxError::NonCanonicalWord), "staleness_window >= p rejected");
}

#[test]
fn tx_dig_excludes_sig_and_floating_amount() {
    let c = Consts24::frozen();
    let tx = tx_wire::worked_example();
    let id = dig(&c, &tx, NET::Mainnet.domain_limbs(0)).unwrap();

    let mut t = tx.clone(); t.inputs[0].sig = vec![0xFF; 4916];
    assert_eq!(dig(&c, &t, NET::Mainnet.domain_limbs(0)).unwrap(), id, "txid excludes the signature");
    let mut t = tx.clone(); t.outputs[1].amount = 44_999;
    assert_eq!(dig(&c, &t, NET::Mainnet.domain_limbs(0)).unwrap(), id, "txid excludes the floating-change amount");
    let mut t = tx.clone(); t.outputs[1].owner = tx_wire::wd(0x99);
    assert_ne!(dig(&c, &t, NET::Mainnet.domain_limbs(0)).unwrap(), id, "txid depends on the change owner");
    let mut t = tx.clone(); t.inputs[0].amount = 50_001;
    assert_ne!(dig(&c, &t, NET::Mainnet.domain_limbs(0)).unwrap(), id, "txid depends on the input openings");
    let mut t = tx.clone(); t.outputs[0].amount = 34_998;
    assert_ne!(dig(&c, &t, NET::Mainnet.domain_limbs(0)).unwrap(), id, "txid depends on the recipient amount");
    let mut t = tx.clone(); t.fee_max = 200;
    assert_ne!(dig(&c, &t, NET::Mainnet.domain_limbs(0)).unwrap(), id, "txid depends on fee_max");
    let cb = WireTx::v1(100, tx_wire::WORKED_EXAMPLE_EXPIRY, vec![], vec![WireOutput { amount: 1, owner: tx_wire::wd(1), salt: tx_wire::wd(2), idx: 0 }]);
    assert_eq!(fee_of(&cb), Err(TxError::FeeUnderflow));
}

#[test]
fn tx_effects_layout() {
    let c = Consts24::frozen();
    let tx = tx_wire::worked_example();
    let eff = effects(&c, &tx);
    assert_eq!(&eff[0..4], &4u32.to_le_bytes(), "op_count = 4");
    assert_eq!(eff[4], 0x01, "op0 = DELETE (input 0)");
    assert_eq!(eff[4 + 49], 0x01, "op1 = DELETE (input 1)");
    assert_eq!(eff[4 + 2 * 49], 0x00, "op2 = INSERT (output 0)");
    assert_eq!(eff[4 + 3 * 49], 0x00, "op3 = INSERT (output 1)");
    assert_eq!(eff.len(), 4 + 4 * 49, "4 ops × (1 tag + 48 key)");
}

#[test]
fn tx_kats_reproduce() {
    let c = Consts24::frozen();
    let v: Value = serde_json::from_str(&conf("tx_kats.json")).unwrap();
    assert_eq!(v["tx_version"].as_u64().unwrap(), 1);
    assert_eq!(v["field_prime"].as_u64().unwrap(), 0x7f00_0001);

    let we = v["vectors"].as_array().unwrap().iter()
        .find(|x| x["name"] == "worked_example_2in2out").expect("worked example present");
    let tx = tx_wire::worked_example();
    assert_eq!(we["serialized_hex"].as_str().unwrap(), tx_wire::hex(&tx.serialize()), "serialized bytes");
    assert_eq!(we["txid"].as_str().unwrap(), word_hex12(&dig(&c, &tx, NET::Mainnet.domain_limbs(0)).unwrap()).to_lowercase(), "txid");
    assert_eq!(we["effects_hex"].as_str().unwrap(), tx_wire::hex(&effects(&c, &tx)), "effects");
    assert_eq!(we["fee_max_units"].as_u64().unwrap(), 100, "the signed ceiling");
    assert_eq!(we["surplus_units"].as_u64().unwrap(), 3, "realized(b=2, vsize) + sec 0");
    assert_eq!(we["txid_wire_hex"].as_str().unwrap(), tx_wire::hex(&word_to_bytes_12(&dig(&c, &tx, NET::Mainnet.domain_limbs(0)).unwrap())));

    let fc = &v["floating_change_stability"];
    let hi = hex::decode(fc["serialized_change_9950_hex"].as_str().unwrap()).unwrap();
    let lo = hex::decode(fc["serialized_change_9900_hex"].as_str().unwrap()).unwrap();
    assert_ne!(hi, lo, "the two re-floats differ on the wire");
    let (tx_hi, tx_lo) = (deserialize(&hi).unwrap(), deserialize(&lo).unwrap());
    let id = word_hex12(&dig(&c, &tx_hi, NET::Mainnet.domain_limbs(0)).unwrap());
    assert_eq!(id, word_hex12(&dig(&c, &tx_lo, NET::Mainnet.domain_limbs(0)).unwrap()), "re-float must not change the txid");
    assert_eq!(fc["txid"].as_str().unwrap(), id, "KAT txid reproduces");
}

#[test]
fn producer_body_reproduce() {
    let v: Value = serde_json::from_str(&conf("producer_body_kats.json")).unwrap();
    let vec0 = &v["vectors"].as_array().unwrap()[0];
    let coinbase = [(specie_prover::state_machine::EMISSION_INITIAL, tx_wire::wd(0x99))];
    let txs = [tx_wire::worked_example(), tx_wire::worked_example_5in3out()];
    let emission: u64 = coinbase.iter().map(|(a, _)| *a).sum();
    assert_eq!(vec0["emission"].as_u64().unwrap(), emission, "emission = Σ(coinbase amounts)");
    assert_eq!(vec0["coinbase_leaf_hex"].as_str().unwrap(), tx_wire::hex(&tx_wire::coinbase_leaf(&coinbase)));
    let body = tx_wire::serialize_producer_body(&coinbase, &txs);
    assert_eq!(vec0["serialized_hex"].as_str().unwrap(), tx_wire::hex(&body), "producer body bytes reproduce");
    assert_eq!(&body[..8], &emission.to_le_bytes(), "emission LE prefix");
    let cb = tx_wire::coinbase_leaf(&coinbase);
    assert_eq!(&body[8..8 + cb.len()], &cb[..], "coinbase_leaf spliced");
    assert_eq!(&body[8 + cb.len()..8 + cb.len() + 4], &0u32.to_le_bytes(), "n_matured = 0 (explicit)");
    assert_eq!(&body[12 + cb.len()..12 + cb.len() + 4], &2u32.to_le_bytes(), "n_tx = 2");

    let (de_emission, de_cb, de_txs) =
        tx_wire::deserialize_producer_body(&body).expect("producer body round-trips");
    assert_eq!(de_emission, emission, "emission round-trips");
    assert_eq!(de_cb, coinbase.to_vec(), "coinbase (amount, owner) round-trips");
    assert_eq!(de_txs, txs.to_vec(), "the n_tx WireTxs round-trip");
    let mut trailing = body.clone();
    trailing.push(0);
    assert!(tx_wire::deserialize_producer_body(&trailing).is_none(), "trailing bytes rejected");
    assert!(tx_wire::deserialize_producer_body(&body[..body.len() - 1]).is_none(), "short buffer rejected");
    let mut over = body.clone();
    over[..8].copy_from_slice(&((1u64 << 32)).to_le_bytes());
    assert!(tx_wire::deserialize_producer_body(&over).is_none(), "emission > A_MAX rejected (2-limb bound)");
    let atmax = tx_wire::serialize_producer_body(&[((1u64 << 32) - 1, tx_wire::wd(0x99))], &txs);
    assert!(tx_wire::deserialize_producer_body(&atmax).is_some(), "emission == A_MAX accepted");
}

#[test]
fn tx_digest_ffi() {
    let c = Consts24::frozen();
    let tx = tx_wire::worked_example();
    let bytes = tx.serialize();

    let mut out = [0u8; 48];
    let (mainnet, h) = (NET::Mainnet.network_id(), 0u64);
    assert_eq!(unsafe { specie_tx_digest(bytes.as_ptr(), bytes.len(), mainnet, h, out.as_mut_ptr()) }, 1);
    assert_eq!(out.to_vec(), word_to_bytes_12(&dig(&c, &tx, NET::Mainnet.domain_limbs(h)).unwrap()).to_vec(), "FFI == dig (wire form)");

    let mut out2 = [0u8; 48];
    assert!(unsafe { specie_tx_digest(bytes[..bytes.len() - 1].as_ptr(), bytes.len() - 1, mainnet, h, out2.as_mut_ptr()) } < 0,
            "short buffer rejected");

    let mut out3 = [0u8; 48];
    assert_eq!(unsafe { specie_tx_digest(bytes.as_ptr(), bytes.len(), NET::Testnet.network_id(), h, out3.as_mut_ptr()) }, 1);
    assert_ne!(out3, out, "a tx signed for mainnet must not carry its testnet digest");

    let mut out4 = [0u8; 48];
    let fork_h = specie_prover::signing_domain::TEST_SCHEDULE_WITH_ACTIVATION[1].0;
    assert_eq!(unsafe { specie_tx_digest(bytes.as_ptr(), bytes.len(), mainnet, fork_h, out4.as_mut_ptr()) }, 1);
    assert_eq!(out4, out, "mainnet's launch schedule has no activation, so height must not move its domain");

    let mut out5 = [0u8; 48];
    for bad in [0u32, 4, u32::MAX] {
        assert!(unsafe { specie_tx_digest(bytes.as_ptr(), bytes.len(), bad, h, out5.as_mut_ptr()) } < 0,
                "network_id {bad} is not designated and must be refused, not defaulted");
    }
}

// spec: def:txexpiry
#[test]
fn expiry_native_check() {
    use specie_prover::state_machine::{expiry_ok, RejectReason};
    assert_eq!(expiry_ok(100, 100), Ok(()), "includable at H == expiry (boundary is inclusive)");
    assert_eq!(expiry_ok(100, 99), Ok(()), "includable before expiry");
    assert_eq!(expiry_ok(100, 101), Err(RejectReason::ExpiredTx), "dead from expiry + 1");
    assert_eq!(expiry_ok(0, 0), Err(RejectReason::ExpiredTx), "expiry 0 (no-expiry sentinel) refused for an ordinary tx");
    assert_eq!(expiry_ok(0, 50), Err(RejectReason::ExpiredTx), "expiry 0 refused regardless of height");
    assert_eq!(expiry_ok(tx_wire::WORKED_EXAMPLE_EXPIRY, 1), Ok(()), "worked-example expiry covers low heights");
}

#[test]
fn two_placements_share_dig_txid_and_effects() {
    let c = Consts24::frozen();
    let a = tx_wire::worked_example();
    let mut b = a.clone();
    for (k, i) in b.inputs.iter_mut().enumerate() { i.idx = 1000 + k as u32; }
    for (k, o) in b.outputs.iter_mut().enumerate() { o.idx = 2000 + k as u32; }
    assert_ne!(a.serialize(), b.serialize(), "the block serialization carries placement");
    assert_eq!(dig(&c, &a, NET::Mainnet.domain_limbs(0)).unwrap(), dig(&c, &b, NET::Mainnet.domain_limbs(0)).unwrap(), "the signed message / txid excludes placement");
    assert_eq!(effects(&c, &a), effects(&c, &b), "the leaf effects exclude placement");
    assert_eq!(a.serialize().len(), b.serialize().len(), "placement bytes are fixed-size");
}

#[test]
fn nonzero_fork_id_and_high_limb_cross_impl_digests() {
    use specie_prover::signing_domain::{fork_id_at_in, TEST_SCHEDULE_WITH_ACTIVATION};
    let c = Consts24::frozen();
    let domain_for = |net: NET, fork_id: u32| -> [u32; 4] {
        let n = net.network_id();
        [n & 0xFFFF, n >> 16, fork_id & 0xFFFF, fork_id >> 16]
    };
    let f_pre = fork_id_at_in(TEST_SCHEDULE_WITH_ACTIVATION, 999);
    let f_post = fork_id_at_in(TEST_SCHEDULE_WITH_ACTIVATION, 1000);
    assert_eq!((f_pre, f_post), (0, 7));

    let v1 = tx_wire::worked_example();
    let v2 = tx_wire::worked_example_bridge_lock();
    let v3 = tx_wire::worked_example_bridge_register();

    let high_fork: u32 = 0x0003_BEEF;
    let high_low_only: u32 = 0x0000_BEEF;
    let pinned: &[(&str, &WireTx, &str, &str, &str)] = &[
        (
            "v1",
            &v1,
            "6abaa32b21254b0f2298f77a19125eca539b95b93ee79a8763225db1192ee6332a46e4907a267ff03078f27342005de5",
            "0e9dc87b574281ac4eb76edf162a86f53ad6bb1b201a209d5e3651d654f53f664aea51c84b87fc5e2ca6320f308ea26c",
            "6fb448e13a4095f16f27617d79879a2855960e8e0670fced13addbd757a33e2e424a551474ddd93f25859c0e3f174258",
        ),
        (
            "v2",
            &v2,
            "240ea2f947e7dc513daa3721206cbd16195bc08469231695659fffb05527685b4ba857fc53b9482b22d10a42277543e5",
            "303e3e502970fee6028a2d6a47475cec2e990cd6204b81fc510c896e077f9070385185bb141a89d3399a57b83d998bd3",
            "7c7570273e7c1cce6b5dd05f15cbbfae31c980db27ad2598582bb32527716c772a4fd6cc5187dbe73cdfdee66dcd7d3d",
        ),
        (
            "v3",
            &v3,
            "501b70d07ce59e8454bfa2a0088f1d5343b9b9bf68b13464377ce36d0cc1196d0b678ee819d60ac27a24c1e142a2b42c",
            "48519a6c59d060874220e928671ded2e318aea214b13f66607f64f3827d702e361628e4062d766214e71ecde79e34882",
            "3316aee148cc72676b41ef4f75c0a544713bad5b11fa50384a1ca66e68e4a0c13c92f9d814db7006523cc3a32fc2feb8",
        ),
    ];
    for &(label, tx, want_f7, want_hi, want_hi_test) in pinned {
        let d0 = dig(&c, tx, domain_for(NET::Mainnet, f_pre)).unwrap();
        let d7 = dig(&c, tx, domain_for(NET::Mainnet, f_post)).unwrap();
        let dhi = dig(&c, tx, domain_for(NET::Mainnet, high_fork)).unwrap();
        let dlo = dig(&c, tx, domain_for(NET::Mainnet, high_low_only)).unwrap();
        let dhi_test = dig(&c, tx, domain_for(NET::Testnet, high_fork)).unwrap();
        assert_ne!(d0, d7, "{label}: fork 0 vs fork 7 must differ");
        assert_ne!(d7, dhi, "{label}: fork 7 vs 0x0003_BEEF must differ");
        assert_ne!(dhi, dlo, "{label}: high fork limb (D1) must bind into the digest");
        assert_ne!(dhi, dhi_test, "{label}: network_id must still separate at non-zero fork_id");
        assert_eq!(word_hex12(&d7), want_f7, "{label}: mainnet fork 7 cross-impl digest");
        assert_eq!(word_hex12(&dhi), want_hi, "{label}: mainnet fork 0x0003BEEF cross-impl digest");
        assert_eq!(word_hex12(&dhi_test), want_hi_test, "{label}: testnet fork 0x0003BEEF cross-impl digest");
    }
}
