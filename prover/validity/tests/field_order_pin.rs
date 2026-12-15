//! Ties the field modulus used across the project to the field the prover compiles against.
//! Three Lean constants (`Specie.Machines.PowSpec.ORDER`, `Specie.Machines.MsgLane.KOALA_P`,
//! `Specie.Machines.LiftCore.P`) are the KoalaBear modulus. Production carries the value only as the
//! hand-written literal `tx_wire::P`, which the conformance JSON's `field_prime` also quotes.
//! These tests anchor that literal to the compiled field's `ORDER_U32`, so the chain Lean pin ==
//! conformance `field_prime` == `tx_wire::P` == `<F as PrimeField32>::ORDER_U32` is mechanical.

use p3_field::PrimeField32;
use specie_prover::poseidon2::F;

#[test]
fn wire_p_is_the_compiled_field_order() {
    assert_eq!(
        specie_prover::tx_wire::P,
        <F as PrimeField32>::ORDER_U32,
        "tx_wire::P is a hand-written literal and no longer matches the compiled KoalaBear field; the \
         conformance JSON's field_prime quotes this literal and the Lean corpus pins the same value, so \
         a drift here invalidates all three"
    );
}

#[test]
fn conformance_field_prime_is_that_same_value() {
    let txt = std::fs::read_to_string("../../conformance/consensus_constants.json")
        .expect("conformance/consensus_constants.json");
    let j: serde_json::Value = serde_json::from_str(&txt).unwrap();
    let fp = j["field_prime"].as_u64().expect("field_prime must be a number");
    assert_eq!(
        fp as u32,
        <F as PrimeField32>::ORDER_U32,
        "the conformance JSON's field_prime disagrees with the compiled field"
    );
}
