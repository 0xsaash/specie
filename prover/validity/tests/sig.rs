//! WOTS+ signature scheme test: sign, verify and wire round trips.
//! Checks that a key's address equals its compressed public-key owner, that the scheme is stateful
//! (each spend consumes one tree leaf), that a valid signature verifies, and that a wrong message or
//! wrong owner is rejected. Also round-trips the canonical byte encoding, rejects a truncated
//! signature, and checks the byte-level verification fast path.

use rand::rngs::SmallRng;
use rand::{RngExt, SeedableRng};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24 as Consts, Word12 as Word};
use specie_prover::sig::{SigScheme, WotsScheme};

fn nd(r: &mut SmallRng) -> Word {
    core::array::from_fn(|_| F::new(r.random::<u32>()))
}

#[test]
fn v3_sig_wots_scheme_verifies() {
    let c = Consts::frozen();
    let mut r = SmallRng::seed_from_u64(0x574F);
    let sk: [Word; 133] = core::array::from_fn(|_| nd(&mut r));
    let kp = core::array::from_fn(|_| F::new(r.random::<u32>()));
    let k = specie_prover::wots_w24::keygen(&c, sk, kp);

    assert_eq!(WotsScheme::address(&c, &k), k.owner, "WOTS address == compress_pk owner");
    assert!(
        WotsScheme::stateful(),
        "the active scheme is XMSS-over-WOTS: STATEFUL — a signer consumes one tree leaf per spend and \
         must persist a leaf cursor"
    );

    let owner = WotsScheme::address(&c, &k);
    let msg = nd(&mut r);
    let sig = WotsScheme::sign(&c, &k, 0, &msg);
    assert!(WotsScheme::verify(&c, &owner, &msg, &sig), "valid sig must verify");
    let bad = nd(&mut r);
    assert!(!WotsScheme::verify(&c, &owner, &bad, &sig), "wrong message must reject");
    let other = nd(&mut r);
    assert!(!WotsScheme::verify(&c, &other, &msg, &sig), "wrong owner must reject");

    let bytes = WotsScheme::to_bytes(&sig);
    let sig2 = WotsScheme::from_bytes(&bytes).expect("wots sig parses");
    assert!(WotsScheme::verify(&c, &owner, &msg, &sig2), "parsed sig verifies");
    assert!(WotsScheme::from_bytes(&bytes[..bytes.len() - 1]).is_none(), "short sig rejected");
    assert!(WotsScheme::verify_bytes(&c, &owner, &msg, &bytes), "verify_bytes hot-path accepts");
}
