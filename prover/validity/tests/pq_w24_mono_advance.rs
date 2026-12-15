//! Gate for the mono-counter weld (`air::mono_advance24`) in the width-24 prover.
//! A strictly increasing mono counter (mono' > mono) is provable and verifies, including across a
//! 16-bit limb boundary. An equal or decreasing counter is unprovable, which enforces anti-replay
//! (the spec's AnchorAdvanceInvalid condition). Run with `--release`.
use p3_uni_stark::{prove, verify};
use specie_prover::air::mono_advance24 as ma;
use specie_prover::config::make_config;

fn verifies(mo: u32, mn: u32) -> bool {
    let cfg = make_config();
    let air = ma::MonoAdvance24Air;
    let pis = ma::public_inputs(mo, mn);
    if mn <= mo {
        let legal = ma::build_trace(mo, mo + 1, 2);
        let p = prove(&cfg, &air, legal, &pis);
        return verify(&cfg, &air, &p, &pis).is_ok();
    }
    let trace = ma::build_trace(mo, mn, 2);
    let p = prove(&cfg, &air, trace, &pis);
    verify(&cfg, &air, &p, &pis).is_ok()
}

#[test]
fn mono_must_strictly_advance() {
    assert!(verifies(0, 1), "0 -> 1 advance verifies");
    assert!(verifies(41, 100), "41 -> 100 advance verifies");
    assert!(verifies(0xffff, 0x1_0000), "cross-limb advance verifies");
    assert!(!verifies(5, 5), "mono' == mono (replay) must be UNPROVABLE");
    assert!(!verifies(9, 3), "mono' < mono must be UNPROVABLE");
}
