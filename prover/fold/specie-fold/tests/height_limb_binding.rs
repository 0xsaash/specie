//! Circuit-level check that the block height limbs must encode the canonical fold height exactly.
//!
//! The harness composes `c_canonical_msg_word` with `c_bind_height_limbs`, with the two limbs as freely
//! assigned targets so an alias can be presented. Forms:
//!   A. production binding, canonical pairs prove, including boundaries;
//!   B. production binding, the `height + p` alias (e.g. (2, 32512) for height 1) is not provable;
//!   C. mutation twin using only the field reconstruction admits the alias, showing the bit binding is
//!      the rejector.
//! Small standalone circuits, no fold proving; run with `--release`. The classed-lane wiring is covered
//! by `tests/height_limb_alias_lane.rs`.
use p3_field::{AbstractField, PrimeField64};
use p3_koala_bear::KoalaBear;
use plonky2::iop::target::Target;
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::{CircuitConfig, CircuitData};
use specie_fold::config::{C, D, NHO};
use specie_fold::gadgets::{
    c_bind_height_limbs, c_bind_height_limbs_field_only_for_test, c_canonical_msg_word,
    c_hist_height_bits,
};

const P: u64 = KoalaBear::ORDER_U64;

struct Harness {
    data: CircuitData<KoalaBear, C, D, NHO>,
    height: Target,
    h_lo: Target,
    h_hi: Target,
}

#[derive(Clone, Copy, PartialEq)]
enum Form {
    Bits,
    FieldOnly,
    BitsAndHistory,
}

fn build(form: Form) -> Harness {
    let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
    let height = b.add_virtual_target();
    let h_lo = b.add_virtual_target();
    let h_hi = b.add_virtual_target();
    match form {
        Form::Bits => {
            let bits = c_canonical_msg_word(&mut b, height);
            c_bind_height_limbs(&mut b, &bits, h_lo, h_hi);
        }
        Form::BitsAndHistory => {
            let bits = c_canonical_msg_word(&mut b, height);
            c_bind_height_limbs(&mut b, &bits, h_lo, h_hi);
            let _ = c_hist_height_bits(&mut b, height);
        }
        Form::FieldOnly => {
            let _bits = c_canonical_msg_word(&mut b, height);
            c_bind_height_limbs_field_only_for_test(&mut b, height, h_lo, h_hi);
        }
    }
    let data = b.build::<C>();
    Harness { data, height, h_lo, h_hi }
}

/// Result of attempting the circuit at an assignment; only `Verified` means a proof verified.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Verified,
    WitnessPanic,
    ProveErr,
    VerifyFailed,
}

/// Attempts to prove and verify at the given assignment and classifies the outcome.
fn run_outcome(hz: &Harness, height: u64, lo: u64, hi: u64) -> Outcome {
    let mut pw = PartialWitness::new();
    pw.set_target(hz.height, KoalaBear::from_canonical_u64(height % P));
    pw.set_target(hz.h_lo, KoalaBear::from_canonical_u64(lo % P));
    pw.set_target(hz.h_hi, KoalaBear::from_canonical_u64(hi % P));
    let prev = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| hz.data.prove(pw)));
    std::panic::set_hook(prev);
    match r {
        Ok(Ok(proof)) => if hz.data.verify(proof).is_ok() { Outcome::Verified } else { Outcome::VerifyFailed },
        Ok(Err(_)) => Outcome::ProveErr,
        Err(_) => Outcome::WitnessPanic,
    }
}

/// Returns true if the harness produced a verified proof at the assignment.
fn run(hz: &Harness, height: u64, lo: u64, hi: u64) -> bool {
    run_outcome(hz, height, lo, hi) == Outcome::Verified
}

/// The low and high 16-bit limbs an honest producer writes for height `h`.
fn honest(h: u64) -> (u64, u64) {
    (h & 0xFFFF, (h >> 16) & 0xFFFF)
}

#[test]
fn a_canonical_pairs_prove_at_representative_heights_and_boundaries() {
    let hz = build(Form::Bits);
    for h in [0u64, 1, 2, 0xFFFF, 0x1_0000, 210_000, 1_259_999, (1 << 24) - 1, P - 1] {
        let (lo, hi) = honest(h);
        assert!(run(&hz, h, lo, hi), "canonical pair must prove at height {h} (lo={lo}, hi={hi})");
    }
}

#[test]
fn e_composed_with_the_history_gate_the_lane_rejects_heights_at_or_above_2_pow_24() {
    // Composed with the history height gate, the accepted range narrows to height < 2^24.
    let hz = build(Form::BitsAndHistory);
    for h in [0u64, 1, 210_000, (1 << 24) - 1] {
        let (lo, hi) = honest(h);
        assert!(run(&hz, h, lo, hi), "the composed lane must accept height {h}");
    }
    for h in [1u64 << 24, (1 << 24) + 1, P - 1] {
        let (lo, hi) = honest(h);
        assert_ne!(run_outcome(&hz, h, lo, hi), Outcome::Verified,
            "the composed lane must NOT verify height {h} (the history gate's high-bit asserts)");
    }
    assert_ne!(run_outcome(&hz, 1, 2, 32512), Outcome::Verified, "alias still rejected when composed");
}

#[test]
fn b_the_alias_does_not_yield_a_verified_proof_under_the_production_binding() {
    let hz = build(Form::Bits);
    assert_eq!(2 + 65536 * 32512, P + 1, "the alias arithmetic must be as stated");
    let o = run_outcome(&hz, 1, 2, 32512);
    assert_ne!(o, Outcome::Verified, "the (2, 32512) alias must not yield a verified proof for height 1");
    assert_eq!(o, Outcome::WitnessPanic, "and the mechanism should be the copy constraint, not a prove/verify error");

    for h in [0u64, 1, 2, 7, 210_000] {
        let target = h + P;
        let (lo, hi) = (target & 0xFFFF, target >> 16);
        let o = run_outcome(&hz, h, lo, hi);
        assert_ne!(o, Outcome::Verified, "the h+p alias must not verify at height {h} (lo={lo}, hi={hi})");
        assert_eq!(o, Outcome::WitnessPanic, "category at height {h}");
    }

    assert_ne!(run_outcome(&hz, 100, 101, 0), Outcome::Verified, "a mismatched low limb must not verify");
    assert_ne!(run_outcome(&hz, 0x1_0000, 0, 2), Outcome::Verified, "a mismatched high limb must not verify");
}

#[test]
fn c_mutation_twin_admits_the_alias_so_the_bit_binding_is_the_rejector() {
    let twin = build(Form::FieldOnly);
    assert!(run(&twin, 1, 2, 32512), "the mutation twin must ADMIT the alias (else test B proves nothing)");
    for h in [0u64, 1, 2, 7, 210_000] {
        let target = h + P;
        assert!(run(&twin, h, target & 0xFFFF, target >> 16),
            "the twin must admit the h+p alias at height {h}");
    }
    for h in [0u64, 1, 210_000, (1 << 24) - 1] {
        let (lo, hi) = honest(h);
        assert!(run(&twin, h, lo, hi), "the twin must still accept the canonical pair at height {h}");
    }
}

#[test]
fn d_coinbase_only_blocks_are_covered_because_the_binding_is_unconditional() {
    let hz = build(Form::Bits);
    let h = 4242u64;
    let (lo, hi) = honest(h);
    assert!(run(&hz, h, lo, hi), "the binding must hold with no transaction context at all");
    assert!(!run(&hz, h, (h + P) & 0xFFFF, (h + P) >> 16), "and still reject the alias there");
}

/// Prints the gadget-level cost of each binding form; a proxy, not the classed-lane figure.
#[test]
fn f_measure_the_gadget_level_delta() {
    let field_only = build(Form::FieldOnly);
    let bits = build(Form::Bits);
    let composed = build(Form::BitsAndHistory);
    let row = |name: &str, h: &Harness| {
        eprintln!(
            "  {:<22} gates {:>3}  gate_constraints {:>4}  degree_bits {:>2}  routed_wires {:>3}",
            name,
            h.data.common.gates.len(),
            h.data.common.num_gate_constraints,
            h.data.common.degree_bits(),
            h.data.common.config.num_routed_wires,
        );
    };
    eprintln!("gadget-level cost (PROXY — not the classed-lane figure):");
    row("field-only (previous)", &field_only);
    row("bit binding (new)", &bits);
    row("+ history gate", &composed);
}
