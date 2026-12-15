//! The operand contract of `gadgets::c_u32_add`, and where the arithmetic limits actually lie.
//!
//! The helper splits operands into 16-bit halves and range-proves each half-sum with `split_le(_, 18)`.
//! Its callers inside `c_blake3_g` use 2 or 3 operands, so the contract is a guard for reuse.
//! Breaking it has different consequences by operand count:
//!   4 terms: still correct (4*(2^16-1) < 2^18) but outside the documented contract.
//!   5 up to the cliff: unprovable, as a half-sum can exceed 2^18-1 while below p (liveness failure).
//!   above p/(2^16-1): half-sums could wrap past p (a soundness cliff), derived in the last test.
//! The assert enforces 1..=3 operands, tighter than every cliff.
//! Booleanity of the inputs is a caller obligation the gadget cannot detect: a limb of 2 gives a small,
//! decomposable and simply wrong half-sum, so there is no test for it.
//! Runs with the dev FRI config (`--release`).

use p3_koala_bear::KoalaBear as F;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use specie_fold::config::{D, NHO};
use specie_fold::gadgets::{c_u32_add, c_u32_const, U32_ADD_MAX_TERMS};

fn panic_msg(e: Box<dyn std::any::Any + Send>) -> String {
    e.downcast_ref::<String>().cloned().unwrap_or_else(|| {
        e.downcast_ref::<&str>().map(|s| (*s).to_string()).unwrap_or_else(|| "<non-string>".into())
    })
}

fn construct(n: usize, width: usize) -> Result<(), String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
        let mut b = CircuitBuilder::<F, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let owned: Vec<Vec<_>> = (0..n)
            .map(|k| {
                let mut w = c_u32_const(&mut b, 0x0101_0101 * (k as u32 + 1));
                w.truncate(width);
                w
            })
            .collect();
        let refs: Vec<&Vec<_>> = owned.iter().collect();
        let _ = c_u32_add(&mut b, &refs);
    }))
    .map_err(panic_msg)
}

#[test]
fn the_contracted_arities_build() {
    for n in 1..=U32_ADD_MAX_TERMS {
        construct(n, 32).unwrap_or_else(|e| panic!("{n} operands must build: {e}"));
    }
    println!("arities 1..={U32_ADD_MAX_TERMS} build (the Blake3 G function uses 2 and 3)");
}

#[test]
fn arity_outside_the_contract_is_refused_at_construction() {
    let too_many = construct(U32_ADD_MAX_TERMS + 1, 32).expect_err("4 operands must be refused");
    assert!(too_many.contains("c_u32_add: 4 terms"), "wrong panic: {too_many}");
    let none = construct(0, 32).expect_err("0 operands must be refused");
    assert!(none.contains("c_u32_add: 0 terms"), "wrong panic: {none}");
    println!("refused at CONSTRUCTION — {too_many}");
    assert!(4 * ((1u64 << 16) - 1) < (1u64 << 18), "4 operands would still fit 18 bits");
    assert!(5 * ((1u64 << 16) - 1) >= (1u64 << 18), "5 operands would not — the liveness cliff");
    assert!(5 * ((1u64 << 16) - 1) < 2_130_706_433, "and 5 operands stay below p, so unprovable not unsound");
}

#[test]
fn a_short_operand_is_refused_at_construction() {
    let e = construct(2, 31).expect_err("a 31-bit operand must be refused");
    assert!(e.contains("has 31 bits"), "wrong panic: {e}");
    println!("refused at CONSTRUCTION — {e}");
}

#[test]
fn the_soundness_cliff_is_where_it_is_claimed() {
    let p = 2_130_706_433u64;
    let max_half = (1u64 << 16) - 1;
    let cliff = p / max_half;
    assert!(cliff * max_half <= p, "below the cliff no half-sum can reach p");
    assert!((cliff + 1) * max_half > p, "above it one can");
    println!("soundness cliff at {cliff} operands — {} x the documented contract", cliff / U32_ADD_MAX_TERMS as u64);
}
