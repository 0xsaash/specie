//! Independent value pins for the shipped recursion profile and the committed aggregate fixtures.
//! The tests fix the exact FRI and circuit configuration values, check that the profile differs from
//! the reference profile in exactly four FRI fields, check two-adicity headroom for the shipped circuit
//! sizes, and check that committed aggregates fit the consensus encoding size cap.
//! Any unapproved profile change fails here.

use plonky2::fri::reduction_strategies::FriReductionStrategy;
use plonky2::plonk::circuit_data::CircuitConfig;

#[test]
fn profile_differs_from_reference_in_exactly_four_fri_fields() {
    let mut ours = CircuitConfig::standard_recursion_config_kb();
    let base = CircuitConfig::specie_profile_reference();
    assert_eq!((ours.fri_config.rate_bits, base.fri_config.rate_bits), (4, 3));
    assert_eq!((ours.fri_config.num_query_rounds, base.fri_config.num_query_rounds), (54, 28));
    assert_eq!((ours.fri_config.proof_of_work_bits, base.fri_config.proof_of_work_bits), (22, 16));
    assert_eq!(ours.fri_config.reduction_strategy, FriReductionStrategy::ConstantArityBits(2, 5));
    assert_eq!(base.fri_config.reduction_strategy, FriReductionStrategy::ConstantArityBits(3, 5));

    ours.fri_config.rate_bits = base.fri_config.rate_bits;
    ours.fri_config.num_query_rounds = base.fri_config.num_query_rounds;
    ours.fri_config.proof_of_work_bits = base.fri_config.proof_of_work_bits;
    ours.fri_config.reduction_strategy = base.fri_config.reduction_strategy.clone();
    assert_eq!(ours, base, "an unapproved recursion-profile field changed");
}

#[test]
fn shipped_profile_values_are_pinned() {
    let c = CircuitConfig::standard_recursion_config_kb();
    assert_eq!(c.num_wires, 174, "num_wires");
    assert_eq!(c.num_routed_wires, 64, "num_routed_wires");
    assert_eq!(c.num_challenges, 21, "num_challenges (Cat-1 launch: 21 reps ~= 63 quantum bits)");
    assert_eq!(c.num_constants, 2, "num_constants");
    assert_eq!(c.security_bits, 100, "configured floor; not a security bound");
    assert_eq!(c.max_quotient_degree_factor, 8, "max_quotient_degree_factor");
    assert!(c.use_base_arithmetic_gate, "use_base_arithmetic_gate");
    assert!(!c.zero_knowledge, "zero_knowledge");
    assert_eq!(c.fri_config.rate_bits, 4, "outer rate_bits");
    assert_eq!(c.fri_config.cap_height, 4, "outer cap_height");
    assert_eq!(c.fri_config.proof_of_work_bits, 22, "outer proof_of_work_bits");
    assert_eq!(c.fri_config.num_query_rounds, 54, "outer num_query_rounds");
    assert_eq!(c.fri_config.reduction_strategy, FriReductionStrategy::ConstantArityBits(2, 5));
}

#[test]
fn rate_bits_leaves_two_adic_headroom_for_the_shipped_circuit_sizes() {
    const TWO_ADICITY: usize = 24;
    let rate_bits = CircuitConfig::standard_recursion_config_kb().fri_config.rate_bits;
    for (label, degree_bits) in [("block wrap / class wrappers", 19usize), ("fold aggregate", 18)] {
        assert!(degree_bits + rate_bits <= TWO_ADICITY,
                "{label} at 2^{degree_bits} with rate_bits {rate_bits} exceeds the two-adicity budget");
    }
}

#[test]
fn shipped_aggregate_fixtures_fit_the_encoding_cap() {
    for bytes in [
        include_bytes!("../../../../conformance/mainnet/aggregate_kats/aggregate.bin").as_slice(),
        include_bytes!("../../../../conformance/mainnet/aggregate_kats/live_aggregate.bin").as_slice(),
        include_bytes!("../../../../conformance/regtest/aggregate_kats/aggregate.bin").as_slice(),
        include_bytes!("../../../../conformance/regtest/aggregate_kats/live_aggregate.bin").as_slice(),
    ] {
        assert!(bytes.len() <= specie_fold::encoding::MAX_AGG_SIZE,
                "committed aggregate exceeds the consensus encoding cap");
    }
}
