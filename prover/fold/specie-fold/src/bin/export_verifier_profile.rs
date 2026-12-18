//! Exports the production release circuit's common data and reports the pinned verifier profile.
//! Usage: export_verifier_profile ROOT OUTPUT (ROOT = repository root, OUTPUT = output directory).
//! Writes OUTPUT/release-common.bin, checks it round-trips and is deterministic, then prints the
//! release degree, public-input count, preprocessed commitment and outer FRI settings as JSON,
//! followed by the degree and public-input count of each pinned aggregate verifier key.
//! Forces production FRI mode and asserts the active parameters equal the production constants.
//! Run on the Linux proving host: building the canonical burn common data proves a sample.
use p3_field::PrimeField32;
use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::{CommonCircuitData, VerifierCircuitData};
use specie_fold::gate_serializer::SpecieGateSerializer;
use specie_fold::config::{C, D, NHO};
use std::path::PathBuf;

fn main() {
    let mut args = std::env::args().skip(1);
    let root = PathBuf::from(args.next().expect("repository root"));
    let out = PathBuf::from(args.next().expect("output directory"));
    assert!(args.next().is_none(), "usage: export_verifier_profile ROOT OUTPUT");
    std::fs::create_dir_all(&out).unwrap();
    specie_fold::config::set_fri_mode(0).expect("export_verifier_profile must select production FRI mode");
    assert_eq!(specie_fold::config::active_fri_mode(), 0);
    let triple = specie_fold::config::fri_params();
    assert_eq!(
        triple,
        (
            specie_fold::PROD_LOG_BLOWUP,
            specie_fold::PROD_NUM_QUERIES,
            specie_fold::PROD_POW_BITS
        ),
        "production mode must return the production triple",
    );
    eprintln!(
        "exporting at production FRI rate {}/{}q/pow{}, outer D = {}, inner D_INNER = {}",
        triple.0, triple.1, triple.2, specie_fold::D, specie_fold::D_INNER,
    );
    let serializer = SpecieGateSerializer;
    let common = specie_fold::pipeline::build_canonical_batch_burn_common();
    assert_eq!(common.num_public_inputs, specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS);
    let bytes = common.to_bytes(&serializer).unwrap();
    let decoded = CommonCircuitData::<KoalaBear, D, NHO>::from_bytes(bytes.clone(), &serializer).unwrap();
    assert_eq!(decoded, common);
    let repeated = specie_fold::pipeline::build_canonical_batch_burn_common();
    assert_eq!(bytes, repeated.to_bytes(&serializer).unwrap());
    std::fs::write(out.join("release-common.bin"), bytes).unwrap();
    let commitment = specie_fold::pipeline::batch_release_preproc_commitment().map(|x| x.as_canonical_u32());
    let fri = &common.config.fri_config;
    println!("{{\"release_degree_bits\":{},\"release_public_inputs\":{},\"d_release\":{:?},\"outer_fri\":{{\"rate_bits\":{},\"cap_height\":{},\"proof_of_work_bits\":{},\"num_query_rounds\":{}}}}}",
        common.degree_bits(), common.num_public_inputs, commitment,
        fri.rate_bits, fri.cap_height, fri.proof_of_work_bits, fri.num_query_rounds);
    for (name, path) in [("depth7", "conformance/mainnet/fold_vk.bin"), ("depth3", "conformance/regtest/fold_vk.bin")] {
        let bytes = std::fs::read(root.join(path)).unwrap();
        let vk = VerifierCircuitData::<KoalaBear, C, D, NHO>::from_bytes(bytes.clone(), &serializer).unwrap();
        assert_eq!(vk.to_bytes(&serializer).unwrap(), bytes);
        println!("{{\"aggregate\":\"{}\",\"degree_bits\":{},\"public_inputs\":{}}}",
            name, vk.common.degree_bits(), vk.common.num_public_inputs);
    }
}
