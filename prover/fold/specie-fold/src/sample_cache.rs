//! Verified proof-sample fixtures for tests, cached on disk between runs.
//!
//! Building a wrapped class sample or a bridge op sample (lock, release, register) takes minutes.
//! When SPECIE_FOLD_SAMPLE_CACHE=1 and SPECIE_FOLD_CACHE_DIR is set, a sample is stored under
//! samples/m<fri_mode>-r<ring_depth>/, keyed by build id and sample kind, behind a file lock.
//! A stored file is size-bounded, checksummed, structurally validated and re-verified on load;
//! any failure regenerates the sample from current code. Caching is bypassed whenever a forge or
//! witness-logging seam could taint a sample, or the FRI mode differs from the one in use.
use std::fs::{self, File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::time::Instant;

use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::{CommonCircuitData, CircuitConfig, VerifierCircuitData, VerifierOnlyCircuitData};
use plonky2::plonk::proof::ProofWithPublicInputs;
use crate::gate_serializer::SpecieGateSerializer;
use sha2::{Digest, Sha256};

use crate::*;

const MAGIC: &[u8; 8] = b"SSAMPLE2";
const MAX_BYTES: usize = 16 * 1024 * 1024;
const BUILD_ID: &str = env!("SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID");
type DiskSample = (String, u64, Vec<u8>, Vec<u8>);

/// A wrapped proof with the common and verifier-only data needed to verify it.
pub(crate) struct WrappedSample {
    pub common: CommonCircuitData<KoalaBear, D, NHO>,
    pub verifier: VerifierOnlyCircuitData<C, D, NHO>,
    pub proof: ProofWithPublicInputs<KoalaBear, C, D, NHO>,
}

impl WrappedSample {
    pub(crate) fn preprocessed_commitment(&self) -> [KoalaBear; 8] {
        self.proof.public_inputs[self.proof.public_inputs.len() - 8..].try_into().unwrap()
    }
    fn into_verifier_sample(self) -> crate::testkit::VerifierSample {
        (VerifierCircuitData { common: self.common, verifier_only: self.verifier }, self.proof)
    }
}

/// The bridge operation kinds that have a cached composed sample.
pub(crate) enum BridgeSample { Lock, Release, Register }
impl BridgeSample {
    fn id(&self) -> usize { match self { Self::Lock => 0, Self::Release => 1, Self::Register => 2 } }
    fn generate(self) -> crate::testkit::VerifierSample {
        crate::testkit::verifier_sample(match self {
            Self::Lock => crate::testkit::make_one_composed_lock24().0,
            Self::Release => crate::testkit::make_one_composed_release24_bridged().0,
            Self::Register => crate::testkit::make_one_composed_register24().0,
        })
    }
}
fn label(id: usize) -> String {
    match id { 0 => "bridge-lock".into(), 1 => "bridge-release".into(), 2 => "bridge-register".into(), _ => format!("class-{id}") }
}

/// Returns the verifier sample for a bridge operation, from the cache when possible.
pub(crate) fn load_bridge(kind: BridgeSample, fri_mode: u32, ring_depth: usize) -> crate::testkit::VerifierSample {
    let id = kind.id();
    load_or_build(id, fri_mode, ring_depth, || {
        let (data, proof) = kind.generate();
        WrappedSample { common: data.common, verifier: data.verifier_only, proof }
    }).into_verifier_sample()
}

fn fresh(class: usize) -> WrappedSample {
    let (blocks, _, _) = make_real_wots_chain24_ntx(1, class_ntx(class));
    let preprocessed: [KoalaBear; 8] = blocks[0].proof.commitments.preprocessed.into();
    let (data, proof) = crate::pipeline::wrap_wots_class_seed(class, &blocks[0]);
    let sample = WrappedSample { common: data.common.clone(), verifier: data.verifier_only.clone(), proof };
    assert_eq!(sample.preprocessed_commitment(), preprocessed);
    sample
}

/// True when no forge or witness-log seam is active that could taint a cached sample.
pub(crate) fn fixtures_pristine() -> bool {
    #[cfg(feature = "test-seams")]
    {
        specie_prover::air::block_tx24::sample_cache_pristine_for_test()
            && crate::testkit::sample_cache_pristine_for_test()
            && !crate::wrap::wit_log::active()
            && std::env::var_os("SPECIE_PI_WELD_REPORT").is_none()
            && p3_fri::prover::FORGE_FINAL_POLY_DELTA.with(|c| c.get() == 0)
    }
    #[cfg(not(feature = "test-seams"))]
    { true }
}

fn can_reuse(fri_mode: u32, active_mode: u32, optin: &str, pristine: bool) -> bool {
    fri_mode == active_mode && optin == "1" && pristine
}

fn cache_directory(fri_mode: u32, ring_depth: usize) -> Option<PathBuf> {
    if !can_reuse(fri_mode, active_fri_mode(),
        &std::env::var("SPECIE_FOLD_SAMPLE_CACHE").unwrap_or_default(),
        fixtures_pristine())
    { return None; }
    std::env::var_os("SPECIE_FOLD_CACHE_DIR")
        .map(|p| PathBuf::from(p).join("samples").join(format!("m{fri_mode}-r{ring_depth}")))
}

/// Removes sample and lock files left in the cache by builds other than the current one.
pub(crate) fn prune_stale_samples(cache_dir: &Path) {
    let keep = format!("{BUILD_ID}-");
    let Ok(subdirs) = fs::read_dir(cache_dir.join("samples")) else { return; };
    for sub in subdirs.flatten() {
        let Ok(entries) = fs::read_dir(sub.path()) else { continue; };
        for e in entries.flatten() {
            let name = e.file_name();
            let Some(name) = name.to_str() else { continue; };
            let ours = name.ends_with(".sample") || name.ends_with(".lock");
            if ours && !name.starts_with(keep.as_str()) && fs::remove_file(e.path()).is_ok() {
                eprintln!("sample cache EVICT stale {}", e.path().display());
            }
        }
    }
}

/// Returns the wrapped sample for a load class, from the cache when possible.
pub(crate) fn load_class(class: usize, fri_mode: u32, ring_depth: usize) -> WrappedSample {
    load_or_build(class, fri_mode, ring_depth, || fresh(class))
}

fn load_or_build(class: usize, fri_mode: u32, ring_depth: usize, generate: impl FnOnce() -> WrappedSample) -> WrappedSample {
    let Some(dir) = cache_directory(fri_mode, ring_depth) else {
        if std::env::var("SPECIE_FOLD_SAMPLE_CACHE").as_deref() == Ok("1") {
            eprintln!("sample cache BYPASS kind={} mode={fri_mode} pristine={}",
                label(class), fixtures_pristine());
        }
        return generate();
    };
    let path = dir.join(format!("{BUILD_ID}-{class}.sample"));
    cached(&path, BUILD_ID, class, generate)
}

fn encode(sample: &WrappedSample, build: &str, class: usize) -> Option<Vec<u8>> {
    let verifier = VerifierCircuitData { common: sample.common.clone(), verifier_only: sample.verifier.clone() };
    let record: DiskSample = (build.to_owned(), class as u64,
        verifier.to_bytes(&SpecieGateSerializer).ok()?, sample.proof.to_bytes());
    let payload = serde_cbor::to_vec(&record).ok()?;
    if payload.len() > MAX_BYTES - 40 { return None; }
    let mut bytes = Vec::with_capacity(40 + payload.len());
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&Sha256::digest(&payload));
    bytes.extend_from_slice(&payload);
    Some(bytes)
}

fn decode(bytes: &[u8], build: &str, class: usize) -> Option<WrappedSample> {
    if bytes.len() < 40 || bytes.len() > MAX_BYTES || &bytes[..8] != MAGIC { return None; }
    let payload = &bytes[40..];
    if Sha256::digest(payload).as_slice() != &bytes[8..40] { return None; }
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (saved_build, saved_class, vd, proof): DiskSample = serde_cbor::from_slice(payload).ok()?;
        if saved_build != build || saved_class != class as u64 { return None; }
        let data = VerifierCircuitData::<KoalaBear, C, D, NHO>::from_bytes(vd.clone(), &SpecieGateSerializer).ok()?;
        if data.common.config != CircuitConfig::standard_recursion_config_kb()
            || data.common.fri_params.degree_bits > 20
            || data.common.fri_params.config != data.common.config.fri_config
            || data.common.fri_params.reduction_arity_bits.len() > 20
            || data.common.fri_params.reduction_arity_bits.iter().any(|&n| n > 16)
            || data.common.fri_params.reduction_arity_bits.iter().sum::<usize>() > 20
            || data.common.num_public_inputs < 8 || data.common.num_public_inputs > 4096
            || data.common.gates.len() > 256 || data.common.quotient_degree_factor > 64
            || data.common.num_constants > 4096 || data.common.num_partial_products > 4096
            || data.common.num_gate_constraints > 65536
            || !data.common.luts.is_empty()
        { return None; }
        for gate in &data.common.gates {
            if let Some(g) = gate.0.as_any().downcast_ref::<plonky2::gates::coset_interpolation::CosetInterpolationGate<KoalaBear, D>>() {
                if g.subgroup_bits > 16 || !(2..=64).contains(&g.degree)
                    || g.barycentric_weights.len() != 1usize << g.subgroup_bits { return None; }
            } else {
                let id = gate.0.id();
                if id.len() > 32768 || id.split(|c: char| !c.is_ascii_digit()).filter(|s| !s.is_empty())
                    .any(|n| n.parse::<u64>().map_or(true, |n| n > 65536)) { return None; }
                if let Some(g) = gate.0.as_any().downcast_ref::<plonky2::gates::random_access::RandomAccessGate<KoalaBear, D>>() {
                    if g.bits > 16 { return None; }
                }
            }
            if gate.0.num_wires() > data.common.config.num_wires
                || gate.0.num_constants() > data.common.num_constants
                || gate.0.num_constraints() > data.common.num_gate_constraints { return None; }
        }
        if data.to_bytes(&SpecieGateSerializer).ok()? != vd { return None; }
        let proof = ProofWithPublicInputs::<KoalaBear, C, D, NHO>::from_bytes(proof, &data.common).ok()?;
        data.verify(proof.clone()).ok()?;
        Some(WrappedSample { common: data.common, verifier: data.verifier_only, proof })
    })).ok().flatten()
}

fn load(path: &Path, build: &str, class: usize) -> Option<WrappedSample> {
    let file = File::open(path).ok()?;
    if file.metadata().ok()?.len() > MAX_BYTES as u64 { return None; }
    let mut bytes = Vec::new();
    file.take(MAX_BYTES as u64 + 1).read_to_end(&mut bytes).ok()?;
    decode(&bytes, build, class)
}

fn store(path: &Path, sample: &WrappedSample, build: &str, class: usize) -> std::io::Result<usize> {
    let bytes = encode(sample, build, class).ok_or_else(|| std::io::Error::other("sample serialization failed"))?;
    if decode(&bytes, build, class).is_none() {
        return Err(std::io::Error::other("generated sample did not pass its cache round trip"));
    }
    let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
    let result = (|| {
        let mut file = File::create(&tmp)?;
        file.write_all(&bytes)?;
        file.sync_all()?;
        fs::rename(&tmp, path)
    })();
    if result.is_err() { let _ = fs::remove_file(tmp); }
    result.map(|()| bytes.len())
}

fn cached(path: &Path, build: &str, class: usize, generate: impl FnOnce() -> WrappedSample) -> WrappedSample {
    let setup = || -> std::io::Result<File> {
        fs::create_dir_all(path.parent().unwrap())?;
        let lock = OpenOptions::new().create(true).truncate(false).read(true).write(true).open(path.with_extension("lock"))?;
        lock.lock()?;
        Ok(lock)
    };
    let Ok(_lock) = setup() else {
        eprintln!("sample cache BYPASS kind={}: unavailable directory or lock", label(class));
        return generate();
    };
    let started = Instant::now();
    if let Some(sample) = load(path, build, class) {
        eprintln!("sample cache HIT kind={} verified_in={:?}", label(class), started.elapsed());
        return sample;
    }
    eprintln!("sample cache MISS kind={} — building", label(class));
    let built = Instant::now();
    let sample = generate();
    let build_secs = built.elapsed().as_secs_f64();
    match store(path, &sample, build, class) {
        Ok(bytes)  => eprintln!("sample cache STORE kind={} built_in={build_secs:.1}s size={bytes}B", label(class)),
        Err(err) => eprintln!("sample cache STORE FAILED kind={} (built_in={build_secs:.1}s): {err}", label(class)),
    }
    sample
}

#[cfg(test)]
mod tests {
    use super::*;
    use p3_field::AbstractField;
    use plonky2::iop::witness::{PartialWitness, WitnessWrite};
    use plonky2::plonk::circuit_builder::CircuitBuilder;
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn sample() -> WrappedSample {
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let value = b.constant(KoalaBear::from_canonical_u32(42));
        b.register_public_input(value);
        let zero = b.zero();
        for _ in 0..8 { b.register_public_input(zero); }
        let data = b.build::<C>();
        let proof = data.prove(PartialWitness::new()).unwrap();
        WrappedSample { common: data.common, verifier: data.verifier_only, proof }
    }

    fn scratch() -> PathBuf {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        std::env::temp_dir().join(format!("specie-class-sample-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::SeqCst))).join("class.sample")
    }

    #[test]
    fn prune_removes_other_builds_but_keeps_current() {
        static PN: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!("specie-prune-{}-{}", std::process::id(),
            PN.fetch_add(1, Ordering::SeqCst)));
        let sub = root.join("samples").join("m0-r7");
        fs::create_dir_all(&sub).unwrap();
        let live = sub.join(format!("{BUILD_ID}-128.sample"));
        let live_lock = sub.join(format!("{BUILD_ID}-128.lock"));
        let stale = sub.join("deadbeef-128.sample");
        let stale_lock = sub.join("deadbeef-128.lock");
        for p in [&live, &live_lock, &stale, &stale_lock] { File::create(p).unwrap(); }
        prune_stale_samples(&root);
        assert!(live.exists(), "current build's sample must survive");
        assert!(live_lock.exists(), "current build's lock must survive");
        assert!(!stale.exists(), "a prior build's sample must be evicted");
        assert!(!stale_lock.exists(), "a prior build's lock must be evicted");
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn build_identity_is_present() {
        assert_eq!(BUILD_ID.len(), 64);
        assert!(BUILD_ID.bytes().all(|c| c.is_ascii_hexdigit()));
        println!("class sample build identity {BUILD_ID}");
    }

    #[test]
    fn reuse_matrix_covers_prod_and_dev_reuse_and_every_bypass() {
        assert!(can_reuse(0, 0, "1", true));
        assert!(can_reuse(1, 1, "1", true));
        for (mode, active, optin, pristine) in [
            (0, 1, "1", true), (1, 0, "1", true),
            (0, 0, "0", true), (0, 0, "", true),
            (1, 1, "0", true), (1, 1, "", true),
            (0, 0, "1", false), (1, 1, "1", false)] {
            assert!(!can_reuse(mode, active, optin, pristine),
                "mode={mode} active={active} optin={optin:?} pristine={pristine}");
        }
    }

    #[test]
    fn roundtrip_and_hit_do_not_regenerate() {
        let path = scratch();
        let initial = cached(&path, "build-a", 128, sample);
        let hit = cached(&path, "build-a", 128, || panic!("a hit regenerated the class sample"));
        assert_eq!(initial.common, hit.common);
        assert_eq!(initial.verifier, hit.verifier);
        assert_eq!(initial.proof.to_bytes(), hit.proof.to_bytes());
        fs::remove_dir_all(path.parent().unwrap()).unwrap();
    }

    #[test]
    fn wrong_build_class_truncation_and_corruption_are_misses() {
        let bytes = encode(&sample(), "build-a", 128).unwrap();
        assert!(decode(&bytes, "build-b", 128).is_none());
        assert!(decode(&bytes, "build-a", 256).is_none());
        for len in [0, 8, 39, bytes.len() - 1] { assert!(decode(&bytes[..len], "build-a", 128).is_none()); }
        let mut corrupt = bytes;
        *corrupt.last_mut().unwrap() ^= 1;
        assert!(decode(&corrupt, "build-a", 128).is_none());
    }

    #[test]
    fn valid_envelope_cannot_hide_an_invalid_proof() {
        let mut forged = sample();
        forged.proof.public_inputs[0] += KoalaBear::one();
        let bytes = encode(&forged, "build-a", 128).unwrap();
        assert!(decode(&bytes, "build-a", 128).is_none());
        let path = scratch(); fs::create_dir_all(path.parent().unwrap()).unwrap(); fs::write(&path, bytes).unwrap();
        let repaired = cached(&path, "build-a", 128, sample);
        assert_eq!(repaired.proof.public_inputs[0], KoalaBear::from_canonical_u32(42));
        assert!(load(&path, "build-a", 128).is_some());
        fs::remove_dir_all(path.parent().unwrap()).unwrap();
    }

    #[test]
    fn valid_envelope_with_oversized_gate_metadata_is_rejected() {
        use plonky2::gates::{gate::GateRef, random_access::RandomAccessGate, coset_interpolation::CosetInterpolationGate};
        let mut bad = sample();
        let mut access = RandomAccessGate::<KoalaBear, D>::new_from_config(&bad.common.config, 2);
        access.bits = usize::MAX;
        bad.common.gates = vec![GateRef::new(access)];
        assert!(decode(&encode(&bad, "build-a", 128).unwrap(), "build-a", 128).is_none());
        let mut interpolation = CosetInterpolationGate::<KoalaBear, D>::new(2);
        interpolation.subgroup_bits = 63;
        bad.common.gates = vec![GateRef::new(interpolation)];
        assert!(decode(&encode(&bad, "build-a", 128).unwrap(), "build-a", 128).is_none());
    }

    #[test]
    fn lock_serializes_cold_consumers() {
        let path = scratch();
        let calls = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..2 {
                let path = &path; let calls = &calls;
                scope.spawn(move || cached(path, "build-a", 128, || { calls.fetch_add(1, Ordering::SeqCst); sample() }));
            }
        });
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        fs::remove_dir_all(path.parent().unwrap()).unwrap();
    }

    #[test]
    fn fixture_overrides_bypass_samples() {
        use specie_prover::air::block_tx24 as block;
        assert!(block::sample_cache_pristine_for_test());
        let old = block::set_forge_preprocessed_cell_for_test(Some((0, 0)));
        assert!(!block::sample_cache_pristine_for_test());
        block::set_forge_preprocessed_cell_for_test(old);
        let _guard = block::forge_height_pi_for_test((1, 0));
        assert!(!block::sample_cache_pristine_for_test());
        drop(_guard);
        assert!(block::sample_cache_pristine_for_test());
        let pairs = specie_prover::air::fork_domain_model::production_pairs();
        let fork = block::forge_fork_pairs_for_test(pairs);
        assert!(!block::sample_cache_pristine_for_test());
        drop(fork);
        assert!(block::sample_cache_pristine_for_test());
        let prior = p3_fri::prover::FORGE_FINAL_POLY_DELTA.with(|c| c.replace(1));
        assert!(!fixtures_pristine());
        p3_fri::prover::FORGE_FINAL_POLY_DELTA.with(|c| c.set(prior));
        assert!(fixtures_pristine());
    }

    #[test]
    fn bridge_forgeries_and_recording_bypass_samples() {
        assert!(fixtures_pristine());
        {
            let _g = crate::testkit::BalanceDirectionForge::set(false);
            assert!(!fixtures_pristine());
        }
        {
            let _g = crate::testkit::BalanceAmountForge::set(1);
            assert!(!fixtures_pristine());
        }
        {
            let _g = crate::testkit::MintChainForge::set([KoalaBear::zero(); 12]);
            assert!(!fixtures_pristine());
        }
        {
            let _g = crate::testkit::MintWordForge::set([KoalaBear::zero(); 12]);
            assert!(!fixtures_pristine());
        }
        crate::wrap::wit_log::start();
        assert!(!fixtures_pristine());
        crate::wrap::wit_log::take();
        assert!(fixtures_pristine());
    }

    #[test]
    fn oversized_file_is_rejected_before_reading() {
        let path = scratch(); fs::create_dir_all(path.parent().unwrap()).unwrap();
        File::create(&path).unwrap().set_len(MAX_BYTES as u64 + 1).unwrap();
        assert!(load(&path, "build-a", 128).is_none());
        fs::remove_dir_all(path.parent().unwrap()).unwrap();
    }
}
