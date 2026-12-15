//! Durable bake-cache integrity for the fold prover.
//! The production-FRI fold bake takes over 40 minutes and is chain-independent, so it is cached on
//! disk (directory from SPECIE_FOLD_CACHE_DIR). The prover key is trusted transitively: every
//! proof is checked against the verifier data, so a bad key yields non-verifying proofs, never a
//! false accept. The verifier key is the strong anchor: its sha256 must equal the pinned
//! conformance fold_vk_sha256 or the cache is rejected (fail closed). Only production FRI is
//! pinned; keep production and dev-FRI cache directories separate. Loading transiently needs about
//! twice the artifact size in RAM. Also holds the bespoke generator serializer for the fold.

use sha2::{Digest, Sha256};

use crate::vk::fold_vk_digest;
use p3_koala_bear::KoalaBear;
use plonky2::plonk::circuit_data::CircuitData;
use crate::{C, D, NHO};

const MAINNET_RING_DEPTH: usize = 7;
const REGTEST_RING_DEPTH: usize = 3;

const MAINNET_PIN_JSON: &str = include_str!("../../../../conformance/mainnet/fold_vk.json");
const REGTEST_PIN_JSON: &str = include_str!("../../../../conformance/regtest/fold_vk.json");

/// Why a cache load was rejected; every variant is fail-closed and leads to a rebake.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CacheError {
    VkDigestMismatch { computed: String, pinned: String },
    NoPinForRingDepth(usize),
}

fn extract_pin(json: &str) -> Option<&str> {
    let after = json.split("\"fold_vk_sha256\"").nth(1)?;
    let start = after.find('"')? + 1;
    let rest = &after[start..];
    let end = rest.find('"')?;
    Some(&rest[..end])
}

/// Pinned fold verifier-key sha256 (hex) for a ring depth, or None if unpinned.
pub fn pinned_vk_sha256_hex(ring_depth: usize) -> Option<&'static str> {
    let json = match ring_depth {
        MAINNET_RING_DEPTH => MAINNET_PIN_JSON,
        REGTEST_RING_DEPTH => REGTEST_PIN_JSON,
        _ => return None,
    };
    extract_pin(json)
}

/// sha256 (hex) of a baked fold circuit's verifier bytes.
pub fn verifier_sha256_hex(cyc: &CircuitData<KoalaBear, C, D, NHO>) -> String {
    fold_vk_digest(cyc).iter().map(|b| format!("{b:02x}")).collect()
}

/// Fail-closed comparison of a computed verifier digest against the pinned one.
pub fn anchor_digests(computed_hex: &str, pinned_hex: &str) -> Result<(), CacheError> {
    if computed_hex.eq_ignore_ascii_case(pinned_hex) {
        Ok(())
    } else {
        Err(CacheError::VkDigestMismatch { computed: computed_hex.to_string(), pinned: pinned_hex.to_string() })
    }
}

/// Accepts a loaded or baked circuit only if its verifier digest equals the pinned digest.
pub fn anchor_or_reject(
    cyc: &CircuitData<KoalaBear, C, D, NHO>,
    ring_depth: usize,
) -> Result<(), CacheError> {
    let pinned = pinned_vk_sha256_hex(ring_depth).ok_or(CacheError::NoPinForRingDepth(ring_depth))?;
    anchor_digests(&verifier_sha256_hex(cyc), pinned)
}

/// Cache key binding ring depth, FRI mode and the pinned digest; None if unpinned.
pub fn cache_key(fri_mode: u32, ring_depth: usize) -> Option<String> {
    let pinned = pinned_vk_sha256_hex(ring_depth)?;
    let mut h = Sha256::new();
    h.update(b"specie-fold-bake-cache-v2\0");
    h.update((ring_depth as u64).to_le_bytes());
    h.update((fri_mode as u64).to_le_bytes());
    h.update(pinned.as_bytes());
    Some(h.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/// Cache file name for a key.
pub fn cache_file_name(key: &str) -> String {
    format!("{key}.foldbake")
}

fn prune_stale_foldbakes(dir: &std::path::Path, fri_mode: u32, ring_depth: usize) {
    let Some(key) = cache_key(fri_mode, ring_depth) else { return; };
    let live = cache_file_name(&key);
    let Ok(entries) = std::fs::read_dir(dir) else { return; };
    for e in entries.flatten() {
        let name = e.file_name();
        let Some(name) = name.to_str() else { continue; };
        if name.ends_with(".foldbake") && name != live && std::fs::remove_file(e.path()).is_ok() {
            eprintln!("specie-fold: durable cache EVICT stale {}", e.path().display());
        }
    }
}

fn prune_stale_production_cache(fri_mode: u32, ring_depth: usize) {
    if fri_mode != PROD_FRI_MODE { return; }
    let Some(base) = std::env::var_os("SPECIE_FOLD_CACHE_DIR") else { return; };
    let base = std::path::Path::new(&base);
    prune_stale_foldbakes(base, fri_mode, ring_depth);
    crate::sample_cache::prune_stale_samples(base);
}


use plonky2::util::serialization::{Buffer, GateSerializer, IoError, IoResult, Read, WitnessGeneratorSerializer, Write};
use crate::canonicity::CycCanonClassedTargets;

const MAX_CLASS_BLOCKS: usize = 64;

fn write_targets(
    buf: &mut Vec<u8>,
    t: &CycCanonClassedTargets,
    gate_ser: &dyn GateSerializer<KoalaBear, D, NHO>,
) -> IoResult<()> {
    buf.write_target_bool(t.condition)?;
    buf.write_target_proof_with_public_inputs::<D, NHO>(&t.inner)?;
    match &t.bridge_agg {
        Some(p) => {
            buf.write_bool(true)?;
            buf.write_target_proof_with_public_inputs::<D, NHO>(p)?;
        }
        None => buf.write_bool(false)?,
    }
    buf.write_target_vec(&t.ring.statement)?;
    buf.write_target_vec(&t.ring.siblings)?;
    buf.write_target_vec(&t.q_initial)?;
    buf.write_target_bool_vec(&t.class_sel)?;
    buf.write_target_bool_vec(&t.net_sel)?;
    buf.write_target_vec(&t.network)?;
    buf.write_usize(t.class_blocks.len())?;
    for cb in &t.class_blocks {
        buf.write_target_proof_with_public_inputs::<D, NHO>(cb)?;
    }
    buf.write_target_vec(&t.work.row)?;
    buf.write_target_vec(&t.work.statement)?;
    buf.write_target_vec(&t.pow_words)?;
    buf.write_target_verifier_circuit::<NHO>(&t.verifier_data_target)?;
    buf.write_common_circuit_data(&t.common, gate_ser)?;
    Ok(())
}

fn read_bounded_count(buf: &mut Buffer, max: usize) -> IoResult<usize> {
    let n = buf.read_usize()?;
    if n > max {
        return Err(IoError);
    }
    Ok(n)
}

fn read_targets(
    buf: &mut Buffer,
    gate_ser: &dyn GateSerializer<KoalaBear, D, NHO>,
) -> IoResult<CycCanonClassedTargets> {
    let condition = buf.read_target_bool()?;
    let inner = buf.read_target_proof_with_public_inputs::<D, NHO>()?;
    let bridge_agg = if buf.read_bool()? {
        Some(buf.read_target_proof_with_public_inputs::<D, NHO>()?)
    } else {
        None
    };
    let ring_statement = buf.read_target_vec()?;
    let ring_siblings = buf.read_target_vec()?;
    let q_initial = buf.read_target_vec()?;
    let class_sel = buf.read_target_bool_vec()?;
    let net_sel = buf.read_target_bool_vec()?;
    let network = buf.read_target_vec()?;
    let n = read_bounded_count(buf, MAX_CLASS_BLOCKS)?;
    let mut class_blocks = Vec::with_capacity(n);
    for _ in 0..n {
        class_blocks.push(buf.read_target_proof_with_public_inputs::<D, NHO>()?);
    }
    let work_row = buf.read_target_vec()?;
    let work_statement = buf.read_target_vec()?;
    let pow_words = buf.read_target_vec()?;
    let verifier_data_target = buf.read_target_verifier_circuit::<NHO>()?;
    let common = buf.read_common_circuit_data(gate_ser)?;
    Ok(CycCanonClassedTargets {
        condition, inner, bridge_agg, ring: crate::canonicity::BenchRingTargets { statement: ring_statement, siblings: ring_siblings },
        q_initial, class_sel, net_sel, network, class_blocks,
        work: crate::work_inline_lab::WorkTargets { row: work_row, statement: work_statement }, pow_words, verifier_data_target, common,
    })
}

/// Atomically stores the circuit and target handles via a synced temp file and rename.
pub fn store_cyc_tgts(
    path: &std::path::Path,
    cyc: &CircuitData<KoalaBear, C, D, NHO>,
    tgts: &CycCanonClassedTargets,
    gate_ser: &dyn GateSerializer<KoalaBear, D, NHO>,
    gen_ser: &dyn WitnessGeneratorSerializer<KoalaBear, D, NHO>,
) -> std::io::Result<()> {
    let cyc_bytes = cyc
        .to_bytes(gate_ser, gen_ser)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("cyc.to_bytes: {e:?}")))?;
    let mut out = (cyc_bytes.len() as u64).to_le_bytes().to_vec();
    out.extend_from_slice(&cyc_bytes);
    write_targets(&mut out, tgts, gate_ser)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("write_targets: {e:?}")))?;
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension(format!("foldbake.{}.tmp", std::process::id()));
    {
        use std::io::Write as _;
        let mut f = std::fs::File::create(&tmp)?;
        f.write_all(&out)?;
        f.sync_all()?;
    }
    std::fs::rename(&tmp, path)?;
    if let Some(dir) = path.parent() {
        if let Ok(d) = std::fs::File::open(dir) {
            let _ = d.sync_all();
        }
    }
    Ok(())
}

/// Loads the circuit and targets, returning None on any problem; the caller anchors the result.
pub fn load_cyc_tgts(
    path: &std::path::Path,
    gate_ser: &dyn GateSerializer<KoalaBear, D, NHO>,
    gen_ser: &dyn WitnessGeneratorSerializer<KoalaBear, D, NHO>,
) -> Option<(CircuitData<KoalaBear, C, D, NHO>, CycCanonClassedTargets)> {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            eprintln!("specie-fold: durable cache MISS — no artifact at {} — baking", path.display());
            return None;
        }
        Err(e) => {
            eprintln!("specie-fold: durable cache load — read FAILED ({e}) at {} — rebaking", path.display());
            return None;
        }
    };
    if bytes.len() < 8 {
        eprintln!("specie-fold: durable cache load — file too small ({} B < 8-byte header) at {} — rebaking",
            bytes.len(), path.display());
        return None;
    }
    let clen = u64::from_le_bytes(bytes[0..8].try_into().ok()?) as usize;
    let cyc_end = 8usize.checked_add(clen)?;
    if cyc_end > bytes.len() {
        eprintln!("specie-fold: durable cache load — truncated: cyc_len={clen} exceeds file size {} at {} — rebaking",
            bytes.len(), path.display());
        return None;
    }
    let cyc = {
        match CircuitData::from_bytes(&bytes[8..cyc_end], gate_ser, gen_ser) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("specie-fold: durable cache load — cyc from_bytes FAILED: {e:?} (cyc_len={clen}) — rebaking");
                return None;
            }
        }
    };
    let mut b = Buffer::new(&bytes[cyc_end..]);
    let tgts = match read_targets(&mut b, gate_ser) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("specie-fold: durable cache load — read_targets FAILED: {e:?} — rebaking");
            return None;
        }
    };
    Some((cyc, tgts))
}


use plonky2::plonk::circuit_data::CommonCircuitData;
use crate::gate_serializer::SpecieGateSerializer;
use plonky2::iop::generator::{SimpleGenerator, WitnessGeneratorRef};
use plonky2::{get_generator_tag_impl, read_generator_impl};

use plonky2::gadgets::arithmetic::{EqualityGenerator, QuotientOrZeroGenerator};
use plonky2::gadgets::arithmetic_extension::QuotientGeneratorExtension;
use plonky2::gadgets::split_base::BaseSumGenerator;
use plonky2::gadgets::split_join::WireSplitGenerator;
use plonky2::gates::add_many::AddManyGenerator;
use plonky2::gates::apply_mat4::ApplyMat4Generator;
use plonky2::gates::arithmetic_base::ArithmeticBaseGenerator;
use plonky2::gates::arithmetic_extension::ArithmeticExtensionGenerator;
use plonky2::gates::base_sum::BaseSplitGenerator;
use plonky2::gates::coset_interpolation::InterpolationGenerator;
use plonky2::gates::exponentiation::ExponentiationGenerator;
use plonky2::gates::multiplication_extension::MulExtensionGenerator;
use plonky2::gates::poseidon2_koalabear::Poseidon2KoalaBearGenerator;
use plonky2::gates::random_access::RandomAccessGenerator;
use plonky2::gates::reducing::ReducingGenerator;
use plonky2::gates::reducing_extension::ReducingGenerator as ReducingExtensionGenerator;
use plonky2::iop::generator::{ConstantGenerator, RandomValueGenerator};
use plonky2::recursion::dummy_circuit::DummyProofGenerator;

/// Generator serializer that resolves each dummy-proof generator against its inner common.
pub struct FoldGeneratorSerializer {
    pub dummy_candidates: Vec<CommonCircuitData<KoalaBear, D, NHO>>,
}

const FOLD_GEN_DUMMY_TAG: u32 = 7;

impl FoldGeneratorSerializer {
    fn dummy_common_at<'a>(
        &'a self,
        idx: usize,
        outer_common: &'a CommonCircuitData<KoalaBear, D, NHO>,
    ) -> Option<&'a CommonCircuitData<KoalaBear, D, NHO>> {
        let n = self.dummy_candidates.len();
        if idx < n {
            Some(&self.dummy_candidates[idx])
        } else if idx == n {
            Some(outer_common)
        } else {
            None
        }
    }

    fn resolve_dummy_index(
        &self,
        body: &[u8],
        outer_common: &CommonCircuitData<KoalaBear, D, NHO>,
    ) -> Option<usize> {
        for (ci, cand) in self.dummy_candidates.iter().chain(core::iter::once(outer_common)).enumerate() {
            let mut trial = Buffer::new(body);
            let Ok(dummy) =
                <DummyProofGenerator<KoalaBear, C, D, NHO> as SimpleGenerator<KoalaBear, D, NHO>>::deserialize(&mut trial, cand)
            else {
                continue;
            };
            if trial.pos() != body.len() {
                continue;
            }
            let mut check: Vec<u8> = Vec::new();
            if SimpleGenerator::<KoalaBear, D, NHO>::serialize(&dummy, &mut check, cand).is_ok()
                && check.as_slice() == body
            {
                return Some(ci);
            }
        }
        None
    }

    fn read_dummy(
        &self,
        buf: &mut Buffer,
        outer_common: &CommonCircuitData<KoalaBear, D, NHO>,
    ) -> IoResult<WitnessGeneratorRef<KoalaBear, D, NHO>> {
        let idx = Read::read_u32(buf)? as usize;
        let cand = self.dummy_common_at(idx, outer_common).ok_or(IoError)?;
        let dummy =
            <DummyProofGenerator<KoalaBear, C, D, NHO> as SimpleGenerator<KoalaBear, D, NHO>>::deserialize(buf, cand)?;
        Ok(WitnessGeneratorRef::new(SimpleGenerator::<KoalaBear, D, NHO>::adapter(dummy)))
    }
}

impl WitnessGeneratorSerializer<KoalaBear, D, NHO> for FoldGeneratorSerializer {
    fn write_generator(
        &self,
        buf: &mut Vec<u8>,
        generator: &WitnessGeneratorRef<KoalaBear, D, NHO>,
        common: &CommonCircuitData<KoalaBear, D, NHO>,
    ) -> IoResult<()> {
        type F = KoalaBear;
        const NUM_HASH_OUT_ELTS: usize = NHO;
        let tag = get_generator_tag_impl!(
            generator,
            AddManyGenerator, ApplyMat4Generator<D>, ArithmeticBaseGenerator<F, D>,
            ArithmeticExtensionGenerator<F, D>, BaseSplitGenerator<2>, BaseSumGenerator<2>,
            ConstantGenerator<F>, DummyProofGenerator<F, C, D, NUM_HASH_OUT_ELTS>,
            ExponentiationGenerator<F, D>, InterpolationGenerator<F, D>, MulExtensionGenerator<F, D>,
            Poseidon2KoalaBearGenerator<F, D>, QuotientGeneratorExtension<D>, RandomAccessGenerator<F, D>,
            RandomValueGenerator, ReducingExtensionGenerator<D>, ReducingGenerator<D>, WireSplitGenerator, QuotientOrZeroGenerator, EqualityGenerator
        )?;
        Write::write_u32(buf, tag)?;
        if tag == FOLD_GEN_DUMMY_TAG {
            let mut body: Vec<u8> = Vec::new();
            generator.0.serialize(&mut body, common)?;
            let idx = self.resolve_dummy_index(&body, common).ok_or(IoError)?;
            Write::write_u32(buf, idx as u32)?;
            buf.extend_from_slice(&body);
            return Ok(());
        }
        generator.0.serialize(buf, common)
    }

    fn read_generator(
        &self,
        buf: &mut Buffer,
        common: &CommonCircuitData<KoalaBear, D, NHO>,
    ) -> IoResult<WitnessGeneratorRef<KoalaBear, D, NHO>> {
        type F = KoalaBear;
        const NUM_HASH_OUT_ELTS: usize = NHO;
        let tag = Read::read_u32(buf)?;
        if tag == FOLD_GEN_DUMMY_TAG {
            return self.read_dummy(buf, common);
        }
        read_generator_impl!(
            buf, tag, common,
            AddManyGenerator, ApplyMat4Generator<D>, ArithmeticBaseGenerator<F, D>,
            ArithmeticExtensionGenerator<F, D>, BaseSplitGenerator<2>, BaseSumGenerator<2>,
            ConstantGenerator<F>, DummyProofGenerator<F, C, D, NUM_HASH_OUT_ELTS>,
            ExponentiationGenerator<F, D>, InterpolationGenerator<F, D>, MulExtensionGenerator<F, D>,
            Poseidon2KoalaBearGenerator<F, D>, QuotientGeneratorExtension<D>, RandomAccessGenerator<F, D>,
            RandomValueGenerator, ReducingExtensionGenerator<D>, ReducingGenerator<D>, WireSplitGenerator, QuotientOrZeroGenerator, EqualityGenerator
        )
    }
}

fn fold_serializers(dummy_candidates: Vec<CommonCircuitData<KoalaBear, D, NHO>>) -> (SpecieGateSerializer, FoldGeneratorSerializer) {
    (SpecieGateSerializer, FoldGeneratorSerializer { dummy_candidates })
}

const PROD_FRI_MODE: u32 = 0;

fn load_or_build_locked<T>(
    path: &std::path::Path,
    mut load: impl FnMut() -> Option<T>,
    build: impl FnOnce() -> T,
) -> T {
    if let Some(value) = load() { return value; }
    let acquire = || -> std::io::Result<std::fs::File> {
        if let Some(parent) = path.parent() { std::fs::create_dir_all(parent)?; }
        let lock = std::fs::OpenOptions::new().create(true).truncate(false)
            .read(true).write(true).open(path.with_extension("foldbake.lock"))?;
        lock.lock()?;
        Ok(lock)
    };
    let started = std::time::Instant::now();
    match acquire() {
        Ok(_lock) => {
            eprintln!("specie-fold: durable cache bake lock acquired ({}) after {:?}", path.display(), started.elapsed());
            if let Some(value) = load() {
                eprintln!("specie-fold: durable cache filled while waiting ({})", path.display());
                value
            } else { build() }
        },
        Err(error) => {
            eprintln!("specie-fold: durable cache lock unavailable ({}): {error} — baking independently", path.display());
            build()
        }
    }
}

/// Loads the fold circuit from the durable cache or bakes and stores it; production loads are anchored.
pub fn load_or_bake_fixed_point<Bake>(
    fri_mode: u32,
    ring_depth: usize,
    dummy_candidates: Vec<CommonCircuitData<KoalaBear, D, NHO>>,
    bake: Bake,
) -> (CircuitData<KoalaBear, C, D, NHO>, CycCanonClassedTargets)
where
    Bake: FnOnce() -> (CircuitData<KoalaBear, C, D, NHO>, CycCanonClassedTargets),
{
    #[cfg(feature = "test-seams")]
    if std::env::var("SPECIE_FOLD_SAMPLE_CACHE").as_deref() == Ok("1")
        && !crate::sample_cache::fixtures_pristine() {
        eprintln!("specie-fold: durable cache BYPASS — fixture overrides or recording active");
        return bake();
    }
    let path = match std::env::var_os("SPECIE_FOLD_CACHE_DIR") {
        None => {
            eprintln!("specie-fold: durable cache DISABLED (SPECIE_FOLD_CACHE_DIR unset) — baking (fri_mode={fri_mode}, ring_depth={ring_depth})");
            None
        }
        Some(dir) => match cache_key(fri_mode, ring_depth) {
            None => {
                eprintln!("specie-fold: durable cache SKIPPED — no pinned VK for ring_depth={ring_depth} (fri_mode={fri_mode}) — baking");
                None
            }
            Some(k) => {
                let dir = std::path::PathBuf::from(dir);
                #[cfg(feature = "test-seams")]
                let dir = if fri_mode == 1 && std::env::var("SPECIE_FOLD_SAMPLE_CACHE").as_deref() == Ok("1") {
                    dir.join("fixed-points").join(env!("SPECIE_FOLD_SAMPLE_CACHE_BUILD_ID"))
                } else { dir };
                Some(dir.join(cache_file_name(&k)))
            },
        },
    };
    let (gate_ser, gen_ser) = fold_serializers(dummy_candidates);

    let Some(path) = path else { return bake(); };
    prune_stale_production_cache(fri_mode, ring_depth);
    load_or_build_locked(&path, || {
        let (cyc, tgts) = load_cyc_tgts(&path, &gate_ser, &gen_ser)?;
        if fri_mode == PROD_FRI_MODE {
            if let Err(error) = anchor_or_reject(&cyc, ring_depth) {
                eprintln!("specie-fold: durable cache REJECTED (fail-closed anchor): {error:?} — rebaking");
                return None;
            }
        }
        eprintln!("specie-fold: durable cache HIT ({})", path.display());
        Some((cyc, tgts))
    }, || {
        let (cyc, tgts) = bake();
        if fri_mode == PROD_FRI_MODE {
            if let Err(error) = anchor_or_reject(&cyc, ring_depth) {
                panic!("specie-fold: freshly-baked fold fixed point failed the pinned-VK anchor \
                        (fri_mode={fri_mode}, ring_depth={ring_depth}): {error:?} — an inner sample or bake \
                        input drifted from the pinned conformance circuit");
            }
        }
        match store_cyc_tgts(&path, &cyc, &tgts, &gate_ser, &gen_ser) {
            Ok(()) => eprintln!("specie-fold: durable cache STORED ({})", path.display()),
            Err(error) => eprintln!("specie-fold: durable cache store failed (non-fatal): {error}"),
        }
        (cyc, tgts)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lock_test_path() -> std::path::PathBuf {
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        std::env::temp_dir().join(format!("specie-fixed-point-lock-{}-{}", std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::SeqCst)))
    }

    #[test]
    fn warm_hit_needs_no_lock_and_lock_failure_still_builds() {
        let dir = lock_test_path();
        std::fs::write(&dir, b"parent is a file").unwrap();
        let path = dir.join("key.foldbake");
        assert_eq!(load_or_build_locked(&path, || Some(7), || panic!("warm hit baked")), 7);
        assert_eq!(load_or_build_locked(&path, || None, || 9), 9);
        std::fs::remove_file(dir).unwrap();
    }

    #[test]
    fn bake_panic_releases_lock_for_the_next_consumer() {
        let dir = lock_test_path(); let path = dir.join("key.foldbake");
        let failed = std::panic::catch_unwind(|| load_or_build_locked(&path, || None::<u32>, || panic!("baker failed")));
        assert!(failed.is_err());
        let lock = std::fs::OpenOptions::new().read(true).write(true)
            .open(path.with_extension("foldbake.lock")).unwrap();
        // A test that forks in parallel can hold a copy of the lock until its child execs, so retry briefly.
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
        while let Err(e) = lock.try_lock() {
            assert!(std::time::Instant::now() < deadline, "panicked baker kept its lock: {e:?}");
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        drop(lock);
        assert_eq!(load_or_build_locked(&path, || None, || 11), 11);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn fixed_point_cache_lock_worker() {
        let Some(dir) = std::env::var_os("SPECIE_FIXED_POINT_LOCK_WORKER") else { return; };
        use std::io::Write;
        let dir = std::path::PathBuf::from(dir); let path = dir.join("key.foldbake");
        let mut probes = 0;
        let value = load_or_build_locked(&path, || {
            probes += 1;
            let value = std::fs::read_to_string(&path).ok();
            if probes == 1 {
                assert!(value.is_none(), "control: worker did not observe a cold miss");
                std::fs::write(dir.join(format!("ready-{}", std::process::id())), b"ready").unwrap();
                let deadline = std::time::Instant::now() + std::time::Duration::from_secs(15);
                while !dir.join("go").exists() {
                    assert!(std::time::Instant::now() < deadline, "parent did not release workers");
                    std::thread::sleep(std::time::Duration::from_millis(10));
                }
            }
            value
        }, || {
            let mut log = std::fs::OpenOptions::new().create(true).append(true).open(dir.join("bakes")).unwrap();
            writeln!(log, "{}", std::process::id()).unwrap();
            std::fs::write(&path, "verified artifact").unwrap();
            "verified artifact".to_owned()
        });
        assert_eq!(value, "verified artifact");
        assert_eq!(probes, 2, "a cold consumer must recheck under lock");
    }

    #[test]
    fn two_process_cold_misses_bake_once() {
        let dir = lock_test_path(); std::fs::create_dir_all(&dir).unwrap();
        let mut children: Vec<_> = (0..2).map(|_| std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "fold_cache::tests::fixed_point_cache_lock_worker", "--test-threads=1"])
            .env("SPECIE_FIXED_POINT_LOCK_WORKER", &dir).spawn().unwrap()).collect();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(15);
        while children.iter().any(|c| !dir.join(format!("ready-{}", c.id())).exists()) {
            if std::time::Instant::now() >= deadline {
                for child in &mut children { let _ = child.kill(); let _ = child.wait(); }
                panic!("workers did not both observe a cold miss");
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        std::fs::write(dir.join("go"), b"go").unwrap();
        for child in &mut children { assert!(child.wait().unwrap().success()); }
        let bakes = std::fs::read_to_string(dir.join("bakes")).unwrap();
        assert_eq!(bakes.lines().count(), 1, "two observed misses duplicated the bake");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn dummy_common_at_bounds_an_out_of_range_index() {
        use plonky2::plonk::circuit_builder::CircuitBuilder;
        use plonky2::plonk::circuit_data::CircuitConfig;
        let mut b = CircuitBuilder::<KoalaBear, D, NHO>::new(CircuitConfig::standard_recursion_config_kb());
        let t = b.add_virtual_public_input();
        b.assert_zero(t);
        let common = b.build::<C>().common;

        let ser0 = FoldGeneratorSerializer { dummy_candidates: vec![] };
        assert!(ser0.dummy_common_at(0, &common).is_some(), "idx==n selects the outer common");
        assert!(ser0.dummy_common_at(1, &common).is_none(), "idx>n ⇒ None (a corrupt index never indexes OOB)");
        assert!(ser0.dummy_common_at(u32::MAX as usize, &common).is_none(), "a garbage ~u32::MAX index ⇒ None");

        let ser2 = FoldGeneratorSerializer { dummy_candidates: vec![common.clone(), common.clone()] };
        assert!(ser2.dummy_common_at(0, &common).is_some());
        assert!(ser2.dummy_common_at(1, &common).is_some());
        assert!(ser2.dummy_common_at(2, &common).is_some(), "idx==n selects the outer common");
        assert!(ser2.dummy_common_at(3, &common).is_none(), "idx>n ⇒ None");
    }

    #[test]
    fn untrusted_stream_length_errs_never_aborts() {
        use plonky2::util::serialization::{Buffer, Read};
        let huge = [0xffu8; 8];
        assert!(Buffer::new(&huge).read_target_vec().is_err(), "huge target-vec length must Err, not abort");
        assert!(Buffer::new(&huge).read_usize_vec().is_err(), "huge usize-vec length must Err, not abort");
        assert!(Buffer::new(&huge).read_target_bool_vec().is_err(), "huge bool-vec length must Err, not abort");
        let dir = std::env::temp_dir().join(format!("specie_fold_corrupt_cache_gate.{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (gate_ser, gen_ser) = fold_serializers(Vec::new());
        for (name, bytes) in [
            ("truncated", vec![0u8; 4]),
            ("oversize_cyc_len", [0xffu8; 8].into_iter().chain([0u8; 8]).collect::<Vec<u8>>()),
            ("garbage_cyc", { let mut v = 16u64.to_le_bytes().to_vec(); v.extend([0xabu8; 64]); v }),
        ] {
            let p = dir.join(format!("{name}.foldbake"));
            std::fs::write(&p, &bytes).unwrap();
            assert!(load_cyc_tgts(&p, &gate_ser, &gen_ser).is_none(), "{name}: corrupt cache must load as None");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn class_block_count_cap_rejects_before_reserve() {
        use plonky2::util::serialization::Buffer;
        let at_cap = (MAX_CLASS_BLOCKS as u64).to_le_bytes();
        assert_eq!(
            read_bounded_count(&mut Buffer::new(&at_cap), MAX_CLASS_BLOCKS).unwrap(),
            MAX_CLASS_BLOCKS,
            "a count exactly at the cap is a valid length"
        );
        let over = (MAX_CLASS_BLOCKS as u64 + 1).to_le_bytes();
        assert!(
            read_bounded_count(&mut Buffer::new(&over), MAX_CLASS_BLOCKS).is_err(),
            "one past the cap must Err before reserving"
        );
        let huge = [0xffu8; 8];
        assert!(
            read_bounded_count(&mut Buffer::new(&huge), MAX_CLASS_BLOCKS).is_err(),
            "a garbage ~usize::MAX count must Err, never Vec::with_capacity(that)"
        );
    }

    #[test]
    fn pins_are_readable_and_distinct_per_network() {
        let m = pinned_vk_sha256_hex(MAINNET_RING_DEPTH).expect("mainnet pin");
        let r = pinned_vk_sha256_hex(REGTEST_RING_DEPTH).expect("regtest pin");
        assert_eq!(m.len(), 64, "sha256 hex is 64 chars");
        assert_eq!(r.len(), 64);
        assert!(m.chars().all(|c| c.is_ascii_hexdigit()));
        assert_ne!(m, r, "mainnet and regtest VKs differ (ring depth ⇒ different fold VK)");
        assert!(pinned_vk_sha256_hex(5).is_none());
    }

    #[test]
    fn pins_match_the_vk_bytes_they_claim_to_pin() {
        use sha2::{Digest, Sha256};
        const MAINNET_VK_BYTES: &[u8] = include_bytes!("../../../../conformance/mainnet/fold_vk.bin");
        const REGTEST_VK_BYTES: &[u8] = include_bytes!("../../../../conformance/regtest/fold_vk.bin");
        let hex = |b: &[u8]| Sha256::digest(b).iter().map(|x| format!("{x:02x}")).collect::<String>();
        assert_eq!(pinned_vk_sha256_hex(MAINNET_RING_DEPTH).unwrap(), hex(MAINNET_VK_BYTES),
                   "mainnet pin does not match conformance/mainnet/fold_vk.bin");
        assert_eq!(pinned_vk_sha256_hex(REGTEST_RING_DEPTH).unwrap(), hex(REGTEST_VK_BYTES),
                   "regtest pin does not match conformance/regtest/fold_vk.bin");
        assert_ne!(pinned_vk_sha256_hex(MAINNET_RING_DEPTH), pinned_vk_sha256_hex(REGTEST_RING_DEPTH),
                   "both networks pin the same digest — a swapped include path");
    }

    #[test]
    fn anchor_accepts_the_pin_and_is_case_insensitive() {
        let p = pinned_vk_sha256_hex(MAINNET_RING_DEPTH).unwrap();
        assert!(anchor_digests(p, p).is_ok());
        assert!(anchor_digests(&p.to_uppercase(), p).is_ok(), "hex compare is case-insensitive");
    }

    #[test]
    fn anchor_rejects_a_mismatch_fail_closed() {
        let p = pinned_vk_sha256_hex(MAINNET_RING_DEPTH).unwrap();
        let mut bad: Vec<char> = p.chars().collect();
        bad[0] = if bad[0] == '0' { '1' } else { '0' };
        let bad: String = bad.into_iter().collect();
        let e = anchor_digests(&bad, p).unwrap_err();
        assert!(matches!(e, CacheError::VkDigestMismatch { .. }), "a mismatched VK must fail closed");
    }

    #[test]
    fn cache_key_is_deterministic_and_separates_params() {
        let a = cache_key(0, MAINNET_RING_DEPTH).unwrap();
        assert_eq!(a, cache_key(0, MAINNET_RING_DEPTH).unwrap(), "deterministic");
        assert_ne!(a, cache_key(1, MAINNET_RING_DEPTH).unwrap(), "fri_mode separates the cache");
        assert_ne!(a, cache_key(0, REGTEST_RING_DEPTH).unwrap(), "ring_depth (⇒ different pin) separates the cache");
        assert_eq!(a.len(), 64);
        assert!(cache_key(0, 5).is_none());
    }

    #[test]
    fn cache_key_binds_to_the_pinned_digest() {
        let mainnet = cache_key(0, MAINNET_RING_DEPTH).unwrap();
        let regtest = cache_key(0, REGTEST_RING_DEPTH).unwrap();
        assert_ne!(mainnet, regtest, "different pinned VK ⇒ different cache key ⇒ a stale bake misses");
    }
}
