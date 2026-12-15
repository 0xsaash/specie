//! Typed views over a verified component's public inputs, so a composition weld names a field
//! instead of indexing it.
//!
//! Public inputs arrive as a `Vec<Target>` read by `usize` offset, so a layout change in an AIR can
//! silently re-aim a numeric offset at a different field; the circuit still builds and fails later
//! at witness generation. Each accessor here reads through the AIR's own exported offset constant,
//! so the wire order, the in-circuit layout and these views share one source of truth.
//! Each `Word` also carries its semantic role as a type parameter, and `connect_word` welds only
//! Words of the same role. Types cannot detect a missing weld; the PI-weld gate covers that.
//! Weld detectors that match source text must be updated whenever a weld is respelled.

use plonky2::iop::target::Target;
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::proof::ProofWithPublicInputsTarget;
use p3_koala_bear::KoalaBear;
use specie_prover::poseidon2_w24::N2;

use crate::{D, NHO};

/// Semantic roles a Word can have; two Words may be welded only when their roles agree.
pub mod role {
    pub struct VkCommit;
    pub struct ChainId;
    pub struct Anchor;
    pub struct Contract;
    pub struct Nf;
    pub struct Dest;
    pub struct Amount;
    pub struct BurnId;
    pub struct RecoveryRule;
    pub struct Cfg;
    pub struct Coin;
    /// Role of a Pi_meta batch-statement Word fold (DOM_BURN_BATCH).
    pub struct BatchDigest;
}

/// A consensus Word as circuit targets, tagged with the role it plays.
#[derive(Clone, Copy)]
pub struct Word<R>([Target; N2], core::marker::PhantomData<R>);

impl<R> Word<R> {
    /// Tags limbs the caller vouches for, such as a gadget output, with this role.
    pub fn tagged(limbs: [Target; N2]) -> Self {
        Self(limbs, core::marker::PhantomData)
    }
    pub fn limbs(&self) -> [Target; N2] { self.0 }
}

/// Welds two Words of the same role limb by limb.
pub fn connect_word<R>(b: &mut CircuitBuilder<KoalaBear, D, NHO>, x: Word<R>, y: Word<R>) {
    for i in 0..N2 {
        b.connect(x.0[i], y.0[i]);
    }
}

/// Welds two Words of different roles; the caller states in words why the cross is valid.
pub fn connect_word_across_roles<A, B>(
    b: &mut CircuitBuilder<KoalaBear, D, NHO>,
    x: Word<A>,
    y: Word<B>,
    _why: &'static str,
) {
    for i in 0..N2 {
        b.connect(x.0[i], y.0[i]);
    }
}

fn word_at<R>(pis: &[Target], off: usize) -> Word<R> {
    Word(core::array::from_fn(|i| pis[off + i]), core::marker::PhantomData)
}

/// View of the chain_id_fold24 component: registration param Words and the chain id.
pub struct ChainIdFoldPIs<'a>(&'a [Target]);

impl<'a> ChainIdFoldPIs<'a> {
    pub fn of(p: &'a ProofWithPublicInputsTarget<D, NHO>) -> Self {
        use specie_prover::air::chain_id_fold24 as cf;
        assert_eq!(
            p.public_inputs.len(), cf::NUM_PIS + 8,
            "ChainIdFoldPIs over a {}-PI vector: that is not a chain_id_fold24 wrap ({} + 8 preprocessed)",
            p.public_inputs.len(), cf::NUM_PIS
        );
        Self(&p.public_inputs)
    }
    pub fn burn_contract(&self) -> Word<role::Contract> { word_at(self.0, specie_prover::air::chain_id_fold24::BURN_CONTRACT_OFF) }
    pub fn anchor_genesis(&self) -> Word<role::Anchor> { word_at(self.0, specie_prover::air::chain_id_fold24::ANCHOR_GENESIS_OFF) }
    pub fn recovery_rule(&self) -> Word<role::RecoveryRule> { word_at(self.0, specie_prover::air::chain_id_fold24::RECOVERY_RULE_OFF) }
    pub fn release_vk_commit(&self) -> Word<role::VkCommit> { word_at(self.0, specie_prover::air::chain_id_fold24::RELEASE_VK_COMMIT_OFF) }
    /// The config Word [envelope_version, staleness_window, 0^10]; staleness_window is free.
    pub fn cfg(&self) -> Word<role::Cfg> { word_at(self.0, specie_prover::air::chain_id_fold24::CFG_OFF) }
    pub fn chain_id(&self) -> Word<role::ChainId> { word_at(self.0, specie_prover::air::chain_id_fold24::CHAIN_ID_OFF) }
}

/// View of the bridge_release_coin24 component: the released coin and what it commits to.
pub struct ReleaseCoinPIs<'a>(&'a [Target]);

impl<'a> ReleaseCoinPIs<'a> {
    pub fn of(p: &'a ProofWithPublicInputsTarget<D, NHO>) -> Self {
        use specie_prover::air::bridge_release_coin24 as rc;
        assert_eq!(
            p.public_inputs.len(), rc::NUM_PIS + 8,
            "ReleaseCoinPIs over a {}-PI vector: that is not a bridge_release_coin24 wrap ({} + 8 preprocessed)",
            p.public_inputs.len(), rc::NUM_PIS
        );
        Self(&p.public_inputs)
    }
    /// The net amount entering the coin: gross minus the height-dependent release fee.
    pub fn net(&self) -> Word<role::Amount> { word_at(self.0, specie_prover::air::bridge_release_coin24::NET_OFF) }
    pub fn dest_owner(&self) -> Word<role::Dest> { word_at(self.0, specie_prover::air::bridge_release_coin24::DEST_OFF) }
    pub fn nf(&self) -> Word<role::Nf> { word_at(self.0, specie_prover::air::bridge_release_coin24::NF_OFF) }
    /// The domain-separated coin commitment (RC), the leaf that enters the state tree.
    pub fn coin(&self) -> Word<role::Coin> { word_at(self.0, specie_prover::air::bridge_release_coin24::COIN_OFF) }
}

/// View of the burn wrap's statement: the seven Words a foreign burn attests.
pub struct BurnPIsView<'a>(&'a [Target]);

impl<'a> BurnPIsView<'a> {
    pub fn of(pis: &'a [Target]) -> Self {
        use specie_prover::bridge_verify::NUM_PIS;
        assert_eq!(
            pis.len(), NUM_PIS + 8,
            "BurnPIsView over a {}-PI vector: that is not a burn wrap ({NUM_PIS} + 8 preprocessed)",
            pis.len()
        );
        Self(pis)
    }
    pub fn amount(&self) -> Word<role::Amount> { word_at(self.0, specie_prover::bridge_verify::PI_AMOUNT) }
    pub fn dest_owner(&self) -> Word<role::Dest> { word_at(self.0, specie_prover::bridge_verify::PI_DEST) }
    pub fn nf(&self) -> Word<role::Nf> { word_at(self.0, specie_prover::bridge_verify::PI_NF) }
    pub fn remote_chain_id(&self) -> Word<role::ChainId> { word_at(self.0, specie_prover::bridge_verify::PI_CHAIN) }
    pub fn anchored_head(&self) -> Word<role::Anchor> { word_at(self.0, specie_prover::bridge_verify::PI_ANCHOR) }
    pub fn burn_contract(&self) -> Word<role::Contract> { word_at(self.0, specie_prover::bridge_verify::PI_BURN) }
    pub fn burn_id(&self) -> Word<role::BurnId> { word_at(self.0, specie_prover::bridge_verify::PI_BURNID) }
}

/// View of the 57-PI batch release wrap: chain, anchor, contract, digest and count.
pub struct BatchBurnPIsView<'a>(&'a [Target]);

impl<'a> BatchBurnPIsView<'a> {
    pub fn of(pis: &'a [Target]) -> Self {
        use specie_prover::bridge_verify::BATCH_WRAP_NUM_PIS;
        assert_eq!(
            pis.len(),
            BATCH_WRAP_NUM_PIS,
            "BatchBurnPIsView over a {}-PI vector: expected {BATCH_WRAP_NUM_PIS} (49 statement + 8 D_release)",
            pis.len()
        );
        Self(pis)
    }
    pub fn chain_id(&self) -> Word<role::ChainId> { word_at(self.0, specie_prover::bridge_verify::BATCH_PI_CHAIN) }
    pub fn anchored_head(&self) -> Word<role::Anchor> { word_at(self.0, specie_prover::bridge_verify::BATCH_PI_ANCHOR) }
    pub fn burn_contract(&self) -> Word<role::Contract> { word_at(self.0, specie_prover::bridge_verify::BATCH_PI_BURN) }
    pub fn batch_digest(&self) -> Word<role::BatchDigest> { word_at(self.0, specie_prover::bridge_verify::BATCH_PI_DIGEST) }
    pub fn batch_count(&self) -> Target { self.0[specie_prover::bridge_verify::BATCH_PI_COUNT] }
}
