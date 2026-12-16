//! Per-chain ChainProofBackend trait and the regtest-only MockChainBackend.
//! A backend verifies every burn's source_proof_witness against (anchor, burn_contract),
//! proves the chain's translator circuit, and returns a 57-PI envelope-conformant ProvedBatch.
//! MockChainBackend wraps BatchBurnAttestAir, refuses Network::Main, and checks mock witnesses.
//! See BRIDGE-IN-RELAYER.md section 8.2.

use std::sync::OnceLock;

use sha2::{Digest, Sha256};
use specie_fold::pipeline::{make_batch_burn_bundle, wrap_real_batch_burn_cached};
use specie_fold::{wrap_vk_commit_field, ReleaseWitness};
use specie_prover::bridge_register::chain_id_12;
use specie_prover::bridge_verify::BatchBurnWitness;
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::{Consts24, Word12};
use specie_prover::tx_wire::word_to_bytes_12;

use crate::wire::derive_nf;

/// Target Specie network selected by --network (main, test, or regtest).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Network {
    Main,
    Test,
    Regtest,
}

impl Network {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "main" | "mainnet" => Ok(Self::Main),
            "test" | "testnet" => Ok(Self::Test),
            "regtest" => Ok(Self::Regtest),
            other => Err(format!("unknown network '{other}' (expected main, test, or regtest)")),
        }
    }

    pub fn as_rpc_str(self) -> &'static str {
        match self {
            Self::Main => "main",
            Self::Test => "test",
            Self::Regtest => "regtest",
        }
    }

    /// Maps onto the prover signing-domain network; Main is refused by the mock backend.
    pub fn signing_network(self) -> Option<specie_prover::signing_domain::Network> {
        match self {
            Self::Main => Some(specie_prover::signing_domain::Network::Mainnet),
            Self::Test => Some(specie_prover::signing_domain::Network::Testnet),
            Self::Regtest => Some(specie_prover::signing_domain::Network::Regtest),
        }
    }
}

/// Source-chain burn with an opaque chain-specific inclusion witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BurnRecord {
    pub chain_id: Word12,
    pub burn_id: Word12,
    pub gross: u64,
    pub dest_owner: Word12,
    pub source_proof_witness: Vec<u8>,
    /// Signing-domain pair this burn names, four 16-bit limbs, low first.
    pub domain: [u32; 4],
}

impl BurnRecord {
    pub fn derived_nf(&self) -> Word12 {
        derive_nf(&self.chain_id, &self.burn_id)
    }
}

/// Envelope-conformant 57-PI translator proof, vk bytes, and the five param_words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvedBatch {
    pub proof_bytes: Vec<u8>,
    pub vk_bytes: Vec<u8>,
    pub param_words: [Word12; 5],
}

/// prove_batch error: drop listed burns on InvalidBurnWitness; drop none on Transient.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BackendError {
    /// Permanently invalid source_proof_witness or chain_id; bad_nfs is a non-empty subset.
    InvalidBurnWitness {
        bad_nfs: Vec<Word12>,
        reason: String,
    },
    /// Transient prover or I/O failure; the caller must not drop any submitted burn.
    Transient(String),
}

/// Per-chain prover: verify burns, prove the translator, return an envelope-conformant batch.
pub trait ChainProofBackend {
    fn chain_id(&self) -> Word12;

    fn allows_mainnet(&self) -> bool {
        true
    }

    fn prove_batch(
        &self,
        anchor: &Word12,
        burn_contract: &Word12,
        reg_vk_commit: &Word12,
        burns: &[BurnRecord],
    ) -> Result<ProvedBatch, BackendError>;
}

/// Domain-separated mock inclusion witness over chain, anchor, contract, burn, gross, dest.
pub fn make_mock_source_witness(
    chain_id: &Word12,
    anchor: &Word12,
    burn_contract: &Word12,
    burn_id: &Word12,
    gross: u64,
    dest_owner: &Word12,
) -> Vec<u8> {
    let mut h = Sha256::new();
    h.update(b"SPECIE_MOCK_BURN_WITNESS_V1");
    h.update(word_to_bytes_12(chain_id));
    h.update(word_to_bytes_12(anchor));
    h.update(word_to_bytes_12(burn_contract));
    h.update(word_to_bytes_12(burn_id));
    h.update(gross.to_le_bytes());
    h.update(word_to_bytes_12(dest_owner));
    h.finalize().to_vec()
}

/// Cached BatchBurnAttestAir 57-PI wrapper VK commitment for the active FRI mode.
pub fn mock_translator_vk_commit() -> Word12 {
    static VK_COMMIT: OnceLock<Word12> = OnceLock::new();
    *VK_COMMIT.get_or_init(|| {
        let w = |s: u32| core::array::from_fn(|i| F::new(s.wrapping_add(i as u32)));
        let (sample_bundle, _) = make_batch_burn_bundle(
            w(0x01),
            w(0x02),
            w(0x03),
            &[BatchBurnWitness::new(1, w(0x04), w(0x05))],
        );
        let (sample_vd, _) = wrap_real_batch_burn_cached(&sample_bundle);
        wrap_vk_commit_field(&sample_vd)
    })
}

/// Regtest/test backend wrapping BatchBurnAttestAir; refuses mainnet and checks mock witnesses.
pub struct MockChainBackend {
    chain_id: Word12,
    param_words: [Word12; 5],
    vk_commit: Word12,
    domain: [u32; 4],
}

impl MockChainBackend {
    /// Build a mock backend; refuses mainnet and a RELEASE_VK_COMMIT that is not the mock translator.
    pub fn new(network: Network, param_words: [Word12; 5]) -> Result<Self, String> {
        if network == Network::Main {
            return Err("MockChainBackend refuses to initialize on mainnet".to_string());
        }
        let expected_vk = mock_translator_vk_commit();
        if param_words[3] != expected_vk {
            return Err("MockChainBackend: param_words[3] (RELEASE_VK_COMMIT) does not match mock translator VK".to_string());
        }
        let cid = chain_id_12(&Consts24::frozen(), &param_words);
        let domain = network
            .signing_network()
            .expect("MockChainBackend already refused mainnet")
            .domain_limbs(0);
        Ok(Self {
            chain_id: cid,
            param_words,
            vk_commit: expected_vk,
            domain,
        })
    }

    pub fn param_words(&self) -> &[Word12; 5] {
        &self.param_words
    }

    pub fn vk_commit(&self) -> Word12 {
        self.vk_commit
    }
}

impl ChainProofBackend for MockChainBackend {
    fn chain_id(&self) -> Word12 {
        self.chain_id
    }

    fn allows_mainnet(&self) -> bool {
        false
    }

    fn prove_batch(
        &self,
        anchor: &Word12,
        burn_contract: &Word12,
        reg_vk_commit: &Word12,
        burns: &[BurnRecord],
    ) -> Result<ProvedBatch, BackendError> {
        if burns.is_empty() || burns.len() > crate::wire::MAX_BRIDGE_PROOFS {
            return Err(BackendError::Transient(format!(
                "MockChainBackend: invalid batch size {}",
                burns.len()
            )));
        }
        if *reg_vk_commit != self.vk_commit {
            return Err(BackendError::Transient(
                "MockChainBackend: registered reg_vk_commit does not match mock translator VK".to_string(),
            ));
        }
        if *burn_contract != self.param_words[0] {
            return Err(BackendError::Transient(
                "MockChainBackend: registered burn_contract does not match param_words[0]".to_string(),
            ));
        }

        // Collect every bad nullifier before proving so one fabricated witness cannot stall valid burns.
        let mut bad_nfs = Vec::new();
        for b in burns {
            let nf = b.derived_nf();
            if b.chain_id != self.chain_id {
                bad_nfs.push(nf);
                continue;
            }
            let expected_wit = make_mock_source_witness(
                &self.chain_id,
                anchor,
                burn_contract,
                &b.burn_id,
                b.gross,
                &b.dest_owner,
            );
            if b.source_proof_witness != expected_wit {
                bad_nfs.push(nf);
            }
        }
        if !bad_nfs.is_empty() {
            return Err(BackendError::InvalidBurnWitness {
                bad_nfs,
                reason: "mock source_proof_witness verification failed against (chain_id, anchor, burn_contract)".to_string(),
            });
        }

        let items: Vec<BatchBurnWitness> = burns
            .iter()
            .map(|b| BatchBurnWitness {
                gross_amount: b.gross,
                dest_owner: b.dest_owner,
                burn_id: b.burn_id,
                domain: b.domain,
            })
            .collect();

        let (bundle, _pis) = make_batch_burn_bundle(self.chain_id, *anchor, *burn_contract, &items);
        let (bd, bp) = wrap_real_batch_burn_cached(&bundle);
        let wire_w = ReleaseWitness {
            burn_vo: bd.verifier_only.clone(),
            burn_proof: bp,
            param_words: self.param_words,
        }
        .to_batch_wire(burns.len() as u32)
        .ok_or_else(|| BackendError::Transient("failed to serialize Π_meta witness".to_string()))?;

        Ok(ProvedBatch {
            proof_bytes: wire_w.proof_bytes,
            vk_bytes: wire_w.vk_bytes,
            param_words: wire_w.param_words,
        })
    }
}
