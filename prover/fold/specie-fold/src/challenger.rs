//! The in-circuit duplex challenger.
//! CircuitChallenger reproduces the native Poseidon2 duplex sponge inside a plonky2 circuit, so
//! the Fiat-Shamir transcript of an inner proof can be re-derived while verifying it recursively.
//! Observations buffer up to 8 elements per permutation; samples are drawn from the 16-element
//! state.

use std::collections::BTreeMap;
use std::time::Instant;

use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_challenger::{
    CanObserve, CanSample, CanSampleBits, DuplexChallenger, FieldChallenger, GrindingChallenger,
};
use p3_commit::{ExtensionMmcs, PolynomialSpace, TwoAdicMultiplicativeCoset};
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_field::{AbstractExtensionField, AbstractField, Field, TwoAdicField};
use p3_fri::{FriConfig, TwoAdicFriPcs};
use p3_koala_bear::KoalaBear;
use p3_matrix::dense::{RowMajorMatrix, RowMajorMatrixView};
use p3_matrix::stack::VerticalPair;
use p3_matrix::Matrix;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_symmetric::{CryptographicPermutation, PaddingFreeSponge, Permutation, TruncatedPermutation};
use p3_uni_stark::{
    get_log_quotient_degree, get_symbolic_constraints, prove, verify, Entry, StarkConfig,
    SymbolicExpression, VerifierConstraintFolder,
};

use plonky2::hash::hash_types::RichField;
use plonky2::hash::hashing::PlonkyPermutation;
use plonky2::hash::poseidon2_koalabear::{permute16, Poseidon2KoalaBearHash, Poseidon31Permutation};
use plonky2::iop::ext_target::ExtensionTarget;
use plonky2::iop::target::{BoolTarget, Target};
use plonky2::iop::witness::{PartialWitness, WitnessWrite};
use plonky2::plonk::circuit_builder::CircuitBuilder;
use plonky2::plonk::circuit_data::CircuitConfig;
use plonky2::plonk::config::{AlgebraicHasher, Poseidon2KoalaBearConfig};


use crate::*;


/// Duplex sponge over circuit targets that mirrors the native challenger.
pub struct CircuitChallenger {
    pub state: [Target; 16],
    pub input_buf: Vec<Target>,
    pub output_buf: Vec<Target>,
    pub swap_false: BoolTarget,
}
impl CircuitChallenger {
    pub fn new(builder: &mut CircuitBuilder<KoalaBear, D, NHO>) -> Self {
        let zero = builder.zero();
        Self {
            state: core::array::from_fn(|_| zero),
            input_buf: Vec::new(),
            output_buf: Vec::new(),
            swap_false: builder._false(),
        }
    }
    pub fn duplex(&mut self, builder: &mut CircuitBuilder<KoalaBear, D, NHO>) {
        for (i, val) in self.input_buf.drain(..).enumerate() {
            self.state[i] = val;
        }
        let perm_in = Poseidon31Permutation::<Target>::new(self.state.iter().copied());
        let perm_out =
            <Hgb as AlgebraicHasher<KoalaBear, NHO>>::permute_swapped(perm_in, self.swap_false, builder);
        let out = perm_out.as_ref();
        for i in 0..16 {
            self.state[i] = out[i];
        }
        self.output_buf.clear();
        self.output_buf.extend_from_slice(&self.state[..16]);
    }
    pub fn observe(&mut self, builder: &mut CircuitBuilder<KoalaBear, D, NHO>, v: Target) {
        self.output_buf.clear();
        self.input_buf.push(v);
        if self.input_buf.len() == 8 {
            self.duplex(builder);
        }
    }
    pub fn observe_slice(&mut self, builder: &mut CircuitBuilder<KoalaBear, D, NHO>, vs: &[Target]) {
        for &v in vs {
            self.observe(builder, v);
        }
    }
    pub fn sample_base(&mut self, builder: &mut CircuitBuilder<KoalaBear, D, NHO>) -> Target {
        if !self.input_buf.is_empty() || self.output_buf.is_empty() {
            self.duplex(builder);
        }
        self.output_buf.pop().expect("output buffer non-empty")
    }
    /// Samples one inner extension element as DS base elements; DS must equal the inner degree.
    pub fn sample_ext_base<const DS: usize>(
        &mut self,
        builder: &mut CircuitBuilder<KoalaBear, D, NHO>,
    ) -> [Target; DS] {
        core::array::from_fn(|_| self.sample_base(builder))
    }
}
