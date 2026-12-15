// SPECIE LOCAL MODIFICATION (PLONKY2-MODIFICATIONS.md #10). Subextension multiplication gate.
//! `result = c0 * x * y` over the degree-`DS` extension, inside a degree-`D` circuit.
//!
//! The addend-free companion to `ArithmeticSubextGate`. It exists for the same reason
//! `MulExtensionGate` exists beside `ArithmeticExtensionGate`: a multiplication with no
//! addend needs only `3 * DS` wires instead of `4 * DS`, so it packs
//! `num_routed_wires / (3 * DS)` operations per row rather than `/(4 * DS)` -- 5 instead of
//! 4 at `DS = 4` with 64 routed wires. Without it every multiply would burn a full
//! arithmetic slot and waste the addend wires.
//!
//! See `arithmetic_subext.rs` for why the arithmetic degree is separated from the circuit's
//! at all. As there, `eval_unfiltered` and `eval_unfiltered_circuit` must compute the same
//! constraints, and the coherence test in `specie-fold/tests/` is what stands behind that.

#[cfg(not(feature = "std"))]
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::ops::Range;

use p3_field::extension::BinomiallyExtendable;
use p3_field::AbstractExtensionField;
use plonky2_field::extension_algebra::SubextAlgebra;
use plonky2_field::types::HasExtension;

use crate::gates::gate::Gate;
use crate::hash::hash_types::RichField;
use crate::iop::ext_target::ExtensionTarget;
use crate::iop::generator::{GeneratedValues, SimpleGenerator, WitnessGeneratorRef};
use crate::iop::target::Target;
use crate::iop::witness::{PartitionWitness, Witness, WitnessWrite};
use crate::plonk::circuit_builder::CircuitBuilder;
use crate::plonk::circuit_data::{CircuitConfig, CommonCircuitData};
use crate::plonk::vars::{EvaluationTargets, EvaluationVars};
use crate::util::serialization::{Buffer, IoResult, Read, Write};

#[derive(Debug, Clone)]
pub struct MulSubextGate<const DS: usize> {
    pub num_ops: usize,
}

impl<const DS: usize> MulSubextGate<DS> {
    pub const fn new_from_config(config: &CircuitConfig) -> Self {
        Self {
            num_ops: Self::num_ops(config),
        }
    }

    /// `DS`, not the circuit's `D`. Three operand groups, so `3 * DS` wires per operation.
    pub(crate) const fn num_ops(config: &CircuitConfig) -> usize {
        let wires_per_op = 3 * DS;
        config.num_routed_wires / wires_per_op
    }

    pub(crate) const fn wires_ith_multiplicand_0(i: usize) -> Range<usize> {
        3 * DS * i..3 * DS * i + DS
    }
    pub(crate) const fn wires_ith_multiplicand_1(i: usize) -> Range<usize> {
        3 * DS * i + DS..3 * DS * i + 2 * DS
    }
    pub(crate) const fn wires_ith_output(i: usize) -> Range<usize> {
        3 * DS * i + 2 * DS..3 * DS * i + 3 * DS
    }
}

impl<
        F: RichField + HasExtension<D> + BinomiallyExtendable<DS>,
        const D: usize,
        const DS: usize,
        const NUM_HASH_OUT_ELTS: usize,
    > Gate<F, D, NUM_HASH_OUT_ELTS> for MulSubextGate<DS>
{
    /// `DS` is part of the identity: two of these at different arithmetic degrees are
    /// different gates, and a shared id collides in the gate serializer and selector index.
    fn id(&self) -> String {
        format!("{self:?} + DS: {DS}")
    }

    fn serialize(
        &self,
        dst: &mut Vec<u8>,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<()> {
        dst.write_usize(self.num_ops)
    }

    fn deserialize(
        src: &mut Buffer,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<Self> {
        let num_ops = src.read_usize()?;
        Ok(Self { num_ops })
    }

    fn eval_unfiltered(&self, vars: EvaluationVars<F, D, NUM_HASH_OUT_ELTS>) -> Vec<F::Extension> {
        let const_0 = vars.local_constants[0];

        let mut constraints = Vec::with_capacity(self.num_ops * DS);
        for i in 0..self.num_ops {
            let multiplicand_0: SubextAlgebra<F, D, DS> =
                vars.get_local_subext_algebra(Self::wires_ith_multiplicand_0(i));
            let multiplicand_1: SubextAlgebra<F, D, DS> =
                vars.get_local_subext_algebra(Self::wires_ith_multiplicand_1(i));
            let output: SubextAlgebra<F, D, DS> =
                vars.get_local_subext_algebra(Self::wires_ith_output(i));
            // constants here are already extension elements; the base path is the default
            // `eval_unfiltered_base_one`, which lifts for us
            let computed_output = (multiplicand_0 * multiplicand_1).scalar_mul(const_0);

            constraints.extend((output - computed_output).to_coeffs());
        }

        constraints
    }

    fn eval_unfiltered_circuit(
        &self,
        builder: &mut CircuitBuilder<F, D, NUM_HASH_OUT_ELTS>,
        vars: EvaluationTargets<D, NUM_HASH_OUT_ELTS>,
    ) -> Vec<ExtensionTarget<D>> {
        let const_0 = vars.local_constants[0];

        let mut constraints = Vec::with_capacity(self.num_ops * DS);
        for i in 0..self.num_ops {
            let multiplicand_0 =
                vars.get_local_subext_algebra::<DS>(Self::wires_ith_multiplicand_0(i));
            let multiplicand_1 =
                vars.get_local_subext_algebra::<DS>(Self::wires_ith_multiplicand_1(i));
            let output = vars.get_local_subext_algebra::<DS>(Self::wires_ith_output(i));
            let computed_output = {
                let mul = builder.mul_subext_algebra::<DS>(multiplicand_0, multiplicand_1);
                builder.scalar_mul_subext_algebra::<DS>(const_0, mul)
            };

            let diff = builder.sub_subext_algebra::<DS>(output, computed_output);
            constraints.extend(diff.to_ext_target_array());
        }

        constraints
    }

    fn generators(
        &self,
        row: usize,
        local_constants: &[F],
    ) -> Vec<WitnessGeneratorRef<F, D, NUM_HASH_OUT_ELTS>> {
        (0..self.num_ops)
            .map(|i| {
                WitnessGeneratorRef::new(
                    MulSubextGenerator::<F, D, DS> {
                        row,
                        const_0: local_constants[0],
                        i,
                        _phantom: core::marker::PhantomData,
                    }
                    .adapter(),
                )
            })
            .collect()
    }

    fn num_wires(&self) -> usize {
        self.num_ops * 3 * DS
    }

    fn num_constants(&self) -> usize {
        1
    }

    fn degree(&self) -> usize {
        3
    }

    fn num_constraints(&self) -> usize {
        self.num_ops * DS
    }
}

#[derive(Clone, Debug, Default)]
pub struct MulSubextGenerator<F, const D: usize, const DS: usize> {
    row: usize,
    const_0: F,
    i: usize,
    _phantom: core::marker::PhantomData<F>,
}

impl<
        F: RichField + HasExtension<D> + BinomiallyExtendable<DS>,
        const D: usize,
        const DS: usize,
        const NUM_HASH_OUT_ELTS: usize,
    > SimpleGenerator<F, D, NUM_HASH_OUT_ELTS> for MulSubextGenerator<F, D, DS>
{
    fn id(&self) -> String {
        format!("MulSubextGenerator + DS: {DS}")
    }

    fn dependencies(&self) -> Vec<Target> {
        MulSubextGate::<DS>::wires_ith_multiplicand_0(self.i)
            .chain(MulSubextGate::<DS>::wires_ith_multiplicand_1(self.i))
            .map(|i| Target::wire(self.row, i))
            .collect()
    }

    fn run_once(&self, witness: &PartitionWitness<F>, out_buffer: &mut GeneratedValues<F>) {
        // The SAME expression as `eval_unfiltered`, and it must stay so.
        let lift = |v: F| <F::Extension as AbstractExtensionField<F>>::from_base(v);
        let read = |range: Range<usize>| -> SubextAlgebra<F, D, DS> {
            let coeffs: Vec<F::Extension> = range
                .map(|w| lift(witness.get_target(Target::wire(self.row, w))))
                .collect();
            SubextAlgebra::from_coeffs(coeffs.try_into().unwrap())
        };

        let multiplicand_0 = read(MulSubextGate::<DS>::wires_ith_multiplicand_0(self.i));
        let multiplicand_1 = read(MulSubextGate::<DS>::wires_ith_multiplicand_1(self.i));
        let computed_output = (multiplicand_0 * multiplicand_1).scalar_mul(lift(self.const_0));

        for (k, w) in MulSubextGate::<DS>::wires_ith_output(self.i).enumerate() {
            let coeff = computed_output.to_coeffs()[k];
            let base = <F::Extension as AbstractExtensionField<F>>::as_base_slice(&coeff)[0];
            out_buffer.set_target(Target::wire(self.row, w), base);
        }
    }

    fn serialize(
        &self,
        dst: &mut Vec<u8>,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<()> {
        dst.write_usize(self.row)?;
        dst.write_field(self.const_0)?;
        dst.write_usize(self.i)
    }

    fn deserialize(
        src: &mut Buffer,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<Self> {
        let row = src.read_usize()?;
        let const_0 = src.read_field()?;
        let i = src.read_usize()?;
        Ok(Self {
            row,
            const_0,
            i,
            _phantom: core::marker::PhantomData,
        })
    }
}
