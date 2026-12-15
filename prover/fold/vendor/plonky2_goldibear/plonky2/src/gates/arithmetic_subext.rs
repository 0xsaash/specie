// SPECIE LOCAL MODIFICATION (PLONKY2-MODIFICATIONS.md #10). Subextension arithmetic gate.
//! A weighted multiply-add gate whose ARITHMETIC degree `DS` is independent of the
//! CIRCUIT's extension degree `D`.
//!
//! Why this exists. `ArithmeticExtensionGate<D>` takes its arithmetic degree from the
//! circuit's `D`, because the two were always the same thing. They are not the same thing
//! when a circuit verifies a proof built over a SMALLER extension: the inner proof's
//! arithmetic must be redone in the field it was constructed over, while the circuit's own
//! challenges live in the larger one. Doing the inner arithmetic in the larger field is
//! correct -- the smaller field embeds, when both share a binomial constant -- but it
//! quadruples the cost, because the operand count grows and the per-row packing halves.
//!
//! This gate keeps the inner arithmetic at its own degree: `4 * DS` wires per operation,
//! hence `num_routed_wires / (4 * DS)` operations per row, which at `DS = 4` and 64 routed
//! wires is 4 operations per row regardless of what `D` is.
//!
//! It is a close mirror of `arithmetic_extension.rs`, with `DS` wherever that file uses `D`
//! for the arithmetic and `D` retained for the circuit. `eval_unfiltered` and
//! `eval_unfiltered_circuit` must compute the same constraints; see the equivalence test in
//! `specie-fold/tests/subext_algebra.rs`, which proves the two multiplications agree and is
//! mutation-proved to detect a divergence. Nothing else catches it: a gate whose native and
//! in-circuit evaluations disagree compiles, proves and verifies.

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

/// `result = c0 * x * y + c1 * z`, over the degree-`DS` extension, inside a degree-`D`
/// circuit.
#[derive(Debug, Clone)]
pub struct ArithmeticSubextGate<const DS: usize> {
    pub num_ops: usize,
}

impl<const DS: usize> ArithmeticSubextGate<DS> {
    pub const fn new_from_config(config: &CircuitConfig) -> Self {
        Self {
            num_ops: Self::num_ops(config),
        }
    }

    /// Operations per row. `DS`, not the circuit's `D`: this is the whole point of the gate,
    /// and taking `D` here would silently restore the cost it exists to avoid.
    pub(crate) const fn num_ops(config: &CircuitConfig) -> usize {
        let wires_per_op = 4 * DS;
        config.num_routed_wires / wires_per_op
    }

    pub(crate) const fn wires_ith_multiplicand_0(i: usize) -> Range<usize> {
        4 * DS * i..4 * DS * i + DS
    }
    pub(crate) const fn wires_ith_multiplicand_1(i: usize) -> Range<usize> {
        4 * DS * i + DS..4 * DS * i + 2 * DS
    }
    pub(crate) const fn wires_ith_addend(i: usize) -> Range<usize> {
        4 * DS * i + 2 * DS..4 * DS * i + 3 * DS
    }
    pub(crate) const fn wires_ith_output(i: usize) -> Range<usize> {
        4 * DS * i + 3 * DS..4 * DS * i + 4 * DS
    }
}

impl<
        F: RichField + HasExtension<D> + BinomiallyExtendable<DS>,
        const D: usize,
        const DS: usize,
        const NUM_HASH_OUT_ELTS: usize,
    > Gate<F, D, NUM_HASH_OUT_ELTS> for ArithmeticSubextGate<DS>
{
    /// `DS` is part of the identity, not decoration. Two of these gates at different
    /// arithmetic degrees are different gates, and a shared id would collide in the gate
    /// serializer and in the selector index. `BaseSumGate` names its `B` for the same reason.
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
        let const_1 = vars.local_constants[1];

        let mut constraints = Vec::with_capacity(self.num_ops * DS);
        for i in 0..self.num_ops {
            let multiplicand_0: SubextAlgebra<F, D, DS> =
                vars.get_local_subext_algebra(Self::wires_ith_multiplicand_0(i));
            let multiplicand_1: SubextAlgebra<F, D, DS> =
                vars.get_local_subext_algebra(Self::wires_ith_multiplicand_1(i));
            let addend: SubextAlgebra<F, D, DS> =
                vars.get_local_subext_algebra(Self::wires_ith_addend(i));
            let output: SubextAlgebra<F, D, DS> =
                vars.get_local_subext_algebra(Self::wires_ith_output(i));
            // `local_constants` here are already extension elements (evaluated at zeta), so
            // they are used directly -- no `from_base`. The base-field path is the DEFAULT
            // `eval_unfiltered_base_one`, which lifts for us.
            let computed_output =
                (multiplicand_0 * multiplicand_1).scalar_mul(const_0) + addend.scalar_mul(const_1);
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
        let const_1 = vars.local_constants[1];

        let mut constraints = Vec::with_capacity(self.num_ops * DS);
        for i in 0..self.num_ops {
            let multiplicand_0 =
                vars.get_local_subext_algebra::<DS>(Self::wires_ith_multiplicand_0(i));
            let multiplicand_1 =
                vars.get_local_subext_algebra::<DS>(Self::wires_ith_multiplicand_1(i));
            let addend = vars.get_local_subext_algebra::<DS>(Self::wires_ith_addend(i));
            let output = vars.get_local_subext_algebra::<DS>(Self::wires_ith_output(i));
            let computed_output = {
                let mul = builder.mul_subext_algebra::<DS>(multiplicand_0, multiplicand_1);
                let scaled_mul = builder.scalar_mul_subext_algebra::<DS>(const_0, mul);
                builder.scalar_mul_add_subext_algebra::<DS>(const_1, addend, scaled_mul)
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
                    ArithmeticSubextGenerator::<F, D, DS> {
                        row,
                        const_0: local_constants[0],
                        const_1: local_constants[1],
                        i,
                        _phantom: core::marker::PhantomData,
                    }
                    .adapter(),
                )
            })
            .collect()
    }

    fn num_wires(&self) -> usize {
        self.num_ops * 4 * DS
    }

    fn num_constants(&self) -> usize {
        2
    }

    /// `c0 * x * y + c1 * z` is degree 3 in the wires and constants, exactly as for
    /// `ArithmeticExtensionGate`. The extension degree does not enter: the constraint is a
    /// polynomial identity per coefficient, and each has the same shape.
    fn degree(&self) -> usize {
        3
    }

    fn num_constraints(&self) -> usize {
        self.num_ops * DS
    }
}

#[derive(Clone, Debug, Default)]
pub struct ArithmeticSubextGenerator<F, const D: usize, const DS: usize> {
    row: usize,
    const_0: F,
    const_1: F,
    i: usize,
    _phantom: core::marker::PhantomData<F>,
}

impl<
        F: RichField + HasExtension<D> + BinomiallyExtendable<DS>,
        const D: usize,
        const DS: usize,
        const NUM_HASH_OUT_ELTS: usize,
    > SimpleGenerator<F, D, NUM_HASH_OUT_ELTS> for ArithmeticSubextGenerator<F, D, DS>
{
    fn id(&self) -> String {
        format!("ArithmeticSubextGenerator + DS: {DS}")
    }

    fn dependencies(&self) -> Vec<Target> {
        ArithmeticSubextGate::<DS>::wires_ith_multiplicand_0(self.i)
            .chain(ArithmeticSubextGate::<DS>::wires_ith_multiplicand_1(
                self.i,
            ))
            .chain(ArithmeticSubextGate::<DS>::wires_ith_addend(self.i))
            .map(|i| Target::wire(self.row, i))
            .collect()
    }

    fn run_once(&self, witness: &PartitionWitness<F>, out_buffer: &mut GeneratedValues<F>) {
        // The witness holds base-field values; the arithmetic is degree-`DS` over them, so it
        // is done with `SubextAlgebra` whose coefficients are the base values lifted. This is
        // the SAME expression as `eval_unfiltered` and must stay so.
        let lift = |v: F| <F::Extension as AbstractExtensionField<F>>::from_base(v);
        let read = |range: Range<usize>| -> SubextAlgebra<F, D, DS> {
            let coeffs: Vec<F::Extension> = range
                .map(|w| lift(witness.get_target(Target::wire(self.row, w))))
                .collect();
            SubextAlgebra::from_coeffs(coeffs.try_into().unwrap())
        };

        let multiplicand_0 = read(ArithmeticSubextGate::<DS>::wires_ith_multiplicand_0(self.i));
        let multiplicand_1 = read(ArithmeticSubextGate::<DS>::wires_ith_multiplicand_1(self.i));
        let addend = read(ArithmeticSubextGate::<DS>::wires_ith_addend(self.i));

        let computed_output = (multiplicand_0 * multiplicand_1).scalar_mul(lift(self.const_0))
            + addend.scalar_mul(lift(self.const_1));

        // Each coefficient is a lifted base element, so taking its base part is exact.
        let out_range = ArithmeticSubextGate::<DS>::wires_ith_output(self.i);
        for (k, w) in out_range.enumerate() {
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
        dst.write_field(self.const_1)?;
        dst.write_usize(self.i)
    }

    fn deserialize(
        src: &mut Buffer,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<Self> {
        let row = src.read_usize()?;
        let const_0 = src.read_field()?;
        let const_1 = src.read_field()?;
        let i = src.read_usize()?;
        Ok(Self {
            row,
            const_0,
            const_1,
            i,
            _phantom: core::marker::PhantomData,
        })
    }
}
