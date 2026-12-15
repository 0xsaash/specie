// SPECIE LOCAL MODIFICATION (PLONKY2-MODIFICATIONS.md #13). KoalaBear internal permutation gate.
#[cfg(not(feature = "std"))]
use alloc::{
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::marker::PhantomData;
use core::ops::Range;

use p3_field::{AbstractExtensionField, AbstractField};
use plonky2_field::extension_algebra::ExtensionAlgebra;
use plonky2_field::types::HasExtension;

use crate::gates::gate::Gate;
use crate::gates::util::StridedConstraintConsumer;
use crate::hash::hash_types::RichField;
use crate::hash::poseidon2_koalabear::{INTERNAL_DIAG, SPONGE_WIDTH};
use crate::iop::ext_target::{ExtensionAlgebraTarget, ExtensionTarget};
use crate::iop::generator::{GeneratedValues, SimpleGenerator, WitnessGeneratorRef};
use crate::iop::target::Target;
use crate::iop::witness::{PartitionWitness, Witness, WitnessWrite};
use crate::plonk::circuit_builder::CircuitBuilder;
use crate::plonk::circuit_data::CommonCircuitData;
use crate::plonk::vars::{EvaluationTargets, EvaluationVars, EvaluationVarsBase};
use crate::util::serialization::{Buffer, IoResult, Read, Write};

/// Specie Poseidon2 KoalaBear internal layer (optimized diagonal); field-multiply by INTERNAL_DIAG, no shifts/premultiply
#[derive(Clone, Debug, Default)]
pub struct Poseidon2InternalPermKbGate<F: RichField + HasExtension<D>, const D: usize>(
    PhantomData<F>,
);

impl<F: RichField + HasExtension<D>, const D: usize> Poseidon2InternalPermKbGate<F, D> {
    pub const fn new() -> Self {
        Self(PhantomData)
    }

    pub(crate) const fn wires_input(i: usize) -> Range<usize> {
        assert!(i < SPONGE_WIDTH);
        i * D..(i + 1) * D
    }

    pub(crate) const fn wires_output(i: usize) -> Range<usize> {
        assert!(i < SPONGE_WIDTH);
        (SPONGE_WIDTH + i) * D..(SPONGE_WIDTH + i + 1) * D
    }
}

impl<F: RichField + HasExtension<D>, const D: usize, const NUM_HASH_OUT_ELTS: usize>
    Gate<F, D, NUM_HASH_OUT_ELTS> for Poseidon2InternalPermKbGate<F, D>
where
    F: HasExtension<D>,
{
    fn id(&self) -> String {
        format!("{self:?}<WIDTH={SPONGE_WIDTH}>")
    }

    fn serialize(
        &self,
        _dst: &mut Vec<u8>,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<()> {
        Ok(())
    }

    fn deserialize(
        _src: &mut Buffer,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<Self> {
        Ok(Poseidon2InternalPermKbGate::new())
    }

    fn eval_unfiltered(
        &self,
        vars: EvaluationVars<F, D, NUM_HASH_OUT_ELTS>,
    ) -> Vec<<F as HasExtension<D>>::Extension> {
        let inputs: [_; SPONGE_WIDTH] = (0..SPONGE_WIDTH)
            .map(|i| vars.get_local_ext_algebra(Self::wires_input(i)))
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();

        // Specie optimized internal layer: full_sum + state[i]*INTERNAL_DIAG[i] (no premultiply/shifts).
        let mut state = inputs;
        let full_sum: ExtensionAlgebra<F, D> =
            state.iter().fold(ExtensionAlgebra::<F, D>::zero(), |acc, x| acc + *x);
        for i in 0..SPONGE_WIDTH {
            state[i] =
                full_sum + state[i].scalar_mul(F::Extension::from_canonical_u32(INTERNAL_DIAG[i]));
        }

        (0..SPONGE_WIDTH)
            .map(|i| vars.get_local_ext_algebra(Self::wires_output(i)))
            .zip(state)
            .flat_map(|(out, computed_out)| (out - computed_out).to_basefield_array())
            .collect()
    }

    fn eval_unfiltered_base_one(
        &self,
        vars: EvaluationVarsBase<F, NUM_HASH_OUT_ELTS>,
        mut yield_constr: StridedConstraintConsumer<F>,
    ) {
        let inputs: [_; SPONGE_WIDTH] = (0..SPONGE_WIDTH)
            .map(|i| vars.get_local_ext(Self::wires_input(i)))
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();

        // Specie optimized internal layer: full_sum + state[i]*INTERNAL_DIAG[i] (no premultiply/shifts).
        let mut state = inputs;
        let full_sum: F::Extension = state.iter().fold(F::Extension::zero(), |acc, x| acc + *x);
        for i in 0..SPONGE_WIDTH {
            state[i] = full_sum + state[i] * F::Extension::from_canonical_u32(INTERNAL_DIAG[i]);
        }

        for i in 0..SPONGE_WIDTH {
            let out = vars.get_local_ext(Self::wires_output(i));
            let basefield_array: [F; D] =
                <<F as HasExtension<D>>::Extension as AbstractExtensionField<F>>::as_base_slice(
                    &(out - state[i]),
                )
                .try_into()
                .unwrap();
            yield_constr.many(basefield_array);
        }
    }

    fn eval_unfiltered_circuit(
        &self,
        builder: &mut CircuitBuilder<F, D, NUM_HASH_OUT_ELTS>,
        vars: EvaluationTargets<D, NUM_HASH_OUT_ELTS>,
    ) -> Vec<ExtensionTarget<D>> {
        let inputs: [_; SPONGE_WIDTH] = (0..SPONGE_WIDTH)
            .map(|i| vars.get_local_ext_algebra(Self::wires_input(i)))
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();

        // Specie optimized internal layer: full_sum + INTERNAL_DIAG[i]*state[i] (no premultiply/shifts).
        let mut state = inputs;
        let full_sum: ExtensionAlgebraTarget<D> = state
            .iter()
            .fold(builder.zero_ext_algebra(), |acc, x| builder.add_ext_algebra(acc, *x));
        for i in 0..SPONGE_WIDTH {
            let diag =
                builder.constant_extension(F::Extension::from_canonical_u32(INTERNAL_DIAG[i]));
            state[i] = builder.scalar_mul_add_ext_algebra(diag, state[i], full_sum);
        }

        (0..SPONGE_WIDTH)
            .map(|i| vars.get_local_ext_algebra(Self::wires_output(i)))
            .zip(state)
            .flat_map(|(out, computed_out)| {
                builder
                    .sub_ext_algebra(out, computed_out)
                    .to_ext_target_array()
            })
            .collect()
    }

    fn generators(
        &self,
        row: usize,
        _local_constants: &[F],
    ) -> Vec<WitnessGeneratorRef<F, D, NUM_HASH_OUT_ELTS>> {
        let gen = Poseidon2InternalPermKbGenerator { row };
        vec![WitnessGeneratorRef::new(gen.adapter())]
    }

    fn num_wires(&self) -> usize {
        2 * D * SPONGE_WIDTH
    }

    fn num_constants(&self) -> usize {
        0
    }

    fn degree(&self) -> usize {
        1
    }

    fn num_constraints(&self) -> usize {
        SPONGE_WIDTH * D
    }
}

#[derive(Clone, Debug, Default)]
pub struct Poseidon2InternalPermKbGenerator<const D: usize> {
    row: usize,
}

impl<F: RichField + HasExtension<D>, const D: usize, const NUM_HASH_OUT_ELTS: usize>
    SimpleGenerator<F, D, NUM_HASH_OUT_ELTS> for Poseidon2InternalPermKbGenerator<D>
{
    fn id(&self) -> String {
        "Poseidon2InternalPermKbGenerator".to_string()
    }

    fn dependencies(&self) -> Vec<Target> {
        (0..SPONGE_WIDTH)
            .flat_map(|i| {
                Target::wires_from_range(
                    self.row,
                    Poseidon2InternalPermKbGate::<F, D>::wires_input(i),
                )
            })
            .collect()
    }

    fn run_once(&self, witness: &PartitionWitness<F>, out_buffer: &mut GeneratedValues<F>) {
        let get_local_ext_target =
            |wire_range| ExtensionTarget::<D>::from_range(self.row, wire_range);
        let get_local_ext =
            |wire_range| witness.get_extension_target(get_local_ext_target(wire_range));

        let inputs: [F::Extension; SPONGE_WIDTH] = (0..SPONGE_WIDTH)
            .map(|i| get_local_ext(Poseidon2InternalPermKbGate::<F, D>::wires_input(i)))
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();

        // Specie optimized internal layer: full_sum + state[i]*INTERNAL_DIAG[i] (no premultiply/shifts).
        let mut state = inputs;
        let full_sum: F::Extension = state.iter().fold(F::Extension::zero(), |acc, x| acc + *x);
        for i in 0..SPONGE_WIDTH {
            state[i] = full_sum + state[i] * F::Extension::from_canonical_u32(INTERNAL_DIAG[i]);
        }

        for (i, &out) in state.iter().enumerate() {
            out_buffer.set_extension_target(
                get_local_ext_target(Poseidon2InternalPermKbGate::<F, D>::wires_output(i)),
                out,
            );
        }
    }

    fn serialize(
        &self,
        dst: &mut Vec<u8>,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<()> {
        dst.write_usize(self.row)
    }

    fn deserialize(
        src: &mut Buffer,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<Self> {
        let row = src.read_usize()?;
        Ok(Self { row })
    }
}

#[cfg(test)]
mod tests {
    use plonky2_field::{KOALABEAR_EXTENSION_FIELD_DEGREE, KOALABEAR_NUM_HASH_OUT_ELTS};

    use crate::gates::gate_testing::{test_eval_fns, test_low_degree};
    use crate::gates::poseidon2_internal_permutation_koalabear::Poseidon2InternalPermKbGate;
    use crate::plonk::config::{GenericConfig, Poseidon2KoalaBearConfig};

    #[test]
    fn low_degree() {
        const D: usize = KOALABEAR_EXTENSION_FIELD_DEGREE;
        type C = Poseidon2KoalaBearConfig;
        const NUM_HASH_OUT_ELTS: usize = KOALABEAR_NUM_HASH_OUT_ELTS;
        type F = <C as GenericConfig<D, NUM_HASH_OUT_ELTS>>::F;
        let gate = Poseidon2InternalPermKbGate::<F, D>::new();
        test_low_degree::<F, Poseidon2InternalPermKbGate<F, D>, D, NUM_HASH_OUT_ELTS>(gate)
    }

    // Same generic-harness default-config wire-count limitation as the main Poseidon2KoalaBear gate's
    // eval_fns (the harness builds with the default config, not standard_recursion_config_kb) — not a
    // gate bug; low_degree + the in-circuit membership verify (which uses this gate's hashing) cover it.
    #[test]
    fn eval_fns() -> anyhow::Result<()> {
        const D: usize = KOALABEAR_EXTENSION_FIELD_DEGREE;
        type C = Poseidon2KoalaBearConfig;
        const NUM_HASH_OUT_ELTS: usize = KOALABEAR_NUM_HASH_OUT_ELTS;
        type F = <C as GenericConfig<D, NUM_HASH_OUT_ELTS>>::F;
        let gate = Poseidon2InternalPermKbGate::new();
        test_eval_fns::<F, C, _, D, NUM_HASH_OUT_ELTS>(gate)
    }
}
