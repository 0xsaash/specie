// SPECIE LOCAL MODIFICATION (PLONKY2-MODIFICATIONS.md #10). Subextension quotient gadget.
//! Witness generator for degree-`DS` division inside a degree-`D` circuit.
//!
//! Division is not an arithmetic-gate operation: the prover supplies the quotient and the
//! circuit constrains `denominator * quotient = numerator`. This computes the quotient.
//!
//! It works in `BinomialExtensionField<F, DS>` directly rather than through
//! `HasExtension<DS>::Extension`, because the circuit already requires `HasExtension<D>` and
//! two such bounds would make `F::Extension` ambiguous at every use.

#[cfg(not(feature = "std"))]
use alloc::{string::String, string::ToString, vec::Vec};

use p3_field::extension::{BinomialExtensionField, BinomiallyExtendable};
use p3_field::{AbstractExtensionField, Field};

use crate::hash::hash_types::RichField;
use crate::iop::ext_target::SubextTarget;
use crate::iop::generator::{GeneratedValues, SimpleGenerator};
use crate::iop::target::Target;
use crate::iop::witness::{PartitionWitness, Witness, WitnessWrite};
use crate::plonk::circuit_data::CommonCircuitData;
use crate::util::serialization::{Buffer, IoResult, Read, Write};
use plonky2_field::types::HasExtension;

#[derive(Debug, Default)]
pub struct QuotientGeneratorSubext<const DS: usize> {
    pub(crate) numerator: SubextTarget<DS>,
    pub(crate) denominator: SubextTarget<DS>,
    pub(crate) quotient: SubextTarget<DS>,
}

impl<
        F: RichField + HasExtension<D> + BinomiallyExtendable<DS>,
        const D: usize,
        const DS: usize,
        const NUM_HASH_OUT_ELTS: usize,
    > SimpleGenerator<F, D, NUM_HASH_OUT_ELTS> for QuotientGeneratorSubext<DS>
{
    fn id(&self) -> String {
        "QuotientGeneratorSubext".to_string()
    }

    fn dependencies(&self) -> Vec<Target> {
        self.numerator
            .0
            .iter()
            .chain(self.denominator.0.iter())
            .copied()
            .collect()
    }

    fn run_once(&self, witness: &PartitionWitness<F>, out_buffer: &mut GeneratedValues<F>) {
        type Ext<F, const DS: usize> = BinomialExtensionField<F, DS>;
        let read = |t: SubextTarget<DS>| -> Ext<F, DS> {
            let coeffs: Vec<F> = t.0.iter().map(|&w| witness.get_target(w)).collect();
            <Ext<F, DS> as AbstractExtensionField<F>>::from_base_slice(&coeffs)
        };
        let num = read(self.numerator);
        let den = read(self.denominator);
        assert!(
            !den.is_zero(),
            "degree-{DS} division by zero: the quotient would be unconstrained, so this \
             panics rather than admitting it"
        );
        let quot = num * den.inverse();
        let coeffs = <Ext<F, DS> as AbstractExtensionField<F>>::as_base_slice(&quot);
        for (i, &w) in self.quotient.0.iter().enumerate() {
            out_buffer.set_target(w, coeffs[i]);
        }
    }

    fn serialize(
        &self,
        dst: &mut Vec<u8>,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<()> {
        dst.write_target_vec(&self.numerator.0)?;
        dst.write_target_vec(&self.denominator.0)?;
        dst.write_target_vec(&self.quotient.0)
    }

    fn deserialize(
        src: &mut Buffer,
        _common_data: &CommonCircuitData<F, D, NUM_HASH_OUT_ELTS>,
    ) -> IoResult<Self> {
        let numerator = SubextTarget(src.read_target_vec()?.try_into().unwrap());
        let denominator = SubextTarget(src.read_target_vec()?.try_into().unwrap());
        let quotient = SubextTarget(src.read_target_vec()?.try_into().unwrap());
        Ok(Self {
            numerator,
            denominator,
            quotient,
        })
    }
}
