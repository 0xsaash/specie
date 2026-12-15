//! Specie's gate serializer: plonky2's default gate set plus the subextension gates.
//!
//! The wrap circuit does the inner proof's arithmetic at the inner degree with `ArithmeticSubextGate`
//! and `MulSubextGate`. These need `BinomiallyExtendable<D_INNER>`, which Goldilocks lacks, so they
//! cannot join `DefaultGateSerializer` without dropping Goldilocks support from the vendored crate.
//! The gate order is the wire format: tags are assigned by position, so the new gates are appended
//! and reordering the list changes how verifier keys decode. The C-ABI verify path (`abi.rs`) uses
//! this serializer, so a key written by a build with a different gate set cannot be read.

use plonky2::gates::add_many::AddManyGate;
use plonky2::gates::apply_mat4::ApplyMat4Gate;
use plonky2::gates::arithmetic_base::ArithmeticGate;
use plonky2::gates::arithmetic_extension::ArithmeticExtensionGate;
use plonky2::gates::arithmetic_subext::ArithmeticSubextGate;
use plonky2::gates::base_sum::BaseSumGate;
use plonky2::gates::constant::ConstantGate;
use plonky2::gates::coset_interpolation::CosetInterpolationGate;
use plonky2::gates::exponentiation::ExponentiationGate;
use plonky2::gates::lookup::LookupGate;
use plonky2::gates::lookup_table::LookupTableGate;
use plonky2::gates::multiplication_extension::MulExtensionGate;
use plonky2::gates::multiplication_subext::MulSubextGate;
use plonky2::gates::noop::NoopGate;
use plonky2::gates::poseidon2_babybear::Poseidon2BabyBearGate;
use plonky2::gates::poseidon2_internal_permutation::Poseidon2InternalPermutationGate;
use plonky2::gates::poseidon2_koalabear::Poseidon2KoalaBearGate;
use plonky2::gates::poseidon_goldilocks::PoseidonGate;
use plonky2::gates::poseidon_goldilocks_mds::PoseidonMdsGate;
use plonky2::gates::public_input::PublicInputGate;
use plonky2::gates::random_access::RandomAccessGate;
use plonky2::gates::reducing::ReducingGate;
use plonky2::gates::reducing_extension::ReducingExtensionGate;
use plonky2::hash::hash_types::RichField;
use plonky2::util::serialization::GateSerializer;
use plonky2::{impl_gate_serializer, get_gate_tag_impl, read_gate_impl};
use plonky2::field::types::HasExtension;
use p3_field::extension::BinomiallyExtendable;

use crate::config::D_INNER;

/// Gate serializer for the consensus verifier-key format; the gate order is the wire format.
#[derive(Debug)]
pub struct SpecieGateSerializer;

impl<
        F: RichField + HasExtension<D> + BinomiallyExtendable<D_INNER>,
        const D: usize,
        const NUM_HASH_OUT_ELTS: usize,
    > GateSerializer<F, D, NUM_HASH_OUT_ELTS> for SpecieGateSerializer
{
    impl_gate_serializer! {
        SpecieGateSerializer,
        ArithmeticGate,
        ArithmeticExtensionGate<D>,
        BaseSumGate<2>,
        ConstantGate,
        CosetInterpolationGate<F, D>,
        ExponentiationGate<F, D>,
        LookupGate,
        LookupTableGate,
        MulExtensionGate<D>,
        NoopGate,
        PoseidonMdsGate<F, D>,
        PoseidonGate<F, D>,
        PublicInputGate<NUM_HASH_OUT_ELTS>,
        RandomAccessGate<F, D>,
        ReducingExtensionGate<D>,
        ReducingGate<D>,
        Poseidon2BabyBearGate<F,D>,
        Poseidon2KoalaBearGate<F,D>,
        AddManyGate,
        ApplyMat4Gate<F,D>,
        Poseidon2InternalPermutationGate<F,D>,
        ArithmeticSubextGate<D_INNER>,
        MulSubextGate<D_INNER>
    }
}
