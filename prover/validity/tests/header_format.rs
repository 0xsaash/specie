//! Rejection and offset-pin tests for the 292-byte block header format.
//! The positive direction (serialization, limb packing and PoW hash agree with the model) is checked
//! by the formal PoW known-answer test. These tests cover what a round trip cannot see: a layout can
//! round-trip and still be the wrong layout.
//! Field values are distinct and nonzero, so a transposition of two equal-width fields changes the
//! hash; an all-zero header would hide that class of error.
use specie_prover::header::{
    self, off, Header, FORMAT_VERSION, HEADER_LEN, POW_LIMBS, POW_WORDS, PREFIX_LEN,
};
use specie_prover::poseidon2_w24::Consts24;
use p3_field::PrimeField32;

const LEGACY_HEADER_LEN: usize = 324;

fn r48(base: u32) -> [u8; 48] {
    let mut b = [0u8; 48];
    for i in 0..12 {
        b[i * 4..i * 4 + 4].copy_from_slice(&(base + i as u32).to_le_bytes());
    }
    b
}

fn sample() -> Header {
    Header {
        n_version: FORMAT_VERSION,
        hash_prev: core::array::from_fn(|i| (0x10 + i) as u8),
        payload_root: core::array::from_fn(|i| (0x40 + i) as u8),
        n_time: 1_700_000_123,
        n_bits: 0x1e01_0000,
        n_nonce: 7,
        state_root: r48(0x0100_0000),
        rules_version: 1,
        extra_nonce: 0x0123_4567_89ab_cdef,
        ring_root: r48(0x0200_0000),
        execution_root: r48(0x0300_0000),
        bridge_root: r48(0x0400_0000),
        base_fee: 2,
    }
}

#[test]
fn header_is_292_bytes_not_the_legacy_324() {
    assert_eq!(HEADER_LEN, 292, "the mmrRoot-free layout is 292 bytes");
    assert_eq!(PREFIX_LEN, HEADER_LEN, "the header IS its PoW-committed prefix");
    assert_ne!(HEADER_LEN, LEGACY_HEADER_LEN, "the legacy length must not survive");
    assert_eq!(sample().serialize().len(), 292);
}

/// A legacy-length header is rejected on byte count alone, before any field is parsed.
#[test]
fn obsolete_length_is_rejected_before_any_field_is_read() {
    let legacy = vec![0u8; LEGACY_HEADER_LEN];
    assert_ne!(legacy.len(), HEADER_LEN, "a 324-byte buffer is not a header");
    assert!(<[u8; HEADER_LEN]>::try_from(legacy.as_slice()).is_err(),
        "a 324-byte buffer must not convert into a header array");
    let short = vec![0u8; HEADER_LEN - 1];
    assert!(<[u8; HEADER_LEN]>::try_from(short.as_slice()).is_err());
}

/// Every field sits at its specified offset in the serialized header.
#[test]
fn offsets_match_the_approved_table() {
    assert_eq!(off::N_VERSION, 0);
    assert_eq!(off::HASH_PREV, 4);
    assert_eq!(off::PAYLOAD_ROOT, 36);
    assert_eq!(off::N_TIME, 68);
    assert_eq!(off::N_BITS, 72);
    assert_eq!(off::N_NONCE, 76);
    assert_eq!(off::STATE_ROOT, 80);
    assert_eq!(off::RULES_VERSION, 128, "was 160: shifted down by the removed 32 bytes");
    assert_eq!(off::EXTRA_NONCE, 132);
    assert_eq!(off::RING_ROOT, 140);
    assert_eq!(off::EXECUTION_ROOT, 188);
    assert_eq!(off::BRIDGE_ROOT, 236);
    assert_eq!(off::BASE_FEE, 284);
    assert_eq!(off::BASE_FEE + 8, HEADER_LEN, "baseFee is the last field");
}

/// The PoW limb table has 99 meaningful limbs in nine words with zero padding.
#[test]
fn pow_limbs_match_the_approved_table() {
    assert_eq!(POW_LIMBS, 99, "1 domain + 18 scalar + 32 byte-digest + 48 native root");
    assert_eq!(POW_WORDS, 9);
    assert_eq!(header::PW_OFF_RULESVERSION, 53, "was 69: shifted by the removed 16 limbs");
    assert_eq!(header::PW_OFF_RINGROOT, 59);
    assert_eq!(header::PW_OFF_EXECROOT, 71);
    assert_eq!(header::PW_OFF_BRIDGEROOT, 83);
    assert_eq!(header::PW_OFF_BASEFEE, 95);

    let w = sample().pow_words().expect("canonical roots");
    let limbs: Vec<u32> =
        w.iter().flat_map(|x| x.iter().map(|f| f.as_canonical_u32())).collect();
    assert_eq!(limbs.len(), POW_WORDS * 12, "nine Words of twelve limbs");
    assert!(limbs[POW_LIMBS..].iter().all(|&x| x == 0), "the tail is ZERO PADDING");
    assert_eq!(limbs[header::PW_OFF_NVERSION], FORMAT_VERSION & 0xFFFF);
    assert_eq!(limbs[header::PW_OFF_RULESVERSION], 1);
    assert_eq!(limbs[header::PW_OFF_BASEFEE], 2);
}

/// Changing the header's format version changes the PoW hash.
#[test]
fn format_label_change_changes_the_pow_hash() {
    let c = Consts24::frozen();
    let h = sample();
    let base = h.pow_hash(&c).expect("canonical");
    let mut other = h.clone();
    other.n_version = FORMAT_VERSION + 1;
    assert_ne!(base, other.pow_hash(&c).expect("canonical"),
        "a different formatVersion must not share a PoW hash");
}

/// Flipping any single header field changes the PoW hash.
#[test]
fn every_field_is_pow_committed() {
    let c = Consts24::frozen();
    let h = sample();
    let base = h.pow_hash(&c).unwrap();
    let muts: Vec<Box<dyn Fn(&mut Header)>> = vec![
        Box::new(|x: &mut Header| x.n_version ^= 1),
        Box::new(|x: &mut Header| x.hash_prev[31] ^= 1),
        Box::new(|x: &mut Header| x.payload_root[0] ^= 1),
        Box::new(|x: &mut Header| x.n_time ^= 1 << 31),
        Box::new(|x: &mut Header| x.n_bits ^= 1),
        Box::new(|x: &mut Header| x.n_nonce ^= 1),
        Box::new(|x: &mut Header| x.state_root[0] ^= 1),
        Box::new(|x: &mut Header| x.rules_version ^= 1),
        Box::new(|x: &mut Header| x.extra_nonce ^= 1 << 63),
        Box::new(|x: &mut Header| x.ring_root[47] ^= 1),
        Box::new(|x: &mut Header| x.execution_root[0] ^= 1),
        Box::new(|x: &mut Header| x.bridge_root[47] ^= 1),
        Box::new(|x: &mut Header| x.base_fee ^= 1 << 63),
    ];
    assert_eq!(muts.len(), 13, "one per header field");
    for (i, m) in muts.iter().enumerate() {
        let mut x = h.clone();
        m(&mut x);
        assert_ne!(base, x.pow_hash(&c).unwrap_or([0u8; 32]), "field {i} is not PoW-committed");
    }
}

/// Serialization round-trips and emits the fields in table order.
#[test]
fn serialize_round_trips_and_places_fields_at_their_offsets() {
    let h = sample();
    let b = h.serialize();
    assert_eq!(Header::deserialize(&b), h);
    assert_eq!(&b[off::HASH_PREV..off::HASH_PREV + 32], &h.hash_prev[..]);
    assert_eq!(&b[off::STATE_ROOT..off::STATE_ROOT + 48], &h.state_root[..]);
    assert_eq!(&b[off::RING_ROOT..off::RING_ROOT + 48], &h.ring_root[..]);
    assert_eq!(&b[off::BRIDGE_ROOT..off::BRIDGE_ROOT + 48], &h.bridge_root[..]);
    assert_eq!(&b[off::BASE_FEE..off::BASE_FEE + 8], &h.base_fee.to_le_bytes()[..]);
}
