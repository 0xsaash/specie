//! Bit/limb arithmetic helpers for the Blake3 AIR, ported to the vendored `AbstractField` API
//! (upstream 0.6.1 kept these in `p3_air::utils` over `PrimeCharacteristicRing`). Semantics are
//! identical; only the field-trait surface differs (`.dup()`→`.clone()`, `assert_zeros`→`assert_zero`,
//! `PrimeSubfield::from_canonical_checked`→`from_canonical_u32`, `.xor()`→ the arithmetic `a+b-2ab`).

use p3_air::AirBuilder;
use p3_field::AbstractField;

/// Little-endian packing of boolean bits into one field element: `Σ bit_i · 2^i`. Generic over the
/// ring `R` (inferred from the use site) so callers pass either `Var` or `Expr` iterators.
#[inline]
pub fn pack_bits_le<R, I>(iter: I) -> R
where
    R: AbstractField,
    I: DoubleEndedIterator,
    I::Item: Into<R>,
{
    iter.rev()
        .map(Into::into)
        .reduce(|acc, elem| acc.double() + elem)
        .unwrap_or_else(R::zero)
}

/// The 32 little-endian bits of a `u32` as field elements (constants, for the fixed input rows).
#[inline]
pub fn u32_to_bits_le<F: AbstractField>(val: u32) -> [F; 32] {
    core::array::from_fn(|i| F::from_bool(val & (1 << i) != 0))
}

/// Boolean XOR of two `{0,1}` field elements: `x ⊕ y = x + y − 2xy` (keccak-air idiom).
#[inline]
pub fn xor_var<AB: AirBuilder>(x: AB::Var, y: AB::Var) -> AB::Expr {
    let x: AB::Expr = x.into();
    let y: AB::Expr = y.into();
    x.clone() + y.clone() - x * y.double()
}

/// Verify `a = b + c + d (mod 2^32)` with `a`,`b`,`c`,`d` as 2×16-bit limbs (upstream `add3`).
/// `a - b - c - d ∈ {0, -2^32, -2·2^32}` over ℤ, checked as `acc·(acc+2^32)·(acc+2·2^32)=0` on the full
/// value and the analogous cubic on the low limb; CRT + the sub-`2^16·P` bound give `a = b+c+d mod 2^32`.
pub fn add3<AB: AirBuilder>(
    builder: &mut AB,
    a: &[AB::Var; 2],
    b: &[AB::Var; 2],
    c: &[AB::Expr; 2],
    d: &[AB::Expr; 2],
) {
    let two_16 = AB::Expr::from_canonical_u32(1 << 16);
    let two_32 = two_16.clone() * two_16.clone();
    let acc_16 = a[0].into() - b[0].into() - c[0].clone() - d[0].clone();
    let acc_32 = a[1].into() - b[1].into() - c[1].clone() - d[1].clone();
    let acc = acc_16.clone() + acc_32 * two_16.clone();
    builder.assert_zero(acc.clone() * (acc.clone() + two_32.clone()) * (acc + two_32.double()));
    builder.assert_zero(acc_16.clone() * (acc_16.clone() + two_16.clone()) * (acc_16 + two_16.double()));
}

/// Verify `a = b + c (mod 2^32)` (upstream `add2`): `a - b - c ∈ {0, -2^32}`.
pub fn add2<AB: AirBuilder>(builder: &mut AB, a: &[AB::Var; 2], b: &[AB::Var; 2], c: &[AB::Expr; 2]) {
    let two_16 = AB::Expr::from_canonical_u32(1 << 16);
    let two_32 = two_16.clone() * two_16.clone();
    let acc_16 = a[0].into() - b[0].into() - c[0].clone();
    let acc_32 = a[1].into() - b[1].into() - c[1].clone();
    let acc = acc_16.clone() + acc_32 * two_16.clone();
    builder.assert_zero(acc.clone() * (acc + two_32));
    builder.assert_zero(acc_16.clone() * (acc_16 + two_16));
}

/// Verify `a = b ⊕ (c ≪ shift)`, `a` a 2×16-bit limb pair and `b`/`c` 32 bits each (upstream
/// `xor_32_shift`). Range-checks `c` boolean, packs the shifted-XOR bits into two 16-bit halves, and
/// binds `a[0]`,`a[1]` (which range-checks `a`).
pub fn xor_32_shift<AB: AirBuilder>(
    builder: &mut AB,
    a: &[AB::Var; 2],
    b: &[AB::Var; 32],
    c: &[AB::Var; 32],
    shift: usize,
) {
    for &ci in c.iter() {
        builder.assert_bool(ci);
    }
    let bit = |i: usize| -> AB::Expr { xor_var::<AB>(b[i], c[(32 + i - shift) % 32]) };
    let sum_0_16: AB::Expr = pack_bits_le((0..16).map(bit));
    let sum_16_32: AB::Expr = pack_bits_le((16..32).map(bit));
    builder.assert_zero(a[0].into() - sum_0_16);
    builder.assert_zero(a[1].into() - sum_16_32);
}
