//! Header-chain helpers for the validity prover: the 32-byte hash alias and 256-bit chain work.
//! Per-header work is floor(2^256/(target+1)) from the decoded difficulty target, and cumulative work
//! is the sum of per-header work. Chain work drives chain selection and is consumed by the fold
//! (`pipeline`, `testkit`), the work AIR (`air::work24`) and the native aggregate verifier.
//! The header identifier is the consensus block id (the Blake3 proof-of-work hash, def:hdrid).
pub type H = [u8; 32];


// spec: def:hdrid


type U256 = [u64; 4];

fn be32_to_u256(b: &H) -> U256 {
    let mut o = [0u64; 4];
    for (i, limb) in o.iter_mut().enumerate() {
        let mut bytes = [0u8; 8];
        bytes.copy_from_slice(&b[24 - i * 8..32 - i * 8]);
        *limb = u64::from_be_bytes(bytes);
    }
    o
}
fn u256_to_be32(x: &U256) -> H {
    let mut o = [0u8; 32];
    for (i, limb) in x.iter().enumerate() {
        o[24 - i * 8..32 - i * 8].copy_from_slice(&limb.to_be_bytes());
    }
    o
}
fn u256_add(a: &U256, b: &U256) -> U256 {
    let (mut o, mut carry) = ([0u64; 4], 0u128);
    for i in 0..4 {
        let s = a[i] as u128 + b[i] as u128 + carry;
        o[i] = s as u64;
        carry = s >> 64;
    }
    o
}
fn u256_sub(a: &U256, b: &U256) -> U256 {
    let (mut o, mut borrow) = ([0u64; 4], 0i128);
    for i in 0..4 {
        let d = a[i] as i128 - b[i] as i128 - borrow;
        if d < 0 { o[i] = (d + (1i128 << 64)) as u64; borrow = 1; } else { o[i] = d as u64; borrow = 0; }
    }
    o
}
fn u256_is_zero(a: &U256) -> bool { a.iter().all(|&l| l == 0) }
fn u256_bit(a: &U256, i: usize) -> u64 { (a[i / 64] >> (i % 64)) & 1 }
fn u256_ge(a: &U256, b: &U256) -> bool {
    for i in (0..4).rev() {
        if a[i] != b[i] { return a[i] > b[i]; }
    }
    true
}
fn u256_inc(a: &U256) -> U256 { u256_add(a, &[1, 0, 0, 0]) }
fn u256_not(a: &U256) -> U256 { [!a[0], !a[1], !a[2], !a[3]] }
fn u256_div(num: &U256, den: &U256) -> U256 {
    let (mut q, mut rem) = ([0u64; 4], [0u64; 4]);
    for i in (0..256).rev() {
        let mut carry = 0u64;
        for limb in rem.iter_mut() {
            let nc = *limb >> 63;
            *limb = (*limb << 1) | carry;
            carry = nc;
        }
        rem[0] |= u256_bit(num, i);
        if u256_ge(&rem, den) {
            rem = u256_sub(&rem, den);
            q[i / 64] |= 1u64 << (i % 64);
        }
    }
    q
}

// Computed as (~target / (target+1)) + 1, so 2^256 itself is never materialized.
/// Per-header work floor(2^256/(target+1)) from a 32-byte big-endian target; 0 for a zero target.
pub fn work_from_target(target_be: &H) -> H {
    let target = be32_to_u256(target_be);
    if u256_is_zero(&target) { return [0u8; 32]; }
    let denom = u256_inc(&target);
    let q = u256_div(&u256_not(&target), &denom);
    u256_to_be32(&u256_inc(&q))
}

/// Adds per-header work to a running cumulative total (both 32-byte big-endian).
pub fn add_work(cum: &H, work: &H) -> H {
    u256_to_be32(&u256_add(&be32_to_u256(cum), &be32_to_u256(work)))
}

