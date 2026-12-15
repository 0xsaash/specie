//! ASERT difficulty reference (spec §6, Def. `asert`).
//! The prescribed target for a block at height h whose parent has timestamp t is
//!   T(h) = T_anchor * 2^( ((t - t_anchor) - I*(h - 1 - h_anchor)) / lambda )
//! in fixed-point integer arithmetic, truncating toward zero, clamped to (0, MAX_TARGET], then
//! compact-encoded to nBits. I = 600 s, lambda = 172800 s, anchor (h, t, T) = (1, t_1, MAX_TARGET).
//! This is the aserti3-2d algorithm, anchored on block 1's own timestamp, so an on-schedule chain
//! has exponent exactly 0. Includes ports of the node's 256- and 512-bit unsigned integers.
//! The node's `CalculateASERT` is the deployed producer; `conformance/difficulty_kats.json` is the
//! shared test vector set both implementations must match.

/// Ideal block interval I in seconds.
pub const INTERVAL_SECONDS: i64 = 600;
/// ASERT half-life lambda in seconds (two days, 288 intervals).
pub const HALFLIFE_SECONDS: i64 = 172_800;

const WIDTH: usize = 8;

/// 256-bit unsigned integer matching the node's `arith_uint256` (8 little-endian u32 limbs).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct U256 {
    pn: [u32; WIDTH],
}

impl U256 {
    pub const ZERO: U256 = U256 { pn: [0; WIDTH] };
    pub const ONE: U256 = U256 { pn: [1, 0, 0, 0, 0, 0, 0, 0] };

    /// Decodes a big-endian 32-byte value.
    pub fn from_be_bytes(b: &[u8; 32]) -> U256 {
        let mut pn = [0u32; WIDTH];
        for limb in 0..WIDTH {
            let base = (WIDTH - 1 - limb) * 4;
            pn[limb] = ((b[base] as u32) << 24)
                | ((b[base + 1] as u32) << 16)
                | ((b[base + 2] as u32) << 8)
                | (b[base + 3] as u32);
        }
        U256 { pn }
    }

    /// Encodes as big-endian 32 bytes; inverse of `from_be_bytes`.
    pub fn to_be_bytes(&self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for limb in 0..WIDTH {
            let base = (WIDTH - 1 - limb) * 4;
            let v = self.pn[limb];
            out[base] = (v >> 24) as u8;
            out[base + 1] = (v >> 16) as u8;
            out[base + 2] = (v >> 8) as u8;
            out[base + 3] = v as u8;
        }
        out
    }

    pub fn is_zero(&self) -> bool { self.pn == [0; WIDTH] }

    /// Multiplies by a u32, dropping any carry past 256 bits.
    pub fn mul_u32(&self, b32: u32) -> U256 {
        let mut pn = [0u32; WIDTH];
        let mut carry: u64 = 0;
        for i in 0..WIDTH {
            let n = carry + (b32 as u64) * (self.pn[i] as u64);
            pn[i] = (n & 0xffff_ffff) as u32;
            carry = n >> 32;
        }
        U256 { pn }
    }

    pub fn shl(&self, shift: u32) -> U256 {
        let a = self.pn;
        let mut pn = [0u32; WIDTH];
        let k = (shift / 32) as usize;
        let s = shift % 32;
        for i in 0..WIDTH {
            if i + k + 1 < WIDTH && s != 0 {
                pn[i + k + 1] |= a[i] >> (32 - s);
            }
            if i + k < WIDTH {
                pn[i + k] |= a[i] << s;
            }
        }
        U256 { pn }
    }

    pub fn shr(&self, shift: u32) -> U256 {
        let a = self.pn;
        let mut pn = [0u32; WIDTH];
        let k = (shift / 32) as usize;
        let s = shift % 32;
        for i in 0..WIDTH {
            if i >= k + 1 && s != 0 {
                pn[i - k - 1] |= a[i] << (32 - s);
            }
            if i >= k {
                pn[i - k] |= a[i] >> s;
            }
        }
        U256 { pn }
    }

    pub fn gt(&self, other: &U256) -> bool {
        for i in (0..WIDTH).rev() {
            if self.pn[i] != other.pn[i] {
                return self.pn[i] > other.pn[i];
            }
        }
        false
    }
}

const WIDTH512: usize = 16;

/// 512-bit unsigned integer matching the node's `arith_uint512` (16 limbs), used in the ASERT shift.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct U512 {
    pn: [u32; WIDTH512],
}

impl U512 {
    /// Zero-extends a 256-bit value to 512 bits.
    pub fn widen(x: &U256) -> U512 {
        let mut pn = [0u32; WIDTH512];
        pn[..WIDTH].copy_from_slice(&x.pn);
        U512 { pn }
    }

    /// Keeps the low 256 bits; call only after clamping.
    pub fn narrow(&self) -> U256 {
        let mut pn = [0u32; WIDTH];
        pn.copy_from_slice(&self.pn[..WIDTH]);
        U256 { pn }
    }

    pub fn is_zero(&self) -> bool { self.pn == [0; WIDTH512] }

    pub fn mul_u32(&self, b32: u32) -> U512 {
        let mut pn = [0u32; WIDTH512];
        let mut carry: u64 = 0;
        for i in 0..WIDTH512 {
            let n = carry + (b32 as u64) * (self.pn[i] as u64);
            pn[i] = (n & 0xffff_ffff) as u32;
            carry = n >> 32;
        }
        U512 { pn }
    }

    pub fn shl(&self, shift: u32) -> U512 {
        let shift = shift.min(512);
        let a = self.pn;
        let mut pn = [0u32; WIDTH512];
        let k = (shift / 32) as usize;
        let s = shift % 32;
        for i in 0..WIDTH512 {
            if i + k + 1 < WIDTH512 && s != 0 {
                pn[i + k + 1] |= a[i] >> (32 - s);
            }
            if i + k < WIDTH512 {
                pn[i + k] |= a[i] << s;
            }
        }
        U512 { pn }
    }

    pub fn shr(&self, shift: u32) -> U512 {
        let shift = shift.min(512);
        let a = self.pn;
        let mut pn = [0u32; WIDTH512];
        let k = (shift / 32) as usize;
        let s = shift % 32;
        for i in 0..WIDTH512 {
            if i >= k + 1 && s != 0 {
                pn[i - k - 1] |= a[i] << (32 - s);
            }
            if i >= k {
                pn[i - k] |= a[i] >> s;
            }
        }
        U512 { pn }
    }

    pub fn gt(&self, other: &U512) -> bool {
        for i in (0..WIDTH512).rev() {
            if self.pn[i] != other.pn[i] {
                return self.pn[i] > other.pn[i];
            }
        }
        false
    }
}

fn cubic_factor(frac: u64) -> u64 {
    debug_assert!(frac < 65536);
    65536 + ((195_766_423_245_049u64 * frac
        + 971_821_376u64 * frac * frac
        + 5_127u64 * frac * frac * frac
        + (1u64 << 47))
        >> 48)
}

/// Prescribed ASERT target for a block, big-endian, clamped to (0, max_target].
pub fn asert_target(
    anchor_height: u64,
    anchor_time: i64,
    anchor_target: &[u8; 32],
    height: u64,
    parent_time: i64,
    max_target: &[u8; 32],
) -> [u8; 32] {
    // spec: def:asert
    let dt = (parent_time - anchor_time)
        - INTERVAL_SECONDS * (height as i64 - 1 - anchor_height as i64);
    let exponent = (dt * 65536) / HALFLIFE_SECONDS;
    let shifts = exponent >> 16;
    let frac = (exponent & 0xffff) as u64;

    let factor = cubic_factor(frac);
    debug_assert!(factor <= u32::MAX as u64);
    // spec: def:asert
    let max256 = U256::from_be_bytes(max_target);
    let max512 = U512::widen(&max256);
    // Widen to 512 bits before shifting, saturating on overflow, and narrow only after the clamp.
    // A 256-bit shift would wrap to zero for large lateness and floor the target to 1.
    let mut t512 = U512::widen(&U256::from_be_bytes(anchor_target)).mul_u32(factor as u32);
    let shifts = shifts - 16;
    if shifts <= 0 {
        t512 = t512.shr((-shifts) as u32);
    } else {
        let shifted = t512.shl(shifts as u32);
        if shifted.shr(shifts as u32) != t512 {
            t512 = max512;
        } else {
            t512 = shifted;
        }
    }
    if t512.gt(&max512) {
        t512 = max512;
    }
    let mut t = t512.narrow();
    if t.is_zero() {
        t = U256::ONE;
    } else if t.gt(&max256) {
        t = max256;
    }
    t.to_be_bytes()
}

// spec: def:asert, def:nbits
/// Prescribed compact nBits for a block, the compact encoding of `asert_target`.
pub fn asert_nbits(
    anchor_height: u64,
    anchor_time: i64,
    anchor_target: &[u8; 32],
    height: u64,
    parent_time: i64,
    max_target: &[u8; 32],
) -> u32 {
    crate::header::nbits_from_target(&asert_target(
        anchor_height, anchor_time, anchor_target, height, parent_time, max_target,
    ))
}
