//! Integer witness model of the base-fee update rule as it is encoded inside the block AIR.
//! It is the reference that `block_tx24::eval`'s `derive_base_fee` fragment (one `assert_zero` per
//! constraint, on the last row) and the Lean extraction `ExtractedBaseFeeNextProof.lean` follow.
//! Design rules: constraint degree is at most 2; every constraint is an exact integer identity
//! whenever the range checks hold (no field inverses, no signed free intermediates, magnitudes
//! below the field modulus); large products are byte-limb convolutions with signed carry chains;
//! and every witness column is determined by the constraints, which the mutation tests confirm.

use crate::state_machine::{BASE_FEE_MAX, BASE_FEE_MAX_CHANGE_DENOM, F_FEE, TARGET_LOAD, TARGET_PAYLOAD};

pub const K_SEL: u64 = TARGET_PAYLOAD / TARGET_LOAD;
const _: () = assert!(TARGET_PAYLOAD % TARGET_LOAD == 0, "K_SEL reduction requires TP % TL == 0");
const _: () = assert!(F_FEE == 2, "floor gadget is specialised to F_FEE == 2");
const _: () = assert!(BASE_FEE_MAX_CHANGE_DENOM == 8);
const _: () = assert!(BASE_FEE_MAX == (1 << 32) - 1);

pub const BB_BYTES: usize = 4;
pub const PL_BITS: usize = 29;
pub const LD_BITS: usize = 14;
pub const E_BITS: usize = 29;
pub const A_BITS: usize = 29;
pub const DELTA_BYTES: usize = 4;
pub const REM_BITS: usize = 27;
pub const E3_BITS: usize = 27;
pub const DC_BITS: usize = 13;
pub const DC_OFF: i128 = 1 << 12;
pub const E7_BITS: usize = 10;
pub const RAW_BYTES: usize = 4;
pub const RC_BITS: usize = 3;
pub const RC_OFF: i128 = 4;
pub const E8_BITS: usize = 11;

/// Returns 8*tau as four little-endian bytes, with tau the payload or load target.
pub fn den_bytes(sel: bool) -> [u64; 4] {
    let tau = if sel { TARGET_PAYLOAD } else { TARGET_LOAD };
    let den = tau * BASE_FEE_MAX_CHANGE_DENOM;
    assert!(den < 1 << 32);
    [den & 0xFF, (den >> 8) & 0xFF, (den >> 16) & 0xFF, (den >> 24) & 0xFF]
}
fn bytes4(x: u64) -> [u64; 4] { [x & 0xFF, (x >> 8) & 0xFF, (x >> 16) & 0xFF, (x >> 24) & 0xFF] }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub sel: bool,
    pub e: u64,
    pub u: u64,
    pub ge: bool,
    pub eq: bool,
    pub gt: bool,
    pub a: u64,
    pub delta: u64,
    pub rem: u64,
    pub e3: u64,
    pub dc: [i128; 3],
    pub dz: bool,
    pub e7: u64,
    pub raw: u64,
    pub cp: bool,
    pub rc: [i128; 3],
    pub fl: bool,
    pub e8: u64,
}

#[inline]
fn s_of(gt: bool) -> i128 { 2 * gt as i128 - 1 }

pub fn witness(bb: u64, pl: u64, ld: u64) -> Option<Witness> {
    if bb >= 1 << 32 || pl >= 1 << PL_BITS || ld >= 1 << LD_BITS { return None; }
    let sel = pl >= K_SEL * ld;
    let e = if sel { pl - K_SEL * ld } else { K_SEL * ld - pl - 1 };
    if e >= 1 << E_BITS { return None; }
    let (u, tau) = if sel { (pl, TARGET_PAYLOAD) } else { (ld, TARGET_LOAD) };
    let ge = u >= tau;
    let eq = u == tau;
    let gt = ge && !eq;
    let adiff = if ge { u - tau } else { tau - u };
    let a = if eq { 0 } else { adiff - 1 };
    let den = tau * BASE_FEE_MAX_CHANGE_DENOM;
    let n = bb as u128 * adiff as u128;
    let delta = (n / den as u128) as u64;
    let rem = (n % den as u128) as u64;
    if delta >= 1 << 32 { return None; }
    let e3 = den - 1 - rem;
    let dz = delta == 0;
    let dbytes = bytes4(delta);
    let e7 = if dz { 0 } else { dbytes.iter().sum::<u64>() - 1 };
    let lt = !ge;
    let bump: i128 = gt as i128 * dz as i128 - lt as i128 * dz as i128;
    let raw_i: i128 = bb as i128 + s_of(gt) * delta as i128 + bump;
    if raw_i < 0 || raw_i >= 1 << 33 { return None; }
    let raw = raw_i as u64;
    let cp = raw >> 32 == 1;
    let fl = raw < F_FEE;
    let rb = bytes4(raw & 0xFFFF_FFFF);
    let e8 = if fl { 0 } else { rb[0] + 2 * (rb[1] + rb[2] + rb[3] + cp as u64) - 2 };
    let bbb = bytes4(bb);
    let ab = bytes4(a);
    let denb = den_bytes(sel);
    let rmb = bytes4(rem);
    let mut limb = [0i128; 8];
    for k in 0..8 {
        let mut v: i128 = 0;
        for i in 0..4 { for j in 0..4 { if i + j == k {
            v += dbytes[i] as i128 * denb[j] as i128;
            v -= bbb[i] as i128 * ab[j] as i128;
        } } }
        if k < 4 { v += rmb[k] as i128; v -= bbb[k] as i128 * (1 - eq as i128); }
        limb[k] = v;
    }
    let mut dc = [0i128; 3];
    let mut carry: i128 = 0;
    for m in 0..4 {
        let t = limb[2 * m] + 256 * limb[2 * m + 1] + carry;
        if m < 3 { debug_assert_eq!(t.rem_euclid(1 << 16), 0, "divmod limb {m} not divisible"); carry = t >> 16; dc[m] = carry; }
        else { debug_assert_eq!(t, 0, "divmod final carry must be 0"); }
    }
    let s: i128 = 2 * gt as i128 - 1;
    let mut rc = [0i128; 3];
    let mut carry: i128 = 0;
    for k in 0..4 {
        let mut t = rb[k] as i128 - bbb[k] as i128 - s * dbytes[k] as i128 + carry;
        if k == 0 { t -= gt as i128 * dz as i128 - (!ge) as i128 * dz as i128; }
        if k < 3 { debug_assert_eq!(t.rem_euclid(256), 0, "raw limb {k} not divisible"); carry = t >> 8; rc[k] = carry; }
        else { debug_assert_eq!(t, -256 * cp as i128, "raw final carry-out must be −cp (the low bytes hold raw − 2^32·cp)"); }
    }
    Some(Witness { sel, e, u, ge, eq, gt, a, delta, rem, e3, dc, dz, e7, raw, cp, rc, fl, e8 })
}

fn b(x: bool) -> i128 { x as i128 }
fn in_bits(x: u64, n: usize) -> bool { x < 1u64 << n }
fn carry_ok(c: i128, off: i128, bits: usize) -> bool { let v = c + off; v >= 0 && v < 1 << bits }

/// Re-checks every fragment constraint as an integer identity; Err names the first failure.
pub fn check(w: &Witness, bb_lo: u64, bb_hi: u64, pl: u64, ld: u64) -> Result<(u64, u64), &'static str> {
    let bb = bb_lo | (bb_hi << 16);
    let bbb = bytes4(bb);
    if bb_lo >= 1 << 16 || bb_hi >= 1 << 16 { return Err("range.bb bytes"); }
    if !in_bits(pl, PL_BITS) { return Err("range.pl"); }
    if !in_bits(ld, LD_BITS) { return Err("range.ld"); }
    if !in_bits(w.e, E_BITS) { return Err("range.e"); }
    if !in_bits(w.a, A_BITS) { return Err("range.a"); }
    if !in_bits(w.delta, 8 * DELTA_BYTES as usize) { return Err("range.delta"); }
    if !in_bits(w.rem, REM_BITS) { return Err("range.rem"); }
    if !in_bits(w.e3, E3_BITS) { return Err("range.e3"); }
    if !w.dc.iter().all(|&c| carry_ok(c, DC_OFF, DC_BITS)) { return Err("range.dc"); }
    if !in_bits(w.e7, E7_BITS) { return Err("range.e7"); }
    if !in_bits(w.raw, 8 * RAW_BYTES as usize + 1) || (w.raw >> 32) != w.cp as u64 { return Err("range.raw"); }
    if !w.rc.iter().all(|&c| carry_ok(c, RC_OFF, RC_BITS)) { return Err("range.rc"); }
    if !in_bits(w.e8, E8_BITS) { return Err("range.e8"); }
    let (sel, ge, eq, gt, dz, fl, cp) = (b(w.sel), b(w.ge), b(w.eq), b(w.gt), b(w.dz), b(w.fl), b(w.cp));
    let (pl_i, ld_i, u, e, a) = (pl as i128, ld as i128, w.u as i128, w.e as i128, w.a as i128);
    if (2 * sel - 1) * (pl_i - K_SEL as i128 * ld_i) - e - (1 - sel) != 0 { return Err("sel_cmp"); }
    if u - sel * pl_i - (1 - sel) * ld_i != 0 { return Err("used"); }
    let tau = sel * TARGET_PAYLOAD as i128 + (1 - sel) * TARGET_LOAD as i128;
    if (2 * ge - 1) * (u - tau) - a - (1 - eq) != 0 { return Err("adiff"); }
    if eq * a != 0 { return Err("eq_a"); }
    if eq * (1 - ge) != 0 { return Err("eq_ge"); }
    if gt - ge * (1 - eq) != 0 { return Err("gt"); }
    let dbytes = bytes4(w.delta);
    let ab = bytes4(w.a);
    let denb = den_bytes(w.sel);
    let rmb = bytes4(w.rem);
    let mut limb = [0i128; 8];
    for k in 0..8 {
        let mut v: i128 = 0;
        for i in 0..4 { for j in 0..4 { if i + j == k {
            v += dbytes[i] as i128 * denb[j] as i128 - bbb[i] as i128 * ab[j] as i128;
        } } }
        if k < 4 { v += rmb[k] as i128 - bbb[k] as i128 * (1 - eq); }
        limb[k] = v;
    }
    let g = |m: usize| limb[2 * m] + 256 * limb[2 * m + 1];
    if g(0) - (1 << 16) * w.dc[0] != 0 { return Err("divmod.limb0"); }
    if g(1) + w.dc[0] - (1 << 16) * w.dc[1] != 0 { return Err("divmod.limb1"); }
    if g(2) + w.dc[1] - (1 << 16) * w.dc[2] != 0 { return Err("divmod.limb2"); }
    if g(3) + w.dc[2] != 0 { return Err("divmod.limb3"); }
    let den = (0..4).map(|j| denb[j] as i128 * (1i128 << (8 * j))).sum::<i128>();
    if den - 1 - w.rem as i128 - w.e3 as i128 != 0 { return Err("rem_lt_den"); }
    if dbytes.iter().any(|&d| dz * d as i128 != 0) { return Err("dz_zero"); }
    if (1 - dz) * (dbytes.iter().map(|&d| d as i128).sum::<i128>() - 1 - w.e7 as i128) != 0 { return Err("dz_nonzero"); }
    if dz * w.e7 as i128 != 0 { return Err("e7_pinned"); }
    let rb = bytes4(w.raw & 0xFFFF_FFFF);
    let s = 2 * gt - 1;
    let lt = (1 - ge) as i128;
    let r = |k: usize| rb[k] as i128 - bbb[k] as i128 - s * dbytes[k] as i128
        - if k == 0 { gt * dz - lt * dz } else { 0 };
    if r(0) - 256 * w.rc[0] != 0 { return Err("raw.limb0"); }
    if r(1) + w.rc[0] - 256 * w.rc[1] != 0 { return Err("raw.limb1"); }
    if r(2) + w.rc[1] - 256 * w.rc[2] != 0 { return Err("raw.limb2"); }
    if r(3) + w.rc[2] + 256 * cp != 0 { return Err("raw.limb3"); }
    if (1..4).any(|i| fl * rb[i] as i128 != 0) { return Err("fl_hi"); }
    if fl * (rb[0] as i128 - (rb[0] & 1) as i128) != 0 { return Err("fl_lo"); }
    if (1 - fl) * (rb[0] as i128 + 2 * ((rb[1] + rb[2] + rb[3]) as i128 + cp) - 2 - w.e8 as i128) != 0 { return Err("fl_ge2"); }
    if fl * w.e8 as i128 != 0 { return Err("e8_pinned"); }
    if cp * fl != 0 { return Err("cp_fl"); }
    let lo4 = rb[0] as i128 + 256 * rb[1] as i128;
    let hi4 = rb[2] as i128 + 256 * rb[3] as i128;
    let fee_lo = lo4 + fl * (2 - rb[0] as i128) + cp * (0xFFFF - lo4);
    let fee_hi = hi4 + cp * (0xFFFF - hi4);
    Ok((fee_lo as u64, fee_hi as u64))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::state_machine::base_fee_next;

    const BBS: &[u64] = &[0, 1, 2, 3, 7, 8, 9, 15, 16, 100, 1000, 4095, 4096, 65535, 65536, 1 << 20, (1 << 31) - 1, 1 << 31, (1 << 32) - 10, (1 << 32) - 2, BASE_FEE_MAX];
    const PLS: &[u64] = &[0, 1, 511, 512, 32703, 32704, 32705, TARGET_PAYLOAD - 1, TARGET_PAYLOAD, TARGET_PAYLOAD + 1, 2 * TARGET_PAYLOAD, crate::state_machine::MAX_PAYLOAD, (1 << 29) - 1];
    const LDS: &[u64] = &[0, 1, 2, 63, 64, 65, 511, 512, 513, 1023, 1024, 1025, 4096, (1 << 14) - 1];

    fn split(bb: u64) -> (u64, u64) { (bb & 0xFFFF, bb >> 16) }

    #[test]
    fn honest_witness_matches_native_on_grid() {
        let mut n_ok = 0usize;
        let mut n_dom = 0usize;
        for &bb in BBS { for &pl in PLS { for &ld in LDS {
            let native = base_fee_next(bb, pl, ld);
            let (lo, hi) = split(bb);
            match witness(bb, pl, ld) {
                Some(w) => {
                    let (flo, fhi) = check(&w, lo, hi, pl, ld).unwrap_or_else(|e| panic!("({bb},{pl},{ld}) violates {e}: {w:?}"));
                    assert_eq!(flo | (fhi << 16), native, "({bb},{pl},{ld}) welded next ≠ native");
                    n_ok += 1;
                }
                None => {
                    if bb == 0 {
                        assert_eq!(native, F_FEE, "({bb},{pl},{ld}) native must still clamp to the floor");
                    } else {
                        assert!(pl > crate::state_machine::MAX_PAYLOAD || ld > crate::state_machine::TOP_SIG_CLASS,
                            "({bb},{pl},{ld}) valid parent unexpectedly has no witness");
                    }
                    n_dom += 1;
                }
            }
        } } }
        assert!(n_ok > 2000, "grid too small: {n_ok}");
        eprintln!("in-domain {n_ok}, out-of-domain {n_dom}");
    }

    #[test]
    fn selector_slack_outside_range_has_no_witness() {
        assert!(witness(1000, 0, (1 << LD_BITS) - 1).is_none());
        let load = crate::state_machine::TOP_SIG_CLASS;
        let w = witness(1000, 0, load).expect("the maximum legal load fits the selector range");
        let (lo, hi) = check(&w, 1000, 0, 0, load).unwrap();
        assert_eq!(lo | (hi << 16), base_fee_next(1000, 0, load));
    }

    #[test]
    fn anchors() {
        let go = |bb, pl, ld| { let w = witness(bb, pl, ld).unwrap(); let (l, h) = split(bb); let (a, b) = check(&w, l, h, pl, ld).unwrap(); a | (b << 16) };
        assert_eq!(go(2, 0, 0), 2);
        assert_eq!(go(1000, TARGET_PAYLOAD, 0), 1000);
        assert_eq!(go(1000, 0, TARGET_LOAD), 1000);
        assert!(witness(0, 0, 0).is_none(), "bb = 0 below target is out of the provable domain");
        assert_eq!(base_fee_next(0, 0, 0), F_FEE, "...and native still clamps it to the floor");
        assert_eq!(go(1, 0, 0), 2);
        assert_eq!(go(1000, TARGET_PAYLOAD + 1, 0), 1001);
        assert_eq!(go(1000, 2 * TARGET_PAYLOAD, 0), 1125);
        assert_eq!(go(1000, 0, 2 * TARGET_LOAD), 1125);
        assert_eq!(go(1000, 0, 0), 875);
        assert_eq!(go(1000, TARGET_PAYLOAD - 1, 0), 999);
        assert_eq!(go(1000, 0, TARGET_LOAD - 1), 999);
        assert_eq!(go(1000, TARGET_PAYLOAD, 0), 1000);
        assert_eq!(go(1000, 0, TARGET_LOAD), 1000);
        assert_eq!(go(7, 0, 0), 6);
        assert_eq!(go(6, 0, 0), 5);
        assert_eq!(go(5, 0, 0), 4);
        assert_eq!(go(4, 0, 0), 3);
        assert_eq!(go(3, 0, 0), 2);
        assert_eq!(go(2, 0, 0), 2);
        assert_eq!(go(BASE_FEE_MAX, 2 * TARGET_PAYLOAD, 0), BASE_FEE_MAX);
        assert_eq!(go(BASE_FEE_MAX - 10, 0, 2 * TARGET_LOAD), BASE_FEE_MAX);
        assert_eq!(go(BASE_FEE_MAX - 1, TARGET_PAYLOAD + 1, 0), BASE_FEE_MAX);
        assert_eq!(go(BASE_FEE_MAX, TARGET_PAYLOAD, 0), BASE_FEE_MAX);
        assert_eq!(go(BASE_FEE_MAX, 0, 0), BASE_FEE_MAX - BASE_FEE_MAX / 8);
        assert!(witness(BASE_FEE_MAX - 10, 0, 2 * TARGET_LOAD).unwrap().cp);
        assert!(witness(BASE_FEE_MAX - 1, TARGET_PAYLOAD + 1, 0).unwrap().cp);
        assert!(!witness(BASE_FEE_MAX, TARGET_PAYLOAD, 0).unwrap().cp);
    }

    #[test]
    fn mutation_every_field_rejected() {
        let mut tried = 0usize;
        for &bb in BBS { for &pl in PLS { for &ld in LDS {
            let Some(w) = witness(bb, pl, ld) else { continue };
            let (lo, hi) = split(bb);
            let mutants: Vec<(&str, Witness)> = vec![
                ("sel", Witness { sel: !w.sel, ..w.clone() }),
                ("e+1", Witness { e: w.e + 1, ..w.clone() }),
                ("u+1", Witness { u: w.u + 1, ..w.clone() }),
                ("ge", Witness { ge: !w.ge, ..w.clone() }),
                ("eq", Witness { eq: !w.eq, ..w.clone() }),
                ("gt", Witness { gt: !w.gt, ..w.clone() }),
                ("a+1", Witness { a: w.a + 1, ..w.clone() }),
                ("delta+1", Witness { delta: w.delta + 1, ..w.clone() }),
                ("delta-1", Witness { delta: w.delta.wrapping_sub(1), ..w.clone() }),
                ("rem+1", Witness { rem: w.rem + 1, ..w.clone() }),
                ("e3+1", Witness { e3: w.e3 + 1, ..w.clone() }),
                ("dc0+1", Witness { dc: [w.dc[0] + 1, w.dc[1], w.dc[2]], ..w.clone() }),
                ("dz", Witness { dz: !w.dz, ..w.clone() }),
                ("e7+1", Witness { e7: w.e7 + 1, ..w.clone() }),
                ("raw+1", Witness { raw: w.raw + 1, ..w.clone() }),
                ("raw-1", Witness { raw: w.raw.wrapping_sub(1), ..w.clone() }),
                ("rc0+1", Witness { rc: [w.rc[0] + 1, w.rc[1], w.rc[2]], ..w.clone() }),
                ("fl", Witness { fl: !w.fl, ..w.clone() }),
                ("e8+1", Witness { e8: w.e8 + 1, ..w.clone() }),
                ("cp", Witness { cp: !w.cp, raw: w.raw ^ (1 << 32), ..w.clone() }),
            ];
            for (name, m) in mutants {
                match check(&m, lo, hi, pl, ld) {
                    Err(_) => {}
                    Ok(out) => {
                        let honest = check(&w, lo, hi, pl, ld).unwrap();
                        assert_eq!(out, honest, "({bb},{pl},{ld}) mutant `{name}` ACCEPTED with a different next: {m:?}");
                        panic!("({bb},{pl},{ld}) mutant `{name}` accepted (free witness): {m:?}");
                    }
                }
                tried += 1;
            }
        } } }
        assert!(tried > 10_000, "{tried}");
    }

    #[test]
    fn named_attacks_rejected() {
        let (bb, pl, ld) = (1000u64, TARGET_PAYLOAD, 0u64);
        let w = witness(bb, pl, ld).unwrap();
        let (lo, hi) = split(bb);
        let m = Witness { eq: false, gt: true, ..w.clone() };
        assert!(check(&m, lo, hi, pl, ld).is_err());
        let (bb, pl, ld) = (1000u64, TARGET_PAYLOAD + 1, 0u64);
        let w = witness(bb, pl, ld).unwrap();
        assert!(w.dz);
        let m = Witness { dz: false, e7: 0, ..w.clone() };
        assert_eq!(check(&m, lo, hi, pl, ld), Err("dz_nonzero"));
        let (bb, pl, ld) = (1u64, 0u64, 0u64);
        let w = witness(bb, pl, ld).unwrap();
        assert!(w.fl);
        let m = Witness { fl: false, e8: 0, ..w.clone() };
        let (lo1, hi1) = split(bb);
        assert_eq!(check(&m, lo1, hi1, pl, ld), Err("fl_ge2"));
        let (bb, pl, ld) = (1000u64, 0u64, 2 * TARGET_LOAD);
        let w = witness(bb, pl, ld).unwrap();
        let m = Witness { sel: true, ..w.clone() };
        assert_eq!(check(&m, lo, hi, pl, ld), Err("sel_cmp"));
        let m = Witness { cp: true, raw: w.raw | (1 << 32), ..w.clone() };
        assert_eq!(check(&m, lo, hi, pl, ld), Err("raw.limb3"));
        let (bb, pl, ld) = (BASE_FEE_MAX - 10, 0u64, 2 * TARGET_LOAD);
        let w = witness(bb, pl, ld).unwrap();
        assert!(w.cp);
        let (lo, hi) = split(bb);
        let m = Witness { cp: false, raw: w.raw & 0xFFFF_FFFF, ..w.clone() };
        assert_eq!(check(&m, lo, hi, pl, ld), Err("raw.limb3"));
    }
}
