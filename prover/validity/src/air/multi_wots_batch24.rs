//! Batched WOTS+ endpoint-verification AIR: verifies all CHAINS endpoints e_r = chain^{L-d_r}(sigma_r)
//! for n signatures in one trace, using one GROUP=256-row group per signature, and threads an
//! ends-set digest across groups so the public inputs are constant in n.
//! Per group, rows 0..132 verify the 133 endpoints and fold them (acc_0 = e_0,
//! acc_r = h2(acc_{r-1}, e_r)); the compress_pk owner then feeds the ends-set digest, which is welded
//! to multi_spend_owner24's ends-set so every derived owner is bound to a verified signature.
//! The same trace packs the 128 message digits into 16 words, checks the Winternitz checksum, and
//! folds each signature's message into a message-set digest that welds to the block's tx digests.
//! The per-signature kp_wots seed is a witnessed column.

use p3_matrix::Matrix;
use p3_field::AbstractField;
use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_matrix::dense::RowMajorMatrix;

use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, hash_two_n12, pend_out, perm_block, Consts24, Word12, N2, PB2, W2, ZERO12};
use crate::wots_w24::{chain_tweak, pk_tag, KpSeed, CHAINS, DOM_CHAIN, DOM_PK, KP, L};

const A0: usize = 0;
const P1: usize = A0 + N2;
const P2: usize = P1 + PB2;
const P3: usize = P2 + PB2;
const D0: usize = P3 + PB2;
const D1: usize = D0 + 1;
const E: usize = D1 + 1;
const LEFT: usize = E + N2;
const KPW: usize = LEFT + N2;
const BPERM: usize = KPW + KP;
const ESDL: usize = BPERM + PB2;
const ESDP: usize = ESDL + N2;
const WACC: usize = ESDP + PB2;
const WORD: usize = WACC + 1;
const TACC: usize = WORD + 1;
const MACC: usize = TACC + 1;
const MSP: usize = MACC + N2;
const MSDL: usize = MSP + PB2;
const MSDP: usize = MSDL + N2;
/// Column of the compress_pk output (the leaf pk), read by the XMSS seam in block_wots24.
pub const CPK: usize = MSDP + PB2;
/// Witness flag: 1 for a real welded spend, 0 for a class-padding no-op group.
pub const IS_REAL: usize = CPK + PB2;
/// Public alias of the IS_REAL column for extraction anchoring.
pub const IS_REAL_COL: usize = IS_REAL;
pub const WIDTH: usize = IS_REAL + 1;

/// Every named trace column paired with its offset, prefixed MB_ for global uniqueness.
pub const COLUMNS: &[(&str, usize)] = &[
    ("MB_A0", A0),
    ("MB_P1", P1),
    ("MB_P2", P2),
    ("MB_P3", P3),
    ("MB_D0", D0),
    ("MB_D1", D1),
    ("MB_E", E),
    ("MB_LEFT", LEFT),
    ("MB_KPW", KPW),
    ("MB_BPERM", BPERM),
    ("MB_ESDL", ESDL),
    ("MB_ESDP", ESDP),
    ("MB_WACC", WACC),
    ("MB_WORD", WORD),
    ("MB_TACC", TACC),
    ("MB_MACC", MACC),
    ("MB_MSP", MSP),
    ("MB_MSDL", MSDL),
    ("MB_MSDP", MSDP),
    ("MB_CPK", CPK),
    ("MB_IS_REAL", IS_REAL),
    ("MB_WIDTH", WIDTH),
];
/// Base column of every Poseidon2 compression block this AIR emits.
pub const PERM_BASES: &[usize] = &[P1, P2, P3, BPERM, ESDP, MSP, MSDP, CPK];
/// Checksum accumulator column, exported for trace-corruption tests.
pub const TACC_COL: usize = TACC;
pub const D0_COL: usize = D0;
pub const D1_COL: usize = D1;
pub const E_COL: usize = E;
pub const LEFT_COL: usize = LEFT;
pub const KPW_COL: usize = KPW;
pub const WACC_COL: usize = WACC;
pub const WORD_COL: usize = WORD;
pub const MACC_COL: usize = MACC;
pub const BPERM_COL: usize = BPERM;
pub const MSP_COL: usize = MSP;
pub const MSDL_COL: usize = MSDL;
#[inline] fn bout(i: usize) -> usize { BPERM + pend_out(i) }
#[inline] fn cpk_out(i: usize) -> usize { CPK + pend_out(i) }
#[inline] fn esd_out(i: usize) -> usize { ESDP + pend_out(i) }
#[inline] fn ms_out(i: usize) -> usize { MSP + pend_out(i) }
#[inline] fn msd_out(i: usize) -> usize { MSDP + pend_out(i) }

pub const GROUP: usize = 256;
pub const LAST_CHAIN: usize = CHAINS - 1;
pub const NMSG: usize = 128;
pub const PER_WORD: usize = 8;
const NWORD: usize = 16;
const CS_TOTAL: u64 = NMSG as u64 * (L as u64);
fn pow4(k: usize) -> u64 { 4u64.pow(k as u32) }

const PCHIDX: usize = 0;
const PSFIRST: usize = 1;
const PSADV: usize = 2;
const PSLAST: usize = 3;
const PESDBIND: usize = 4;
const PWSTART: usize = 5;
const PWADV: usize = 6;
const PWCOEF: usize = 7;
const PTCOEF: usize = 8;
const PWEND: usize = 9;
const PMSGDONE: usize = 10;
const PMSDBIND: usize = 11;
const PGLINK: usize = 12;
pub const PRE: usize = 13;

fn tweaked(a: &Word12, kp: &KpSeed, chain_i: u32, step_pos: u32) -> [F; W2] {
    let mut s = [F::zero(); W2];
    s[..N2].copy_from_slice(a);
    s[N2..].copy_from_slice(&chain_tweak(kp, chain_i, step_pos));
    s
}

/// Native ends-set digest over all groups, each treated as real.
pub fn ends_set_digest(c: &Consts24, sigmas_per_sig: &[[Word12; CHAINS]], digits_per_sig: &[[u32; CHAINS]], kps: &[KpSeed]) -> Word12 {
    ends_set_digest_nreal(c, sigmas_per_sig, digits_per_sig, kps, sigmas_per_sig.len())
}

/// Native ends-set digest folding only the first n_real groups.
pub fn ends_set_digest_nreal(c: &Consts24, sigmas_per_sig: &[[Word12; CHAINS]], digits_per_sig: &[[u32; CHAINS]], kps: &[KpSeed], n_real: usize) -> Word12 {
    let mut esd = ZERO12;
    for g in 0..n_real {
        let mut acc = ZERO12;
        for r in 0..CHAINS {
            let e = crate::wots_w24::endpoint(c, &sigmas_per_sig[g][r], digits_per_sig[g][r], &kps[g], r as u32);
            acc = if r == 0 { e } else { hash_two_n12(c, &acc, &e) };
        }
        let owner = hash_two_n12(c, &acc, &pk_tag(&kps[g]));
        esd = hash_two_n12(c, &esd, &owner);
    }
    esd
}

fn word_of(digits: &[u32; CHAINS], w: usize) -> u64 {
    (0..PER_WORD).map(|k| digits[w * PER_WORD + k] as u64 * pow4(k)).sum()
}

/// Per-signature message: sponge-absorb of its 16 packed digit words.
pub fn sig_message(c: &Consts24, digits: &[u32; CHAINS]) -> Word12 {
    let mut macc = ZERO12;
    for w in 0..NWORD {
        let mut word = [F::zero(); N2]; word[0] = F::new(word_of(digits, w) as u32);
        macc = hash_two_n12(c, &macc, &word);
    }
    macc
}

/// Native message-set digest over every signature's message.
pub fn message_set_digest(c: &Consts24, digits_per_sig: &[[u32; CHAINS]]) -> Word12 {
    message_set_digest_nreal(c, digits_per_sig, digits_per_sig.len())
}

/// Message-set digest folding only the first n_real groups.
pub fn message_set_digest_nreal(c: &Consts24, digits_per_sig: &[[u32; CHAINS]], n_real: usize) -> Word12 {
    let mut msd = ZERO12;
    for digits in digits_per_sig.iter().take(n_real) { msd = hash_two_n12(c, &msd, &sig_message(c, digits)); }
    msd
}

/// Block-side message-set digest from per-spend tx digest seeds.
pub fn tx_message_set_digest(c: &Consts24, tx_seeds: &[Word12]) -> Word12 {
    let mut msd = ZERO12;
    for seed in tx_seeds {
        msd = hash_two_n12(c, &msd, &tx_message(c, seed));
    }
    msd
}

/// Message committed by a signature over the tx digest seed.
pub fn tx_message(c: &Consts24, seed: &Word12) -> Word12 {
    let words = crate::digest_w24::expand_seed_to_message(c, seed);
    let mut macc = ZERO12;
    for w in 0..NWORD {
        let mut word = [F::zero(); N2];
        word[0] = words[w];
        macc = hash_two_n12(c, &macc, &word);
    }
    macc
}

/// Builds the batch trace with every group real.
pub fn build_trace(c: &Consts24, sigmas_per_sig: &[[Word12; CHAINS]], digits_per_sig: &[[u32; CHAINS]], kps: &[KpSeed]) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_trace_nreal(c, sigmas_per_sig, digits_per_sig, kps, sigmas_per_sig.len())
}

/// Builds the batch trace where only the first n_real groups are real; the rest fold as identity.
#[allow(clippy::needless_range_loop)]
pub fn build_trace_nreal(c: &Consts24, sigmas_per_sig: &[[Word12; CHAINS]], digits_per_sig: &[[u32; CHAINS]], kps: &[KpSeed], n_real: usize) -> (RowMajorMatrix<F>, Word12, Word12) {
    let n = sigmas_per_sig.len();
    debug_assert!(n_real <= n, "n_real must not exceed the group count");
    let rows = (n * GROUP).next_power_of_two();
    let mut v = vec![F::zero(); rows * WIDTH];
    let zk: KpSeed = [F::zero(); KP];

    let mut ends_digest_g = vec![ZERO12; n];
    let mut message_g = vec![ZERO12; n];
    for g in 0..n {
        let base = g * GROUP;
        let mut acc = ZERO12;
        let mut wacc: u64 = 0;
        let mut tacc: u64 = 0;
        let mut macc: Word12 = ZERO12;
        for local in 0..GROUP {
            let chain = local < CHAINS;
            let r = if chain { local } else { 0 };
            let d = if chain { digits_per_sig[g][r] as usize } else { 0 };
            debug_assert!(d <= L);
            let a0 = if chain { sigmas_per_sig[g][r] } else { ZERO12 };
            let kp = if chain { &kps[g] } else { &zk };
            let ci = r as u32;
            let (p1, a1) = perm_block(c, &tweaked(&a0, kp, ci, d as u32));
            let (p2, a2) = perm_block(c, &tweaked(&a1, kp, ci, d as u32 + 1));
            let (p3, a3) = perm_block(c, &tweaked(&a2, kp, ci, d as u32 + 2));
            let e = [a3, a2, a1, a0][d];
            let b = (base + local) * WIDTH;
            v[b + IS_REAL] = F::from_bool(g < n_real);
            v[b + A0..b + A0 + N2].copy_from_slice(&a0);
            v[b + P1..b + P1 + PB2].copy_from_slice(&p1);
            v[b + P2..b + P2 + PB2].copy_from_slice(&p2);
            v[b + P3..b + P3 + PB2].copy_from_slice(&p3);
            v[b + D0] = F::from_bool(d & 1 == 1);
            v[b + D1] = F::from_bool((d >> 1) & 1 == 1);
            v[b + E..b + E + N2].copy_from_slice(&e);
            v[b + KPW..b + KPW + KP].copy_from_slice(kp);
            let left = if local == 0 { ZERO12 } else { acc };
            v[b + LEFT..b + LEFT + N2].copy_from_slice(&left);
            let mut bin = [F::zero(); W2]; bin[..N2].copy_from_slice(&left); bin[N2..].copy_from_slice(&e);
            let (bperm_cols, bperm_out) = perm_block(c, &bin);
            v[b + BPERM..b + BPERM + PB2].copy_from_slice(&bperm_cols);
            let tag = pk_tag(kp);
            let mut cin = [F::zero(); W2]; cin[..N2].copy_from_slice(&bperm_out); cin[N2..].copy_from_slice(&tag);
            v[b + CPK..b + CPK + PB2].copy_from_slice(&perm_block(c, &cin).0);
            if chain { acc = if local == 0 { e } else { hash_two_n12(c, &acc, &e) }; }
            if local == LAST_CHAIN { ends_digest_g[g] = hash_two_n12(c, &acc, &tag); }

            v[b + WACC] = F::new(wacc as u32);
            v[b + TACC] = F::new(tacc as u32);
            v[b + MACC..b + MACC + N2].copy_from_slice(&macc);
            let pwcoef = if local < NMSG { pow4(local % PER_WORD) } else { 0 };
            let word_val = wacc + d as u64 * pwcoef;
            v[b + WORD] = F::new(word_val as u32);
            let mut word = [F::zero(); N2]; word[0] = F::new(word_val as u32);
            let mut min = [F::zero(); W2]; min[..N2].copy_from_slice(&macc); min[N2..].copy_from_slice(&word);
            let (mpb, mout) = perm_block(c, &min);
            v[b + MSP..b + MSP + PB2].copy_from_slice(&mpb);
            if local < NMSG {
                if local % PER_WORD == PER_WORD - 1 {
                    macc = mout;
                    wacc = 0;
                    if local == NMSG - 1 { message_g[g] = mout; }
                } else {
                    wacc = word_val;
                }
            }
            if chain {
                let tcoef = if local < NMSG { 1u64 } else { pow4(local - NMSG) };
                tacc += d as u64 * tcoef;
            }
        }
    }
    for r in (n * GROUP)..rows {
        let b = r * WIDTH;
        let (p1, a1) = perm_block(c, &tweaked(&ZERO12, &zk, 0, 0));
        let (p2, a2) = perm_block(c, &tweaked(&a1, &zk, 0, 1));
        let (p3, a3) = perm_block(c, &tweaked(&a2, &zk, 0, 2));
        v[b + P1..b + P1 + PB2].copy_from_slice(&p1);
        v[b + P2..b + P2 + PB2].copy_from_slice(&p2);
        v[b + P3..b + P3 + PB2].copy_from_slice(&p3);
        v[b + E..b + E + N2].copy_from_slice(&a3);
        let mut bin = [F::zero(); W2]; bin[N2..].copy_from_slice(&a3);
        let (bperm_cols, bperm_out) = perm_block(c, &bin);
        v[b + BPERM..b + BPERM + PB2].copy_from_slice(&bperm_cols);
        let tag = pk_tag(&zk);
        let mut cin = [F::zero(); W2]; cin[..N2].copy_from_slice(&bperm_out); cin[N2..].copy_from_slice(&tag);
        v[b + CPK..b + CPK + PB2].copy_from_slice(&perm_block(c, &cin).0);
        v[b + MSP..b + MSP + PB2].copy_from_slice(&perm_block(c, &[F::zero(); W2]).0);
    }

    let mut esd = ZERO12;
    let mut msd = ZERO12;
    for r in 0..rows {
        let b = r * WIDTH;
        let local = r % GROUP; let g = r / GROUP; let real = g < n_real;
        v[b + ESDL..b + ESDL + N2].copy_from_slice(&esd);
        let ed: Word12 = core::array::from_fn(|i| v[b + cpk_out(i)]);
        let mut ei = [F::zero(); W2]; ei[..N2].copy_from_slice(&esd); ei[N2..].copy_from_slice(&ed);
        v[b + ESDP..b + ESDP + PB2].copy_from_slice(&perm_block(c, &ei).0);
        if local == LAST_CHAIN && real { esd = hash_two_n12(c, &esd, &ends_digest_g[g]); }
        v[b + MSDL..b + MSDL + N2].copy_from_slice(&msd);
        let msg: Word12 = core::array::from_fn(|i| v[b + ms_out(i)]);
        let mut mi = [F::zero(); W2]; mi[..N2].copy_from_slice(&msd); mi[N2..].copy_from_slice(&msg);
        v[b + MSDP..b + MSDP + PB2].copy_from_slice(&perm_block(c, &mi).0);
        if local == NMSG - 1 && real { msd = hash_two_n12(c, &msd, &message_g[g]); }
    }
    (RowMajorMatrix::new(v, WIDTH), esd, msd)
}

/// Public inputs: ends_set_digest(12) || message_set_digest(12).
pub fn public_inputs(esd: &Word12, msd: &Word12) -> Vec<F> { esd.iter().chain(msd.iter()).copied().collect() }

pub struct MultiWotsBatchAir { pub c: Consts24, pub n: usize }

impl BaseAir<F> for MultiWotsBatchAir {
    fn width(&self) -> usize { WIDTH }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let rows = (self.n * GROUP).next_power_of_two();
        let mut v = vec![F::zero(); rows * PRE];
        for g in 0..self.n {
            let base = g * GROUP;
            for local in 0..CHAINS { v[(base + local) * PRE + PCHIDX] = F::new(local as u32); }
            v[base * PRE + PSFIRST] = F::one();
            for local in 1..LAST_CHAIN { v[(base + local) * PRE + PSADV] = F::one(); }
            v[(base + LAST_CHAIN) * PRE + PSLAST] = F::one();
            for local in 0..(GROUP - 1) { v[(base + local) * PRE + PGLINK] = F::one(); }
            for local in 0..NMSG {
                let k = local % PER_WORD;
                v[(base + local) * PRE + PWCOEF] = F::new(pow4(k) as u32);
                if k == 0 { v[(base + local) * PRE + PWSTART] = F::one(); }
                if k == PER_WORD - 1 { v[(base + local) * PRE + PWEND] = F::one(); }
                else { v[(base + local) * PRE + PWADV] = F::one(); }
            }
            for local in 0..NMSG { v[(base + local) * PRE + PTCOEF] = F::one(); }
            for local in NMSG..CHAINS { v[(base + local) * PRE + PTCOEF] = F::new(pow4(local - NMSG) as u32); }
            v[(base + NMSG - 1) * PRE + PMSGDONE] = F::one();
        }
        v[((self.n - 1) * GROUP + LAST_CHAIN) * PRE + PESDBIND] = F::one();
        v[((self.n - 1) * GROUP + NMSG - 1) * PRE + PMSDBIND] = F::one();
        Some(RowMajorMatrix::new(v, PRE))
    }
}

impl<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder> Air<AB> for MultiWotsBatchAir {
    fn eval(&self, builder: &mut AB) {
        let esd_target: Vec<AB::Expr> = (0..N2).map(|i| builder.public_values()[i].into()).collect();
        let msd_target: Vec<AB::Expr> = (0..N2).map(|i| builder.public_values()[N2 + i].into()).collect();
        eval_embedded(builder, &self.c, self.n, 0, 0, Some(&esd_target), &msd_target);
    }
}

/// Evaluates the full constraint set at given column and preprocessed offsets, with digest targets.
#[allow(clippy::too_many_arguments)]
pub fn eval_embedded<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder>(
    builder: &mut AB, c: &Consts24, n: usize, co: usize, po: usize,
    esd_target: Option<&[AB::Expr]>, msd_target: &[AB::Expr],
) {
        let _ = n;
        let main = builder.main();
        let local = main.row_slice(0);
        let next = main.row_slice(1);
        let (chidx, sfirst, sadv, slast, esdbind, pwstart, pwadv, pwcoef, ptcoef, pwend, msgdone, msdbind, glink) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            let e = |i: usize| -> AB::Expr { s[po + i].into() };
            (e(PCHIDX), e(PSFIRST), e(PSADV), e(PSLAST), e(PESDBIND),
             e(PWSTART), e(PWADV), e(PWCOEF), e(PTCOEF), e(PWEND), e(PMSGDONE), e(PMSDBIND), e(PGLINK))
        };
        let esd_pi = |i: usize| esd_target.map(|t| t[i].clone());
        let msd_pi = |i: usize| msd_target[i].clone();
        let l = |i: usize| -> AB::Expr { local[co + i].into() };
        let one = AB::Expr::one();

        let a0: [AB::Expr; N2] = core::array::from_fn(|i| l(A0 + i));
        let dom = AB::Expr::from(F::new(DOM_CHAIN));
        let inp = |a: &[AB::Expr; N2], pos: AB::Expr| -> [AB::Expr; W2] {
            core::array::from_fn(|i| {
                if i < N2 { a[i].clone() }
                else if i == N2 { dom.clone() }
                else if i == N2 + 1 { chidx.clone() }
                else if i == N2 + 2 { pos.clone() }
                else if i < N2 + 3 + KP { l(KPW + (i - (N2 + 3))) }
                else { AB::Expr::zero() }
            })
        };
        let d0 = l(D0); let d1 = l(D1);
        let d_val = d0.clone() + d1.clone() * AB::Expr::two();
        let a1 = emit_perm(builder, c, inp(&a0, d_val.clone()), P1, &l);
        let a2 = emit_perm(builder, c, inp(&a1, d_val.clone() + one.clone()), P2, &l);
        let a3 = emit_perm(builder, c, inp(&a2, d_val.clone() + AB::Expr::two()), P3, &l);
        builder.assert_zero(d0.clone() * (d0.clone() - one.clone()));
        builder.assert_zero(d1.clone() * (d1.clone() - one.clone()));
        let s0 = (one.clone() - d0.clone()) * (one.clone() - d1.clone());
        let s1 = d0.clone() * (one.clone() - d1.clone());
        let s2 = (one.clone() - d0.clone()) * d1.clone();
        let s3 = d0.clone() * d1.clone();
        for i in 0..N2 {
            let sel = s0.clone() * a3[i].clone() + s1.clone() * a2[i].clone() + s2.clone() * a1[i].clone() + s3.clone() * a0[i].clone();
            builder.assert_zero(l(E + i) - sel);
        }

        let bin: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(LEFT + i) } else { l(E + (i - N2)) });
        let _ = emit_perm(builder, c, bin, BPERM, &l);
        let dom_pk = AB::Expr::from(F::new(DOM_PK));
        let cin: [AB::Expr; W2] = core::array::from_fn(|i| {
            if i < N2 { l(bout(i)) }
            else if i == N2 { dom_pk.clone() }
            else if i < N2 + 1 + KP { l(KPW + (i - N2 - 1)) }
            else { AB::Expr::zero() }
        });
        let _ = emit_perm(builder, c, cin, CPK, &l);
        let ein: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(ESDL + i) } else { l(cpk_out(i - N2)) });
        let _ = emit_perm(builder, c, ein, ESDP, &l);
        let ir = l(IS_REAL);
        builder.assert_zero(ir.clone() * (ir.clone() - one.clone()));
        // IS_REAL must be constant within a group: the message, ends and root folds read it at different rows,
        // and without this link a prover could pair one spend's owner with another's message.
        builder.when_transition().assert_zero(glink.clone() * (next[co + IS_REAL].into() - ir.clone()));
        let kplink = sfirst.clone() + sadv.clone();
        for i in 0..KP {
            // kp_wots must be constant across a group's chain rows: the wire carries one kp per key,
            // so a free per-row witness would make the circuit more permissive than the wire format.
            builder.when_transition().assert_zero(kplink.clone() * (next[co + KPW + i].into() - l(KPW + i)));
        }
        for i in 0..N2 {
            builder.when_transition().assert_zero(sfirst.clone() * (next[co + LEFT + i].into() - l(E + i)));
            builder.when_transition().assert_zero(sadv.clone() * (next[co + LEFT + i].into() - l(bout(i))));
            let cond = ir.clone() * l(esd_out(i)) + (one.clone() - ir.clone()) * l(ESDL + i);
            builder.when_first_row().assert_zero(l(ESDL + i));
            builder.when_transition().assert_zero(slast.clone() * (next[co + ESDL + i].into() - cond.clone()));
            builder.when_transition().assert_zero((one.clone() - slast.clone()) * (next[co + ESDL + i].into() - l(ESDL + i)));
            if let Some(pi) = esd_pi(i) {
                builder.assert_zero(esdbind.clone() * (cond - pi));
            }
        }

        builder.assert_zero(pwend.clone() * (l(WORD) - l(WACC) - d_val.clone() * pwcoef.clone()));
        let msin: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(MACC + i) } else if i == N2 { l(WORD) } else { AB::Expr::zero() });
        let _ = emit_perm(builder, c, msin, MSP, &l);
        let mdin: [AB::Expr; W2] = core::array::from_fn(|i| if i < N2 { l(MSDL + i) } else { l(ms_out(i - N2)) });
        let _ = emit_perm(builder, c, mdin, MSDP, &l);

        builder.assert_zero(pwstart.clone() * l(WACC));
        builder.when_transition().assert_zero(pwadv.clone() * (next[co + WACC].into() - l(WACC) - d_val.clone() * pwcoef.clone()));
        builder.assert_zero(sfirst.clone() * l(TACC));
        builder.when_transition().assert_zero((sfirst.clone() + sadv.clone()) * (next[co + TACC].into() - l(TACC) - d_val.clone() * ptcoef.clone()));
        builder.assert_zero(slast.clone() * (l(TACC) + d_val.clone() * ptcoef.clone() - AB::Expr::from(F::new(CS_TOTAL as u32))));

        for i in 0..N2 {
            builder.assert_zero(sfirst.clone() * l(MACC + i));
            builder.when_transition().assert_zero(pwend.clone() * (next[co + MACC + i].into() - l(ms_out(i))));
            builder.when_transition().assert_zero(pwadv.clone() * (next[co + MACC + i].into() - l(MACC + i)));
            let mcond = ir.clone() * l(msd_out(i)) + (one.clone() - ir.clone()) * l(MSDL + i);
            builder.when_first_row().assert_zero(l(MSDL + i));
            builder.when_transition().assert_zero(msgdone.clone() * (next[co + MSDL + i].into() - mcond.clone()));
            builder.when_transition().assert_zero((one.clone() - msgdone.clone()) * (next[co + MSDL + i].into() - l(MSDL + i)));
            builder.assert_zero(msdbind.clone() * (mcond - msd_pi(i)));
        }
}
