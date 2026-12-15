//! Differential test: the Lean model against the Rust builder's actual trace columns.
//! Theorems about a model only matter if the model matches the code. formal/drivers/Differential.lean emits
//! the computable Lean models over generated corpora; this test builds the real trace with
//! block_tx24::build_trace on the same inputs and asserts the columns equal the Lean values.
//! Three seams are compared: grouping (derived tx-start words and tx index over all op streams of
//! length 1..8), the floor borrow, and the conservation borrow. The borrow forms are hand-normalized
//! restatements that a text guard cannot check, so a counterexample here catches a semantic slip.
//! Skips without a Lean toolchain unless LEAN_REQUIRED=1, which makes it fail. Use --release.

use p3_field::PrimeField32 as _;
use specie_prover::air::block_tx24 as block;
use specie_prover::air::block_tx24::{
    Op, Seg, ANYDEL_COL, CB1_COL, CB2_COL, CDHI_COL, CDLO_COL, DEL_COL, FDLO_COL, FEE_HI_COL,
    FEE_LO_COL, HASNEXT_COL, INS_COL, ISACT_COL, MAT_COL, OUT_COL, PREVDEL_COL, PREVOUT_COL,
    SEC_HI_COL, SEC_LO_COL,
    BFN_EQ_COL, BFN_GE_COL, BFN_LD_COL, BFN_PL_COL, BFN_SEL_COL, INO_COL, SCB2_COL, SLKTX_COL,
    SLOCKW_COL, SREGW_COL, SRELW_COL, SRGTX_COL, STXEW_COL, STXSW_COL, TXIDX_COL, WIDTH,
};
use specie_prover::poseidon2::F;
use specie_prover::poseidon2_w24::Consts24;
use std::process::Command;

fn seg(op: Op, amount: u64) -> Seg {
    Seg { op, amount, owner: [F::default(); 12], salt: [F::default(); 12] }
}
fn bits16(vals: &[F], base: usize) -> u64 {
    (0..16).map(|k| (vals[base + k].as_canonical_u32() as u64) << k).sum()
}

#[test]
fn model_matches_builder_columns() {
    let formal_dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../formal");
    let lean = format!("{}/.elan/bin/lake", std::env::var("HOME").unwrap_or_default());
    let out = Command::new(&lean)
        .args(["env", "lean", "--run", "drivers/Differential.lean"])
        .current_dir(formal_dir)
        .output();
    let out = match out {
        Ok(o) if o.status.success() => o.stdout,
        other => {
            let detail = match &other {
                Ok(o) => format!(
                    "lake exited with {:?}; stderr: {}",
                    o.status,
                    String::from_utf8_lossy(&o.stderr).trim()
                ),
                Err(e) => format!("could not launch {lean}: {e}"),
            };
            if std::env::var("LEAN_REQUIRED").ok().as_deref() == Some("1") {
                panic!("LEAN_REQUIRED=1 but the Lean model did not run -- {detail}");
            }
            eprintln!("SKIP: Lean toolchain unavailable ({detail}); differential not run");
            return;
        }
    };
    let text = String::from_utf8(out).expect("lean output utf8");

    let depth = 2usize;
    let h = depth + 2;
    let c = Consts24::frozen();
    let (mut g, mut f, mut cc, mut n, mut w) = (0usize, 0usize, 0usize, 0usize, 0usize);

    for line in text.lines() {
        let t: Vec<&str> = line.split_whitespace().collect();
        match t.first().copied() {
            Some("FLOOR") => {
                assert_eq!(t[1].parse::<u64>().unwrap(), specie_prover::state_machine::FLOOR, "FLOOR drift");
            }
            Some("SECBPS") => {
                assert_eq!(
                    t[1].parse::<u64>().unwrap(),
                    specie_prover::state_machine::sec_fee_bps(0),
                    "SEC_BPS drift (Lean paraphrase vs sec_fee_bps(0))"
                );
            }
            Some("G") => {
                let (ops_s, stx_s, txi_s) = (t[1], t[2], t[3]);
                let (del_s, ins_s, pde_s) = (t[4], t[5], t[6]);
                let (out_s, any_s, pout_s, hnx_s, stxe_s) = (t[7], t[8], t[9], t[10], t[11]);
                let (act_s, off_s) = (t[12], t[13]);
                let segs: Vec<Seg> = ops_s
                    .chars()
                    .map(|ch| seg(if ch == 'D' { Op::InputDelete } else { Op::OutputInsert }, 0))
                    .collect();
                let exp_stx: Vec<u32> = stx_s.chars().map(|ch| (ch == '1') as u32).collect();
                let exp_txi: Vec<u32> = txi_s.split(',').map(|s| s.parse().unwrap()).collect();
                let bits = |z: &str| -> Vec<u32> { z.chars().map(|ch| (ch == '1') as u32).collect() };
                let (exp_del, exp_ins, exp_pde) = (bits(del_s), bits(ins_s), bits(pde_s));
                let (exp_out, exp_any, exp_pout) = (bits(out_s), bits(any_s), bits(pout_s));
                let (exp_hnx, exp_stxe) = (bits(hnx_s), bits(stxe_s));
                let (exp_act, exp_off) = (bits(act_s), bits(off_s));
                assert_eq!(exp_act.len(), segs.len(), "ISACT width ops={ops_s}");
                assert_eq!(exp_off.len(), segs.len(), "off-class width ops={ops_s}");
                for (what, v) in [("OUT", &exp_out), ("ANYDEL", &exp_any), ("PREVOUT", &exp_pout),
                                  ("HASNEXT", &exp_hnx), ("STXEW", &exp_stxe)] {
                    assert_eq!(v.len(), segs.len(), "{what} width ops={ops_s}");
                }
                assert_eq!(exp_del.len(), segs.len(), "DEL width ops={ops_s}");
                assert_eq!(exp_ins.len(), segs.len(), "INS width ops={ops_s}");
                assert_eq!(exp_pde.len(), segs.len(), "PREVDEL width ops={ops_s}");
                let (trace, _, _) = block::build_trace(&c, depth, 0, &segs);
                for si in 0..segs.len() {
                    let base = si * h * WIDTH;
                    assert_eq!(trace.values[base + STXSW_COL].as_canonical_u32(), exp_stx[si], "STXSW ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + TXIDX_COL].as_canonical_u32(), exp_txi[si], "TXIDX ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + DEL_COL].as_canonical_u32(), exp_del[si], "DEL ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + INS_COL].as_canonical_u32(), exp_ins[si], "INS ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + PREVDEL_COL].as_canonical_u32(), exp_pde[si], "PREVDEL ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + OUT_COL].as_canonical_u32(), exp_out[si], "OUT ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + ANYDEL_COL].as_canonical_u32(), exp_any[si], "ANYDEL ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + PREVOUT_COL].as_canonical_u32(), exp_pout[si], "PREVOUT ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + HASNEXT_COL].as_canonical_u32(), exp_hnx[si], "HASNEXT ops={ops_s} seg={si}");
                    assert_eq!(trace.values[base + ISACT_COL].as_canonical_u32(), exp_act[si], "ISACT ops={ops_s} seg={si}");
                    for (what, col) in [("MAT", MAT_COL), ("SCB2", SCB2_COL), ("SLOCKW", SLOCKW_COL),
                                        ("SRELW", SRELW_COL), ("SREGW", SREGW_COL),
                                        ("SLKTX", SLKTX_COL), ("SRGTX", SRGTX_COL)] {
                        assert_eq!(trace.values[base + col].as_canonical_u32(), exp_off[si],
                                   "{what} ops={ops_s} seg={si}");
                    }
                    let last = (si * h + h - 1) * WIDTH;
                    assert_eq!(trace.values[last + STXEW_COL].as_canonical_u32(), exp_stxe[si], "STXEW ops={ops_s} seg={si}");
                }
                g += 1;
            }
            Some("TP") => {
                assert_eq!(t[1].parse::<u64>().unwrap(), specie_prover::state_machine::TARGET_PAYLOAD,
                           "TARGET_PAYLOAD drift (Lean model vs consensus)");
            }
            Some("TL") => {
                assert_eq!(t[1].parse::<u64>().unwrap(), specie_prover::state_machine::TARGET_LOAD,
                           "TARGET_LOAD drift (Lean model vs consensus)");
            }
            Some("DEN") => {
                assert_eq!(t[1].parse::<u64>().unwrap(),
                           specie_prover::state_machine::BASE_FEE_MAX_CHANGE_DENOM,
                           "BASE_FEE_MAX_CHANGE_DENOM drift (Lean model vs consensus)");
            }
            Some("W") => {
                let (bb, pl, ld): (u64, u64, u64) =
                    (t[1].parse().unwrap(), t[2].parse().unwrap(), t[3].parse().unwrap());
                let bits = |z: &str| -> Vec<u32> { z.chars().map(|ch| (ch == '1') as u32).collect() };
                let (exp_pl, exp_ld) = (bits(t[4]), bits(t[5]));
                assert_eq!(exp_pl.len(), 29, "BFN_PL width bb={bb} pl={pl} ld={ld}");
                assert_eq!(exp_ld.len(), 14, "BFN_LD width bb={bb} pl={pl} ld={ld}");
                let (e_sel, e_ge, e_eq): (u32, u32, u32) =
                    (t[6].parse().unwrap(), t[7].parse().unwrap(), t[8].parse().unwrap());
                let segs = vec![seg(Op::OutputInsert, 0)];
                let prev = block::set_trace_parent_triple(bb, pl, ld);
                let (trace, _, _) = block::build_trace(&c, depth, 0, &segs);
                block::set_trace_parent_triple(prev.0, prev.1, prev.2);
                let b = (segs.len() * h - 1) * WIDTH;
                for k in 0..29 {
                    assert_eq!(trace.values[b + BFN_PL_COL + k].as_canonical_u32(), exp_pl[k],
                               "BFN_PL bit {k} bb={bb} pl={pl} ld={ld}");
                }
                for k in 0..14 {
                    assert_eq!(trace.values[b + BFN_LD_COL + k].as_canonical_u32(), exp_ld[k],
                               "BFN_LD bit {k} bb={bb} pl={pl} ld={ld}");
                }
                assert_eq!(trace.values[b + BFN_SEL_COL].as_canonical_u32(), e_sel,
                           "BFN_SEL bb={bb} pl={pl} ld={ld}");
                assert_eq!(trace.values[b + BFN_GE_COL].as_canonical_u32(), e_ge,
                           "BFN_GE bb={bb} pl={pl} ld={ld}");
                assert_eq!(trace.values[b + BFN_EQ_COL].as_canonical_u32(), e_eq,
                           "BFN_EQ bb={bb} pl={pl} ld={ld}");
                w += 1;
            }
            Some("N") => {
                let ops_s = t[1];
                let a: u64 = t[2].parse().unwrap();
                let segs: Vec<Seg> = ops_s
                    .chars()
                    .enumerate()
                    .map(|(i, ch)| seg(if ch == 'D' { Op::InputDelete } else { Op::OutputInsert },
                                       a + i as u64))
                    .collect();
                let nums = |z: &str| -> Vec<u64> { z.split(',').map(|x| x.parse().unwrap()).collect() };
                let (exp_lo, exp_hi) = (nums(t[3]), nums(t[4]));
                assert_eq!(exp_lo.len(), segs.len(), "INO lo width ops={ops_s} a={a}");
                assert_eq!(exp_hi.len(), segs.len(), "INO hi width ops={ops_s} a={a}");
                let (trace, _, _) = block::build_trace(&c, depth, 0, &segs);
                for si in 0..segs.len() {
                    let base = si * h * WIDTH;
                    assert_eq!(trace.values[base + INO_COL].as_canonical_u32() as u64, exp_lo[si],
                               "INO[0] ops={ops_s} a={a} seg={si}");
                    assert_eq!(trace.values[base + INO_COL + 1].as_canonical_u32() as u64, exp_hi[si],
                               "INO[1] ops={ops_s} a={a} seg={si}");
                }
                n += 1;
            }
            Some("F") => {
                let amount: u64 = t[1].parse().unwrap();
                let (edlo, edhi, ecb1, ecb2): (u64, u64, u32, u32) =
                    (t[2].parse().unwrap(), t[3].parse().unwrap(), t[4].parse().unwrap(), t[5].parse().unwrap());
                let segs = vec![seg(Op::InputDelete, 0), seg(Op::OutputInsert, amount), seg(Op::OutputInsert, 1)];
                let (trace, _, _) = block::build_trace(&c, depth, 0, &segs);
                let b = 1 * h * WIDTH;
                assert_eq!(bits16(&trace.values, b + CDLO_COL), edlo, "FLOOR dlo amount={amount}");
                assert_eq!(bits16(&trace.values, b + CDHI_COL), edhi, "FLOOR dhi amount={amount}");
                assert_eq!(trace.values[b + CB1_COL].as_canonical_u32(), ecb1, "FLOOR cb1 amount={amount}");
                assert_eq!(trace.values[b + CB2_COL].as_canonical_u32(), ecb2, "FLOOR cb2 amount={amount}");
                f += 1;
            }
            Some("C") => {
                let a_in: u64 = t[1].parse().unwrap();
                let a_out: u64 = t[2].parse().unwrap();
                let (efl, efh, efd): (u32, u32, u64) =
                    (t[3].parse().unwrap(), t[4].parse().unwrap(), t[5].parse().unwrap());
                let segs = vec![seg(Op::InputDelete, a_in), seg(Op::OutputInsert, a_out)];
                let (trace, _, _) = block::build_trace(&c, depth, 0, &segs);
                let b = (1 * h + h - 1) * WIDTH;
                assert_eq!(trace.values[b + FEE_LO_COL].as_canonical_u32(), efl, "cons fee_lo in={a_in} out={a_out}");
                assert_eq!(trace.values[b + FEE_HI_COL].as_canonical_u32(), efh, "cons fee_hi in={a_in} out={a_out}");
                assert_eq!(bits16(&trace.values, b + FDLO_COL), efd, "cons fdlo in={a_in} out={a_out}");
                let (esl, esh): (u32, u32) = (t[6].parse().unwrap(), t[7].parse().unwrap());
                assert_eq!(trace.values[b + SEC_LO_COL].as_canonical_u32(), esl,
                           "SEC_LO in={a_in} out={a_out}");
                assert_eq!(trace.values[b + SEC_HI_COL].as_canonical_u32(), esh,
                           "SEC_HI in={a_in} out={a_out}");
                cc += 1;
            }
            _ => {}
        }
    }

    assert!(g >= 500, "grouping corpus (~510), got {g}");
    assert!(f >= 20, "FLOOR corpus, got {f}");
    assert!(cc >= 100, "conservation corpus, got {cc}");
    assert!(n >= 350, "amount-limb corpus (~378), got {n}");
    assert!(w >= 240, "base-fee parent corpus (8x6x6 minus out-of-domain rows), got {w}");
    eprintln!("model differential: grouping={g} FLOOR={f} conservation={cc} amount-limbs={n} basefee-parent={w}  \
               (Lean model == builder columns)");
}
