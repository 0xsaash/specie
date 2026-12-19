//! The block AIR proves the transition from the previous state root to the next root and binds
//! the block's fees and emission to that transition. Each segment carries the root into the next.
//! Matured coinbase outputs and transaction outputs enter the state tree, while spent inputs leave
//! it. The block's own coinbase enters the maturity ring. Each segment derives a commitment, then
//! folds old and new leaves along a Merkle path; the witness op type routes the commitment to one rail.
//! With economics on, each transaction's surplus equals its realized fee (computed in-circuit from the
//! header base fee and vsize) plus the security fee and any bridge lock amount (def:bridgelock),
//! and the coinbase equals emission plus security fees, with emission derived from the height.
//! Bridge lock, release and registration segments follow the transactions. Amounts, owners and
//! salts are witnessed; signatures compose with the WOTS batch AIR through the shared message digest.

use p3_matrix::Matrix;
use p3_air::AirBuilderWithPublicValues;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{AbstractField, Field};
use p3_matrix::dense::RowMajorMatrix;

use crate::hash::{amount_word_12, commitment_of_12, DOM_BRIDGE_COIN};
use crate::state_machine::{realized_fee, vsize, BASE_FEE_GENESIS};
use crate::poseidon2::F;
use crate::poseidon2_w24::{emit_perm, hash_two_n12, pend_out, perm_block, Consts24, Word12, N2, PB2, W2, ZERO12};
use crate::indexed_tree_w24::{index_bits, BlockStateTree};

const INO: usize = 0;
const INN: usize = INO + W2;
const ONODE: usize = INN + W2;
const NNODE: usize = ONODE + N2;
const PO: usize = NNODE + N2;
const PN: usize = PO + PB2;
const SIB: usize = PN + PB2;
const BIT: usize = SIB + N2;
const CR: usize = BIT + 1;
const AIN: usize = CR + N2;
const AOUT: usize = AIN + 2;
const ACB: usize = AOUT + 2;
const KC: usize = ACB + 2;
const IAMT: usize = KC + 5;
const OSUM: usize = IAMT + 2;
const FB1: usize = OSUM + 2;
const FB1B: usize = FB1 + 1;
const FDLO: usize = FB1B + 1;
const FDHI: usize = FDLO + 16;
const LPERM: usize = FDHI + 16;
const FPERM: usize = LPERM + PB2;
const DACC: usize = FPERM + PB2;
const RIGHTB: usize = DACC + N2;
const RPNODE: usize = RIGHTB + N2;
const RPSIB: usize = RPNODE + N2;
const RPIN: usize = RPSIB + N2;
const RPPERM: usize = RPIN + W2;
const OWD: usize = RPPERM + PB2;
const OWPERM: usize = OWD + N2;
const MSG: usize = OWPERM + PB2;
const MSGD: usize = MSG + N2;
const MSGPERM: usize = MSGD + N2;
const LKA: usize = MSGPERM + PB2;
const LKCB: usize = LKA + 2;
const LKD: usize = LKCB + 1;
const LKPERM: usize = LKD + N2;
const LK2D: usize = LKPERM + PB2;
const LK2PERM: usize = LK2D + N2;
// spec: def:execroot
const NF: usize = LK2PERM + PB2;
// spec: sec:bridgeinexec
const RCFOLD: usize = NF + N2;
const RELPAIR: usize = RCFOLD + PB2;
const FEE_LO: usize = RELPAIR + PB2;
const FEE_HI: usize = FEE_LO + 1;
const FEED: usize = FEE_HI + 1;
const FEEPERM: usize = FEED + N2;
const ARLO: usize = FEEPERM + PB2;
const ARHI: usize = ARLO + 16;
const CDLO: usize = ARHI + 16;
const CDHI: usize = CDLO + 16;
const CB1: usize = CDHI + 16;
const CB2: usize = CB1 + 1;
const ISACT: usize = CB2 + 1;
const DEL: usize = ISACT + 1;
const INS: usize = DEL + 1;
const DCM0: usize = INS + 1;
const DCM1: usize = DCM0 + 1;
const ICM1: usize = DCM1 + 1;
const OUT: usize = ICM1 + 1;
const PREVDEL: usize = OUT + 1;
const ANYDEL: usize = PREVDEL + 1;
const STXSW: usize = ANYDEL + 1;
const STXEW: usize = STXSW + 1;
const SCINW: usize = STXEW + 1;
const PREVOUT: usize = SCINW + 1;
const HASNEXT: usize = PREVOUT + 1;
const OCM0: usize = HASNEXT + 1;
const SFLRW: usize = OCM0 + 1;
const MAT: usize = SFLRW + 1;
const MATC1: usize = MAT + 1;
const W0F: usize = MATC1 + 1;
const DIGIN: usize = W0F + 6;
const DIGACC: usize = DIGIN + N2;
const DIGPERM: usize = DIGACC + N2;
const CWPERM: usize = DIGPERM + PB2;
const CPERM: usize = CWPERM + PB2;
const SDIGFOLD: usize = CPERM + N2;
const SDIGRST: usize = SDIGFOLD + 1;
const SLASTOUT: usize = SDIGRST + 1;
const CWOWN: usize = SLASTOUT + 1;
const SLO_SEG: usize = CWOWN + N2;
const MEXP: usize = SLO_SEG + 1;
const MLANES: usize = MEXP + PB2;
const MWLO: usize = MLANES + 16;
const MWHI: usize = MWLO + 16;
const MACC: usize = MWHI + 15;
const MFOLD: usize = MACC + N2;
const TXMSG: usize = MFOLD + PB2;
const FMAX: usize = TXMSG + N2;
const FMAXB: usize = FMAX + 2;
const FEEB: usize = FMAXB + 32;
const FDB: usize = FEEB + 32;
const FCB1: usize = FDB + 32;
const FCB2: usize = FCB1 + 1;
// spec: def:txexpiry
const EXPB: usize = FCB2 + 1;
const HB: usize = EXPB + 32;
const EDB: usize = HB + 32;
const ECB1: usize = EDB + 32;
const ECB2: usize = ECB1 + 1;
const SALTPERM: usize = ECB2 + 1;
const TXIDX: usize = SALTPERM + PB2;
const SLOCKW: usize = TXIDX + 1;
const SRELW: usize = SLOCKW + 1;
const SREGW: usize = SRELW + 1;
const STXLOCKW: usize = SREGW + 1;
const SLKTX: usize = STXLOCKW + 1;
const SLF: usize = SLKTX + 1;
const SRGTX: usize = SLF + 1;
const BDACC: usize = SRGTX + 1;
const BDFPERM: usize = BDACC + N2;
const SCB2: usize = BDFPERM + PB2;
const SALTPERM1: usize = SCB2 + 1;
const SCB2C1: usize = SALTPERM1 + PB2;
const PREVMAT: usize = SCB2C1 + 1;
pub const MAT2ACC_COL: usize = MAT2ACC;
const MAT2ACC: usize = PREVMAT + 1;
const FEEG: usize = MAT2ACC + 1;
const NIN: usize = FEEG;
const NOUT: usize = FEEG + 1;
const NINCAP: usize = FEEG + 2;
const NOUTCAP: usize = FEEG + 8;
const NOUTL: usize = FEEG + 14;
const VW0: usize = FEEG + 15;
const VW1: usize = FEEG + 23;
const VW2: usize = FEEG + 31;
const FDR: usize = FEEG + 33;
const FDRD: usize = FEEG + 46;
const DC0: usize = FEEG + 59;
const DC1: usize = FEEG + 77;
const DC2: usize = FEEG + 95;
const DC3: usize = FEEG + 113;
const EMERA: usize = FEEG + 131;
const EMREM: usize = FEEG + 137;
const EMREMD: usize = FEEG + 155;
const RLHD: usize = FEEG + 173;
const TXEND: usize = FEEG + 197;
const VSACC: usize = FEEG + 198;
const SEGACC: usize = FEEG + 199;
const NINACC: usize = FEEG + 200;
const BLOAD: usize = FEEG + 201;
const BL_Q: usize = FEEG + 202;
const BL_R: usize = FEEG + 203;
const BL_GE: usize = FEEG + 206;
const BL_D1: usize = FEEG + 207;
const BL_D2: usize = FEEG + 220;
const BFN_BB: usize = FEEG + 233;
const BFN_PL: usize = FEEG + 265;
const BFN_LD: usize = FEEG + 294;
const BFN_E: usize = FEEG + 308;
const BFN_U: usize = FEEG + 337;
const BFN_A: usize = FEEG + 338;
const BFN_DELTA: usize = FEEG + 367;
const BFN_REM: usize = FEEG + 399;
const BFN_E3: usize = FEEG + 426;
const BFN_DC: usize = FEEG + 453;
const BFN_E7: usize = FEEG + 492;
const BFN_RAW: usize = FEEG + 502;
const BFN_RC: usize = FEEG + 534;
const BFN_E8: usize = FEEG + 543;
const BFN_SEL: usize = FEEG + 554;
const BFN_GE: usize = FEEG + 555;
const BFN_EQ: usize = FEEG + 556;
const BFN_GT: usize = FEEG + 557;
const BFN_DZ: usize = FEEG + 558;
const BFN_FL: usize = FEEG + 559;
const BFN_CP: usize = FEEG + 560;
// spec: rule:basefee
const RELACC: usize = FEEG + 561;
// spec: def:placement
const IDXLO_W: usize = FEEG + 562;
const IDXHI_W: usize = IDXLO_W + 1;
const IDXLO: usize = IDXHI_W + 1;
const IDXHI: usize = IDXLO + 1;
const IDXFLO: usize = IDXHI + 1;
const IDXFHI: usize = IDXFLO + 1;
const SOPW: usize = IDXFHI + 1;
pub const IDXLO_W_COL: usize = IDXLO_W;
pub const IDXHI_W_COL: usize = IDXHI_W;
pub const IDXLO_COL: usize = IDXLO;
pub const IDXHI_COL: usize = IDXHI;
pub const IDXFLO_COL: usize = IDXFLO;
pub const IDXFHI_COL: usize = IDXFHI;
pub const SOPW_COL: usize = SOPW;
const LWIN: usize = SOPW + 1;
const LWORD: usize = LWIN + N2;
pub const LWIN_COL: usize = LWIN;
pub const LWORD_COL: usize = LWORD;
const MWZ: usize = LWORD + N2;
const MWINV: usize = MWZ + 1;
pub const MWZ_COL: usize = MWZ;
pub const MWINV_COL: usize = MWINV;
const HOSTW: usize = MWINV + 1;
pub const HOSTW_COL: usize = HOSTW;
const HCNT: usize = HOSTW + 1;
pub const HCNT_COL: usize = HCNT;
const FD_SEL: usize = HCNT + 2;
const FD_E: usize = FD_SEL + FD_PAIRS;
const FD_EB: usize = FD_E + 1;
const FD_G: usize = FD_EB + FD_SLACK_BITS;
const FD_GB: usize = FD_G + 1;
const FD_D: usize = FD_GB + FD_SLACK_BITS;
const FD_DB: usize = FD_D + 2;
const FD_HB: usize = FD_DB + 32;
const CWTAG: usize = FD_HB + FD_SLACK_BITS;
/// Number of flattened (network, entry) signing-domain pairs: a column count.
pub const FD_PAIRS: usize = crate::signing_domain::PRODUCTION_PAIRS;
/// Slack width for the fork-activation comparison; covers schedule heights up to 2^29.
pub const FD_SLACK_BITS: usize = 29;
const _: () = assert!(
    (1u64 << FD_SLACK_BITS) == crate::air::fork_domain_model::SCHEDULE_HEIGHT_MAX,
    "the bit width must pin H and the slacks to exactly the model's declared domain");
const _: () = assert!(
    2 * crate::air::fork_domain_model::SCHEDULE_HEIGHT_MAX + 1 < crate::air::fork_domain_model::P as u64,
    "the slack width must keep every identity below p");
pub const FD_COL_LO: usize = FD_SEL;
pub const FD_D_COL: usize = FD_D;
pub const FD_DB_COL: usize = FD_DB;
pub const FD_E_COL: usize = FD_E;
pub const FD_EB_COL: usize = FD_EB;
pub const FD_G_COL: usize = FD_G;
pub const FD_GB_COL: usize = FD_GB;
pub const FD_COL_HI: usize = FD_HB + FD_SLACK_BITS;
pub const CWTAG_COL: usize = CWTAG;
const SECBASE: usize = CWTAG + PB2;
const ERA2: usize = SECBASE;
const ERA2REM: usize = SECBASE + 28;
const ERA2REMD: usize = SECBASE + 46;
const ERATS: usize = SECBASE + 64;
const ERATB: usize = SECBASE + 96;
const SEC_LO: usize = SECBASE + 98;
const SEC_HI: usize = SECBASE + 99;
const SECBITS: usize = SECBASE + 100;
const SECR: usize = SECBASE + 132;
const SECRD: usize = SECBASE + 146;
const SECC: usize = SECBASE + 160;
const ASEC: usize = SECBASE + 175;
const FSUM_LO: usize = SECBASE + 177;
const FSUM_HI: usize = SECBASE + 178;
const FSUMC: usize = SECBASE + 179;
const FSUMB: usize = SECBASE + 180;
const CBK2: usize = SECBASE + 212;
const RLHD2: usize = SECBASE + 224;
const LKDLO: usize = SECBASE + 253;
const LKDHI: usize = SECBASE + 269;
const LKB1: usize = SECBASE + 285;
const LKB2: usize = SECBASE + 286;
const SECEND: usize = SECBASE + 287;
const RELBASE: usize = SECBASE + 287;
const PREVBRG: usize = RELBASE;
const ANYBRG: usize = RELBASE + 1;
const ANYREL: usize = RELBASE + 2;
const RELG_LO: usize = RELBASE + 3;
const RELG_HI: usize = RELBASE + 4;
const RELF_LO: usize = RELBASE + 5;
const RELF_HI: usize = RELBASE + 6;
const AREL: usize = RELBASE + 7;
const RELG_BITS: usize = RELBASE + 9;
const RELMAX_DLO: usize = RELBASE + 41;
const RELMAX_DHI: usize = RELBASE + 57;
const RELMAX_B1: usize = RELBASE + 73;
const RELFB: usize = RELBASE + 74;
const RELR: usize = RELBASE + 106;
const RELRD: usize = RELBASE + 120;
const RELC: usize = RELBASE + 134;
const RELNC: usize = RELBASE + 149;
const RELEND: usize = RELBASE + 150;

const _: () = {
    let bps = crate::state_machine::SEC_FEE_BPS;
    let mut i = 0usize;
    while i < bps.len() {
        assert!(
            (2 * bps[i] * crate::state_machine::FLOOR) / 10_000 >= crate::state_machine::F_FEE,
            "ad-valorem release fee at FLOOR must clear F_FEE across every SEC_FEE_BPS era"
        );
        if i > 0 {
            assert!(
                bps[i] >= bps[i - 1],
                "SEC_FEE_BPS schedule must be non-decreasing across eras"
            );
        }
        i += 1;
    }
};

// A literal so dependent crates never evaluate the deep `const` column chain, which exceeds
// rustc's default const-eval depth.
/// The main-trace width, as a literal checked against the column chain.
pub const WIDTH: usize = 6203;
const _: () = assert!(WIDTH == RELEND, "WIDTH literal drifted from the column chain — update it");

/// Every named main-trace column as `(name, column)`; generated from this file and checked.
pub const COLUMNS: &[(&str, usize)] = &[
    ("INO", INO),
    ("INN", INN),
    ("ONODE", ONODE),
    ("NNODE", NNODE),
    ("PO", PO),
    ("PN", PN),
    ("SIB", SIB),
    ("BIT", BIT),
    ("CR", CR),
    ("AIN", AIN),
    ("AOUT", AOUT),
    ("ACB", ACB),
    ("KC", KC),
    ("IAMT", IAMT),
    ("OSUM", OSUM),
    ("FB1", FB1),
    ("FB1B", FB1B),
    ("FDLO", FDLO),
    ("FDHI", FDHI),
    ("LPERM", LPERM),
    ("FPERM", FPERM),
    ("DACC", DACC),
    ("RIGHTB", RIGHTB),
    ("RPNODE", RPNODE),
    ("RPSIB", RPSIB),
    ("RPIN", RPIN),
    ("RPPERM", RPPERM),
    ("OWD", OWD),
    ("OWPERM", OWPERM),
    ("MSG", MSG),
    ("MSGD", MSGD),
    ("MSGPERM", MSGPERM),
    ("LKA", LKA),
    ("LKCB", LKCB),
    ("LKD", LKD),
    ("LKPERM", LKPERM),
    ("LK2D", LK2D),
    ("LK2PERM", LK2PERM),
    ("NF", NF),
    ("RCFOLD", RCFOLD),
    ("RELPAIR", RELPAIR),
    ("FEE_LO", FEE_LO),
    ("FEE_HI", FEE_HI),
    ("FEED", FEED),
    ("FEEPERM", FEEPERM),
    ("ARLO", ARLO),
    ("ARHI", ARHI),
    ("CDLO", CDLO),
    ("CDHI", CDHI),
    ("CB1", CB1),
    ("CB2", CB2),
    ("ISACT", ISACT),
    ("DEL", DEL),
    ("INS", INS),
    ("DCM0", DCM0),
    ("DCM1", DCM1),
    ("ICM1", ICM1),
    ("OUT", OUT),
    ("PREVDEL", PREVDEL),
    ("ANYDEL", ANYDEL),
    ("STXSW", STXSW),
    ("STXEW", STXEW),
    ("SCINW", SCINW),
    ("PREVOUT", PREVOUT),
    ("HASNEXT", HASNEXT),
    ("OCM0", OCM0),
    ("SFLRW", SFLRW),
    ("MAT", MAT),
    ("MATC1", MATC1),
    ("W0F", W0F),
    ("DIGIN", DIGIN),
    ("DIGACC", DIGACC),
    ("DIGPERM", DIGPERM),
    ("CWPERM", CWPERM),
    ("CPERM", CPERM),
    ("SDIGFOLD", SDIGFOLD),
    ("SDIGRST", SDIGRST),
    ("SLASTOUT", SLASTOUT),
    ("CWOWN", CWOWN),
    ("SLO_SEG", SLO_SEG),
    ("MEXP", MEXP),
    ("MLANES", MLANES),
    ("MWLO", MWLO),
    ("MWHI", MWHI),
    ("MACC", MACC),
    ("MFOLD", MFOLD),
    ("TXMSG", TXMSG),
    ("FMAX", FMAX),
    ("FMAXB", FMAXB),
    ("FEEB", FEEB),
    ("FDB", FDB),
    ("FCB1", FCB1),
    ("FCB2", FCB2),
    ("EXPB", EXPB),
    ("HB", HB),
    ("EDB", EDB),
    ("ECB1", ECB1),
    ("ECB2", ECB2),
    ("SALTPERM", SALTPERM),
    ("TXIDX", TXIDX),
    ("SLOCKW", SLOCKW),
    ("SRELW", SRELW),
    ("SREGW", SREGW),
    ("STXLOCKW", STXLOCKW),
    ("SLKTX", SLKTX),
    ("SLF", SLF),
    ("SRGTX", SRGTX),
    ("BDACC", BDACC),
    ("BDFPERM", BDFPERM),
    ("SCB2", SCB2),
    ("SALTPERM1", SALTPERM1),
    ("SCB2C1", SCB2C1),
    ("PREVMAT", PREVMAT),
    ("MAT2ACC", MAT2ACC),
    ("FEEG", FEEG),
    ("NOUT", NOUT),
    ("NINCAP", NINCAP),
    ("NOUTCAP", NOUTCAP),
    ("NOUTL", NOUTL),
    ("VW0", VW0),
    ("VW1", VW1),
    ("VW2", VW2),
    ("FDR", FDR),
    ("FDRD", FDRD),
    ("DC0", DC0),
    ("DC1", DC1),
    ("DC2", DC2),
    ("DC3", DC3),
    ("EMERA", EMERA),
    ("EMREM", EMREM),
    ("EMREMD", EMREMD),
    ("RLHD", RLHD),
    ("TXEND", TXEND),
    ("VSACC", VSACC),
    ("SEGACC", SEGACC),
    ("NINACC", NINACC),
    ("BLOAD", BLOAD),
    ("BL_Q", BL_Q),
    ("BL_R", BL_R),
    ("BL_GE", BL_GE),
    ("BL_D1", BL_D1),
    ("BL_D2", BL_D2),
    ("BFN_BB", BFN_BB),
    ("BFN_PL", BFN_PL),
    ("BFN_LD", BFN_LD),
    ("BFN_E", BFN_E),
    ("BFN_U", BFN_U),
    ("BFN_A", BFN_A),
    ("BFN_DELTA", BFN_DELTA),
    ("BFN_REM", BFN_REM),
    ("BFN_E3", BFN_E3),
    ("BFN_DC", BFN_DC),
    ("BFN_E7", BFN_E7),
    ("BFN_RAW", BFN_RAW),
    ("BFN_RC", BFN_RC),
    ("BFN_E8", BFN_E8),
    ("BFN_SEL", BFN_SEL),
    ("BFN_GE", BFN_GE),
    ("BFN_EQ", BFN_EQ),
    ("BFN_GT", BFN_GT),
    ("BFN_DZ", BFN_DZ),
    ("BFN_FL", BFN_FL),
    ("BFN_CP", BFN_CP),
    ("RELACC", RELACC),
    ("IDXLO_W", IDXLO_W),
    ("IDXHI_W", IDXHI_W),
    ("IDXLO", IDXLO),
    ("IDXHI", IDXHI),
    ("IDXFLO", IDXFLO),
    ("IDXFHI", IDXFHI),
    ("SOPW", SOPW),
    ("LWIN", LWIN),
    ("LWORD", LWORD),
    ("MWZ", MWZ),
    ("MWINV", MWINV),
    ("HOSTW", HOSTW),
    ("HCNT", HCNT),
    ("FD_SEL", FD_SEL),
    ("FD_E", FD_E),
    ("FD_EB", FD_EB),
    ("FD_G", FD_G),
    ("FD_GB", FD_GB),
    ("FD_D", FD_D),
    ("FD_DB", FD_DB),
    ("FD_HB", FD_HB),
    ("CWTAG", CWTAG),
    ("FD_COL_HI", FD_COL_HI),
    ("SECBASE", SECBASE),
    ("ERA2REM", ERA2REM),
    ("ERA2REMD", ERA2REMD),
    ("ERATS", ERATS),
    ("ERATB", ERATB),
    ("SEC_LO", SEC_LO),
    ("SEC_HI", SEC_HI),
    ("SECBITS", SECBITS),
    ("SECR", SECR),
    ("SECRD", SECRD),
    ("SECC", SECC),
    ("ASEC", ASEC),
    ("FSUM_LO", FSUM_LO),
    ("FSUM_HI", FSUM_HI),
    ("FSUMC", FSUMC),
    ("FSUMB", FSUMB),
    ("CBK2", CBK2),
    ("RLHD2", RLHD2),
    ("LKDLO", LKDLO),
    ("LKDHI", LKDHI),
    ("LKB1", LKB1),
    ("LKB2", LKB2),
    ("SECEND", SECEND),
    ("RELBASE", RELBASE),
    ("ANYBRG", ANYBRG),
    ("ANYREL", ANYREL),
    ("RELG_LO", RELG_LO),
    ("RELG_HI", RELG_HI),
    ("RELF_LO", RELF_LO),
    ("RELF_HI", RELF_HI),
    ("AREL", AREL),
    ("RELG_BITS", RELG_BITS),
    ("RELMAX_DLO", RELMAX_DLO),
    ("RELMAX_DHI", RELMAX_DHI),
    ("RELMAX_B1", RELMAX_B1),
    ("RELFB", RELFB),
    ("RELR", RELR),
    ("RELRD", RELRD),
    ("RELC", RELC),
    ("RELNC", RELNC),
    ("RELEND", RELEND),
    ("BFN_COL_HI", BFN_COL_HI),
    ("FEE_DERIV_COL_HI", FEE_DERIV_COL_HI),
    ("EM_COL_HI", EM_COL_HI),
    ("RL_COL_HI", RL_COL_HI),
    ("ERA2_BLOCK_END_COL", ERA2_BLOCK_END_COL),
    ("SEC_DIV_END_COL", SEC_DIV_END_COL),
    ("BL_WIT_HI", BL_WIT_HI),
    ("PO_OUT_COL", PO_OUT_COL),
    ("PN_OUT_COL", PN_OUT_COL),
];
pub const BFN_COL_LO: usize = BFN_BB;
pub const BFN_COL_HI: usize = BFN_CP + 1;
pub const DIGACC_COL: usize = DIGACC;
pub const BDACC_COL: usize = BDACC;
pub const STXSW_COL: usize = STXSW;
pub const STXEW_COL: usize = STXEW;
pub const HASNEXT_COL: usize = HASNEXT;
pub const SFLRW_COL: usize = SFLRW;
pub const PREVOUT_COL: usize = PREVOUT;
pub fn feo_col(i: usize) -> usize { feo(i) }
pub fn floor_check_residuals_for_test(v: &[F], row0: usize) -> (u32, u32, u32) {
    use p3_field::PrimeField32;
    let b = row0 * WIDTH;
    let recon = |base: usize| -> u32 { (0..16).map(|k| v[b + base + k].as_canonical_u32() << k).sum() };
    let fl = crate::state_machine::FLOOR;
    let (flo, fhi) = ((fl & 0xFFFF) as i64, ((fl >> 16) & 0xFFFF) as i64);
    let (ino0, ino1) = (v[b + INO].as_canonical_u32() as i64, v[b + INO + 1].as_canonical_u32() as i64);
    let (cb1, cb2) = (v[b + CB1].as_canonical_u32() as i64, v[b + CB2].as_canonical_u32() as i64);
    let r_lo = ino0 - flo - recon(CDLO) as i64 + cb1 * 65536;
    let r_hi = ino1 - fhi - cb1 - recon(CDHI) as i64 + cb2 * 65536;
    (r_lo.rem_euclid(2130706433) as u32, r_hi.rem_euclid(2130706433) as u32, cb2 as u32)
}
#[cfg(feature = "test-fixtures")]
pub fn reencode_output_as_non_last_for_test(v: &mut [F], seg: usize, h: usize) -> Word12 {
    let c = Consts24::frozen();
    let b = (seg * h + 1) * WIDTH;
    let cperm: Word12 = core::array::from_fn(|i| v[b + oo(i)]);
    v[b + CPERM..b + CPERM + N2].copy_from_slice(&cperm);
    let mut din = [F::zero(); W2];
    for i in 0..N2 { din[i] = v[b + DIGIN + i]; din[N2 + i] = cperm[i]; }
    let (dp, dout) = perm_block(&c, &din);
    v[b + DIGPERM..b + DIGPERM + PB2].copy_from_slice(&dp);
    for r in (seg * h + 2)..((seg + 1) * h) {
        let rb = r * WIDTH;
        v[rb + DIGACC..rb + DIGACC + N2].copy_from_slice(&dout);
        v[rb + DIGIN..rb + DIGIN + N2].copy_from_slice(&dout);
        let mut din = [F::zero(); W2];
        for i in 0..N2 { din[i] = dout[i]; din[N2 + i] = v[rb + CPERM + i]; }
        let (dp, _) = perm_block(&c, &din);
        v[rb + DIGPERM..rb + DIGPERM + PB2].copy_from_slice(&dp);
        let mut ein = [F::zero(); W2];
        ein[..N2].copy_from_slice(&dout);
        ein[N2] = F::new(crate::digest_w24::DOM_DIGEST);
        let (eb, _) = perm_block(&c, &ein);
        v[rb + MEXP..rb + MEXP + PB2].copy_from_slice(&eb);
    }
    refold_tx_side_lock_digest_for_test(v);
    dout
}
#[cfg(feature = "test-fixtures")]
pub fn forge_spurious_lock_end_for_test(v: &mut [F], row: usize, fee: u64, lka: u64, base_fee: u64) -> (u64, Word12) {
    use p3_field::PrimeField32;
    use crate::state_machine::{WIRE_FIXED, WIRE_PER_INPUT, WIRE_PER_OUTPUT};
    let b = row * WIDTH;
    let vs = WIRE_FIXED + v[b + NIN].as_canonical_u32() as u64 * WIRE_PER_INPUT + v[b + NOUT].as_canonical_u32() as u64 * WIRE_PER_OUTPUT;
    (vs, forge_tx_end_for_test(v, row, fee, lka, base_fee, vs))
}
#[cfg(feature = "test-fixtures")]
pub fn forge_tx_end_for_test(v: &mut [F], row: usize, fee: u64, lka: u64, base_fee: u64, vs: u64) -> Word12 {
    forge_tx_end_opt_for_test(v, row, fee, Some(lka), base_fee, vs)
}
#[cfg(feature = "test-fixtures")]
pub fn forge_v1_tx_end_for_test(v: &mut [F], row: usize, fee: u64, base_fee: u64, vs: u64) -> Word12 {
    forge_tx_end_opt_for_test(v, row, fee, None, base_fee, vs)
}
#[cfg(feature = "test-fixtures")]
fn forge_tx_end_opt_for_test(v: &mut [F], row: usize, fee: u64, lka: Option<u64>, base_fee: u64, vs: u64) -> Word12 {
    use p3_field::PrimeField32;
    let c = Consts24::frozen();
    let total = v.len() / WIDTH;
    let b = row * WIDTH;
    if lka.is_some() { v[b + STXLOCKW] = F::one(); }
    v[b + STXEW] = F::one();
    let _ = repair_tx_end_fee_witness_for_test(v, row, fee, base_fee, vs);
    if let Some(lka) = lka {
        v[b + LKA] = F::new((lka & 0xFFFF) as u32); v[b + LKA + 1] = F::new(((lka >> 16) & 0xFFFF) as u32);
        let (il, ol) = (v[b + IAMT].as_canonical_u32() as i64, v[b + OSUM].as_canonical_u32() as i64);
        let q = (il - ol - (lka & 0xFFFF) as i64 - (fee & 0xFFFF) as i64).div_euclid(65536);
        put_bits(v, b + FDLO, ((q + 64) as u64) & 0xFFFF);
    }
    for r in (row + 1)..total {
        let rb = r * WIDTH;
        v[rb + TXEND] = v[rb + TXEND] + F::one();
        v[rb + VSACC] = v[rb + VSACC] + F::new(vs as u32);
    }
    let mut feed: Word12 = core::array::from_fn(|i| v[FEED + i]);
    let mut last_feo = Word12::default();
    for r in 0..total {
        let rb = r * WIDTH;
        v[rb + FEED..rb + FEED + N2].copy_from_slice(&feed);
        let mut fin = [F::zero(); W2];
        fin[..N2].copy_from_slice(&feed); fin[N2] = v[rb + FEE_LO]; fin[N2 + 1] = v[rb + FEE_HI];
        let (fp, fout) = perm_block(&c, &fin);
        v[rb + FEEPERM..rb + FEEPERM + PB2].copy_from_slice(&fp);
        if r + 1 == total { last_feo = fout; }
        if v[rb + STXEW] == F::one() { feed = fout; }
    }
    let mut lkd: Word12 = core::array::from_fn(|i| v[LKD + i]);
    for r in 0..total {
        let rb = r * WIDTH;
        v[rb + LKD..rb + LKD + N2].copy_from_slice(&lkd);
        let mut lin = [F::zero(); W2];
        lin[..N2].copy_from_slice(&lkd); for i in 0..N2 { lin[N2 + i] = v[rb + CPERM + i]; }
        let (lp, lout) = perm_block(&c, &lin);
        v[rb + LKPERM..rb + LKPERM + PB2].copy_from_slice(&lp);
        if v[rb + SLF] == F::one() { lkd = lout; }
    }
    let last = (total - 1) * WIDTH;
    let fd: Word12 = if v[last + STXEW] == F::one() { last_feo } else { core::array::from_fn(|i| v[last + FEED + i]) };
    fd
}
#[cfg(feature = "test-fixtures")]
pub fn refold_dig_and_lane_for_test(c: &Consts24, v: &mut [F], depth: usize, segs: usize) -> Word12 {
    refold_dig_and_lane_opt_for_test(c, v, depth, segs, true)
}
#[cfg(feature = "test-fixtures")]
pub fn refold_dig_and_lane_opt_for_test(c: &Consts24, v: &mut [F], depth: usize, segs: usize, relatch_msg: bool) -> Word12 {
    use p3_field::{PrimeField32, Field};
    let h = depth + 2;
    let total = v.len() / WIDTH;
    let _ = segs;
    let mut dacc = ZERO12;
    let mut hcnt = [F::zero(); 2];
    for row in 0..total {
        let b = row * WIDTH;
        let sc1 = if row < total && row % h == 1 { F::one() } else { F::zero() };
        let sdf = sc1 * (v[b + DEL] + v[b + OUT] * v[b + ANYDEL]) + v[b + SLF];
        v[b + SDIGFOLD] = sdf;
        if v[b + SDIGRST] == F::one() { hcnt = [v[b + W0F], v[b + W0F + 1]]; }
        v[b + HCNT] = hcnt[0]; v[b + HCNT + 1] = hcnt[1];
        let digin: Word12 = if v[b + SDIGRST] == F::one() {
            core::array::from_fn(|i| v[b + DIGIN + i])
        } else { dacc };
        v[b + DIGACC..b + DIGACC + N2].copy_from_slice(&dacc);
        v[b + DIGIN..b + DIGIN + N2].copy_from_slice(&digin);
        let mut din = [F::zero(); W2];
        din[..N2].copy_from_slice(&digin);
        for i in 0..N2 { din[N2 + i] = v[b + CPERM + i]; }
        let (dp, dout) = perm_block(c, &din);
        v[b + DIGPERM..b + DIGPERM + PB2].copy_from_slice(&dp);
        if sdf != F::zero() { dacc = dout; }
    }
    let mut macc = ZERO12;
    let mut lanes = [F::zero(); NWORD];
    let mut new_msg = ZERO12;
    for row in 0..total {
        let b = row * WIDTH;
        let segrow = row % h;
        let dacc_row: Word12 = core::array::from_fn(|i| v[b + DIGACC + i]);
        let mut ein = [F::zero(); W2];
        ein[..N2].copy_from_slice(&dacc_row);
        ein[N2] = F::new(crate::digest_w24::DOM_DIGEST);
        let (eblock, _) = perm_block(c, &ein);
        v[b + MEXP..b + MEXP + PB2].copy_from_slice(&eblock);
        let lane_seg = v[b + SLO_SEG] == F::one();
        if lane_seg && segrow == LANE0 {
            lanes = core::array::from_fn(|i| eblock[pend_out(i)]);
            macc = ZERO12;
        }
        v[b + MLANES..b + MLANES + NWORD].copy_from_slice(&lanes);
        v[b + MACC..b + MACC + N2].copy_from_slice(&macc);
        let lane0 = lanes[0].as_canonical_u32();
        let (word, high) = (lane0 & 0xFFFF, lane0 >> 16);
        for kk in 0..16 { v[b + MWLO + kk] = F::from_bool((word >> kk) & 1 == 1); }
        for kk in 0..15 { v[b + MWHI + kk] = F::from_bool((high >> kk) & 1 == 1); }
        let top = (high >> 8).count_ones();
        v[b + MWZ] = F::from_bool(top == 7);
        v[b + MWINV] = if top == 7 { F::zero() } else { F::new(7 - top).inverse() };
        let mut fin = [F::zero(); W2];
        fin[..N2].copy_from_slice(&macc);
        fin[N2] = F::new(word);
        let (fblock, fout) = perm_block(c, &fin);
        v[b + MFOLD..b + MFOLD + PB2].copy_from_slice(&fblock);
        if lane_seg && segrow == LANE0 + NWORD { new_msg = macc; }
        if lane_seg && segrow >= LANE0 && segrow < LANE0 + NWORD {
            macc = fout;
            for i in 0..NWORD { lanes[i] = if i + 1 < NWORD { lanes[i + 1] } else { F::zero() }; }
        }
    }
    if !relatch_msg { return new_msg; }
    let mut md = ZERO12;
    let mut txmsg = ZERO12;
    for row in 0..total {
        let b = row * WIDTH;
        let is_del_c0 = row % h == 0 && v[b + DEL] == F::one() && v[b + ISACT] == F::one();
        if is_del_c0 { v[b + MSG..b + MSG + N2].copy_from_slice(&new_msg); }
        if row % h == 0 && v[b + STXSW] == F::one() { txmsg = new_msg; }
        v[b + TXMSG..b + TXMSG + N2].copy_from_slice(&txmsg);
        v[b + MSGD..b + MSGD + N2].copy_from_slice(&md);
        let msg_row: Word12 = core::array::from_fn(|i| v[b + MSG + i]);
        let mut min = [F::zero(); W2]; min[..N2].copy_from_slice(&md); min[N2..].copy_from_slice(&msg_row);
        let (mp, mout) = perm_block(c, &min);
        v[b + MSGPERM..b + MSGPERM + PB2].copy_from_slice(&mp);
        if is_del_c0 { md = mout; }
    }
    new_msg
}
#[cfg(feature = "test-fixtures")]
pub fn refold_tx_side_lock_digest_for_test(v: &mut [F]) {
    let c = Consts24::frozen();
    let total = v.len() / WIDTH;
    let mut lkd = Word12::default();
    for row in 0..total {
        let b = row * WIDTH;
        v[b + LKD..b + LKD + N2].copy_from_slice(&lkd);
        let mut lin = [F::zero(); W2];
        lin[..N2].copy_from_slice(&lkd);
        for i in 0..N2 { lin[N2 + i] = v[b + CPERM + i]; }
        let (lp, lout) = perm_block(&c, &lin);
        v[b + LKPERM..b + LKPERM + PB2].copy_from_slice(&lp);
        if v[b + SLF] == F::one() { lkd = lout; }
    }
}
#[cfg(feature = "test-fixtures")]
pub fn refold_lock_side_digest_for_test(v: &mut [F], depth: usize, _segs: usize) {
    let c = Consts24::frozen();
    let h = depth + 2;
    let total = v.len() / WIDTH;
    let mut lk2d = Word12::default();
    for row in 0..total {
        let b = row * WIDTH;
        v[b + LK2D..b + LK2D + N2].copy_from_slice(&lk2d);
        let mut lin = [F::zero(); W2];
        lin[..N2].copy_from_slice(&lk2d);
        for i in 0..N2 { lin[N2 + i] = v[b + LWIN + i]; }
        let (lp, lout) = perm_block(&c, &lin);
        v[b + LK2PERM..b + LK2PERM + PB2].copy_from_slice(&lp);
        let segrow = row % h;
        let is_lock = v[b + SLOCKW] == F::one(); let is_reg = v[b + SREGW] == F::one();
        if (is_lock && (segrow == 0 || segrow == 1 || segrow == h - 2)) || (is_reg && segrow == 0) { lk2d = lout; }
    }
}
#[cfg(feature = "test-fixtures")]
pub fn refill_lock_perm_row_for_test(v: &mut [F], row: usize, lka: u64) {
    let b = row * WIDTH;
    v[b + LKA] = F::new((lka & 0xFFFF) as u32); v[b + LKA + 1] = F::new(((lka >> 16) & 0xFFFF) as u32);
}
#[cfg(feature = "test-fixtures")]
pub fn set_floor_gate_witness_for_test(v: &mut [F], row0: usize, amount: u64) {
    let b = row0 * WIDTH;
    v[b + SFLRW] = F::one();
    let (a_lo, a_hi) = (lo(amount) as i64, hi(amount) as i64);
    let fl = crate::state_machine::FLOOR as i64;
    let (flo, fhi) = (fl & 0xFFFF, (fl >> 16) & 0xFFFF);
    let t = a_lo - flo;
    let (dlo, b1) = if t >= 0 { (t, 0i64) } else { (t + 65536, 1) };
    let t2 = a_hi - fhi - b1;
    let (dhi, b2) = if t2 >= 0 { (t2, 0i64) } else { (t2 + 65536, 1) };
    put_bits(v, b + CDLO, (dlo as u64) & 0xFFFF);
    put_bits(v, b + CDHI, (dhi as u64) & 0xFFFF);
    v[b + CB1] = F::from_bool(b1 == 1);
    v[b + CB2] = F::from_bool(b2 == 1);
}

#[cfg(feature = "test-fixtures")]
pub fn repair_tx_end_fee_witness_for_test(v: &mut [F], row: usize, fee: u64, base_fee: u64, vsize: u64) -> bool {
    use crate::state_machine::VSIZE_REF;
    use p3_field::PrimeField32;
    let b = row * WIDTH;
    let (fee_lo, fee_hi) = (fee & 0xFFFF, (fee >> 16) & 0xFFFF);
    v[b + FEE_LO] = F::new(fee_lo as u32); v[b + FEE_HI] = F::new(fee_hi as u32);
    {
        let c = Consts24::frozen();
        let mut fin = [F::zero(); W2];
        fin[..N2].copy_from_slice(&v[b + FEED..b + FEED + N2]);
        fin[N2] = v[b + FEE_LO]; fin[N2 + 1] = v[b + FEE_HI];
        let (fp, _fout) = perm_block(&c, &fin);
        v[b + FEEPERM..b + FEEPERM + PB2].copy_from_slice(&fp);
    }
    let (il, ih) = (v[b + IAMT].as_canonical_u32() as i64, v[b + IAMT + 1].as_canonical_u32() as i64);
    let (ol, oh) = (v[b + OSUM].as_canonical_u32() as i64, v[b + OSUM + 1].as_canonical_u32() as i64);
    let _ = (ih, oh);
    let q = (il - ol - fee_lo as i64).div_euclid(65536);
    put_bits(v, b + FDLO, ((q + 64) as u64) & 0xFFFF);
    put_bits_n(v, b + VW0, vsize & 0xFF, 8); put_bits_n(v, b + VW1, (vsize >> 8) & 0xFF, 8); put_bits_n(v, b + VW2, (vsize >> 16) & 0x3, 2);
    let prod = base_fee as i128 * vsize as i128;
    let r = (prod - fee as i128 * VSIZE_REF as i128).rem_euclid(VSIZE_REF as i128) as u64;
    put_bits_n(v, b + FDR, r, 13); put_bits_n(v, b + FDRD, (VSIZE_REF - 1).wrapping_sub(r) & 0x1FFF, 13);
    let (b0, b1) = ((base_fee & 0xFFFF) as i128, ((base_fee >> 16) & 0xFFFF) as i128);
    let (w0, w1, w2) = ((vsize & 0xFF) as i128, ((vsize >> 8) & 0xFF) as i128, ((vsize >> 16) & 0x3) as i128);
    let (g0, g1) = ((VSIZE_REF & 0xFF) as i128, (VSIZE_REF >> 8) as i128);
    let (flo, fhi) = (fee_lo as i128, fee_hi as i128);
    let dd = [b0 * w0 - flo * g0 - r as i128, b0 * w1 - flo * g1, b0 * w2 + b1 * w0 - fhi * g0, b1 * w1 - fhi * g1, b1 * w2];
    let dcbase = [DC0, DC1, DC2, DC3];
    let mut carry: i128 = 0; let mut closed = true;
    for k in 0..5 {
        let t = dd[k] + carry;
        if t.rem_euclid(256) != 0 { closed = false; }
        carry = t.div_euclid(256);
        if k < 4 { put_bits_n(v, b + dcbase[k], ((carry + (1 << 17)).rem_euclid(1 << 18)) as u64, 18); }
    }
    if carry != 0 { closed = false; }
    let (a_lo, a_hi) = (v[b + FMAX].as_canonical_u32() as u64, v[b + FMAX + 1].as_canonical_u32() as u64);
    put_bits(v, b + FMAXB, a_lo); put_bits(v, b + FMAXB + 16, a_hi);
    put_bits(v, b + FEEB, fee_lo); put_bits(v, b + FEEB + 16, fee_hi);
    let t = a_lo as i64 - fee_lo as i64; let (dlo, c1) = if t >= 0 { (t, 0i64) } else { (t + 65536, 1) };
    let t2 = a_hi as i64 - fee_hi as i64 - c1; let (dhi, c2) = if t2 >= 0 { (t2, 0i64) } else { (t2 + 65536, 1) };
    put_bits(v, b + FDB, (dlo as u64) & 0xFFFF); put_bits(v, b + FDB + 16, (dhi as u64) & 0xFFFF);
    v[b + FCB1] = F::from_bool(c1 == 1); v[b + FCB2] = F::from_bool(c2 == 1);
    let (nin, nout) = (v[b + NIN].as_canonical_u32() as u64, v[b + NOUT].as_canonical_u32() as u64);
    put_bits_n(v, b + NINCAP, 32u64.wrapping_sub(nin) & 0x3F, 6); put_bits_n(v, b + NOUTCAP, 32u64.wrapping_sub(nout) & 0x3F, 6);
    closed
}
pub const TXIDX_COL: usize = TXIDX;
pub const DACC_COL: usize = DACC;
pub const SLOCKW_COL: usize = SLOCKW;
pub const SRELW_COL: usize = SRELW;
pub const ICM1_COL: usize = ICM1;
pub const SREGW_COL: usize = SREGW;
pub const STXLOCKW_COL: usize = STXLOCKW;
pub const SLKTX_COL: usize = SLKTX;
pub const PREVMAT_COL: usize = PREVMAT;
pub const NOUTL_COL: usize = NOUTL;
pub const NIN_COL: usize = NIN;
pub const NOUT_COL: usize = NOUT;
pub const NINCAP_COL: usize = NINCAP;
pub const NOUTCAP_COL: usize = NOUTCAP;
pub const FEE_DERIV_COL_LO: usize = VW0;
pub const FEE_DERIV_COL_HI: usize = DC3 + 18;
pub const SALTPERM_COL: usize = SALTPERM;
pub const RPPERM_COL: usize = RPPERM;
pub const EM_COL_LO: usize = EMERA;
pub const EM_COL_HI: usize = EMREMD + 18;
pub const RL_COL_LO: usize = RLHD2;
pub const RL_COL_HI: usize = RLHD2 + 29;
pub const LK_COL_LO: usize = 6019;
pub const LK_COL_HI: usize = 6053;
const _: () = assert!(LK_COL_LO == LKDLO, "LK_COL_LO literal drifted from the column chain");
const _: () = assert!(LK_COL_HI == LKB2 + 1, "LK_COL_HI literal drifted from the column chain");
pub const PREVBRG_COL: usize = 6053;
pub const ANYBRG_COL: usize = 6054;
pub const ANYREL_COL: usize = 6055;
pub const RELG_LO_COL: usize = 6056;
pub const RELG_HI_COL: usize = 6057;
pub const RELF_LO_COL: usize = 6058;
pub const RELF_HI_COL: usize = 6059;
pub const AREL_COL: usize = 6060;
const _: () = assert!(PREVBRG_COL == PREVBRG && ANYBRG_COL == ANYBRG && ANYREL_COL == ANYREL);
const _: () = assert!(RELG_LO_COL == RELG_LO && RELG_HI_COL == RELG_HI);
const _: () = assert!(RELF_LO_COL == RELF_LO && RELF_HI_COL == RELF_HI && AREL_COL == AREL);
pub const RELEASE_REMAINDER_BITS: std::ops::Range<usize> = RELR..RELC;
pub const REL_WIT_LO: usize = 6062;
pub const REL_WIT_HI: usize = 6203;
const _: () = assert!(REL_WIT_LO == RELG_BITS, "REL_WIT_LO literal drifted from the column chain");
const _: () = assert!(REL_WIT_HI == RELEND, "REL_WIT_HI literal drifted from the column chain");
pub const FSUMC_COL: usize = FSUMC;
pub const FSUM_LO_COL: usize = FSUM_LO;
pub const FSUM_HI_COL: usize = FSUM_HI;
pub const ERA2_COL: usize = ERA2;
pub const ERA2_BLOCK_END_COL: usize = ERATB + 2;
pub const ERA2_TERM_COL: usize = ERA2 + 27;
pub const ERATS_COL: usize = ERATS;
pub const ERATB_COL: usize = ERATB;
pub const BFN_FL_COL: usize = BFN_FL;
pub const BFN_DZ_COL: usize = BFN_DZ;
pub const BFN_RAW_COL: usize = BFN_RAW;
pub const VW2_COL: usize = VW2;
pub const BFN_CP_COL: usize = BFN_CP;
pub const SLF_COL: usize = SLF;
pub const SRGTX_COL: usize = SRGTX;
pub const ANYDEL_COL: usize = ANYDEL;
pub const BIT_COL: usize = BIT;
pub const SCB2_COL: usize = SCB2;
pub const NF_COL: usize = NF;
pub const RCFOLD_COL: usize = RCFOLD;
pub const RELPAIR_COL: usize = RELPAIR;
pub const RIGHTB_COL: usize = RIGHTB;
pub const FDLO_COL: usize = FDLO;
pub const ASEC_COL: usize = ASEC;
pub const SEC_LO_COL: usize = SEC_LO;
pub const SEC_HI_COL: usize = SEC_HI;
pub const SECBITS_COL: usize = SECBITS;
pub const SEC_DIV_COL: usize = SECR;
pub const SEC_DIV_END_COL: usize = SECC + 15;
pub const RLHD2_COL: usize = RLHD2;
pub const CBK2_COL: usize = CBK2;
#[cfg(feature = "test-fixtures")]
pub fn economics_row_for_test(v: &[F], row: usize) -> Vec<(&'static str, u64)> {
    use p3_field::PrimeField32;
    let b = row * WIDTH;
    let g = |i: usize| v[b + i].as_canonical_u32() as u64;
    let pair = |i: usize| g(i) + (g(i + 1) << 16);
    let rcn = |i: usize, n: usize| (0..n).map(|k| g(i + k) << k).sum::<u64>();
    let rc = |i: usize| rcn(i, 16);
    vec![
        ("STXE", g(STXEW)), ("SRELW", g(SRELW)), ("SLOCKW", g(SLOCKW)), ("SRGTX", g(SRGTX)),
        ("IAMT", pair(IAMT)), ("OSUM", pair(OSUM)),
        ("FEE", pair(FEE_LO)), ("SEC", pair(SEC_LO)), ("FSUM", pair(FSUM_LO)), ("FSUMC", g(FSUMC)),
        ("FMAX", pair(FMAX)), ("FCB1", g(FCB1)), ("FCB2", g(FCB2)),
        ("ASEC", pair(ASEC)), ("AREL", pair(AREL)), ("RELACC", g(RELACC)),
        ("RELG", pair(RELG_LO)), ("RELF", pair(RELF_LO)),
        ("rc(FMAXB)", rc(FMAXB)), ("rc(FMAXB+16)", rc(FMAXB + 16)),
        ("rc(FEEB)", rc(FEEB)), ("rc(FEEB+16)", rc(FEEB + 16)),
        ("rc(FSUMB)", rc(FSUMB)), ("rc(FSUMB+16)", rc(FSUMB + 16)),
        ("rc(FDB)", rc(FDB)), ("rc(FDB+16)", rc(FDB + 16)),
        ("rc(SECBITS)", rc(SECBITS)), ("rc(SECBITS+16)", rc(SECBITS + 16)),
        ("rc14(SECR)", rcn(SECR, 14)), ("rc15(SECC)", rcn(SECC, 15)),
    ]
}

pub const FEED_COL: usize = FEED;
pub const TXEND_COL: usize = TXEND;
pub const SCB2C1_COL: usize = SCB2C1;
pub const SEGACC_COL: usize = SEGACC;
pub const NINACC_COL: usize = NINACC;
pub const VSACC_COL: usize = VSACC;
pub const BLOAD_COL: usize = BLOAD;
pub const BL_WIT_LO: usize = BL_R;
pub const BL_WIT_HI: usize = BL_D2 + 13;
const _: () = assert!(BL_WIT_HI == BFN_BB, "occupancy witness range must end exactly at the parent base-fee fragment");
pub const TXIDX_COL2: usize = TXIDX;
pub const BFN_GE_COL: usize = BFN_GE;
pub const BFN_EQ_COL: usize = BFN_EQ;
pub const BFN_GT_COL: usize = BFN_GT;
pub const BFN_PL_COL: usize = BFN_PL;
pub const BFN_LD_COL: usize = BFN_LD;
pub const BFN_SEL_COL: usize = BFN_SEL;
pub const RELACC_COL: usize = RELACC;
pub const ARLO_COL: usize = ARLO;
pub const ARHI_COL: usize = ARHI;
pub const FEE_LO_COL: usize = FEE_LO;
pub const FEEPERM_COL: usize = FEEPERM;
pub const FEE_HI_COL: usize = FEE_HI;
pub const CDLO_COL: usize = CDLO;
pub const CDHI_COL: usize = CDHI;
pub const CB1_COL: usize = CB1;
pub const CB2_COL: usize = CB2;
pub const BDFPERM_COL: usize = BDFPERM;
pub const LPERM_COL: usize = LPERM;
pub const FPERM_COL: usize = FPERM;
pub const MAT_COL: usize = MAT;
pub const PERM_BASES: &[usize] = &[PO, PN, RPPERM, SALTPERM, SALTPERM1, RCFOLD, RELPAIR, LPERM, FPERM, BDFPERM, LKPERM, LK2PERM, FEEPERM, OWPERM, MSGPERM, DIGPERM, CWTAG, CWPERM, MEXP, MFOLD];
pub const ISACT_COL: usize = ISACT;
pub const INS_COL: usize = INS;
pub const DEL_COL: usize = DEL;
pub const PREVDEL_COL: usize = PREVDEL;
pub const FMAX_COL: usize = FMAX;
pub const FCB1_COL: usize = FCB1;
pub const FCB2_COL: usize = FCB2;
pub const FMAXB_COL: usize = FMAXB;
pub const FEEB_COL: usize = FEEB;
pub const EXPB_COL: usize = EXPB;
pub const HB_COL: usize = HB;
pub const EDB_COL: usize = EDB;
pub const ECB1_COL: usize = ECB1;
pub const ECB2_COL: usize = ECB2;
pub const FDB_COL: usize = FDB;
pub const CR_COL: usize = CR;
pub const RPNODE_COL: usize = RPNODE;
pub const LKD_COL: usize = LKD;
pub const LK2D_COL: usize = LK2D;
pub const W0F_COL: usize = W0F;
pub const DIGIN_COL: usize = DIGIN;
pub const MACC_COL: usize = MACC;
pub const MLANES_COL: usize = MLANES;
pub const TXMSG_COL: usize = TXMSG;
pub const MWLO_COL: usize = MWLO;
pub const MWHI_COL: usize = MWHI;
pub const MSG_COL: usize = MSG;
pub const OWD_COL: usize = OWD;
pub const MSGD_COL: usize = MSGD;
pub const MEXP_COL: usize = MEXP;
pub const MFOLD_COL: usize = MFOLD;
pub const OUT_COL: usize = OUT;
pub const ONODE_COL: usize = ONODE;
pub const NNODE_COL: usize = NNODE;
pub const SIB_COL: usize = SIB;
pub const RPSIB_COL: usize = RPSIB;
pub const INN_COL: usize = INN;
pub const PO_OUT_COL: usize = PO + 191;
pub const PN_OUT_COL: usize = PN + 191;
pub const CWPERM_COL: usize = CWPERM;
pub const CWOWN_COL: usize = CWOWN;
/// Column of the change-word output: the commitment permutation's output on the last output row.
pub fn cw_out_col() -> usize { CWPERM + crate::poseidon2_w24::pend_out(0) }
pub const LKA_COL: usize = LKA;
pub const INO_COL: usize = INO;
pub const CPERM_COL: usize = CPERM;
pub const SDIGFOLD_COL: usize = SDIGFOLD;
pub const SDIGRST_COL: usize = SDIGRST;
pub const SLASTOUT_COL: usize = SLASTOUT;
pub const SLO_SEG_COL: usize = SLO_SEG;
pub const FUZZ_COLS: (usize, usize, usize, usize, usize, usize) =
    (DIGIN, MACC, TXMSG, MLANES, SLO_SEG, CWOWN);
pub const OSUM_COL: usize = OSUM;
pub const IAMT_COL: usize = IAMT;
pub const ACB_COL: usize = ACB;
pub const AIN_COL: usize = AIN;
pub const AOUT_COL: usize = AOUT;
pub const KC_COL: usize = KC;
#[inline] fn oo(i: usize) -> usize { PO + pend_out(i) }
#[inline] fn no(i: usize) -> usize { PN + pend_out(i) }
#[inline] fn rpo(i: usize) -> usize { RPPERM + pend_out(i) }
#[inline] fn owo(i: usize) -> usize { OWPERM + pend_out(i) }
#[inline] fn mgo(i: usize) -> usize { MSGPERM + pend_out(i) }
#[inline] fn lko(i: usize) -> usize { LKPERM + pend_out(i) }
#[inline] fn lk2o(i: usize) -> usize { LK2PERM + pend_out(i) }

#[inline] fn feo(i: usize) -> usize { FEEPERM + pend_out(i) }

const SC0: usize = 0;
const SC1: usize = 1;
const SM: usize = 2;
const SMLAST: usize = 3;
#[allow(dead_code)] const SINS: usize = 4;
#[allow(dead_code)] const SDEL: usize = 5;
const SCB: usize = 6;
const SGEN: usize = 7;
const SFIN: usize = 8;
#[allow(dead_code)] const SLOCK: usize = 9;
#[allow(dead_code)] const SREL: usize = 10;
#[allow(dead_code)] const SREG: usize = 11;
#[allow(dead_code)] const SCIN: usize = 12;
#[allow(dead_code)] const STXE: usize = 13;
const STXLOCK: usize = 14;
const STXS: usize = STXLOCK + 1;
const SFLR: usize = STXS + 1;
const CBS: usize = SFLR + 1;
const SDCM0: usize = CBS + N2;
const SDCM1: usize = SDCM0 + 1;
const SICM1: usize = SDCM1 + 1;
const SCBC1: usize = SICM1 + 1;
const LEXP: usize = SCBC1 + 1;
const LFOLD: usize = LEXP + 1;
const LCMP: usize = LFOLD + 1;
const IS_SEG1: usize = LCMP + 1;
const PLO: usize = IS_SEG1 + 1;
const PHI: usize = PLO + 1;
const FMID: usize = PHI + 1;
const P2: usize = FMID + 1;
const P3: usize = P2 + 1;
const P4: usize = P3 + 1;
pub const PRE: usize = P4 + 1;
const LANE0: usize = 2;
const NWORD: usize = 16;

// spec: def:execroot
/// The block operation kinds: coinbase, spend deletes and output inserts, and bridge operations.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Op {
    CoinbaseInsert, InputDelete, InputDeleteLock, OutputInsert, BridgeLock,
    BridgeRelease(Word12, u64), BridgeRegister,
    // spec: def:execroot
    MaturedCoinbaseInsert,
}

#[derive(Clone, Copy)]
pub struct Seg { pub op: Op, pub amount: u64, pub owner: Word12, pub salt: Word12 }

impl Seg {
    /// A consensus-consistent release segment: net amount after the release fee, derived salt.
    pub fn bridge_release(c: &Consts24, nf: Word12, gross: u64, height: u64, dest: Word12) -> Self {
        let fee = crate::state_machine::release_fee(height, gross);
        Self {
            op: Op::BridgeRelease(nf, gross),
            amount: gross.saturating_sub(fee),
            owner: dest,
            salt: crate::hash::bridge_derived_salt_12(c, &nf),
        }
    }
}

/// What a segment does to the state tree; the single canonical routing for AIR, builder and drivers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SegState {
    Untouched,
    Delete(Word12),
    Insert(Word12),
}

/// A segment's commitment and the leaf it inserts (domain-separated for a release).
pub fn seg_leaves(c: &Consts24, s: &Seg) -> (Word12, Word12) {
    let c_leaf = seg_commitment(c, s);
    let insert_leaf = c_leaf;
    (c_leaf, insert_leaf)
}

/// The canonical routing of a segment, given its derived leaves.
pub fn seg_state(s: &Seg, active: bool, c_leaf: Word12, insert_leaf: Word12) -> SegState {
    if !active {
        return SegState::Untouched;
    }
    match s.op {
        Op::InputDelete | Op::InputDeleteLock => SegState::Delete(c_leaf),
        Op::CoinbaseInsert | Op::BridgeLock | Op::BridgeRegister => SegState::Untouched,
        Op::OutputInsert | Op::BridgeRelease(..) | Op::MaturedCoinbaseInsert => SegState::Insert(insert_leaf),
    }
}

/// Apply one segment's canonical effect to a live tree; drivers must use this, not re-derive it.
pub fn apply_seg_to_state(c: &Consts24, tree: &mut BlockStateTree, s: &Seg, active: bool) {
    let (c_leaf, insert_leaf) = seg_leaves(c, s);
    match seg_state(s, active, c_leaf, insert_leaf) {
        SegState::Delete(l) => { tree.remove(&l); }
        SegState::Insert(l) => { tree.insert(l); }
        SegState::Untouched => {}
    }
}

/// Per-segment state-tree witness streams, taken from a walk of the entering tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegWitness {
    pub idx: u64,
    pub rprev_leaf: Word12,
    pub rp_sibs: Vec<Word12>,
    pub live_sibs: Vec<Word12>,
}

thread_local! {
    static TRACE_SLOTS: core::cell::RefCell<Option<Vec<u32>>> = const { core::cell::RefCell::new(None) };
    static LAST_SLOTS: core::cell::RefCell<Vec<u32>> = const { core::cell::RefCell::new(Vec::new()) };
}
/// Set the recorded per-segment slots used by the trace and PI builders; returns the previous value.
pub fn set_trace_slots(s: Option<Vec<u32>>) -> Option<Vec<u32>> { TRACE_SLOTS.with(|c| c.replace(s)) }
#[derive(Clone, Debug, Default)]
pub struct ForgeLeafSlots { pub leaf: Vec<u32>, pub row_override: Vec<(usize, usize, u32)> }
#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_LEAF_SLOTS: core::cell::RefCell<Option<ForgeLeafSlots>> = const { core::cell::RefCell::new(None) }; }
#[cfg(feature = "test-fixtures")]
pub fn set_forge_leaf_slots_for_test(f: Option<ForgeLeafSlots>) -> Option<ForgeLeafSlots> { FORGE_LEAF_SLOTS.with(|c| c.replace(f)) }
#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_UNCHECKED_PLACEMENT: core::cell::Cell<bool> = const { core::cell::Cell::new(false) }; }
#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_MATURED_WORD: core::cell::Cell<Option<Word12>> = const { core::cell::Cell::new(None) }; }
#[cfg(feature = "test-fixtures")]
pub fn set_forge_matured_word_for_test(w: Option<Word12>) -> Option<Word12> { FORGE_MATURED_WORD.with(|c| c.replace(w)) }
#[cfg(feature = "test-fixtures")]
fn forge_matured_word() -> Option<Word12> { FORGE_MATURED_WORD.with(|c| c.get()) }
#[cfg(not(feature = "test-fixtures"))]
fn forge_matured_word() -> Option<Word12> { None }
/// The segment's commit-row amount word.
pub fn seg_amount_word(s: &Seg) -> Word12 {
    match (s.op, forge_matured_word()) { (Op::MaturedCoinbaseInsert, Some(w)) => w, _ => amount_word_12(s.amount) }
}
/// The segment's coin commitment over its amount word, owner and salt.
pub fn seg_commitment(c: &Consts24, s: &Seg) -> Word12 {
    let inner = hash_two_n12(c, &seg_amount_word(s), &s.owner);
    hash_two_n12(c, &inner, &s.salt)
}

#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_HEIGHT_PI: core::cell::RefCell<Option<(u32, u32)>> = const { core::cell::RefCell::new(None) }; }

#[cfg(feature = "test-fixtures")]
pub fn set_forge_height_pi_for_test(v: Option<(u32, u32)>) -> Option<(u32, u32)> {
    FORGE_HEIGHT_PI.with(|c| c.replace(v))
}

#[cfg(feature = "test-fixtures")]
pub struct ForgeHeightPiGuard(Option<(u32, u32)>);
#[cfg(feature = "test-fixtures")]
impl Drop for ForgeHeightPiGuard {
    fn drop(&mut self) { let _ = set_forge_height_pi_for_test(self.0.take()); }
}
#[cfg(feature = "test-fixtures")]
pub fn forge_height_pi_for_test(v: (u32, u32)) -> ForgeHeightPiGuard {
    ForgeHeightPiGuard(set_forge_height_pi_for_test(Some(v)))
}

#[cfg(feature = "test-fixtures")]
static FORK_FORGE_SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());
#[cfg(feature = "test-fixtures")]
static FORGE_FORK_PAIRS: std::sync::RwLock<Option<Vec<(u32, u64, u32, Option<u64>)>>> = std::sync::RwLock::new(None);

#[cfg(feature = "test-fixtures")]
pub fn balance_sec_fees_for_test(segs: &mut [Seg], height: u64) -> u64 {
    let mut total = 0u64;
    let mut i = 0usize;
    while i < segs.len() {
        if !matches!(segs[i].op, Op::InputDelete | Op::InputDeleteLock) { i += 1; continue; }
        let mut sin = 0u64;
        while i < segs.len() && matches!(segs[i].op, Op::InputDelete | Op::InputDeleteLock) {
            sin += segs[i].amount;
            i += 1;
        }
        let out_start = i;
        while i < segs.len() && segs[i].op == Op::OutputInsert { i += 1; }
        let out_end = i;
        let bridge = if i < segs.len() && matches!(segs[i].op, Op::BridgeLock | Op::BridgeRegister) {
            let b = i; i += 1; Some(b)
        } else { None };
        let sec = crate::state_machine::sec_fee(height, sin);
        if sec > 0 {
            if out_end > out_start {
                segs[out_end - 1].amount -= sec;
            } else if let Some(b) = bridge {
                if segs[b].op == Op::BridgeLock { segs[b].amount -= sec; }
            }
        }
        total += sec;
    }
    let rel_fee: u64 = segs.iter().filter_map(|s| match s.op {
        Op::BridgeRelease(_, gross) => Some(crate::state_machine::release_fee(height, gross)),
        _ => None,
    }).sum();
    if total + rel_fee > 0 {
        if let Some(cb) = segs.iter_mut().find(|s| s.op == Op::CoinbaseInsert) {
            cb.amount += total + rel_fee;
        }
    }
    total
}

#[cfg(feature = "test-fixtures")]
pub fn gross_for_zero_output_tx_for_test(fixed_out: u64, height: u64) -> u64 {
    let net = |g: u64| g - crate::state_machine::sec_fee(height, g);
    let mut g = fixed_out;
    while net(g) < fixed_out { g += 1; }
    assert_eq!(net(g), fixed_out, "the gross input must fund the fixed outgoings EXACTLY");
    g
}

#[cfg(feature = "test-fixtures")]
pub fn set_forge_fork_pairs_for_test(
    v: Option<Vec<(u32, u64, u32, Option<u64>)>>,
) -> Option<Vec<(u32, u64, u32, Option<u64>)>> {
    std::mem::replace(&mut *FORGE_FORK_PAIRS.write().unwrap_or_else(|p| p.into_inner()), v)
}

#[cfg(feature = "test-fixtures")]
pub struct ForgeForkPairsGuard {
    prior: Option<Vec<(u32, u64, u32, Option<u64>)>>,
    _serial: std::sync::MutexGuard<'static, ()>,
}
#[cfg(feature = "test-fixtures")]
impl Drop for ForgeForkPairsGuard {
    fn drop(&mut self) { let _ = set_forge_fork_pairs_for_test(self.prior.take()); }
}
#[cfg(feature = "test-fixtures")]
pub fn forge_fork_pairs_for_test(v: Vec<(u32, u64, u32, Option<u64>)>) -> ForgeForkPairsGuard {
    assert_eq!(v.len(), FD_PAIRS, "an override must keep the fragment's column count");
    let serial = FORK_FORGE_SERIAL.lock().unwrap_or_else(|p| p.into_inner());
    ForgeForkPairsGuard { prior: set_forge_fork_pairs_for_test(Some(v)), _serial: serial }
}

pub(crate) fn fork_pair_table() -> Vec<(u32, u64, u32, Option<u64>)> {
    #[cfg(feature = "test-fixtures")]
    if let Some(v) = FORGE_FORK_PAIRS.read().unwrap_or_else(|p| p.into_inner()).as_ref() {
        let v = v.clone();
        return v;
    }
    crate::air::fork_domain_model::production_pairs()
}

/// The fork in force for a network at a height, from the same table the AIR checks.
pub fn fork_id_for_trace(network_id: u32, height: u64) -> u32 {
    let tbl = fork_pair_table();
    tbl.iter()
        .filter(|(n, h, _, _)| *n == network_id && *h <= height)
        .max_by_key(|(_, h, _, _)| *h)
        .map(|(_, _, f, _)| *f)
        .unwrap_or_else(|| panic!("no schedule entry for network {network_id} at height {height}"))
}

/// Write the block height's two 16-bit limbs into a public-input vector.
pub fn set_height_pi(pis: &mut [F], h: u64) {
    let honest = ((h & 0xFFFF) as u32, ((h >> 16) & 0xFFFF) as u32);
    #[cfg(feature = "test-fixtures")]
    let (lo, hi) = FORGE_HEIGHT_PI.with(|c| *c.borrow()).unwrap_or(honest);
    #[cfg(not(feature = "test-fixtures"))]
    let (lo, hi) = honest;
    pis[PI_HEIGHT] = F::new(lo);
    pis[PI_HEIGHT + 1] = F::new(hi);
}

#[cfg(feature = "test-fixtures")]
pub fn set_forge_unchecked_placement_for_test(on: bool) -> bool { FORGE_UNCHECKED_PLACEMENT.with(|c| c.replace(on)) }
#[cfg(feature = "test-fixtures")]
fn forge_unchecked_placement() -> bool { FORGE_UNCHECKED_PLACEMENT.with(|c| c.get()) }
#[cfg(not(feature = "test-fixtures"))]
fn forge_unchecked_placement() -> bool { false }
#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_LOCK_WORD_DELTA: core::cell::Cell<u32> = const { core::cell::Cell::new(0) }; }
#[cfg(feature = "test-fixtures")]
pub fn set_forge_lock_word_delta_for_test(d: u32) -> u32 { FORGE_LOCK_WORD_DELTA.with(|c| c.replace(d)) }
#[cfg(feature = "test-fixtures")]
fn forge_lock_word_delta() -> u32 { FORGE_LOCK_WORD_DELTA.with(|c| c.get()) }
#[cfg(not(feature = "test-fixtures"))]
fn forge_lock_word_delta() -> u32 { 0 }
#[cfg(feature = "test-fixtures")]
fn forge_leaf_slots() -> Option<ForgeLeafSlots> { FORGE_LEAF_SLOTS.with(|c| c.borrow().clone()) }
#[cfg(not(feature = "test-fixtures"))]
fn forge_leaf_slots() -> Option<ForgeLeafSlots> { None }
fn trace_slots() -> Option<Vec<u32>> { TRACE_SLOTS.with(|c| c.borrow().clone()) }
/// The slots the most recent trace build on this thread used, one per segment.
pub fn last_trace_slots() -> Vec<u32> { LAST_SLOTS.with(|c| c.borrow().clone()) }
fn effective_slots(n_segs: usize) -> Vec<u32> {
    if let Some(s) = trace_slots() { assert_eq!(s.len(), n_segs, "set_trace_slots: one slot per segment"); return s; }
    let s = last_trace_slots();
    assert_eq!(s.len(), n_segs, "public inputs need the trace's slots: build the trace first in this thread, or set_trace_slots(Some(..))");
    s
}
/// The reference producer policy's slot stream for the segments over a tree, without mutation.
pub fn policy_slots(c: &Consts24, segs: &[Seg], tree: &BlockStateTree, active: &[bool]) -> Vec<u32> {
    let prev = set_trace_slots(None);
    let w = s_witness_streams(c, segs, tree.clone(), active);
    set_trace_slots(prev);
    w.iter().map(|x| x.idx as u32).collect()
}

// spec: def:placement
/// Why a recorded placement is invalid against the entering state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlacementError {
    Arity,
    IndexOutOfRange { seg: usize },
    InputSlotMismatch { seg: usize },
    InputSlotConsumed { seg: usize },
    OutputSlotOccupied { seg: usize },
}
/// Validate a recorded placement against the entering tree before witness generation.
pub fn check_placement(c: &Consts24, segs: &[Seg], tree: &BlockStateTree, active: &[bool], slots: &[u32]) -> Result<(), PlacementError> {
    if slots.len() != segs.len() { return Err(PlacementError::Arity); }
    let is_active = |si: usize| active.is_empty() || active[si];
    let cap = 1u64 << tree.depth();
    let mut touched: std::collections::HashSet<u64> = std::collections::HashSet::new();
    for (si, s) in segs.iter().enumerate() {
        if !is_active(si) { continue; }
        let is_del = matches!(s.op, Op::InputDelete | Op::InputDeleteLock);
        let is_ins = matches!(s.op, Op::OutputInsert | Op::MaturedCoinbaseInsert | Op::BridgeRelease(..));
        if !is_del && !is_ins { continue; }
        let slot = slots[si] as u64;
        if slot >= cap { return Err(PlacementError::IndexOutOfRange { seg: si }); }
        let (c_leaf, _) = seg_leaves(c, s);
        if is_del {
            if tree.leaf_at(slot) != c_leaf { return Err(PlacementError::InputSlotMismatch { seg: si }); }
            if !touched.insert(slot) { return Err(PlacementError::InputSlotConsumed { seg: si }); }
        } else {
            if tree.leaf_at(slot) != crate::indexed_tree_w24::EMPTY { return Err(PlacementError::OutputSlotOccupied { seg: si }); }
            if !touched.insert(slot) { return Err(PlacementError::OutputSlotOccupied { seg: si }); }
        }
    }
    Ok(())
}

pub fn s_witness_streams(c: &Consts24, segs: &[Seg], mut tree: BlockStateTree, active: &[bool]) -> Vec<SegWitness> {
    let rprev = tree.clone();
    let is_active = |si: usize| active.is_empty() || active[si];
    let recorded = trace_slots();
    if let Some(r) = &recorded { assert_eq!(r.len(), segs.len(), "set_trace_slots: one slot per segment"); }
    let mut out = Vec::with_capacity(segs.len());
    for (si, s) in segs.iter().enumerate() {
        let seg_active = is_active(si);
        let (c_leaf, insert_leaf) = seg_leaves(c, s);
        let is_del = seg_active && matches!(s.op, Op::InputDelete | Op::InputDeleteLock);
        let is_ins = seg_active && matches!(s.op, Op::OutputInsert | Op::MaturedCoinbaseInsert | Op::BridgeRelease(..));
        let unchecked = forge_unchecked_placement();
        let idx = match (&recorded, is_del, is_ins) {
            (Some(r), true, _) => { let i = r[si] as u64; if !unchecked { assert_eq!(tree.leaf_at(i), c_leaf, "recorded input slot {i} does not hold the commitment (seg {si})"); } i }
            (Some(r), _, true) => { let i = r[si] as u64; if !unchecked { assert_eq!(tree.leaf_at(i), crate::indexed_tree_w24::EMPTY, "recorded output slot {i} is not EMPTY (seg {si})"); } i }
            (None, true, _) => tree.index_of(&c_leaf),
            _ => tree.next_index(),
        };
        let _ = insert_leaf;
        let rprev_leaf = if is_del { c_leaf } else { crate::indexed_tree_w24::EMPTY };
        out.push(SegWitness {
            idx,
            rprev_leaf,
            rp_sibs: rprev.path_at(idx),
            live_sibs: tree.path_at(idx),
        });
        if recorded.is_some() { apply_seg_to_state_at(c, &mut tree, s, seg_active, idx); } else { apply_seg_to_state(c, &mut tree, s, seg_active); }
    }
    LAST_SLOTS.with(|c| *c.borrow_mut() = out.iter().map(|w| w.idx as u32).collect());
    out
}
/// Apply a segment at an explicit slot: deletes need the commitment there, inserts an empty slot.
pub fn apply_seg_to_state_at(c: &Consts24, tree: &mut BlockStateTree, s: &Seg, active: bool, slot: u64) {
    let (c_leaf, insert_leaf) = seg_leaves(c, s);
    let st = seg_state(s, active, c_leaf, insert_leaf);
    if forge_unchecked_placement() {
        match st {
            SegState::Delete(_) => tree.forge_write_at(slot, crate::indexed_tree_w24::EMPTY),
            SegState::Insert(l) => tree.forge_write_at(slot, l),
            SegState::Untouched => {}
        }
        return;
    }
    match st {
        SegState::Delete(l) => { tree.remove_at(slot, &l); }
        SegState::Insert(l) => { tree.insert_at(slot, l); }
        SegState::Untouched => {}
    }
}


// The trace folds an entering leaf up the live path, which are from different trees; this matches
// the running root only on a consistent block. The AIR constraints, not this helper, reject the rest.
/// Fold a leaf up its sibling path at an index to the root it implies.
pub fn root_from_path(c: &Consts24, leaf: &Word12, sibs: &[Word12], index: u64) -> Word12 {
    let mut node = *leaf;
    for (l, s) in sibs.iter().enumerate() {
        node = if (index >> l) & 1 == 0 {
            crate::poseidon2_w24::hash_two_n12(c, &node, s)
        } else {
            crate::poseidon2_w24::hash_two_n12(c, s, &node)
        };
    }
    node
}

/// Typed failure of `reconstruct_live_sibs` on a malformed but decodable bundle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReconstructError {
    MissingSibling { seg: usize, level: usize },
    AnchorMismatch { seg: usize },
}

/// Rebuild the live sibling stream from the bundle's paths and the block's ops, without the tree.
pub fn reconstruct_live_sibs(
    c: &Consts24,
    depth: usize,
    segs: &[Seg],
    active: &[bool],
    paths: &[(u64, Word12, Vec<Word12>)],
    r_old: Option<Word12>,
) -> Result<(Vec<Vec<Word12>>, Option<Word12>), ReconstructError> {
    use crate::poseidon2_w24::hash_two_n12;
    let is_active = |si: usize| active.is_empty() || active[si];
    let mut node: std::collections::HashMap<(usize, u64), Word12> = std::collections::HashMap::new();
    for (idx, leaf, sibs) in paths {
        node.insert((0, *idx), *leaf);
        for (l, s) in sibs.iter().enumerate() {
            node.insert((l, (idx >> l) ^ 1), *s);
        }
    }
    let combine = |a: &Word12, b: &Word12, bit: u64| {
        if bit == 0 { hash_two_n12(c, a, b) } else { hash_two_n12(c, b, a) }
    };
    let mut out = Vec::with_capacity(segs.len());
    for (si, s) in segs.iter().enumerate() {
        let idx = paths[si].0;
        let mut live: Vec<Word12> = Vec::with_capacity(depth);
        for l in 0..depth {
            let s = *node
                .get(&(l, (idx >> l) ^ 1))
                .ok_or(ReconstructError::MissingSibling { seg: si, level: l })?;
            live.push(s);
        }
        out.push(live);
        let seg_active = is_active(si);
        let (c_leaf, insert_leaf) = seg_leaves(c, s);
        let new_leaf = match seg_state(s, seg_active, c_leaf, insert_leaf) {
            SegState::Delete(_) => crate::indexed_tree_w24::EMPTY,
            SegState::Insert(l) => l,
            SegState::Untouched => continue,
        };
        if let Some(r) = r_old {
            let (pidx, pleaf, psibs) = &paths[si];
            if root_from_path(c, pleaf, psibs, *pidx) != r {
                return Err(ReconstructError::AnchorMismatch { seg: si });
            }
        }
        node.insert((0, idx), new_leaf);
        let mut cur = new_leaf;
        for l in 0..depth {
            let p = idx >> l;
            let sib = *node
                .get(&(l, p ^ 1))
                .ok_or(ReconstructError::MissingSibling { seg: si, level: l })?;
            cur = combine(&cur, &sib, p & 1);
            node.insert((l + 1, p >> 1), cur);
        }
    }
    let r_new = node.get(&(depth, 0)).copied();
    Ok((out, r_new))
}

fn tx_ends(ops: &[Op]) -> Vec<Option<bool>> {
    let k = ops.len();
    let mut out = vec![None; k];
    let mut si = 0usize;
    while si < k {
        if matches!(ops[si], Op::InputDelete | Op::InputDeleteLock) {
            let mut j = si;
            let mut v2 = false;
            let mut n_in = 0usize;
            while j < k && matches!(ops[j], Op::InputDelete | Op::InputDeleteLock) {
                if ops[j] == Op::InputDeleteLock { v2 = true; }
                n_in += 1;
                j += 1;
            }
            let mut n_out = 0usize;
            while j < k && ops[j] == Op::OutputInsert { n_out += 1; j += 1; }
            if !forge_ignore_caps() {
                assert!(n_in <= crate::state_machine::MAX_INPUTS, "block AIR tx: n_in must be ≤ MAX_INPUTS");
                if v2 {
                    assert!(n_out <= 1, "block AIR v2 (BRIDGE_LOCK) tx: n_out must be ≤ 1 (def:bridgelock)");
                } else {
                    assert!(n_out <= crate::state_machine::MAX_OUTPUTS, "block AIR tx: n_out must be ≤ MAX_OUTPUTS");
                }
            }
            out[j - 1] = Some(v2);
            si = j;
        } else {
            si += 1;
        }
    }
    out
}

#[cfg(feature = "test-fixtures")]
thread_local! { static ESCAPE_V1_REGISTER: core::cell::Cell<bool> = const { core::cell::Cell::new(false) }; }
#[cfg(feature = "test-fixtures")]
pub use crate::digest_w24::set_forge_ignore_caps_for_test;
use crate::digest_w24::forge_ignore_caps;
#[cfg(feature = "test-fixtures")]
pub fn set_escape_v1_register_for_test(on: bool) { ESCAPE_V1_REGISTER.with(|c| c.set(on)); }
#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_LOCK_FOLD_WORDS: core::cell::Cell<Option<[Word12; 3]>> = const { core::cell::Cell::new(None) }; }
#[cfg(feature = "test-fixtures")]
pub fn set_forge_lock_fold_words_for_test(w: Option<[Word12; 3]>) { FORGE_LOCK_FOLD_WORDS.with(|c| c.set(w)); }
#[inline]
#[cfg(feature = "test-fixtures")]
fn forge_lock_fold_words() -> Option<[Word12; 3]> { FORGE_LOCK_FOLD_WORDS.with(|c| c.get()) }
#[cfg(not(feature = "test-fixtures"))]
fn forge_lock_fold_words() -> Option<[Word12; 3]> { None }
#[inline]
#[cfg(feature = "test-fixtures")]
fn escape_v1_register() -> bool { ESCAPE_V1_REGISTER.with(|c| c.get()) }
#[cfg(not(feature = "test-fixtures"))]
fn escape_v1_register() -> bool { false }
#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_TRUNCATED_LOCK: core::cell::Cell<bool> = const { core::cell::Cell::new(false) }; }
/// Lets the builder construct a lock-tx run with no BridgeLock op (the exact-fill forgery the
/// STXEW * SLKTX last-row gate targets, which has no native analog); returns the previous value.
#[cfg(feature = "test-fixtures")]
pub fn set_forge_truncated_lock_for_test(on: bool) -> bool { FORGE_TRUNCATED_LOCK.with(|c| c.replace(on)) }
#[inline]
#[cfg(feature = "test-fixtures")]
fn forge_truncated_lock_for_test() -> bool { FORGE_TRUNCATED_LOCK.with(|c| c.get()) }
#[cfg(not(feature = "test-fixtures"))]
fn forge_truncated_lock_for_test() -> bool { false }

thread_local! { static TRACE_BASE_FEE: core::cell::Cell<u64> = const { core::cell::Cell::new(BASE_FEE_GENESIS) }; }
/// Set the header base fee the trace builder prices fees at; returns the previous value.
pub fn set_trace_base_fee(b: u64) -> u64 { TRACE_BASE_FEE.with(|c| c.replace(b)) }
#[inline]
fn trace_base_fee() -> u64 { TRACE_BASE_FEE.with(|c| c.get()) }

thread_local! { static TRACE_PARENT: core::cell::Cell<(u64, u64, u64)> = const { core::cell::Cell::new((BASE_FEE_GENESIS, 0, 0)) }; }
/// Set the parent (base fee, payload length, load) the base fee is derived from.
pub fn set_trace_parent_triple(bb: u64, pl: u64, ld: u64) -> (u64, u64, u64) { TRACE_PARENT.with(|c| c.replace((bb, pl, ld))) }
#[inline]
pub fn trace_parent_triple() -> (u64, u64, u64) { TRACE_PARENT.with(|c| c.get()) }

pub fn block_tx_dig_seeds(c: &Consts24, segs: &[Seg], txfe: &[(u64, u64)]) -> Vec<Word12> {
    let lock_segs: Vec<&Seg> = segs.iter().filter(|s| s.op == Op::BridgeLock).collect();
    let mut seeds = Vec::new();
    let mut si = 0usize;
    let mut tx_idx = 0usize;
    let mut lock_idx = 0usize;
    while si < segs.len() {
        if matches!(segs[si].op, Op::InputDelete | Op::InputDeleteLock) {
            let mut j = si;
            let mut c_in: Vec<Word12> = Vec::new();
            let mut is_lock = false;
            while j < segs.len() && matches!(segs[j].op, Op::InputDelete | Op::InputDeleteLock) {
                if segs[j].op == Op::InputDeleteLock { is_lock = true; }
                c_in.push(commitment_of_12(c, segs[j].amount, &segs[j].owner, &segs[j].salt));
                j += 1;
            }
            let outs: Vec<usize> = {
                let mut o = Vec::new();
                while j < segs.len() && segs[j].op == Op::OutputInsert {
                    o.push(j);
                    j += 1;
                }
                o
            };
            let n_out = outs.len();
            let c_out: Vec<Word12> = outs
                .iter()
                .enumerate()
                .map(|(oi, &oj)| {
                    if oi + 1 == n_out {
                        crate::digest_w24::change_word(c, &segs[oj].owner, &segs[oj].salt)
                    } else {
                        commitment_of_12(c, segs[oj].amount, &segs[oj].owner, &segs[oj].salt)
                    }
                })
                .collect();
            let (fee, expiry) = txfe.get(tx_idx).copied().unwrap_or((u32::MAX as u64, u32::MAX as u64));
            let is_register = !escape_v1_register() && j < segs.len() && segs[j].op == Op::BridgeRegister;
            let seed = if is_lock {
                // A lock tx normally carries its BridgeLock op; a truncated lock-tx run (the
                // exact-fill forgery the STXEW * SLKTX last-row gate targets) has none, and only
                // the test seam may construct that shape.
                let lk = if lock_idx < lock_segs.len() {
                    Some(lock_segs[lock_idx])
                } else if forge_truncated_lock_for_test() {
                    None
                } else {
                    panic!("lock tx without a BridgeLock segment");
                };
                lock_idx += 1;
                match lk {
                    Some(lk) => crate::digest_w24::seed_lock(c, &c_in, &c_out, fee, expiry, &lk.owner, &lk.salt, lk.amount, crate::signing_domain::trace_signing_domain()),
                    None => crate::digest_w24::seed_lock(c, &c_in, &c_out, fee, expiry, &ZERO12, &ZERO12, 0, crate::signing_domain::trace_signing_domain()),
                }
            } else if is_register {
                crate::digest_w24::seed_register(c, &c_in, &c_out, fee, expiry, &segs[j].owner, crate::signing_domain::trace_signing_domain())
            } else {
                crate::digest_w24::seed(c, &c_in, &c_out, fee, expiry, crate::signing_domain::trace_signing_domain())
            };
            seeds.push(seed);
            tx_idx += 1;
            si = j;
        } else {
            si += 1;
        }
    }
    seeds
}

/// The signed message per active delete, as supplied or derived, in delete order.
pub fn effective_msgs(c: &Consts24, segs: &[Seg], txfe: &[(u64, u64)], msgs: &[Word12], active: &[bool]) -> Vec<Word12> {
    if !msgs.is_empty() {
        return msgs.to_vec();
    }
    let is_active = |i: usize| active.is_empty() || active[i];
    let seeds = block_tx_dig_seeds(c, segs, txfe);
    let mut out = Vec::new();
    let mut si = 0usize;
    let mut tx_idx = 0usize;
    while si < segs.len() {
        if is_active(si) && matches!(segs[si].op, Op::InputDelete | Op::InputDeleteLock) {
            let mut j = si;
            let mut n_del = 0usize;
            while j < segs.len() && is_active(j) && matches!(segs[j].op, Op::InputDelete | Op::InputDeleteLock) { n_del += 1; j += 1; }
            let msg = crate::air::multi_wots_batch24::tx_message(c, &seeds[tx_idx]);
            tx_idx += 1;
            for _ in 0..n_del { out.push(msg); }
            while j < segs.len() && is_active(j) && segs[j].op == Op::OutputInsert { j += 1; }
            si = j;
        } else {
            si += 1;
        }
    }
    out
}

/// Per-segment values of the transaction-digest accumulator that the carried constraint checks.
pub fn dig_thread(c: &Consts24, segs: &[Seg], txfe: &[(u64, u64)], active: &[bool]) -> Vec<(Word12, Word12, Word12, bool)> {
    let is_active = |i: usize| active.is_empty() || active[i];
    let is_del = |i: usize| is_active(i) && matches!(segs[i].op, Op::InputDelete | Op::InputDeleteLock);
    let is_out = |i: usize| is_active(i) && segs[i].op == Op::OutputInsert;
    let mut out = Vec::with_capacity(segs.len());
    let mut acc = ZERO12;
    let mut tx_idx = 0usize;
    let mut si = 0usize;
    while si < segs.len() {
        if is_del(si) {
            let mut j = si;
            while j < segs.len() && is_del(j) { j += 1; }
            let out_start = j;
            while j < segs.len() && is_out(j) { j += 1; }
            let ni = out_start - si;
            let no = j - out_start;
            let (fee, exp) = txfe.get(tx_idx).copied().unwrap_or((u32::MAX as u64, u32::MAX as u64));
            let is_register = !escape_v1_register() && j < segs.len() && segs[j].op == Op::BridgeRegister;
            let w0 = if segs[si].op == Op::InputDeleteLock {
                crate::digest_w24::struct_word_lock(ni, no, fee, exp, crate::signing_domain::trace_signing_domain())
            } else if is_register {
                crate::digest_w24::struct_word_register(ni, no, fee, exp, crate::signing_domain::trace_signing_domain())
            } else {
                crate::digest_w24::struct_word(ni, no, fee, exp, crate::signing_domain::trace_signing_domain())
            };
            for kk in si..out_start {
                let digin = if kk == si { w0 } else { acc };
                let cp = commitment_of_12(c, segs[kk].amount, &segs[kk].owner, &segs[kk].salt);
                acc = hash_two_n12(c, &digin, &cp);
                out.push((digin, acc, cp, true));
            }
            for (oi, kk) in (out_start..out_start + no).enumerate() {
                let digin = acc;
                let cp = if oi + 1 == no {
                    crate::digest_w24::change_word(c, &segs[kk].owner, &segs[kk].salt)
                } else {
                    commitment_of_12(c, segs[kk].amount, &segs[kk].owner, &segs[kk].salt)
                };
                acc = hash_two_n12(c, &digin, &cp);
                out.push((digin, acc, cp, true));
            }
            tx_idx += 1;
            si = out_start + no;
        } else {
            out.push((acc, acc, ZERO12, false));
            si += 1;
        }
    }
    out
}

fn floor_outputs(ops: &[Op]) -> Vec<bool> {
    let k = ops.len();
    let mut out = vec![false; k];
    let mut si = 0usize;
    while si < k {
        if matches!(ops[si], Op::InputDelete | Op::InputDeleteLock) {
            let mut j = si;
            while j < k && matches!(ops[j], Op::InputDelete | Op::InputDeleteLock) { j += 1; }
            let out_start = j;
            while j < k && ops[j] == Op::OutputInsert { j += 1; }
            if j - out_start >= 2 {
                for s in out.iter_mut().take(j).skip(out_start) { *s = true; }
            }
            si = j;
        } else {
            si += 1;
        }
    }
    out
}

fn order(node: &Word12, sib: &Word12, bit: bool) -> [F; W2] {
    let mut s = [F::zero(); W2];
    let (l, r) = if bit { (sib, node) } else { (node, sib) };
    s[..N2].copy_from_slice(l);
    s[N2..].copy_from_slice(r);
    s
}

/// Height used by standalone and test builds for coinbase salts; production uses the real height.
pub const STANDALONE_HEIGHT: u64 = 0;

/// The coinbase salt the standalone builders assign to the `index`-th coinbase output.
pub fn standalone_cb_salt(c: &Consts24, index: u64) -> Word12 {
    crate::hash::coinbase_salt_12(c, STANDALONE_HEIGHT, index)
}


fn lo(a: u64) -> u32 { (a & 0xFFFF) as u32 }
fn hi(a: u64) -> u32 { ((a >> 16) & 0xFFFF) as u32 }
fn put_bits(v: &mut [F], base: usize, val: u64) { for k in 0..16 { v[base + k] = F::from_bool((val >> k) & 1 == 1); } }
fn put_bits_n(v: &mut [F], base: usize, val: u64, n: usize) { for k in 0..n { v[base + k] = F::from_bool((val >> k) & 1 == 1); } }

/// Build a block trace; returns the trace and the entering and resulting roots.
pub fn build_trace(c: &Consts24, depth: usize, emission: u64, segs: &[Seg]) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_trace_msgs(c, depth, emission, segs, &[])
}

/// `build_trace` binding each spend's signed message into the message digest.
pub fn build_trace_msgs(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], msgs: &[Word12]) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_trace_msgs_min(c, depth, emission, segs, msgs, 0)
}

/// `build_trace_msgs` with a minimum trace height.
pub fn build_trace_msgs_min(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], msgs: &[Word12], min_rows: usize) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_trace_msgs_min_active(c, depth, emission, segs, msgs, min_rows, &[])
}

/// `build_trace_msgs_min` with an activity mask for class-padding segments.
#[allow(clippy::too_many_arguments)]
pub fn build_trace_msgs_min_active(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], msgs: &[Word12], min_rows: usize, active: &[bool]) -> (RowMajorMatrix<F>, Word12, Word12) {
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for (si, s) in segs.iter().enumerate() {
        let act = active.is_empty() || active[si];
        if act && matches!(s.op, Op::InputDelete | Op::InputDeleteLock) {
            tree.insert(commitment_of_12(c, s.amount, &s.owner, &s.salt));
        }
    }
    build_from_min_active(c, depth, emission, segs, tree, msgs, min_rows, active, &[], 0)
}

/// `build_trace_msgs_min_active` with each transaction's fee ceiling and expiry height.
#[allow(clippy::too_many_arguments)]
pub fn build_trace_expiry(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], msgs: &[Word12], min_rows: usize, active: &[bool], txfe: &[(u64, u64)], block_height: u64) -> (RowMajorMatrix<F>, Word12, Word12) {
    let mut tree = BlockStateTree::new(c.clone(), depth);
    for (si, s) in segs.iter().enumerate() {
        let act = active.is_empty() || active[si];
        if act && matches!(s.op, Op::InputDelete | Op::InputDeleteLock) {
            tree.insert(commitment_of_12(c, s.amount, &s.owner, &s.salt));
        }
    }
    build_from_min_active(c, depth, emission, segs, tree, msgs, min_rows, active, txfe, block_height)
}

/// Build a block against a live chain tree that already holds the inputs.
pub fn build_trace_on(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], start: &BlockStateTree) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_from(c, depth, emission, segs, start.clone(), &[])
}

/// `build_trace_on` at an explicit block height, used for salts and the height PI.
pub fn build_trace_on_height(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], start: &BlockStateTree, block_height: u64) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_from_min_active(c, depth, emission, segs, start.clone(), &[], 0, &[], &[], block_height)
}

/// `build_trace_on` with signed messages and a minimum trace height.
pub fn build_trace_msgs_on_min(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    msgs: &[Word12],
    min_rows: usize,
    start: &BlockStateTree,
) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_from_min(c, depth, emission, segs, start.clone(), msgs, min_rows)
}

/// `build_trace_msgs_on_min` with an activity mask for class-padding segments.
#[allow(clippy::too_many_arguments)]
#[allow(clippy::too_many_arguments)]
pub fn build_trace_msgs_on_min_active(
    c: &Consts24,
    depth: usize,
    emission: u64,
    segs: &[Seg],
    msgs: &[Word12],
    min_rows: usize,
    start: &BlockStateTree,
    active: &[bool],
    txfe: &[(u64, u64)],
    block_height: u64,
) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_from_min_active(c, depth, emission, segs, start.clone(), msgs, min_rows, active, txfe, block_height)
}

fn build_from(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], tree: BlockStateTree, msgs: &[Word12]) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_from_min(c, depth, emission, segs, tree, msgs, 0)
}

fn build_from_min(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], tree: BlockStateTree, msgs: &[Word12], min_rows: usize) -> (RowMajorMatrix<F>, Word12, Word12) {
    build_from_min_active(c, depth, emission, segs, tree, msgs, min_rows, &[], &[], 0)
}

/// Per-segment witnesses plus the entering and post-block roots from a held tree.
pub fn roots_and_witnesses(c: &Consts24, segs: &[Seg], tree: &BlockStateTree, active: &[bool]) -> (Vec<SegWitness>, Word12, Word12) {
    let witnesses = s_witness_streams(c, segs, tree.clone(), active);
    let (r_old, r_new) = block_roots(c, segs, tree, active);
    (witnesses, r_old, r_new)
}

/// The entering and post-block roots alone.
pub fn block_roots(c: &Consts24, segs: &[Seg], tree: &BlockStateTree, active: &[bool]) -> (Word12, Word12) {
    let is_active = |si: usize| active.is_empty() || active[si];
    let r_old = tree.root();
    let recorded = trace_slots();
    if let Some(r) = &recorded { assert_eq!(r.len(), segs.len(), "block_roots: one recorded slot per segment"); }
    let r_new = {
        let mut t = tree.clone();
        for (si, s) in segs.iter().enumerate() {
            match &recorded {
                Some(r) => apply_seg_to_state_at(c, &mut t, s, is_active(si), r[si] as u64),
                None => apply_seg_to_state(c, &mut t, s, is_active(si)),
            }
        }
        t.root()
    };
    (r_old, r_new)
}

#[allow(clippy::too_many_arguments)]
fn build_from_min_active(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], tree: BlockStateTree, msgs: &[Word12], min_rows: usize, active: &[bool], txfe: &[(u64, u64)], block_height: u64) -> (RowMajorMatrix<F>, Word12, Word12) {
    let (witnesses, r_old, r_new) = roots_and_witnesses(c, segs, &tree, active);
    build_from_witnesses(c, depth, emission, segs, msgs, min_rows, active, txfe, block_height, &witnesses, r_old, r_new)
}

/// Build a trace from precomputed segment witnesses, with an activity mask.
#[allow(clippy::too_many_arguments)]
pub fn build_from_witnesses(c: &Consts24, depth: usize, emission: u64, segs: &[Seg], msgs: &[Word12], min_rows: usize, active: &[bool], txfe: &[(u64, u64)], block_height: u64, witnesses: &[SegWitness], r_old: Word12, r_new: Word12) -> (RowMajorMatrix<F>, Word12, Word12) {
    let is_active = |si: usize| active.is_empty() || active[si];
    let h = depth + 2;
    let k = segs.len();
    assert!(h.is_power_of_two());
    let total = core::cmp::max(k * h, min_rows).next_power_of_two();

    assert_eq!(witnesses.len(), segs.len(), "build_from_witnesses: one witness per segment");
    LAST_SLOTS.with(|c| *c.borrow_mut() = witnesses.iter().map(|w| w.idx as u32).collect());
    for (si, w) in witnesses.iter().enumerate() {
        assert_eq!(w.rp_sibs.len(), depth, "witness[{si}].rp_sibs len != state depth");
        assert_eq!(w.live_sibs.len(), depth, "witness[{si}].live_sibs len != state depth");
    }
    let r = r_old;

    let mut v = vec![F::zero(); total * WIDTH];
    let (mut ain, mut aout, mut acb) = ([0u32; 2], [0u32; 2], [0u32; 2]);
    let mut pending = [0u32; 2];
    let mut osum = [0u32; 2];
    let mut nin = 0u32;
    let mut nout = 0u32;
    let mut prev_del_c = false;
    let mut prev_out_c;
    let tx_end = tx_ends(&segs.iter().map(|s| s.op).collect::<Vec<_>>());
    let floor_out = floor_outputs(&segs.iter().map(|s| s.op).collect::<Vec<_>>());
    let lock_amts: Vec<u64> =
        segs.iter().filter(|s| s.op == Op::BridgeLock).map(|s| s.amount).collect();
    let mut v2_seen = 0usize;
    let mut sec_by_seg: Vec<(u64, u64)> = vec![(0, 0); segs.len()];
    let mut rel_fee_by_seg: Vec<(u64, u64)> = vec![(0, 0); segs.len()];

    let set = |v: &mut [F], row: usize, ino: &[F; W2], inn: &[F; W2], onode: &Word12, nnode: &Word12,
               sib: &Word12, bit: bool, cur: &Word12, ain: &[u32; 2], aout: &[u32; 2], acb: &[u32; 2]| {
        let b = row * WIDTH;
        v[b + INO..b + INO + W2].copy_from_slice(ino);
        v[b + INN..b + INN + W2].copy_from_slice(inn);
        v[b + ONODE..b + ONODE + N2].copy_from_slice(onode);
        v[b + NNODE..b + NNODE + N2].copy_from_slice(nnode);
        v[b + SIB..b + SIB + N2].copy_from_slice(sib);
        v[b + BIT] = F::from_bool(bit);
        v[b + CR..b + CR + N2].copy_from_slice(cur);
        v[b + AIN] = F::new(ain[0]); v[b + AIN + 1] = F::new(ain[1]);
        v[b + AOUT] = F::new(aout[0]); v[b + AOUT + 1] = F::new(aout[1]);
        v[b + ACB] = F::new(acb[0]); v[b + ACB + 1] = F::new(acb[1]);
        v[b + PO..b + PO + PB2].copy_from_slice(&perm_block(c, ino).0);
        v[b + PN..b + PN + PB2].copy_from_slice(&perm_block(c, inn).0);
    };
    let z = Word12::default();

    let mut payload_per_tx: Vec<u64> = Vec::new();
    for (si, s) in segs.iter().enumerate() {
        let cur = root_from_path(c, &witnesses[si].rprev_leaf, &witnesses[si].live_sibs, witnesses[si].idx);
        let (c_leaf, insert_leaf) = seg_leaves(c, s);
        let aw = seg_amount_word(s);
        let seg_active = is_active(si);
        let is_del = seg_active && matches!(s.op, Op::InputDelete | Op::InputDeleteLock);
        let idx = witnesses[si].idx;
        let sibs = witnesses[si].live_sibs.clone();
        let bits = index_bits(idx, depth);
        let row0 = si * h;
        match s.op {
            Op::InputDelete | Op::InputDeleteLock if seg_active => {
                ain[0] += lo(s.amount); ain[1] += hi(s.amount);
                let txstart = !prev_del_c;
                if txstart { pending = [lo(s.amount), hi(s.amount)]; nin = 1; nout = 0; }
                else { pending[0] += lo(s.amount); pending[1] += hi(s.amount); nin += 1; }
                osum = [0, 0];
            }
            Op::OutputInsert if seg_active => { aout[0] += lo(s.amount); aout[1] += hi(s.amount); osum[0] += lo(s.amount); osum[1] += hi(s.amount); nout += 1; }
            Op::BridgeLock if seg_active => { aout[0] += lo(s.amount); aout[1] += hi(s.amount); }
            Op::BridgeRelease(..) | Op::BridgeRegister | Op::MaturedCoinbaseInsert => {}
            Op::CoinbaseInsert => { acb[0] += lo(s.amount); acb[1] += hi(s.amount); }
            _ => {}
        }
        prev_del_c = is_del;
        prev_out_c = seg_active && s.op == Op::OutputInsert;
        let aw0: Word12 = if s.op == Op::BridgeRegister { s.owner } else { aw };
        let inner = hash_two_n12(c, &aw0, &s.owner);
        let mut in0 = [F::zero(); W2]; in0[..N2].copy_from_slice(&aw0); in0[N2..].copy_from_slice(&s.owner);
        set(&mut v, row0, &in0, &[F::zero(); W2], &z, &z, &z, false, &cur, &ain, &aout, &acb);
        let mut in1 = [F::zero(); W2]; in1[..N2].copy_from_slice(&inner); in1[N2..].copy_from_slice(&s.salt);
        set(&mut v, row0 + 1, &in1, &[F::zero(); W2], &inner, &z, &z, false, &cur, &ain, &aout, &acb);
        if s.op != Op::BridgeRegister {
            put_bits(&mut v, row0 * WIDTH + ARLO, lo(s.amount) as u64);
            put_bits(&mut v, row0 * WIDTH + ARHI, hi(s.amount) as u64);
        }
        let next_out_c = si + 1 < segs.len() && is_active(si + 1) && segs[si + 1].op == Op::OutputInsert;
        let floor_this = seg_active
            && ((s.op == Op::OutputInsert && (prev_out_c || next_out_c))
                || matches!(s.op, Op::BridgeRelease(..)));
        let borrow2 = |amount: u64, thr: u64| -> (i64, i64, i64, i64) {
            let (a_lo, a_hi) = (lo(amount) as i64, hi(amount) as i64);
            let (tlo, thi) = ((thr & 0xFFFF) as i64, ((thr >> 16) & 0xFFFF) as i64);
            let t = a_lo - tlo;
            let (dlo, b1) = if t >= 0 { (t, 0i64) } else { (t + 65536, 1) };
            let t2 = a_hi - thi - b1;
            let (dhi, b2) = if t2 >= 0 { (t2, 0i64) } else { (t2 + 65536, 1) };
            (dlo, dhi, b1, b2)
        };
        if floor_this {
            let (dlo, dhi, b1, b2) = borrow2(s.amount, crate::state_machine::FLOOR);
            let b = row0 * WIDTH;
            put_bits(&mut v, b + CDLO, (dlo as u64) & 0xFFFF);
            put_bits(&mut v, b + CDHI, (dhi as u64) & 0xFFFF);
            v[b + CB1] = F::from_bool(b1 == 1);
            v[b + CB2] = F::from_bool(b2 == 1);
        }
        if s.op == Op::BridgeLock {
            let (dlo, dhi, b1, b2) = borrow2(s.amount, crate::state_machine::MIN_LOCK_AMOUNT);
            let b = row0 * WIDTH;
            put_bits(&mut v, b + LKDLO, (dlo as u64) & 0xFFFF);
            put_bits(&mut v, b + LKDHI, (dhi as u64) & 0xFFFF);
            v[b + LKB1] = F::from_bool(b1 == 1);
            v[b + LKB2] = F::from_bool(b2 == 1);
        }
        if let Op::BridgeRelease(_, gross) = s.op {
            if seg_active {
                let (glo, ghi) = ((gross & 0xFFFF) as u64, ((gross >> 16) & 0xFFFF) as u64);
                let rbps = crate::state_machine::release_fee_bps(block_height) as u128;
                let prod = (gross as u128) * rbps;
                let rf = (prod / 10_000u128) as u64;
                let rem = (prod % 10_000u128) as u64;
                let (rflo, rfhi) = (rf & 0xFFFF, (rf >> 16) & 0xFFFF);
                for r in 0..h {
                    let rb = (row0 + r) * WIDTH;
                    v[rb + RELG_LO] = F::new(glo as u32);
                    v[rb + RELG_HI] = F::new(ghi as u32);
                    v[rb + RELF_LO] = F::new(rflo as u32);
                    v[rb + RELF_HI] = F::new(rfhi as u32);
                }
                let b = row0 * WIDTH;
                put_bits(&mut v, b + RELG_BITS, glo);
                put_bits(&mut v, b + RELG_BITS + 16, ghi);
                let (mdlo, mdhi, mb1, _mb2) = borrow2(crate::state_machine::MAX_RELEASE_AMOUNT, gross);
                put_bits(&mut v, b + RELMAX_DLO, (mdlo as u64) & 0xFFFF);
                put_bits(&mut v, b + RELMAX_DHI, (mdhi as u64) & 0xFFFF);
                v[b + RELMAX_B1] = F::from_bool(mb1 == 1);
                put_bits(&mut v, b + RELFB, rflo);
                put_bits(&mut v, b + RELFB + 16, rfhi);
                put_bits_n(&mut v, b + RELR, rem & 0x3FFF, 14);
                put_bits_n(&mut v, b + RELRD, 9_999u64.wrapping_sub(rem) & 0x3FFF, 14);
                let c_div = (rfhi as i64) * 10_000 - (rbps as i64) * (ghi as i64);
                put_bits_n(&mut v, b + RELC, ((c_div + (1 << 14)) as u64) & 0x7FFF, 15);
                let net_raw = (lo(s.amount) as u64) + rflo;
                v[b + RELNC] = F::from_bool(net_raw >= 65_536);
                rel_fee_by_seg[si] = (rflo, rfhi);
            }
        }
        let (mut onode, mut nnode) = match seg_state(s, seg_active, c_leaf, insert_leaf) {
            SegState::Delete(l) => (l, z),
            SegState::Insert(l) => (z, l),
            SegState::Untouched => (z, z),
        };
        for r in 0..depth {
            let ino = order(&onode, &sibs[r], bits[r]);
            let inn = order(&nnode, &sibs[r], bits[r]);
            set(&mut v, row0 + 2 + r, &ino, &inn, &onode, &nnode, &sibs[r], bits[r], &cur, &ain, &aout, &acb);
            onode = perm_block(c, &ino).1;
            nnode = perm_block(c, &inn).1;
        }
        debug_assert_eq!(onode, cur, "old fold must reproduce the entering root");
        {
            let s_op = seg_active && matches!(s.op, Op::InputDelete | Op::InputDeleteLock | Op::OutputInsert | Op::MaturedCoinbaseInsert | Op::BridgeRelease(..));
            let forge = forge_leaf_slots();
            let (wlo, whi) = if let Some(f) = &forge { (f.leaf[si] & 0xFFFF, f.leaf[si] >> 16) }
                else if s_op { ((idx & 0xFFFF) as u32, (idx >> 16) as u32) } else { (0, 0) };
            let (mut alo, mut ahi) = (0u32, 0u32);
            for r in 0..h {
                let b = (row0 + r) * WIDTH;
                let (rlo, rhi) = forge.as_ref()
                    .and_then(|f| f.row_override.iter().find(|(sg, rr, _)| *sg == si && *rr == r).map(|(_, _, x)| (x & 0xFFFF, x >> 16)))
                    .unwrap_or((wlo, whi));
                v[b + IDXLO_W] = F::new(rlo); v[b + IDXHI_W] = F::new(rhi);
                v[b + SOPW] = F::from_bool(s_op);
                v[b + IDXLO] = F::new(alo); v[b + IDXHI] = F::new(ahi);
                if r >= 2 {
                    let l = (r - 2) as u32;
                    let bitv = bits[l as usize] as u32;
                    let (dlo, dhi) = if l < 16 { (bitv << l, 0) } else { (0, bitv << (l - 16)) };
                    if r + 1 == h { v[b + IDXFLO] = F::new(alo + dlo); v[b + IDXFHI] = F::new(ahi + dhi); }
                    alo += dlo; ahi += dhi;
                }
            }
            debug_assert!(forge.is_some() || !s_op || (alo == wlo && ahi == whi), "slot accumulator must reproduce the segment's slot");
        }
        let rp_leaf = if is_del { c_leaf } else { z };
        let rp_sibs = witnesses[si].rp_sibs.clone();
        let mut rpnode = rp_leaf;
        for rr in 0..depth {
            let rpin = order(&rpnode, &rp_sibs[rr], bits[rr]);
            let b = (row0 + 2 + rr) * WIDTH;
            v[b + RPNODE..b + RPNODE + N2].copy_from_slice(&rpnode);
            v[b + RPSIB..b + RPSIB + N2].copy_from_slice(&rp_sibs[rr]);
            v[b + RPIN..b + RPIN + W2].copy_from_slice(&rpin);
            rpnode = perm_block(c, &rpin).1;
        }
        for r in 0..h {
            let b = (row0 + r) * WIDTH;
            v[b + IAMT] = F::new(pending[0]); v[b + IAMT + 1] = F::new(pending[1]);
            v[b + OSUM] = F::new(osum[0]); v[b + OSUM + 1] = F::new(osum[1]);
            v[b + NIN] = F::new(nin); v[b + NOUT] = F::new(nout);
        }
        if let Some(is_v2) = tx_end[si] {
            let (il, ih) = (pending[0] as i64, pending[1] as i64);
            let (ol, oh) = (osum[0] as i64, osum[1] as i64);
            let base = (row0 + h - 1) * WIDTH;
            let a_lock: i64 = if is_v2 {
                let a = lock_amts.get(v2_seen).copied().unwrap_or(0);
                v2_seen += 1;
                a as i64 - forge_lock_word_delta() as i64
            } else { 0 };
            let (alo, ahi) = (a_lock & 0xFFFF, (a_lock >> 16) & 0xFFFF);
            let reg_fee: i64 = if !escape_v1_register() && si + 1 < segs.len() && segs[si + 1].op == Op::BridgeRegister {
                crate::bridge_register::REGISTRATION_FEE as i64
            } else { 0 };
            let (rlo, _rhi) = (reg_fee & 0xFFFF, (reg_fee >> 16) & 0xFFFF);
            let sin_gross = (il + ih * 65536) as u64;
            let sec = crate::state_machine::sec_fee(block_height, sin_gross) as i64;
            let (sec_lo, sec_hi) = (sec & 0xFFFF, (sec >> 16) & 0xFFFF);
            let fee = (il + ih * 65536) - (ol + oh * 65536) - a_lock - reg_fee - sec;
            let (fee_lo, fee_hi) = (fee & 0xFFFF, (fee >> 16) & 0xFFFF);
            let q = (il - ol - alo - rlo - fee_lo - sec_lo) / 65536;
            {
                let bps = crate::state_machine::sec_fee_bps(block_height) as i64;
                let r = bps * sin_gross as i64 - sec * 10_000;
                let c = sec_hi * 10_000 - bps * ih;
                debug_assert_eq!(bps * il - sec_lo * 10_000 - r, c * 65536, "lo identity");
                debug_assert!((0..10_000).contains(&r), "remainder must be in [0, 10^4)");
                v[base + SEC_LO] = F::new((sec_lo & 0xFFFF) as u32);
                v[base + SEC_HI] = F::new((sec_hi & 0xFFFF) as u32);
                put_bits(&mut v, base + SECBITS, (sec_lo as u64) & 0xFFFF);
                put_bits(&mut v, base + SECBITS + 16, (sec_hi as u64) & 0xFFFF);
                put_bits_n(&mut v, base + SECR, (r as u64) & 0x3FFF, 14);
                put_bits_n(&mut v, base + SECRD, ((9_999 - r) as u64) & 0x3FFF, 14);
                put_bits_n(&mut v, base + SECC, ((c + (1 << 14)) as u64) & 0x7FFF, 15);
                sec_by_seg[si] = ((sec_lo & 0xFFFF) as u64, (sec_hi & 0xFFFF) as u64);
                let raw = fee_lo + sec_lo;
                let cf = if raw >= 65536 { 1i64 } else { 0 };
                let (fs_lo, fs_hi) = (raw - cf * 65536, fee_hi + sec_hi + cf);
                v[base + FSUM_LO] = F::new((fs_lo & 0xFFFF) as u32);
                v[base + FSUM_HI] = F::new((fs_hi & 0xFFFF) as u32);
                v[base + FSUMC] = F::from_bool(cf == 1);
                put_bits(&mut v, base + FSUMB, (fs_lo as u64) & 0xFFFF);
                put_bits(&mut v, base + FSUMB + 16, (fs_hi as u64) & 0xFFFF);
            }
            put_bits(&mut v, base + FDLO, ((q + 64) as u64) & 0xFFFF);
            v[base + FEE_LO] = F::new((fee_lo & 0xFFFF) as u32);
            v[base + FEE_HI] = F::new((fee_hi & 0xFFFF) as u32);
            if is_v2 {
                v[base + LKA] = F::new(alo as u32);
                v[base + LKA + 1] = F::new(ahi as u32);
            }
            use crate::state_machine::{WIRE_FIXED, WIRE_LOCK_EXTRA, WIRE_V3_EXTRA, WIRE_PER_INPUT, WIRE_PER_OUTPUT, VSIZE_REF};
            let bf = trace_base_fee();
            let is_v3 = !escape_v1_register() && si + 1 < segs.len() && segs[si + 1].op == Op::BridgeRegister;
            let ver_extra: u64 = if is_v2 { WIRE_LOCK_EXTRA } else if is_v3 { WIRE_V3_EXTRA } else { 0 };
            let vsz = WIRE_FIXED + ver_extra + WIRE_PER_INPUT * nin as u64 + WIRE_PER_OUTPUT * nout as u64;
            payload_per_tx.push(vsz);
            put_bits_n(&mut v, base + VW0, vsz & 0xFF, 8);
            put_bits_n(&mut v, base + VW1, (vsz >> 8) & 0xFF, 8);
            put_bits_n(&mut v, base + VW2, (vsz >> 16) & 0x3, 2);
            let prod = bf as u128 * vsz as u128;
            let r = (prod % VSIZE_REF as u128) as u64;
            debug_assert_eq!((prod / VSIZE_REF as u128) as i128, fee as i128,
                "witness: derived fee ⌊bf·vsize/VSIZE_REF⌋ must equal the built surplus (block amounts must conserve at trace_base_fee)");
            put_bits_n(&mut v, base + FDR, r, 13);
            put_bits_n(&mut v, base + FDRD, (VSIZE_REF - 1).wrapping_sub(r), 13);
            let (b0, b1) = (bf & 0xFFFF, (bf >> 16) & 0xFFFF);
            let (w0, w1, w2) = (vsz & 0xFF, (vsz >> 8) & 0xFF, (vsz >> 16) & 0x3);
            let (g0, g1) = ((VSIZE_REF & 0xFF) as i128, (VSIZE_REF >> 8) as i128);
            let (flo, fhi) = (fee_lo as i128, fee_hi as i128);
            let dd = [
                (b0 * w0) as i128 - flo * g0 - r as i128,
                (b0 * w1) as i128 - flo * g1,
                (b0 * w2) as i128 + (b1 * w0) as i128 - fhi * g0,
                (b1 * w1) as i128 - fhi * g1,
                (b1 * w2) as i128,
            ];
            let dcbase = [DC0, DC1, DC2, DC3];
            let mut carry: i128 = 0;
            for k in 0..5 {
                let t = dd[k] + carry;
                debug_assert_eq!(t.rem_euclid(256), 0, "witness: base-2^8 reconciliation digit must be 0 (k={k})");
                carry = t / 256;
                if k < 4 { put_bits_n(&mut v, base + dcbase[k], (carry + (1 << 17)) as u64, 18); }
            }
            debug_assert_eq!(carry, 0, "witness: final carry c4 must be 0");
            put_bits_n(&mut v, base + NINCAP, 32u64.wrapping_sub(nin as u64), 6);
            put_bits_n(&mut v, base + NOUTCAP, 32u64.wrapping_sub(nout as u64), 6);
            if is_v2 { put_bits_n(&mut v, base + NOUTL, 1u64.wrapping_sub(nout as u64), 1); }
        }
    }
    let mut prev_del = false;
    let mut any_del = false;
    let mut prev_out = false;
    let mut prev_mat = false;
    let mut mat2_acc = 0u32;
    let mut txidx = 0u32;
    let (era2_slot, era2_rem, era2_remd, era2_d, era2_b) = {
        use crate::state_machine::HALVING_INTERVAL;
        let era = block_height / HALVING_INTERVAL;
        let t = 27 * HALVING_INTERVAL;
        let (hl, hh) = ((block_height & 0xFFFF) as i64, ((block_height >> 16) & 0xFFFF) as i64);
        let (tl, th) = ((t & 0xFFFF) as i64, ((t >> 16) & 0xFFFF) as i64);
        let x = hl - tl; let (dlo, b1) = if x >= 0 { (x, 0i64) } else { (x + 65536, 1) };
        let y = hh - th - b1; let (dhi, b2) = if y >= 0 { (y, 0i64) } else { (y + 65536, 1) };
        if era >= 27 {
            (27usize, 0u32, 0u32, (dlo as u32, dhi as u32), (b1 as u32, b2 as u32))
        } else {
            let rem = (block_height % HALVING_INTERVAL) as u32;
            (era as usize, rem, (HALVING_INTERVAL - 1) as u32 - rem, (dlo as u32, dhi as u32), (b1 as u32, b2 as u32))
        }
    };
    let mut sec_acc = [0u64; 2];
    let mut rel_fee_acc = [0u64; 2];
    let mut prev_brg = false;
    let mut any_brg = false;
    let mut any_rel = false;
    let mut txend = 0u32;
    let mut payload_acc = 0u64;
    let mut tx_end_idx = 0usize;
    let mut seg_acc = 0u32;
    let mut nin_acc = 0u32;
    let mut rel_acc = 0u32;
    let lock_tx_seg = {
        let mut m = vec![false; k];
        let mut si2 = 0usize;
        while si2 < k {
            if matches!(segs[si2].op, Op::InputDelete | Op::InputDeleteLock) {
                let mut j = si2;
                let mut is_lock = false;
                while j < k && matches!(segs[j].op, Op::InputDelete | Op::InputDeleteLock) {
                    if segs[j].op == Op::InputDeleteLock { is_lock = true; }
                    j += 1;
                }
                while j < k && segs[j].op == Op::OutputInsert { j += 1; }
                let mut end = j;
                if is_lock && end < k && segs[end].op == Op::BridgeLock { end += 1; }
                if is_lock { for kk in si2..end { m[kk] = true; } }
                si2 = end;
            } else { si2 += 1; }
        }
        m
    };
    let reg_tx_seg = {
        let mut m = vec![false; k];
        let mut si2 = 0usize;
        while si2 < k && !escape_v1_register() {
            if matches!(segs[si2].op, Op::InputDelete | Op::InputDeleteLock) {
                let mut j = si2;
                while j < k && matches!(segs[j].op, Op::InputDelete | Op::InputDeleteLock) { j += 1; }
                while j < k && segs[j].op == Op::OutputInsert { j += 1; }
                let is_reg = j < k && segs[j].op == Op::BridgeRegister;
                let mut end = j;
                if is_reg && end < k && segs[end].op == Op::BridgeRegister { end += 1; }
                if is_reg { for kk in si2..end { m[kk] = true; } }
                si2 = end;
            } else { si2 += 1; }
        }
        m
    };
    for si in 0..k {
        let act = is_active(si);
        let a = F::from_bool(act);
        let is_del = act && matches!(segs[si].op, Op::InputDelete | Op::InputDeleteLock);
        let is_ins = act && matches!(segs[si].op, Op::OutputInsert | Op::CoinbaseInsert | Op::BridgeRelease(..));
        let is_mat = act && segs[si].op == Op::MaturedCoinbaseInsert;
        let is_scb2 = act && segs[si].op == Op::CoinbaseInsert && si >= 1;
        let is_out = act && segs[si].op == Op::OutputInsert;
        let is_lock = act && segs[si].op == Op::BridgeLock;
        let is_rel = act && matches!(segs[si].op, Op::BridgeRelease(..));
        let is_reg = act && segs[si].op == Op::BridgeRegister;
        let next_out = si + 1 < k && is_active(si + 1) && segs[si + 1].op == Op::OutputInsert;
        let stxs = is_del && !prev_del;
        if stxs { txidx += 1; }
        let v2_txend = matches!(tx_end[si], Some(true));
        let stxe = (is_out && !next_out) || (v2_txend && !is_out);
        let scin = is_del && !any_del;
        let sflr = is_out && (prev_out || next_out);
        let base = si * h;
        for rr in 0..h {
            let b = (base + rr) * WIDTH;
            v[b + ISACT] = a;
            v[b + DEL] = F::from_bool(is_del);
            v[b + INS] = F::from_bool(is_ins);
            v[b + MAT] = F::from_bool(is_mat);
            v[b + SCB2] = F::from_bool(is_scb2);
            v[b + SCB2C1] = F::from_bool(is_scb2 && rr == 1);
            v[b + OUT] = F::from_bool(is_out);
            v[b + PREVDEL] = F::from_bool(prev_del);
            v[b + ANYDEL] = F::from_bool(any_del);
            v[b + STXSW] = F::from_bool(stxs);
            v[b + PREVOUT] = F::from_bool(prev_out);
            v[b + PREVMAT] = F::from_bool(prev_mat);
            v[b + MAT2ACC] = F::new(mat2_acc);
            if rr == 1 && is_mat && prev_mat { mat2_acc += 1; }
            v[b + HASNEXT] = F::from_bool(next_out);
            v[b + TXIDX] = F::new(txidx);
            v[b + TXEND] = F::new(txend);
            v[b + ASEC] = F::new(sec_acc[0] as u32);
            v[b + ASEC + 1] = F::new(sec_acc[1] as u32);
            v[b + AREL] = F::new(rel_fee_acc[0] as u32);
            v[b + AREL + 1] = F::new(rel_fee_acc[1] as u32);
            v[b + PREVBRG] = F::from_bool(prev_brg);
            v[b + ANYBRG] = F::from_bool(any_brg);
            v[b + ANYREL] = F::from_bool(any_rel);
            v[b + ERA2 + era2_slot] = F::one();
            put_bits_n(&mut v, b + ERA2REM, era2_rem as u64, 18);
            put_bits_n(&mut v, b + ERA2REMD, era2_remd as u64, 18);
            put_bits(&mut v, b + ERATS, era2_d.0 as u64);
            put_bits(&mut v, b + ERATS + 16, era2_d.1 as u64);
            v[b + ERATB] = F::from_bool(era2_b.0 == 1);
            v[b + ERATB + 1] = F::from_bool(era2_b.1 == 1);
            v[b + VSACC] = F::new(payload_acc as u32);
            v[b + SEGACC] = F::new(seg_acc);
            v[b + NINACC] = F::new(nin_acc);
            v[b + RELACC] = F::new(rel_acc);
            v[b + SLOCKW] = F::from_bool(is_lock);
            v[b + SRELW] = F::from_bool(is_rel);
            v[b + SREGW] = F::from_bool(is_reg);
            v[b + SLKTX] = F::from_bool(lock_tx_seg[si]);
            v[b + SRGTX] = F::from_bool(reg_tx_seg[si]);
        }
        if is_del { v[base * WIDTH + DCM0] = F::one(); v[(base + 1) * WIDTH + DCM1] = F::one(); }
        if is_ins { v[(base + 1) * WIDTH + ICM1] = F::one(); }
        if is_mat { v[(base + 1) * WIDTH + MATC1] = F::one(); }
        if is_out { v[base * WIDTH + OCM0] = F::one(); }
        if stxe { v[(base + h - 1) * WIDTH + STXEW] = F::one(); txend += 1; payload_acc += payload_per_tx.get(tx_end_idx).copied().unwrap_or(0); tx_end_idx += 1;
            sec_acc[0] += sec_by_seg[si].0; sec_acc[1] += sec_by_seg[si].1; }
        if v2_txend { v[(base + h - 1) * WIDTH + STXLOCKW] = F::one(); }
        if scin { v[(base + 1) * WIDTH + SCINW] = F::one(); }
        if sflr { v[base * WIDTH + SFLRW] = F::one(); }
        let is_cb = act && segs[si].op == Op::CoinbaseInsert;
        seg_acc += (is_cb as u32) + (is_del as u32) + (is_out as u32) + (is_lock as u32) + (is_reg as u32) + (is_rel as u32);
        nin_acc += is_del as u32;
        rel_acc += is_rel as u32;
        if is_rel {
            rel_fee_acc[0] += rel_fee_by_seg[si].0;
            rel_fee_acc[1] += rel_fee_by_seg[si].1;
        }
        prev_del = is_del;
        any_del = any_del || is_del;
        prev_out = is_out;
        prev_mat = is_mat || prev_mat;
        prev_brg = is_lock || is_reg;
        any_brg = any_brg || prev_brg;
        any_rel = any_rel || is_rel;
    }
    for row in (k * h)..total {
        v[row * WIDTH + PREVDEL] = F::from_bool(prev_del);
        v[row * WIDTH + ANYDEL] = F::from_bool(any_del);
        v[row * WIDTH + PREVOUT] = F::from_bool(prev_out);
        v[row * WIDTH + PREVMAT] = F::from_bool(prev_mat);
        v[row * WIDTH + MAT2ACC] = F::new(mat2_acc);
        v[row * WIDTH + TXIDX] = F::new(txidx);
        v[row * WIDTH + TXEND] = F::new(txend);
        v[row * WIDTH + ASEC] = F::new(sec_acc[0] as u32);
        v[row * WIDTH + ASEC + 1] = F::new(sec_acc[1] as u32);
        v[row * WIDTH + AREL] = F::new(rel_fee_acc[0] as u32);
        v[row * WIDTH + AREL + 1] = F::new(rel_fee_acc[1] as u32);
        v[row * WIDTH + PREVBRG] = F::from_bool(prev_brg);
        v[row * WIDTH + ANYBRG] = F::from_bool(any_brg);
        v[row * WIDTH + ANYREL] = F::from_bool(any_rel);
        let rb = row * WIDTH;
        v[rb + ERA2 + era2_slot] = F::one();
        put_bits_n(&mut v, rb + ERA2REM, era2_rem as u64, 18);
        put_bits_n(&mut v, rb + ERA2REMD, era2_remd as u64, 18);
        put_bits(&mut v, rb + ERATS, era2_d.0 as u64);
        put_bits(&mut v, rb + ERATS + 16, era2_d.1 as u64);
        v[rb + ERATB] = F::from_bool(era2_b.0 == 1);
        v[rb + ERATB + 1] = F::from_bool(era2_b.1 == 1);
        v[row * WIDTH + VSACC] = F::new(payload_acc as u32);
        v[row * WIDTH + SEGACC] = F::new(seg_acc);
        v[row * WIDTH + NINACC] = F::new(nin_acc);
        v[row * WIDTH + RELACC] = F::new(rel_acc);
    }
    {
        use crate::state_machine::SEG_PER_SIG_EQUIV;
        let last = total - 1;
        let lb = last * WIDTH;
        let blq = (seg_acc as u64 + 7) / SEG_PER_SIG_EQUIV;
        let blr = (seg_acc as u64 + 7) % SEG_PER_SIG_EQUIV;
        let bload = core::cmp::max(nin_acc as u64, blq);
        let ge = (nin_acc as u64 >= blq) as u64;
        let n_cb_dbg = segs.iter().enumerate().filter(|(i, s)| s.op == Op::CoinbaseInsert && (active.is_empty() || active[*i])).count() as u64;
        debug_assert_eq!(
            (crate::state_machine::BODY_FRAMING_BYTES + crate::state_machine::COINBASE_OUTPUT_VBYTES * n_cb_dbg + payload_acc
                + crate::state_machine::RELEASE_VBYTES * rel_acc as u64, bload),
            block_occupancy(segs, active),
            "occupancy accumulators must match block_occupancy (PI builder)"
        );
        v[lb + BL_Q] = F::new(blq as u32);
        put_bits_n(&mut v, lb + BL_R, blr, 3);
        v[lb + BL_GE] = F::new(ge as u32);
        v[lb + BLOAD] = F::new(bload as u32);
        put_bits_n(&mut v, lb + BL_D1, bload - nin_acc as u64, 13);
        put_bits_n(&mut v, lb + BL_D2, bload - blq, 13);
    }

    let em_lo = lo(emission) as i64;
    let k_lo = acb[0] as i64 - em_lo - sec_acc[0] as i64 - rel_fee_acc[0] as i64;
    let kc = k_lo >> 16;
    let ksh = (kc + 16).clamp(0, 31) as u32;
    let ksh2 = (kc + 2048).clamp(0, 4095) as u32;
    let last_real = k * h - 1;
    for b in 0..5 { v[last_real * WIDTH + KC + b] = F::from_bool((ksh >> b) & 1 == 1); }
    for b in 0..12 { v[last_real * WIDTH + CBK2 + b] = F::from_bool((ksh2 >> b) & 1 == 1); }
    {
        use crate::state_machine::HALVING_INTERVAL;
        let era = block_height / HALVING_INTERVAL;
        let _ = (era, HALVING_INTERVAL);
    }
    {
        use crate::air::base_fee_next_model as bfn;
        let (pbb, ppl, pld) = trace_parent_triple();
        if let Some(wt) = bfn::witness(pbb, ppl, pld) {
            let b = last_real * WIDTH;
            put_bits_n(&mut v, b + BFN_BB, pbb, 32);
            put_bits_n(&mut v, b + BFN_PL, ppl, bfn::PL_BITS);
            put_bits_n(&mut v, b + BFN_LD, pld, bfn::LD_BITS);
            put_bits_n(&mut v, b + BFN_E, wt.e, bfn::E_BITS);
            v[b + BFN_U] = F::new(wt.u as u32);
            put_bits_n(&mut v, b + BFN_A, wt.a, bfn::A_BITS);
            put_bits_n(&mut v, b + BFN_DELTA, wt.delta, 32);
            put_bits_n(&mut v, b + BFN_REM, wt.rem, bfn::REM_BITS);
            put_bits_n(&mut v, b + BFN_E3, wt.e3, bfn::E3_BITS);
            for m in 0..3 { put_bits_n(&mut v, b + BFN_DC + m * bfn::DC_BITS, (wt.dc[m] + bfn::DC_OFF) as u64, bfn::DC_BITS); }
            put_bits_n(&mut v, b + BFN_E7, wt.e7, bfn::E7_BITS);
            put_bits_n(&mut v, b + BFN_RAW, wt.raw, 32);
            for k in 0..3 { put_bits_n(&mut v, b + BFN_RC + k * bfn::RC_BITS, (wt.rc[k] + bfn::RC_OFF) as u64, bfn::RC_BITS); }
            put_bits_n(&mut v, b + BFN_E8, wt.e8, bfn::E8_BITS);
            for (col, val) in [(BFN_SEL, wt.sel), (BFN_GE, wt.ge), (BFN_EQ, wt.eq), (BFN_GT, wt.gt), (BFN_DZ, wt.dz), (BFN_FL, wt.fl), (BFN_CP, wt.cp)] {
                v[b + col] = F::from_bool(val);
            }
        }
    }
    {
        use crate::state_machine::AGG_LAG;
        let d = block_height.saturating_sub(AGG_LAG + 1);
        for row in 0..total {
            for i in 0..29 { v[row * WIDTH + RLHD2 + i] = F::from_bool((d >> i) & 1 == 1); }
        }
    }

    for row in (k * h)..total {
        set(&mut v, row, &[F::zero(); W2], &[F::zero(); W2], &z, &z, &z, false, &r_new, &ain, &aout, &acb);
        let b = row * WIDTH;
        v[b + IAMT] = F::new(pending[0]); v[b + IAMT + 1] = F::new(pending[1]);
        v[b + OSUM] = F::new(osum[0]); v[b + OSUM + 1] = F::new(osum[1]);
        v[b + NIN] = F::new(nin); v[b + NOUT] = F::new(nout);
    }

    op_digest_pass(c, &mut v, segs, h, k, total, active);

    for row in 0..total {
        let b = row * WIDTH;
        let rpin: [F; W2] = core::array::from_fn(|i| v[b + RPIN + i]);
        v[b + RPPERM..b + RPPERM + PB2].copy_from_slice(&perm_block(c, &rpin).0);
    }

    let mut od = Word12::default();
    for row in 0..total {
        let b = row * WIDTH;
        v[b + OWD..b + OWD + N2].copy_from_slice(&od);
        let owner_row: Word12 = core::array::from_fn(|i| v[b + INO + N2 + i]);
        let mut owin = [F::zero(); W2]; owin[..N2].copy_from_slice(&od); owin[N2..].copy_from_slice(&owner_row);
        let (owp, owout) = perm_block(c, &owin);
        v[b + OWPERM..b + OWPERM + PB2].copy_from_slice(&owp);
        if row < k * h && row % h == 0 && is_active(row / h)
            && matches!(segs[row / h].op, Op::InputDelete | Op::InputDeleteLock) { od = owout; }
    }

    let emsgs = effective_msgs(c, segs, txfe, msgs, active);
    let mut md = Word12::default();
    let mut del_idx = 0usize;
    for row in 0..total {
        let b = row * WIDTH;
        let is_del_c0 = row < k * h && row % h == 0 && is_active(row / h)
            && matches!(segs[row / h].op, Op::InputDelete | Op::InputDeleteLock);
        if is_del_c0 {
            let m = emsgs.get(del_idx).copied().unwrap_or_default();
            v[b + MSG..b + MSG + N2].copy_from_slice(&m);
        }
        v[b + MSGD..b + MSGD + N2].copy_from_slice(&md);
        let msg_row: Word12 = core::array::from_fn(|i| v[b + MSG + i]);
        let mut min = [F::zero(); W2]; min[..N2].copy_from_slice(&md); min[N2..].copy_from_slice(&msg_row);
        let (mp, mout) = perm_block(c, &min);
        v[b + MSGPERM..b + MSGPERM + PB2].copy_from_slice(&mp);
        if is_del_c0 { md = mout; del_idx += 1; }
    }

    let mut feed = Word12::default();
    for row in 0..total {
        let b = row * WIDTH;
        v[b + FEED..b + FEED + N2].copy_from_slice(&feed);
        let mut fin = [F::zero(); W2];
        fin[..N2].copy_from_slice(&feed);
        fin[N2] = v[b + FEE_LO];
        fin[N2 + 1] = v[b + FEE_HI];
        let (fp, fout) = perm_block(c, &fin);
        v[b + FEEPERM..b + FEEPERM + PB2].copy_from_slice(&fp);
        let is_txend = v[row * WIDTH + STXEW] == F::one();
        if is_txend { feed = fout; }
    }

    let thread = dig_thread(c, segs, txfe, active);
    let expiry_mode = true;
    let mut dacc_e = ZERO12;
    for row in 0..total {
        let b = row * WIDTH;
        let si = row / h;
        let is_c1 = row < k * h && row % h == 1;
        let segrow = row % h;
        let fold_here = expiry_mode && is_c1 && si < thread.len() && thread[si].3;
        let is_lock_out = si < segs.len() && lock_tx_seg[si] && si + 1 < segs.len() && segs[si + 1].op == Op::BridgeLock
            && matches!(segs[si].op, Op::OutputInsert | Op::InputDelete | Op::InputDeleteLock);
        let lock_fold = expiry_mode && row < k * h && is_lock_out && (2..=4).contains(&segrow);
        let is_reg_out = si < segs.len() && segs[si].op == Op::OutputInsert && reg_tx_seg[si]
            && si + 1 < segs.len() && segs[si + 1].op == Op::BridgeRegister;
        let reg_fold = expiry_mode && row < k * h && is_reg_out && segrow == 2;
        let (digin, c_perm) = if fold_here {
            (thread[si].0, thread[si].2)
        } else if lock_fold {
            debug_assert!(si + 1 < segs.len() && segs[si + 1].op == Op::BridgeLock, "lock output ⇒ trailing BridgeLock seg");
            let lk = &segs[si + 1];
            let cp = match forge_lock_fold_words() {
                Some(w) => w[segrow - 2],
                None => match segrow {
                    2 => lk.owner,
                    3 => lk.salt,
                    _ => crate::digest_w24::lock_word(lk.amount),
                },
            };
            (dacc_e, cp)
        } else if reg_fold {
            debug_assert!(si + 1 < segs.len() && segs[si + 1].op == Op::BridgeRegister, "register output ⇒ trailing BridgeRegister seg");
            (dacc_e, forge_lock_fold_words().map(|w| w[0]).unwrap_or(segs[si + 1].owner))
        } else {
            (dacc_e, ZERO12)
        };
        v[b + DIGACC..b + DIGACC + N2].copy_from_slice(&dacc_e);
        v[b + DIGIN..b + DIGIN + N2].copy_from_slice(&digin);
        if expiry_mode && is_c1 && si < segs.len() {
            let prev = b - WIDTH;
            let owner: Word12 = core::array::from_fn(|i| v[prev + INO + N2 + i]);
            v[b + CWOWN..b + CWOWN + N2].copy_from_slice(&owner);
        }
        let mut tagin = [F::zero(); W2];
        tagin[0] = F::new(crate::digest_w24::DOM_LAST_OUTPUT);
        for i in 0..N2 { tagin[N2 + i] = v[b + CWOWN + i]; }
        let (tagblk, tagout) = perm_block(c, &tagin);
        v[b + CWTAG..b + CWTAG + PB2].copy_from_slice(&tagblk);
        let mut cwin = [F::zero(); W2];
        for i in 0..N2 { cwin[i] = tagout[i]; cwin[N2 + i] = v[b + INO + N2 + i]; }
        v[b + CWPERM..b + CWPERM + PB2].copy_from_slice(&perm_block(c, &cwin).0);
        if fold_here && si < segs.len() {
            let is_rst = digin[0] == F::new(crate::digest_w24::DOM_DIGEST);
            let is_last = tx_end[si].is_some() && segs[si].op == Op::OutputInsert;
            if is_rst { for i in 0..6 { v[b + W0F + i] = digin[2 + i]; } }
            v[b + CPERM..b + CPERM + N2].copy_from_slice(&c_perm);
            v[b + SDIGFOLD] = F::one();
            if is_rst { v[b + SDIGRST] = F::one(); }
            if is_last { v[b + SLASTOUT] = F::one(); }
        }
        if row < k * h && (is_lock_out || is_reg_out) { v[b + HOSTW] = F::one(); }
        if lock_fold || reg_fold {
            v[b + CPERM..b + CPERM + N2].copy_from_slice(&c_perm);
            v[b + SLF] = F::one();
            v[b + SDIGFOLD] = F::one();
        }
        let mut din = [F::zero(); W2];
        din[..N2].copy_from_slice(&digin);
        din[N2..].copy_from_slice(&c_perm);
        let (dp, dout) = perm_block(c, &din);
        v[b + DIGPERM..b + DIGPERM + PB2].copy_from_slice(&dp);
        if fold_here {
            debug_assert_eq!(dout, thread[si].1, "DIGACC perm out == thread digacc");
            dacc_e = dout;
        } else if lock_fold || reg_fold {
            dacc_e = dout;
        }
    }

    {
        use p3_field::PrimeField32;
        let mut v2_seg = vec![false; segs.len()];
        {
            let mut si2 = 0usize;
            while si2 < segs.len() {
                if is_active(si2) && matches!(segs[si2].op, Op::InputDelete | Op::InputDeleteLock) {
                    let is_v2 = segs[si2].op == Op::InputDeleteLock;
                    let mut j = si2;
                    while j < segs.len() && is_active(j) && matches!(segs[j].op, Op::InputDelete | Op::InputDeleteLock) { j += 1; }
                    while j < segs.len() && is_active(j) && segs[j].op == Op::OutputInsert { j += 1; }
                    if is_v2 { for kk in si2..j { v2_seg[kk] = true; } }
                    si2 = j;
                } else { si2 += 1; }
            }
        }
        let mut macc = ZERO12;
        let mut lanes = [F::zero(); NWORD];
        let mut txmsg = ZERO12;
        let mut fmax = [0u32; 2];
        let mut hcnt = [0u32; 2];
        for row in 0..total {
            let b = row * WIDTH;
            let si = row / h;
            let segrow = row % h;
            let active_seg = si < k && is_active(si);
            let is_txstart0 = expiry_mode && v[b + STXSW] == F::one() && segrow == 0;
            if is_txstart0 {
                txmsg = core::array::from_fn(|i| v[b + MSG + i]);
            }
            v[b + TXMSG..b + TXMSG + N2].copy_from_slice(&txmsg);
            if expiry_mode && v[b + SDIGRST] == F::one() {
                fmax = [v[b + W0F + 2].as_canonical_u32(), v[b + W0F + 3].as_canonical_u32()];
                hcnt = [v[b + W0F].as_canonical_u32(), v[b + W0F + 1].as_canonical_u32()];
                let (e_lo, e_hi) = (v[b + W0F + 4].as_canonical_u32(), v[b + W0F + 5].as_canonical_u32());
                let (h_lo, h_hi) = ((block_height & 0xFFFF) as u32, ((block_height >> 16) & 0xFFFF) as u32);
                put_bits(&mut v, b + EXPB, e_lo as u64);
                put_bits(&mut v, b + EXPB + 16, e_hi as u64);
                put_bits(&mut v, b + HB, h_lo as u64);
                put_bits(&mut v, b + HB + 16, h_hi as u64);
                let t = e_lo as i64 - h_lo as i64;
                let (dlo, b1) = if t >= 0 { (t, 0i64) } else { (t + 65536, 1) };
                let t2 = e_hi as i64 - h_hi as i64 - b1;
                let (dhi, b2) = if t2 >= 0 { (t2, 0i64) } else { (t2 + 65536, 1) };
                put_bits(&mut v, b + EDB, (dlo as u64) & 0xFFFF);
                put_bits(&mut v, b + EDB + 16, (dhi as u64) & 0xFFFF);
                v[b + ECB1] = F::from_bool(b1 == 1);
                v[b + ECB2] = F::from_bool(b2 == 1);
            }
            v[b + FMAX] = F::new(fmax[0]);
            v[b + FMAX + 1] = F::new(fmax[1]);
            v[b + HCNT] = F::new(hcnt[0]);
            v[b + HCNT + 1] = F::new(hcnt[1]);
            if expiry_mode && v[b + STXEW] == F::one() {
                let (a_lo, a_hi) = (fmax[0], fmax[1]);
                let (fee_lo, fee_hi) = (v[b + FEE_LO].as_canonical_u32(), v[b + FEE_HI].as_canonical_u32());
                let (fs_lo, fs_hi) = (v[b + FSUM_LO].as_canonical_u32(), v[b + FSUM_HI].as_canonical_u32());
                put_bits(&mut v, b + FMAXB, a_lo as u64);
                put_bits(&mut v, b + FMAXB + 16, a_hi as u64);
                put_bits(&mut v, b + FEEB, fee_lo as u64);
                put_bits(&mut v, b + FEEB + 16, fee_hi as u64);
                let t = a_lo as i64 - fs_lo as i64;
                let (dlo, b1) = if t >= 0 { (t, 0i64) } else { (t + 65536, 1) };
                let t2 = a_hi as i64 - fs_hi as i64 - b1;
                let (dhi, b2) = if t2 >= 0 { (t2, 0i64) } else { (t2 + 65536, 1) };
                put_bits(&mut v, b + FDB, (dlo as u64) & 0xFFFF);
                put_bits(&mut v, b + FDB + 16, (dhi as u64) & 0xFFFF);
                v[b + FCB1] = F::from_bool(b1 == 1);
                v[b + FCB2] = F::from_bool(b2 == 1);
            }
            let dacc: Word12 = core::array::from_fn(|i| v[b + DIGACC + i]);
            let mut ein = [F::zero(); W2];
            ein[..N2].copy_from_slice(&dacc);
            ein[N2] = F::new(crate::digest_w24::DOM_DIGEST);
            let (eblock, _) = perm_block(c, &ein);
            v[b + MEXP..b + MEXP + PB2].copy_from_slice(&eblock);
            let is_lastout = (expiry_mode && active_seg && tx_end[si].is_some()
                && segs[si].op == Op::OutputInsert && !v2_seg[si] && !reg_tx_seg[si])
                || (expiry_mode && active_seg && segs[si].op == Op::BridgeLock)
                || (expiry_mode && active_seg && segs[si].op == Op::BridgeRegister);
            if is_lastout { v[b + SLO_SEG] = F::one(); }
            if is_lastout && segrow == LANE0 {
                lanes = core::array::from_fn(|i| eblock[pend_out(i)]);
                macc = ZERO12;
            }
            v[b + MLANES..b + MLANES + NWORD].copy_from_slice(&lanes);
            v[b + MACC..b + MACC + N2].copy_from_slice(&macc);
            let lane0 = lanes[0].as_canonical_u32();
            let (word, high) = (lane0 & 0xFFFF, lane0 >> 16);
            for kk in 0..16 { v[b + MWLO + kk] = F::from_bool((word >> kk) & 1 == 1); }
            for kk in 0..15 { v[b + MWHI + kk] = F::from_bool((high >> kk) & 1 == 1); }
            let top = (high >> 8).count_ones();
            v[b + MWZ] = F::from_bool(top == 7);
            v[b + MWINV] = if top == 7 { F::zero() } else { F::new(7 - top).inverse() };
            let mut fin = [F::zero(); W2];
            fin[..N2].copy_from_slice(&macc);
            fin[N2] = F::new(word);
            let (fblock, fout) = perm_block(c, &fin);
            v[b + MFOLD..b + MFOLD + PB2].copy_from_slice(&fblock);
            if is_lastout && segrow == LANE0 + NWORD {
                debug_assert_eq!(macc, txmsg, "tx_message(seed) == signed MSG (weld holds for a valid block)");
            }
            if is_lastout && segrow >= LANE0 && segrow < LANE0 + NWORD {
                macc = fout;
                let mut nxt = [F::zero(); NWORD];
                nxt[..NWORD - 1].copy_from_slice(&lanes[1..]);
                lanes = nxt;
            }
        }
    }
    {
        let mut salt_in = [F::zero(); W2];
        salt_in[0] = F::new(block_height as u32);
        let sp = perm_block(c, &salt_in).0;
        let nrows = v.len() / WIDTH;
        for row in 0..nrows {
            v[row * WIDTH + SALTPERM..row * WIDTH + SALTPERM + PB2].copy_from_slice(&sp);
        }
    }
    {
        let mut salt_in = [F::zero(); W2];
        salt_in[0] = F::new(block_height as u32);
        salt_in[N2] = F::one();
        let sp1 = perm_block(c, &salt_in).0;
        let nrows = v.len() / WIDTH;
        for row in 0..nrows {
            v[row * WIDTH + SALTPERM1..row * WIDTH + SALTPERM1 + PB2].copy_from_slice(&sp1);
        }
    }
    {
        let last_real = k * h - 1;
        for row in 0..total {
            let b = row * WIDTH;
            let si = row / h; let segrow = row % h;
            let is_lock = row < k * h && segs[si].op == Op::BridgeLock && is_active(si);
            let is_reg = row < k * h && segs[si].op == Op::BridgeRegister && is_active(si);
            if is_lock {
                let lw = crate::digest_w24::lock_word(segs[si].amount);
                v[b + LWORD..b + LWORD + N2].copy_from_slice(&lw);
                let win: Word12 = if segrow == 0 { segs[si].owner } else if segrow == 1 { segs[si].salt } else if segrow == h - 2 { lw } else { ZERO12 };
                v[b + LWIN..b + LWIN + N2].copy_from_slice(&win);
            } else if is_reg && segrow == 0 {
                v[b + LWIN..b + LWIN + N2].copy_from_slice(&segs[si].owner);
            }
        }
        for row in (k * h)..total { let (b, lb) = (row * WIDTH, last_real * WIDTH); for i in 0..N2 { v[b + LWORD + i] = v[lb + LWORD + i]; } }
        let mut lkd = Word12::default();
        for row in 0..total {
            let b = row * WIDTH;
            v[b + LKD..b + LKD + N2].copy_from_slice(&lkd);
            let mut lin = [F::zero(); W2];
            lin[..N2].copy_from_slice(&lkd);
            for i in 0..N2 { lin[N2 + i] = v[b + CPERM + i]; }
            let (lp, lout) = perm_block(c, &lin);
            v[b + LKPERM..b + LKPERM + PB2].copy_from_slice(&lp);
            if v[b + SLF] == F::one() { lkd = lout; }
        }
        let mut lk2d = Word12::default();
        for row in 0..total {
            let b = row * WIDTH;
            v[b + LK2D..b + LK2D + N2].copy_from_slice(&lk2d);
            let mut lin = [F::zero(); W2];
            lin[..N2].copy_from_slice(&lk2d);
            for i in 0..N2 { lin[N2 + i] = v[b + LWIN + i]; }
            let (lp, lout) = perm_block(c, &lin);
            v[b + LK2PERM..b + LK2PERM + PB2].copy_from_slice(&lp);
            let si = row / h; let segrow = row % h;
            let adv = row < k * h && is_active(si) && ((segs[si].op == Op::BridgeLock && (segrow == 0 || segrow == 1 || segrow == h - 2)) || (segs[si].op == Op::BridgeRegister && segrow == 0));
            if adv { lk2d = lout; }
        }
    }
    fill_fork_domain(&mut v, total, block_height);
    (RowMajorMatrix::new(v, WIDTH), r, r_new)
}

fn fill_fork_domain(v: &mut [F], total: usize, block_height: u64) {
    use crate::air::fork_domain_model::SCHEDULE_HEIGHT_MAX;
    let dom = crate::signing_domain::trace_signing_domain();
    let net = dom[0] | (dom[1] << 16);
    let table = fork_pair_table();
    debug_assert_eq!(table.len(), FD_PAIRS, "the column count and the pair table disagree");
    assert!(block_height < SCHEDULE_HEIGHT_MAX,
            "block height {block_height} is outside this fragment's declared domain (2^{FD_SLACK_BITS})");
    let sel = table.iter().enumerate()
        .filter(|(_, p)| p.0 == net && p.1 <= block_height)
        .max_by_key(|(_, p)| p.1)
        .map(|(i, _)| i)
        .unwrap_or_else(|| panic!("no schedule entry for network {net} at height {block_height}"));
    let (_, h_sel, f_sel, next) = table[sel];
    let e = block_height - h_sel;
    let g = next.map(|nh| nh - 1 - block_height).unwrap_or(0);
    let d = [f_sel & 0xFFFF, f_sel >> 16];

    for row in 0..total {
        let b = row * WIDTH;
        for i in 0..FD_PAIRS { v[b + FD_SEL + i] = F::from_bool(i == sel); }
        v[b + FD_E] = F::new(e as u32);
        for k in 0..FD_SLACK_BITS { v[b + FD_EB + k] = F::from_bool((e >> k) & 1 == 1); }
        v[b + FD_G] = F::new(g as u32);
        for k in 0..FD_SLACK_BITS { v[b + FD_GB + k] = F::from_bool((g >> k) & 1 == 1); }
        for lane in 0..2 {
            v[b + FD_D + lane] = F::new(d[lane]);
            for k in 0..16 { v[b + FD_DB + 16 * lane + k] = F::from_bool((d[lane] >> k) & 1 == 1); }
        }
        for k in 0..FD_SLACK_BITS { v[b + FD_HB + k] = F::from_bool((block_height >> k) & 1 == 1); }
    }
}

/// Offset of the fee-model PI tail, starting with the header base fee limbs.
pub const PI_FEE: usize = 7 * N2 + 6;
/// Offset of the matured ring leaf PI, welded to the ring in the fold.
pub const PI_MATURED: usize = PI_FEE + 4 + N2;
/// Offset of the block height PI (two 16-bit limbs).
pub const PI_HEIGHT: usize = PI_MATURED + N2;
/// Offset of the digest over the block's bridge-operation leaves.
pub const PI_BRIDGE_OP_DIGEST: usize = PI_HEIGHT + 2;
/// Offset of the second coinbase output's commitment (zero for single-output blocks).
pub const PI_CCB1: usize = PI_BRIDGE_OP_DIGEST + N2;
/// Offset of the flag that the block has a second coinbase output.
pub const PI_HAS2: usize = PI_CCB1 + N2;
/// Offset of the second matured-coinbase commitment.
pub const PI_MCB1: usize = PI_HAS2 + 1;
/// Offset of the flag that the block matures a second coinbase output.
pub const PI_HAS2MAT: usize = PI_MCB1 + N2;
// spec: rule:basefee
/// Offset of the block's payload vbytes, welded in the fold as a base-fee input.
pub const PI_PAYLOAD_LEN: usize = PI_HAS2MAT + 1;
pub const PI_BLOCK_LOAD: usize = PI_PAYLOAD_LEN + 1;
/// Offset of the parent (base fee, payload length, load) the base fee is derived from.
pub const PI_PARENT_BF: usize = PI_BLOCK_LOAD + 1;
pub const PI_PARENT_PL: usize = PI_PARENT_BF + 2;
pub const PI_PARENT_LD: usize = PI_PARENT_PL + 1;
// The fold pins this to the genesis network at the base step and to equality across steps;
// without the base pin it would show only consistency, not authentication.
/// Offset of the authenticated network id (two 16-bit limbs).
pub const PI_NETWORK: usize = PI_PARENT_LD + 1;
pub const NUM_PIS: usize = PI_NETWORK + 2;

/// The parent triple the next block must be built against.
pub fn parent_triple_after(pis: &[F], base_fee: u64) -> (u64, u64, u64) {
    use p3_field::PrimeField32;
    (base_fee, pis[PI_PAYLOAD_LEN].as_canonical_u32() as u64, pis[PI_BLOCK_LOAD].as_canonical_u32() as u64)
}
/// The header base fee carried in a block's public inputs.
pub fn base_fee_of_pis(pis: &[F]) -> u64 {
    use p3_field::PrimeField32;
    pis[PI_FEE].as_canonical_u32() as u64 | ((pis[PI_FEE + 1].as_canonical_u32() as u64) << 16)
}

/// The block proof's public inputs for the given roots, emission and segments.
pub fn public_inputs(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, segs: &[Seg]) -> Vec<F> {
    public_inputs_fee_msgs(c, r, r_new, emission, BASE_FEE_GENESIS, segs, &[])
}

/// `public_inputs` with an explicit header base fee.
pub fn public_inputs_fee(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, base_fee: u64, segs: &[Seg]) -> Vec<F> {
    public_inputs_fee_msgs(c, r, r_new, emission, base_fee, segs, &[])
}

/// `public_inputs` with each spend's signed message bound into the message digest.
pub fn public_inputs_msgs(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, segs: &[Seg], msgs: &[Word12]) -> Vec<F> {
    public_inputs_fee_msgs(c, r, r_new, emission, BASE_FEE_GENESIS, segs, msgs)
}

/// `public_inputs_msgs` with an activity mask for class-padding segments.
pub fn public_inputs_msgs_active(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, segs: &[Seg], msgs: &[Word12], active: &[bool]) -> Vec<F> {
    public_inputs_fee_msgs_active(c, r, r_new, emission, BASE_FEE_GENESIS, segs, msgs, active)
}

fn op_digest_pass(c: &Consts24, v: &mut [F], segs: &[Seg], h: usize, k: usize, total: usize, active: &[bool]) -> (Word12, Word12) {
    let is_active = |si: usize| active.is_empty() || active[si];
    let mut d = Word12::default();
    let mut bd = Word12::default();
    for row in 0..total {
        let b = row * WIDTH;
        let (op_type, via_onode, nf_row) = if row < k * h && is_active(row / h) {
            match segs[row / h].op {
                Op::InputDelete | Op::InputDeleteLock => (0u32, false, ZERO12),
                Op::OutputInsert => (1, false, ZERO12),
                Op::CoinbaseInsert | Op::MaturedCoinbaseInsert => (2, false, ZERO12),
                Op::BridgeLock => (3, true, ZERO12),
                Op::BridgeRelease(nf, _) => (4, false, nf),
                Op::BridgeRegister => (5, true, ZERO12),
            }
        } else { (0, false, ZERO12) };
        let is_rel = op_type == 4;
        let is_bridge_op = matches!(op_type, 3 | 4 | 5);
        v[b + DACC..b + DACC + N2].copy_from_slice(&d);
        v[b + BDACC..b + BDACC + N2].copy_from_slice(&bd);
        let oo: Word12 = core::array::from_fn(|i| v[b + PO + pend_out(i)]);
        let mut dom_bc = [F::zero(); N2]; dom_bc[0] = F::new(DOM_BRIDGE_COIN);
        let mut rcin = [F::zero(); W2]; rcin[..N2].copy_from_slice(&oo); rcin[N2..].copy_from_slice(&dom_bc);
        let (rcp, _rc) = perm_block(c, &rcin);
        v[b + RCFOLD..b + RCFOLD + PB2].copy_from_slice(&rcp);
        v[b + NF..b + NF + N2].copy_from_slice(&nf_row);
        let mut pin = [F::zero(); W2]; pin[..N2].copy_from_slice(&oo); pin[N2..].copy_from_slice(&nf_row);
        let (pp, pair) = perm_block(c, &pin);
        v[b + RELPAIR..b + RELPAIR + PB2].copy_from_slice(&pp);
        let onode_row: Word12 = core::array::from_fn(|i| v[b + ONODE + i]);
        let right = if is_rel { pair } else if via_onode { onode_row } else { oo };
        v[b + RIGHTB..b + RIGHTB + N2].copy_from_slice(&right);
        let mut lin = [F::zero(); W2];
        lin[0] = F::new(op_type);
        lin[1] = v[b + TXIDX];
        lin[2] = v[b + IDXLO_W];
        lin[3] = v[b + IDXHI_W];
        lin[4] = v[b + RELG_LO];
        lin[5] = v[b + RELG_HI];
        lin[N2..].copy_from_slice(&right);
        let (lp, leaf) = perm_block(c, &lin);
        v[b + LPERM..b + LPERM + PB2].copy_from_slice(&lp);
        let mut fin = [F::zero(); W2]; fin[..N2].copy_from_slice(&d); fin[N2..].copy_from_slice(&leaf);
        let (fp, fold) = perm_block(c, &fin);
        v[b + FPERM..b + FPERM + PB2].copy_from_slice(&fp);
        let mut bfin = [F::zero(); W2]; bfin[..N2].copy_from_slice(&bd); bfin[N2..].copy_from_slice(&leaf);
        let (bfp, bfold) = perm_block(c, &bfin);
        v[b + BDFPERM..b + BDFPERM + PB2].copy_from_slice(&bfp);
        if row < k * h && row % h == 1 && is_active(row / h) && segs[row / h].op != Op::CoinbaseInsert { d = fold; }
        if row < k * h && row % h == 1 && is_active(row / h) && is_bridge_op { bd = bfold; }
    }
    (d, bd)
}

#[doc(hidden)]
#[cfg(feature = "test-fixtures")]
pub fn refold_op_digest_for_test(c: &Consts24, trace: &mut RowMajorMatrix<F>, segs: &[Seg], depth: usize, active: &[bool]) -> Word12 {
    let h = depth + 2;
    let k = segs.len();
    let total = trace.values.len() / WIDTH;
    op_digest_pass(c, &mut trace.values, segs, h, k, total, active).0
}

#[doc(hidden)]
#[cfg(feature = "test-fixtures")]
pub fn forge_skip_last_fold_for_test(c: &Consts24, trace: &mut RowMajorMatrix<F>, segs: &[Seg], depth: usize, active: &[bool]) -> Word12 {
    let h = depth + 2;
    let k = segs.len();
    let total = trace.values.len() / WIDTH;
    let is_active = |si: usize| active.is_empty() || active[si];
    op_digest_pass(c, &mut trace.values, segs, h, k, total, active);
    let mut last_fold = 0usize;
    for row in 0..(k * h) {
        if row % h == 1 && is_active(row / h) && segs[row / h].op != Op::CoinbaseInsert { last_fold = row; }
    }
    let v = &mut trace.values;
    for row in (last_fold + 1)..total {
        let b = row * WIDTH;
        v[b + DACC] = v[b + DACC] + F::one();
        let dacc_row: Word12 = core::array::from_fn(|i| v[b + DACC + i]);
        let leaf: Word12 = core::array::from_fn(|i| v[b + LPERM + pend_out(i)]);
        let mut fin = [F::zero(); W2]; fin[..N2].copy_from_slice(&dacc_row); fin[N2..].copy_from_slice(&leaf);
        v[b + FPERM..b + FPERM + PB2].copy_from_slice(&perm_block(c, &fin).0);
    }
    core::array::from_fn(|i| v[(total - 1) * WIDTH + DACC + i])
}

/// Native bridge-operation digest over lock, release and registration leaves, in block order.
pub fn bridge_op_digest_of(c: &Consts24, segs: &[Seg], active: &[bool]) -> Word12 {
    bridge_op_digest_of_slots(c, segs, active, &effective_slots(segs.len()))
}
/// `bridge_op_digest_of` with explicit per-segment slots.
pub fn bridge_op_digest_of_slots(c: &Consts24, segs: &[Seg], active: &[bool], slots: &[u32]) -> Word12 {
    assert_eq!(slots.len(), segs.len(), "one slot per segment");
    let is_active = |si: usize| active.is_empty() || active[si];
    let mut bd = crate::poseidon2_w24::ZERO12;
    let forge = forge_leaf_slots();
    let (mut prev_del, mut txi) = (false, 0u32);
    for (si, s) in segs.iter().enumerate() {
        let is_del = is_active(si) && matches!(s.op, Op::InputDelete | Op::InputDeleteLock);
        if is_del && !prev_del { txi += 1; }
        prev_del = is_del;
        if !is_active(si) { continue; }
        let (op_type, right, gross) = match s.op {
            Op::BridgeLock => (3u32, hash_two_n12(c, &amount_word_12(s.amount), &s.owner), 0u64),
            // spec: def:execroot, sec:bridgeinexec
            Op::BridgeRelease(nf, gross) => (4, hash_two_n12(c, &commitment_of_12(c, s.amount, &s.owner, &s.salt), &nf), gross),
            Op::BridgeRegister => (5, hash_two_n12(c, &s.owner, &s.owner), 0u64),
            _ => continue,
        };
        let slot = if let Some(f) = &forge { f.leaf[si] } else if op_type == 4 { slots[si] } else { 0 };
        let mut a = crate::poseidon2_w24::ZERO12;
        a[0] = F::new(op_type);
        a[1] = F::new(txi);
        a[2] = F::new(slot & 0xFFFF);
        a[3] = F::new(slot >> 16);
        if op_type == 4 {
            a[4] = F::new((gross & 0xFFFF) as u32);
            a[5] = F::new(((gross >> 16) & 0xFFFF) as u32);
        }
        let leaf = hash_two_n12(c, &a, &right);
        bd = hash_two_n12(c, &bd, &leaf);
    }
    bd
}

#[allow(clippy::too_many_arguments)]
pub fn public_inputs_fee_msgs(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, base_fee: u64, segs: &[Seg], msgs: &[Word12]) -> Vec<F> {
    public_inputs_fee_msgs_active(c, r, r_new, emission, base_fee, segs, msgs, &[])
}

/// Public inputs with base fee, messages and an activity mask; digests fold only active segments.
#[allow(clippy::too_many_arguments)]
pub fn public_inputs_fee_msgs_active(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, base_fee: u64, segs: &[Seg], msgs: &[Word12], active: &[bool]) -> Vec<F> {
    let slots = effective_slots(segs.len());
    public_inputs_fee_msgs_active_slots(c, r, r_new, emission, base_fee, segs, msgs, active, &slots)
}
/// `public_inputs_fee_msgs_active` with explicit per-segment slots.
#[allow(clippy::too_many_arguments)]
pub fn public_inputs_fee_msgs_active_slots(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, base_fee: u64, segs: &[Seg], msgs: &[Word12], active: &[bool], slots: &[u32]) -> Vec<F> {
    assert_eq!(slots.len(), segs.len(), "one slot per segment");
    let is_active = |si: usize| active.is_empty() || active[si];
    let mut v = r.to_vec();
    v.extend_from_slice(r_new);
    v.push(F::new(lo(emission)));
    v.push(F::new(hi(emission)));
    let ccb = commitment_of_12(c, segs[0].amount, &segs[0].owner, &segs[0].salt);
    v.extend_from_slice(&ccb);
    let (mut ain, mut aout) = ([0u32; 2], [0u32; 2]);
    for s in segs {
        match s.op {
            Op::InputDelete | Op::InputDeleteLock => { ain[0] += lo(s.amount); ain[1] += hi(s.amount); }
            Op::OutputInsert | Op::BridgeLock => { aout[0] += lo(s.amount); aout[1] += hi(s.amount); }
            Op::CoinbaseInsert | Op::BridgeRelease(..) | Op::BridgeRegister | Op::MaturedCoinbaseInsert => {}
        }
    }
    v.push(F::new(ain[0])); v.push(F::new(ain[1]));
    v.push(F::new(aout[0])); v.push(F::new(aout[1]));
    let mut d = crate::poseidon2_w24::ZERO12;
    let mut od_prev_del = false;
    let forge_pi = forge_leaf_slots();
    let mut txi = 0u32;
    for (si, s) in segs.iter().enumerate() {
        let is_del_seg = is_active(si) && matches!(s.op, Op::InputDelete | Op::InputDeleteLock);
        if is_del_seg && !od_prev_del { txi += 1; }
        od_prev_del = is_del_seg;
        if !is_active(si) { continue; }
        // spec: def:execroot
        if s.op == Op::CoinbaseInsert { continue; }
        let (op_type, right, gross) = match s.op {
            Op::InputDelete | Op::InputDeleteLock => (0u32, commitment_of_12(c, s.amount, &s.owner, &s.salt), 0u64),
            Op::OutputInsert => (1, commitment_of_12(c, s.amount, &s.owner, &s.salt), 0u64),
            Op::MaturedCoinbaseInsert => (2, seg_commitment(c, s), 0u64),
            Op::BridgeLock => (3, hash_two_n12(c, &amount_word_12(s.amount), &s.owner), 0u64),
            // spec: def:execroot, sec:bridgeinexec
            Op::BridgeRelease(nf, gross) => (4, hash_two_n12(c, &commitment_of_12(c, s.amount, &s.owner, &s.salt), &nf), gross),
            Op::BridgeRegister => (5, hash_two_n12(c, &s.owner, &s.owner), 0u64),
            Op::CoinbaseInsert => unreachable!("own coinbase is skipped before the op-digest fold"),
        };
        let slot = if let Some(f) = &forge_pi { f.leaf[si] } else if matches!(op_type, 0 | 1 | 2 | 4) { slots[si] } else { 0 };
        let mut a = crate::poseidon2_w24::ZERO12;
        a[0] = F::new(op_type);
        a[1] = F::new(txi);
        a[2] = F::new(slot & 0xFFFF);
        a[3] = F::new(slot >> 16);
        if op_type == 4 {
            a[4] = F::new((gross & 0xFFFF) as u32);
            a[5] = F::new(((gross >> 16) & 0xFFFF) as u32);
        }
        let leaf = hash_two_n12(c, &a, &right);
        d = hash_two_n12(c, &d, &leaf);
    }
    v.extend_from_slice(&d);
    let mut od = crate::poseidon2_w24::ZERO12;
    for (si, s) in segs.iter().enumerate() {
        if is_active(si) && matches!(s.op, Op::InputDelete | Op::InputDeleteLock) { od = hash_two_n12(c, &od, &s.owner); }
    }
    v.extend_from_slice(&od);
    let spent_cin = segs.iter().enumerate().find(|(si, s)| is_active(*si) && matches!(s.op, Op::InputDelete | Op::InputDeleteLock))
        .map(|(_, s)| commitment_of_12(c, s.amount, &s.owner, &s.salt)).unwrap_or(crate::poseidon2_w24::ZERO12);
    v.extend_from_slice(&spent_cin);
    v.extend_from_slice(&msg_digest_of_active(c, segs, msgs, active));
    debug_assert_eq!(v.len(), PI_FEE);
    for k in 0..4 { v.push(F::new(((base_fee >> (16 * k)) & 0xFFFF) as u32)); }
    v.extend_from_slice(&fee_digest_of_active(c, segs, base_fee, active));
    debug_assert_eq!(v.len(), PI_MATURED);
    let mut mcb0 = crate::poseidon2_w24::ZERO12;
    let mut mcb1 = crate::poseidon2_w24::ZERO12;
    let mut nmat = 0usize;
    for (si, s) in segs.iter().enumerate() {
        if is_active(si) && s.op == Op::MaturedCoinbaseInsert {
            let cm = seg_commitment(c, s);
            if nmat == 0 { mcb0 = cm; } else if nmat == 1 { mcb1 = cm; }
            nmat += 1;
        }
    }
    v.extend_from_slice(&mcb0);
    debug_assert_eq!(v.len(), PI_HEIGHT);
    v.push(F::zero());
    v.push(F::zero());
    debug_assert_eq!(v.len(), PI_BRIDGE_OP_DIGEST);
    v.extend_from_slice(&bridge_op_digest_of_slots(c, segs, active, slots));
    debug_assert_eq!(v.len(), PI_CCB1);
    let cb_count = segs.iter().take_while(|s| s.op == Op::CoinbaseInsert).count();
    let (ccb1, has2) = if cb_count >= 2 {
        (commitment_of_12(c, segs[1].amount, &segs[1].owner, &segs[1].salt), F::one())
    } else {
        (crate::poseidon2_w24::ZERO12, F::zero())
    };
    v.extend_from_slice(&ccb1);
    v.push(has2);
    debug_assert_eq!(v.len(), PI_MCB1);
    v.extend_from_slice(&mcb1);
    v.push(F::from_bool(nmat >= 2));
    debug_assert_eq!(v.len(), PI_PAYLOAD_LEN);
    let (payload_len, block_load) = block_occupancy(segs, active);
    v.push(F::new(payload_len as u32));
    v.push(F::new(block_load as u32));
    debug_assert_eq!(v.len(), PI_PARENT_BF);
    let (pbb, ppl, pld) = trace_parent_triple();
    v.push(F::new((pbb & 0xFFFF) as u32));
    v.push(F::new(((pbb >> 16) & 0xFFFF) as u32));
    v.push(F::new(ppl as u32));
    v.push(F::new(pld as u32));
    debug_assert_eq!(v.len(), PI_NETWORK);
    let dom = crate::signing_domain::trace_signing_domain();
    v.push(F::new(dom[0]));
    v.push(F::new(dom[1]));
    debug_assert_eq!(v.len(), NUM_PIS);
    v
}

/// Public inputs with the real block height set in the height PI.
pub fn public_inputs_expiry(c: &Consts24, r: &Word12, r_new: &Word12, emission: u64, segs: &[Seg], msgs: &[Word12], height: u64) -> Vec<F> {
    let mut v = public_inputs_msgs(c, r, r_new, emission, segs, msgs);
    v[PI_HEIGHT] = F::new((height & 0xFFFF) as u32);
    v[PI_HEIGHT + 1] = F::new(((height >> 16) & 0xFFFF) as u32);
    v
}

/// Digest over each transaction's realized fee, in transaction order.
pub fn fee_digest_of(c: &Consts24, segs: &[Seg], base_fee: u64) -> Word12 {
    fee_digest_of_active(c, segs, base_fee, &[])
}

/// `fee_digest_of` skipping inactive class-padding transactions.
pub fn fee_digest_of_active(c: &Consts24, segs: &[Seg], base_fee: u64, active: &[bool]) -> Word12 {
    let is_active = |si: usize| active.is_empty() || active[si];
    let mut fd = crate::poseidon2_w24::ZERO12;
    let k = segs.len();
    let mut si = 0usize;
    while si < k {
        if matches!(segs[si].op, Op::InputDelete | Op::InputDeleteLock) {
            let act = is_active(si);
            let mut j = si;
            let mut v2 = false;
            let mut n_in = 0usize;
            while j < k && matches!(segs[j].op, Op::InputDelete | Op::InputDeleteLock) {
                if segs[j].op == Op::InputDeleteLock { v2 = true; }
                n_in += 1;
                j += 1;
            }
            let mut n_out = 0usize;
            while j < k && segs[j].op == Op::OutputInsert { n_out += 1; j += 1; }
            let is_reg = j < k && segs[j].op == Op::BridgeRegister;
            if act {
                let ver = if v2 { 2u8 } else if is_reg { 3u8 } else { 1u8 };
                let rf = realized_fee(base_fee, vsize(ver, n_in, n_out));
                let mut a = crate::poseidon2_w24::ZERO12;
                a[0] = F::new(lo(rf));
                a[1] = F::new(hi(rf));
                fd = hash_two_n12(c, &fd, &a);
            }
            si = j;
        } else {
            si += 1;
        }
    }
    fd
}

// spec: def:capclass
/// The block's (payload length, load), as the in-circuit accumulators compute them.
pub fn block_occupancy(segs: &[Seg], active: &[bool]) -> (u64, u64) {
    use crate::state_machine::{block_load, payload_vbytes};
    let is_active = |si: usize| active.is_empty() || active[si];
    let k = segs.len();
    let mut shapes: Vec<(u8, usize, usize)> = Vec::new();
    let mut si = 0usize;
    while si < k {
        if matches!(segs[si].op, Op::InputDelete | Op::InputDeleteLock) {
            let act = is_active(si);
            let mut j = si; let mut v2 = false; let mut n_in = 0usize;
            while j < k && matches!(segs[j].op, Op::InputDelete | Op::InputDeleteLock) {
                if segs[j].op == Op::InputDeleteLock { v2 = true; }
                n_in += 1; j += 1;
            }
            let mut n_out = 0usize;
            while j < k && segs[j].op == Op::OutputInsert { n_out += 1; j += 1; }
            let is_reg = j < k && segs[j].op == Op::BridgeRegister;
            if act { shapes.push((if v2 { 2 } else if is_reg { 3 } else { 1 }, n_in, n_out)); }
            si = j;
        } else { si += 1; }
    }
    let (mut n_cb, mut tot_in, mut tot_out, mut n_v2, mut n_v3, mut n_rel) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    for (i, s) in segs.iter().enumerate() {
        if !is_active(i) { continue; }
        match s.op {
            Op::CoinbaseInsert => n_cb += 1,
            Op::InputDelete | Op::InputDeleteLock => tot_in += 1,
            Op::OutputInsert => tot_out += 1,
            Op::BridgeLock => n_v2 += 1,
            Op::BridgeRegister => n_v3 += 1,
            Op::BridgeRelease { .. } => n_rel += 1, // spec: def:capclass
            _ => {} // spec: def:capclass
        }
    }
    // spec: rule:basefee
    (payload_vbytes(n_cb, shapes, n_rel), block_load(n_cb, tot_in, tot_out, n_v2, n_v3, n_rel))
}

/// Digest over each spend's signed message, in delete order.
pub fn msg_digest_of(c: &Consts24, segs: &[Seg], msgs: &[Word12]) -> Word12 {
    msg_digest_of_active(c, segs, msgs, &[])
}

/// `msg_digest_of` skipping inactive class-padding deletes.
pub fn msg_digest_of_active(c: &Consts24, segs: &[Seg], msgs: &[Word12], active: &[bool]) -> Word12 {
    let em = effective_msgs(c, segs, &[], msgs, active);
    let is_active = |si: usize| active.is_empty() || active[si];
    let mut md = crate::poseidon2_w24::ZERO12;
    let mut di = 0usize;
    for (si, s) in segs.iter().enumerate() {
        if is_active(si) && matches!(s.op, Op::InputDelete | Op::InputDeleteLock) {
            md = hash_two_n12(c, &md, &em.get(di).copied().unwrap_or_default());
            di += 1;
        }
    }
    md
}

/// The integrated block AIR; `economics` enables the fee and emission identities.
pub struct BlockAir { pub c: Consts24, pub depth: usize, pub segs: usize, pub ops: Vec<Op>, pub economics: bool, pub height: u64,
    pub derive_emission: bool }

impl BaseAir<F> for BlockAir {
    fn width(&self) -> usize { WIDTH }
    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let h = self.depth + 2;
        let real = self.segs * h;
        let total = real.next_power_of_two();
        let mut v = vec![F::zero(); total * PRE];
        for (si, op) in self.ops.iter().enumerate() {
            let base = si * h;
            v[base * PRE + SC0] = F::one();
            v[(base + 1) * PRE + SC1] = F::one();
            for r in 2..h { v[(base + r) * PRE + SM] = F::one(); }
            v[(base + h - 1) * PRE + SMLAST] = F::one();
            for r in 2..h {
                let l = (r - 2) as u32;
                if l < 16 { v[(base + r) * PRE + PLO] = F::new(1u32 << l); } else { v[(base + r) * PRE + PHI] = F::new(1u32 << (l - 16)); }
                if r + 1 < h { v[(base + r) * PRE + FMID] = F::one(); }
            }
            if si == 1 { for r in 0..h { v[(base + r) * PRE + IS_SEG1] = F::one(); } }
            let cb = matches!(op, Op::CoinbaseInsert);
            for r in 0..h {
                if cb { v[(base + r) * PRE + SCB] = F::one(); }
            }
            if cb { v[(base + 1) * PRE + SCBC1] = F::one(); }
            if h >= 5 { v[(base + 2) * PRE + P2] = F::one(); v[(base + 3) * PRE + P3] = F::one(); v[(base + 4) * PRE + P4] = F::one(); }
            if h >= LANE0 + NWORD + 1 {
                v[(base + LANE0) * PRE + LEXP] = F::one();
                for w in 0..NWORD { v[(base + LANE0 + w) * PRE + LFOLD] = F::one(); }
                v[(base + LANE0 + NWORD) * PRE + LCMP] = F::one();
            }
        }
        v[SGEN] = F::one();
        v[(real - 1) * PRE + SFIN] = F::one();
        if let Some((row, col)) = forge_preprocessed_cell() {
            let i = row * PRE + col;
            if i < v.len() { v[i] = if v[i] == F::zero() { F::one() } else { F::zero() }; }
        }
        Some(RowMajorMatrix::new(v, PRE))
    }
}

#[cfg(feature = "test-fixtures")]
thread_local! { static FORGE_PREPROCESSED_CELL: core::cell::Cell<Option<(usize, usize)>> = const { core::cell::Cell::new(None) }; }
#[cfg(feature = "test-fixtures")]
pub fn set_forge_preprocessed_cell_for_test(c: Option<(usize, usize)>) -> Option<(usize, usize)> { FORGE_PREPROCESSED_CELL.with(|x| x.replace(c)) }
#[cfg(feature = "test-fixtures")]
fn forge_preprocessed_cell() -> Option<(usize, usize)> { FORGE_PREPROCESSED_CELL.with(|x| x.get()) }
#[cfg(not(feature = "test-fixtures"))]
fn forge_preprocessed_cell() -> Option<(usize, usize)> { None }
pub const PRE_COLS: usize = PRE;

pub mod compact;

impl<AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder> Air<AB> for BlockAir {
    fn eval(&self, builder: &mut AB) {
        self.eval_layout::<false, AB>(builder)
    }
}

impl BlockAir {
    pub(super) fn eval_layout<const COMPACT: bool, AB: AirBuilderWithPublicValues<F = F> + p3_air::PairBuilder>(&self, builder: &mut AB) {
        use compact::LayoutRow;
        let main = builder.main();
        let row = main.row_slice(0);
        let next_row = main.row_slice(1);
        let local = LayoutRow::<_, COMPACT>(&row);
        let next = LayoutRow::<_, COMPACT>(&next_row);
        if COMPACT {
            compact::constrain_schedule(builder, &self.c, &row);
        }
        let (sc0, sc1, sm, smlast, scb, sgen, sfin, scbc1, is_seg1, plo, phi, fmid, pp2, pp3, pp4) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            let e = |i: usize| -> AB::Expr { s[i].into() };
            (e(SC0), e(SC1), e(SM), e(SMLAST), e(SCB), e(SGEN), e(SFIN), e(SCBC1), e(IS_SEG1), e(PLO), e(PHI), e(FMID), e(P2), e(P3), e(P4))
        };
        let hasexp: AB::Expr = AB::Expr::one();
        let pis: Vec<AB::Expr> = (0..NUM_PIS).map(|i| builder.public_values()[i].into()).collect();
        let r_old = |i: usize| pis[i].clone();
        let r_new = |i: usize| pis[N2 + i].clone();
        let em_lo = pis[2 * N2].clone();
        let em_hi = pis[2 * N2 + 1].clone();
        let ccb_pi = |i: usize| pis[2 * N2 + 2 + i].clone();
        let ccb1_pi = |i: usize| pis[PI_CCB1 + i].clone();
        let has2_pi = pis[PI_HAS2].clone();
        let ain_lo_pi = pis[3 * N2 + 2].clone();
        let ain_hi_pi = pis[3 * N2 + 3].clone();
        let aout_lo_pi = pis[3 * N2 + 4].clone();
        let aout_hi_pi = pis[3 * N2 + 5].clone();
        let owner_digest = |i: usize| pis[4 * N2 + 6 + i].clone();
        let spent_cin = |i: usize| pis[5 * N2 + 6 + i].clone();
        let msg_digest = |i: usize| pis[6 * N2 + 6 + i].clone();
        let fee_digest = |i: usize| pis[PI_FEE + 4 + i].clone();
        let matured_leaf = |i: usize| pis[PI_MATURED + i].clone();
        let mcb1_pi = |i: usize| pis[PI_MCB1 + i].clone();
        let has2mat_pi = pis[PI_HAS2MAT].clone();
        let l = |i: usize| -> AB::Expr { local[i].into() };
        let one = AB::Expr::one();
        let slock = l(SLOCKW); let srel = l(SRELW); let sreg = l(SREGW);
        let stxlock = l(STXLOCKW);
        builder.assert_zero(slock.clone() * (slock.clone() - one.clone()));
        builder.assert_zero(srel.clone() * (srel.clone() - one.clone()));
        builder.assert_zero(sreg.clone() * (sreg.clone() - one.clone()));
        builder.assert_zero(stxlock.clone() * (stxlock.clone() - one.clone()));
        let sins = l(INS); let sdel = l(DEL);
        let scb2 = l(SCB2);
        builder.assert_zero(scb2.clone() * (scb2.clone() - one.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SCB2].into() - scb2.clone()));
        builder.assert_zero(scb2.clone() * (one.clone() - sins.clone()));
        builder.assert_zero(scb2.clone() * (one.clone() - is_seg1.clone()));
        builder.assert_zero(is_seg1.clone() * sc0.clone() * (has2_pi.clone() - scb2.clone()));
        let scb2c1 = l(SCB2C1);
        builder.assert_zero(scb2c1.clone() - sc1.clone() * scb2.clone());
        let sdcm0 = l(DCM0); let sdcm1 = l(DCM1); let sicm1 = l(ICM1);
        let p16 = AB::Expr::from(F::new(1 << 16));
        let ia = l(ISACT);
        builder.assert_zero(ia.clone() * (ia.clone() - one.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[ISACT].into() - ia.clone()));
        builder.when_transition().assert_zero(smlast.clone() * (one.clone() - ia.clone()) * next[ISACT].into());
        builder.when_transition().assert_zero(sfin.clone() * next[ISACT].into());
        builder.assert_zero(sdel.clone() * (sdel.clone() - one.clone()));
        builder.assert_zero(sins.clone() * (sins.clone() - one.clone()));
        let smat = l(MAT); let matc1 = l(MATC1);
        builder.assert_zero(smat.clone() * (smat.clone() - one.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[MAT].into() - smat.clone()));
        builder.assert_zero(sdel.clone() + sins.clone() + slock.clone() + sreg.clone() + smat.clone() - ia.clone());
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[DEL].into() - sdel.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[INS].into() - sins.clone()));
        builder.assert_zero(srel.clone() * (one.clone() - sins.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SLOCKW].into() - slock.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SRELW].into() - srel.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SREGW].into() - sreg.clone()));
        builder.assert_zero(sdcm0.clone() - sc0.clone() * sdel.clone());
        builder.assert_zero(sdcm1.clone() - sc1.clone() * sdel.clone());
        builder.assert_zero(sicm1.clone() - sc1.clone() * sins.clone());
        builder.assert_zero(matc1.clone() - sc1.clone() * smat.clone());

        let out = l(OUT); let stxs = l(STXSW); let stxe = l(STXEW); let scin = l(SCINW);
        let prevdel = l(PREVDEL); let anydel = l(ANYDEL);
        builder.assert_zero(out.clone() - sins.clone() * (one.clone() - scb.clone() - scb2.clone() - srel.clone()));
        builder.when_transition().assert_zero(smlast.clone() * next[OUT].into() * (one.clone() - sdel.clone() - out.clone()));
        builder.assert_zero(stxe.clone() * (one.clone() - out.clone() - sdel.clone()));
        builder.assert_zero(scb.clone() * sdel.clone());
        builder.assert_zero(scb.clone() * (slock.clone() + sreg.clone() + srel.clone() + smat.clone()));
        builder.assert_zero(scb2.clone() * (srel.clone() + smat.clone() + sdel.clone() + slock.clone() + sreg.clone()));
        builder.assert_zero(scb.clone() * (one.clone() - sins.clone()));
        builder.when_first_row().assert_zero(prevdel.clone());
        builder.when_first_row().assert_zero(anydel.clone());
        builder.when_transition().assert_zero(smlast.clone() * (next[PREVDEL].into() - sdel.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[PREVDEL].into() - prevdel.clone()));
        builder.when_transition().assert_zero(smlast.clone() * (next[ANYDEL].into() - (anydel.clone() + sdel.clone() - anydel.clone() * sdel.clone())));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[ANYDEL].into() - anydel.clone()));
        builder.when_first_row().assert_zero(l(TXIDX));
        builder.when_transition().assert_zero(smlast.clone() * (next[TXIDX].into() - l(TXIDX) - next[STXSW].into()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[TXIDX].into() - l(TXIDX)));
        builder.when_first_row().assert_zero(l(TXEND));
        builder.when_transition().assert_zero(smlast.clone() * (next[TXEND].into() - l(TXEND) - stxe.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[TXEND].into() - l(TXEND)));
        let (prevbrg, anybrg, anyrel) = (l(PREVBRG), l(ANYBRG), l(ANYREL));
        let brg_op = slock.clone() + sreg.clone();
        let or_brg = anybrg.clone() + brg_op.clone() - anybrg.clone() * brg_op.clone();
        let or_rel = anyrel.clone() + srel.clone() - anyrel.clone() * srel.clone();
        builder.when_first_row().assert_zero(prevbrg.clone());
        builder.when_transition().assert_zero(smlast.clone() * (next[PREVBRG].into() - brg_op));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[PREVBRG].into() - prevbrg.clone()));
        builder.when_first_row().assert_zero(anybrg.clone());
        builder.when_transition().assert_zero(smlast.clone() * (next[ANYBRG].into() - or_brg));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[ANYBRG].into() - anybrg.clone()));
        builder.when_first_row().assert_zero(anyrel.clone());
        builder.when_transition().assert_zero(smlast.clone() * (next[ANYREL].into() - or_rel));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[ANYREL].into() - anyrel.clone()));
        builder.assert_zero(stxs.clone() - sdel.clone() * (one.clone() - prevdel.clone()));
        builder.assert_zero(stxs.clone() * (one.clone() - stxs.clone()));
        builder.assert_zero(stxs.clone() * (one.clone() - sdel.clone()));
        builder.assert_zero(stxs.clone() * anydel.clone() * (one.clone() - l(PREVOUT) - prevbrg));
        // spec: rule:bridgeposition
        builder.assert_zero(stxs.clone() * anybrg * (one.clone() - l(SLKTX) - l(SRGTX)));
        // spec: def:placement
        builder.assert_zero(stxs.clone() * anyrel);
        builder.when_transition().assert_zero(smlast.clone() * (one.clone() - next[ISACT].into()) * l(DEL));
        builder.when_last_row().assert_zero(l(ISACT) * l(DEL));
        builder.assert_zero(scin.clone() - sc1.clone() * sdel.clone() * (one.clone() - anydel.clone()));
        builder.when_transition().assert_zero(smlast.clone()
            * (stxe.clone() - out.clone() * (one.clone() - next[OUT].into()) - stxlock.clone() * (one.clone() - out.clone())));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * stxe.clone());
        builder.when_last_row().assert_zero((one.clone() - smlast.clone()) * stxe.clone());
        // Exact-fill backstop: with no padding tail the final row is a real segment
        // row, and the Lean Terminal premise (discharged from ModPremises.hpad,
        // which also carries the lock term and the v2 message binding) does not
        // apply, so a lock or register transaction must not end on the last row.
        builder.when_last_row().assert_zero(stxe.clone() * l(SLKTX));
        builder.when_last_row().assert_zero(stxe.clone() * l(SRGTX));

        let prevout = l(PREVOUT); let hasnext = l(HASNEXT); let ocm0 = l(OCM0); let sflr = l(SFLRW);
        builder.when_first_row().assert_zero(prevout.clone());
        builder.when_transition().assert_zero(smlast.clone() * (next[PREVOUT].into() - out.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[PREVOUT].into() - prevout.clone()));
        let prevmat = l(PREVMAT);
        builder.when_first_row().assert_zero(prevmat.clone());
        let or_mat = smat.clone() + prevmat.clone() - smat.clone() * prevmat.clone();
        builder.when_transition().assert_zero(smlast.clone() * (next[PREVMAT].into() - or_mat));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[PREVMAT].into() - prevmat.clone()));
        let fire2 = matc1.clone() * prevmat.clone();
        let mat2acc = l(MAT2ACC);
        builder.when_first_row().assert_zero(mat2acc.clone());
        builder.when_transition().assert_zero(next[MAT2ACC].into() - mat2acc.clone() - fire2.clone());
        builder.when_last_row().assert_zero(has2mat_pi.clone() - mat2acc.clone() - fire2.clone());
        builder.assert_zero(has2mat_pi.clone() * (has2mat_pi.clone() - one.clone()));
        let t1_last = prevmat.clone() + smat.clone() - prevmat.clone() * smat.clone();
        for i in 0..N2 {
            builder.when_last_row().assert_zero((one.clone() - t1_last.clone()) * matured_leaf(i));
        }
        {
            let sopw = l(SOPW);
            builder.assert_eq(sopw.clone(), ia.clone() * (one.clone() - scb.clone() - scb2.clone() - slock.clone() - sreg.clone()));
            let (idxlo, idxhi, wlo, whi, flo, fhi) = (l(IDXLO), l(IDXHI), l(IDXLO_W), l(IDXHI_W), l(IDXFLO), l(IDXFHI));
            let bit = l(BIT);
            builder.assert_zero(sc0.clone() * idxlo.clone());
            builder.assert_zero(sc0.clone() * idxhi.clone());
            builder.when_transition().assert_zero((sc0.clone() + sc1.clone()) * (next[IDXLO].into() - idxlo.clone()));
            builder.when_transition().assert_zero((sc0.clone() + sc1.clone()) * (next[IDXHI].into() - idxhi.clone()));
            builder.when_transition().assert_zero(fmid.clone() * (next[IDXLO].into() - idxlo.clone() - bit.clone() * plo.clone()));
            builder.when_transition().assert_zero(fmid.clone() * (next[IDXHI].into() - idxhi.clone() - bit.clone() * phi.clone()));
            builder.assert_zero(smlast.clone() * (flo.clone() - idxlo.clone() - bit.clone() * plo.clone()));
            builder.assert_zero(smlast.clone() * (fhi.clone() - idxhi.clone() - bit.clone() * phi.clone()));
            builder.assert_zero(smlast.clone() * sopw.clone() * (wlo.clone() - flo.clone()));
            builder.assert_zero(smlast.clone() * sopw.clone() * (whi.clone() - fhi.clone()));
            let non_s = scb.clone() + scb2.clone() + slock.clone() + sreg.clone();
            builder.assert_zero(non_s.clone() * wlo.clone());
            builder.assert_zero(non_s * whi.clone());
            builder.assert_zero((one.clone() - ia.clone()) * wlo.clone());
            builder.assert_zero((one.clone() - ia.clone()) * whi.clone());
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[IDXLO_W].into() - wlo.clone()));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[IDXHI_W].into() - whi.clone()));
        }
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[HASNEXT].into() - hasnext.clone()));
        builder.when_transition().assert_zero(smlast.clone() * (hasnext.clone() - next[OUT].into()));
        builder.when_last_row().assert_zero(smlast.clone() * hasnext.clone());
        builder.assert_zero(ocm0.clone() - sc0.clone() * out.clone());
        let notsole = prevout.clone() + hasnext.clone() - prevout.clone() * hasnext.clone();
        builder.assert_zero(sflr.clone() - ocm0.clone() * notsole);

        let ino: [AB::Expr; W2] = core::array::from_fn(|i| l(INO + i));
        let inn: [AB::Expr; W2] = core::array::from_fn(|i| l(INN + i));
        let _ = emit_perm(builder, &self.c, ino, PO, &l);
        let _ = emit_perm(builder, &self.c, inn, PN, &l);

        for kk in 2..N2 {
            builder.assert_zero(sc0.clone() * (one.clone() - sreg.clone()) * l(INO + kk));
        }
        for i in 0..N2 {
            builder.assert_zero(sreg.clone() * sc0.clone() * (l(INO + i) - l(INO + N2 + i)));
        }
        for i in 0..N2 { builder.assert_zero(sc1.clone() * (l(INO + i) - l(ONODE + i))); }

        let bit = l(BIT);
        builder.assert_zero(sm.clone() * bit.clone() * (bit.clone() - one.clone()));
        for i in 0..N2 {
            let sib = l(SIB + i);
            let on = l(ONODE + i); let nn = l(NNODE + i);
            builder.assert_zero(sm.clone() * (l(INO + i) - ((one.clone() - bit.clone()) * on.clone() + bit.clone() * sib.clone())));
            builder.assert_zero(sm.clone() * (l(INO + N2 + i) - ((one.clone() - bit.clone()) * sib.clone() + bit.clone() * on)));
            builder.assert_zero(sm.clone() * (l(INN + i) - ((one.clone() - bit.clone()) * nn.clone() + bit.clone() * sib.clone())));
            builder.assert_zero(sm.clone() * (l(INN + N2 + i) - ((one.clone() - bit.clone()) * sib + bit.clone() * nn)));
        }

        for i in 0..N2 {
            let o = l(oo(i)); let n = l(no(i));
            builder.when_transition().assert_zero(sc0.clone() * (next[ONODE + i].into() - o.clone()));
            builder.when_transition().assert_zero(next[ONODE + i].into() * sc1.clone() - sdcm1.clone() * ia.clone() * o.clone());
            builder.when_transition().assert_zero(next[NNODE + i].into() * sc1.clone()
                - sicm1.clone() * ia.clone() * o.clone() + scbc1.clone() * ia.clone() * o.clone()
                + scb2c1.clone() * ia.clone() * o.clone()
                - matc1.clone() * ia.clone() * o.clone());
            let cont = sm.clone() * (one.clone() - smlast.clone());
            builder.when_transition().assert_zero(cont.clone() * (next[ONODE + i].into() - o.clone()));
            builder.when_transition().assert_zero(cont * (next[NNODE + i].into() - n.clone()));
            builder.assert_zero(smlast.clone() * (o - l(CR + i)));
        }

        for i in 0..N2 {
            let cr = l(CR + i);
            builder.assert_zero(sgen.clone() * (cr.clone() - r_old(i)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[CR + i].into() - cr.clone()));
            builder.when_transition().assert_zero(smlast.clone() * (next[CR + i].into() - l(no(i))));
            builder.assert_zero(sfin.clone() * (l(no(i)) - r_new(i)));
            if i == 0 && self.economics { builder.assert_zero(sfin.clone() * (l(TXIDX) - l(TXEND) - stxe.clone())); }
        }

        let rpin_e: [AB::Expr; W2] = core::array::from_fn(|i| l(RPIN + i));
        let _ = emit_perm(builder, &self.c, rpin_e, RPPERM, &l);
        for i in 0..N2 {
            let rpn = l(RPNODE + i); let rps = l(RPSIB + i);
            builder.assert_zero(sm.clone() * (l(RPIN + i) - ((one.clone() - bit.clone()) * rpn.clone() + bit.clone() * rps.clone())));
            builder.assert_zero(sm.clone() * (l(RPIN + N2 + i) - ((one.clone() - bit.clone()) * rps + bit.clone() * rpn)));
            builder.when_transition().assert_zero(next[RPNODE + i].into() * sc1.clone() - sdcm1.clone() * ia.clone() * l(oo(i)));
            let cont = sm.clone() * (one.clone() - smlast.clone());
            builder.when_transition().assert_zero(cont * (next[RPNODE + i].into() - l(rpo(i))));
            builder.assert_zero(smlast.clone() * (sdel.clone() + sins.clone() + smat.clone()) * (l(rpo(i)) - r_old(i)));
        }

        let (sc0n, scbn) = {
            let prep = builder.preprocessed();
            let s = prep.row_slice(1);
            let e = |i: usize| -> AB::Expr { s[i].into() };
            (e(SC0), e(SCB))
        };
        let slockn: AB::Expr = next[SLOCKW].into();
        let sreln: AB::Expr = next[SRELW].into();
        let sdeln: AB::Expr = next[DEL].into();
        let sinsn: AB::Expr = next[INS].into();
        let scb2n: AB::Expr = next[SCB2].into();
        let stxsn: AB::Expr = next[STXSW].into();
        let nlo: AB::Expr = next[INO].into();
        let nhi: AB::Expr = next[INO + 1].into();
        let amt_lo = l(INO); let amt_hi = l(INO + 1);
        let buckets = [
            (AIN, sdel.clone(), sdeln.clone()),
            (AOUT, sins.clone() - scb.clone() - scb2.clone() + slock.clone() - srel.clone(),
                   sinsn.clone() - scbn.clone() - scb2n.clone() + slockn.clone() - sreln.clone()),
            (ACB, scb.clone() + scb2.clone(), scbn.clone() + scb2n.clone()),
        ];
        for (acc, sel, seln) in buckets {
            builder.assert_zero(sgen.clone() * (l(acc) - sel.clone() * amt_lo.clone()));
            builder.assert_zero(sgen.clone() * (l(acc + 1) - sel.clone() * amt_hi.clone()));
            let g = sc0n.clone() * seln;
            builder.when_transition().assert_eq(next[acc].into(), l(acc) + g.clone() * nlo.clone());
            builder.when_transition().assert_eq(next[acc + 1].into(), l(acc + 1) + g * nhi.clone());
        }

        builder.assert_zero(sgen.clone() * (l(IAMT) - sdel.clone() * amt_lo.clone()));
        builder.assert_zero(sgen.clone() * (l(IAMT + 1) - sdel.clone() * amt_hi.clone()));
        let glatch = sc0n.clone() * sdeln.clone();
        let g_txstart = sc0n.clone() * stxsn.clone();
        builder.when_transition().assert_eq(next[IAMT].into(),
            l(IAMT) + glatch.clone() * nlo.clone() - g_txstart.clone() * l(IAMT));
        builder.when_transition().assert_eq(next[IAMT + 1].into(),
            l(IAMT + 1) + glatch.clone() * nhi.clone() - g_txstart.clone() * l(IAMT + 1));
        let g_out = sc0n.clone() * (sinsn.clone() - scbn.clone() - scb2n.clone() - sreln.clone());
        builder.assert_zero(sgen.clone() * (l(OSUM) - (sins.clone() - scb.clone() - scb2.clone() - srel.clone()) * amt_lo.clone()));
        builder.assert_zero(sgen.clone() * (l(OSUM + 1) - (sins.clone() - scb.clone() - scb2.clone() - srel.clone()) * amt_hi.clone()));
        let out_sel = sins.clone() - scb.clone() - scb2.clone() - srel.clone();
        builder.assert_zero(sgen.clone() * (l(NIN) - sdel.clone()));
        builder.assert_zero(sgen.clone() * (l(NOUT) - out_sel.clone()));
        builder.when_transition().assert_eq(next[NIN].into(),
            l(NIN) + glatch.clone() - g_txstart.clone() * l(NIN));
        builder.when_transition().assert_eq(next[NOUT].into(),
            l(NOUT) * (one.clone() - g_txstart.clone()) + g_out.clone());
        builder.when_transition().assert_eq(next[OSUM].into(),
            l(OSUM) * (one.clone() - g_txstart.clone()) + g_out.clone() * nlo.clone());
        builder.when_transition().assert_eq(next[OSUM + 1].into(),
            l(OSUM + 1) * (one.clone() - g_txstart.clone()) + g_out * nhi.clone());
        let recon = |b: &mut AB, base: usize| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for kk in 0..16 {
                let bit = l(base + kk);
                b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                acc += bit * AB::Expr::from(F::new(1u32 << kk));
            }
            acc
        };
        let q = recon(builder, FDLO) - AB::Expr::from(F::new(1u32 << 6));
        if self.economics {
            for kk in 7..16 {
                builder.assert_zero(stxe.clone() * l(FDLO + kk));
            }
            let alk_lo = stxlock.clone() * l(LKA);
            let alk_hi = stxlock.clone() * l(LKA + 1);
            let reg_fee = crate::bridge_register::REGISTRATION_FEE;
            let rgf_lo = l(SRGTX) * AB::Expr::from(F::new(lo(reg_fee)));
            let rgf_hi = l(SRGTX) * AB::Expr::from(F::new(hi(reg_fee)));
            builder.assert_zero(stxe.clone()
                * (l(IAMT) - l(OSUM) - alk_lo - rgf_lo - l(FEE_LO) - l(SEC_LO) - q.clone() * p16.clone()));
            builder.assert_zero(stxe.clone()
                * (l(IAMT + 1) - l(OSUM + 1) - alk_hi - rgf_hi - l(FEE_HI) - l(SEC_HI) + q.clone()));

            let reconn = |b: &mut AB, base: usize, n: usize| -> AB::Expr {
                let mut acc = AB::Expr::zero();
                for kk in 0..n {
                    let bit = l(base + kk);
                    b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                    acc += bit * AB::Expr::from(F::new(1u32 << kk));
                }
                acc
            };
            let p8 = AB::Expr::from(F::new(1 << 8));
            let two17 = AB::Expr::from(F::new(1 << 17));
            let b0 = pis[PI_FEE].clone(); let b1 = pis[PI_FEE + 1].clone();
            builder.assert_zero(stxe.clone() * pis[PI_FEE + 2].clone());
            builder.assert_zero(stxe.clone() * pis[PI_FEE + 3].clone());
            use crate::state_machine::{WIRE_FIXED, WIRE_LOCK_EXTRA, WIRE_V3_EXTRA, WIRE_PER_INPUT, WIRE_PER_OUTPUT, VSIZE_REF};
            let vw0 = reconn(builder, VW0, 8); let vw1 = reconn(builder, VW1, 8); let vw2 = reconn(builder, VW2, 2);
            let vsize = AB::Expr::from(F::new(WIRE_FIXED as u32))
                + l(SLKTX) * AB::Expr::from(F::new(WIRE_LOCK_EXTRA as u32)) + l(SRGTX) * AB::Expr::from(F::new(WIRE_V3_EXTRA as u32))
                + l(NIN) * AB::Expr::from(F::new(WIRE_PER_INPUT as u32)) + l(NOUT) * AB::Expr::from(F::new(WIRE_PER_OUTPUT as u32));
            builder.when_first_row().assert_zero(l(VSACC));
            builder.when_transition().assert_zero(smlast.clone() * (next[VSACC].into() - l(VSACC) - stxe.clone() * vsize.clone()));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[VSACC].into() - l(VSACC)));
            // spec: def:capclass
            let segc = scb.clone() + l(SCB2) + sdel.clone() + out.clone() + l(SLOCKW) + l(SREGW) + srel.clone();
            builder.when_first_row().assert_zero(l(SEGACC));
            builder.when_transition().assert_zero(smlast.clone() * (next[SEGACC].into() - l(SEGACC) - segc.clone()));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SEGACC].into() - l(SEGACC)));
            builder.when_first_row().assert_zero(l(NINACC));
            builder.when_transition().assert_zero(smlast.clone() * (next[NINACC].into() - l(NINACC) - sdel.clone()));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[NINACC].into() - l(NINACC)));
            builder.when_first_row().assert_zero(l(RELACC));
            builder.when_transition().assert_zero(smlast.clone() * (next[RELACC].into() - l(RELACC) - srel.clone()));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[RELACC].into() - l(RELACC)));
            let seg_total = l(SEGACC) + segc;
            let nin_total = l(NINACC) + sdel.clone();
            let blr = reconn(builder, BL_R, 3);
            let blq = l(BL_Q);
            builder.when_last_row().assert_zero(seg_total + AB::Expr::from(F::new(7)) - AB::Expr::from(F::new(8)) * blq.clone() - blr);
            let blge = l(BL_GE);
            builder.assert_zero(blge.clone() * (blge.clone() - one.clone()));
            let bload = l(BLOAD);
            builder.when_last_row().assert_zero(bload.clone() - blge.clone() * nin_total.clone() - (one.clone() - blge.clone()) * blq.clone());
            let bd1 = reconn(builder, BL_D1, 13); let bd2 = reconn(builder, BL_D2, 13);
            builder.when_last_row().assert_zero(bload.clone() - nin_total - bd1);
            builder.when_last_row().assert_zero(bload - blq - bd2);
            // spec: rule:basefee
            {
                use crate::state_machine::{BODY_FRAMING_BYTES, COINBASE_OUTPUT_VBYTES, RELEASE_VBYTES};
                let framing = AB::Expr::from(F::new(BODY_FRAMING_BYTES as u32))
                    + (one.clone() + pis[PI_HAS2].clone()) * AB::Expr::from(F::new(COINBASE_OUTPUT_VBYTES as u32));
                let rel_term = (l(RELACC) + srel.clone()) * AB::Expr::from(F::new(RELEASE_VBYTES as u32));
                builder.when_last_row().assert_zero(l(VSACC) + stxe.clone() * vsize.clone() + framing + rel_term - pis[PI_PAYLOAD_LEN].clone());
            }
            builder.when_last_row().assert_zero(l(BLOAD) - pis[PI_BLOCK_LOAD].clone());
            builder.assert_zero(stxe.clone() * (vsize - vw0.clone() - p8.clone() * vw1.clone() - p16.clone() * vw2.clone()));
            let rr = reconn(builder, FDR, 13); let rd = reconn(builder, FDRD, 13);
            builder.assert_zero(stxe.clone() * (rr.clone() + rd - AB::Expr::from(F::new((VSIZE_REF - 1) as u32))));
            let c0 = reconn(builder, DC0, 18) - two17.clone(); let c1 = reconn(builder, DC1, 18) - two17.clone();
            let c2 = reconn(builder, DC2, 18) - two17.clone(); let c3 = reconn(builder, DC3, 18) - two17.clone();
            let (flo, fhi) = (l(FEE_LO), l(FEE_HI));
            let (g0, g1) = (AB::Expr::from(F::new((VSIZE_REF & 0xFF) as u32)), AB::Expr::from(F::new((VSIZE_REF >> 8) as u32)));
            let d0 = b0.clone() * vw0.clone() - flo.clone() * g0.clone() - rr;
            let d1 = b0.clone() * vw1.clone() - flo * g1.clone();
            let d2 = b0 * vw2.clone() + b1.clone() * vw0 - fhi.clone() * g0;
            let d3 = b1.clone() * vw1 - fhi * g1;
            let d4 = b1 * vw2;
            builder.assert_zero(stxe.clone() * (d0 - p8.clone() * c0.clone()));
            builder.assert_zero(stxe.clone() * (d1 + c0 - p8.clone() * c1.clone()));
            builder.assert_zero(stxe.clone() * (d2 + c1 - p8.clone() * c2.clone()));
            builder.assert_zero(stxe.clone() * (d3 + c2 - p8.clone() * c3.clone()));
            builder.assert_zero(stxe.clone() * (d4 + c3));

            let c32 = AB::Expr::from(F::new(32));
            let ninc = reconn(builder, NINCAP, 6); let noutc = reconn(builder, NOUTCAP, 6);
            builder.assert_zero(stxe.clone() * (l(NIN) + ninc - c32.clone()));
            builder.assert_zero(stxe.clone() * (l(NOUT) + noutc - c32));
            let nl = l(NOUTL);
            builder.assert_zero(nl);
            builder.assert_zero(stxe.clone() * l(SLKTX) * (l(NOUT) - one.clone()));
            builder.assert_zero(stxe.clone() * l(SRGTX) * (l(NOUT) - one.clone()));
        }

        let g_amt = sc0.clone() * (one.clone() - sreg.clone());
        let ar_lo = recon(builder, ARLO);
        let ar_hi = recon(builder, ARHI);
        builder.assert_zero(g_amt.clone() * (l(INO) - ar_lo));
        builder.assert_zero(g_amt * (l(INO + 1) - ar_hi));
        let g_floor = sflr.clone() + ocm0.clone() * l(SLKTX) + sc0.clone() * srel.clone();
        let d_lo = recon(builder, CDLO);
        let d_hi = recon(builder, CDHI);
        let cb1 = l(CB1);
        let cb2 = l(CB2);
        builder.assert_zero(cb1.clone() * (cb1.clone() - one.clone()));
        builder.assert_zero(cb2.clone() * (cb2.clone() - one.clone()));
        let fl = crate::state_machine::FLOOR;
        let flo = AB::Expr::from(F::new((fl & 0xFFFF) as u32));
        let fhi = AB::Expr::from(F::new(((fl >> 16) & 0xFFFF) as u32));
        builder.assert_zero(g_floor.clone() * (l(INO) - flo - d_lo + cb1.clone() * p16.clone()));
        builder.assert_zero(g_floor.clone() * (l(INO + 1) - fhi - cb1 - d_hi + cb2.clone() * p16.clone()));
        builder.assert_zero(g_floor * cb2);

        let g_lock = slock.clone() * sc0.clone();
        let ld_lo = recon(builder, LKDLO);
        let ld_hi = recon(builder, LKDHI);
        let lb1 = l(LKB1);
        let lb2 = l(LKB2);
        builder.assert_zero(lb1.clone() * (lb1.clone() - one.clone()));
        builder.assert_zero(lb2.clone() * (lb2.clone() - one.clone()));
        let lmin = crate::state_machine::MIN_LOCK_AMOUNT;
        let lmlo = AB::Expr::from(F::new((lmin & 0xFFFF) as u32));
        let lmhi = AB::Expr::from(F::new(((lmin >> 16) & 0xFFFF) as u32));
        builder.assert_zero(g_lock.clone() * (l(INO) - lmlo) - ld_lo + lb1.clone() * p16.clone());
        builder.assert_zero(g_lock.clone() * (l(INO + 1) - lmhi) - lb1 - ld_hi + lb2.clone() * p16.clone());
        builder.assert_zero(g_lock * lb2);

        let height_f = pis[PI_HEIGHT].clone() + pis[PI_HEIGHT + 1].clone() * AB::Expr::from(F::new(1 << 16));
        let salt_in: [AB::Expr; W2] =
            core::array::from_fn(|i| if i == 0 { height_f.clone() } else { AB::Expr::zero() });
        let emit_site = |builder: &mut AB, input: [AB::Expr; W2], site: usize, base: usize| {
            debug_assert_eq!(PERM_BASES[site], base);
            if COMPACT {
                compact::bind(builder, input, site, &row)
            } else {
                emit_perm(builder, &self.c, input, base, &l)
            }
        };
        let cbsalt = emit_site(builder, salt_in, 3, SALTPERM);
        if self.economics {
            for i in 0..N2 {
                builder.assert_zero(scb.clone() * sc1.clone() * (l(INO + N2 + i) - cbsalt[i].clone()));
            }
        }
        let salt_in1: [AB::Expr; W2] = core::array::from_fn(|i|
            if i == 0 { height_f.clone() } else if i == N2 { AB::Expr::one() } else { AB::Expr::zero() });
        let cbsalt1 = emit_site(builder, salt_in1, 4, SALTPERM1);
        if self.economics {
            for i in 0..N2 {
                builder.assert_zero(scb2c1.clone() * (l(INO + N2 + i) - cbsalt1[i].clone()));
            }
        }

        for i in 0..N2 {
            builder.assert_zero(scb.clone() * sc1.clone() * (l(oo(i)) - ccb_pi(i)));
        }
        for i in 0..N2 {
            builder.assert_zero(scb2c1.clone() * (l(oo(i)) - ccb1_pi(i)));
        }
        for i in 0..N2 {
            builder.assert_zero((one.clone() - has2_pi.clone()) * ccb1_pi(i));
        }
        let matc1_first = matc1.clone() * (one.clone() - prevmat.clone());
        let matc1_second = matc1.clone() * prevmat.clone();
        for i in 0..N2 {
            builder.assert_zero(matc1_first.clone() * (l(oo(i)) - matured_leaf(i)));
            builder.assert_zero(matc1_second.clone() * (l(oo(i)) - mcb1_pi(i)));
        }
        for i in 0..N2 {
            builder.assert_zero((one.clone() - has2mat_pi.clone()) * mcb1_pi(i));
        }
        builder.assert_zero(sfin.clone() * (l(AIN) - ain_lo_pi));
        builder.assert_zero(sfin.clone() * (l(AIN + 1) - ain_hi_pi));
        builder.assert_zero(sfin.clone() * (l(AOUT) - aout_lo_pi));
        builder.assert_zero(sfin.clone() * (l(AOUT + 1) - aout_hi_pi));

        // spec: def:execroot
        let op_type = sins.clone() + scb.clone() + scb2.clone()
            + AB::Expr::from(F::new(2)) * smat.clone()
            + AB::Expr::from(F::new(3)) * slock.clone()
            + AB::Expr::from(F::new(3)) * srel.clone()
            + AB::Expr::from(F::new(5)) * sreg.clone();
        if !COMPACT {
            let rcin: [AB::Expr; W2] = core::array::from_fn(|x|
                if x < N2 { l(oo(x)) }
                else if x == N2 { AB::Expr::from(F::new(DOM_BRIDGE_COIN)) }
                else { AB::Expr::zero() });
            let _rc = emit_perm(builder, &self.c, rcin, RCFOLD, &l);
        }
        let relin: [AB::Expr; W2] =
            core::array::from_fn(|x| if x < N2 { l(oo(x)) } else { l(NF + (x - N2)) });
        let relpair = emit_site(builder, relin, 6, RELPAIR);
        let via_onode = slock.clone() + sreg.clone();
        for x in 0..N2 {
            builder.assert_eq(l(RIGHTB + x),
                srel.clone() * relpair[x].clone()
                    + via_onode.clone() * l(ONODE + x)
                    + (one.clone() - srel.clone() - via_onode.clone()) * l(oo(x)));
        }
        let leaf_in: [AB::Expr; W2] = core::array::from_fn(|x|
            if x == 0 { op_type.clone() }
            else if x == 1 { l(TXIDX) }
            else if x == 2 { l(IDXLO_W) }
            else if x == 3 { l(IDXHI_W) }
            else if x == 4 { l(RELG_LO) }
            else if x == 5 { l(RELG_HI) }
            else if x < N2 { AB::Expr::zero() }
            else { l(RIGHTB + (x - N2)) });
        let leaf = emit_site(builder, leaf_in, 7, LPERM);
        let fold_in: [AB::Expr; W2] = core::array::from_fn(|x|
            if x < N2 { l(DACC + x) } else { leaf[x - N2].clone() });
        let fold = emit_site(builder, fold_in, 8, FPERM);
        // spec: def:execroot
        let g_dacc = (sc1.clone() - scbc1.clone() - scb2c1.clone()) * ia.clone();
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(DACC + i));
            builder.when_transition().assert_zero(g_dacc.clone() * (next[DACC + i].into() - fold[i].clone()));
            builder.when_transition().assert_zero((one.clone() - g_dacc.clone()) * (next[DACC + i].into() - l(DACC + i)));
            builder.when_last_row().assert_zero(l(DACC + i) - pis[3 * N2 + 6 + i].clone());
        }
        let bfold_in: [AB::Expr; W2] =
            core::array::from_fn(|x| if x < N2 { l(BDACC + x) } else { leaf[x - N2].clone() });
        let bfold = emit_site(builder, bfold_in, 9, BDFPERM);
        let g_bdacc = sc1.clone() * (l(SLOCKW) + l(SRELW) + l(SREGW));
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(BDACC + i));
            builder.when_transition().assert_zero(g_bdacc.clone() * (next[BDACC + i].into() - bfold[i].clone()));
            builder.when_transition().assert_zero((one.clone() - g_bdacc.clone()) * (next[BDACC + i].into() - l(BDACC + i)));
            builder.when_last_row().assert_zero(l(BDACC + i) - pis[PI_BRIDGE_OP_DIGEST + i].clone());
        }

        let g_lkd = l(SLF);
        let lkin: [AB::Expr; W2] = core::array::from_fn(|x| if x < N2 { l(LKD + x) } else { l(CPERM + (x - N2)) });
        let _ = emit_site(builder, lkin, 10, LKPERM);
        let lk2in: [AB::Expr; W2] =
            core::array::from_fn(|x| if x < N2 { l(LK2D + x) } else { l(LWIN + (x - N2)) });
        let _ = emit_site(builder, lk2in, 11, LK2PERM);
        let smlast_n: AB::Expr = { let p = builder.preprocessed(); let s = p.row_slice(1); s[SMLAST].into() };
        let g_lk2 = slock.clone() * (sc0.clone() + sc1.clone() + smlast_n.clone()) + sreg.clone() * sc0.clone();
        for i in 0..N2 {
            builder.assert_zero(sc0.clone() * slock.clone() * (l(LWIN + i) - l(INO + N2 + i)));
            builder.assert_zero(sc0.clone() * sreg.clone() * (l(LWIN + i) - l(INO + N2 + i)));
            builder.assert_zero(sc1.clone() * slock.clone() * (l(LWIN + i) - l(INO + N2 + i)));
            builder.assert_zero(smlast_n.clone() * slock.clone() * (l(LWIN + i) - l(LWORD + i)));
            builder.assert_zero(sc0.clone() * slock.clone() * (l(LWORD + i) - l(INO + i)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[LWORD + i].into() - l(LWORD + i)));
            builder.when_first_row().assert_zero(l(LKD + i));
            builder.when_transition().assert_zero(g_lkd.clone() * (next[LKD + i].into() - l(lko(i))));
            builder.when_transition().assert_zero((one.clone() - g_lkd.clone()) * (next[LKD + i].into() - l(LKD + i)));
            builder.when_first_row().assert_zero(l(LK2D + i));
            builder.when_transition().assert_zero(g_lk2.clone() * (next[LK2D + i].into() - l(lk2o(i))));
            builder.when_transition().assert_zero((one.clone() - g_lk2.clone()) * (next[LK2D + i].into() - l(LK2D + i)));
            builder.when_last_row().assert_zero(l(LKD + i) - l(LK2D + i)); // the weld
        }
        for k in 0..2 {
            builder.when_transition().assert_zero(smlast.clone() * next[SLOCKW].into() * (l(LKA + k) - next[INO + k].into()));
        }

        let fein: [AB::Expr; W2] = core::array::from_fn(|x|
            if x < N2 { l(FEED + x) }
            else if x == N2 { l(FEE_LO) }
            else if x == N2 + 1 { l(FEE_HI) }
            else { AB::Expr::zero() });
        let _ = emit_site(builder, fein, 12, FEEPERM);
        let g_feed = stxe.clone() * ia.clone();
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(FEED + i));
            builder.when_transition().assert_zero(g_feed.clone() * (next[FEED + i].into() - l(feo(i))));
            builder.when_transition().assert_zero((one.clone() - g_feed.clone()) * (next[FEED + i].into() - l(FEED + i)));
            if self.economics {
                builder.when_last_row().assert_zero(
                    stxe.clone() * l(feo(i)) + (one.clone() - stxe.clone()) * l(FEED + i) - fee_digest(i));
            }
        }

        let owin: [AB::Expr; W2] =
            core::array::from_fn(|x| if x < N2 { l(OWD + x) } else { l(INO + x) });
        let _ = emit_site(builder, owin, 13, OWPERM);
        let g_owd = sdcm0.clone() * ia.clone();
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(OWD + i));
            builder.when_transition().assert_zero(g_owd.clone() * (next[OWD + i].into() - l(owo(i))));
            builder.when_transition().assert_zero((one.clone() - g_owd.clone()) * (next[OWD + i].into() - l(OWD + i)));
            builder.when_last_row().assert_zero(l(OWD + i) - owner_digest(i));
        }

        let mgin: [AB::Expr; W2] =
            core::array::from_fn(|x| if x < N2 { l(MSGD + x) } else { l(MSG + (x - N2)) });
        let _ = emit_site(builder, mgin, 14, MSGPERM);
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(MSGD + i));
            builder.when_transition().assert_zero(g_owd.clone() * (next[MSGD + i].into() - l(mgo(i))));
            builder.when_transition().assert_zero((one.clone() - g_owd.clone()) * (next[MSGD + i].into() - l(MSGD + i)));
            builder.when_last_row().assert_zero(l(MSGD + i) - msg_digest(i));
        }
        for i in 0..N2 {
            builder.assert_zero(g_owd.clone() * (l(MSG + i) - l(TXMSG + i)));
        }

        for i in 0..N2 {
            builder.assert_zero(scin.clone() * ia.clone() * (l(oo(i)) - spent_cin(i)));
        }

        if self.economics {
            let mut k2 = AB::Expr::zero();
            for b in 0..12 {
                let bit = l(CBK2 + b);
                builder.assert_zero(sfin.clone() * bit.clone() * (bit.clone() - one.clone()));
                k2 += bit * AB::Expr::from(F::new(1u32 << b));
            }
            let kc = k2 - AB::Expr::from(F::new(2048));
            let sec_tot_lo = l(ASEC) + stxe.clone() * l(SEC_LO);
            let sec_tot_hi = l(ASEC + 1) + stxe.clone() * l(SEC_HI);
            let rel_tot_lo = l(AREL) + l(RELF_LO);
            let rel_tot_hi = l(AREL + 1) + l(RELF_HI);
            builder.assert_zero(sfin.clone()
                * (l(ACB) - em_lo.clone() - sec_tot_lo - rel_tot_lo - kc.clone() * p16));
            builder.assert_zero(sfin.clone() * (l(ACB + 1) - em_hi.clone() - sec_tot_hi - rel_tot_hi + kc));
        } else {
            let _ = (&em_lo, &em_hi, &sfin, &p16);
        }

        // spec: rule:coinbase
        if self.economics && self.derive_emission {
            use crate::state_machine::EMISSION_INITIAL;
            let mut em_lo_exp = AB::Expr::zero();
            let mut em_hi_exp = AB::Expr::zero();
            for k in 0..27usize {
                let e = l(ERA2 + k);
                let em_k = EMISSION_INITIAL >> k;
                em_lo_exp += e.clone() * AB::Expr::from(F::new((em_k & 0xFFFF) as u32));
                em_hi_exp += e * AB::Expr::from(F::new(((em_k >> 16) & 0xFFFF) as u32));
            }
            builder.assert_zero(sfin.clone() * (em_lo.clone() - em_lo_exp));
            builder.assert_zero(sfin.clone() * (em_hi.clone() - em_hi_exp));
        }

        if self.economics && self.derive_emission {
            use crate::air::base_fee_next_model as bfn;
            use crate::state_machine::{TARGET_LOAD, TARGET_PAYLOAD};
            let cst = |x: u64| AB::Expr::from(F::new(x as u32));
            let bits = |b: &mut AB, base: usize, n: usize| -> AB::Expr {
                let mut acc = AB::Expr::zero();
                for kk in 0..n {
                    let bit = l(base + kk);
                    b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                    acc += bit * AB::Expr::from(F::new(1u32 << kk));
                }
                acc
            };
            let boolean = |b: &mut AB, col: usize| -> AB::Expr {
                let x = l(col);
                b.assert_zero(x.clone() * (x.clone() - one.clone()));
                x
            };
            let p8 = cst(256);
            let p16 = cst(1 << 16);
            let bb: [AB::Expr; 4] = core::array::from_fn(|i| bits(builder, BFN_BB + 8 * i, 8));
            let pl = bits(builder, BFN_PL, bfn::PL_BITS);
            let ld = bits(builder, BFN_LD, bfn::LD_BITS);
            let e = bits(builder, BFN_E, bfn::E_BITS);
            let u = l(BFN_U);
            let ab: [AB::Expr; 4] = [bits(builder, BFN_A, 8), bits(builder, BFN_A + 8, 8), bits(builder, BFN_A + 16, 8), bits(builder, BFN_A + 24, 5)];
            let aval = ab[0].clone() + ab[1].clone() * p8.clone() + ab[2].clone() * p16.clone() + ab[3].clone() * cst(1 << 24);
            let dl: [AB::Expr; 4] = core::array::from_fn(|i| bits(builder, BFN_DELTA + 8 * i, 8));
            let rm: [AB::Expr; 4] = [bits(builder, BFN_REM, 8), bits(builder, BFN_REM + 8, 8), bits(builder, BFN_REM + 16, 8), bits(builder, BFN_REM + 24, 3)];
            let rem = rm[0].clone() + rm[1].clone() * p8.clone() + rm[2].clone() * p16.clone() + rm[3].clone() * cst(1 << 24);
            let e3 = bits(builder, BFN_E3, bfn::E3_BITS);
            let dc: [AB::Expr; 3] = core::array::from_fn(|m| bits(builder, BFN_DC + m * bfn::DC_BITS, bfn::DC_BITS) - cst(bfn::DC_OFF as u64));
            let e7 = bits(builder, BFN_E7, bfn::E7_BITS);
            let rw: [AB::Expr; 4] = core::array::from_fn(|i| bits(builder, BFN_RAW + 8 * i, 8));
            let rawbit0 = l(BFN_RAW);
            let rc: [AB::Expr; 3] = core::array::from_fn(|k| bits(builder, BFN_RC + k * bfn::RC_BITS, bfn::RC_BITS) - cst(bfn::RC_OFF as u64));
            let e8 = bits(builder, BFN_E8, bfn::E8_BITS);
            let sel = boolean(builder, BFN_SEL);
            let ge = boolean(builder, BFN_GE);
            let eq = boolean(builder, BFN_EQ);
            let gt = boolean(builder, BFN_GT);
            let dz = boolean(builder, BFN_DZ);
            let fl = boolean(builder, BFN_FL);
            let cp = boolean(builder, BFN_CP);
            let nsel = one.clone() - sel.clone();
            let neq = one.clone() - eq.clone();
            let mut lr = |x: AB::Expr| builder.assert_zero(sfin.clone() * x);
            lr(pis[PI_PARENT_BF].clone() - bb[0].clone() - bb[1].clone() * p8.clone());
            lr(pis[PI_PARENT_BF + 1].clone() - bb[2].clone() - bb[3].clone() * p8.clone());
            lr(pis[PI_PARENT_PL].clone() - pl.clone());
            lr(pis[PI_PARENT_LD].clone() - ld.clone());
            lr((sel.clone() * cst(2) - one.clone()) * (pl.clone() - ld.clone() * cst(bfn::K_SEL)) - e - nsel.clone());
            lr(u.clone() - sel.clone() * pl - nsel.clone() * ld);
            let tau = sel.clone() * cst(TARGET_PAYLOAD) + nsel.clone() * cst(TARGET_LOAD);
            lr((ge.clone() * cst(2) - one.clone()) * (u - tau) - aval.clone() - neq.clone());
            lr(eq.clone() * aval);
            lr(eq.clone() * (one.clone() - ge.clone()));
            lr(gt.clone() - ge.clone() * neq.clone());
            let (dtp, dtl) = (bfn::den_bytes(true), bfn::den_bytes(false));
            let den: [AB::Expr; 4] = core::array::from_fn(|j| sel.clone() * cst(dtp[j]) + nsel.clone() * cst(dtl[j]));
            let limb = |k: usize| -> AB::Expr {
                let mut v = AB::Expr::zero();
                for i in 0..4 { for j in 0..4 { if i + j == k {
                    v += dl[i].clone() * den[j].clone() - bb[i].clone() * ab[j].clone();
                } } }
                if k < 4 { v += rm[k].clone() - bb[k].clone() * neq.clone(); }
                v
            };
            let g: [AB::Expr; 4] = core::array::from_fn(|m| limb(2 * m) + limb(2 * m + 1) * p8.clone());
            lr(g[0].clone() - dc[0].clone() * p16.clone());
            lr(g[1].clone() + dc[0].clone() - dc[1].clone() * p16.clone());
            lr(g[2].clone() + dc[1].clone() - dc[2].clone() * p16.clone());
            lr(g[3].clone() + dc[2].clone());
            let denv = den[0].clone() + den[1].clone() * p8.clone() + den[2].clone() * p16.clone() + den[3].clone() * cst(1 << 24);
            lr(denv - one.clone() - rem - e3);
            for i in 0..4 { lr(dz.clone() * dl[i].clone()); }
            let dsum = dl[0].clone() + dl[1].clone() + dl[2].clone() + dl[3].clone();
            lr((one.clone() - dz.clone()) * (dsum - one.clone() - e7.clone()));
            lr(dz.clone() * e7);
            let s = gt.clone() * cst(2) - one.clone();
            let lt = one.clone() - ge.clone();
            let bump = gt.clone() * dz.clone() - lt * dz.clone();
            let r = |k: usize| -> AB::Expr {
                let mut v = rw[k].clone() - bb[k].clone() - s.clone() * dl[k].clone();
                if k == 0 { v -= bump.clone(); }
                v
            };
            lr(r(0) - rc[0].clone() * p8.clone());
            lr(r(1) + rc[0].clone() - rc[1].clone() * p8.clone());
            lr(r(2) + rc[1].clone() - rc[2].clone() * p8.clone());
            lr(r(3) + rc[2].clone() + cp.clone() * p8.clone());
            for i in 1..4 { lr(fl.clone() * rw[i].clone()); }
            lr(fl.clone() * (rw[0].clone() - rawbit0));
            let hi3 = rw[1].clone() + rw[2].clone() + rw[3].clone() + cp.clone();
            lr((one.clone() - fl.clone()) * (rw[0].clone() + hi3 * cst(2) - cst(2) - e8.clone()));
            lr(fl.clone() * e8);
            lr(cp.clone() * fl.clone());
            let lo4 = rw[0].clone() + rw[1].clone() * p8.clone();
            let hi4 = rw[2].clone() + rw[3].clone() * p8;
            lr(pis[PI_FEE].clone() - lo4.clone() - fl * (cst(2) - rw[0].clone()) - cp.clone() * (cst(0xFFFF) - lo4));
            lr(pis[PI_FEE + 1].clone() - hi4.clone() - cp * (cst(0xFFFF) - hi4));
            lr(pis[PI_FEE + 2].clone());
            lr(pis[PI_FEE + 3].clone());
        }

        {
            use crate::state_machine::AGG_LAG;
            let two16 = AB::Expr::from(F::new(1 << 16));
            let h = pis[PI_HEIGHT].clone() + pis[PI_HEIGHT + 1].clone() * two16;
            let mut d = AB::Expr::zero();
            for i in 0..29 {
                let b = l(RLHD2 + i);
                builder.assert_zero(srel.clone() * b.clone() * (b.clone() - one.clone()));
                d += b * AB::Expr::from(F::new(1u32 << i));
            }
            builder.assert_zero(srel.clone() * (h - AB::Expr::from(F::new((AGG_LAG + 1) as u32)) - d));
        }

        let (sdf, sdr, slo) = (l(SDIGFOLD), l(SDIGRST), l(SLASTOUT));
        let one = AB::Expr::one();
        let (slktx, slf) = (l(SLKTX), l(SLF));
        let srgtx = l(SRGTX);
        let (gfold, grst) = (sdf.clone(), sdr.clone());
        let sdf_v1 = sdf.clone() - slf.clone();
        let glast = sdf_v1.clone() * slo.clone();
        let gnlast = sdf_v1.clone() * (one.clone() - slo.clone());
        builder.assert_zero(sdf.clone() - sc1.clone() * (l(DEL) + l(OUT) * l(ANYDEL)) - slf.clone());
        builder.assert_zero(sdr.clone() - sc1.clone() * l(STXSW));
        builder.assert_zero(slo.clone() - sdf_v1.clone() * l(OUT) * (one.clone() - l(HASNEXT)));
        builder.assert_zero(slktx.clone() * (slktx.clone() - one.clone()));
        builder.assert_zero(slf.clone() * (slf.clone() - one.clone()));
        {
            let host = l(HOSTW);
            builder.assert_zero(host.clone() * (host.clone() - one.clone()));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[HOSTW].into() - host.clone()));
            builder.when_transition().assert_zero(smlast.clone() * (host.clone() - next[SLOCKW].into() - next[SREGW].into()));
            builder.when_last_row().assert_zero(host.clone());
            builder.assert_zero(slf.clone() - host * (pp2.clone() + (pp3.clone() + pp4.clone()) * (one.clone() - l(SRGTX))));
        }
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SLKTX].into() - slktx.clone()));
        builder.when_transition().assert_zero(l(STXEW) * slktx.clone() * (one.clone() - next[SLOCKW].into()));
        builder.assert_zero(srgtx.clone() * (srgtx.clone() - one.clone()));
        builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[SRGTX].into() - srgtx.clone()));
        builder.when_transition().assert_zero(l(STXEW) * srgtx.clone() * (one.clone() - next[SREGW].into()));
        builder.when_transition().assert_zero(l(STXEW) * next[SREGW].into() * (one.clone() - srgtx.clone()));
        builder.assert_zero(l(SREGW) * (one.clone() - prevout.clone()));
        builder.assert_zero(slktx.clone() * srgtx.clone());
        let intra_tx = next[OUT].into() + next[DEL].into() - next[STXSW].into();
        builder.when_transition().assert_zero(smlast.clone() * intra_tx.clone() * (next[SLKTX].into() - slktx.clone()));
        builder.when_transition().assert_zero(smlast.clone() * intra_tx * (next[SRGTX].into() - srgtx.clone()));
        builder.when_transition().assert_zero(l(STXEW) * next[SLOCKW].into() * (one.clone() - slktx.clone()));
        builder.when_transition().assert_zero(smlast.clone() * next[SLOCKW].into() * (one.clone() - l(STXEW)));
        builder.assert_zero(l(STXLOCKW) - l(STXEW) * slktx.clone());

        let dig_in: [AB::Expr; W2] = core::array::from_fn(|x| if x < N2 { l(DIGIN + x) } else { l(CPERM + (x - N2)) });
        let tag_in: [AB::Expr; W2] = core::array::from_fn(|x| {
            if x == 0 { AB::Expr::from_canonical_u32(crate::digest_w24::DOM_LAST_OUTPUT) }
            else if x < N2 { AB::Expr::zero() }
            else { l(CWOWN + (x - N2)) }
        });
        let dig_out = emit_site(builder, dig_in, 15, DIGPERM);
        let tag_out = emit_site(builder, tag_in, 16, CWTAG);
        let cw_in: [AB::Expr; W2] = core::array::from_fn(|x| {
            if x < N2 { tag_out[x].clone() } else { l(INO + N2 + (x - N2)) }
        });
        let cw_out = emit_site(builder, cw_in, 17, CWPERM);

        let dom_w0 = AB::Expr::from_canonical_u32(crate::digest_w24::DOM_DIGEST);
        let w0 = |i: usize| -> AB::Expr {
            match i {
                0 => dom_w0.clone(),
                1 => (one.clone() - slktx.clone() - srgtx.clone())
                         * AB::Expr::from_canonical_u32(crate::digest_w24::TX_VERSION_V1)
                     + slktx.clone() * AB::Expr::from_canonical_u32(crate::digest_w24::TX_VERSION_LOCK)
                     + srgtx.clone() * AB::Expr::from_canonical_u32(crate::digest_w24::TX_VERSION_REGISTER),
                2..=7 => l(W0F + i - 2),
                8 => pis[PI_NETWORK].clone(),
                9 => pis[PI_NETWORK + 1].clone(),
                10 => l(FD_D),
                11 => l(FD_D + 1),
                _ => AB::Expr::zero(),
            }
        };
        for i in 0..N2 {
            builder.assert_zero(hasexp.clone() * l(DIGIN + i) - grst.clone() * w0(i) - (hasexp.clone() - grst.clone()) * l(DIGACC + i));
        }

        {
            let table = fork_pair_table();
            let recon = |b: &mut AB, base: usize, n: usize| -> AB::Expr {
                let mut acc = AB::Expr::zero();
                for k in 0..n {
                    let bit = l(base + k);
                    b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                    acc += bit * AB::Expr::from_canonical_u32(1 << k);
                }
                acc
            };
            let mut onehot = AB::Expr::zero();
            for i in 0..FD_PAIRS {
                let sel = l(FD_SEL + i);
                builder.assert_zero(sel.clone() * (sel.clone() - one.clone()));
                onehot += sel;
            }
            builder.assert_zero(onehot - one.clone());

            let e = recon(builder, FD_EB, FD_SLACK_BITS);
            builder.assert_zero(e - l(FD_E));
            let g = recon(builder, FD_GB, FD_SLACK_BITS);
            builder.assert_zero(g - l(FD_G));
            for lane in 0..2 {
                let d = recon(builder, FD_DB + 16 * lane, 16);
                builder.assert_zero(d - l(FD_D + lane));
            }
            let hb = recon(builder, FD_HB, FD_SLACK_BITS);
            builder.assert_zero(hb.clone()
                - pis[PI_HEIGHT].clone()
                - pis[PI_HEIGHT + 1].clone() * AB::Expr::from_canonical_u32(1 << 16));

            for (i, &(net, h_i, f_i, next)) in table.iter().enumerate() {
                let sel = l(FD_SEL + i);
                builder.assert_zero(sel.clone()
                    * (hb.clone() - AB::Expr::from_canonical_u64(h_i) - l(FD_E)));
                if let Some(nh) = next {
                    builder.assert_zero(sel.clone()
                        * (AB::Expr::from_canonical_u64(nh) - one.clone() - hb.clone() - l(FD_G)));
                }
                let _ = (net, f_i);
            }
            for lane in 0..2 {
                let shift = 16 * lane;
                let mut d_sum = AB::Expr::zero();
                let mut n_sum = AB::Expr::zero();
                for (i, &(net, _, f_i, _)) in table.iter().enumerate() {
                    let sel = l(FD_SEL + i);
                    d_sum += sel.clone() * AB::Expr::from_canonical_u32((f_i >> shift) & 0xFFFF);
                    n_sum += sel * AB::Expr::from_canonical_u32((net >> shift) & 0xFFFF);
                }
                builder.assert_zero(l(FD_D + lane) - d_sum);
                builder.assert_zero(pis[PI_NETWORK + lane].clone() - n_sum);
            }
        }

        for i in 0..N2 {
            builder.assert_zero(gnlast.clone() * (l(CPERM + i) - l(oo(i))));
            builder.assert_zero(glast.clone() * (l(CPERM + i) - cw_out[i].clone()));
        }
        for i in 0..N2 {
            builder.when_transition().assert_zero(hasexp.clone() * sc0.clone() * (next[CWOWN + i].into() - l(INO + N2 + i)));
        }
        for i in 0..N2 {
            builder.when_first_row().assert_zero(l(DIGACC + i));
            builder.when_transition().assert_zero(gfold.clone() * (next[DIGACC + i].into() - dig_out[i].clone()));
            builder.when_transition().assert_zero((hasexp.clone() - gfold.clone()) * (next[DIGACC + i].into() - l(DIGACC + i)));
        }

        let (lexp, lfold, lcmp) = {
            let p = builder.preprocessed();
            let s = p.row_slice(0);
            let e = |i: usize| -> AB::Expr { s[i].into() };
            (e(LEXP), e(LFOLD), e(LCMP))
        };
        let slo = l(SLO_SEG);
        let gslo = slo.clone();
        builder.assert_zero(hasexp.clone() * slo.clone() * (slo.clone() - one.clone()));
        builder
            .when_transition()
            .assert_zero(hasexp.clone() * (one.clone() - smlast.clone()) * (next[SLO_SEG].into() - slo.clone()));
        builder.assert_zero(hasexp.clone() * sc1.clone()
            * (slo.clone() - l(SLASTOUT) * (one.clone() - slktx.clone() - srgtx.clone()) - l(SLOCKW) - l(SREGW)));

        let mexp_in: [AB::Expr; W2] = core::array::from_fn(|x| {
            if x < N2 {
                l(DIGACC + x)
            } else if x == N2 {
                AB::Expr::from_canonical_u32(crate::digest_w24::DOM_DIGEST)
            } else {
                AB::Expr::zero()
            }
        });
        let _ = emit_site(builder, mexp_in, 18, MEXP);
        let recon = |b: &mut AB, base: usize, n: usize| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for kk in 0..n {
                let bit = l(base + kk);
                b.assert_zero(hasexp.clone() * bit.clone() * (bit.clone() - one.clone()));
                acc += bit * AB::Expr::from_canonical_u32(1 << kk);
            }
            acc
        };
        let word = recon(builder, MWLO, 16);
        let high = recon(builder, MWHI, 15);
        builder.assert_zero(hasexp.clone() * (l(MLANES) - word.clone() - high * AB::Expr::from_canonical_u32(1 << 16)));
        {
            let mut top = AB::Expr::zero();
            for kk in 8..15 { top += l(MWHI + kk); }
            let mut low24 = word.clone();
            for kk in 0..8 { low24 += l(MWHI + kk) * AB::Expr::from_canonical_u32(1 << (16 + kk)); }
            let z = l(MWZ);
            builder.assert_zero(z.clone() * (z.clone() - one.clone()));
            builder.assert_zero((AB::Expr::from_canonical_u32(7) - top) * l(MWINV) - (one.clone() - z.clone()));
            builder.assert_zero(z * low24);
        }
        let mfold_in: [AB::Expr; W2] = core::array::from_fn(|x| {
            if x < N2 {
                l(MACC + x)
            } else if x == N2 {
                word.clone()
            } else {
                AB::Expr::zero()
            }
        });
        let mfold_out = emit_site(builder, mfold_in, 19, MFOLD);

        for i in 0..NWORD {
            builder.assert_zero(gslo.clone() * lexp.clone() * (l(MLANES + i) - l(MEXP + pend_out(i))));
        }
        for i in 0..N2 {
            builder.assert_zero(gslo.clone() * lexp.clone() * l(MACC + i));
        }
        for i in 0..N2 {
            builder
                .when_transition()
                .assert_zero(gslo.clone() * lfold.clone() * (next[MACC + i].into() - mfold_out[i].clone()));
        }
        for i in 0..NWORD {
            let shifted = if i + 1 < NWORD { l(MLANES + i + 1) } else { AB::Expr::zero() };
            builder
                .when_transition()
                .assert_zero(gslo.clone() * lfold.clone() * (next[MLANES + i].into() - shifted));
        }
        for i in 0..N2 {
            builder.assert_zero(gslo.clone() * lcmp.clone() * (l(MACC + i) - l(TXMSG + i)));
        }

        let gtxs0 = l(STXSW) * sc0.clone();
        let sc0n: AB::Expr = { let p = builder.preprocessed(); let s = p.row_slice(1); s[SC0].into() };
        let stxsn: AB::Expr = next[STXSW].into();
        let gtxs0_next = stxsn * sc0n;
        for i in 0..N2 {
            builder.assert_zero(gtxs0.clone() * (l(TXMSG + i) - l(MSG + i)));
            builder
                .when_transition()
                .assert_zero((one.clone() - gtxs0_next.clone()) * (next[TXMSG + i].into() - l(TXMSG + i)));
        }

        for j in 0..2 {
            builder.assert_zero(grst.clone() * (l(FMAX + j) - l(W0F + 2 + j)));
            builder
                .when_transition()
                .assert_zero((one.clone() - next[SDIGRST].into()) * (next[FMAX + j].into() - l(FMAX + j)));
        }
        for j in 0..2 {
            builder.assert_zero(grst.clone() * (l(HCNT + j) - l(W0F + j)));
            builder
                .when_transition()
                .assert_zero((one.clone() - next[SDIGRST].into()) * (next[HCNT + j].into() - l(HCNT + j)));
        }
        builder.assert_zero(l(STXEW) * (l(NIN) - l(HCNT)));
        builder.assert_zero(l(STXEW) * (l(NOUT) - l(HCNT + 1)));
        for i in 0..32 {
            for base in [FMAXB, FEEB, FDB] {
                let bit = l(base + i);
                builder.assert_zero(bit.clone() * (bit - one.clone()));
            }
        }
        let recon16 = |base: usize| -> AB::Expr {
            let mut acc = AB::Expr::zero();
            for kk in 0..16 {
                acc += l(base + kk) * AB::Expr::from_canonical_u32(1 << kk);
            }
            acc
        };
        let gstxe = l(STXEW);
        let _ = &stxlock;
        let two16 = AB::Expr::from_canonical_u32(1 << 16);
        builder.assert_zero(gstxe.clone() * (recon16(FMAXB) - l(FMAX)));
        builder.assert_zero(gstxe.clone() * (recon16(FMAXB + 16) - l(FMAX + 1)));
        builder.assert_zero(gstxe.clone() * (recon16(FEEB) - l(FEE_LO)));
        builder.assert_zero(gstxe.clone() * (recon16(FEEB + 16) - l(FEE_HI)));
        let (fcb1, fcb2) = (l(FCB1), l(FCB2));
        builder.assert_zero(fcb1.clone() * (fcb1.clone() - one.clone()));
        builder.assert_zero(fcb2.clone() * (fcb2.clone() - one.clone()));
        let cf = l(FSUMC);
        builder.assert_zero(cf.clone() * (cf.clone() - one.clone()));
        builder.assert_zero(gstxe.clone() * (l(FEE_LO) + l(SEC_LO) - l(FSUM_LO) - cf.clone() * two16.clone()));
        builder.assert_zero(gstxe.clone() * (l(FEE_HI) + l(SEC_HI) + cf - l(FSUM_HI)));
        builder.assert_zero(gstxe.clone() * (recon16(FSUMB) - l(FSUM_LO)));
        builder.assert_zero(gstxe.clone() * (recon16(FSUMB + 16) - l(FSUM_HI)));
        builder.assert_zero(gstxe.clone() * (l(FMAX) - l(FSUM_LO) - recon16(FDB) + fcb1.clone() * two16.clone()));
        builder.assert_zero(gstxe.clone() * (l(FMAX + 1) - l(FSUM_HI) - fcb1 - recon16(FDB + 16) + fcb2.clone() * two16));
        builder.assert_zero(gstxe * fcb2);

        // spec: def:txexpiry
        for i in 0..32 {
            for base in [EXPB, HB, EDB] {
                let bit = l(base + i);
                builder.assert_zero(bit.clone() * (bit - one.clone()));
            }
        }
        let h_lo = pis[PI_HEIGHT].clone();
        let h_hi = pis[PI_HEIGHT + 1].clone();
        builder.assert_zero(grst.clone() * (recon16(EXPB) - l(W0F + 4)));
        builder.assert_zero(grst.clone() * (recon16(EXPB + 16) - l(W0F + 5)));
        builder.assert_zero(grst.clone() * (recon16(HB) - h_lo.clone()));
        builder.assert_zero(grst.clone() * (recon16(HB + 16) - h_hi.clone()));
        let (ecb1, ecb2) = (l(ECB1), l(ECB2));
        builder.assert_zero(ecb1.clone() * (ecb1.clone() - one.clone()));
        builder.assert_zero(ecb2.clone() * (ecb2.clone() - one.clone()));
        let two16e = AB::Expr::from_canonical_u32(1 << 16);
        builder.assert_zero(grst.clone() * (l(W0F + 4) - h_lo - recon16(EDB) + ecb1.clone() * two16e.clone()));
        builder.assert_zero(grst.clone() * (l(W0F + 5) - h_hi - ecb1 - recon16(EDB + 16) + ecb2.clone() * two16e));
        builder.assert_zero(grst.clone() * ecb2);

        if self.economics {
            use crate::state_machine::{HALVING_INTERVAL, SEC_FEE_BPS, SEC_FEE_BPS_MAX};
            let p16h = AB::Expr::from(F::new(1 << 16));
            let recn = |b: &mut AB, base: usize, nbits: usize| -> AB::Expr {
                let mut acc = AB::Expr::zero();
                for i in 0..nbits {
                    let bit = l(base + i);
                    b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                    acc += bit * AB::Expr::from(F::new(1u32 << i));
                }
                acc
            };
            let mut era_sum = AB::Expr::zero();
            let mut era_h = AB::Expr::zero();
            let mut bps = AB::Expr::zero();
            for k in 0..27usize {
                let e = l(ERA2 + k);
                builder.assert_zero(e.clone() * (e.clone() - one.clone()));
                era_sum += e.clone();
                era_h += e.clone() * AB::Expr::from(F::new((k as u64 * HALVING_INTERVAL) as u32));
                let r = if k >= SEC_FEE_BPS.len() { SEC_FEE_BPS_MAX } else { SEC_FEE_BPS[k] };
                bps += e * AB::Expr::from(F::new(r as u32));
            }
            let term = l(ERA2 + 27);
            builder.assert_zero(term.clone() * (term.clone() - one.clone()));
            era_sum += term.clone();
            bps += term.clone() * AB::Expr::from(F::new(SEC_FEE_BPS_MAX as u32));
            builder.assert_zero(era_sum - one.clone());
            let rem = recn(builder, ERA2REM, 18);
            let remd = recn(builder, ERA2REMD, 18);
            let height = pis[PI_HEIGHT].clone() + pis[PI_HEIGHT + 1].clone() * p16h.clone();
            let nonterm = one.clone() - term.clone();
            builder.assert_zero(nonterm.clone()
                * (rem.clone() + remd - AB::Expr::from(F::new((HALVING_INTERVAL - 1) as u32))));
            builder.assert_zero(nonterm * (height - era_h - rem));
            {
                const T27: u64 = 27 * HALVING_INTERVAL;
                let (tb1, tb2) = (l(ERATB), l(ERATB + 1));
                builder.assert_zero(tb1.clone() * (tb1.clone() - one.clone()));
                builder.assert_zero(tb2.clone() * (tb2.clone() - one.clone()));
                let dlo = recn(builder, ERATS, 16);
                let dhi = recn(builder, ERATS + 16, 16);
                builder.assert_zero(term.clone() * (pis[PI_HEIGHT].clone()
                    - AB::Expr::from(F::new((T27 & 0xFFFF) as u32)) - dlo + tb1.clone() * p16h.clone()));
                builder.assert_zero(term.clone() * (pis[PI_HEIGHT + 1].clone()
                    - AB::Expr::from(F::new(((T27 >> 16) & 0xFFFF) as u32)) - tb1 - dhi + tb2.clone() * p16h.clone()));
                builder.assert_zero(term * tb2);
            }
            let sb_lo = recn(builder, SECBITS, 16);
            let sb_hi = recn(builder, SECBITS + 16, 16);
            builder.assert_zero(stxe.clone() * (sb_lo - l(SEC_LO)));
            builder.assert_zero(stxe.clone() * (sb_hi - l(SEC_HI)));
            let rr = recn(builder, SECR, 14);
            let rd = recn(builder, SECRD, 14);
            builder.assert_zero(stxe.clone() * (rr.clone() + rd - AB::Expr::from(F::new(9_999))));
            let cc = recn(builder, SECC, 15) - AB::Expr::from(F::new(1 << 14));
            let ten4 = AB::Expr::from(F::new(10_000));
            builder.assert_zero(stxe.clone()
                * (bps.clone() * l(IAMT) - l(SEC_LO) * ten4.clone() - rr - cc.clone() * p16h.clone()));
            builder.assert_zero(stxe.clone()
                * (bps.clone() * l(IAMT + 1) + cc - l(SEC_HI) * ten4.clone()));
            builder.when_transition().assert_zero(smlast.clone()
                * (next[ASEC].into() - l(ASEC) - stxe.clone() * l(SEC_LO)));
            builder.when_transition().assert_zero(smlast.clone()
                * (next[ASEC + 1].into() - l(ASEC + 1) - stxe.clone() * l(SEC_HI)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone())
                * (next[ASEC].into() - l(ASEC)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone())
                * (next[ASEC + 1].into() - l(ASEC + 1)));
            builder.when_first_row().assert_zero(l(ASEC));
            builder.when_first_row().assert_zero(l(ASEC + 1));

            let g_rel0 = sc0.clone() * srel.clone();
            builder.assert_zero((one.clone() - srel.clone()) * l(RELF_LO));
            builder.assert_zero((one.clone() - srel.clone()) * l(RELF_HI));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[RELF_LO].into() - l(RELF_LO)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[RELF_HI].into() - l(RELF_HI)));
            builder.when_last_row().assert_zero((one.clone() - smlast.clone()) * l(RELF_LO));
            builder.when_last_row().assert_zero((one.clone() - smlast.clone()) * l(RELF_HI));
            let rfb_lo = recn(builder, RELFB, 16);
            let rfb_hi = recn(builder, RELFB + 16, 16);
            builder.assert_zero(sc0.clone() * l(RELF_LO) - rfb_lo);
            builder.assert_zero(sc0.clone() * l(RELF_HI) - rfb_hi);
            let r_rem = recn(builder, RELR, 14);
            let r_remd = recn(builder, RELRD, 14);
            builder.assert_zero(g_rel0.clone() * AB::Expr::from(F::new(9_999)) - r_rem.clone() - r_remd);
            let r_cc = recn(builder, RELC, 15) - g_rel0.clone() * AB::Expr::from(F::new(1 << 14));
            let rbps = bps * AB::Expr::from(F::new(2));
            builder.assert_zero(
                sc0.clone() * (rbps.clone() * l(RELG_LO) - l(RELF_LO) * ten4.clone())
                    - r_rem - r_cc.clone() * p16h.clone()
            );
            builder.assert_zero(
                sc0.clone() * (rbps * l(RELG_HI) - l(RELF_HI) * ten4) + r_cc
            );
            let relnc = l(RELNC);
            builder.assert_zero(relnc.clone() * (relnc.clone() - one.clone()));
            builder.assert_zero(
                g_rel0.clone() * l(INO) + sc0.clone() * (l(RELF_LO) - l(RELG_LO)) - relnc.clone() * p16h.clone()
            );
            builder.assert_zero(
                g_rel0 * l(INO + 1) + sc0.clone() * (l(RELF_HI) - l(RELG_HI)) + relnc
            );
            builder.when_first_row().assert_zero(l(AREL));
            builder.when_first_row().assert_zero(l(AREL + 1));
            builder.when_transition().assert_zero(smlast.clone() * (next[AREL].into() - l(AREL) - l(RELF_LO)));
            builder.when_transition().assert_zero(smlast.clone() * (next[AREL + 1].into() - l(AREL + 1) - l(RELF_HI)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[AREL].into() - l(AREL)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[AREL + 1].into() - l(AREL + 1)));
        }

        {
            let p16r = AB::Expr::from(F::new(1 << 16));
            let rec16r = |b: &mut AB, base: usize| -> AB::Expr {
                let mut acc = AB::Expr::zero();
                for kk in 0..16 {
                    let bit = l(base + kk);
                    b.assert_zero(bit.clone() * (bit.clone() - one.clone()));
                    acc += bit * AB::Expr::from(F::new(1u32 << kk));
                }
                acc
            };
            let g_rel0 = sc0.clone() * srel.clone();
            builder.assert_zero((one.clone() - srel.clone()) * l(RELG_LO));
            builder.assert_zero((one.clone() - srel.clone()) * l(RELG_HI));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[RELG_LO].into() - l(RELG_LO)));
            builder.when_transition().assert_zero((one.clone() - smlast.clone()) * (next[RELG_HI].into() - l(RELG_HI)));
            builder.when_last_row().assert_zero((one.clone() - smlast.clone()) * l(RELG_LO));
            builder.when_last_row().assert_zero((one.clone() - smlast.clone()) * l(RELG_HI));
            let rgb_lo = rec16r(builder, RELG_BITS);
            let rgb_hi = rec16r(builder, RELG_BITS + 16);
            builder.assert_zero(sc0.clone() * l(RELG_LO) - rgb_lo);
            builder.assert_zero(sc0.clone() * l(RELG_HI) - rgb_hi);
            let max_rel = crate::state_machine::MAX_RELEASE_AMOUNT;
            let m_lo = AB::Expr::from(F::new((max_rel & 0xFFFF) as u32));
            let m_hi = AB::Expr::from(F::new(((max_rel >> 16) & 0xFFFF) as u32));
            let md_lo = rec16r(builder, RELMAX_DLO);
            let md_hi = rec16r(builder, RELMAX_DHI);
            let mb1 = l(RELMAX_B1);
            builder.assert_zero(mb1.clone() * (mb1.clone() - one.clone()));
            builder.assert_zero(g_rel0.clone() * m_lo - sc0.clone() * l(RELG_LO) - md_lo + mb1.clone() * p16r);
            builder.assert_zero(g_rel0 * m_hi - sc0.clone() * l(RELG_HI) - mb1 - md_hi);
        }

        let del_any_last = anydel.clone() + sdel.clone() - anydel.clone() * sdel.clone();
        for i in 0..N2 {
            builder.when_last_row().assert_zero((one.clone() - del_any_last.clone()) * spent_cin(i));
        }
    }
}


#[cfg(feature = "test-fixtures")]
pub fn sample_cache_pristine_for_test() -> bool {
    FORGE_FORK_PAIRS.read().unwrap_or_else(|p| p.into_inner()).is_none()
        && FORGE_PREPROCESSED_CELL.with(|c| c.get().is_none())
        && FORGE_HEIGHT_PI.with(|c| c.borrow().is_none())
        && FORGE_LEAF_SLOTS.with(|c| c.borrow().is_none())
        && FORGE_UNCHECKED_PLACEMENT.with(|c| !c.get())
        && FORGE_MATURED_WORD.with(|c| c.get().is_none())
        && FORGE_LOCK_WORD_DELTA.with(|c| c.get() == 0)
        && FORGE_LOCK_FOLD_WORDS.with(|c| c.get().is_none())
        && ESCAPE_V1_REGISTER.with(|c| !c.get())
        && FORGE_TRUNCATED_LOCK.with(|c| !c.get())
        && !crate::digest_w24::forge_ignore_caps()
        && TRACE_SLOTS.with(|c| c.borrow().is_none())
        && trace_parent_triple() == (BASE_FEE_GENESIS, 0, 0)
        && trace_base_fee() == BASE_FEE_GENESIS
}
