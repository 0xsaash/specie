#!/usr/bin/env python3
"""Generate the block trace's column builder: for every column the AIR's gates determine, the
value that makes those gates vanish, together with the proof that they do.

This is the half of "a valid block has a satisfying trace" that produces the trace.
A column is determined when some gate solves for it. A booleanity gate `c·(c−1)` does not
determine `c`: it only says `c` is 0 or 1, so such columns stay free witness bits.
A guarded definition `c := G·E` (G a product of 0/1 selectors) makes the gate `G·(c − E)` equal
`G·(G−1)·E`, which vanishes from `G·G = G`; recurrences reduce the same way.
Emitted theorems state each gate as arithmetic over the built columns, not by positional name,
so inserting a constraint cannot silently re-aim them. `--selftest` re-reads the extracted
gate bodies and requires every emitted statement to be one of them.
"""
import argparse, collections, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
SPECIE = os.path.join(ROOT, 'formal', 'Specie')
OUT = os.path.join(SPECIE, 'Machines/ColBuilder.lean')
SPACES = os.path.join(HERE, 'extracted_air_spaces.tsv')
SYMBOLS = os.path.join(ROOT, 'formal', 'extracted', 'block_tx24_column_symbols.tsv')
PERM_INPUTS = os.path.join(ROOT, 'formal', 'extracted', 'perm_block_inputs.txt')
PERM_W, PERM_OUT = 215, 191
PERM_AIRS = ('block_tx24', 'block_wots24')

CELL = re.compile(r'^\((l|n) (\d+)\)$')
REF  = re.compile(r'\((l|n|lp|np|pub_) (\d+)\)')
SEL  = re.compile(r'\b(FIRST|LAST|TRANS)\b')
DEFRE = re.compile(r'^def (gc\d+) \(l n lp np pub_ : Row\) \(FIRST LAST TRANS : Int\) : Int := (.*)$', re.M)
PP01 = {0, 1, 2, 3, 6, 7, 8, 32, 33, 34, 35, 36, 39, 40, 41, 42}
PP_RESIDUE = {0: 0, 1: 1, 40: 2, 33: 2, 41: 3, 42: 4, 35: 18}
PP_NONBOOL = {37, 38, 43, 50, 51, 60}
LAYOUT_HOLD = {3: 0}
from functools import lru_cache


@lru_cache(maxsize=None)
def _col(name):
    want = 'c_' + name
    with open(SYMBOLS, encoding='utf-8') as fh:
        for line in fh:
            if line.startswith('#'):
                continue
            parts = line.rstrip('\n').split('\t')
            if len(parts) >= 2 and parts[0] == want:
                return int(parts[1])
    raise SystemExit('gen_col_builder: no column symbol %r in %s' % (want, SYMBOLS))


WITNESS_OWNED = {2966, 5389, 5390, 5391, 5392, 5422}
RELEASE_SEGMENT_LIMBS = {_col(n) for n in ('RELG_LO', 'RELG_HI', 'RELF_LO', 'RELF_HI')}

WITNESS_OWNED |= {_col('MB_KPW') + _i for _i in range(5)} | {_col('XM_KPX') + _i for _i in range(4)}
WITNESS_OWNED.update({_col('XM_GIDX'), _col('XM_PIDX')})
WITNESS_OWNED.add(5421)
WITNESS_OWNED |= set(range(2216, 2228))
EXTRA_SYMBOLS = {2216 + _i: ('c_NF' if _i == 0 else 'c_NF_%d' % _i) for _i in range(12)}

WITNESS_OWNED |= set(range(5092, 5135))

EXT_DEFS = {}
HOLD_MUL = {_col('MB_WACC'): '0', _col('MB_TACC'): '(pp r 55)'}
for _k in range(12):
    HOLD_MUL[_col('MB_MACC') + _k] = '(pp r 49)'
INO_HI_LANES = set(range(12, 24))
CPERM_LANES = set(range(3431, 3443))
for _k in range(31):
    EXT_DEFS[3690 + _k] = ([3674], "fun r => (c3674 free pp pub r / %d) %% 2" % (2 ** _k))
for _i in range(12):
    EXT_DEFS[3431 + _i] = ([3443, 4379, 3445], "fun r => (c3443 free pp pub r - c4379 free pp pub r) * ((1 - c3445 free pp pub r) * (free r %d) + c3445 free pp pub r * (free r %d)) + c4379 free pp pub r * (free r %d)" % (263 + _i, 3407 + _i, 3431 + _i))
def _bit(v, k): return "((%s) / %d) %% 2" % (v, 2 ** k)
for _k in range(16):
    EXT_DEFS[2887 + _k] = ([0, 4376], "fun r => (pp r 0) * (1 - free r 4376) * (%s)" % _bit("free r 0", _k))
    EXT_DEFS[2903 + _k] = ([1, 4376], "fun r => (pp r 0) * (1 - free r 4376) * (%s)" % _bit("free r 1", _k))
for _k in range(6):
    EXT_DEFS[4829 + _k] = ([4827, 2963], "fun r => (free r 2963) * (%s)" % _bit("32 - c4827 free pp pub r", _k))
    EXT_DEFS[4835 + _k] = ([4828, 2963], "fun r => (free r 2963) * (%s)" % _bit("32 - c4828 free pp pub r", _k))
EXT_DEFS[5028] = ([], "fun r => pub 159")
for _k in range(16):
    EXT_DEFS[4060 + _k] = ([3444, 2975], "fun r => (c3444 free pp pub r) * (%s)" % _bit("free r 2975", _k))
    EXT_DEFS[4076 + _k] = ([3444, 2976], "fun r => (c3444 free pp pub r) * (%s)" % _bit("free r 2976", _k))
    EXT_DEFS[4092 + _k] = ([3444], "fun r => (c3444 free pp pub r) * (%s)" % _bit("pub 118", _k))
    EXT_DEFS[4108 + _k] = ([3444], "fun r => (c3444 free pp pub r) * (%s)" % _bit("pub 119", _k))
EXT_DEFS[4156] = ([3444, 2975], "fun r => if free r 2975 < pub 118 then c3444 free pp pub r else 0")
EXT_DEFS[4157] = ([3444, 2976, 4156], "fun r => if free r 2976 - pub 119 - c4156 free pp pub r < 0 then c3444 free pp pub r else 0")
for _k in range(16):
    EXT_DEFS[4124 + _k] = ([3444, 2975, 4156], "fun r => (c3444 free pp pub r) * (%s)" % _bit("free r 2975 - pub 118 + 65536 * c4156 free pp pub r", _k))
    EXT_DEFS[4140 + _k] = ([3444, 2976, 4156, 4157], "fun r => (c3444 free pp pub r) * (%s)" % _bit("free r 2976 - pub 119 - c4156 free pp pub r + 65536 * c4157 free pp pub r", _k))
_HT = "(pub 118 + 65536 * pub 119)"
# RLHD2 (c_RLHD2 .. c_RLHD2_28, cols 5990-6018): bits of saturating (height - (AGG_LAG+1)).
# Rust fills every row from block_height.saturating_sub(AGG_LAG+1) with AGG_LAG = 6
# (prover/validity/src/air/block_tx24.rs RLHD2 loop). Ramp.gc29 is SRELW-gated packing;
# ogc0-ogc28 are SRELW-gated booleanity. 29 bits fit slack < 2^29. The first admissible
# release height is 7; production history capacity HIST_MAX_HEIGHT = 2^24-2 sits inside
# that width. The block AIR itself does not prove height < 7+2^29.
for _k in range(29):
    EXT_DEFS[5990 + _k] = ([], "fun r => if %s < 7 then 0 else ((%s - 7) / %d) %% 2" % (_HT, _HT, 2 ** _k))
for _e in range(27):
    EXT_DEFS[5766 + _e] = ([], "fun r => if %s / 210000 = %d then 1 else 0" % (_HT, _e))
EXT_DEFS[5793] = ([], "fun r => if %s < 5670000 then 0 else 1" % _HT)
for _j in range(18):
    EXT_DEFS[5794 + _j] = ([], "fun r => if %s < 5670000 then (((%s %% 210000) / %d) %% 2) else 0" % (_HT, _HT, 2 ** _j))
    EXT_DEFS[5812 + _j] = ([], "fun r => if %s < 5670000 then (((209999 - %s %% 210000) / %d) %% 2) else 0" % (_HT, _HT, 2 ** _j))
EXT_DEFS[5862] = ([], "fun r => if pub 118 < 33904 then 1 else 0")
EXT_DEFS[5863] = ([5862], "fun r => if pub 119 - 86 - c5862 free pp pub r < 0 then 1 else 0")
for _j in range(16):
    EXT_DEFS[5830 + _j] = ([5862], "fun r => ((pub 118 - 33904 + 65536 * c5862 free pp pub r) / %d) %% 2" % (2 ** _j))
    EXT_DEFS[5846 + _j] = ([5862, 5863], "fun r => ((pub 119 - 86 - c5862 free pp pub r + 65536 * c5863 free pp pub r) / %d) %% 2" % (2 ** _j))
_SEL = lambda a, b: " + ".join("c%d free pp pub r" % (5766 + e) for e in range(a, b))
_BPS = "(4 * (%s) + 12 * c5773 free pp pub r + 16 * c5774 free pp pub r + 18 * c5775 free pp pub r + 19 * c5776 free pp pub r + 20 * (%s))" % (_SEL(0, 7), _SEL(11, 28))
_SIN = "(c538 free pp pub r + 65536 * c539 free pp pub r)"
_SEC = "(%s * %s / 10000)" % (_BPS, _SIN)
_SLO = "(%s %% 65536)" % _SEC
_SHI = "((%s / 65536) %% 65536)" % _SEC
_SR = "(%s * %s - %s * 10000)" % (_BPS, _SIN, _SEC)
_SC = "(%s * 10000 - %s * c539 free pp pub r)" % (_SHI, _BPS)
_SECRD_ = [538, 539] + list(range(5766, 5794))
_G = "(free r 2963)"
EXT_DEFS[5864] = (_SECRD_, "fun r => %s * %s" % (_G, _SLO))
EXT_DEFS[5865] = (_SECRD_, "fun r => %s * %s" % (_G, _SHI))
for _j in range(16):
    EXT_DEFS[5866 + _j] = (_SECRD_, "fun r => %s * ((%s / %d) %% 2)" % (_G, _SLO, 2 ** _j))
    EXT_DEFS[5882 + _j] = (_SECRD_, "fun r => %s * ((%s / %d) %% 2)" % (_G, _SHI, 2 ** _j))
for _j in range(14):
    EXT_DEFS[5898 + _j] = (_SECRD_, "fun r => %s * ((%s / %d) %% 2)" % (_G, _SR, 2 ** _j))
    EXT_DEFS[5912 + _j] = (_SECRD_, "fun r => %s * (((9999 - %s) / %d) %% 2)" % (_G, _SR, 2 ** _j))
for _j in range(15):
    EXT_DEFS[5926 + _j] = (_SECRD_, "fun r => %s * (((%s + 16384) / %d) %% 2)" % (_G, _SC, 2 ** _j))
_VSZ = "(19 + 156 * free r 4378 + 200 * free r 4380 + 7300 * c4827 free pp pub r + 104 * c4828 free pp pub r)"
_BF = "(pub 90 + 65536 * pub 91)"
_FEE = "(%s * %s / 7527)" % (_BF, _VSZ)
_FR = "(%s * %s %% 7527)" % (_BF, _VSZ)
_FD = [4827, 4828]
EXT_DEFS[2658] = (_FD, "fun r => %s * (%s %% 65536)" % (_G, _FEE))
EXT_DEFS[2659] = (_FD, "fun r => %s * ((%s / 65536) %% 65536)" % (_G, _FEE))
for _j in range(8):
    EXT_DEFS[4842 + _j] = (_FD, "fun r => %s * ((%s / %d) %% 2)" % (_G, _VSZ, 2 ** _j))
    EXT_DEFS[4850 + _j] = (_FD, "fun r => %s * (((%s / 256) / %d) %% 2)" % (_G, _VSZ, 2 ** _j))
for _j in range(2):
    EXT_DEFS[4858 + _j] = (_FD, "fun r => %s * (((%s / 65536) / %d) %% 2)" % (_G, _VSZ, 2 ** _j))
for _j in range(13):
    EXT_DEFS[4860 + _j] = (_FD, "fun r => %s * ((%s / %d) %% 2)" % (_G, _FR, 2 ** _j))
    EXT_DEFS[4873 + _j] = (_FD, "fun r => %s * (((7526 - %s) / %d) %% 2)" % (_G, _FR, 2 ** _j))
_b0, _b1 = "(%s %% 65536)" % _BF, "(%s / 65536)" % _BF
_w0, _w1, _w2 = "(%s %% 256)" % _VSZ, "((%s / 256) %% 256)" % _VSZ, "((%s / 65536) %% 4)" % _VSZ
_fl, _fh = "(%s %% 65536)" % _FEE, "((%s / 65536) %% 65536)" % _FEE
_g0, _g1 = 7527 % 256, 7527 // 256
_dd = ["(%s * %s - %s * %d - %s)" % (_b0, _w0, _fl, _g0, _FR),
       "(%s * %s - %s * %d)" % (_b0, _w1, _fl, _g1),
       "(%s * %s + %s * %s - %s * %d)" % (_b0, _w2, _b1, _w0, _fh, _g0),
       "(%s * %s - %s * %d)" % (_b1, _w1, _fh, _g1),
       "(%s * %s)" % (_b1, _w2)]
for _k in range(4):
    _S = " + ".join("%s * %d" % (_dd[_i], 256 ** _i) for _i in range(_k + 1))
    _car = "(((%s) / %d) + 131072)" % (_S, 256 ** (_k + 1))
    for _j in range(18):
        EXT_DEFS[4886 + 18 * _k + _j] = (_FD, "fun r => %s * ((%s / %d) %% 2)" % (_G, _car, 2 ** _j))
EXT_DEFS[1759] = ([], "fun r => (pp r 3) * (free (r+1) 4374) * (free (r+1) 0)")
EXT_DEFS[1760] = ([], "fun r => (pp r 3) * (free (r+1) 4374) * (free (r+1) 1)")
_Q = "((c538 free pp pub r - c540 free pp pub r - c4377 free pp pub r * c1759 free pp pub r - free r 4380 * 13392 - c2658 free pp pub r - c5864 free pp pub r) / 65536)"
_FQ = [538, 540, 1759, 2658, 4377, 5864]
for _j in range(16):
    EXT_DEFS[544 + _j] = (_FQ, "fun r => %s * (((%s + 64) / %d) %% 2)" % (_G, _Q, 2 ** _j))
EXT_DEFS[5943] = ([2658, 5864], "fun r => %s * ((c2658 free pp pub r + c5864 free pp pub r) %% 65536)" % _G)
EXT_DEFS[5944] = ([2658, 2659, 5864, 5865], "fun r => %s * (c2659 free pp pub r + c5865 free pp pub r + (c2658 free pp pub r + c5864 free pp pub r) / 65536)" % _G)
_FC = [2658, 2659, 3960, 3961, 5943, 5944, 4058]
_DL = "((c3960 free pp pub r - c5943 free pp pub r) % 65536)"
_T2 = "(c3961 free pp pub r - c5944 free pp pub r - c4058 free pp pub r)"
_DH = "((%s) %% 65536)" % _T2
EXT_DEFS[4058] = ([3960, 5943], "fun r => if c3960 free pp pub r < c5943 free pp pub r then free r 2963 else 0")
for _j in range(16):
    EXT_DEFS[3962 + _j] = (_FC, "fun r => %s * ((c3960 free pp pub r / %d) %% 2)" % (_G, 2 ** _j))
    EXT_DEFS[3978 + _j] = (_FC, "fun r => %s * ((c3961 free pp pub r / %d) %% 2)" % (_G, 2 ** _j))
    EXT_DEFS[3994 + _j] = (_FC, "fun r => %s * ((c2658 free pp pub r / %d) %% 2)" % (_G, 2 ** _j))
    EXT_DEFS[4010 + _j] = (_FC, "fun r => %s * ((c2659 free pp pub r / %d) %% 2)" % (_G, 2 ** _j))
    EXT_DEFS[4026 + _j] = (_FC, "fun r => %s * ((%s / %d) %% 2)" % (_G, _DL, 2 ** _j))
    EXT_DEFS[4042 + _j] = (_FC, "fun r => %s * ((%s / %d) %% 2)" % (_G, _DH, 2 ** _j))
EXT_DEFS[4059] = (_FC, "fun r => if %s < 0 then free r 2963 else 0" % _T2)
EXT_DEFS[5945] = ([2658, 5864], "fun r => (c2658 free pp pub r + c5864 free pp pub r) / 65536")
_FLSEL = "(c2968 free pp pub r + c2967 free pp pub r * free r 4378 + pp r 0 * free r 4375)"
_FLSEL = "(if %s = 0 then (0 : Int) else 1)" % _FLSEL
_FLDEP = [2968, 2967]
EXT_DEFS[2951] = (_FLDEP, "fun r => if free r 0 < 21000 then %s else 0" % _FLSEL)
EXT_DEFS[2952] = (_FLDEP + [2951], "fun r => if free r 1 - c2951 free pp pub r < 0 then %s else 0" % _FLSEL)
for _j in range(16):
    EXT_DEFS[2919 + _j] = (_FLDEP + [2951], "fun r => %s * (((free r 0 - 21000 + 65536 * c2951 free pp pub r) / %d) %% 2)" % (_FLSEL, 2 ** _j))
    EXT_DEFS[2935 + _j] = (_FLDEP + [2951, 2952], "fun r => %s * (((free r 1 - c2951 free pp pub r + 65536 * c2952 free pp pub r) / %d) %% 2)" % (_FLSEL, 2 ** _j))
_CK = "((c531 free pp pub r - pub 24 - (c5941 free pp pub r + (free r 2963) * c5864 free pp pub r) - (c6060 free pp pub r + c6058 free pp pub r)) / 65536 + 2048)"
for _j in range(12):
    EXT_DEFS[5978 + _j] = ([531, 5941, 5864, 6060, 6058], "fun r => (pp r 8) * ((%s / %d) %% 2)" % (_CK, 2 ** _j))
import re as _re
_H = "(pp r 8)"
_PB, _PL, _LD = "(pub 160 + 65536 * pub 161)", "pub 162", "pub 163"
_C = lambda n: "c%d free pp pub r" % n
def _rec(c0, n):
    return "(" + " + ".join("%s * %d" % (_C(c0 + j), 2 ** j) for j in range(n)) + ")"
def _byt(c0, i, w=8):
    return "(" + " + ".join("%s * %d" % (_C(c0 + 8 * i + j), 2 ** j) for j in range(w)) + ")"
def _ext(col, body):
    EXT_DEFS[col] = (sorted({int(x) for x in _re.findall(r"\bc(\d+) free pp pub r", body)}), "fun r => " + body)
_release_start = "pp r 0 = 1 ∧ free r 4375 = 1"
_release_rem = f"((2 * {_BPS} * ({_C(6056)} + 65536 * {_C(6057)})) % 10000)"
_release_carry = f"(10000 * {_C(6059)} - 2 * {_BPS} * {_C(6057)} + 16384)"
for _base, _width, _value in [(6159, 14, _release_rem), (6173, 14, f"(9999 - {_release_rem})"),
                               (6187, 15, _release_carry)]:
    for _i in range(_width):
        _ext(_base + _i, f"if {_release_start} then ({_value} / {2**_i}) % 2 else 0")

def _bits(c0, n, val):
    for _j in range(n):
        _ext(c0 + _j, "%s * ((%s / %d) %% 2)" % (_H, val, 2 ** _j))
_TP, _TL = 16744448, 256
_KSEL = _TP // _TL
_S, _GE, _EQ, _GT, _DZ, _FL, _CP, _U = (_C(n) for n in (5381, 5382, 5383, 5384, 5385, 5386, 5387, 5164))
_tau = "(%s * %d + (1 - %s) * %d)" % (_S, _TP, _S, _TL)
_den = "(%s * %d + (1 - %s) * %d)" % (_S, _TP * 8, _S, _TL * 8)
_adiff = "((2 * %s - 1) * (%s - %s))" % (_GE, _U, _tau)
_ext(5381, "if %s >= %d * %s then %s else 0" % (_PL, _KSEL, _LD, _H))
_ext(5164, "%s * (%s * %s + (1 - %s) * %s)" % (_H, _S, _PL, _S, _LD))
_ext(5382, "if %s >= %s then %s else 0" % (_U, _tau, _H))
_ext(5383, "if %s = %s then %s else 0" % (_U, _tau, _H))
_ext(5384, "%s * (1 - %s)" % (_GE, _EQ))
_bits(5060, 32, _PB)
_bits(5135, 29, "((2 * %s - 1) * (%s - %d * %s) - (1 - %s))" % (_S, _PL, _KSEL, _LD, _S))
_a = "(%s - (1 - %s))" % (_adiff, _EQ)
_bits(5165, 29, _a)
_n = "(%s * %s)" % (_PB, _adiff)
_dl = "(%s / %s)" % (_n, _den)
_bits(5194, 32, _dl)
_rm = "(%s - %s * %s)" % (_n, _dl, _den)
_bits(5226, 27, _rm)
_bits(5253, 27, "(%s - 1 - %s)" % (_den, _rm))
_by = lambda x, i: "((%s / %d) %% 256)" % (x, 256 ** i)
_dB = lambda i: _by(_dl, i)
_bbB = lambda i: _by(_PB, i)
_aB = lambda i: _by(_a, i)
_rB = lambda i: _by(_rm, i)
_denB = lambda j: "(%s * %d + (1 - %s) * %d)" % (_S, ((_TP * 8) >> (8 * j)) & 255, _S, ((_TL * 8) >> (8 * j)) & 255)
def _limb(k):
    t = ["%s * %s - %s * %s" % (_dB(i), _denB(k - i), _bbB(i), _aB(k - i)) for i in range(4) if 0 <= k - i < 4]
    if k < 4:
        t.append("%s - %s * (1 - %s)" % (_rB(k), _bbB(k), _EQ))
    return "(" + " + ".join(t) + ")"
for _m in range(3):
    _t = " + ".join("%s * %d" % (_limb(k), 256 ** k) for k in range(2 * _m + 2))
    _bits(5280 + 13 * _m, 13, "((%s) / %d + 4096)" % (_t, 65536 ** (_m + 1)))
_ext(5385, "if %s = 0 then %s else 0" % (_dl, _H))
_bits(5319, 10, "((1 - %s) * (%s - 1))" % (_DZ, " + ".join(_dB(i) for i in range(4))))
_raw = "(%s + (2 * %s - 1) * %s + %s * %s - (1 - %s) * %s)" % (_PB, _GT, _dl, _GT, _DZ, _GE, _DZ)
_bits(5329, 32, "(%s %% 4294967296)" % _raw)
_ext(5387, "if %s >= 4294967296 then %s else 0" % (_raw, _H))
_ext(5386, "if %s < 2 then %s else 0" % (_raw, _H))
_rbB = lambda k: _by(_raw, k)
_bump = "(%s * %s - (1 - %s) * %s)" % (_GT, _DZ, _GE, _DZ)
for _k in range(3):
    _t = " + ".join("(%s - %s - (2 * %s - 1) * %s%s) * %d" % (_rbB(i), _bbB(i), _GT, _dB(i), (" - " + _bump) if i == 0 else "", 256 ** i) for i in range(_k + 1))
    _bits(5361 + 3 * _k, 3, "((%s) / %d + 4)" % (_t, 256 ** (_k + 1)))
_bits(5370, 11, "((1 - %s) * (%s + 2 * (%s + %s + %s + %s) - 2))" % (_FL, _rbB(0), _rbB(1), _rbB(2), _rbB(3), _CP))
import json as _json
_CONSTS = _json.loads(open(os.path.join(ROOT, 'conformance', 'consensus_constants.json')).read())
_MIN_LOCK = next(v['min_lock_amount_units'] for v in _CONSTS.values()
                 if isinstance(v, dict) and 'min_lock_amount_units' in v)
_G2 = "((free r 4374) * (pp r 0))"
_ext(6051, "if free r 0 < %d then %s else 0" % (_MIN_LOCK, _G2))
_ext(6052, "if free r 1 - c6051 free pp pub r < 0 then %s else 0" % _G2)
_bits_g = lambda c0, val: [_ext(c0 + _j, "%s * ((%s / %d) %% 2)" % (_G2, val, 2 ** _j)) for _j in range(16)]
_bits_g(6019, "(free r 0 - %d + 65536 * c6051 free pp pub r)" % _MIN_LOCK)
_bits_g(6035, "(free r 1 - c6051 free pp pub r + 65536 * c6052 free pp pub r)")
EXT_DEFS[5420] = (list(range(3714, 3721)),
                  "fun r => if (" + " + ".join("c%d free pp pub r" % _c for _c in range(3714, 3721)) + ") = 7 then 1 else 0")

PP_GE = {2: 2}

PP_RANGE256 = {59: (133, 147), 61: (132, 132), 44: (0, 0), 45: (1, 131), 46: (132, 132)}


EXPAND_GUARD = {"(l 4824)": ["(lp 1)", "(l 4608)"]}
MIX_DISJ = {(6, 4608)}


def _expand(fs):
    out = []
    for f in fs:
        out += EXPAND_GUARD.get(f.strip(), [f])
    return out


def _mcols(fs):
    out = []
    for f in fs:
        m = re.fullmatch(r"\(*\s*l\s+(\d+)\s*\)*", f.strip())
        if m:
            out.append(int(m.group(1)))
    return out


def _bare_pp(fs):
    """Return the preprocessed columns that a factor list asserts positively as a bare `(lp N)`."""
    out = []
    for f in fs:
        m = re.fullmatch(r"\(*\s*lp\s+(\d+)\s*\)*", f.strip())
        if m:
            out.append(int(m.group(1)))
    return out


def _guard_disj(fa, fb):
    """Decide whether two load guards are never both set, by layout alone or by `MIX_DISJ`."""
    a, b = _expand(fa), _expand(fb)
    return (any(_pp_disjoint(u, v) for u in _bare_pp(a) for v in _bare_pp(b))
            or any((u, d) in MIX_DISJ for u in _bare_pp(a) for d in _mcols(b))
            or any((v, d) in MIX_DISJ for v in _bare_pp(b) for d in _mcols(a)))


def _pp_disjoint(kx, ky):
    """Decide whether the layout can tell two selectors apart on the segment-row residue."""
    if kx in PP_RANGE256 and ky in PP_RANGE256:
        (a0, a1), (b0, b1) = PP_RANGE256[kx], PP_RANGE256[ky]
        return a1 < b0 or b1 < a0
    if kx in PP_RESIDUE and ky in PP_RESIDUE:
        return PP_RESIDUE[kx] != PP_RESIDUE[ky]
    if kx in PP_GE and ky in PP_RESIDUE:
        return PP_RESIDUE[ky] < PP_GE[kx]
    if ky in PP_GE and kx in PP_RESIDUE:
        return PP_RESIDUE[kx] < PP_GE[ky]
    return False


def strip(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')'):
        d = 0
        for i, ch in enumerate(s):
            if ch == '(': d += 1
            elif ch == ')':
                d -= 1
                if d == 0 and i != len(s) - 1: return s
        s = s[1:-1].strip()
    return s


def split_top(s):
    d = 0
    for i, ch in enumerate(s):
        if ch == '(': d += 1
        elif ch == ')': d -= 1
        elif d == 0 and ch in '+-*' and i > 0 and s[i - 1] == ' ' and i + 1 < len(s) and s[i + 1] == ' ':
            return s[:i].strip(), ch, s[i + 1:].strip()
    return None


def factors(expr):
    """Split a gate body into its product factors, keeping each raw so parentheses survive."""
    p = split_top(strip(expr))
    if p and p[1] == '*':
        return factors(p[0]) + factors(p[2])
    return [expr.strip()]


def solve_factor(f):
    """Solve a gate factor `cell - rest` (or `(cell - y) - b`) for the cell it determines."""
    p = split_top(strip(f))
    if not p or p[1] != '-': return None
    a, _, b = p

    def unit(x):
        mm = re.fullmatch(r"\(1\) \* (\(.*\))", strip(x))
        return mm.group(1) if mm else x.strip()
    m = CELL.match(unit(a))
    if m: return (m.group(1), int(m.group(2)), b.strip())
    def _terms(e):
        q = split_top(strip(e))
        if q and q[1] in ('+', '-'):
            return _terms(q[0]) + [(q[1], q[2].strip())]
        return [('+', e.strip())]
    tl = _terms(f)
    if len(tl) >= 3:
        for ix, (sg, tm) in enumerate(tl):
            pq = split_top(strip(tm))
            if sg == '+' and pq and pq[1] == '*':
                for cell, g in ((pq[0], pq[2]), (pq[2], pq[0])):
                    mc = CELL.match(unit(cell))
                    mg = re.fullmatch(r'\(lp (\d+)\)', strip(g)) or re.fullmatch(r'lp (\d+)', strip(g))
                    if mc and mc.group(1) in ('l', 'n') and mg:
                        others = [(sg2, t2) for jx, (sg2, t2) in enumerate(tl) if jx != ix]
                        rhs = ' '.join(('- ' if sg2 == '+' else '+ ') + '(' + t2 + ')' for sg2, t2 in others)
                        rhs = '(0) ' + rhs
                        return (mc.group(1), int(mc.group(2)), rhs, '(lp %s)' % mg.group(1))
    pa = split_top(strip(a))
    if pa and pa[1] == '*':
        for cell, g in ((pa[0], pa[2]), (pa[2], pa[0])):
            mc = CELL.match(unit(cell))
            mg = re.fullmatch(r'\(lp (\d+)\)', strip(g)) or re.fullmatch(r'lp (\d+)', strip(g))
            if mc and mc.group(1) in ('l', 'n') and mg:
                return (mc.group(1), int(mc.group(2)), b.strip(), '(lp %s)' % mg.group(1))
    if pa and pa[1] == '-':
        m2 = CELL.match(unit(pa[0]))
        if m2: return (m2.group(1), int(m2.group(2)), f'({pa[2].strip()}) + ({b.strip()})')
    return None


def paren(e):
    e = e.strip()
    return '(' + e + ')' if re.fullmatch(r'(l|n|lp|np|pub_) (\d+)', e) else e



MAIN_DISJ = set()
for _i, _a in enumerate([2954, 2955, 4374, 4376, 2969]):
    for _b in [2954, 2955, 4374, 4376, 2969][_i + 1:]:
        MAIN_DISJ.add(frozenset((_a, _b)))
for _a in [2954, 4374, 4376, 2969]:
    MAIN_DISJ.add(frozenset((_a, 4375)))


def _main_ref(e, strip, paren, REF):
    """Return K if `e` is a bare main-trace cell reference, else None."""
    m = REF.fullmatch(paren(strip(e)))
    if not m or m.group(1) not in ('l', 'n'):
        return None
    return int(m.group(2))

EXTRA = set()


def _one_sided_sel(col, acc, guard, rhs):
    cands = [f for f in guard if re.fullmatch(r'\(lp \d+\)', f.strip())]
    if len(cands) == 1:
        return cands[0]
    raise SystemExit(f'c{col}: EXTRA gate has {len(cands)} `lp` guard factor(s) {cands} — the one-sided '
                     f'selector is ambiguous, so the faithful gate cannot be reconstructed')


def selftest_one_sided():
    sel, limb, bits = 0, 7, 1
    assert sel * limb - bits == -1, 'the extracted gate must REJECT a nonzero bit sum off-gate'
    assert sel * (limb - bits) == 0, 'the factored form is what accepted it'
    sel, limb, bits = 0, 7, 0
    assert sel * limb - bits == 0, 'a carried limb with zero bits must stay valid off-gate'
    return True


assert selftest_one_sided()


def classify(body):
    fs = factors(body)
    hits = [(i, s) for i, f in enumerate(fs) if (s := solve_factor(f))]
    if len(hits) != 1: return None
    i, (acc, col, rhs, *xg) = hits[0]
    guard = tuple(sorted([f for j, f in enumerate(fs) if j != i] + xg))
    if xg: EXTRA.add((col, acc, guard, rhs))
    for f in guard:
        if any(m.group(1) == acc and int(m.group(2)) == col for m in REF.finditer(paren(f))):
            return ('BIT', acc, col, guard, rhs)
    return ('DEF', acc, col, guard, rhs)


def block_modules():
    rows = [l.split('\t') for l in open(SPACES, encoding='utf-8') if not l.startswith('#') and l.strip()]
    return [r[0][:-5] if r[0].endswith('.lean') else r[0] for r in rows if len(r) > 1 and r[1] in ('BlockAir', 'BlockWotsAir')]


def read_bodies():
    out = []
    for m in block_modules():
        p = os.path.join(SPECIE, m + '.lean')
        if not os.path.exists(p):
            import glob as _glob
            hits = _glob.glob(os.path.join(SPECIE, '**', m + '.lean'), recursive=True)
            if not hits: continue
            p = hits[0]
        txt = open(p, encoding='utf-8').read()
        for mm in DEFRE.finditer(txt):
            out.append((m, mm.group(1), mm.group(2).strip()))
    if not out:
        sys.exit('no extracted gate bodies found — the block-space modules are missing or renamed, and an '
                 'empty read would emit an empty builder while reporting success')
    return out


def comp_of(f):
    s = strip(f); p = split_top(s)
    if p and p[1] == '-' and p[0].strip() == '(1)': return p[2].strip()
    return f'((1) - {f})'


def complementary(g1, g2):
    s1, s2 = set(g1), set(g2); d1, d2 = s1 - s2, s2 - s1
    if len(d1) != 1 or len(d2) != 1 or s1 & s2 != s1 - d1: return None
    f1, f2 = d1.pop(), d2.pop()
    if comp_of(f1) == f2: return (f2, f1)
    if comp_of(f2) == f1: return (f1, f2)
    return None


def build():
    bodies = read_bodies()
    defs, bits = collections.defaultdict(set), collections.defaultdict(set)
    origin = {}
    for mod, gate, body in bodies:
        c = classify(body)
        if not c: continue
        kind, acc, col, guard, rhs = c
        (defs if kind == 'DEF' else bits)[(col, acc, guard)].add(rhs)
        origin.setdefault((col, acc, guard, rhs), body)
    bitcols = {k[0] for k in bits}
    percol = collections.defaultdict(list)
    for (col, acc, g), rhss in defs.items():
        if len(rhss) == 1: percol[col].append((acc, g, next(iter(rhss))))

    def _is_hold(col, acc, rhs):
        t = strip(rhs)
        m = CELL.match(t if t.startswith('(') else '(' + t + ')')
        return acc == 'n' and bool(m) and m.group(1) == 'l' and int(m.group(2)) == col

    def _shift_next(f):
        return re.sub(r'\((l|lp) (\d+)\)',
                      lambda m: f'({"n" if m.group(1) == "l" else "np"} {m.group(2)})', f)

    def _latch(col, lst):
        loads = [x for x in lst if x[0] == 'l' and not _is_hold(col, x[0], x[2])]
        holds = [x for x in lst if _is_hold(col, x[0], x[2])]
        if len(loads) != 1 or not holds: return None
        lacc, lg, lrhs = loads[0]
        kg = [f for f in lg if not SEL.search(f)]
        if not kg: return None
        knext = ' * '.join('(' + _shift_next(f) + ')' for f in kg)

        def _norm(t):
            return re.sub(r'[()\s]', '', t)

        for h in holds:
            hg = [f for f in h[1] if not SEL.search(f)]
            if len(hg) != 1: continue
            inner = strip(hg[0])
            pp2 = split_top(inner)
            if pp2 and pp2[1] == '-' and pp2[0].strip() == '(1)':
                if _norm(pp2[2]) == _norm(knext):
                    return (kg, lrhs, h)
                mm = re.fullmatch(r'\(lp (\d+)\)', pp2[2].strip())
                if mm and int(mm.group(1)) in LAYOUT_HOLD:
                    ppf = [int(re.search(r'\d+', f).group()) for f in kg if re.fullmatch(r'\(lp \d+\)', f.strip())]
                    if ppf == [LAYOUT_HOLD[int(mm.group(1))]]:
                        return (kg, lrhs, h, 'layout')
        return None

    chosen, residual, skip = {}, [], collections.Counter()
    for _col in sorted(WITNESS_OWNED):
        for _x in percol.pop(_col, []):
            residual.append((_col,) + _x)
    _pb = perm_bases()
    for _col in sorted(list(percol)):
        if any(b <= _col < b + 215 and PERM_OUT <= _col - b < PERM_OUT + 12 for b in _pb.values()):
            for _x in percol.pop(_col):
                residual.append((_col,) + _x)
    merged_parts = {}
    ptsum_parts = {}
    recsum_parts = {}
    used = collections.defaultdict(list)
    heldfree = set()
    for col, lst in list(percol.items()):
        if lst and all(_is_hold(col, acc, rhs) for acc, _, rhs in lst):
            heldfree.add(col)
            residual += [(col,) + x for x in lst]
            del percol[col]
    if not heldfree:
        sys.exit('no hold-only column found — the detector has stopped matching the shape it was written '
                 'for, and every such column would silently be defined as zero again')
    for col, lst in percol.items():
        lat = _latch(col, lst)
        if lat is not None:
            kg, lrhs, hold = lat[0], lat[1], lat[2]
            layout_hold = len(lat) > 3
            loadeq = next(x for x in lst if x[0] == 'l' and x[2] == lrhs)
            chosen[col] = ('latch', kg, lrhs, None)
            used[col] = [(loadeq[0], loadeq[1], loadeq[2])] + ([] if layout_hold else [('n', hold[1], hold[2])])
            residual += [(col,) + x for x in lst if x is not loadeq and (layout_hold or x is not hold)]
            continue
        recs = [x for x in lst if x[0] == 'n']
        load_fallback = False
        if recs and all(_is_hold(col, x[0], x[2]) for x in recs):
            lloads = [x for x in lst if x[0] == 'l' and not _is_hold(col, x[0], x[2])]
            if lloads:
                recs, load_fallback = [], True
        pool = recs if recs else [x for x in lst if x[0] == 'l']
        pair = None
        for i in range(len(pool)):
            for j in range(i + 1, len(pool)):
                cp = complementary(pool[i][1], pool[j][1])
                if cp: pair = (i, j, cp); break
            if pair: break
        if pair:
            i, j, (pos, neg) = pair
            pi, pj = (pool[i], pool[j]) if pos in pool[i][1] else (pool[j], pool[i])
            rest = [f for f in pi[1] if f != pos and not SEL.search(f)]
            if pi[0] == 'n' and not rest:
                chosen[col] = ('merged', pos, pi[2], pj[2])
                used[col] = [('n', pi[1], pi[2]), ('n', pj[1], pj[2])]
                residual += [(col,) + x for x in lst if x is not pi and x is not pj]
                continue
            skip['merged pair carrying a further guard'] += 1; continue
        if not pool: continue
        if not load_fallback:
            nl = [x for x in pool if x[0] == 'n' and not _is_hold(col, x[0], x[2])
                  and set(f for f in x[1] if SEL.search(f)) <= {'TRANS'}]
            allnh = [x for x in pool if not _is_hold(col, x[0], x[2])]
            if 2 <= len(nl) <= 3 and len(nl) == len(allnh) and len({x[2] for x in nl}) > 1:
                nl = sorted(nl, key=lambda x: (((col, x[0], tuple(sorted(x[1])), x[2]) in EXTRA), len(x[1])))
                rests = [[f for f in x[1] if not SEL.search(f)] for x in nl]
                bare = [_bare_pp(r) for r in rests]
                if (all(rests) and len({tuple(r) for r in rests}) == len(rests) and all(bare)
                        and all(any(_pp_disjoint(u, v) for u in bare[m] for v in bare[n_])
                                for m in range(len(bare)) for n_ in range(m + 1, len(bare)))):
                    chosen[col] = ('recsum', [f for r in rests for f in r] + [x[2] for x in nl], None, None)
                    recsum_parts[col] = (rests, [x[2] for x in nl])
                    used[col] = [('n', x[1], x[2]) for x in nl if (col, x[0], tuple(sorted(x[1])), x[2]) not in EXTRA]
                    residual += [(col,) + x for x in lst if x not in nl]
                    continue
        if not load_fallback:
            bysame = {}
            for x in pool:
                if x[0] == 'n' and not _is_hold(col, x[0], x[2]):
                    if set(f for f in x[1] if SEL.search(f)) <= {'TRANS'}:
                        bysame.setdefault(x[2], []).append(x)
            hit = False
            for grp in bysame.values():
                if len(grp) < 2: continue
                rests = [[f for f in x[1] if not SEL.search(f)] for x in grp]
                if not all(rests) or len({tuple(r) for r in rests}) != len(rests): continue
                bare = [_bare_pp(r) for r in rests]
                if any(not b for b in bare): continue
                if not all(any(_pp_disjoint(u, v) for u in bare[m] for v in bare[n])
                           for m in range(len(bare)) for n in range(m + 1, len(bare))): continue
                summed = ' + '.join('(' + ' * '.join('(' + f + ')' for f in r) + ')' for r in rests)
                chosen[col] = ('rec', [summed], grp[0][2], None)
                merged_parts[col] = rests
                used[col] = [('n', x[1], x[2]) for x in grp]
                residual += [(col,) + x for x in lst if x not in grp]
                hit = True
                break
            if hit:
                continue
        ppool = [x for x in pool if x[0] == 'l' and not _is_hold(col, x[0], x[2])
                 and not any(SEL.search(f) for f in x[1])
                 and _bare_pp(_expand([f for f in x[1] if not SEL.search(f)]))]
        if not recs and not load_fallback and 2 <= len(ppool) <= 3:
            rs = [[f for f in x[1] if not SEL.search(f)] for x in ppool]
            if (len({x[2] for x in ppool}) == len(ppool)
                    and all(_guard_disj(rs[i], rs[j])
                            for i in range(len(ppool)) for j in range(i + 1, len(ppool)))):
                gs = [' * '.join('(' + f + ')' for f in r) for r in rs]
                vals = [x[2] for x in ppool]
                chosen[col] = ('ptsum', gs + vals[2:], vals[0], vals[1])
                ptsum_parts[col] = (rs, vals)
                used[col] = [(x[0], x[1], x[2]) for x in ppool]
                residual += [(col,) + x for x in lst if x not in ppool]
                continue
        pool = sorted(pool, key=lambda x: (_is_hold(col, x[0], x[2]),
                                           0 if any('(np ' in f for f in x[1]) else 1, len(x[1])))
        acc, g, rhs = pool[0]
        residual += [(col,) + x for x in lst if x is not pool[0]]
        rest = [f for f in g if not SEL.search(f)]
        hard = [f for f in g if SEL.search(f)]
        if acc == 'n' and set(hard) <= {'TRANS'}:
            chosen[col] = ('rec', rest, rhs, None); used[col] = [(acc, g, rhs)]
        elif acc == 'l' and not hard:
            chosen[col] = ('pt', rest, rhs, None); used[col] = [(acc, g, rhs)]
        elif acc == 'l' and load_fallback and set(hard) <= {'TRANS'}:
            chosen[col] = ('recl', rest, rhs, None); used[col] = [(acc, g, rhs)]
        else: skip[f'{acc}-definition under a row selector {sorted(hard)}'] += 1
    row0 = {}
    for _c, (_k, _p, _a, _b) in chosen.items():
        if _c == 4828: continue
        if _k in ('rec', 'merged', 'recsum'):
            for _x in percol.get(_c, []):
                if _x[0] == 'l' and tuple(_x[1]) == ('(lp 7)',) and not _is_hold(_c, _x[0], _x[2]):
                    row0[_c] = _x[2]
                    break
    globals()['ROW0_SEEDS'] = row0
    for _c, (_rd, _body) in EXT_DEFS.items():
        for _x in percol.pop(_c, []):
            residual.append((_c,) + _x)
        chosen[_c] = ('ext', [], ' '.join('(l %d)' % _q for _q in _rd), None)
        used[_c] = []
    recld = {}
    for _r in residual:
        _c = _r[0]
        if (_c in chosen and chosen[_c][0] == 'rec' and _c not in merged_parts and isinstance(chosen[_c][1], list)
                and chosen[_c][1] and _r[1] == 'l' and _c not in recld):
            _gl = set(_r[2]); _gn = set(chosen[_c][1])
            _nl = {f for f in _gl if not f.startswith('(lp')}; _nn = {f for f in _gn if not f.startswith('(lp')}
            if (_nl and _nl == _nn and re.fullmatch(r"\(l \d+\)", _r[3]) and _r[3] != f'(l {_c})'
                    and any(f.startswith('(lp') for f in _gl)):
                recld[_c] = (list(_r[2]), _r[3])
    globals()['RECLD'] = recld
    def _same_row_deps(col):
        kind, pos, a, b = chosen[col]
        parts = (list(pos) if isinstance(pos, list) else ([pos] if pos else [])) + \
                [x for x in (a, b) if x]
        want = 'l' if kind in ('pt', 'latch', 'ptsum') else 'n'
        out = set()
        for part in ([x for x in (list(recld[col][0]) + [recld[col][1]])] if col in recld else []):
            for m in REF.finditer(paren(part)):
                if m.group(1) == 'l' and int(m.group(2)) != col and int(m.group(2)) in chosen:
                    out.add(int(m.group(2)))
        for part in parts:
            for m in REF.finditer(paren(part)):
                if m.group(1) == want and int(m.group(2)) != col and int(m.group(2)) in chosen:
                    out.add(int(m.group(2)))
        return out

    broken = []
    while True:
        dep = {c: _same_row_deps(c) for c in chosen}
        colour, cyc = {}, None
        def _walk(v, stack):
            global_cyc = None
            colour[v] = 1
            for w in dep.get(v, ()):
                if colour.get(w) == 1:
                    return stack[stack.index(w):] if w in stack else [w]
                if not colour.get(w):
                    r = _walk(w, stack + [w])
                    if r: return r
            colour[v] = 2
            return None
        for v in sorted(chosen):
            if not colour.get(v):
                cyc = _walk(v, [v])
                if cyc: break
        if not cyc: break
        rank = {'pt': 0, 'ptsum': 0, 'rec': 1, 'merged': 2, 'latch': 3}
        victim = min(cyc, key=lambda c: (rank.get(chosen[c][0], 9), c))
        residual += [(victim,) + x for x in percol.get(victim, [])]
        del chosen[victim]
        used.pop(victim, None)
        broken.append((victim, tuple(sorted(cyc))))
    globals()['MERGED_PARTS'] = merged_parts
    for _i in range(12):
        _c = 5396 + _i
        if _c in chosen and chosen[_c][0] == 'pt' and _c not in ptsum_parts:
            _pos, _a = chosen[_c][1], chosen[_c][2]
            _v = '(l %d)' % (12 + _i)
            _rs = [list(_pos), ['(lp 0)', '(l 4374)'], ['(lp 0)', '(l 4376)'], ['(lp 1)', '(l 4374)']]
            _vals = [_a, _v, _v, _v]
            _gs = [' * '.join('(' + f + ')' for f in r) for r in _rs]
            chosen[_c] = ('ptsum', _gs + _vals[2:], _vals[0], _vals[1])
            ptsum_parts[_c] = (_rs, _vals)
            residual[:] = [x for x in residual if not (x[0] == _c and x[3] == _v and ('(lp 0)' in x[2] or '(lp 1)' in x[2]))]
    for _c in sorted(INO_HI_LANES):
        if _c in ptsum_parts:
            _rs, _vals = ptsum_parts[_c]
            ptsum_parts[_c] = (list(_rs) + [['(lp 0)'],
                                           ['(lp 1)', '((1) - (lp 6))', '((1) - (l 4608))', '((1) - (l 4376))']],
                               list(_vals) + ['free r %d' % _c, 'free r %d' % _c])
    globals()['PTSUM_PARTS'] = ptsum_parts
    globals()['RECSUM_PARTS'] = recsum_parts
    return percol, chosen, residual, skip, bitcols, origin, used, heldfree, broken


FIRST_ROW_PP = 7


# The seeds are correct only if the weld's guard fires exactly at row 0, a layout fact.
# This check enforces it.
def _assert_first_row_selector():
    f = os.path.join(SPECIE, 'Machines/EnvOf.lean')
    want = 'ppAll segs h n r %d = if r = 0 then 1 else 0' % FIRST_ROW_PP
    src = open(f).read()
    assert want in src, (
        'ci/lean/gen_col_builder.py seeds first-row public-input welds from `pub`, which is correct only '
        'while preprocessed column %d is the FIRST-ROW selector. Machines/EnvOf.lean no longer proves '
        '`%s`, so re-derive the rule before trusting the seeds.' % (FIRST_ROW_PP, want))


def first_row_pub_seeds(bodies):
    """Map each column to the public slot it is seeded from by a first-row gate."""
    _assert_first_row_selector()
    out = {}
    pat = re.compile(r'^\(\(lp %d\) \* \(\(l (\d+)\) - \(pub_ (\d+)\)\)\)$' % FIRST_ROW_PP)
    for _mod, _gate, body in bodies:
        m = pat.match(body.strip())
        if m:
            col, slot = int(m.group(1)), int(m.group(2))
            prev = out.get(col)
            assert prev is None or prev == slot, (
                'column %d is first-row welded to BOTH pub %d and pub %d; a seed cannot satisfy both'
                % (col, prev, slot))
            out[col] = slot
    return out


def column_symbols():
    """Map each column to its published symbol name."""
    out = {}
    if not os.path.exists(SYMBOLS): return out
    for line in open(SYMBOLS, encoding='utf-8'):
        if line.startswith('#') or not line.strip(): continue
        f = line.rstrip('\n').split('\t')
        if len(f) >= 2:
            try: out.setdefault(int(f[1]), f[0])
            except ValueError: pass
    for _c, _n in EXTRA_SYMBOLS.items(): out.setdefault(_c, _n)
    return out


def perm_bases(path=PERM_INPUTS):
    """Return every permutation base on the block trace, over both of its AIRs."""
    if not os.path.exists(path):
        sys.exit(f'{path} is missing — the census cannot tell a perm output from witness without it, '
                 f'and would report every one of them as the block\'s own data')
    out = {}
    for line in open(path, encoding='utf-8'):
        if line.startswith('#') or not line.strip(): continue
        f = line.split()
        if len(f) >= 2 and f[0] in PERM_AIRS:
            try: out[f'{f[0]}:{f[1]}'] = int(f[1])
            except ValueError: pass
    if not out:
        sys.exit(f'no perm bases found in {path} for {PERM_AIRS}')
    return out


def witness_columns(cb):
    defined = set(int(x) for x in re.findall(r"^def c(\d+) \(free pp", cb, re.M))
    read = set()
    for m in re.finditer(r"^def c\d+ \(free pp : Nat → Row\) \(pub : Row\)(.*?)(?=^def |^theorem |\Z)",
                         cb, re.M | re.S):
        for k in re.findall(r"free (?:\([^()]*\)|[^\s()]+) (\d+)", m.group(1)):
            read.add(int(k))
    read |= set(WITNESS_OWNED)
    free_read = sorted((read - defined) | set(INO_HI_LANES) | set(CPERM_LANES))

    outputs = {base + PERM_OUT + i for base in perm_bases().values() for i in range(12)}
    return set(free_read) - outputs


def emit(out_path=None):
    percol, chosen, residual, skip, bitcols, origin, used, heldfree, broken = build()
    _ = bitcols
    freebits = sorted({c for c in bitcols if c not in chosen})

    def tr_at(e, row, nextrow):
        def sub(m):
            k, num = m.group(1), int(m.group(2))
            if k == 'lp': return f'(pp {row} {num})'
            if k == 'np': return f'(pp {nextrow} {num})'
            if k == 'pub_': return f'(pub {num})'
            rr = row if k == 'l' else nextrow
            return f'(c{num} free pp pub {rr})' if num in chosen else f'(free {rr} {num})'
        return REF.sub(sub, paren(e))

    def tr(e):
        def sub(m):
            k, num = m.group(1), int(m.group(2))
            if k == 'lp': return '(pp r %d)' % num
            if k == 'np': return '(pp (r+1) %d)' % num
            if k == 'pub_': return '(pub %d)' % num
            row = 'r' if k == 'l' else '(r+1)'
            return '(c%d free pp pub %s)' % (num, row) if num in chosen else '(free %s %d)' % (row, num)
        return REF.sub(sub, paren(e))

    usedpp, usedfree, usedppx, usedwit = set(), set(), set(), set()

    def _mdisj(x, y, row):
        kx, ky = _main_ref(x, strip, paren, REF), _main_ref(y, strip, paren, REF)
        if kx is not None and ky is not None:
            if frozenset((kx, ky)) in MAIN_DISJ:
                return f'(E.mainDisj {row} {kx} {ky} (by simp [mainDisjPairs]))'
            return None
        if ky is None:
            return None
        q = split_top(strip(x))
        if not q or q[1] != '+':
            return None
        k1, k2 = _main_ref(q[0], strip, paren, REF), _main_ref(q[2], strip, paren, REF)
        if k1 is None or k2 is None:
            return None
        if frozenset((k1, ky)) not in MAIN_DISJ or frozenset((k2, ky)) not in MAIN_DISJ:
            return None
        h1 = f'(E.mainDisj {row} {k1} {ky} (by simp [mainDisjPairs]))'
        h2 = f'(E.mainDisj {row} {k2} {ky} (by simp [mainDisjPairs]))'
        return f'(disj_sum2 {h1} {h2})'

    def boolterm_at(f, row, nextrow):
        s2 = strip(f); p2 = split_top(s2)
        if p2 and p2[1] == '-' and p2[0].strip() == '(1)':
            inner = boolterm_at(p2[2].strip(), row, nextrow)
            return None if inner is None else f'(bool_comp {inner})'
        if p2 and p2[1] == '+':
            a2, b2 = boolterm_at(p2[0], row, nextrow), boolterm_at(p2[2], row, nextrow)
            if a2 is None or b2 is None: return None
            accs = {('n' if m.group(1) in ('n', 'np') else 'l')
                    for m in REF.finditer(paren(p2[0]) + ' ' + paren(p2[2]))}
            if len(accs) != 1: return None
            dj = _mdisj(p2[0], p2[2], nextrow if accs == {'n'} else row)
            return None if dj is None else f'(bool_add {a2} {b2} {dj})'
        if p2 and p2[1] == '*':
            a2, b2 = boolterm_at(p2[0], row, nextrow), boolterm_at(p2[2], row, nextrow)
            return None if a2 is None or b2 is None else f'(bool_mul {a2} {b2})'
        if s2 == '1': return 'bool_one'
        m = REF.fullmatch(paren(s2))
        if not m: return None
        k, num = m.group(1), int(m.group(2))
        rr = row if k in ('l', 'lp') else nextrow
        if k == 'lp' and num in PP01: usedpp.add(num); return f'(E.pp01 {rr} {num} (by simp [ppCols]))'
        if k == 'np' and num in PP01: usedpp.add(num); return f'(E.pp01 {rr} {num} (by simp [ppCols]))'
        if k in ('l', 'n'):
            if num in freebits: usedfree.add(num); return f'(E.free01 {rr} {num} (by simp [freeBitCols]))'
            if num in boolC: return f'(boolC{num} E {rr})'
        if k in ('lp', 'np') and num not in PP_NONBOOL:
            usedppx.add(num); return f'(E.ppExt01 {rr} {num} (by simp [ppExtCols]))'
        return None

    def boolterm(f):
        s = strip(f); p = split_top(s)
        if p and p[1] == '-' and p[0].strip() == '(1)':
            inner = boolterm(p[2].strip())
            return None if inner is None else f'(bool_comp {inner})'
        if p and p[1] == '+':
            a, b = boolterm(p[0]), boolterm(p[2])
            if a is None or b is None: return None
            dj = _mdisj(p[0], p[2], 'r')
            if dj is None:
                for kx in _bare_pp(re.findall(r"\(lp \d+\)", paren(strip(p[0])))):
                    for ky in _bare_pp(re.findall(r"\(lp \d+\)", paren(strip(p[2])))):
                        if not _pp_disjoint(kx, ky): continue
                        usedpair.add((kx, ky))
                        base = f'(E.ppDisj r {kx} {ky} (by simp [ppDisjPairs]))'
                        dj = base if REF.fullmatch(paren(strip(p[0]))) else f'(disj_mul_l {base})'
                        break
                    if dj: break
            return None if dj is None else f'(bool_add {a} {b} {dj})'
        if p and p[1] == '*':
            a, b = boolterm(p[0]), boolterm(p[2])
            return None if a is None or b is None else f'(bool_mul {a} {b})'
        if strip(f) == '1': return 'bool_one'
        m = REF.fullmatch(paren(strip(f)))
        if not m: return None
        k, num = m.group(1), int(m.group(2))
        if k == 'lp' and num in PP01: usedpp.add(num); return f'(E.pp01 r {num} (by simp [ppCols]))'
        if k == 'np' and num in PP01: usedpp.add(num); return f'(E.pp01 (r+1) {num} (by simp [ppCols]))'
        if k == 'l' and num in freebits: usedfree.add(num); return f'(E.free01 r {num} (by simp [freeBitCols]))'
        if k == 'n' and num in freebits: usedfree.add(num); return f'(E.free01 (r+1) {num} (by simp [freeBitCols]))'
        if k == 'l' and num in boolC: return f'(boolC{num} E r)'
        if k == 'n' and num in boolC: return f'(boolC{num} E (r+1))'
        if k == 'lp' and num not in PP_NONBOOL:
            usedppx.add(num); return f'(E.ppExt01 r {num} (by simp [ppExtCols]))'
        if k == 'np' and num not in PP_NONBOOL:
            usedppx.add(num); return f'(E.ppExt01 (r+1) {num} (by simp [ppExtCols]))'
        return None

    def gprod(fs): return ' * '.join('(' + tr(f) + ')' for f in fs)

    def disjpair(fs1, fs2):
        def _negrule(g1, g2):
            for fa in g1:
                for fb in g2:
                    for (fp, fn) in ((fa, fb), (fb, fa)):
                        mp = re.fullmatch(r"\(*\s*(lp|l)\s+(\d+)\s*\)*", fp.strip())
                        mn = re.fullmatch(r"\(*\s*\(?1\)?\s*-\s*\(\s*(lp|l)\s+(\d+)\s*\)\s*\)*", fn.strip())
                        if not (mp and mn and mp.groups() == mn.groups()):
                            continue
                        k, num = mp.group(1), int(mp.group(2))
                        bit = (f'(E.pp01 r {num} (by simp [ppCols]))' if k == 'lp' else
                               f'(E.free01 r {num} (by simp [freeBitCols]))' if num in freebits else None)
                        if bit is None:
                            continue
                        others = [f for f in list(g1) + list(g2) if f is not fp and f is not fn]
                        coeff = ' * '.join('(' + tr(f) + ')' for f in others) if others else '1'
                        (usedpp if k == 'lp' else usedfree).add(num)
                        return f'linear_combination (-({coeff})) * (ptsum_idem {bit})'
            return None

        _nr = _negrule(fs1, fs2)
        if _nr is not None:
            return f'(by {_nr})'
        for kx in _bare_pp(fs1):
            for ky in _bare_pp(fs2):
                if not _pp_disjoint(kx, ky):
                    continue
                usedpair.add((kx, ky))
                base = f'(E.ppDisj r {kx} {ky} (by simp [ppDisjPairs]))'
                others = ([f for f in fs1 if _bare_pp([f]) != [kx]]
                          + [f for f in fs2 if _bare_pp([f]) != [ky]])
                if others:
                    coeff = ' * '.join('(' + tr(f) + ')' for f in others)
                    return f'(by linear_combination ({coeff}) * {base})'
                return f'(by linear_combination {base})'
        e1, e2 = _expand(fs1), _expand(fs2)
        if e1 != list(fs1) or e2 != list(fs2):
            _unf0 = ', '.join(sorted({f'c{m.group(1)}' for f in list(fs1) + list(fs2) for m in [re.fullmatch(r"\(*\s*l\s+(\d+)\s*\)*", f.strip())] if m and f.strip() in EXPAND_GUARD}))
            _nr2 = _negrule(e1, e2)
            if _nr2 is not None:
                return f'(by simp only [{_unf0}]; {_nr2})'
            unf = ', '.join(sorted({f'c{m.group(1)}' for f in list(fs1) + list(fs2)
                                    for m in [re.fullmatch(r"\(*\s*l\s+(\d+)\s*\)*", f.strip())]
                                    if m and f.strip() in EXPAND_GUARD}))
            for kx in _bare_pp(e1):
                for ky in _bare_pp(e2):
                    if not _pp_disjoint(kx, ky):
                        continue
                    usedpair.add((kx, ky))
                    base = f'(E.ppDisj r {kx} {ky} (by simp [ppDisjPairs]))'
                    others = ([f for f in e1 if _bare_pp([f]) != [kx]] + [f for f in e2 if _bare_pp([f]) != [ky]])
                    coeff = ' * '.join('(' + tr(f) + ')' for f in others) if others else '1'
                    return f'(by simp only [{unf}]; linear_combination ({coeff}) * {base})'
            for (fa, fb, ea, eb) in ((fs1, fs2, e1, e2), (fs2, fs1, e2, e1)):
                for kx in _bare_pp(ea):
                    for d in _mcols(eb):
                        if (kx, d) in MIX_DISJ:
                            base = f'(E.mixDisj r {kx} {d} (by simp [mixDisjPairs]))'
                            others = ([f for f in ea if _bare_pp([f]) != [kx]]
                                      + [f for f in eb if _mcols([f]) != [d]])
                            coeff = ' * '.join('(' + tr(f) + ')' for f in others) if others else '1'
                            return f'(by simp only [{unf}]; linear_combination ({coeff}) * {base})'
        return None

    def gbool(fs):
        terms = [boolterm(f) for f in fs]
        if any(t is None for t in terms): return None
        out = terms[0]
        for t in terms[1:]: out = f'(bool_mul {out} {t})'
        return out

    ppcols = sorted({int(m.group(2)) for c, v in chosen.items()
                     for f in (v[1] if isinstance(v[1], list) else [v[1]] if v[1] else [])
                     for m in REF.finditer(paren(f)) if m.group(1) in ('lp', 'np')} & PP01)
    usedbits = sorted({int(m.group(2)) for c, v in chosen.items()
                       for f in (v[1] if isinstance(v[1], list) else [v[1]] if v[1] else [])
                       for m in REF.finditer(paren(f)) if m.group(1) in ('l', 'n')} & set(freebits))

    edges = {c: set() for c in chosen}
    for c, v in chosen.items():
        parts = (list(v[1]) if isinstance(v[1], list) else [v[1]] if v[1] else []) + [x for x in (v[2], v[3]) if x]
        if c in globals()['RECLD']:
            parts += list(globals()['RECLD'][c][0]) + [globals()['RECLD'][c][1]]
        for part in parts:
            for m in REF.finditer(paren(part)):
                if m.group(1) in ('l', 'n') and int(m.group(2)) != c and int(m.group(2)) in chosen:
                    edges[c].add(int(m.group(2)))
    order, seen = [], {}
    for root in sorted(chosen):
        if seen.get(root): continue
        st = [(root, False)]
        while st:
            x, done = st.pop()
            if done: order.append(x); seen[x] = 2; continue
            if seen.get(x): continue
            seen[x] = 1; st.append((x, True))
            for w in edges[x]:
                if not seen.get(w): st.append((w, False))

    L = [l.rstrip() for l in __doc__.strip().splitlines()]
    o = ['-- ' + x if x else '--' for x in L]
    o += ['--', '-- AUTO-GENERATED by ci/lean/gen_col_builder.py — DO NOT EDIT.',
          'import Specie.Machines.CanonicalLayout', 'import Mathlib.Tactic',
          'set_option linter.unusedVariables false',
          'set_option maxHeartbeats 1000000', '',
          'namespace Specie.Machines.ColBuilder', '', 'abbrev Row := Nat → Int', '',
          '/-- the preprocessed selectors a guard reads, all pinned to 0/1 by `Specie.Layout.Layout` -/',
          'def ppCols : List Nat := __PPCOLS__', '',
          '/-- the free witness columns a guard reads, each carrying a booleanity gate of its own -/',
          'def freeBitCols : List Nat := __FREEBITCOLS__', '',
          '/-- the preprocessed selectors a guard reads that `Layout` does not reach: the extended block above',
          '    its baked width. Each is 0/1 in the generator, and the discharge is an extension of `Layout`',
          '    covering them — until that exists this is a stated premise, not a derived fact. -/',
          'def ppExtCols : List Nat := __PPEXTCOLS__', '',
          '/-- selector pairs Layout pins to different residues -/',
          'def ppDisjPairs : List (Nat × Nat) := __PPDISJ__', '',
          '/-- main-column pairs the AIR makes mutually exclusive. DERIVED, not assumed: `OpStructure.ogc0`',
          '    partitions DEL+INS+SLOCKW+SREGW+MAT = ISACT and `OpSelectors.ogc11` gives SRELW*(1-INS) = 0,',
          '    so SRELW <= INS. With booleanity of all six, every pair below has a vanishing product. BOTH',
          '    gates are already carried by the premise bundle -- `ogc0` is premise-listed and `ogc11` is',
          '    `Specie.Machines.DerivedRanges.g_rel_ins`, a field of `DerivGates` -- so citing them widens nothing.',
          '',
          '    (SRELW, INS) is deliberately ABSENT: SRELW <= INS makes those two set together. -/',
          'def mainDisjPairs : List (Nat × Nat) := [(2954, 2955), (2955, 2954), (2954, 4374), (4374, 2954), (2954, 4376), (4376, 2954), (2954, 2969), (2969, 2954), (2955, 4374), (4374, 2955), (2955, 4376), (4376, 2955), (2955, 2969), (2969, 2955), (4374, 4376), (4376, 4374), (4374, 2969), (2969, 4374), (4376, 2969), (2969, 4376), (2954, 4375), (4375, 2954), (4374, 4375), (4375, 4374), (4375, 4376), (4376, 4375), (2969, 4375), (4375, 2969)]', '',
          '/-- (layout selector, witness bit) pairs the block\'s record keeps apart: `pp 6` is the first segment and',
          '    `SCB2` fires only on the second coinbase segment. Carried by `Env`, supplied from `PlaceRec`. -/',
          'def mixDisjPairs : List (Nat × Nat) := __MIXDISJ__', '',
          '/-- witness columns asserted 0/1 without a booleanity gate of their own. EMPTY, and the generator',
          '    refuses to add one: a column is a bit because the AIR gates it so, never because a proof wanted',
          '    it. Filling this from "every column the emitter could not otherwise discharge" swept in 12-wide',
          '    word blocks — a Poseidon2 output limb among them — and a false premise here would make `Env`',
          '    uninhabitable and every theorem below it vacuous. -/',
          'def witBitCols : List Nat := __WITBITCOLS__', '',
          '/-- What a guard needs, and nothing else. `pp01` is the layout\'s own 0/1-ness and `free01` the',
          '    booleanity gate the AIR already carries; the other two are the premises named above. -/',
          'structure Env (free pp : Nat → Row) : Prop where',
          '  pp01 : ∀ r k, k ∈ ppCols → pp r k = 0 ∨ pp r k = 1',
          '  free01 : ∀ r d, d ∈ freeBitCols → free r d = 0 ∨ free r d = 1',
          '  ppExt01 : ∀ r k, k ∈ ppExtCols → pp r k = 0 ∨ pp r k = 1',
          '  witBit01 : ∀ r d, d ∈ witBitCols → free r d = 0 ∨ free r d = 1',
          '  /-- two selectors Layout pins to different segment-row residues are never both set -/',
          '  ppDisj : ∀ r k₁ k₂, (k₁, k₂) ∈ ppDisjPairs → pp r k₁ * pp r k₂ = 0',
          '  /-- two op-class selectors the AIR makes exclusive are never both set -/',
          '  mainDisj : ∀ r k₁ k₂, (k₁, k₂) ∈ mainDisjPairs → free r k₁ * free r k₂ = 0',
          '  /-- a layout selector and a witness bit the record keeps apart -/',
          '  mixDisj : ∀ r k d, (k, d) ∈ mixDisjPairs → pp r k * free r d = 0', '',
          '/-- **THE PREMISES ARE CONSISTENT.** Every theorem below is conditional on `Env`, and an `Env` no',
          '    trace could satisfy would make all of them vacuously true while compiling unchanged. Witnessed',
          '    at the all-zero assignment, which settles consistency and nothing more. -/',
          'theorem env_satisfiable : ∃ free pp, Env free pp :=',
          '  ⟨fun _ _ => 0, fun _ _ => 0, ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ => Or.inl rfl,',
          '                                fun _ _ _ => Or.inl rfl, fun _ _ _ => Or.inl rfl,',
          '                                fun _ _ _ _ => by ring, fun _ _ _ _ => by ring,',
          '                                fun _ _ _ _ => by ring⟩⟩', '',
          '/-! ## The three identities every column rests on -/', '',
          'theorem bool_mul {a b : Int} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :',
          '    a * b = 0 ∨ a * b = 1 := by rcases ha with h|h <;> rcases hb with h2|h2 <;> simp [h, h2]', '',
          'theorem bool_comp {a : Int} (ha : a = 0 ∨ a = 1) : 1 - a = 0 ∨ 1 - a = 1 := by',
          '  rcases ha with h|h <;> simp [h]', '',
          '/-- two bits that are never both set sum to a bit -/',
          'theorem bool_add {a b : Int} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hab : a * b = 0) :',
          '    a + b = 0 ∨ a + b = 1 := by',
          '  rcases ha with h|h <;> rcases hb with h2|h2 <;> simp_all', '',
          '/-- a disjoint selector stays disjoint from anything that selector gates -/',
          'theorem disj_mul {a b c : Int} (h : a * b = 0) : a * (b * c) = 0 := by',
          '  have : a * (b * c) = (a * b) * c := by ring',
          '  rw [this, h]; ring', '',
          '/-- the same with the zero on the LEFT: a merged load guard is `(x * sel) * sel2` -/',
          'theorem disj_mul_l {a b c : Int} (h : b * c = 0) : (a * b) * c = 0 := by',
          '  have : (a * b) * c = a * (b * c) := by ring',
          '  rw [this, h]; ring', '',
          '/-- **ONE SUMMAND\'S SHARE OF A MERGED LOAD.** The merged definition constrains the cell',
          '    under `g1 + g2`; each original gate wants its own summand. If `g1 = 0` the goal is',
          '    trivial, and if `g1 = 1` then `g1 * g2 = 0` forces `g2 = 0` and the hypothesis IS the',
          '    goal. Needs `g1` to be 0/1 and the two guards disjoint -- both of which the generator',
          '    proves where it builds the merge. -/',
          'theorem merged_share {g1 g2 X : Int} (hb : g1 = 0 \u2228 g1 = 1) (hd : g1 * g2 = 0)',
          '    (h : (g1 + g2) * X = 0) : g1 * X = 0 := by',
          '  rcases hb with h1 | h1',
          '  \u00b7 rw [h1]; ring',
          '  \u00b7 rw [h1] at hd h \u22a2',
          '    rw [one_mul] at hd',
          '    rw [hd] at h',
          '    simpa using h', '',
          '/-- the same for the SECOND summand, where the hypothesis reads `g2 + g1`. -/',
          'theorem merged_share_r {g1 g2 X : Int} (hb : g1 = 0 \u2228 g1 = 1) (hd : g1 * g2 = 0)',
          '    (h : (g2 + g1) * X = 0) : g1 * X = 0 := by',
          '  have h2 : (g1 + g2) * X = 0 := by rw [add_comm]; exact h',
          '  exact merged_share hb hd h2', '',
          '/-- disjoint from each of two selectors, hence from what their sum gates -/',
          'theorem disj_sum {a b c x : Int} (h₁ : a * b = 0) (h₂ : a * c = 0) :',
          '    a * ((b + c) * x) = 0 := by linear_combination x * h₁ + x * h₂', '',
          'theorem disj_sum2 {a b c : Int} (h₁ : a * c = 0) (h₂ : b * c = 0) :',
          '    (a + b) * c = 0 := by linear_combination h₁ + h₂', '',
          'theorem disj_sum\' {a b c : Int} (h₁ : a * b = 0) (h₂ : a * c = 0) : a * (b + c) = 0 := by',
          '  linear_combination h₁ + h₂', '',
          'theorem bool_zero : (0:Int) = 0 ∨ (0:Int) = 1 := Or.inl rfl',
          'theorem bool_one : (1:Int) = 0 ∨ (1:Int) = 1 := Or.inr rfl', '',
          '/-- a guarded value and its off-guard default are both 0/1, so the cell is -/',
          'theorem bool_mux {G E P : Int} (hG : G = 0 ∨ G = 1) (hE : E = 0 ∨ E = 1)',
          '    (hP : P = 0 ∨ P = 1) : G * E + (1 - G) * P = 0 ∨ G * E + (1 - G) * P = 1 := by',
          '  rcases hG with h|h <;> rcases hE with h2|h2 <;> rcases hP with h3|h3 <;> simp [h, h2, h3]', '',
          '/-- a guarded pointwise cell satisfies its gate -/',
          'theorem pt_sat (G E : Int) (hG : G = 0 ∨ G = 1) : G * (G * E - E) = 0 := by',
          '  rcases hG with h|h <;> rw [h] <;> ring', '',
          '/-- a guarded recurrence satisfies its transition gate, holding off the guard -/',
          'theorem rec_sat (G E p : Int) (hG : G = 0 ∨ G = 1) :',
          '    G * ((G * E + (1 - G) * p) - E) = 0 := by rcases hG with h|h <;> rw [h] <;> ring', '',
          '/-- a latched cell satisfies its LOAD gate -/',
          'theorem latch_load_sat (K E P : Int) (hK : K = 0 ∨ K = 1) :',
          '    K * ((K * E + (1 - K) * P) - E) = 0 := by rcases hK with h|h <;> rw [h] <;> ring', '',
          '/-- and its HOLD gate, which is the same identity from the other side -/',
          'theorem latch_hold_sat (K E P : Int) (hK : K = 0 ∨ K = 1) :',
          '    (1 - K) * ((K * E + (1 - K) * P) - P) = 0 := by rcases hK with h|h <;> rw [h] <;> ring', '',
          '/-- a complementary pair: each branch satisfies its own gate -/',
          'theorem pair_sat (X a b : Int) (hX : X = 0 ∨ X = 1) :',
          '    X * ((X * a + (1 - X) * b) - a) = 0 := by rcases hX with h|h <;> rw [h] <;> ring', '',
          'theorem pair_sat\' (X a b : Int) (hX : X = 0 ∨ X = 1) :',
          '    (1 - X) * ((X * a + (1 - X) * b) - b) = 0 := by rcases hX with h|h <;> rw [h] <;> ring', '',
          'theorem ptsum_idem {G : Int} (h : G = 0 \u2228 G = 1) : G * (G - 1) = 0 := by',
          '  rcases h with h | h <;> rw [h] <;> ring', '',
          f'/-! ## The determined columns ({len(order)} of them) -/', '',
          '/-- Delay the selected value so the executable builder can skip an inactive branch. -/',
          '@[inline] private abbrev guardedMul (selector : Int) (value : Unit → Int) : Int :=',
          '  selector * value ()', '',
          '@[inline] private def evalGuardedMul (selector : Int) (value : Unit → Int) : Int :=',
          '  if selector = 0 then 0 else selector * value ()', '',
          '@[csimp] private theorem guardedMul_eq : guardedMul = evalGuardedMul := by',
          '  funext selector value',
          '  by_cases h : selector = 0 <;> simp [guardedMul, evalGuardedMul, h]', '',
          '/-- Expose the ordinary product to arithmetic tactics in column proofs. -/',
          'theorem guardedMul_apply (selector : Int) (value : Unit → Int) :',
          '    guardedMul selector value = selector * value () := rfl', '',
          '-- A zero selector can guard an entire chain of earlier trace rows.',
          'section',
          'local macro_rules | `($a:term * $b:term) => `(guardedMul $a (fun _ => $b))', '']

    sig = '(free pp : Nat → Row) (pub : Row)'
    _fr_seeds = first_row_pub_seeds(read_bodies())

    def seed0(c):
        k = _fr_seeds.get(c)
        if k is None and c in globals().get('ROW0_SEEDS', {}):
            return tr_at(globals()['ROW0_SEEDS'][c], '0', '1')
        return '0' if k is None else f'pub {k}'

    for c in order:
        kind, pos, a, b = chosen[c]
        if kind == 'ext':
            o.append(f'def c{c} {sig} : Nat → Int := ' + EXT_DEFS[c][1])
            continue
        if kind == 'latch':
            K1 = ' * '.join('(' + tr_at(f, '(r+1)', '(r+2)') + ')' for f in pos)
            E1 = tr_at(a, '(r+1)', '(r+2)')
            E0 = tr_at(a, '0', '1')
            carry = f'c{c} free pp pub r'
            if c in RELEASE_SEGMENT_LIMBS:
                assert list(pos) == ['(lp 0)'], (c, pos)
                carry = f'(1 - pp r 3) * ({carry})'
            o += [f'def c{c} {sig} : Nat → Int', f'  | 0 => {E0}',
                  f'  | r+1 => ({K1}) * ({E1}) + (1 - ({K1})) * ({carry})']
        elif kind == 'recl':
            K1 = ' * '.join('(' + tr_at(f, '(r+1)', '(r+2)') + ')' for f in pos) if pos else '1'
            E1 = tr_at(a, '(r+1)', '(r+2)')
            E0 = tr_at(a, '0', '1')
            o += [f'def c{c} {sig} : Nat → Int', f'  | 0 => {E0}',
                  f'  | r+1 => ({K1}) * ({E1}) + (1 - ({K1})) * (c{c} free pp pub r)']
        elif kind == 'ptsum':
            rs, vals = globals()['PTSUM_PARTS'][c]
            body = ' + '.join(f'({gprod(r)}) * ({tr(v)})' for r, v in zip(rs, vals))
            o.append(f'def c{c} {sig} : Nat \u2192 Int := fun r => {body}')
        elif kind == 'recsum':
            rs, vals = globals()['RECSUM_PARTS'][c]
            gs = ' + '.join(f'({gprod(r)})' for r in rs)
            body = ' + '.join(f'({gprod(r)}) * ({tr(v)})' for r, v in zip(rs, vals))
            o += [f'def c{c} {sig} : Nat → Int', f'  | 0 => {seed0(c)}',
                  f'  | r+1 => {body} + (1 - ({gs})) * (c{c} free pp pub r)']
        elif kind == 'pt':
            body = tr(a) if not pos else f'({gprod(pos)}) * ({tr(a)})'
            o.append(f'def c{c} {sig} : Nat → Int := fun r => {body}')
        elif kind == 'rec':
            _hm = HOLD_MUL.get(c)
            _hold = f'(c{c} free pp pub r)' if _hm is None else f'(({_hm}) * (c{c} free pp pub r))'
            rhs = tr(a) if not pos else f'({gprod(pos)}) * ({tr(a)}) + (1 - ({gprod(pos)})) * {_hold}'
            seed = seed0(c)
            if c in globals()['RECLD']:
                lg, ly = globals()['RECLD'][c]
                L1 = ' * '.join('(' + tr_at(f, '(r+1)', '(r+2)') + ')' for f in lg)
                L0 = ' * '.join('(' + tr_at(f, '0', '1') + ')' for f in lg)
                _hold = f'(c{c} free pp pub r)'
                if c in range(3721, 3733):
                    _hold = f'((1 - (((free r 3458)) * ((pp r 35)))) * {_hold})'
                rhs = (f'({gprod(pos)}) * ({tr(a)}) + (1 - ({gprod(pos)})) * (({L1}) * ({tr_at(ly, "(r+1)", "(r+2)")})'
                       f' + (1 - ({L1})) * {_hold})')
                seed = f'({L0}) * ({tr_at(ly, "0", "1")}) + (1 - ({L0})) * ({seed})'
            o += [f'def c{c} {sig} : Nat → Int', f'  | 0 => {seed}', f'  | r+1 => {rhs}']
        else:
            X = f'({tr(pos)})'
            o += [f'def c{c} {sig} : Nat → Int', f'  | 0 => {seed0(c)}',
                  f'  | r+1 => {X} * ({tr(a)}) + (1 - {X}) * ({tr(b)})']

    o += ['', 'end', '']

    boolC = {}

    usedpair = set()






    for _a, _b in ((1, 2),):

        assert _pp_disjoint(_a, _b), 'seeded pair (%d, %d) is not disjoint' % (_a, _b)

        usedpair.add((_a, _b))
    def _lead_sel(e):
        t = strip(e); q = split_top(t)
        if q and q[1] == '*': return _lead_sel(q[0])
        m = REF.fullmatch(paren(t))
        if m and m.group(1) in ('lp', 'np') and int(m.group(2)) in PP_RESIDUE: return int(m.group(2))
        return None

    def disjterm(x, y):
        kx, ky = _lead_sel(x), _lead_sel(y)
        if kx is None or ky is None: return None
        if PP_RESIDUE.get(kx) == PP_RESIDUE.get(ky): return None
        usedpair.add((kx, ky))
        base = f'(E.ppDisj r {kx} {ky} (by simp [ppDisjPairs]))'
        ty = strip(y); qy = split_top(ty)
        xs, ys = strip(x), ty
        if REF.fullmatch(paren(xs)) and REF.fullmatch(paren(ys)): return base
        if REF.fullmatch(paren(xs)) and qy and qy[1] == '*': return f'(disj_mul {base})'
        return None

    def disjterm2(x, y):
        kx = _lead_sel(x)
        if kx is None or not REF.fullmatch(paren(strip(x))): return None
        ty = strip(y); qy = split_top(ty)
        gated = qy is not None and qy[1] == '*'
        lead = qy[0] if gated else ty
        ql = split_top(strip(lead))
        if not ql or ql[1] != '+': return None
        k1, k2 = _lead_sel(ql[0]), _lead_sel(ql[2])
        if k1 is None or k2 is None: return None
        rx = PP_RESIDUE.get(kx)
        if rx is None or rx == PP_RESIDUE.get(k1) or rx == PP_RESIDUE.get(k2): return None
        usedpair.add((kx, k1)); usedpair.add((kx, k2))
        h1 = f'(E.ppDisj r {kx} {k1} (by simp [ppDisjPairs]))'
        h2 = f'(E.ppDisj r {kx} {k2} (by simp [ppDisjPairs]))'
        return f'(disj_sum {h1} {h2})' if gated else f"(disj_sum' {h1} {h2})"

    def bexpr(e, col, inductive):
        t = strip(e)
        if t in ('0',): return 'bool_zero'
        if t in ('1',): return 'bool_one'
        p2 = split_top(t)
        if p2 and p2[1] == '-' and p2[0].strip() == '(1)':
            inner = bexpr(p2[2], col, inductive)
            return None if inner is None else f'(bool_comp {inner})'
        if p2 and p2[1] == '*':
            a2, b2 = bexpr(p2[0], col, inductive), bexpr(p2[2], col, inductive)
            return None if a2 is None or b2 is None else f'(bool_mul {a2} {b2})'
        if p2 and p2[1] == '+':
            a2, b2 = bexpr(p2[0], col, inductive), bexpr(p2[2], col, inductive)
            if a2 is None or b2 is None: return None
            dj = disjterm(p2[0], p2[2]) or disjterm2(p2[0], p2[2])
            return None if dj is None else f'(bool_add {a2} {b2} {dj})'

        m = REF.fullmatch(paren(t))
        if not m: return None
        k, num = m.group(1), int(m.group(2))
        row = 'r' if k in ('l', 'lp') else '(r+1)'
        if k == 'lp' and num in PP01: usedpp.add(num); return f'(E.pp01 r {num} (by simp [ppCols]))'
        if k == 'np' and num in PP01: usedpp.add(num); return f'(E.pp01 (r+1) {num} (by simp [ppCols]))'
        if k in ('l', 'n'):
            if inductive and num == col and k == 'l': return 'ih'
            if num in freebits: usedfree.add(num); return f'(E.free01 {row} {num} (by simp [freeBitCols]))'
            if num in boolC: return f'(boolC{num} E {row})'
            return None
        if k == 'lp' and num not in PP_NONBOOL:
            usedppx.add(num); return f'(E.ppExt01 r {num} (by simp [ppExtCols]))'
        if k == 'np' and num not in PP_NONBOOL:
            usedppx.add(num); return f'(E.ppExt01 (r+1) {num} (by simp [ppExtCols]))'
        return None

    def bool_tactic(col, expr):
        atoms, sels = [], []
        for m in REF.finditer(expr):
            k, num = m.group(1), int(m.group(2))
            if k in ('lp', 'np') and num in PP01:
                row = 'r' if k == 'lp' else '(r+1)'
                atoms.append(f'(E.pp01 {row} {num} (by simp [ppCols]))')
                if num in PP_RESIDUE: sels.append((row, num))
            elif k in ('l', 'n'):
                row = 'r' if k == 'l' else '(r+1)'
                if num in freebits:
                    usedfree.add(num); atoms.append(f'(E.free01 {row} {num} (by simp [freeBitCols]))')
                elif num in boolC: atoms.append(f'(boolC{num} E {row})')
                else: return None
        atoms = list(dict.fromkeys(atoms))
        if not atoms or len(atoms) > 4: return None
        haves = []
        for i in range(len(sels)):
            for j in range(i + 1, len(sels)):
                (ri, ki), (rj, kj) = sels[i], sels[j]
                if ri != rj or PP_RESIDUE[ki] == PP_RESIDUE[kj]: continue
                usedpair.add((ki, kj))
                haves.append(f'  have d{ki}_{kj} := E.ppDisj {ri} {ki} {kj} (by simp [ppDisjPairs])')
        if not haves: return None
        rc = ' <;> '.join(f'rcases {t} with h{i}|h{i}' for i, t in enumerate(atoms))
        return haves + [f'  {rc} <;> simp_all <;> omega']

    bo = []
    for c in order:
        kind, pos, a, b = chosen[c]
        if kind in ('ptsum', 'recsum', 'ext'): continue
        if c in globals()['RECLD']: continue
        gl = pos if isinstance(pos, list) else ([pos] if pos else [])
        if kind == 'latch':
            continue
        if kind == 'recl':
            ts = [boolterm_at(f, '(r+1)', '(r+2)') for f in gl]
            ea = boolterm_at(a, '(r+1)', '(r+2)')
            e0 = boolterm_at(a, '0', '1')
            if any(x is None for x in ts) or ea is None or e0 is None:
                continue
            gterm = ts[0] if ts else 'bool_one'
            for x in ts[1:]: gterm = f'(bool_mul {gterm} {x})'
            bo += [f'theorem boolC{c} (E : Env free pp) (r : Nat) :',
                   f'    c{c} free pp pub r = 0 ∨ c{c} free pp pub r = 1 := by',
                   f'  induction r with',
                   f'  | zero => simp only [c{c}]; exact {e0}',
                   f'  | succ r ih => simp only [c{c}]; exact bool_mux {gterm} {ea} ih']
            boolC[c] = True; continue
        if kind == 'pt':
            if gl:
                G = gbool_pre = None
                ts = [bexpr(f, c, False) for f in gl]
                te = bexpr(a, c, False)
                if any(x is None for x in ts) or te is None: continue
                term = ts[0]
                for x in ts[1:]: term = f'(bool_mul {term} {x})'
                term = f'(bool_mul {term} {te})'
            else:
                term = bexpr(a, c, False)
                if term is None:
                    tac = bool_tactic(c, paren(a))
                    if tac is None: continue
                    bo += [f'theorem boolC{c} (E : Env free pp) (r : Nat) :',
                           f'    c{c} free pp pub r = 0 ∨ c{c} free pp pub r = 1 := by',
                           f'  simp only [c{c}]'] + tac
                    boolC[c] = True; continue
            bo += [f'theorem boolC{c} (E : Env free pp) (r : Nat) :',
                   f'    c{c} free pp pub r = 0 ∨ c{c} free pp pub r = 1 := by',
                   f'  simp only [c{c}]; exact {term}']
            boolC[c] = True; continue
        if kind == 'merged':
            gterm = bexpr(pos, c, True); ea = bexpr(a, c, True); eb = bexpr(b, c, True)
        else:
            if not gl: 
                ea = bexpr(a, c, True); gterm = 'bool_one'; eb = 'bool_zero'
                if ea is None: continue
            else:
                ts = [bexpr(f, c, True) for f in gl]
                if any(x is None for x in ts): continue
                gterm = ts[0]
                for x in ts[1:]: gterm = f'(bool_mul {gterm} {x})'
                ea = bexpr(a, c, True); eb = 'ih'
        if gterm is None or ea is None or eb is None: continue
        if kind != 'merged' and not gl:
            bo += [f'theorem boolC{c} (E : Env free pp) (r : Nat) :',
                   f'    c{c} free pp pub r = 0 ∨ c{c} free pp pub r = 1 := by',
                   f'  cases r with',
                   f'  | zero => simp [c{c}]',
                   f'  | succ r => simp only [c{c}]; exact {ea}']
        else:
            bo += [f'theorem boolC{c} (E : Env free pp) (r : Nat) :',
                   f'    c{c} free pp pub r = 0 ∨ c{c} free pp pub r = 1 := by',
                   f'  induction r with',
                   f'  | zero => simp [c{c}]',
                   f'  | succ r ih => simp only [c{c}]; exact bool_mux {gterm} {ea} {eb}']
        boolC[c] = True

    o += ['', '/-! ## The columns, by index',
          '',
          'A residual family quantifies over a word lane, so it needs to name `column base + i` — which the',
          'per-column definitions cannot express. `col` is that index, and each `col_<n>` holds by `rfl`, so',
          'an instantiation at a literal offset is the column definition up to unfolding and needs no rewrite.',
          '-/', '',
          'def col (c : Nat) (free pp : Nat → Row) (pub : Row) (r : Nat) : Int :=']
    def _tree(cols):
        if len(cols) == 1:
            c = cols[0]
            return f'if c = {c} then c{c} free pp pub r else free r c'
        mid = len(cols) // 2
        return f'if c < {cols[mid]} then ({_tree(cols[:mid])}) else ({_tree(cols[mid:])})'
    o += ['  ' + _tree(sorted(order)), '']
    for c in sorted(order)[:1]:
        pass
    for c in sorted(order):
        o.append(f'@[local simp] theorem col_{c} (free pp : Nat → Row) (pub : Row) (r : Nat) : '
                 f'col {c} free pp pub r = c{c} free pp pub r := rfl')
    o += ['']

    o += ['', '/-! ## Which columns are bits',
          '',
          'A guard factor that is itself a derived column leaves its gate undischarged unless something says',
          'the column is 0/1 — and that is not an assumption to add, because the definition either yields a bit',
          'or it does not. Decided here by the shape of each definition, in the same dependency order.', '-/', '']
    o += bo
    o += ['']

    o += ['', '/-! ## Faithfulness: the decomposition is the AIR\'s own gate',
          '',
          'The satisfaction theorems below state the gate as `guard * (cell - value)`, and BOTH that statement',
          'and the definition it is proved against come out of the same derivation — so a misread gate would',
          'yield a theorem about the wrong constraint, proved. These theorems are the independent check: each',
          'holds the extracted gate body VERBATIM against the decomposition, by `ring`. A factorisation that',
          'does not reproduce the AIR text fails here, which is the only place it can be caught.', '-/', '']
    nd = 0
    for c in order:
        for k, (acc, g, rhs) in enumerate(used.get(c, [])):
            body = origin.get((c, acc, tuple(sorted(g)), rhs))
            if body is None:
                sys.exit(f'c{c}: no extracted gate body recorded for the equation chosen as its definition — '
                         f'the faithfulness check would silently cover fewer columns than the builder defines')
            key = (c, acc, tuple(sorted(g)), rhs)
            one_sided = next((x for x in EXTRA if (x[0], x[1], x[2], x[3]) == (c, acc, tuple(sorted(g)), rhs)), None)
            if one_sided is not None:
                sel = _one_sided_sel(c, acc, g, rhs)
                outer = [f for f in g if f != sel]
                core = f'(({sel}) * ({acc} {c})) - ({rhs})'
                lhs = ' * '.join(['(' + f + ')' for f in outer] + ['(' + core + ')']) if outer else core
            else:
                lhs = ' * '.join(['(' + f + ')' for f in g] + [f'(({acc} {c}) - ({rhs}))']) if g \
                      else f'(({acc} {c}) - ({rhs}))'
            o += [f'theorem decomp_c{c}{"_" + str(k) if k else ""} (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) :',
                  f'    {body} = {lhs} := by ring']
            nd += 1

    o += ['', '/-! ## Satisfaction: each column makes the gate it was derived from vanish -/', '',
          'variable {free pp : Nat → Row} {pub : Row}', '']
    proved = 0; unproved = collections.Counter()
    for c in order:
        kind, pos, a, b = chosen[c]
        if kind == 'ext': continue
        if kind == 'latch':
            terms = [boolterm_at(f, '(r+1)', '(r+2)') for f in pos]
            if any(x is None for x in terms): unproved['latch guard not known 0/1'] += 1; continue
            t = terms[0]
            for x in terms[1:]: t = f'(bool_mul {t} {x})'
            K = ' * '.join('(' + tr(f) + ')' for f in pos)
            K1 = ' * '.join('(' + tr_at(f, '(r+1)', '(r+2)') + ')' for f in pos)
            ext = any(x[0] == c for x in EXTRA)
            if ext and len(pos) == 1:
                o += [f'theorem sat_c{c}_factored (E : Env free pp) (r : Nat) :',
                      f'    ({K}) * ((c{c} free pp pub r) - ({tr(a)})) = 0 := by',
                      f'  cases r with',
                      f'  | zero => simp only [c{c}]; ring',
                      f'  | succ r => simp only [c{c}]; exact latch_load_sat _ _ _ {t}',
                      f'theorem sat_c{c} (E : Env free pp) (r : Nat)',
                      f'    (hoff : ({K}) = 0 \u2192 ({tr(a)}) = 0) :',
                      f'    (({K}) * (c{c} free pp pub r)) - ({tr(a)}) = 0 := by',
                      f'  rcases E.pp01 r {pos[0].strip().split()[-1].rstrip(")")} (by simp [ppCols]) with h | h',
                      f'  \u00b7 rw [h, hoff h]; ring',
                      f'  \u00b7 have hs := sat_c{c}_factored (pub := pub) E r',
                      f'    rw [h] at hs \u22a2; simp at hs \u22a2; linarith [hs]',]
                proved += 2
                if c in RELEASE_SEGMENT_LIMBS:
                    o += [f"theorem sat_c{c}' (E : Env free pp) {{segs h : Nat}} (L : Specie.Layout.Layout segs h pp) (r : Nat) :",
                          f'    (1 - pp r 3) * (c{c} free pp pub (r+1) - c{c} free pp pub r) = 0 := by',
                          '  rcases E.pp01 (r+1) 0 (by decide) with load | load',
                          f'  · rcases E.pp01 r 3 (by decide) with h | h <;> simp [c{c}, load, h]',
                          '  · simp [L.end_of_next_start r load]',
                          f'theorem clear_c{c} (r : Nat) (atEnd : pp r 3 = 1) (pad : pp (r+1) 0 = 0) :',
                          f'    c{c} free pp pub (r+1) = 0 := by simp [c{c}, atEnd, pad]']
                else:
                    o += [f'theorem sat_c{c}\' (E : Env free pp) (r : Nat) :',
                          f'    (1 - ({K1})) * ((c{c} free pp pub (r+1)) - (c{c} free pp pub r)) = 0 := by',
                          f'  simp only [c{c}]; exact latch_hold_sat _ _ _ {t}']
                proved += 1; continue
            o += [f'theorem sat_c{c} (E : Env free pp) (r : Nat) :',
                  f'    ({K}) * ((c{c} free pp pub r) - ({tr(a)})) = 0 := by',
                  f'  cases r with',
                  f'  | zero => simp only [c{c}]; ring',
                  f'  | succ r => simp only [c{c}]; exact latch_load_sat _ _ _ {t}',
                  f'theorem sat_c{c}\' (E : Env free pp) (r : Nat) :',
                  f'    (1 - ({K1})) * ((c{c} free pp pub (r+1)) - (c{c} free pp pub r)) = 0 := by',
                  f'  simp only [c{c}]; exact latch_hold_sat _ _ _ {t}']
            proved += 2; continue
        if kind == 'recl':
            terms = [boolterm_at(f, '(r+1)', '(r+2)') for f in pos] if pos else []
            if any(x is None for x in terms):
                unproved['recl guard not known 0/1'] += 1; continue
            t = terms[0] if terms else 'bool_one'
            for x in terms[1:]: t = f'(bool_mul {t} {x})'
            K = ' * '.join('(' + tr(f) + ')' for f in pos) if pos else '1'
            o += [f'theorem sat_c{c} (E : Env free pp) (r : Nat) :',
                  f'    ({K}) * ((c{c} free pp pub r) - ({tr(a)})) = 0 := by',
                  f'  cases r with',
                  f'  | zero => simp only [c{c}]; ring',
                  f'  | succ r => simp only [c{c}]; exact latch_load_sat _ _ _ {t}']
            proved += 1; continue
        if kind == 'merged':
            t = gbool([pos])
            if t is None: unproved['complementary guard not known 0/1'] += 1; continue
            X = f'({tr(pos)})'
            o += [f'theorem sat_c{c} (E : Env free pp) (r : Nat) :',
                  f'    {X} * ((c{c} free pp pub (r+1)) - ({tr(a)})) = 0 := by',
                  f'  simp only [c{c}]; exact pair_sat _ _ _ {t}',
                  f'theorem sat_c{c}\' (E : Env free pp) (r : Nat) :',
                  f'    (1 - {X}) * ((c{c} free pp pub (r+1)) - ({tr(b)})) = 0 := by',
                  f'  simp only [c{c}]; exact pair_sat\' _ _ _ {t}']
            proved += 2; continue
        if kind == 'ptsum':
            rs, vals = globals()['PTSUM_PARTS'][c]
            tq = [gbool(r) for r in rs]
            if any(x is None for x in tq):
                unproved['ptsum guard not known 0/1'] += 1; continue
            djm = {}
            for i in range(len(rs)):
                for j in range(len(rs)):
                    if i != j:
                        djm[(i, j)] = disjpair(rs[i], rs[j])
            if any(v is None for v in djm.values()):
                unproved['ptsum guards not disjoint'] += 1; continue
            for i in range(len(rs)):
                prime = "'" * i
                hv = [f'  have d{j} : ({gprod(rs[i])}) * ({gprod(rs[j])}) = 0 := {djm[(i, j)]}'
                      for j in range(len(rs)) if j != i]
                lc = f'({tr(vals[i])}) * (ptsum_idem {tq[i]})' + ''.join(
                    f' + ({tr(vals[j])}) * d{j}' for j in range(len(rs)) if j != i)
                o += [f"theorem sat_c{c}{prime} (E : Env free pp) (r : Nat) :",
                      f'    ({gprod(rs[i])}) * ((c{c} free pp pub r) - ({tr(vals[i])})) = 0 := by',
                      f'  simp only [c{c}]'] + hv + [f'  linear_combination {lc}']
                proved += 1
            continue
        if kind == 'recsum':
            rs, vals = globals()['RECSUM_PARTS'][c]
            tq = [gbool(r) for r in rs]
            if any(x is None for x in tq):
                unproved['recsum guard not known 0/1'] += 1; continue
            djm = {}
            for i in range(len(rs)):
                for j in range(len(rs)):
                    if i != j:
                        djm[(i, j)] = disjpair(rs[i], rs[j])
            if any(v is None for v in djm.values()):
                unproved['recsum guards not disjoint'] += 1; continue
            cprev = f'(c{c} free pp pub r)'
            for i in range(len(rs)):
                prime = "'" * i
                hv = [f'  have d{j} : ({gprod(rs[i])}) * ({gprod(rs[j])}) = 0 := {djm[(i, j)]}'
                      for j in range(len(rs)) if j != i]
                lc = f'(({tr(vals[i])}) - {cprev}) * (ptsum_idem {tq[i]})' + ''.join(
                    f' + (({tr(vals[j])}) - {cprev}) * d{j}' for j in range(len(rs)) if j != i)
                o += [f"theorem sat_c{c}{prime} (E : Env free pp) (r : Nat) :",
                      f'    ({gprod(rs[i])}) * ((c{c} free pp pub (r+1)) - ({tr(vals[i])})) = 0 := by',
                      f'  simp only [c{c}]'] + hv + [f'  linear_combination {lc}']
                proved += 1
            continue
        if not pos:
            row = 'r' if kind == 'pt' else '(r+1)'
            o += [f'theorem sat_c{c} (E : Env free pp) (r : Nat) :',
                  f'    (c{c} free pp pub {row}) - ({tr(a)}) = 0 := by simp only [c{c}]; ring']
            proved += 1; continue
        t = gbool(pos)
        if t is None: unproved['guard factor not known 0/1'] += 1; continue
        G = f'({gprod(pos)})'
        if kind == 'pt':
            o += [f'theorem sat_c{c} (E : Env free pp) (r : Nat) :',
                  f'    {G} * ((c{c} free pp pub r) - ({tr(a)})) = 0 := by',
                  f'  simp only [c{c}]; exact pt_sat _ _ {t}']
        else:
            parts = globals().get('MERGED_PARTS', {}).get(c)
            if parts and len(parts) == 2:
                pt = [gbool(q) for q in parts]
                dj = [disjpair(parts[0], parts[1]), disjpair(parts[1], parts[0])]
                if all(x is not None for x in pt) and all(x is not None for x in dj):
                    K = [f'({gprod(q)})' for q in parts]
                    o += [f'theorem sat_c{c} (E : Env free pp) (r : Nat) :',
                          f'    {K[0]} * ((c{c} free pp pub (r+1)) - ({tr(a)})) = 0 := by',
                          f'  simp only [c{c}]',
                          f'  exact merged_share {pt[0]} {dj[0]} (rec_sat _ _ _ {t})',
                          f'theorem sat_c{c}\' (E : Env free pp) (r : Nat) :',
                          f'    {K[1]} * ((c{c} free pp pub (r+1)) - ({tr(a)})) = 0 := by',
                          f'  simp only [c{c}]',
                          f'  exact merged_share_r {pt[1]} {dj[1]} (rec_sat _ _ _ {t})']
                    proved += 2
                    continue
                unproved['merged summand share not provable'] += 1
                continue
            o += [f'theorem sat_c{c} (E : Env free pp) (r : Nat) :',
                  f'    {G} * ((c{c} free pp pub (r+1)) - ({tr(a)})) = 0 := by',
                  f'  simp only [c{c}]; exact rec_sat _ _ _ {t}']
        proved += 1
    def _shape(e): return REF.sub(lambda m: f'({m.group(1)} _)', e)
    _fam = collections.defaultdict(list)
    for col, acc, gu, rhs in residual:
        _fam[(acc, tuple(sorted(_shape(f) for f in gu)), _shape(rhs))].append(col)
    _units, _single = 0, 0
    for cols in _fam.values():
        cs = sorted(set(cols)); runs = []; a = b = cs[0]
        for c in cs[1:]:
            if c == b + 1: b = c; continue
            runs.append((a, b)); a = b = c
        runs.append((a, b))
        _units += len(runs)
        _single += sum(1 for x, y in runs if x == y)

    def cellref(col, row):
        return f'(c{col} free pp pub {row})' if col in chosen else f'(free {row} {col})'


    def _shape_of(e): return REF.sub(lambda m: f'({m.group(1)} _)', e)

    def _reflist(gu, rhs):
        out = []
        for f in list(gu) + [rhs]:
            out += [(m.group(1), int(m.group(2))) for m in REF.finditer(paren(f))]
        return out

    _byshape = collections.defaultdict(list)
    for idx, (col, acc, gu, rhs) in enumerate(residual):
        _byshape[(acc, tuple(sorted(_shape_of(f) for f in gu)), _shape_of(rhs))].append(idx)

    families = []
    for _, idxs in _byshape.items():
        idxs = sorted(idxs, key=lambda i: residual[i][0])
        run = []
        for i in idxs:
            if not run:
                run = [i]; continue
            prev = residual[run[-1]][0]; cur = residual[i][0]
            base = residual[run[0]]
            d = cur - base[0]
            ok = cur == prev + 1
            if ok:
                br, cr = _reflist(base[2], base[3]), _reflist(residual[i][2], residual[i][3])
                ok = len(br) == len(cr) and all(
                    k1 == k2 and (n2 == n1 or n2 == n1 + d) for (k1, n1), (k2, n2) in zip(br, cr))
            if ok: run.append(i)
            else: families.append(run); run = [i]
        if run: families.append(run)
    if sum(len(f) for f in families) != len(residual):
        sys.exit('family split lost or duplicated an obligation — refusing to emit a structure that does '
                 'not cover Residual exactly')

    ro = []
    for i, (col, acc, g, rhs) in enumerate(residual):
        row = 'r' if acc == 'l' else '(r+1)'
        core = f'({cellref(col, row)} - ({tr(rhs)}))'
        parts = []
        for f in g:
            t = f.strip()
            if t == 'FIRST': parts.append('(Specie.Trace.first r)')
            elif t == 'LAST': parts.append('(Specie.Trace.last T r)')
            elif t == 'TRANS': parts.append('(Specie.Trace.trans T r)')
            else: parts.append('(' + tr(f) + ')')
        lhs = ' * '.join(parts + [core]) if parts else core
        ro.append(f'  r{i} : ∀ r, {lhs} = 0')
    zo = ['/-! ## Non-vacuity', '',
          'Every structure above is a hypothesis, and a hypothesis with no model makes each theorem over it',
          'vacuously true with no sign in a build. `Env` is witnessed where it is declared; `Residual` is',
          'witnessed here, at the all-zero assignment, which needs each column\'s value there. That settles',
          'that the obligations are consistent and nothing more: it is the EMPTY block, the degenerate this',
          'corpus already knows to distrust.', '-/', '',
          'def z : Nat → Row := fun _ _ => 0',
          'def zr : Row := fun _ => 0', '']
    import builder_eval as _BE
    class _ZM(_BE.Model):
        def F(self, r, c): return 0
        def Pp(self, r, c): return 0
        def PUB(self, k): return 0
    _zm = _ZM(11)
    zval = {}
    for c in order:
        v = _zm.C(c, 0)
        if v != 0:
            zval[c] = v
    for c in order:
        kind, pos, a, b = chosen[c]
        if kind in ('pt', 'ptsum', 'ext') and c in zval:
            zo += [f'@[simp] theorem zeroC{c} (r : Nat) : c{c} z z zr r = {zval[c]} := by simp [c{c}, z, zr]']
        elif kind in ('pt', 'ptsum', 'ext'):
            zo += [f'@[simp] theorem zeroC{c} (r : Nat) : c{c} z z zr r = 0 := by simp [c{c}, z, zr]']
        else:
            zo += [f'@[simp] theorem zeroC{c} (r : Nat) : c{c} z z zr r = 0 := by',
                   f'  induction r with',
                   f'  | zero => simp [c{c}, z, zr]',
                   f'  | succ r ih => simp [c{c}, z, zr, ih]']
    zo += ['', '/-- Every column is zero at the zero inputs, through the index too — which is what a family',
           '    field needs, since its lane offset stays symbolic and `col (base + i)` cannot reduce. -/',
           'theorem col_zero (c r : Nat) (hc : c ∉ %s) : col c z z zr r = 0 := by' % (sorted(zval),),
           '  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc',
           '  simp [col, z, zr, hc]', '',
           '/-- Below the first non-zero column every column is zero, which is the form a family field needs: its lane offset stays symbolic. -/',
           'theorem col_zero_lt (c r : Nat) (h : c < %d) : col c z z zr r = 0 :=' % min(zval),
           '  col_zero c r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)', '',
           '/-- ABOVE the last non-zero column, the mirror of `col_zero_lt`. `col_zero`\'s side condition is a',
           'LIST MEMBERSHIP, which `simp`\'s discharger could not reach for a symbolic lane offset: the',
           'release family `6056 + i, i < 4` left `blockFacts_satisfiable` with an unproved disjunct even with',
           'a membership-reducing alternative in `disch`. Stated as an INEQUALITY the side condition is pure',
           'arithmetic and plain `omega` closes it, which is what the family field needs. -/',
           'theorem col_zero_gt (c r : Nat) (h : %d < c) : col c z z zr r = 0 :=' % max(zval),
           '  col_zero c r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega)', '']
    o += zo

    _sym = column_symbols()
    _reads = set()
    for _c, _v in chosen.items():
        _parts = (list(_v[1]) if isinstance(_v[1], list) else ([_v[1]] if _v[1] else [])) + \
                 [x for x in (_v[2], _v[3]) if x]
        for _part in _parts:
            for _m in REF.finditer(paren(_part)):
                if _m.group(1) in ('l', 'n'): _reads.add(int(_m.group(2)))
    _freeread = sorted(_reads - set(chosen))
    _byblock = collections.defaultdict(list)
    for _c in _freeread:
        _n = _sym.get(_c, '?')
        _byblock[re.sub(r'_\d+$', '', _n)[2:] or '?'].append(_c)
    _census = sorted(_byblock.items(), key=lambda kv: (-len(kv[1]), kv[0]))

    o += ['', '/-! ## What the builder still needs FROM A BLOCK',
          '',
          f'The definitions read {len(_freeread)} columns they do not define, over {len(_byblock)} named',
          'blocks. That is the decoder\'s whole input surface, and it is much smaller than the count of free',
          'witness columns suggests, because the builder only reads what its own gates mention.',
          '',
          'Almost all of them are 12-wide WORD lanes, and they are not one kind of thing. The `*PERM` lanes',
          'and perm outputs are Poseidon2 values of wired inputs, whose constraints `Specie.Machines.PermComplete`',
          'already shows satisfiable; the `SIB` lanes are state-tree authentication paths; `MB_*` is the',
          'WOTS batch; `MSG` is the tx message. The last three are the block\'s OWN witness — a prover',
          'supplies them, and no derivation can.', '']
    _pb = perm_bases()

    def _is_perm_out(c):
        for _n, _b in _pb.items():
            if _b <= c < _b + PERM_W and PERM_OUT <= c - _b < PERM_OUT + 12: return _n
        return None

    _permcols = [c for c in _freeread if _is_perm_out(c)]
    _witcols = [c for c in _freeread if not _is_perm_out(c)]
    _permblocks = sorted({_is_perm_out(c) for c in _permcols})
    o += [f'-- {len(_permcols)} of them are PERM OUTPUTS, over {len(_permblocks)} perm block(s):',
          '--   ' + ', '.join(_permblocks),
          '-- `Specie.Machines.PermComplete` constructs those cells, so what is missing for them is the WIRING —',
          '-- which columns feed each permutation — and not the values.',
          f'-- the other {len(_witcols)} are the block\'s own witness, by block:']
    _witby = collections.defaultdict(list)
    for _c in _witcols:
        _witby[re.sub(r'_\d+$', '', _sym.get(_c, '?'))[2:] or '?'].append(_c)
    for _b, _cs in sorted(_witby.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        o.append(f'--   {_b:<14} {len(_cs):>3}')
    o += ['-/', '']

    o += ['', '/-! ## What the builder does NOT discharge',
          '',
          'A determined column usually carries more than the one equation that defines it. The others hold on',
          'the built trace only if the block is valid, and they are the debt a whole-block argument pays: not',
          'the gate count, but these. Enumerated rather than described, so the count cannot drift from the',
          'AIR, and stated over the built columns so each one is the obligation a prover actually faces.',
          '',
          f'COUNTING FIELDS OVERSTATES THE WORK. These {len(residual)} obligations are {len(_fam)} distinct',
          f'shapes over {_units} contiguous column blocks, and only {_single} of those blocks is a single',
          'column; the rest are word lanes where ONE argument covers every limb. The unit of work is the',
          f'block, so it is {_units}, not {len(residual)} — selector-gated copies, holds, and last-row',
          'public-input bindings, each needing one fact about the block and an instantiation across its lane.', '-/', '',
          'structure Residual (free pp : Nat → Row) (pub : Row) (T : Nat) : Prop where'] + ro + ['',
          '/-- **THE OBLIGATIONS ARE CONSISTENT.** Witnessed at the all-zero assignment, so the 368 fields',
          '    above are not a contradiction and nothing conditional on them is vacuous. -/',
          'theorem residual_satisfiable (T : Nat) : Residual z z zr T := by',
          '  constructor <;> intro r <;> simp [z, zr, col_zero]', '']

    def fam_lhs(fam, sym):
        col0, acc0, gu0, rhs0 = residual[fam[0]]
        br = _reflist(gu0, rhs0)
        if len(fam) > 1:
            c1, _, gu1, rhs1 = residual[fam[1]]
            d = c1 - col0
            cr = _reflist(gu1, rhs1)
            shifts = [n2 == n1 + d for (_, n1), (_, n2) in zip(br, cr)]
        else:
            shifts = [False] * len(br)
        pos = [0]

        def sub(m):
            k, num = m.group(1), int(m.group(2))
            sh = shifts[pos[0]] if pos[0] < len(shifts) else False
            pos[0] += 1
            idx = f'({num}{sym})' if sh else f'{num}'
            if k == 'lp': return f'(pp r {idx})'
            if k == 'np': return f'(pp (r+1) {idx})'
            if k == 'pub_': return f'(pub {idx})'
            row = 'r' if k == 'l' else '(r+1)'
            if sh: return f'(col {idx} free pp pub {row})'
            return f'(col {num} free pp pub {row})' if num in chosen else f'(free {row} {num})'

        row0 = 'r' if acc0 == 'l' else '(r+1)'
        target = f'(col ({col0}{sym}) free pp pub {row0})'
        pos[0] = 0
        parts = []
        for f in gu0:
            t = f.strip()
            if t == 'FIRST': parts.append('(Specie.Trace.first r)')
            elif t == 'LAST': parts.append('(Specie.Trace.last T r)')
            elif t == 'TRANS': parts.append('(Specie.Trace.trans T r)')
            else: parts.append('(' + REF.sub(sub, paren(f)) + ')')
        core = f'({target} - ({REF.sub(sub, paren(rhs0))}))'
        return ' * '.join(parts + [core]) if parts else core

    fo = ['', '/-! ## The obligations as families',
          '',
          'The same debt, stated at the granularity it is actually argued. Each field below covers a whole',
          'word lane: one fact about the block, instantiated across its limbs. `residual_of_blockFacts` is',
          'the proof that these imply every field of `Residual`, so this is a restatement and not a stronger',
          'assumption — the point is that the work is the number of FIELDS HERE, not the number there.', '-/', '']
    ff = []
    for j, fam in enumerate(families):
        col0 = residual[fam[0]][0]
        if len(fam) == 1:
            ff.append(f'  f{j} : ∀ r, {fam_lhs(fam, "")} = 0')
        else:
            ff.append(f'  f{j} : ∀ r i, i < {len(fam)} → {fam_lhs(fam, " + i")} = 0')
    fo += ['structure BlockFacts (free pp : Nat → Row) (pub : Row) (T : Nat) : Prop where'] + ff + ['']
    fo += ['/-- **THE FAMILIES IMPLY EVERY OBLIGATION.** -/',
           'theorem residual_of_blockFacts {T : Nat} (F : BlockFacts free pp pub T) :',
           '    Residual free pp pub T where']
    for j, fam in enumerate(families):
        for k, idx in enumerate(fam):
            if len(fam) == 1: fo.append(f'  r{idx} := fun r => F.f{j} r')
            else: fo.append(f'  r{idx} := fun r => F.f{j} r {k} (by omega)')
    fo += ['', '/-- **THE FAMILIES ARE CONSISTENT.** -/',
           'theorem blockFacts_satisfiable (T : Nat) : BlockFacts z z zr T := by',
           '  constructor <;> intros <;> simp (disch := first | omega | simp'
           ' | (simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; omega))'
           ' [z, zr, col_zero, col_zero_lt, col_zero_gt]', '']
    o += fo
    o += ['', 'end Specie.Machines.ColBuilder']
    dest = out_path or OUT
    text = '\n'.join(o) + '\n'
    inventory = open(os.path.join(SPECIE, 'Gen/LiftBoolCols.lean')).read()
    bit_list = re.search(r'def boolColsList : List Nat := \[([0-9, ]+)\]', inventory)
    if not bit_list:
        sys.exit('missing block AIR boolean-column inventory')
    air_bits = {int(c) for c in bit_list[1].split(',')}
    mapped = witness_columns(text)
    required = set(usedfree) | set(range(5092, 5135))
    if required - mapped:
        sys.exit(f'free01 cites unmapped witness cells: {sorted(required - mapped)}')
    named_bits = required | ((air_bits - set(chosen)) & mapped)
    text = (text.replace('__PPCOLS__', str(sorted(usedpp)))
                .replace('__FREEBITCOLS__', str(sorted(named_bits)))
                .replace('__PPEXTCOLS__', str(sorted(usedppx)))
                .replace('__WITBITCOLS__', str(sorted(usedwit)))
                .replace('__PPDISJ__', str(sorted(usedpair)))
                .replace('__MIXDISJ__', str(sorted(MIX_DISJ))))
    bad_pp = sorted(usedppx & PP_NONBOOL)
    if bad_pp:
        sys.exit(f'refusing to assert booleanity for preprocessed column(s) {bad_pp}, which Layout defines '
                 f'as powers of two: the premise would be false and every theorem over Env vacuous')
    stray = sorted(usedwit - bitcols)
    if stray:
        sys.exit(f'refusing to assert booleanity for {len(stray)} column(s) the AIR does not gate as bits '
                 f'(e.g. {stray[:6]}): a false premise here makes Env uninhabitable and every theorem over '
                 f'it vacuous, while compiling exactly as a true one would')
    for sentinel in ('__PPCOLS__', '__FREEBITCOLS__', '__PPEXTCOLS__', '__WITBITCOLS__', '__PPDISJ__', '__MIXDISJ__'):
        if sentinel in text:
            sys.exit(f'{sentinel} survived into the output — the list would be emitted unfilled')
    open(dest, 'w', encoding='utf-8').write(text)
    print(f'determined columns:        {len(percol)}')
    print(f'  hold-only -> free witness: {len(heldfree)} (holds moved to Residual)')
    print(f'  load-hold latches:         {sum(1 for v in chosen.values() if v[0] == "latch")}')
    print(f'  same-row cycles broken:    {len(broken)}' + (f'  e.g. {broken[0][1][:4]} -> freed c{broken[0][0]}' if broken else ''))
    for k, v in skip.most_common(5): print(f'  not emitted {v:>4}  {k}')
    print(f'columns emitted:           {len(order)}')
    print(f'booleanity theorems:       {len(boolC)}')
    print(f'faithfulness (decomp) theorems: {nd}')
    print(f'satisfaction theorems:     {proved}')
    for k, v in unproved.most_common(5): print(f'  no proof for {v:>4}  {k}')
    print(f'residual obligations:      {len(residual)}  ({len(_fam)} shapes over {_units} column block(s); {_single} singular)')
    print(f'residual FAMILIES emitted: {len(families)}  (uniform sub-runs)')
    print(f'free columns the builder READS: {len(_freeread)} over {len(_byblock)} block(s)')
    print(f'  perm outputs (PermComplete constructs these): {len(_permcols)}')
    print(f'  the block\'s own witness:                     {len(_witcols)}')
    print(f'free witness bit columns:  {len(freebits)}   (proofs cite {len(usedfree)})')
    print(f'Layout selectors cited:    {len(usedpp)}')
    print(f'PREMISE: selectors outside Layout: {sorted(usedppx)}')
    print(f'PREMISE: witness bits with no gate: {sorted(usedwit)}')
    print(f'wrote {dest} ({len(o)} lines)')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', help='write here instead of the committed module (the freshness gate uses this)')
    a = ap.parse_args()
    emit(a.out)
