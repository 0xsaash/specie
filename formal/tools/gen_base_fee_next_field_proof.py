#!/usr/bin/env python3
"""Generates formal/Specie/Block/ExtractedBaseFeeNextFieldProof.lean, the field-to-integer lift.
The extracted base-fee-update gates hold modulo the KoalaBear prime p = 2^31 - 2^24 + 1 on
canonical column and public-input values; the integer theorem assumes they vanish over the integers.
The emitted proof derives integer zeros for all 361 gates: booleanity gates by primality of p,
value gates by the bound |gate| < p, checked with omega after boolean case splits.
It also appends the field seam to BaseFeeNextSeam.lean.
Every per-gate formula is cross-checked numerically against the extracted constraint text.
Usage: gen_base_fee_next_field_proof.py [OUT.lean]  (run from the repository root)
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(__file__))
import gen_base_fee_next_proof as g

OUT = sys.argv[1] if len(sys.argv) > 1 else "formal/Specie/Block/ExtractedBaseFeeNextFieldProof.lean"
TXT = "formal/extracted/block_tx24_base_fee_next_constraints.txt"
P = 2130706433
N = g.NGATES
G, BOOL, U, col, bg, sym = g.G, g.BOOL, g.U, g.col, g.bg, g.sym

B = ["B0", "B1", "B2", "B3"]; A = ["A0", "A1", "A2", "A3"]; D = ["D0", "D1", "D2", "D3"]; R = ["R0", "R1", "R2", "R3"]
W = ["W0", "W1", "W2", "W3"]; K = ["K0", "K1", "K2"]; C = ["C0", "C1", "C2"]
den = ["(S * 0 + (1 - S) * 0)", "(S * 0 + (1 - S) * 8)", "(S * 252 + (1 - S) * 0)", "(S * 7 + (1 - S) * 0)"]
def limb(k):
    terms = [f"{D[i]} * {den[j]} - {B[i]} * {A[j]}" for i in range(4) for j in range(4) if i + j == k]
    s = " + ".join(f"({t})" for t in terms) if terms else "0"
    if k < 4: s += f" + {R[k]} - {B[k]} * (1 - Q)"
    return f"({s})"
dc = [f"({c} - 4096)" for c in C]; rc = [f"({k} - 4)" for k in K]
r = [f"({W[k]} - {B[k]} - (T * 2 - 1) * {D[k]}" + (" - (T * Z - (1 - Gb) * Z))" if k == 0 else ")") for k in range(4)]
AV = "(A0 + A1 * 256 + A2 * 65536 + A3 * 16777216)"; TAU = "(S * 16744448 + (1 - S) * 256)"
DEN = "(S * 133955584 + (1 - S) * 2048)"; RV = "(R0 + R1 * 256 + R2 * 65536 + R3 * 16777216)"
lo4 = "(W0 + W1 * 256)"; hi4 = "(W2 + W3 * 256)"
F = {
 327: f"{r[0]} - {rc[0]} * 256", 328: f"{r[1]} + {rc[0]} - {rc[1]} * 256", 329: f"{r[2]} + {rc[1]} - {rc[2]} * 256", 330: f"{r[3]} + {rc[2]} + CP * 256",
 331: f"{DEN} - 1 - {RV} - E3",
 332: f"{limb(2)} + 256 * {limb(3)} + {dc[0]} - {dc[1]} * 65536", 333: f"{limb(4)} + 256 * {limb(5)} + {dc[1]} - {dc[2]} * 65536",
 334: "(S * 2 - 1) * (PL - LD * 65408) - E - (1 - S)", 335: f"(Gb * 2 - 1) * (U - {TAU}) - {AV} - (1 - Q)",
 336: f"{limb(0)} + 256 * {limb(1)} - {dc[0]} * 65536", 337: f"{limb(6)} + 256 * {limb(7)} + {dc[2]}",
 338: f"pub_ 90 - {lo4} - F * (2 - W0) - CP * (65535 - {lo4})", 339: "(1 - Z) * (D0 + D1 + D2 + D3 - 1 - E7)",
 340: "(1 - F) * (W0 + (W1 + W2 + W3 + CP) * 2 - 2 - E8)", 341: "U - S * PL - (1 - S) * LD",
 342: "pub_ 160 - (B0 + B1 * 256)", 343: "pub_ 161 - (B2 + B3 * 256)", 344: f"pub_ 91 - {hi4} - CP * (65535 - {hi4})",
 345: f"Q * {AV}", 346: "Q * (1 - Gb)", 347: "T - Gb * (1 - Q)", 348: "Z * E7", 349: "Z * D0", 350: "Z * D1", 351: "Z * D2", 352: "Z * D3",
 353: "F * E8", 354: "F * (W0 - w0)", 355: "F * W1", 356: "F * W2", 357: "F * W3", 358: "CP * F", 359: "pub_ 162 - PL", 360: "pub_ 163 - LD",
}
assert sorted(F) == list(range(327, N))

import random
lines = open(TXT).read().splitlines()[4:]
assert len(lines) == N
random.seed(7)
for _ in range(12):
    l = [random.randint(-3, 3) for _ in range(6000)]
    pub = {k: random.randint(-99, 99) for k in (90, 91, 160, 161, 162, 163)}
    env = {}
    for k, (a, n) in G.items(): env[k] = sum(l[a + i] * (1 << i) for i in range(n))
    for k, c in BOOL.items(): env[k] = l[c]
    env["U"] = l[U]; env["w0"] = l[G["W0"][0]]
    env["pub_"] = lambda i: pub[i]
    for i, fx in F.items():
        expr = lines[i].replace("lp[8]", "1")
        got = eval(re.sub(r"pub\[(\d+)\]", r"pub[\1]", expr), {"l": l, "pub": pub})
        mine = eval(fx.replace("pub_ ", "pub_(").replace("pub_(90", "pub_(90)").replace("pub_(91", "pub_(91)").replace("pub_(160", "pub_(160)").replace("pub_(161", "pub_(161)").replace("pub_(162", "pub_(162)").replace("pub_(163", "pub_(163)"), env)
        assert got == mine, f"gate {i}: formula ≠ extracted text"
print("all", len(F), "gate formulas verified against the extracted text")

allvars = list(G) + ["w0"] + list(BOOL) + ["U"]
def used_vars(s): return [v for v in allvars if re.search(r"(?<![A-Za-z0-9_])" + re.escape(v) + r"(?![A-Za-z0-9_])", s)]
def used_pubs(s): return sorted(set(int(x) for x in re.findall(r"pub_ (\d+)", s)))

L = []
L.append(f"""-- FIELD-TO-INTEGER LIFT. The block AIR enforces each extracted gate MODULO the
-- KoalaBear prime p = 2^31 − 2^24 + 1 = {P} on canonical field values (0 ≤ · < p); `extracted_base_fee_next`
-- (ExtractedBaseFeeNextProof) assumes they vanish over ℤ. This theorem closes the gap MECHANICALLY: from
-- `gc_i % p = 0` for all {N} gates, canonical ranges on every column and PI, and the final-row selector `lp 8 = 1`,
-- it derives `gc_i = 0` over ℤ — booleanity gates by primality (p ∣ x(x−1) ⇒ x ∈ {{0,1}}), value gates by the
-- MAGNITUDE BOUND |gc_i| < p (proven per gate from the bit/byte ranges) — and then
-- applies the integer theorem. What remains OUTSIDE Lean: the fold's welds of PI_PARENT_* to the carried parent
-- triple and of PI_FEE to the header (recursive-chain composition; native, test-verified), the FRI/Merkle
-- soundness of the proof system, and that `lp 8` is the preprocessed final-row selector. GENERATED by
-- formal/tools/gen_base_fee_next_field_proof.py (every per-gate formula numerically cross-checked against
-- formal/extracted/block_tx24_base_fee_next_constraints.txt at generation time).
import Specie.Block.ExtractedBaseFeeNextProof
import Mathlib.Tactic
import Specie.Gen.AirColumnSymbols
import Specie.Machines.MsgLane

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Specie.Extracted.BaseFeeNext

/-- A value gate: |v| < p ∧ p ∣ v ⇒ v = 0. -/
theorem lift_small (v : Int) (hv : -{P} < v ∧ v < {P}) (hm : v % {P} = 0) : v = 0 :=
  Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_emod_eq_zero hm) (abs_lt.mpr hv)

/-- A booleanity gate on a canonical value: p ∣ x(x−1) ⇒ x = 0 ∨ x = 1 ⇒ x(x−1) = 0 over ℤ. -/
theorem lift_bool (x : Int) (hx : 0 ≤ x ∧ x < {P}) (h : (x * (x - 1)) % {P} = 0) : x * (x - 1) = 0 := by
  have hd : (({P} : ℕ) : Int) ∣ x * (x - 1) := by push_cast; exact Int.dvd_of_emod_eq_zero h
  rcases Int.Prime.dvd_mul' Specie.Machines.MsgLane.koala_prime hd with h1 | h1
  · have := Int.eq_zero_of_dvd_of_nonneg_of_lt hx.1 (by push_cast; omega) h1; simp [this]
  · by_cases h0 : x = 0
    · simp [h0]
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by push_cast; omega : x - 1 < (({P} : ℕ) : Int)) h1; simp [this]
""")
mods = " ".join(f"(m{i} : ogc{i} l n lp np pub_ FIRST LAST TRANS % {P} = 0)" for i in range(N))
L.append(f"""
/-- **The extracted gates vanish MODULO p on canonical values ⇒ the base-fee rule holds (over ℕ).** -/
theorem extracted_base_fee_next_field
    (l n lp np pub_ : Row) (FIRST LAST TRANS : Int) (hfin : lp 8 = 1)
    (hcanon : ∀ c, 0 ≤ l c ∧ l c < {P}) (hpub : ∀ c, 0 ≤ pub_ c ∧ pub_ c < {P})
    {mods} :
    0 ≤ pub_ 90 + 65536 * pub_ 91 ∧ 0 ≤ pub_ 160 + 65536 * pub_ 161 ∧ 0 ≤ pub_ 162 ∧ 0 ≤ pub_ 163 ∧
    (pub_ 90 + 65536 * pub_ 91).toNat =
      Specie.BaseFeeNext.baseFeeNext P (pub_ 160 + 65536 * pub_ 161).toNat (pub_ 162).toNat (pub_ 163).toNat := by
""")
body = []
for i in range(327):
    c = None
    cols = [x for x in range(col(0), col(328)) if x != U]
    c = cols[i]
    body.append(f"  have h{i} : ogc{i} l n lp np pub_ FIRST LAST TRANS = 0 := by unfold ogc{i} at m{i} ⊢; exact lift_bool _ (hcanon {sym(c)}) m{i}")
for name, (a, nb) in G.items():
    body.append(f"  obtain ⟨{name}, hg{name}⟩ : ∃ x : Int, x = {g.S(name)} := ⟨_, rfl⟩")
body.append(f"  obtain ⟨w0, hgw0⟩ : ∃ x : Int, x = l {sym(G['W0'][0])} := ⟨_, rfl⟩")
for k, c in BOOL.items():
    body.append(f"  obtain ⟨{k}, hg{k}⟩ : ∃ x : Int, x = l {sym(c)} := ⟨_, rfl⟩")
body.append(f"  obtain ⟨U, hgU⟩ : ∃ x : Int, x = l {sym(U)} := ⟨_, rfl⟩")
for name, (a, nb) in G.items():
    args = " ".join(f"(l {sym(a+i)})" for i in range(nb)); hs = " ".join(f"h{bg(a+i)}" for i in range(nb))
    body.append(f"  have b{name} : 0 ≤ {name} ∧ {name} ≤ {(1<<nb)-1} := by subst hg{name}; exact bits{nb} {args} {hs}")
for k, c in BOOL.items():
    body.append(f"  have b{k} : 0 ≤ {k} ∧ {k} ≤ 1 := by subst hg{k}; exact bit01 (l {sym(c)}) h{bg(c)}")
body.append(f"  have bw0 : 0 ≤ w0 ∧ w0 ≤ 1 := by subst hgw0; exact bit01 (l {sym(G['W0'][0])}) h{bg(G['W0'][0])}")
body.append(f"  have bU : 0 ≤ U ∧ U < {P} := by subst hgU; exact hcanon {sym(U)}")
for pnum in (90, 91, 160, 161, 162, 163):
    body.append(f"  have bp{pnum} : 0 ≤ pub_ {pnum} ∧ pub_ {pnum} < {P} := hpub {pnum}")
for i in range(4):
    for j in range(4):
        body.append(f"  have pBA{i}{j} : 0 ≤ B{i} * A{j} ∧ B{i} * A{j} ≤ 255 * 31 + 255 * 224 := ⟨mul_nonneg bB{i}.1 bA{j}.1, le_trans (mul_le_mul bB{i}.2 bA{j}.2 bA{j}.1 (by norm_num)) (by norm_num)⟩")
def bound_block(i, fx, extra=()):
    vs = used_vars(fx); pubs = used_pubs(fx)
    keep = [f"b{v}" for v in vs] + [f"bp{p}" for p in pubs] + list(extra)
    if any(v in vs for v in B) and any(v in vs for v in A):
        keep += [f"pBA{a}{b}" for a in range(4) for b in range(4)]
    bools = [v for v in vs if v in BOOL]
    split = " ".join(f"rcases (by omega : {b} = 0 ∨ {b} = 1) with h{b}' | h{b}' <;> subst h{b}' <;>" for b in bools)
    rw = ", ".join(f"hg{v}" for v in vs)
    return [
        f"  have e{i} : ogc{i} l n lp np pub_ FIRST LAST TRANS = {fx} := by",
        f"    simp only [ogc{i}, hfin, one_mul]",
        (f"    rw [{rw}]" if rw else "    skip"),
        f"    try ring",
        f"  have h{i} : ogc{i} l n lp np pub_ FIRST LAST TRANS = 0 := by",
        f"    refine lift_small _ ?_ m{i}",
        f"    rw [e{i}]",
        f"    clear * - {' '.join(keep)}",
        "    " + (split + " " if split else "") + "omega",
    ]
body += bound_block(341, F[341])
body.append("  have hU29 : U < 536870912 := by")
body.append("    have t := h341; rw [e341] at t; clear * - t bS bPL bLD")
body.append("    rcases (by omega : S = 0 ∨ S = 1) with hS' | hS' <;> subst hS' <;> omega")
for i in range(327, N):
    if i == 341: continue
    body += bound_block(i, F[i], extra=(["hU29"] if "U" in used_vars(F[i]) else []))
body.append("  exact extracted_base_fee_next l n lp np pub_ FIRST LAST TRANS hfin " + " ".join(f"h{i}" for i in range(N)))
L.append("\n".join(body))
L.append("\nend Specie.Extracted.BaseFeeNext\n")
_text, _ = g.rn.ensure_import("\n".join(L))
open(OUT, "w").write(_text)
print("wrote", OUT)

seam = "formal/Specie/Block/BaseFeeNextSeam.lean"
s = open(seam).read()
if "provable_basefee_rule_seam_field" not in s:
    s = s.replace("import Specie.Block.ExtractedBaseFeeNextProof\n", "import Specie.Block.ExtractedBaseFeeNextProof\nimport Specie.Block.ExtractedBaseFeeNextFieldProof\n", 1)
    hyps = " ".join(f"(m{i} : Specie.Extracted.BaseFeeNext.ogc{i} l n lp np pub_ FIRST LAST TRANS % {P} = 0)" for i in range(N))
    args = " ".join(f"m{i}" for i in range(N))
    s = s.replace("end Specie.Block\n", f"""
/-- **BaseFeeWrong — the seam discharged from the gates AS THE AIR ENFORCES THEM: modulo the KoalaBear prime on
    canonical values** (the field-to-integer lift is machine-checked in `extracted_base_fee_next_field`). Remaining
    premises outside Lean: `lp 8` is the preprocessed final-row selector; the fold welds `PI_PARENT_*` to the carried
    parent triple and `PI_FEE` to the header (recursive-chain composition, native + test-verified); FRI/Merkle
    soundness. -/
theorem provable_basefee_rule_seam_field
    (l n lp np pub_ : Specie.Extracted.BaseFeeNext.Row) (FIRST LAST TRANS : Int) (hfin : lp 8 = 1)
    (hcanon : ∀ c, 0 ≤ l c ∧ l c < {P}) (hpub : ∀ c, 0 ≤ pub_ c ∧ pub_ c < {P})
    {hyps} :
    nodeBaseFeeOk (Specie.BaseFeeNext.baseFeeNext Specie.Extracted.BaseFeeNext.P)
      (pub_ 90 + 65536 * pub_ 91).toNat (pub_ 160 + 65536 * pub_ 161).toNat (pub_ 162).toNat (pub_ 163).toNat :=
  provable_basefee_rule_seam _ _ _ _ _
    (Specie.Extracted.BaseFeeNext.extracted_base_fee_next_field l n lp np pub_ FIRST LAST TRANS hfin hcanon hpub {args}).2.2.2.2

end Specie.Block
""", 1)
    open(seam, "w").write(s)
    print("seam: field theorem appended")
