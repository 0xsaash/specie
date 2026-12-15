#!/usr/bin/env python3
"""Emit formal/Specie/Machines/OpExcl.lean: `Env.mainDisj` derived from two gates already carried.

The builder's guard oracle needs `SLOCKW + SRELW + SREGW` and `DEL + INS + MAT` to be 0/1. Boolean
members are not enough, since three booleans can sum to 3, so the members must be pairwise
exclusive. That follows from premises already in the bundle:

  ogc0   `OpStructure.ogc0` = DEL + INS + SLOCKW + SREGW + MAT - ISACT, listed in `ModPremises`
  ogc11  `OpSelectors.ogc11` = SRELW * (1 - INS), carried by
         `Specie.Machines.DerivedRanges.g_rel_ins`, a field of `DerivGates`
         (which is `Owed.deriv`, a hypothesis of `completeness_of_free`)

With all members boolean, two partition members cannot both be 1: the other three are non-negative
and the total is ISACT <= 1. SRELW <= INS by ogc11, so SRELW is exclusive of every partition
member except INS, with which it is set together. The route runs through INS, not ISACT.
"""
import os
import re
import sys

ROOT = os.environ.get("SPECIE_ROOT", os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
D = os.path.join(ROOT, "formal/Specie")
OUT = os.path.join(D, "Machines/OpExcl.lean")

ISACT, DEL, INS, MAT, SLOCKW, SRELW, SREGW = 2953, 2954, 2955, 2969, 4374, 4375, 4376
PART = [DEL, INS, SLOCKW, SREGW, MAT]


def main():
    cb = open(os.path.join(D, "Machines/ColBuilder.lean")).read()
    m = re.search(r"^def mainDisjPairs : List \(Nat × Nat\) := \[(.*?)\]$", cb, re.M)
    assert m, ("ColBuilder has no `mainDisjPairs` -- regenerate it with the guard-oracle change first")
    pairs = [tuple(int(y) for y in x.strip(" ()").split(",")) for x in
             re.findall(r"\(\d+, \d+\)", m.group(1))]
    assert pairs, "mainDisjPairs is empty"
    fb = re.search(r"^def freeBitCols : List Nat := \[(.*?)\]$", cb, re.M)
    assert fb, "freeBitCols"
    freebits = set(int(x) for x in fb.group(1).split(",") if x.strip())
    for c in (ISACT, DEL, INS, MAT, SLOCKW, SRELW, SREGW):
        assert c in freeBits_check(freebits, c), "column %d is not in freeBitCols" % c
    assert frozenset((SRELW, INS)) not in {frozenset(p) for p in pairs}, \
        "(SRELW, INS) is listed as exclusive, but SRELW <= INS makes them set TOGETHER"

    o = []
    for line in __doc__.strip().splitlines():
        o.append(("-- " + line if line.strip() else "--") + "\n")
    o.append("import Specie.Machines.ColBuilder\n\n")
    o.append("set_option linter.unusedVariables false\n")
    o.append("set_option maxHeartbeats 2000000\n\n")
    o.append("namespace Specie.Machines.OpExcl\n\nopen Specie.Machines.ColBuilder\n\n")

    o.append("/-- two members of a five-way partition totalling 0/1 are never both set. All five members\n"
             "    and the total are EXPLICIT: with the remainder implicit, its `0 ≤ rest` side goal is a\n"
             "    metavariable and omega has nothing to work with. -/\n")
    o.append("theorem pair_zero5 {a b c d e s : Int}\n"
             "    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)\n"
             "    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hs : s = 0 ∨ s = 1)\n"
             "    (hp : a + b + c + d + e = s) : a * b = 0 := by\n"
             "  rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h'] <;> ring_nf <;>\n"
             "    rcases hc with hc | hc <;> rcases hd with hd | hd <;> rcases he with he | he <;>\n"
             "    rcases hs with hs | hs <;> omega\n\n")
    o.append("/-- `ogc11` gives `SRELW ≤ INS`. -/\n")
    o.append("theorem srelw_le_ins {a b : Int} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)\n"
             "    (h : a * (1 - b) = 0) : a ≤ b := by\n"
             "  rcases ha with h1 | h1\n"
             "  · rcases hb with h2 | h2 <;> rw [h1, h2] <;> norm_num\n"
             "  · rcases hb with h2 | h2\n"
             "    · rw [h1, h2] at h; norm_num at h\n"
             "    · rw [h1, h2]\n\n")
    o.append("/-- if `u ≤ v` and `v` is exclusive of `w`, so is `u`. -/\n")
    o.append("theorem le_pair_zero {u v w : Int} (huv : u ≤ v) (hu : u = 0 ∨ u = 1)\n"
             "    (hv : v = 0 ∨ v = 1) (hvw : v * w = 0) : u * w = 0 := by\n"
             "  rcases hv with h | h\n"
             "  · rcases hu with h2 | h2\n"
             "    · rw [h2]; ring\n"
             "    · rw [h2, h] at huv; exact absurd huv (by norm_num)\n"
             "  · rw [h, one_mul] at hvw; rw [hvw, mul_zero]\n\n")

    o.append("/-- **`Env.mainDisj`, FROM THE PARTITION AND `SRELW ≤ INS`.** -/\n")
    o.append("theorem mainDisj_holds (fr : Nat → Row)\n"
             "    (free01 : ∀ r d, d ∈ freeBitCols → fr r d = 0 ∨ fr r d = 1)\n"
             "    (hpart : ∀ r, fr r %d + fr r %d + fr r %d + fr r %d + fr r %d = fr r %d)\n"
             "    (hrel : ∀ r, fr r %d * (1 - fr r %d) = 0) :\n"
             "    ∀ r k₁ k₂, (k₁, k₂) ∈ mainDisjPairs → fr r k₁ * fr r k₂ = 0 := by\n"
             % (DEL, INS, SLOCKW, SREGW, MAT, ISACT, SRELW, INS))
    o.append("  intro r k₁ k₂ hk\n")
    for c in (ISACT, DEL, INS, MAT, SLOCKW, SRELW, SREGW):
        o.append("  have b%d := free01 r %d (by simp [freeBitCols])\n" % (c, c))
    o.append("  have hle : fr r %d ≤ fr r %d := srelw_le_ins b%d b%d (hrel r)\n"
             % (SRELW, INS, SRELW, INS))
    seen = set()
    for i, a in enumerate(PART):
        for b in PART[i + 1:]:
            seen.add((a, b))
            rest = [x for x in PART if x not in (a, b)]
            o.append("  have p%d_%d : fr r %d * fr r %d = 0 :=\n"
                     "    pair_zero5 b%d b%d b%d b%d b%d b%d (by linarith [hpart r])\n"
                     % (a, b, a, b, a, b, rest[0], rest[1], rest[2], ISACT))
    for a in PART:
        if a == INS:
            continue
        key = (INS, a) if (INS, a) in seen else (a, INS)
        o.append("  have q%d : fr r %d * fr r %d = 0 :=\n"
                 "    le_pair_zero hle b%d b%d (by linear_combination p%d_%d)\n"
                 % (a, SRELW, a, SRELW, INS, key[0], key[1]))
    o.append("  simp only [mainDisjPairs, List.mem_cons, List.not_mem_nil, or_false,\n"
             "             Prod.mk.injEq] at hk\n")
    o.append("  rcases hk with %s\n" % "|".join(["⟨rfl, rfl⟩"] * len(pairs)))
    for a, b in pairs:
        if a == SRELW or b == SRELW:
            other = b if a == SRELW else a
            o.append("  · linear_combination q%d\n" % other)
        else:
            key = (a, b) if (a, b) in seen else (b, a)
            o.append("  · linear_combination p%d_%d\n" % key)
    o.append("\nend Specie.Machines.OpExcl\n")

    text = "".join(o)
    open(OUT, "w").write(text)
    print("wrote %s: %d ordered pairs, %d partition facts (%d lines)"
          % (OUT, len(pairs), len(seen), text.count("\n")))


def freeBits_check(freebits, c):
    return freebits if c in freebits else set()


if __name__ == "__main__":
    main()
