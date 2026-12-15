import Specie.Block.Grouping

/-!
Executable differential driver for the grouping model and the block-trace witness columns.
It prints the Lean model's value of each witness column for exhaustive small op-streams and
for corpora of amounts and parent base-fee metrics. The Rust test
`prover/validity/tests/pq_w24_grouping_differential.rs` compares each line against the real `build_trace`,
so a disagreement between model and builder fails by counterexample instead of by prose claim.
Output is one tagged line per case (W, G, N, F, C), preceded by the constants the Rust side
cross-checks. Run with `lake env lean --run drivers/Differential.lean`.
-/

open Specie.Block.Grouping

/-- Op-stream of the given length from the bits of `k`: bit set means delete, clear means insert. -/
def opsOfNat (len k : Nat) : List Op :=
  (List.range len).map (fun i => if (k >>> i) % 2 == 1 then Op.del else Op.ins)

def opsStr : List Op → String
  | []      => ""
  | o :: os => (if isDel o then "D" else "I") ++ opsStr os

def boolsStr : List Bool → String
  | []      => ""
  | b :: bs => (if b then "1" else "0") ++ boolsStr bs

def natsStr : List Nat → String
  | []      => ""
  | [n]     => toString n
  | n :: ns => toString n ++ "," ++ natsStr ns


/-- The `DEL` column: the delete selector, one per segment. -/
def dels : List Op -> List Bool := List.map isDel

/-- The `INS` column: the insert selector. -/
def inss : List Op -> List Bool := List.map (fun o => !isDel o)

/-- The `PREVDEL` column: the previous segment was a delete, seeded for the first segment. -/
def prevdels : Bool -> List Op -> List Bool
  | _,    []      => []
  | prev, o :: os => prev :: prevdels (isDel o) os

theorem prevdels_length (prev : Bool) (os : List Op) : (prevdels prev os).length = os.length := by
  induction os generalizing prev with
  | nil => rfl
  | cons o os ih => simp [prevdels, ih]

/-- `STXSW` equals `DEL and not PREVDEL`, limb by limb. -/
theorem stxsw_of_del_prevdel (prev : Bool) (os : List Op) :
    derivedStxsw prev os = (dels os).zipWith (fun d p => d && !p) (prevdels prev os) := by
  induction os generalizing prev with
  | nil => rfl
  | cons o os ih => simp [derivedStxsw, dels, prevdels, stxswDerived, ih]


/-- The `OUT` column: an output insert; equal to `INS` on this corpus. -/
def outs : List Op -> List Bool := List.map (fun o => !isDel o)

/-- The `ANYDEL` carry: a delete occurred strictly before this segment. -/
def anydels : Bool -> List Op -> List Bool
  | _,   []      => []
  | acc, o :: os => acc :: anydels (acc || isDel o) os

/-- The `PREVOUT` carry: the previous segment was an output. -/
def prevouts : Bool -> List Op -> List Bool
  | _,    []      => []
  | prev, o :: os => prev :: prevouts (!isDel o) os

/-- The `HASNEXT` lookahead: the next segment is an output; false for the last segment. -/
def hasnexts : List Op -> List Bool
  | []            => []
  | [_]           => [false]
  | _ :: o2 :: os => (!isDel o2) :: hasnexts (o2 :: os)

/-- The `STXEW` tx-end marker: an output with no output after it. -/
def stxews (os : List Op) : List Bool :=
  (outs os).zipWith (fun o n => o && !n) (hasnexts os)


/-- The `ISACT` column: every segment of this corpus is active. -/
def isacts : List Op -> List Bool := List.map (fun _ => true)

/-- The seven op-class selectors that stay off on a delete/insert-only stream. -/
def offclass : List Op -> List Bool := List.map (fun _ => false)

theorem isacts_length (os : List Op) : (isacts os).length = os.length := by
  simp [isacts]

theorem offclass_length (os : List Op) : (offclass os).length = os.length := by
  simp [offclass]

theorem isacts_offclass_same_shape (os : List Op) :
    (isacts os).length = (offclass os).length := by simp [isacts, offclass]


theorem prevdels_is_shift (prev : Bool) (os : List Op) :
    prevdels prev os = (prev :: dels os).dropLast := by
  induction os generalizing prev with
  | nil => rfl
  | cons o os ih => simp [prevdels, dels, ih]

theorem prevouts_is_shift (prev : Bool) (os : List Op) :
    prevouts prev os = (prev :: outs os).dropLast := by
  induction os generalizing prev with
  | nil => rfl
  | cons o os ih => simp [prevouts, outs, ih]

theorem anydels_length (acc : Bool) (os : List Op) : (anydels acc os).length = os.length := by
  induction os generalizing acc with
  | nil => rfl
  | cons o os ih => simp [anydels, ih]

theorem hasnexts_length (os : List Op) : (hasnexts os).length = os.length := by
  induction os with
  | nil => rfl
  | cons o os ih => cases os with
    | nil => rfl
    | cons o2 os2 => simp [hasnexts] at ih ⊢; omega


def FLOOR : Nat := 21000

/-- Security-fee rate in basis points at height 0, cross-checked against the Rust constant. -/
def SEC_BPS : Nat := 4

/-- Security fee at the height-0 rate, computed on the gross input sum. -/
def secFee (sumIn : Nat) : Nat := SEC_BPS * sumIn / 10000

def lo16 (n : Nat) : Nat := n % 65536
def hi16 (n : Nat) : Nat := (n / 65536) % 65536


/-- Largest segment amount the builder accepts. -/
def A_MAX : Nat := 4294967295

/-- Amount carried by segment `i` for corpus value `a`; distinct per segment. -/
def amtOf (a i : Nat) : Nat := a + i

/-- The `INO[0]` column: the low 16-bit limb of each segment's amount. -/
def inoLos (a : Nat) (os : List Op) : List Nat :=
  (List.range os.length).map (fun i => lo16 (amtOf a i))

/-- The `INO[1]` column: the high 16-bit limb of each segment's amount. -/
def inoHis (a : Nat) (os : List Op) : List Nat :=
  (List.range os.length).map (fun i => hi16 (amtOf a i))

theorem inoLos_length (a : Nat) (os : List Op) : (inoLos a os).length = os.length := by
  simp [inoLos]

theorem inoHis_length (a : Nat) (os : List Op) : (inoHis a os).length = os.length := by
  simp [inoHis]

/-- The two limbs recompose the amount for any amount below 2^32. -/
theorem ino_limbs_recompose (a i : Nat) (h : amtOf a i ≤ A_MAX) :
    lo16 (amtOf a i) + 65536 * hi16 (amtOf a i) = amtOf a i := by
  simp only [lo16, hi16, A_MAX] at *
  omega

/-- Two-limb borrow subtraction `amount - FLOOR`; returns (dlo, dhi, cb1, cb2). -/
def floorBorrow (amount : Nat) : Nat × Nat × Nat × Nat :=
  let aLo := lo16 amount; let aHi := hi16 amount
  let flo := lo16 FLOOR;  let fhi := hi16 FLOOR
  let (dlo, b1) := if aLo ≥ flo then (aLo - flo, 0) else (aLo + 65536 - flo, 1)
  let (dhi, b2) := if aHi ≥ fhi + b1 then (aHi - fhi - b1, 0) else (aHi + 65536 - fhi - b1, 1)
  (dlo, dhi, b1, b2)

/-- Conservation borrow for a 1-in/1-out tx; returns (fee_lo, fee_hi, stored borrow `q + 64`). -/
def consBorrow (aIn aOut : Nat) : Nat × Nat × Nat :=
  let sec : Int := (secFee aIn : Int)
  let secLo : Int := (lo16 (secFee aIn) : Int)
  let fee : Int := (aIn : Int) - (aOut : Int) - sec
  let feeLo : Int := fee % 65536
  let feeHi : Int := (fee / 65536) % 65536
  let il : Int := (lo16 aIn : Int); let ol : Int := (lo16 aOut : Int)
  let q : Int := (il - ol - feeLo - secLo) / 65536
  (feeLo.toNat, feeHi.toNat, (q + 64).toNat)

/-- Amounts spanning the FLOOR boundary and the 16-bit limb boundary. -/
def floorCorpus : List Nat :=
  [0, 1, 20999, 21000, 21001, 30000, 65535, 65536, 65537, 100000, 4294967295] ++
  (List.range 16).map (fun i => 20990 + i)


/-- Consensus payload-length target, cross-checked by the Rust side. -/
def TARGET_PAYLOAD : Nat := 16744448
def TARGET_LOAD : Nat := 256

/-- Base-fee maximum-change denominator, cross-checked by the Rust side. -/
def CHANGE_DENOM : Nat := 8

/-- Byte-dominance threshold: payload length per unit of load. -/
def K_SEL : Nat := TARGET_PAYLOAD / TARGET_LOAD

/-- The `BFN_SEL` selector: the payload metric dominates. -/
def bfnSel (pl ld : Nat) : Bool := decide (pl ≥ K_SEL * ld)

/-- The used metric and its target, chosen by the dominant branch. -/
def bfnUsedTau (pl ld : Nat) : Nat × Nat :=
  if bfnSel pl ld then (pl, TARGET_PAYLOAD) else (ld, TARGET_LOAD)

/-- The `BFN_GE` flag: the used metric is at or above its target. -/
def bfnGe (pl ld : Nat) : Bool :=
  let (u, tau) := bfnUsedTau pl ld; decide (u ≥ tau)

/-- The `BFN_EQ` flag: the used metric is exactly at its target. -/
def bfnEq (pl ld : Nat) : Bool :=
  let (u, tau) := bfnUsedTau pl ld; decide (u = tau)

/-- Absolute difference between the used metric and its target. -/
def bfnAdiff (pl ld : Nat) : Nat :=
  let (u, tau) := bfnUsedTau pl ld; if u ≥ tau then u - tau else tau - u

/-- Quotient the witness carries; modelled only to express the domain guard. -/
def bfnDelta (bb pl ld : Nat) : Nat :=
  let (_, tau) := bfnUsedTau pl ld
  bb * bfnAdiff pl ld / (tau * CHANGE_DENOM)

/-- Comparator slack the witness range-checks, which must stay below 2^29. -/
def bfnSlack (pl ld : Nat) : Nat :=
  if bfnSel pl ld then pl - K_SEL * ld else K_SEL * ld - pl - 1

/-- True exactly where the base-fee-next witness exists. -/
def bfnInDomain (bb pl ld : Nat) : Bool :=
  decide (bb < 4294967296) && decide (pl < 536870912) && decide (ld < 16384) &&
  decide (bfnSlack pl ld < 536870912) && decide (bfnDelta bb pl ld < 4294967296)

/-- The `n` low bits of `v`, little-endian. -/
def bitsOfVal (v n : Nat) : List Bool :=
  (List.range n).map (fun k => (v >>> k) % 2 == 1)

theorem bitsOfVal_length (v n : Nat) : (bitsOfVal v n).length = n := by simp [bitsOfVal]

/-- At target, both `eq` and `ge` hold, so the derived `gt` is meaningful. -/
theorem bfnEq_imp_bfnGe (pl ld : Nat) : bfnEq pl ld = true → bfnGe pl ld = true := by
  simp only [bfnEq, bfnGe, bfnUsedTau]
  split <;> simp_all <;> omega

def bbCorpus : List Nat := [1, 2, 7, 8, 100, 65535, 65536, 4294967295]
def plCorpus : List Nat := [0, 1, TARGET_PAYLOAD - 1, TARGET_PAYLOAD, TARGET_PAYLOAD + 1, 536870911]
def ldCorpus : List Nat := [0, 1, TARGET_LOAD - 1, TARGET_LOAD, TARGET_LOAD + 1, 16383]

def main : IO Unit := do
  IO.println s!"FLOOR {FLOOR}"
  IO.println s!"SECBPS {SEC_BPS}"
  IO.println s!"TP {TARGET_PAYLOAD}"
  IO.println s!"TL {TARGET_LOAD}"
  IO.println s!"DEN {CHANGE_DENOM}"
  for bb in bbCorpus do
    for pl in plCorpus do
      for ld in ldCorpus do
        if bfnInDomain bb pl ld then
         IO.println s!"W {bb} {pl} {ld} {boolsStr (bitsOfVal pl 29)} {boolsStr (bitsOfVal ld 14)} \
{if bfnSel pl ld then 1 else 0} {if bfnGe pl ld then 1 else 0} {if bfnEq pl ld then 1 else 0}"
  for len in (List.range 8).map (· + 1) do
    for k in List.range (2 ^ len) do
      let ops := opsOfNat len k
      IO.println s!"G {opsStr ops} {boolsStr (derivedStxsw false ops)} {natsStr (txidx false 0 ops)} {boolsStr (dels ops)} {boolsStr (inss ops)} {boolsStr (prevdels false ops)} {boolsStr (outs ops)} {boolsStr (anydels false ops)} {boolsStr (prevouts false ops)} {boolsStr (hasnexts ops)} {boolsStr (stxews ops)} {boolsStr (isacts ops)} {boolsStr (offclass ops)}"
  for len in (List.range 3).map (· + 1) do
    for k in List.range (2 ^ len) do
      let ops := opsOfNat len k
      for a in floorCorpus do
        if amtOf a (len - 1) ≤ A_MAX then
          IO.println s!"N {opsStr ops} {a} {natsStr (inoLos a ops)} {natsStr (inoHis a ops)}"
  for a in floorCorpus do
    let (dlo, dhi, b1, b2) := floorBorrow a
    IO.println s!"F {a} {dlo} {dhi} {b1} {b2}"
  for aIn in floorCorpus do
    for aOut in floorCorpus do
      if aIn ≥ aOut + secFee aIn then
        let (fl, fh, fd) := consBorrow aIn aOut
        IO.println s!"C {aIn} {aOut} {fl} {fh} {fd} {lo16 (secFee aIn)} {hi16 (secFee aIn)}"
