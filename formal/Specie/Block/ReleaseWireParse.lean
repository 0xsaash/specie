import Specie.Block.BridgeAccept
import Specie.Machines.BridgeShape
import Mathlib.Tactic
/-!
Byte-level model of the bridge release section of a block and what a successful parse gives.
The section is a `u32` count capped at `MAX_BRIDGE_PROOFS` (K), followed by that many placed
156-byte release records whose wire amount is the gross. Proves that every parsed record's gross
is within the amount cap, so a successful parse supplies `ReleasesGrossBounded` without any
foreign-proof verification or registration record. Agreement of the production parser with
this model, and canonical word decoding, are stated as explicit correspondence obligations.
-/

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Specie.Block.ReleaseWireParse

open Specie.Protocol Specie.Machines.LockAuth Specie.Block.BridgeAccept

/-- A wire byte. -/
abbrev Byte := UInt8
abbrev Bytes := List Byte

-- spec: def:relayedextra
/-- The wire cap on releases per block: K, the same pinned constant, not a second copy. -/
abbrev MAX_BRIDGE_PROOFS : Nat := Specie.Machines.BridgeShape.MAX_BRIDGE_PROOFS

/-- Little-endian byte list to `Nat`, as the production cursor reads `u32` and `u64`. -/
def leNat : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- Takes `n` bytes, or fails if the input is short. -/
def take? (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if bs.length < n then none else some (bs.take n, bs.drop n)

/-- A placed wire release: gross amount, destination, nullifier and slot. -/
structure PlacedRecord where
  chain : Word
  amount : Int
  dest : Word
  nf : Word
  slot : Nat

def PlacedRecord.withFee (w : PlacedRecord) (fee : Int → Int) : Release :=
  { chain := w.chain, nf := w.nf, dest := w.dest, slot := w.slot,
    gross := w.amount, net := w.amount - fee w.amount }

def PlacedRecord.atHeight (w : PlacedRecord) (Q : Params) (H : Prim) (height : Int) : Release :=
  w.withFee (releaseFee Q H height)

/-- Parses the common 156-byte placed-record layout against a caller-supplied amount cap. -/
def parseRelease (wordOf : Bytes → Word) (Q : Params) (amountCap : Int) (bs : Bytes) : Option (PlacedRecord × Bytes) :=
  match take? 48 bs with
  | none => none
  | some (cb, r1) =>
    match take? 8 r1 with
    | none => none
    | some (nb, r2) =>
      if (leNat nb : Int) > amountCap then none
      else
        match take? 48 r2 with
        | none => none
        | some (db, r3) =>
          match take? 48 r3 with
          | none => none
          | some (nfb, r4) =>
            match take? 4 r4 with
            | none => none
            | some (ib, r5) =>
              if leNat ib ≥ Q.CAPACITY then none
              else some ({ chain := wordOf cb, nf := wordOf nfb, amount := (leNat nb : Int),
                           dest := wordOf db, slot := leNat ib }, r5)

/-- Parses `n` releases in sequence. -/
def parseReleases (wordOf : Bytes → Word) (Q : Params) (amountCap : Int) : Nat → Bytes → Option (List PlacedRecord × Bytes)
  | 0,     bs => some ([], bs)
  | n + 1, bs =>
    match parseRelease wordOf Q amountCap bs with
    | none => none
    | some (r, rest) =>
      match parseReleases wordOf Q amountCap n rest with
      | none => none
      | some (rs, rest') => some (r :: rs, rest')

/-- Parses the section: a `u32` count capped at `MAX_BRIDGE_PROOFS`, then that many releases. -/
def parseReleaseSection (wordOf : Bytes → Word) (Q : Params) (amountCap : Int) (bs : Bytes) :
    Option (List PlacedRecord × Bytes) :=
  match take? 4 bs with
  | none => none
  | some (nb, r) => if leNat nb > MAX_BRIDGE_PROOFS then none
                    else parseReleases wordOf Q amountCap (leNat nb) r


/-- A successfully parsed release has its amount within the cap. -/
theorem parseRelease_bound {wordOf : Bytes → Word} {Q : Params} {amountCap : Int} {bs : Bytes} {r : PlacedRecord} {rest : Bytes}
    (h : parseRelease wordOf Q amountCap bs = some (r, rest)) : r.amount ≤ amountCap := by
  unfold parseRelease at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rename_i nb r2 hnb
      split at h
      · exact absurd h (by simp)
      · rename_i hle
        have hb : (leNat nb : Int) ≤ amountCap := by omega
        split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · split at h
            · exact absurd h (by simp)
            · split at h
              · exact absurd h (by simp)
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.1]
                exact hb

/-- The amount bound holds for every release the sequence parse returns. -/
theorem parseReleases_bound {wordOf : Bytes → Word} {Q : Params} {amountCap : Int} (n : Nat) :
    ∀ {bs : Bytes} {rs : List PlacedRecord} {rest : Bytes},
      parseReleases wordOf Q amountCap n bs = some (rs, rest) → ∀ r ∈ rs, r.amount ≤ amountCap := by
  induction n with
  | zero =>
      intro bs rs rest h
      rw [parseReleases] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; simp
  | succ k ih =>
      intro bs rs rest h
      rw [parseReleases] at h
      rcases hpr : parseRelease wordOf Q amountCap bs with _ | p
      · simp [hpr] at h
      · obtain ⟨r0, rest0⟩ := p
        simp only [hpr] at h
        rcases hps : parseReleases wordOf Q amountCap k rest0 with _ | p2
        · simp [hps] at h
        · obtain ⟨rs0, rest1⟩ := p2
          simp only [hps, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact parseRelease_bound hpr
          · exact ih hps x hx'

/-- The amount bound holds for every release of a successfully parsed section. -/
theorem parseReleaseSection_bound {wordOf : Bytes → Word} {Q : Params} {amountCap : Int} {bs : Bytes}
    {rs : List PlacedRecord} {rest : Bytes} (h : parseReleaseSection wordOf Q amountCap bs = some (rs, rest)) :
    ∀ r ∈ rs, r.amount ≤ amountCap := by
  unfold parseReleaseSection at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · exact parseReleases_bound _ h

theorem parseReleaseSection_count {wordOf : Bytes → Word} {Q : Params} {amountCap : Int} {bs : Bytes}
    {rs : List PlacedRecord} {rest : Bytes} (h : parseReleaseSection wordOf Q amountCap bs = some (rs, rest)) :
    rs.length ≤ MAX_BRIDGE_PROOFS := by
  have len : ∀ (n : Nat) {b : Bytes} {l : List PlacedRecord} {rr : Bytes},
      parseReleases wordOf Q amountCap n b = some (l, rr) → l.length = n := by
    intro n
    induction n with
    | zero =>
        intro b l rr hh
        rw [parseReleases] at hh
        simp only [Option.some.injEq, Prod.mk.injEq] at hh
        rw [← hh.1]; rfl
    | succ k ih =>
        intro b l rr hh
        rw [parseReleases] at hh
        rcases hpr : parseRelease wordOf Q amountCap b with _ | p
        · simp [hpr] at hh
        · obtain ⟨r0, rest0⟩ := p
          simp only [hpr] at hh
          rcases hps : parseReleases wordOf Q amountCap k rest0 with _ | p2
          · simp [hps] at hh
          · obtain ⟨rs0, rest1⟩ := p2
            simp only [hps, Option.some.injEq, Prod.mk.injEq] at hh
            rw [← hh.1, List.length_cons, ih hps]
  unfold parseReleaseSection at h
  rcases ht : take? 4 bs with _ | p
  · simp [ht] at h
  · obtain ⟨nb, r⟩ := p
    simp only [ht] at h
    by_cases hc : leNat nb > MAX_BRIDGE_PROOFS
    · simp [if_pos hc] at h
    · simp only [if_neg hc] at h
      rw [len _ h]; omega

/-- Releases from parsed gross records; the net is derived at the inclusion height. -/
def materialize (records : List PlacedRecord) (Q : Params) (H : Prim) (height : Int) : List Release :=
  records.map (fun w => w.atHeight Q H height)

def ReleasesParsedFrom {Sig : Type} (wordOf : Bytes → Word) (Q : Params) (H : Prim)
    (height : Int) (bs : Bytes) (body : Body Sig) : Prop :=
  ∃ ws rest, parseReleaseSection wordOf Q Q.MAX_RELEASE_AMOUNT bs = some (ws, rest) ∧
    body.releases = materialize ws Q H height

theorem releasesGrossBounded_of_parse {Sig : Type} {wordOf : Bytes → Word} {Q : Params} {H : Prim}
    {height : Int} {bs : Bytes} {body : Body Sig} (hcap : Q.MAX_RELEASE_AMOUNT ≤ Q.A_MAX)
    (h : ReleasesParsedFrom wordOf Q H height bs body) : ReleasesGrossBounded Q body := by
  obtain ⟨ws, rest, hp, he⟩ := h
  intro r hr
  rw [he] at hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
  exact le_trans (parseReleaseSection_bound hp w hw) hcap

/-- Obligation: production parser acceptance implies this parse, with the same records and rest. -/
def ParseCorrespondsToRust (wordOf : Bytes → Word) (Q : Params)
    (rustParse : Bytes → Option (List PlacedRecord × Bytes)) : Prop :=
  ∀ bs ws rest, rustParse bs = some (ws, rest) →
    parseReleaseSection wordOf Q Q.MAX_RELEASE_AMOUNT bs = some (ws, rest)

theorem releasesGrossBounded_of_rust_parse {Sig : Type} {wordOf : Bytes → Word} {Q : Params} {H : Prim}
    {height : Int} {rustParse : Bytes → Option (List PlacedRecord × Bytes)} {bs rest : Bytes}
    {ws : List PlacedRecord} {body : Body Sig} (corr : ParseCorrespondsToRust wordOf Q rustParse)
    (hcap : Q.MAX_RELEASE_AMOUNT ≤ Q.A_MAX) (hp : rustParse bs = some (ws, rest))
    (hr : body.releases = materialize ws Q H height) : ReleasesGrossBounded Q body :=
  releasesGrossBounded_of_parse hcap ⟨ws, rest, corr bs ws rest hp, hr⟩

end Specie.Block.ReleaseWireParse
