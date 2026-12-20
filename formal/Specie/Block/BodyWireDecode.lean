import Specie.Block.CV2PayloadSpec
import Specie.Block.CollisionIntegration
import Mathlib.Tactic

/-!
Byte decode of the producer block body, returning CV2.Decoded.

A Lean model of the body decoder: little-endian reads, the emission prefix, coinbase pairs, and
the optional release and witness sections. From a successful decode it derives emission
redundancy (emission equals the coinbase sum), the release/witness count pairing, and exact
consumption (no trailing bytes). The tail sections are a parameter, delegated rather than
modelled in full, and emission redundancy is proved without any assumption on them.
DecodeCorrespondsToRust states agreement with the Rust production decoder; the Aeneas wire
attestation proves it for the translated Rust under the stated reader assumptions.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace Specie.Block.BodyWireDecode

open Specie.Protocol Specie.Machines.LockAuth Specie.CV2
open Classical

/-- Little-endian bytes to a natural number. -/
def leNat : BodyBytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- Take n bytes or fail if the input is short. -/
def take? (n : Nat) (bs : BodyBytes) : Option (BodyBytes × BodyBytes) :=
  if bs.length < n then none else some (bs.take n, bs.drop n)

/-- The matured slots, transactions, releases and witnesses decoded after the coinbase. -/
structure TailDecoded (Sig : Type) where
  maturedSlots : List Nat
  txs : List (Tx Sig)
  releases : List Release
  witnesses : List WireWitness

/-- Reads n coinbase pairs of amount and 48-byte owner, rejecting amounts above A_MAX. -/
def decodeCoinbase (wordOf : BodyBytes → Word) (aMax : Nat) :
    Nat → BodyBytes → Option (List (Int × Word) × BodyBytes)
  | 0,     bs => some ([], bs)
  | n + 1, bs =>
    match take? 8 bs with
    | none => none
    | some (ab, r1) =>
      if leNat ab > aMax then none
      else
        match take? 48 r1 with
        | none => none
        | some (ob, r2) =>
          match decodeCoinbase wordOf aMax n r2 with
          | none => none
          | some (cs, r3) => some (((leNat ab : Int), wordOf ob) :: cs, r3)

/-- Production `state_machine::MAXCB`. The emission prefix is capped at `MAXCB * A_MAX`;
    each coinbase amount is still capped at `A_MAX`. -/
def MAXCB : Nat := 2

/-- Emission prefix cap: production `(MAXCB as u64) * A_MAX`. -/
def emissionCap (aMax : Nat) : Nat := MAXCB * aMax

/-- Reads the emission prefix and coinbase; the remaining sections are the tail parameter.
    Emission is rejected above `emissionCap aMax`; each coinbase amount is rejected above `aMax`. -/
def decodeBody {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)) (bs : BodyBytes) :
    Option (Decoded Sig × BodyBytes) :=
  match take? 8 bs with
  | none => none
  | some (eb, r1) =>
    if leNat eb > emissionCap aMax then none
    else
      match take? 1 r1 with
      | none => none
      | some (nb, r2) =>
        -- spec: the batch decoder the fold calls enforces 1 <= n_cb <= MAXCB natively; the
        -- model mirrors it here so the correspondence covers the same accept set.
        if leNat nb = 0 ∨ MAXCB < leNat nb then none
        else
          match decodeCoinbase wordOf aMax (leNat nb) r2 with
          | none => none
          | some (cb, r3) =>
            if (leNat eb : Int) ≠ (cb.map (·.1)).sum then none
            else
              match tail r3 with
              | none => none
              | some (td, r4) =>
                some ({ emission := leNat eb, coinbase := cb, maturedSlots := td.maturedSlots,
                        txs := td.txs, releases := td.releases, witnesses := td.witnesses }, r4)


/-- A successful decode implies emission equals the coinbase sum, for any tail. -/
theorem decodeBody_emission_redundant {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)} {bs : BodyBytes}
    {d : Decoded Sig} {rest : BodyBytes}
    (h : decodeBody wordOf aMax tail bs = some (d, rest)) :
    (d.emission : Int) = (d.coinbase.map (·.1)).sum := by
  unfold decodeBody at h
  rcases ht : take? 8 bs with _ | p
  · simp [ht] at h
  · obtain ⟨eb, r1⟩ := p
    simp only [ht] at h
    by_cases he : leNat eb > emissionCap aMax
    · simp [if_pos he] at h
    · simp only [if_neg he] at h
      rcases hn : take? 1 r1 with _ | pn
      · simp [hn] at h
      · obtain ⟨nb, r2⟩ := pn
        simp only [hn] at h
        by_cases hnb : leNat nb = 0 ∨ MAXCB < leNat nb
        · simp [if_pos hnb] at h
        · simp only [if_neg hnb] at h
          rcases hc : decodeCoinbase wordOf aMax (leNat nb) r2 with _ | pc
          · simp [hc] at h
          · obtain ⟨cb, r3⟩ := pc
            simp only [hc] at h
            by_cases hs : (leNat eb : Int) ≠ (cb.map (·.1)).sum
            · simp [if_pos hs] at h
            · simp only [if_neg hs] at h
              rcases htl : tail r3 with _ | pt
              · simp [htl] at h
              · obtain ⟨td, r4⟩ := pt
                simp only [htl, Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.1]
                exact not_not.mp hs


/-- The decode succeeded and its projection is the body (identification assumed). -/
def BodyDecodedFrom {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)) (bs : BodyBytes)
    (d : Decoded Sig) (body : Body Sig) : Prop :=
  (∃ rest, decodeBody wordOf aMax tail bs = some (d, rest))
  ∧ d.projected = (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2),
                   body.txs, body.releases)

/-- Decoded emission equals the body's coinbase sum, under the assumed identification. -/
theorem decoded_emission_eq_body_coinbase_sum {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)} {bs : BodyBytes}
    {d : Decoded Sig} {body : Body Sig}
    (h : BodyDecodedFrom wordOf aMax tail bs d body) :
    (d.emission : Int) = (body.coinbase.map (·.amount)).sum := by
  obtain ⟨⟨rest, hd⟩, hproj⟩ := h
  have hcb : d.coinbase = body.coinbase.map (fun c => (c.amount, c.owner)) := by
    have := congrArg Prod.fst hproj
    simpa [Decoded.projected] using this
  rw [decodeBody_emission_redundant hd, hcb, List.map_map]
  rfl


/-- An optional section: absent at end of input, else parsed and required non-empty. -/
def sectionOpt {α : Type} (dec : BodyBytes → Option (List α × BodyBytes)) (bs : BodyBytes) :
    Option (List α × BodyBytes) :=
  if bs.isEmpty then some ([], bs)
  else
    match dec bs with
    | none => none
    | some (xs, rest) => if xs.isEmpty then none else some (xs, rest)

/-- The concrete tail, including the release/witness count check. -/
def fullTail {Sig : Type}
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes)) :
    BodyBytes → Option (TailDecoded Sig × BodyBytes) := fun bs =>
  match midDec bs with
  | none => none
  | some ((ms, txs), r1) =>
    match sectionOpt relDec r1 with
    | none => none
    | some (rs, r2) =>
      match sectionOpt witDec r2 with
      | none => none
      | some (ws, r3) =>
        if ws.length ≠ rs.length then none
        else some ({ maturedSlots := ms, txs := txs, releases := rs, witnesses := ws }, r3)

/-- The body decode instantiated with the concrete tail. -/
def decodeBodyFull {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes)) (bs : BodyBytes) :
    Option (Decoded Sig × BodyBytes) :=
  decodeBody wordOf aMax (fullTail midDec relDec witDec) bs

/-- The tail's output is the decoded record's last four components. -/
theorem decodeBody_tail_fields {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)} {bs : BodyBytes}
    {d : Decoded Sig} {rest : BodyBytes}
    (h : decodeBody wordOf aMax tail bs = some (d, rest)) :
    ∃ r3 td, tail r3 = some (td, rest) ∧ d.maturedSlots = td.maturedSlots ∧ d.txs = td.txs
      ∧ d.releases = td.releases ∧ d.witnesses = td.witnesses := by
  unfold decodeBody at h
  rcases ht : take? 8 bs with _ | p
  · simp [ht] at h
  · obtain ⟨eb, r1⟩ := p
    simp only [ht] at h
    by_cases he : leNat eb > emissionCap aMax
    · simp [if_pos he] at h
    · simp only [if_neg he] at h
      rcases hn : take? 1 r1 with _ | pn
      · simp [hn] at h
      · obtain ⟨nb, r2⟩ := pn
        simp only [hn] at h
        by_cases hnb : leNat nb = 0 ∨ MAXCB < leNat nb
        · simp [if_pos hnb] at h
        · simp only [if_neg hnb] at h
          rcases hc : decodeCoinbase wordOf aMax (leNat nb) r2 with _ | pc
          · simp [hc] at h
          · obtain ⟨cb, r3⟩ := pc
            simp only [hc] at h
            by_cases hs : (leNat eb : Int) ≠ (cb.map (·.1)).sum
            · simp [if_pos hs] at h
            · simp only [if_neg hs] at h
              rcases htl : tail r3 with _ | pt
              · simp [htl] at h
              · obtain ⟨td, r4⟩ := pt
                simp only [htl, Option.some.injEq, Prod.mk.injEq] at h
                exact ⟨r3, td, by rw [htl, h.2], by rw [← h.1], by rw [← h.1], by rw [← h.1],
                  by rw [← h.1]⟩

/-- The release/witness count pairing follows from a successful decode. -/
theorem decodeBodyFull_pairing {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes}
    (h : decodeBodyFull wordOf aMax midDec relDec witDec bs = some (d, rest)) :
    d.releases.length = d.witnesses.length := by
  obtain ⟨r3, td, htl, _, _, hrel, hwit⟩ := decodeBody_tail_fields (tail := fullTail midDec relDec witDec) h
  rw [hrel, hwit]
  unfold fullTail at htl
  rcases hm : midDec r3 with _ | pm
  · simp [hm] at htl
  · obtain ⟨⟨ms, txs⟩, r1⟩ := pm
    simp only [hm] at htl
    rcases hr : sectionOpt relDec r1 with _ | pr
    · simp [hr] at htl
    · obtain ⟨rs, r2⟩ := pr
      simp only [hr] at htl
      rcases hw : sectionOpt witDec r2 with _ | pw
      · simp [hw] at htl
      · obtain ⟨ws, r4⟩ := pw
        simp only [hw] at htl
        by_cases hc : ws.length ≠ rs.length
        · simp [if_pos hc] at htl
        · simp only [if_neg hc, Option.some.injEq, Prod.mk.injEq] at htl
          rw [← htl.1]
          exact (not_not.mp hc).symm

/-- Emission redundancy holds for the full decode. -/
theorem decodeBodyFull_emission_redundant {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes}
    (h : decodeBodyFull wordOf aMax midDec relDec witDec bs = some (d, rest)) :
    (d.emission : Int) = (d.coinbase.map (·.1)).sum :=
  decodeBody_emission_redundant h

/-- The pairing gives the leaf count the payload root needs. -/
theorem decodeBodyFull_payloadLeaves_length {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes} (E : LeafEnc Sig)
    (h : decodeBodyFull wordOf aMax midDec relDec witDec bs = some (d, rest)) :
    (payloadLeaves E d).length
      = (if d.coinbase.isEmpty then 0 else 1) + 1 + d.txs.length + d.releases.length :=
  payloadLeaves_length E d (decodeBodyFull_pairing h)

/-- The payload root is a function of the decoded body alone. -/
theorem decodeBodyFull_payloadRoot_determined {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes}
    (E : LeafEnc Sig) (mth : List (List Byte) → Word)
    (h : decodeBodyFull wordOf aMax midDec relDec witDec bs = some (d, rest)) :
    payloadRootOf E mth d = mth (payloadLeaves E d) := rfl


/-- A decoder's returned remainder is a suffix of its input. -/
def SuffixPreserving {α : Type} (f : BodyBytes → Option (α × BodyBytes)) : Prop :=
  ∀ bs x rest, f bs = some (x, rest) → ∃ pre, bs = pre ++ rest

theorem take?_suffix {n : Nat} {bs x rest : BodyBytes} (h : take? n bs = some (x, rest)) :
    ∃ pre, bs = pre ++ rest := by
  unfold take? at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨bs.take n, by rw [← h.2]; exact (List.take_append_drop n bs).symm⟩

theorem decodeCoinbase_suffix {wordOf : BodyBytes → Word} {aMax : Nat} :
    ∀ (n : Nat) {bs : BodyBytes} {cs : List (Int × Word)} {rest : BodyBytes},
      decodeCoinbase wordOf aMax n bs = some (cs, rest) → ∃ pre, bs = pre ++ rest := by
  intro n
  induction n with
  | zero =>
      intro bs cs rest h
      rw [decodeCoinbase] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], by rw [← h.2]; simp⟩
  | succ k ih =>
      intro bs cs rest h
      rw [decodeCoinbase] at h
      rcases ha : take? 8 bs with _ | pa
      · simp [ha] at h
      · obtain ⟨ab, r1⟩ := pa
        simp only [ha] at h
        by_cases hm : leNat ab > aMax
        · simp [if_pos hm] at h
        · simp only [if_neg hm] at h
          rcases ho : take? 48 r1 with _ | po
          · simp [ho] at h
          · obtain ⟨ob, r2⟩ := po
            simp only [ho] at h
            rcases hc : decodeCoinbase wordOf aMax k r2 with _ | pc
            · simp [hc] at h
            · obtain ⟨cs0, r3⟩ := pc
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨p1, e1⟩ := take?_suffix ha
              obtain ⟨p2, e2⟩ := take?_suffix ho
              obtain ⟨p3, e3⟩ := ih hc
              exact ⟨p1 ++ p2 ++ p3, by rw [← h.2] at *; rw [e1, e2, e3]; simp⟩

theorem sectionOpt_suffix {α : Type} {dec : BodyBytes → Option (List α × BodyBytes)}
    (hd : SuffixPreserving dec) : SuffixPreserving (sectionOpt dec) := by
  intro bs xs rest h
  unfold sectionOpt at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨[], by rw [← h.2]; simp⟩
  · rcases hdd : dec bs with _ | p
    · simp [hdd] at h
    · obtain ⟨xs0, r0⟩ := p
      simp only [hdd] at h
      split at h
      · exact absurd h (by simp)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact hd bs xs0 r0 hdd

theorem fullTail_suffix {Sig : Type}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    (hm : SuffixPreserving midDec) (hr : SuffixPreserving relDec) (hw : SuffixPreserving witDec) :
    SuffixPreserving (fullTail midDec relDec witDec) := by
  intro bs td rest h
  unfold fullTail at h
  rcases hmm : midDec bs with _ | pm
  · simp [hmm] at h
  · obtain ⟨⟨ms, txs⟩, r1⟩ := pm
    simp only [hmm] at h
    rcases hrr : sectionOpt relDec r1 with _ | pr
    · simp [hrr] at h
    · obtain ⟨rs, r2⟩ := pr
      simp only [hrr] at h
      rcases hww : sectionOpt witDec r2 with _ | pw
      · simp [hww] at h
      · obtain ⟨ws, r3⟩ := pw
        simp only [hww] at h
        split at h
        · exact absurd h (by simp)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨p1, e1⟩ := hm bs _ r1 hmm
          obtain ⟨p2, e2⟩ := sectionOpt_suffix hr r1 rs r2 hrr
          obtain ⟨p3, e3⟩ := sectionOpt_suffix hw r2 ws r3 hww
          exact ⟨p1 ++ p2 ++ p3, by rw [← h.2]; rw [e1, e2, e3]; simp⟩

theorem decodeBody_suffix {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)} (ht : SuffixPreserving tail) :
    SuffixPreserving (decodeBody wordOf aMax tail) := by
  intro bs d rest h
  unfold decodeBody at h
  rcases he : take? 8 bs with _ | pe
  · simp [he] at h
  · obtain ⟨eb, r1⟩ := pe
    simp only [he] at h
    by_cases hx : leNat eb > emissionCap aMax
    · simp [if_pos hx] at h
    · simp only [if_neg hx] at h
      rcases hn : take? 1 r1 with _ | pn
      · simp [hn] at h
      · obtain ⟨nb, r2⟩ := pn
        simp only [hn] at h
        by_cases hnb : leNat nb = 0 ∨ MAXCB < leNat nb
        · simp [if_pos hnb] at h
        · simp only [if_neg hnb] at h
          rcases hc : decodeCoinbase wordOf aMax (leNat nb) r2 with _ | pc
          · simp [hc] at h
          · obtain ⟨cb, r3⟩ := pc
            simp only [hc] at h
            by_cases hs : (leNat eb : Int) ≠ (cb.map (·.1)).sum
            · simp [if_pos hs] at h
            · simp only [if_neg hs] at h
              rcases htl : tail r3 with _ | pt
              · simp [htl] at h
              · obtain ⟨td, r4⟩ := pt
                simp only [htl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨p1, e1⟩ := take?_suffix he
                obtain ⟨p2, e2⟩ := take?_suffix hn
                obtain ⟨p3, e3⟩ := decodeCoinbase_suffix _ hc
                obtain ⟨p4, e4⟩ := ht r3 td r4 htl
                exact ⟨p1 ++ p2 ++ p3 ++ p4, by rw [← h.2]; rw [e1, e2, e3, e4]; simp⟩

/-- The body decode that also rejects a non-empty remainder. -/
def decodeBodyExact {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes)) (bs : BodyBytes) :
    Option (Decoded Sig) :=
  match decodeBodyFull wordOf aMax midDec relDec witDec bs with
  | some (d, []) => some d
  | _ => none

/-- A successful exact decode leaves no trailing bytes. -/
theorem decodeBodyExact_no_trailing {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig}
    (h : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    decodeBodyFull wordOf aMax midDec relDec witDec bs = some (d, []) := by
  unfold decodeBodyExact at h
  rcases hf : decodeBodyFull wordOf aMax midDec relDec witDec bs with _ | p
  · simp [hf] at h
  · obtain ⟨d0, r0⟩ := p
    cases r0 with
    | nil => simp only [hf, Option.some.injEq] at h; rw [← h]
    | cons a l => simp [hf] at h

theorem decodeBodyExact_empty_remainder {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig}
    (h : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    ∃ rest, decodeBodyFull wordOf aMax midDec relDec witDec bs = some (d, rest)
      ∧ rest = [] ∧ bs.length - rest.length = bs.length :=
  ⟨[], decodeBodyExact_no_trailing h, rfl, by simp⟩

/-- The decoder inverts a serializer, leaving the remainder untouched. -/
def DecoderRoundTrips {α : Type} (ser : α → BodyBytes)
    (f : BodyBytes → Option (α × BodyBytes)) : Prop :=
  ∀ bs x rest, f bs = some (x, rest) → bs = ser x ++ rest

/-- A round-tripping decoder is suffix-preserving. -/
theorem suffixPreserving_of_roundTrips {α : Type} {ser : α → BodyBytes}
    {f : BodyBytes → Option (α × BodyBytes)} (h : DecoderRoundTrips ser f) : SuffixPreserving f :=
  fun bs x rest hf => ⟨ser x, h bs x rest hf⟩

/-- A decoder that ignores its input and returns a fixed value with an empty remainder. -/
def discardDecoder {α : Type} (a : α) : BodyBytes → Option (α × BodyBytes) := fun _ => some (a, [])

/-- Suffix preservation is strictly weaker than round-tripping. -/
theorem strictly_weaker {α : Type} (a : α) (ser : α → BodyBytes) (hne : ser a ≠ []) :
    SuffixPreserving (discardDecoder a) ∧ ¬ DecoderRoundTrips ser (discardDecoder a) := by
  refine ⟨fun bs x rest h => ?_, fun h => ?_⟩
  · simp only [discardDecoder, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨bs, by rw [← h.2]; simp⟩
  ·
    have := h [] a [] rfl
    simp at this
    exact hne this


/-- Limb 0 carries the byte; the other limbs are zero. -/
def wordOfByte (b : Byte) : Word := fun i => if i.val = 0 then (b.toNat : Int) else 0

/-- The body's bytes as a list of model words. -/
def encodeBodyBytes (bs : BodyBytes) : List Word := bs.map wordOfByte

/-- Checked inverse of wordOfByte on one word. -/
noncomputable def byteOfWord? (w : Word) : Option Byte :=
  if (∀ i : Fin 12, i.val ≠ 0 → w i = 0) ∧ 0 ≤ w ⟨0, by omega⟩ ∧ w ⟨0, by omega⟩ < 256
  then some (UInt8.ofNat (w ⟨0, by omega⟩).toNat) else none

/-- Checked inverse of encodeBodyBytes on a word list. -/
noncomputable def decodeBodyBytes : List Word → Option BodyBytes
  | [] => some []
  | w :: ws =>
    match byteOfWord? w with
    | none => none
    | some b =>
      match decodeBodyBytes ws with
      | none => none
      | some r => some (b :: r)

theorem byteOfWord?_wordOfByte (b : Byte) : byteOfWord? (wordOfByte b) = some b := by
  have hlt : (b.toNat : Int) < 256 := by
    have := b.toNat_lt_size
    simp only [UInt8.size] at this
    omega
  unfold byteOfWord? wordOfByte
  rw [if_pos ⟨fun i hi => by simp [hi], by simp, by simpa using hlt⟩]
  simp

/-- The word encoding round-trips for every byte list. -/
theorem decodeBodyBytes_encodeBodyBytes (bs : BodyBytes) :
    decodeBodyBytes (encodeBodyBytes bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
      have henc : encodeBodyBytes (b :: t) = wordOfByte b :: encodeBodyBytes t := rfl
      rw [henc]
      show (match byteOfWord? (wordOfByte b) with
            | none => none
            | some b' =>
              match decodeBodyBytes (encodeBodyBytes t) with
              | none => none
              | some r => some (b' :: r)) = some (b :: t)
      rw [byteOfWord?_wordOfByte, ih]


/-- The prefix-decode base from a word representation. -/
noncomputable def baseOfBytes {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)) :
    Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release) :=
  fun _rv ws =>
    match decodeBodyBytes ws with
    | none => none
    | some bs =>
      match decodeBody wordOf aMax tail bs with
      | none => none
      | some (d, _) => some d.projected

/-- The base decodes an encoded input after a successful byte decode. -/
theorem baseOfBytes_decodes {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes} (rv : Nat)
    (hdec : decodeBody wordOf aMax tail bs = some (d, rest)) :
    baseOfBytes wordOf aMax tail rv (encodeBodyBytes bs) = some d.projected := by
  unfold baseOfBytes
  simp only [decodeBodyBytes_encodeBodyBytes, hdec]

/-- The decode identity constructed from the prefix decode. -/
noncomputable def decodeIdentOfBytes {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes} (rv : Nat)
    (hdec : decodeBody wordOf aMax tail bs = some (d, rest)) :
    CV2.DecodeIdent (baseOfBytes wordOf aMax tail) encodeBodyBytes rv bs (encodeBodyBytes bs) d :=
  { words_eq := rfl, base_decodes := baseOfBytes_decodes rv hdec }


/-- The base built from the checked word representation and the exact decoder. -/
noncomputable def baseOfBytesExact {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes)) :
    Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release) :=
  fun _rv ws =>
    match decodeBodyBytes ws with
    | none => none
    | some bs =>
      match decodeBodyExact wordOf aMax midDec relDec witDec bs with
      | none => none
      | some d => some d.projected

/-- The exact-decoder base decodes an encoded input. -/
theorem baseOfBytesExact_decodes {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} (rv : Nat)
    (hdec : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    baseOfBytesExact wordOf aMax midDec relDec witDec rv (encodeBodyBytes bs) = some d.projected := by
  unfold baseOfBytesExact
  simp only [decodeBodyBytes_encodeBodyBytes, hdec]

/-- The decode identity constructed at the exact decoder. -/
noncomputable def decodeIdentOfBytesExact {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} (rv : Nat)
    (hdec : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    CV2.DecodeIdent (baseOfBytesExact wordOf aMax midDec relDec witDec) encodeBodyBytes rv bs
      (encodeBodyBytes bs) d :=
  { words_eq := rfl, base_decodes := baseOfBytesExact_decodes rv hdec }

/-- The exact decoder carries emission, pairing and exact-consumption facts. -/
theorem baseOfBytesExact_carries {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig}
    (hdec : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    (d.emission : Int) = (d.coinbase.map (·.1)).sum
    ∧ d.releases.length = d.witnesses.length
    ∧ decodeBodyFull wordOf aMax midDec relDec witDec bs = some (d, []) :=
  ⟨decodeBodyFull_emission_redundant (decodeBodyExact_no_trailing hdec),
   decodeBodyFull_pairing (decodeBodyExact_no_trailing hdec),
   decodeBodyExact_no_trailing hdec⟩


/-- Virtual size of a transaction from version and input/output counts. -/
def vsizeOf (version nIn nOut : Nat) : Int :=
  19 + (if version = 2 then 156 else if version = 3 then 200 else 0)
     + 7300 * (nIn : Int) + 104 * (nOut : Int)

/-- Payload virtual bytes of a decoded body, count-determined. -/
def payloadVbytesOf {Sig : Type} (d : Decoded Sig) : Int :=
  13 + 56 * (d.coinbase.length : Int)
     + (d.txs.map (fun t => vsizeOf t.kind.version t.inputs.length t.outputs.length)).sum
     + 152 * (d.releases.length : Int)

/-- The payload adapter built from one decode of the bytes. -/
noncomputable def payloadOf {Sig : Type} (E : CV2.LeafEnc Sig) (mth : List (List Byte) → Word)
    (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes)) (bs : BodyBytes) :
    Option (Word × Int × Int) :=
  match decodeBodyExact wordOf aMax midDec relDec witDec bs with
  | none => none
  | some d => some (CV2.payloadRootOf E mth d, (bs.length : Int), payloadVbytesOf d)

/-- The payload components on an input that decoded. -/
theorem payloadOf_eq {Sig : Type} {E : CV2.LeafEnc Sig} {mth : List (List Byte) → Word}
    {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig}
    (hdec : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    payloadOf E mth wordOf aMax midDec relDec witDec bs
      = some (mth (CV2.payloadLeaves E d), (bs.length : Int), payloadVbytesOf d) := by
  unfold payloadOf
  simp only [hdec]
  rfl

theorem payloadVbytesOf_at_single_release_shape {Sig : Type} (d : Decoded Sig)
    (hcb : d.coinbase = []) (htx : d.txs = []) (hrel : d.releases.length = 1) :
    payloadVbytesOf d = 13 + 152 := by
  simp only [payloadVbytesOf, hcb, htx, hrel, List.length_nil, List.map_nil, List.sum_nil]
  norm_num


/-- The decode's projection equals the body, derived from the decode identity. -/
theorem projected_eq_body_of_decodeIdent {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {toWords : BodyBytes → List Word} {rv : Nat} {bytes : BodyBytes} {words : List Word}
    {d : Decoded Sig} {body : Body Sig}
    (I : CV2.DecodeIdent base toWords rv bytes words d)
    (hparses : Specie.Block.CollisionIntegration.decodeCheckedWire base rv words
      = some (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2),
              body.txs, body.releases)) :
    d.projected = (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2),
                   body.txs, body.releases) := by
  unfold Specie.Block.CollisionIntegration.decodeCheckedWire at hparses
  rw [I.base_decodes] at hparses
  unfold Decoded.projected
  dsimp only at hparses
  split at hparses
  · first | (simp only [Option.some.injEq] at hparses; exact hparses) | (injection hparses with h; exact h)
  · exact absurd hparses (by simp)

/-- The same projection equality for the body-gated decoder. -/
theorem projected_eq_body_of_decodeIdent_body {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {toWords : BodyBytes → List Word} {rv : Nat} {bytes : BodyBytes} {words : List Word}
    {d : Decoded Sig} {cb : List (Int × Word)} {mat : List Nat} {txs : List (Tx Sig)}
    {rel : List Release}
    (I : CV2.DecodeIdent base toWords rv bytes words d)
    (hparses : Specie.Machines.DecodeRefinement.decodeCheckedBody base rv words = some (cb, mat, txs, rel)) :
    d.projected = (cb, mat, txs, rel) := by
  unfold Specie.Machines.DecodeRefinement.decodeCheckedBody at hparses
  rw [I.base_decodes] at hparses
  unfold Decoded.projected
  dsimp only at hparses
  split at hparses
  · first | (simp only [Option.some.injEq] at hparses; exact hparses) | (injection hparses with h; exact h)
  · exact absurd hparses (by simp)

/-- BodyDecodedFrom holds without assuming the identification. -/
theorem bodyDecodedFrom_derived {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {toWords : BodyBytes → List Word} {rv : Nat} {bytes : BodyBytes} {words : List Word}
    {d : Decoded Sig} {body : Body Sig} {rest : BodyBytes}
    (hdec : decodeBody wordOf aMax tail bytes = some (d, rest))
    (I : CV2.DecodeIdent base toWords rv bytes words d)
    (hparses : Specie.Block.CollisionIntegration.decodeCheckedWire base rv words
      = some (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2),
              body.txs, body.releases)) :
    BodyDecodedFrom wordOf aMax tail bytes d body :=
  ⟨⟨rest, hdec⟩, projected_eq_body_of_decodeIdent I hparses⟩

/-- Emission equals the body's coinbase sum, identification derived. -/
theorem emission_eq_body_coinbase_sum_derived {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {toWords : BodyBytes → List Word} {rv : Nat} {bytes : BodyBytes} {words : List Word}
    {d : Decoded Sig} {body : Body Sig} {rest : BodyBytes}
    (hdec : decodeBody wordOf aMax tail bytes = some (d, rest))
    (I : CV2.DecodeIdent base toWords rv bytes words d)
    (hparses : Specie.Block.CollisionIntegration.decodeCheckedWire base rv words
      = some (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2),
              body.txs, body.releases)) :
    (d.emission : Int) = (body.coinbase.map (·.amount)).sum :=
  decoded_emission_eq_body_coinbase_sum (bodyDecodedFrom_derived hdec I hparses)

/-- The witness-count pairing holds at the body's own decode. -/
theorem pairing_at_body_derived {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {toWords : BodyBytes → List Word} {rv : Nat} {bytes : BodyBytes} {words : List Word}
    {d : Decoded Sig} {body : Body Sig} {rest : BodyBytes}
    (hdec : decodeBodyFull wordOf aMax midDec relDec witDec bytes = some (d, rest))
    (I : CV2.DecodeIdent base toWords rv bytes words d)
    (hparses : Specie.Block.CollisionIntegration.decodeCheckedWire base rv words
      = some (body.coinbase.map (fun c => (c.amount, c.owner)), body.matured.map (·.2),
              body.txs, body.releases)) :
    d.releases.length = d.witnesses.length ∧ d.releases = body.releases := by
  refine ⟨decodeBodyFull_pairing hdec, ?_⟩
  have hp := projected_eq_body_of_decodeIdent I hparses
  simpa [Decoded.projected] using congrArg (fun t => t.2.2.2) hp

/-- Emission redundancy and pairing survive the exactness check. -/
theorem decodeBodyExact_emission_and_pairing {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig}
    (h : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    (d.emission : Int) = (d.coinbase.map (·.1)).sum ∧ d.releases.length = d.witnesses.length :=
  ⟨decodeBodyFull_emission_redundant (decodeBodyExact_no_trailing h),
   decodeBodyFull_pairing (decodeBodyExact_no_trailing h)⟩


/-- Decodes a word list to its exact-decoded body through the checked representation. -/
noncomputable def decodeWords {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes)) (ws : List Word) :
    Option (Decoded Sig × BodyBytes) :=
  match decodeBodyBytes ws with
  | none => none
  | some bs =>
    match decodeBodyExact wordOf aMax midDec relDec witDec bs with
    | none => none
    | some d => some (d, bs)

theorem decodeWords_encode {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig}
    (hdec : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    decodeWords wordOf aMax midDec relDec witDec (encodeBodyBytes bs) = some (d, bs) := by
  unfold decodeWords
  simp only [decodeBodyBytes_encodeBodyBytes, hdec]

/-- The payload root: hash of the decoded leaf projection. -/
noncomputable def payloadRootW {Sig : Type} (E : CV2.LeafEnc Sig) (mth : List (List Byte) → Word)
    (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes))
    (fallback : Word) (ws : List Word) : Word :=
  match decodeWords wordOf aMax midDec relDec witDec ws with
  | none => fallback
  | some (d, _) => CV2.payloadRootOf E mth d

/-- The recovered raw byte length of the payload. -/
noncomputable def payloadBytesW {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes))
    (fallback : Int) (ws : List Word) : Int :=
  match decodeWords wordOf aMax midDec relDec witDec ws with
  | none => fallback
  | some (_, bs) => (bs.length : Int)

/-- Production's count-determined payload occupancy. -/
noncomputable def payloadLenW {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes))
    (fallback : Int) (ws : List Word) : Int :=
  match decodeWords wordOf aMax midDec relDec witDec ws with
  | none => fallback
  | some (d, _) => payloadVbytesOf d

/-- Replaces the three payload fields of Prim and preserves all others. -/
noncomputable def withPayload {Sig : Type} (H : Prim) (E : CV2.LeafEnc Sig)
    (mth : List (List Byte) → Word) (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes))
    (fbRoot : Word) (fbBytes fbLen : Int) : Prim :=
  { H with
    payloadRoot := payloadRootW E mth wordOf aMax midDec relDec witDec fbRoot,
    payloadBytes := payloadBytesW wordOf aMax midDec relDec witDec fbBytes,
    payloadLen := payloadLenW wordOf aMax midDec relDec witDec fbLen }

/-- The three payload equations hold on a successfully decoded input. -/
theorem withPayload_eqs {Sig : Type} {H : Prim} {E : CV2.LeafEnc Sig} {mth : List (List Byte) → Word}
    {wordOf : BodyBytes → Word} {aMax : Nat}
    {midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes)}
    {relDec : BodyBytes → Option (List Release × BodyBytes)}
    {witDec : BodyBytes → Option (List WireWitness × BodyBytes)}
    {fbRoot : Word} {fbBytes fbLen : Int} {bs : BodyBytes} {d : Decoded Sig}
    (hdec : decodeBodyExact wordOf aMax midDec relDec witDec bs = some d) :
    (withPayload H E mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen).payloadRoot
        (encodeBodyBytes bs) = mth (CV2.payloadLeaves E d)
  ∧ (withPayload H E mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen).payloadBytes
        (encodeBodyBytes bs) = (bs.length : Int)
  ∧ (withPayload H E mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen).payloadLen
        (encodeBodyBytes bs) = payloadVbytesOf d := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [withPayload, payloadRootW, payloadBytesW, payloadLenW,
               decodeWords_encode hdec, CV2.payloadRootOf]

/-- Every other Prim field is untouched by withPayload. -/
theorem withPayload_preserves {Sig : Type} (H : Prim) (E : CV2.LeafEnc Sig)
    (mth : List (List Byte) → Word) (wordOf : BodyBytes → Word) (aMax : Nat)
    (midDec : BodyBytes → Option ((List Nat × List (Tx Sig)) × BodyBytes))
    (relDec : BodyBytes → Option (List Release × BodyBytes))
    (witDec : BodyBytes → Option (List WireWitness × BodyBytes))
    (fbRoot : Word) (fbBytes fbLen : Int) :
    (withPayload H E mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen).P = H.P
  ∧ (withPayload H E mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen).vsize = H.vsize
  ∧ (withPayload H E mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen).treeRoot = H.treeRoot
  ∧ (withPayload H E mth wordOf aMax midDec relDec witDec fbRoot fbBytes fbLen).emission = H.emission :=
  ⟨rfl, rfl, rfl, rfl⟩


/-- Whenever the Rust decoder accepts a body, this decoder returns the same six components. -/
def DecodeCorrespondsToRust {Sig : Type} (wordOf : BodyBytes → Word) (aMax : Nat)
    (tail : BodyBytes → Option (TailDecoded Sig × BodyBytes))
    (rustDecode : BodyBytes → Option (Decoded Sig × BodyBytes)) : Prop :=
  ∀ bs d rest, rustDecode bs = some (d, rest) → decodeBody wordOf aMax tail bs = some (d, rest)

/-- Emission redundancy holds for any body the Rust decoder accepts. -/
theorem emission_redundant_of_rust_decode {Sig : Type} {wordOf : BodyBytes → Word} {aMax : Nat}
    {tail : BodyBytes → Option (TailDecoded Sig × BodyBytes)}
    {rustDecode : BodyBytes → Option (Decoded Sig × BodyBytes)}
    {bs : BodyBytes} {d : Decoded Sig} {rest : BodyBytes}
    (corr : DecodeCorrespondsToRust wordOf aMax tail rustDecode)
    (h : rustDecode bs = some (d, rest)) :
    (d.emission : Int) = (d.coinbase.map (·.1)).sum :=
  decodeBody_emission_redundant (corr bs d rest h)

end Specie.Block.BodyWireDecode
