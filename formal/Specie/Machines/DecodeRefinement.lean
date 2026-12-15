import Specie.Machines.CommitConversion
import Specie.Machines.LeafConversion
import Mathlib.Tactic

/-!
Connects the model's block decoder to the wire range checks (`WireRanges`).

`decodeChecked base` runs any structural parse `base` and rejects unless every decoded transaction's
amounts, owner/salt limbs and slots are in range, the checks `tx_wire::deserialize` performs
per input and output. The grammar stays abstract; the range gate is concrete, so
`wireRanges_of_decodeChecked` is a theorem rather than a premise. `decodeCheckedBody` also gates
matured slots, release slots and the transaction count. The tx count bound is a three-link
argument (parse loop, payload size, maximum payload) that `CountLinks` records as hypotheses.
Matured commitments come from the parent ring, not the wire, and are a separate obligation.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace Specie.Machines.DecodeRefinement

open Specie.Trace Specie.Machines.LockAuth Specie.Poseidon2 Specie.Machines.FieldCollision Specie.Protocol
open Specie.Machines.CommitConversion
open scoped Classical

/-- Every input and output of every transaction has in-range amount, canonical limbs and slot. -/
def TxRanges {Sig : Type} (txs : List (Tx Sig)) : Prop :=
  ∀ tx ∈ txs,
    (∀ inp ∈ tx.inputs, (0 ≤ inp.coin.amount ∧ inp.coin.amount ≤ 4294967295)
      ∧ (∀ i, Canon (inp.coin.owner i)) ∧ (∀ i, Canon (inp.coin.salt i)) ∧ inp.slot < 1073741824)
    ∧ (∀ o ∈ tx.outputs, (0 ≤ o.coin.amount ∧ o.coin.amount ≤ 4294967295)
      ∧ (∀ i, Canon (o.coin.owner i)) ∧ (∀ i, Canon (o.coin.salt i)) ∧ o.slot < 1073741824)

/-- The base decoder wrapped with rejection of transactions that fail `TxRanges`. -/
noncomputable def decodeChecked {Sig : Type}
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (rv : Nat) (words : List Word) :
    Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release) :=
  match base rv words with
  | some (cb, mat, txs, rel) => if TxRanges txs then some (cb, mat, txs, rel) else none
  | none => none

/-- A successful `decodeChecked` returns a transaction list satisfying `TxRanges`. -/
theorem txRanges_of_decodeChecked {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {txs : List (Tx Sig)} {rel : List Release}
    (h : decodeChecked base rv words = some (cb, mat, txs, rel)) : TxRanges txs := by
  unfold decodeChecked at h
  split at h
  · split at h
    · rename_i hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.2.1 ▸ hr
    · simp at h
  · simp at h

/-- `WireRanges` holds for a body whose transaction list `decodeChecked` returned. -/
theorem wireRanges_of_decodeChecked {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat} {rel : List Release}
    {b : Body Sig}
    (h : decodeChecked base rv words = some (cb, mat, b.txs, rel)) : WireRanges b := by
  have hr := txRanges_of_decodeChecked h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k tx htx inp hinp; exact ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).1
  · intro k tx htx o ho; exact ((hr tx (List.mem_of_getElem? htx)).2 o ho).1
  · intro k tx htx inp hinp; exact ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).2.1
  · intro k tx htx inp hinp; exact ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).2.2.1
  · intro k tx htx o ho; exact ((hr tx (List.mem_of_getElem? htx)).2 o ho).2.1
  · intro k tx htx o ho; exact ((hr tx (List.mem_of_getElem? htx)).2 o ho).2.2.1
  · intro k tx htx
    exact ⟨fun inp hinp => ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).2.2.2,
           fun o ho => ((hr tx (List.mem_of_getElem? htx)).2 o ho).2.2.2⟩


/-- Body-level range gate: tx ranges, matured and release slots, and the tx count. -/
structure BodyRanges {Sig : Type} (b : Body Sig) : Prop where
  txs : TxRanges b.txs
  matured_slots : ∀ m ∈ b.matured, m.2 < 1073741824
  release_slots : ∀ r ∈ b.releases, r.slot < 1073741824
  tx_count : b.txs.length < 2130706432
  release_gross : ∀ r ∈ b.releases, 0 ≤ r.gross ∧ r.gross ≤ 4294967295

/-- Every slot the op specs draw on is below the ring capacity, given `BodyRanges`. -/
theorem opSpecs_slots_lt {Sig : Type} {H : Prim} {b : Body Sig} (W : BodyRanges b) :
    ∀ s ∈ Specie.Protocol.ExecLink.opSpecs H b, s.slot < 1073741824 := by
  intro s hs
  simp only [Specie.Protocol.ExecLink.opSpecs, List.mem_append, List.mem_map, List.mem_flatMap] at hs
  rcases hs with (⟨m, hm, rfl⟩ | ⟨k, _, hks⟩) | ⟨r, hr, rfl⟩
  · exact W.matured_slots m hm
  · revert hks
    cases hb : b.txs[k]? with
    | none => intro hks; simp at hks
    | some tx =>
      intro hks
      have htx : tx ∈ b.txs := List.mem_of_getElem? hb
      simp only [Specie.Protocol.ExecLink.txSpecs, List.mem_append, List.mem_map] at hks
      rcases hks with (⟨inp, hinp, rfl⟩ | ⟨o, ho, rfl⟩) | hbr
      · exact ((W.txs tx htx).1 inp hinp).2.2.2
      · exact ((W.txs tx htx).2 o ho).2.2.2
      · cases hkind : tx.kind <;> rw [hkind] at hbr <;> simp at hbr <;>
          (try rcases hbr with rfl) <;> simp only <;> norm_num
  · exact W.release_slots r hr

/-- The transaction part of `BodyRanges` is `TxRanges`. -/
theorem txRanges_of_bodyRanges {Sig : Type} {b : Body Sig} (W : BodyRanges b) : TxRanges b.txs := W.txs

/-- Op-row words and right-hand components match the op specs, given `BodyRanges`. -/
theorem op_components_of_body_ranges {Sig : Type} {t : Trace} {P : Word → Word → Word}
    {segs h : Nat} {H : Prim} {b : Body Sig}
    (C : Specie.Machines.LiftCore.CanonCells t) (B : Specie.Machines.LiftCore.Bools t) (L : Specie.Layout.Layout segs h t.pp)
    (hPZ : P = PZ) (hP : H.P = P) (hT : 1 ≤ t.T)
    (W : BodyRanges b)
    (hmat : ∀ m ∈ b.matured, ∀ i, Canon (m.1 i))
    (hlink : Specie.Machines.OpDigest.opList t P (t.T - 1) = opTable H b)
    (hno : Specie.Machines.LeafConversion.NoLeafFieldCollision t H b) :
    (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length = (Specie.Protocol.ExecLink.opSpecs H b).length
    ∧ ∀ i (h1 : i < (Specie.Protocol.ExecLink.opRows t (t.T - 1)).length)
        (h2 : i < (Specie.Protocol.ExecLink.opSpecs H b).length),
        Specie.Machines.OpDigest.opWord t (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i]
            = Specie.Protocol.ExecLink.specWord (Specie.Protocol.ExecLink.opSpecs H b)[i]
        ∧ word t (Specie.Protocol.ExecLink.opRows t (t.T - 1))[i] 1018
            = (Specie.Protocol.ExecLink.opSpecs H b)[i].right :=
  Specie.Machines.LeafConversion.op_components_of_no_field_event C B L hPZ hP hT W.tx_count
    (opSpecs_slots_lt W) (fun r hr => (W.release_gross r hr).2) hmat hlink hno


/-- The gate a decoded body must pass: ranges, matured and release slots, and tx count. -/
def BodyGate {Sig : Type} (mat : List Nat) (txs : List (Tx Sig)) (rel : List Release) : Prop :=
  TxRanges txs ∧ (∀ s ∈ mat, s < 1073741824) ∧ (∀ r ∈ rel, r.slot < 1073741824)
    ∧ txs.length < 2130706432 ∧ (∀ r ∈ rel, 0 ≤ r.gross ∧ r.gross ≤ 4294967295)

/-- The base decoder wrapped with rejection of bodies failing `BodyGate`. -/
noncomputable def decodeCheckedBody {Sig : Type}
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release))
    (rv : Nat) (words : List Word) :
    Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release) :=
  match base rv words with
  | some (cb, mat, txs, rel) => if BodyGate mat txs rel then some (cb, mat, txs, rel) else none
  | none => none

theorem bodyGate_of_decodeCheckedBody {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {txs : List (Tx Sig)} {rel : List Release}
    (h : decodeCheckedBody base rv words = some (cb, mat, txs, rel)) : BodyGate mat txs rel := by
  unfold decodeCheckedBody at h
  split at h
  · split at h
    · rename_i hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.1 ▸ h.2.2.1 ▸ h.2.2.2 ▸ hr
    · simp at h
  · simp at h

theorem bodyRanges_of_decode {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {b : Body Sig}
    (h : decodeCheckedBody base rv words = some (cb, b.matured.map (·.2), b.txs, b.releases)) :
    BodyRanges b := by
  obtain ⟨ht, hm, hr, hn, hg⟩ := bodyGate_of_decodeCheckedBody h
  exact ⟨ht, fun m hmem => hm m.2 (List.mem_map_of_mem hmem), hr, hn, hg⟩

theorem wireRanges_of_decodeCheckedBody {Sig : Type}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat} {rel : List Release}
    {b : Body Sig}
    (h : decodeCheckedBody base rv words = some (cb, mat, b.txs, rel)) : WireRanges b := by
  have hr := (bodyGate_of_decodeCheckedBody h).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k tx htx inp hinp; exact ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).1
  · intro k tx htx o ho; exact ((hr tx (List.mem_of_getElem? htx)).2 o ho).1
  · intro k tx htx inp hinp; exact ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).2.1
  · intro k tx htx inp hinp; exact ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).2.2.1
  · intro k tx htx o ho; exact ((hr tx (List.mem_of_getElem? htx)).2 o ho).2.1
  · intro k tx htx o ho; exact ((hr tx (List.mem_of_getElem? htx)).2 o ho).2.2.1
  · intro k tx htx
    exact ⟨fun inp hinp => ((hr tx (List.mem_of_getElem? htx)).1 inp hinp).2.2.2,
           fun o ho => ((hr tx (List.mem_of_getElem? htx)).2 o ho).2.2.2⟩


structure SectionFacts {Sig : Type}
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)) : Prop where
  tx_ranges : ∀ rv words cb mat txs rel, base rv words = some (cb, mat, txs, rel) → TxRanges txs
  mat_slots : ∀ rv words cb mat txs rel, base rv words = some (cb, mat, txs, rel) →
    ∀ s ∈ mat, s < 1073741824
  rel_slots : ∀ rv words cb mat txs rel, base rv words = some (cb, mat, txs, rel) →
    ∀ r ∈ rel, r.slot < 1073741824

  rel_gross : ∀ rv words cb mat txs rel, base rv words = some (cb, mat, txs, rel) →
    ∀ r ∈ rel, 0 ≤ r.gross ∧ r.gross ≤ 4294967295

structure CountLinks {Sig : Type} (Q : Params) (H : Prim) (encBytes : List Word → Int)
    (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)) : Prop where
  count_le_enc : ∀ rv words cb mat txs rel, base rv words = some (cb, mat, txs, rel) →
    (txs.length : Int) ≤ encBytes words
  enc_eq_payload : ∀ words, encBytes words = H.payloadBytes words
  max_payload : Q.MAX_PAYLOAD = 33488896

theorem tx_count_of_links {Sig : Type} {Q : Params} {H : Prim} {encBytes : List Word → Int}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    (L : CountLinks Q H encBytes base)
    {rv : Nat} {words : List Word} {cb : List (Int × Word)} {mat : List Nat}
    {txs : List (Tx Sig)} {rel : List Release}
    (hdec : base rv words = some (cb, mat, txs, rel))
    (hsize : H.payloadBytes words ≤ Q.MAX_PAYLOAD) :
    txs.length < 2130706432 := by
  have h1 := L.count_le_enc rv words cb mat txs rel hdec
  have h2 := L.enc_eq_payload words
  have h3 := L.max_payload
  omega

theorem decodeCheckedBody_eq_base {Sig : Type} {Q : Params} {H : Prim} {encBytes : List Word → Int}
    {base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)}
    (S : SectionFacts base) (L : CountLinks Q H encBytes base)
    (rv : Nat) (words : List Word)
    (hsize : H.payloadBytes words ≤ Q.MAX_PAYLOAD) :
    decodeCheckedBody base rv words = base rv words := by
  cases hb : base rv words with
  | none => simp [decodeCheckedBody, hb]
  | some v =>
    obtain ⟨cb, mat, txs, rel⟩ := v
    have hg : BodyGate mat txs rel :=
      ⟨S.tx_ranges rv words cb mat txs rel hb,
       S.mat_slots rv words cb mat txs rel hb,
       S.rel_slots rv words cb mat txs rel hb,
       tx_count_of_links L hb hsize, S.rel_gross rv words cb mat txs rel hb⟩
    simp [decodeCheckedBody, hb, hg]


def zeroCoin : Coin := ⟨0, fun _ => 0, fun _ => 0⟩

def oneTx {Sig : Type} (s : Sig) : Tx Sig :=
  ⟨.spend, [⟨zeroCoin, 0, s⟩], [⟨zeroCoin, 0⟩], 0, 0⟩

theorem txRanges_oneTx {Sig : Type} (s : Sig) : TxRanges [oneTx s] := by
  have hz : ∀ (i : Fin 12), Canon ((fun _ : Fin 12 => (0 : Int)) i) := fun i => ⟨le_refl 0, by norm_num⟩
  intro tx htx
  simp only [List.mem_singleton] at htx
  subst htx
  constructor
  · intro inp hinp
    simp only [oneTx, List.mem_singleton] at hinp
    subst hinp
    simp only [zeroCoin]
    exact ⟨⟨le_refl 0, by norm_num⟩, hz, hz, by norm_num⟩
  · intro o ho
    simp only [oneTx, List.mem_singleton] at ho
    subst ho
    simp only [zeroCoin]
    exact ⟨⟨le_refl 0, by norm_num⟩, hz, hz, by norm_num⟩

theorem countLinks_inhabited {Sig : Type} (s : Sig) (Q : Params) (H : Prim)
    (hmax : Q.MAX_PAYLOAD = 33488896) (w0 : List Word) (hw0 : 1 ≤ H.payloadBytes w0) :
    ∃ (encBytes : List Word → Int)
      (base : Nat → List Word → Option (List (Int × Word) × List Nat × List (Tx Sig) × List Release)),
      CountLinks Q H encBytes base
      ∧ ∃ cb mat txs rel, base 0 w0 = some (cb, mat, txs, rel) ∧ txs ≠ [] ∧ TxRanges txs := by
  refine ⟨H.payloadBytes,
          fun _ words => if 1 ≤ H.payloadBytes words then some ([], [], [oneTx s], []) else none,
          ⟨?_, fun _ => rfl, hmax⟩, [], [], [oneTx s], [], ?_, by simp, txRanges_oneTx s⟩
  · intro rv words cb mat txs rel hb
    by_cases hw : 1 ≤ H.payloadBytes words
    · simp only [if_pos hw, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.2.2.1]
      simpa using hw
    · simp [hw] at hb
  · simp [hw0]

end Specie.Machines.DecodeRefinement
