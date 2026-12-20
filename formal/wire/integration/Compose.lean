import Aeneas
import Specie.Block.BodyWireDecode
import FullV2W.Canon
import FullV2W.Decoder
import FullV2W.Invert

/-!
Definitions the decoder composition is stated in.
They cover acceptance by the translated decoder (`producer_body_v2_rec`), the shape of an accepted
body before the tail, and the two named assumptions about the tail.
The tail parsers are axioms in the translation, so the correspondence is conditional: it holds
for every `tail` that agrees with the Rust's tail components where the coinbase leaves the cursor
(`TailAgrees`). Everything before the tail is proved outright.
Acceptance is stated forward from `Accepts`, not as a `dspec` over the whole decoder, because a
`dspec` would silently assume the opaque tail parsers never fail.
-/

namespace Specie.AeneasWire
open Aeneas Aeneas.Std Result
open specie_prover

/-- The component tuple the tail yields. -/
abbrev TailTuple := (List Std.U32) × (List tx_wire.WireTx) × (List tx_wire.WireReleaseGross)
  × (List tx_wire.WireBatchWitness)

/-- The translated decoder accepts `b` and returns these components. -/
def Accepts (b : Slice Std.U8) (e : Std.U64) (cb : alloc.vec.Vec CbPair)
    (m : alloc.vec.Vec Std.U32) (tx : alloc.vec.Vec tx_wire.WireTx)
    (r : alloc.vec.Vec tx_wire.WireReleaseGross)
    (w : alloc.vec.Vec tx_wire.WireBatchWitness) : Prop :=
  (tx_wire.producer_body_batch_v2_rec b).match = .ok (some (e, cb, m, tx, r, w))

/-- Where the coinbase leaves the cursor: 8 emission bytes, 1 count byte, 56 per item. -/
abbrev tailStart (cb : alloc.vec.Vec CbPair) : Nat := 9 + 56 * cb.val.length

/-- Assumption 1 of 2: the model's `tailOf` agrees with production's tail. -/
def TailAgrees (tailOf : List Std.U8 → Option (TailTuple × List Std.U8)) : Prop :=
  ∀ b e cb m tx r w, Accepts b e cb m tx r w →
    tailOf (b.val.drop (tailStart cb)) = some ((m.val, tx.val, r.val, w.val), [])

/-- Assumption 2 of 2: the tail components depend only on the bytes the coinbase leaves. -/
def TailLocal : Prop :=
  ∀ b₁ e₁ cb₁ m₁ t₁ r₁ w₁ b₂ e₂ cb₂ m₂ t₂ r₂ w₂,
    Accepts b₁ e₁ cb₁ m₁ t₁ r₁ w₁ → Accepts b₂ e₂ cb₂ m₂ t₂ r₂ w₂ →
    b₁.val.drop (tailStart cb₁) = b₂.val.drop (tailStart cb₂) →
    ((m₁.val, t₁.val, r₁.val, w₁.val) : TailTuple) = (m₂.val, t₂.val, r₂.val, w₂.val)

/-- Given `TailLocal`, some `tailOf` satisfies `TailAgrees`, so it is not vacuous. -/
theorem tailAgrees_satisfiable_of_local (hloc : TailLocal) : ∃ tailOf, TailAgrees tailOf := by
  classical
  refine ⟨fun t => if h : ∃ v : TailTuple, ∃ b e cb m tx r w,
                     Accepts b e cb m tx r w
                     ∧ b.val.drop (tailStart cb) = t
                     ∧ ((m.val, tx.val, r.val, w.val) : TailTuple) = v
                   then some (h.choose, []) else none, ?_⟩
  intro b e cb m tx r w hacc
  dsimp only
  split
  ·
    rename_i hex
    obtain ⟨b', e', cb', m', tx', r', w', hacc', hdrop', hv'⟩ := hex.choose_spec
    rw [← hv', hloc b' e' cb' m' tx' r' w' b e cb m tx r w hacc' hacc hdrop']
  ·
    rename_i hno
    exact absurd ⟨_, b, e, cb, m, tx, r, w, hacc, rfl, rfl⟩ hno


/-- The shape of an accepted body before the tail: emission, count, coinbase, canonicity. -/
def AcceptedShape (wordOfBytes : List Std.U8 → Std.Array (p3_monty_31.monty_31.MontyField31
      p3_koala_bear.koala_bear.KoalaBearParameters) 12#usize)
    (b : Slice Std.U8) (e : Std.U64) (cb : alloc.vec.Vec CbPair) : Prop :=
  e.val = leNatU8 (b.val.take 8)
  ∧ e.val ≤ 8589934590 -- MAXCB * A_MAX = 2 * 4294967295
  ∧ (∃ nb, b.val.drop 8 = nb :: b.val.drop 9 ∧ cb.val.length = nb.val)
  ∧ (1 ≤ cb.val.length ∧ cb.val.length ≤ Specie.Block.BodyWireDecode.MAXCB)
  ∧ decodeCoinbaseLocal wordOfBytes 4294967295 cb.val.length (b.val.drop 9)
      = some (cb.val.map (fun q => (q.1.val, q.2)), b.val.drop (tailStart cb))
  ∧ e.val = (cb.val.map (fun q => q.1.val)).sum

end Specie.AeneasWire
