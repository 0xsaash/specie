import Specie.Machines.CoinbaseLink
import Specie.Block.Assembly
import Specie.Gen.PubOfBlock

/-!
The trace's new coinbase leaf equals the leaf of the body's coinbase commitments.
This derives the leafNew premise that several block theorems otherwise take as a hypothesis.
It is not a cryptographic assumption: the builder sets the coinbase public inputs from the
coinbase list by count, so for a body with one or two coinbase coins they are the body's
commitments. The statement is over the public inputs built from the body, so this module does
not import the completeness-at-block module.
-/

namespace Specie.Block.CbLeafNew

open Specie.Protocol Specie.Machines.LockAuth Specie.Gen.PubOfBlock

/-- A lane-wise equality of public inputs gives the whole 12-limb word. -/
theorem word_of_lanes (V : PubVals) (off : Nat) (W : Word)
    (h : ∀ i : Fin 12, pubOf V (off + i.val) = lb W i.val) :
    (fun i : Fin 12 => pubOf V (off + i.val)) = W := by
  funext i
  rw [h i]
  simp [lb, i.isLt]

/-- The trace's coinbase public inputs are the body's commitments for one or two coinbase coins. -/
theorem traceCb_of_pub {t : Specie.Trace.Trace} (H : Prim) (parent hdr : Header) {Sig : Type}
    (b : Body Sig) (A : PubAux)
    (hpub : t.pub_ = pubOf (pubValsOf H parent hdr b A))
    (h1 : 1 ≤ b.coinbase.length) (h2 : b.coinbase.length ≤ 2) :
    Specie.Machines.CoinbaseLink.traceCb t = b.coinbase.map (fun c => commit H c) := by
  have hccb : (fun i : Fin 12 => pubOf (pubValsOf H parent hdr b A) (26 + i.val))
      = (pubValsOf H parent hdr b A).ccb :=
    word_of_lanes _ 26 _ (fun i => Specie.Block.Assembly.pub_ccb_lane _ i)
  have hccb1 : (fun i : Fin 12 => pubOf (pubValsOf H parent hdr b A) (132 + i.val))
      = (pubValsOf H parent hdr b A).ccb1 :=
    word_of_lanes _ 132 _ (fun i => Specie.Block.Assembly.pub_ccb1_lane _ i)
  unfold Specie.Machines.CoinbaseLink.traceCb
  rw [hpub, Specie.Gen.PubOfBlock.pub_144]
  match hb : b.coinbase with
  | [] => rw [hb] at h1; simp at h1
  | [c] => rw [hccb]; simp [pubValsOf, hb]
  | c :: c' :: rest =>
      have hrest : rest = [] := by
        rw [hb] at h2; cases rest with
        | nil => rfl
        | cons x xs => simp at h2
      subst hrest
      rw [hccb, hccb1]; simp [pubValsOf, hb]

/-- The trace's new coinbase leaf is the leaf of the body's coinbase commitments. -/
theorem leafNew_of_pub {t : Specie.Trace.Trace} {P : Word → Word → Word} (H : Prim)
    (parent hdr : Header) {Sig : Type} (b : Body Sig) (A : PubAux)
    (hpub : t.pub_ = pubOf (pubValsOf H parent hdr b A))
    (h1 : 1 ≤ b.coinbase.length) (h2 : b.coinbase.length ≤ 2) :
    Specie.Machines.CoinbaseLink.leafNew t P
      = Specie.RingModel.leafOf P (b.coinbase.map (fun c => commit H c)) := by
  rw [← Specie.Machines.CoinbaseLink.leafOf_traceCb' t P,
      traceCb_of_pub H parent hdr b A hpub h1 h2]

end Specie.Block.CbLeafNew
