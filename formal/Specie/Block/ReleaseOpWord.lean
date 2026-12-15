import Specie.Protocol.ValidBlock
import Mathlib.Tactic

namespace Specie.Block.BridgeReleaseLink
open Specie.Protocol Specie.Machines.LockAuth

def relOpWord (txi : Int) (slot : Nat) (gross : Nat) : Word :=
  w fun i => if i = 0 then 4 else if i = 1 then txi else if i = 2 then ((slot % 65536 : Nat) : Int)
    else if i = 3 then ((slot / 65536 : Nat) : Int)
    else if i = 4 then ((gross % 65536 : Nat) : Int) else if i = 5 then ((gross / 65536 : Nat) : Int)
    else 0

theorem relLeaf_word (H : Prim) (n slot gross : Nat) (r : Word) :
    relLeaf H n slot gross r = H.P (relOpWord n slot gross) r := rfl

theorem relOpWord_inj (txi txi' : Int) (slot slot' gross gross' : Nat)
    (h : relOpWord txi slot gross = relOpWord txi' slot' gross') :
    txi = txi' ∧ slot = slot' ∧ gross = gross' := by
  have h1 := congrFun h ⟨1, by decide⟩; have h2 := congrFun h ⟨2, by decide⟩; have h3 := congrFun h ⟨3, by decide⟩
  have h4 := congrFun h ⟨4, by decide⟩; have h5 := congrFun h ⟨5, by decide⟩
  simp [relOpWord, w] at h1 h2 h3 h4 h5
  refine ⟨h1, ?_, ?_⟩
  · have := Nat.mod_add_div slot 65536; have := Nat.mod_add_div slot' 65536; omega
  · have := Nat.mod_add_div gross 65536; have := Nat.mod_add_div gross' 65536; omega

end Specie.Block.BridgeReleaseLink
