import Specie.Machines.BridgeModel

/-!
Model of a batched foreign burn statement for bridge releases.
A foreign batch commits to its items (amount, destination, nullifier) through an ordered
hash fold seeded by a domain tag and the item count. `verifiedMember` defines what a
per-release burn verdict means when it is taken from a verified batch: the release's public
inputs match the batch statement and its item is a member of the committed list.
-/

set_option autoImplicit false

namespace Specie.Block.BatchBurn

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.BridgeModel

/-- Domain tag of the ordered release statement, matching the native batch statement digest. -/
def DOM_BURN_BATCH : Int := 1111638356

structure Statement where
  chain : Word
  anchor : Word
  contract : Word
  digest : Word
  count : Nat
  preprocessing : Fin 8 → Int

structure Item where
  amount : Word
  dest : Word
  nf : Word

/-- Signing-domain limbs packed into the seed Word: four 16-bit limbs, low first. -/
def seed (count : Nat) (n0 n1 d0 d1 : Int) : Word :=
  w fun i =>
    if i = 0 then DOM_BURN_BATCH
    else if i = 1 then (count : Int)
    else if i = 2 then n0
    else if i = 3 then n1
    else if i = 4 then d0
    else if i = 5 then d1
    else 0

def digest (H : Prim) (items : List Item) (n0 n1 d0 d1 : Int) : Word :=
  items.foldl (fun acc it => H.P (H.P (H.P acc it.amount) it.dest) it.nf) (seed items.length n0 n1 d0 d1)

/-- A burn verdict backed by a verified batch whose statement and item list contain this release. -/
def verifiedMember (H : Prim) (verify : Word → Statement → Prop) (vk : Word) (r : BurnPI)
    (n0 n1 d0 d1 : Int) : Prop :=
  -- The verifier sees the whole statement, preprocessing commitment included; key, item order,
  -- count and digest are shared by every member of the batch.
  ∃ (s : Statement) (items : List Item), verify vk s ∧ 0 < s.count ∧ s.count ≤ bridgeOpLimit ∧
    s.count = items.length ∧ s.digest = digest H items n0 n1 d0 d1 ∧
    r.chain = s.chain ∧ r.anchor = s.anchor ∧ r.contract = s.contract ∧
    (⟨r.amount,r.dest,r.nf⟩ : Item) ∈ items

end Specie.Block.BatchBurn
