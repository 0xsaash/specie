import Specie.Machines.LockAuthorization
import Specie.Machines.KoalaLift

/-!
Discharges the primality premise of the lock authorization theorem.
`Specie.Machines.LockAuthorization.Premises` carries `Nat.Prime 2130706433` (the KoalaBear modulus)
as a field so that module builds on a small kernel stack. This module proves that fact from
`Specie.Machines.MsgLane.koala_prime`, whose norm_num certificate needs a deeper kernel stack.
It removes exactly that one premise; the layout, message-lane, extracted-region and structural
hypotheses of `lock_authorized` are unchanged.
-/

namespace Specie.Machines.LockAuthorization

/-- The modulus 2130706433 is prime, discharging the `Premises.prime` field. -/
theorem prime_premise : Nat.Prime 2130706433 := Specie.Machines.MsgLane.koala_prime

end Specie.Machines.LockAuthorization
