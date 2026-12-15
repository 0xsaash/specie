import Specie.Block.BridgeAccept
import Specie.Machines.SecFee

/-!
A concrete check at the release-fee rounding boundary. At the terminal security-fee rate, two
adjacent gross amounts produce the same net amount. Each burn statement passes the stateless
acceptance comparisons for its own gross, and swapping the two statements makes both fail, even
with identical destinations, nullifiers and chain parameters: the burn binds the gross, not the net.
-/

namespace Specie.Block.ReleaseFeeBoundary

open Specie.Protocol Specie.Machines.LockAuth Specie.Block.BridgeAccept

/-- Adjacent grosses with equal net each accept their own burn and reject the other's. -/
theorem rounding_pair (Q : Params) (H : Prim) (p : RegParams) (dest nf : Word) :
    let q := { Q with F_FEE := 2, FLOOR := 21000, A_MAX := 4294967295, MAX_RELEASE_AMOUNT := Specie.Protocol.MAX_RELEASE_AMOUNT }
    let h := { H with secFee := Specie.Machines.SecFee.secFeeOf }
    let height : Int := 11 * 210000
    let a := witnessInputs q h p height 21249 dest nf
    let b := witnessInputs q h p height 21250 dest nf
    releaseFee q h height a.gross = 84 ∧ releaseFee q h height b.gross = 85 ∧
    a.net = 21165 ∧ b.net = 21165 ∧
    acceptB q h a = true ∧ acceptB q h b = true ∧
    acceptB q h { a with pi := b.pi } = false ∧ acceptB q h { b with pi := a.pi } = false := by
  intro q h height a b
  have cmp (x : AcceptInputs) :
      acceptB q h x = true ↔ StatelessAccept q h (fun _ _ => True) x := by
    simpa using (statelessAccept_iff_acceptB q h (fun _ _ => True) x).symm
  have refuse (x : AcceptInputs) (bad : x.pi.amount ≠ amountWord x.gross) :
      acceptB q h x = false := by
    cases hx : acceptB q h x with
    | false => rfl
    | true => exact False.elim (bad ((cmp x).mp hx).pi_amount)
  refine ⟨rfl, rfl, rfl, rfl, (cmp a).mpr ?_, (cmp b).mpr ?_, refuse _ ?_, refuse _ ?_⟩
  · exact witnessInputs_stateless q h p height 21249 dest nf
      (by decide : (21249 : Int) ≤ 4294967295)
      (by decide : 0 ≤ (21249 : Int) ∧ (21249 : Int) ≤ Specie.Protocol.MAX_RELEASE_AMOUNT)
      (by decide : (21000 : Int) ≤ 21165)
  · exact witnessInputs_stateless q h p height 21250 dest nf
      (by decide : (21250 : Int) ≤ 4294967295)
      (by decide : 0 ≤ (21250 : Int) ∧ (21250 : Int) ≤ Specie.Protocol.MAX_RELEASE_AMOUNT)
      (by decide : (21000 : Int) ≤ 21165)
  · intro eq
    exact (by decide : (21250 : Int) ≠ 21249) (congrFun eq (0 : Fin 12))
  · intro eq
    exact (by decide : (21249 : Int) ≠ 21250) (congrFun eq (0 : Fin 12))

end Specie.Block.ReleaseFeeBoundary
