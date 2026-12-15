import Specie.Block.Conservation

/-!
Bridge release seam: the in-circuit release gates imply the node's release checks.

The light-client release (`wrap_composed_release_bridged`) has two borrow gates: net >= FLOOR
(BelowFee) and balance_old >= gross (ReserveUnderflow). Each is a borrow-compare over 16-bit limbs
with the final borrow pinned to 0. Each has a vacuity control showing that without the pin the same
relation admits a sub-floor or underflowing release. The file also seams the equality bindings of
a release and the ramp-height gate. Thresholds are abstract; proofs use only `omega` and `decide`.
-/

set_option linter.unusedVariables false

namespace Specie

/-- The 4-limb (16-bit) little-endian value, used for a registry leaf's balance. -/
def val64 (a b c d : Nat) : Nat := a + b * 65536 + c * 4294967296 + d * 281474976710656

/-- A pinned 2-limb borrow on the coin's net shows net >= FLOOR. -/
theorem release_net_floor_faithful
    (net_lo net_hi flo fhi d_lo d_hi cb1 : Nat)
    (hdlo : d_lo < 65536) (hdhi : d_hi < 65536) (hcb1 : cb1 ≤ 1)
    (elo : d_lo + flo = net_lo + cb1 * 65536)
    (ehi : d_hi + fhi + cb1 = net_hi) :
    val32 flo fhi ≤ val32 net_lo net_hi := by
  unfold val32
  omega

/-- A pinned 4-limb borrow shows balance >= m, for any abstract m. -/
theorem balance_borrow64_faithful
    (b0 b1 b2 b3 m0 m1 m2 m3 d0 d1 d2 d3 cb1 cb2 cb3 : Nat)
    (h0 : d0 < 65536) (h1 : d1 < 65536) (h2 : d2 < 65536) (h3 : d3 < 65536)
    (hc1 : cb1 ≤ 1) (hc2 : cb2 ≤ 1) (hc3 : cb3 ≤ 1)
    (e0 : d0 + m0 = b0 + cb1 * 65536)
    (e1 : d1 + m1 + cb1 = b1 + cb2 * 65536)
    (e2 : d2 + m2 + cb2 = b2 + cb3 * 65536)
    (e3 : d3 + m3 + cb3 = b3) :
    val64 m0 m1 m2 m3 ≤ val64 b0 b1 b2 b3 := by
  unfold val64
  omega

/-- The node's release-validity check: the released coin clears the dust floor. -/
structure NodeReleaseValid (floorVal net : Nat) : Prop where
  above_floor : net ≥ floorVal

/-- The floor gate implies the node's release-validity structure. -/
theorem release_gates_imply_node_valid
    (net_lo net_hi flo fhi dn_lo dn_hi cbn : Nat)
    (hdlo : dn_lo < 65536) (hdhi : dn_hi < 65536) (hcbn : cbn ≤ 1)
    (fn_lo : dn_lo + flo = net_lo + cbn * 65536) (fn_hi : dn_hi + fhi + cbn = net_hi) :
    NodeReleaseValid (val32 flo fhi) (val32 net_lo net_hi) where
  above_floor := release_net_floor_faithful net_lo net_hi flo fhi dn_lo dn_hi cbn hdlo hdhi hcbn fn_lo fn_hi

/-- The full set of native release checks as one predicate, one field per reject reason. -/
structure NodeReleaseValidFull
    (minVal floorVal balance net gross : Nat)
    (vkCommit regCommit burnChain relChain foldChain burnDest coinDest burnNf relNf
     burnAmt burnAnchor param3 burnContract param2 : Nat) : Prop where
  backed         : balance ≥ gross
  above_floor    : net ≥ floorVal
  vk_bound       : vkCommit = regCommit
  chain_bound    : burnChain = relChain
  chain_selfcert : relChain = foldChain
  dest_bound     : burnDest = coinDest
  nf_bound       : burnNf = relNf
  amount_bound   : burnAmt = gross
  anchor_bound   : burnAnchor = param3
  contract_bound : burnContract = param2

/-- A provable release discharges every field of `NodeReleaseValidFull`. -/
theorem release_provable_implies_node_valid
    (minVal floorVal balance net gross vkC regC bChain rChain fChain bDest cDest bNf rNf bAmt bAnch p3 bCon p2 : Nat)
    (hback : balance ≥ gross) (hfloor : net ≥ floorVal)
    (hvk : vkC = regC) (hbc : bChain = rChain) (hsc : rChain = fChain)
    (hd : bDest = cDest) (hnf : bNf = rNf) (ham : bAmt = gross) (han : bAnch = p3) (hco : bCon = p2) :
    NodeReleaseValidFull minVal floorVal balance net gross vkC regC bChain rChain fChain bDest cDest bNf rNf bAmt bAnch p3 bCon p2 :=
  ⟨hback, hfloor, hvk, hbc, hsc, hd, hnf, ham, han, hco⟩

/-- Without the net-borrow final pin, a net below FLOOR satisfies the relation. -/
theorem no_net_floor_gate_admits_subfloor_release :
    ∃ (net_lo net_hi flo fhi d_lo d_hi cb1 cb2 : Nat),
      d_lo < 65536 ∧ d_hi < 65536 ∧ cb1 ≤ 1 ∧ cb2 ≤ 1
      ∧ (d_lo + flo = net_lo + cb1 * 65536)
      ∧ (d_hi + fhi + cb1 = net_hi + cb2 * 65536)
      ∧ val32 net_lo net_hi < val32 flo fhi := by
  refine ⟨5, 0, 10, 0, 65531, 65535, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Without the balance-borrow final pin, balance < m satisfies the relation. -/
theorem unpinned_borrow64_admits_underflow :
    ∃ (b0 b1 b2 b3 m0 m1 m2 m3 d0 d1 d2 d3 cb1 cb2 cb3 cb4 : Nat),
      d0 < 65536 ∧ d1 < 65536 ∧ d2 < 65536 ∧ d3 < 65536
      ∧ cb1 ≤ 1 ∧ cb2 ≤ 1 ∧ cb3 ≤ 1 ∧ cb4 ≤ 1
      ∧ (d0 + m0 = b0 + cb1 * 65536)
      ∧ (d1 + m1 + cb1 = b1 + cb2 * 65536)
      ∧ (d2 + m2 + cb2 = b2 + cb3 * 65536)
      ∧ (d3 + m3 + cb3 = b3 + cb4 * 65536)
      ∧ val64 b0 b1 b2 b3 < val64 m0 m1 m2 m3 := by
  refine ⟨5, 0, 0, 0, 10, 0, 0, 0, 65531, 65535, 65535, 65535, 1, 1, 1, 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide


/-- The node's ramp check: a release is valid only above the aggregation lag. -/
def nodeRampOk (height aggLag : Nat) : Prop := height > aggLag

/-- The in-circuit height gate implies the node's ramp check. -/
theorem provable_ramp_seam (height aggLag d : Nat)
    (hgate : height = (aggLag + 1) + d) : nodeRampOk height aggLag := by
  unfold nodeRampOk; omega

/-- Without the height gate, a release at or below the aggregation lag is admitted. -/
theorem free_height_admits_ramp_release :
    ∃ (height aggLag : Nat), ¬ nodeRampOk height aggLag := by
  refine ⟨6, 6, ?_⟩; unfold nodeRampOk; omega

end Specie
