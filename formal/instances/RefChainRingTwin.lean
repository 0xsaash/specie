/-!
Ring root (`NativeChecks.ring_root`) and bridge root for the fixture's three blocks.

`ringRootM 7 P r` is a depth-7 Merkle tree over 128 slots, slot k holding the commitments pushed at
heights congruent to k mod 128. The ring's slot maps and leaf arrays are supplied here; the pruned
evaluator, zero ladder and their correctness lemmas are reused from the spliced `BridgeEval`.
An empty ring leaf is `PZ ZERO ZERO`, so ring subtrees sit one ladder rung above state subtrees.
Evidence: the `Holds` chain is proved; the comparison with the exported roots is executed by Lean's
evaluator and kept as a hypothesis, from which the header `Word` fields follow. The same file
identifies the genesis bridge root, with its two domain tags pinned as hypotheses on the parameters.
-/

namespace Specie.RefChainRingTwin

open Specie.Protocol Specie.Machines.LockAuth Specie.Machines.PowSpec
open Specie.PermEval Specie.DigEval Specie.BridgeEval Specie.PowEval
open Specie.RingModel (RingM leafOf ringRootM ringStepM slotOf)
open Specie.Machines.CoinbaseLink (indexWord)
open Specie.RefChainChainFixture
open Specie.RefChainPrim (H)


/-- A word whose limb 0 is the height and whose other limbs are zero. -/
def heightWord (h : Int) : Word := fun i => if i.val = 0 then h else 0

/-- Array-side coinbase salt for a height. -/
def saltA (h : Int) : Array Specie.Poseidon2.K :=
  pzA (toA12 (heightWord h)) (toA12 (indexWord 0))

theorem saltA_holds (h : Int) : Holds (saltA h) (H.coinbaseSalt h 0) :=
  pzA_holds (holds_toA12 _) (holds_toA12 _)

/-- Array-side commitment of a coin, taking the coin rather than its fields. -/
def commitA (c : Coin) (h : Int) : Array Specie.Poseidon2.K :=
  pzA (pzA (toA12 (amountWord c.amount)) (toA12 c.owner)) (saltA h)

theorem commitA_holds (c : Coin) (h : Int) (hs : c.salt = H.coinbaseSalt h 0) :
    Holds (commitA c h) (commit H c) := by
  show Holds (pzA (pzA (toA12 (amountWord c.amount)) (toA12 c.owner)) (saltA h))
         (H.P (H.P (amountWord c.amount) c.owner) c.salt)
  rw [hs]
  exact pzA_holds (pzA_holds (holds_toA12 _) (holds_toA12 _)) (saltA_holds h)


def ownerOf (b : Body Specie.RefChainPrim.Sg) : Word :=
  (b.coinbase.map Specie.Protocol.Coin.owner).getD 0 ZERO

def cb1 : Coin :=
  { amount := H.emission 1, owner := ownerOf Specie.RefChainDecode.b1BodyC, salt := H.coinbaseSalt 1 0 }

def cb2 : Coin :=
  { amount := H.emission 2, owner := ownerOf Specie.RefChainDecode.b2BodyC, salt := H.coinbaseSalt 2 0 }

/-- The genesis ring: no commitments. -/
def ringG : RingM := fun _ => []
/-- The ring after block 1: its coinbase commitment in slot 1. -/
def ring1 : RingM := fun k => if k = slotOf 7 1 then [commit H cb1] else ringG k
/-- The ring after block 2: its coinbase commitment in slot 2. -/
def ring2 : RingM := fun k => if k = slotOf 7 2 then [commit H cb2] else ring1 k


theorem step_to_ring1 : ringStepM 7 ringG 1 [commit H cb1] ring1 := rfl
theorem step_to_ring2 : ringStepM 7 ring1 2 [commit H cb2] ring2 := rfl

/-- The commitments pushed at block 1 are the constructed body's coinbase commitments. -/
theorem pushed_is_the_bodys_coinbase :
    Specie.RefChainDecode.b1BodyC.coinbase.map (fun c => commit H c) = [commit H cb1] := by
  show [commit H (Specie.RefChainDecode.b1BodyC.coinbase.getD 0 cb1)] = _
  rfl

theorem pushed_is_the_bodys_coinbase_b2 :
    Specie.RefChainDecode.b2BodyC.coinbase.map (fun c => commit H c) = [commit H cb2] := by
  show [commit H (Specie.RefChainDecode.b2BodyC.coinbase.getD 0 cb2)] = _
  rfl


def leafMap (r : RingM) : Nat → Word := fun k => leafOf Specie.Poseidon2.PZ (r k)


/-- The empty ring slot's leaf is the zero ladder's first rung. -/
theorem ring_empty_leaf : leafOf Specie.Poseidon2.PZ ([] : List Word) = zlW 1 := rfl

/-- An all-empty ring subtree of depth D has the ladder rung D + 1 as its root. -/
theorem subR_zero (st : Nat → Word) : ∀ D base,
    (∀ k, base ≤ k → k < base + 2 ^ D → st k = zlW 1) →
    Specie.Machines.Merkle.sub Specie.Poseidon2.PZ st D base = zlW (D + 1) := by
  intro D
  induction D with
  | zero => intro base h; simpa [Specie.Machines.Merkle.sub] using h base le_rfl (by simp)
  | succ D ih =>
    intro base h
    have hpow : (2 : Nat) ^ (D + 1) = 2 ^ D + 2 ^ D := by rw [pow_succ]; omega
    have hl : Specie.Machines.Merkle.sub Specie.Poseidon2.PZ st D base = zlW (D + 1) :=
      ih base (fun k h1 h2 => h k h1 (by omega))
    have hr : Specie.Machines.Merkle.sub Specie.Poseidon2.PZ st D (base + 2 ^ D) = zlW (D + 1) :=
      ih (base + 2 ^ D) (fun k h1 h2 => h k (by omega) (by omega))
    simp only [Specie.Machines.Merkle.sub, zlW, hl, hr]

/-- The ring's pruned evaluator: `subS` with the ladder shifted up one rung. -/
def subR (stA : Nat → Array Specie.Poseidon2.K) (occ : List Nat) :
    Nat → Nat → Array Specie.Poseidon2.K
  | 0, base => stA base
  | D + 1, base =>
      if occ.all (fun k => decide (k < base) || decide (base + 2 ^ (D + 1) ≤ k)) then zRoot (D + 2)
      else pzA (subR stA occ D base) (subR stA occ D (base + 2 ^ D))

theorem subR_holds {st : Nat → Word} {stA : Nat → Array Specie.Poseidon2.K}
    (hst : ∀ b, Holds (stA b) (st b))
    {occ : List Nat} (hocc : ∀ k, k ∉ occ → st k = zlW 1) :
    ∀ D base, Holds (subR stA occ D base) (Specie.Machines.Merkle.sub Specie.Poseidon2.PZ st D base) := by
  intro D
  induction D with
  | zero => intro base; simpa [subR, Specie.Machines.Merkle.sub] using hst base
  | succ D ih =>
    intro base
    by_cases hall : occ.all (fun k => decide (k < base) || decide (base + 2 ^ (D + 1) ≤ k)) = true
    ·
      have hz : ∀ k, base ≤ k → k < base + 2 ^ (D + 1) → st k = zlW 1 := by
        intro k h1 h2
        apply hocc
        intro hmem
        have := (List.all_eq_true.mp hall) k hmem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        omega
      rw [subR, if_pos hall, subR_zero st (D + 1) base hz]
      exact zRoot_holds (D + 2)
    · rw [subR, if_neg hall, Specie.Machines.Merkle.sub]
      exact pzA_holds (ih base) (ih (base + 2 ^ D))



/-- A slot's leaf on the Array side: both lanes lifted, then one compression. -/
def leafArrOf (l : List Word) : Array Specie.Poseidon2.K :=
  pzA (toA12 (Specie.RingModel.lane0 l)) (toA12 (Specie.RingModel.lane1 l))

theorem leafArrOf_holds (l : List Word) :
    Holds (leafArrOf l) (leafOf Specie.Poseidon2.PZ l) := by
  rw [Specie.RingModel.leafOf_lanes]
  exact pzA_holds (holds_toA12 _) (holds_toA12 _)

/-- An empty slot's leaf is the ladder's first rung. -/
theorem leaf_empty (r : RingM) (k : Nat) (h : r k = []) : leafMap r k = zlW 1 := by
  simp [leafMap, h, leafOf, zlW]

theorem leaf_single (r : RingM) (k : Nat) (c : Word) (h : r k = [c]) :
    leafMap r k = Specie.Poseidon2.PZ c ZERO := by
  simp [leafMap, h, leafOf]

def leafA1 : Nat → Array Specie.Poseidon2.K := fun k =>
  if k = slotOf 7 1 then pzA (commitA cb1 1) (toA12 ZERO) else zRoot 1

def leafA2 : Nat → Array Specie.Poseidon2.K := fun k =>
  if k = slotOf 7 2 then pzA (commitA cb2 2) (toA12 ZERO) else leafA1 k

theorem leafA1_holds : ∀ k, Holds (leafA1 k) (leafMap ring1 k) := by
  intro k
  by_cases hk : k = slotOf 7 1
  · rw [leaf_single ring1 k (commit H cb1) (by simp [ring1, hk])]
    simpa only [leafA1, if_pos hk] using
      pzA_holds (commitA_holds cb1 1 rfl) (holds_toA12 (ZERO : Word))
  · rw [leaf_empty ring1 k (by simp [ring1, ringG, hk])]
    simpa only [leafA1, if_neg hk] using zRoot_holds 1

theorem leafA2_holds : ∀ k, Holds (leafA2 k) (leafMap ring2 k) := by
  intro k
  by_cases hk : k = slotOf 7 2
  · rw [leaf_single ring2 k (commit H cb2) (by simp [ring2, hk])]
    simpa only [leafA2, if_pos hk] using
      pzA_holds (commitA_holds cb2 2 rfl) (holds_toA12 (ZERO : Word))
  · have hr : leafMap ring2 k = leafMap ring1 k := by simp [leafMap, ring2, hk]
    rw [hr]
    simpa only [leafA2, if_neg hk] using leafA1_holds k

theorem occ1 : ∀ k, k ∉ [slotOf 7 1] → leafMap ring1 k = zlW 1 := by
  intro k hk
  have h1 : k ≠ slotOf 7 1 := fun h => hk (by simp [h])
  exact leaf_empty ring1 k (by simp [ring1, ringG, h1])

theorem occ2 : ∀ k, k ∉ [slotOf 7 1, slotOf 7 2] → leafMap ring2 k = zlW 1 := by
  intro k hk
  have h1 : k ≠ slotOf 7 1 := fun h => hk (by simp [h])
  have h2 : k ≠ slotOf 7 2 := fun h => hk (by simp [h])
  exact leaf_empty ring2 k (by simp [ring2, ring1, ringG, h1, h2])


theorem ring1_root_holds :
    Holds (subR leafA1 [slotOf 7 1] 7 0) (ringRootM 7 Specie.Poseidon2.PZ ring1) :=
  subR_holds leafA1_holds occ1 7 0

theorem ring2_root_holds :
    Holds (subR leafA2 [slotOf 7 1, slotOf 7 2] 7 0) (ringRootM 7 Specie.Poseidon2.PZ ring2) :=
  subR_holds leafA2_holds occ2 7 0

/-- The genesis ring root is ladder rung 8. -/
theorem ringG_root : ringRootM 7 Specie.Poseidon2.PZ ringG = zlW 8 := by
  exact subR_zero (leafMap ringG) 7 0 (fun k _ _ => leaf_empty ringG k rfl)


theorem nc_ring_root_b1_step :
    ∃ r, ringStepM 7 ringG 1 (Specie.RefChainDecode.b1BodyC.coinbase.map (fun c => commit H c)) r
      ∧ ringRootM 7 Specie.Poseidon2.PZ r = ringRootM 7 Specie.Poseidon2.PZ ring1 :=
  ⟨ring1, by rw [pushed_is_the_bodys_coinbase]; exact step_to_ring1, rfl⟩

theorem nc_ring_root_b2_step :
    ∃ r, ringStepM 7 ring1 2 (Specie.RefChainDecode.b2BodyC.coinbase.map (fun c => commit H c)) r
      ∧ ringRootM 7 Specie.Poseidon2.PZ r = ringRootM 7 Specie.Poseidon2.PZ ring2 :=
  ⟨ring2, by rw [pushed_is_the_bodys_coinbase_b2]; exact step_to_ring2, rfl⟩


theorem exported_roots_are_the_header_fields :
    Specie.RefChainNative.gRaw.ringRoot = ringRootGenesis
  ∧ Specie.RefChainNative.b1Raw.ringRoot = ringRootB1
  ∧ Specie.RefChainNative.b2Raw.ringRoot = ringRootB2 := by decide


/-- A depth-7 root is a compression output. -/
theorem root_is_a_compression (st : Nat → Word) (base : Nat) :
    ∃ a b, Specie.Machines.Merkle.sub Specie.Poseidon2.PZ st 7 base = Specie.Poseidon2.PZ a b :=
  ⟨_, _, rfl⟩

/-- Every limb of a ring root is field-canonical. -/
theorem ringRoot_canon (r : RingM) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (ringRootM 7 Specie.Poseidon2.PZ r i) := by
  obtain ⟨a, b, hab⟩ := root_is_a_compression (leafMap r) 0
  have hr : ringRootM 7 Specie.Poseidon2.PZ r i = Specie.Poseidon2.PZ a b i := by
    show Specie.Machines.Merkle.sub Specie.Poseidon2.PZ (leafMap r) 7 0 i = _
    rw [hab]
  rw [hr]
  exact Specie.Machines.FieldCollision.pz_canon a b i

/-- A ring root is canonical, hence inside the four-byte wire width. -/
theorem ringRoot_canonical (r : RingM) :
    Specie.Block.PowHeaderRel.RootCanonical (ringRootM 7 Specie.Poseidon2.PZ r) := by
  refine Specie.Block.PowHeaderRel.rootCanonical_of_lt_order (fun i => ?_)
  obtain ⟨h0, h1⟩ := ringRoot_canon r i
  refine ⟨h0, ?_⟩
  have hord : ((Specie.Machines.PowSpec.ORDER : Nat) : Int) = 2130706433 := by
    unfold Specie.Machines.PowSpec.ORDER; norm_num
  rw [hord]
  exact h1

/-- A canonical root word is recovered from its 48-byte encoding. -/
theorem wordOfRoot_rootBytes48 {w : Word} (C : Specie.Block.PowHeaderRel.RootCanonical w) :
    Specie.Block.PowHeaderRel.wordOfRoot (Specie.Block.PowHeaderRel.rootBytes48 w) = w := by
  funext k
  simpa [Specie.Block.PowHeaderRel.wordOfRoot, Specie.Machines.PowSpec.wordAt]
    using Specie.Block.PowHeaderRel.rootLimbs_rootBytes48 C k

theorem digestBytes_is_rootBytes (w : Word) :
    Specie.Machines.PowSpec.powDigestBytes w = Specie.Block.PowHeaderRel.rootBytes48 w := rfl


/-- Given the executed byte comparison, block 1's header ring root is the model ring's root. -/
theorem b1_ringRoot_is_the_model_root
    (hexec : powDigestBytesA (subR leafA1 [slotOf 7 1] 7 0) = ringRootB1) :
    Specie.RefChainNative.b1Hdr.ringRoot = ringRootM 7 Specie.Poseidon2.PZ ring1 := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48 (ringRootM 7 Specie.Poseidon2.PZ ring1)
      = Specie.RefChainNative.b1Raw.ringRoot := by
    rw [← digestBytes_is_rootBytes,
        ← powDigestBytesA_eq ring1_root_holds (ringRoot_canon ring1), hexec]
    exact exported_roots_are_the_header_fields.2.1.symm
  show Specie.Block.PowHeaderRel.wordOfRoot Specie.RefChainNative.b1Raw.ringRoot = _
  rw [← hb]
  exact wordOfRoot_rootBytes48 (ringRoot_canonical ring1)

theorem nc_ring_root_b1
    (hexec : powDigestBytesA (subR leafA1 [slotOf 7 1] 7 0) = ringRootB1) :
    ∃ r, ringStepM 7 ringG 1 (Specie.RefChainDecode.b1BodyC.coinbase.map (fun c => commit H c)) r
      ∧ Specie.RefChainNative.b1Hdr.ringRoot = ringRootM 7 Specie.Poseidon2.PZ r :=
  ⟨ring1, by rw [pushed_is_the_bodys_coinbase]; exact step_to_ring1,
   b1_ringRoot_is_the_model_root hexec⟩

/-- Given the executed byte comparison, block 2's header ring root is the model ring's root. -/
theorem b2_ringRoot_is_the_model_root
    (hexec : powDigestBytesA (subR leafA2 [slotOf 7 1, slotOf 7 2] 7 0) = ringRootB2) :
    Specie.RefChainNative.b2Hdr.ringRoot = ringRootM 7 Specie.Poseidon2.PZ ring2 := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48 (ringRootM 7 Specie.Poseidon2.PZ ring2)
      = Specie.RefChainNative.b2Raw.ringRoot := by
    rw [← digestBytes_is_rootBytes,
        ← powDigestBytesA_eq ring2_root_holds (ringRoot_canon ring2), hexec]
    exact exported_roots_are_the_header_fields.2.2.symm
  show Specie.Block.PowHeaderRel.wordOfRoot Specie.RefChainNative.b2Raw.ringRoot = _
  rw [← hb]
  exact wordOfRoot_rootBytes48 (ringRoot_canonical ring2)

theorem nc_ring_root_b2
    (hexec : powDigestBytesA (subR leafA2 [slotOf 7 1, slotOf 7 2] 7 0) = ringRootB2) :
    ∃ r, ringStepM 7 ring1 2 (Specie.RefChainDecode.b2BodyC.coinbase.map (fun c => commit H c)) r
      ∧ Specie.RefChainNative.b2Hdr.ringRoot = ringRootM 7 Specie.Poseidon2.PZ r :=
  ⟨ring2, by rw [pushed_is_the_bodys_coinbase_b2]; exact step_to_ring2,
   b2_ringRoot_is_the_model_root hexec⟩

/-- Genesis header's ring root is the model root of the empty ring. -/
theorem nc_ring_root_genesis
    (hexec : powDigestBytesA (zRoot 8) = ringRootGenesis) :
    Specie.RefChainNative.gHdr.ringRoot = ringRootM 7 Specie.Poseidon2.PZ ringG := by
  have hz : Holds (zRoot 8) (ringRootM 7 Specie.Poseidon2.PZ ringG) := by
    rw [ringG_root]; exact zRoot_holds 8
  have hb : Specie.Block.PowHeaderRel.rootBytes48 (ringRootM 7 Specie.Poseidon2.PZ ringG)
      = Specie.RefChainNative.gRaw.ringRoot := by
    rw [← digestBytes_is_rootBytes, ← powDigestBytesA_eq hz (ringRoot_canon ringG), hexec]
    exact exported_roots_are_the_header_fields.1.symm
  show Specie.Block.PowHeaderRel.wordOfRoot Specie.RefChainNative.gRaw.ringRoot = _
  rw [← hb]
  exact wordOfRoot_rootBytes48 (ringRoot_canonical ringG)


theorem zero_bytes : Specie.Machines.PowSpec.powDigestBytes ZERO = List.replicate 48 0 := by decide

/-- A commitment's limbs are canonical, being a compression output. -/
theorem commit_canon (c : Coin) (i : Fin 12) : Specie.Machines.FieldCollision.Canon (commit H c i) :=
  Specie.Machines.FieldCollision.pz_canon _ _ i

theorem commit_ne_zero_of_bytes (c : Coin) (h : Int) (hs : c.salt = H.coinbaseSalt h 0)
    (hexec : powDigestBytesA (commitA c h) ≠ List.replicate 48 0) : commit H c ≠ ZERO := by
  intro hz
  apply hexec
  rw [powDigestBytesA_eq (commitA_holds c h hs) (commit_canon c), hz, zero_bytes]

theorem b2_cb_leaves
    (hexec : powDigestBytesA (commitA cb2 2) ≠ List.replicate 48 0) :
    ∀ c ∈ Specie.RefChainDecode.b2BodyC.coinbase, commit H c ≠ ZERO := by
  intro c hc
  have hmem : commit H c ∈ [commit H cb2] := by
    rw [← pushed_is_the_bodys_coinbase_b2]
    exact List.mem_map_of_mem hc
  rw [List.mem_singleton] at hmem
  rw [hmem]
  exact commit_ne_zero_of_bytes cb2 2 rfl hexec


/-- The genesis bridge holds one sentinel at slot 0 in each tree. -/
theorem genesis_bridge_is_the_sentinels :
    Specie.Block.BridgeFinite.regOf [(0, Specie.Machines.BridgeModel.sentinelEntry)]
      = Specie.Machines.BridgeModel.genesisBridge.reg
  ∧ Specie.Block.BridgeFinite.nullOf [(0, Specie.Machines.BridgeModel.sentinelNLeaf)]
      = Specie.Machines.BridgeModel.genesisBridge.null := by
  constructor
  · funext k
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [Specie.Block.BridgeFinite.regOf_none (by simpa using hk)]
      simp [Specie.Machines.BridgeModel.genesisBridge, Specie.Machines.BridgeModel.genesisReg, hk]
  · funext k
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [Specie.Block.BridgeFinite.nullOf_none (by simpa using hk)]
      simp [Specie.Machines.BridgeModel.genesisBridge, Specie.Machines.BridgeModel.genesisNull, hk]

/-- The evaluator's genesis bridge root carries the model's. -/
theorem genesisBridgeA_holds (Q : Params) :
    Holds (bridgeRootA Q (registryRootS Q [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
             (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
          (Specie.Machines.BridgeModel.bridgeRootM Q H Specie.Machines.BridgeModel.genesisBridge) := by
  refine bridgeRootA_holds (H := H) rfl Q ?_ ?_ (holds_toA12 ZERO)
  · rw [← genesis_bridge_is_the_sentinels.1]; exact registryRootS_holds rfl Q _
  · rw [← genesis_bridge_is_the_sentinels.2]; exact nullifierRootS_holds rfl _

theorem bridgeRoot_canon (Q : Params) (b : Specie.Machines.BridgeModel.BridgeM) (i : Fin 12) :
    Specie.Machines.FieldCollision.Canon (Specie.Machines.BridgeModel.bridgeRootM Q H b i) :=
  Specie.Machines.FieldCollision.pz_canon _ _ i

theorem exported_bridge_roots_are_the_header_fields :
    Specie.RefChainNative.gRaw.bridgeRoot = Specie.RefChainNative.b1Raw.bridgeRoot
  ∧ Specie.RefChainNative.b1Raw.bridgeRoot = Specie.RefChainNative.b2Raw.bridgeRoot := by decide

theorem bridgeRoot_canonical (Q : Params) (b : Specie.Machines.BridgeModel.BridgeM) :
    Specie.Block.PowHeaderRel.RootCanonical (Specie.Machines.BridgeModel.bridgeRootM Q H b) := by
  refine Specie.Block.PowHeaderRel.rootCanonical_of_lt_order (fun i => ?_)
  obtain ⟨h0, h1⟩ := bridgeRoot_canon Q b i
  refine ⟨h0, ?_⟩
  have hord : ((Specie.Machines.PowSpec.ORDER : Nat) : Int) = 2130706433 := by
    unfold Specie.Machines.PowSpec.ORDER; norm_num
  rw [hord]; exact h1

/-- Given the executed comparison, the model's genesis bridge root is the header's bridge root. -/
theorem genesis_bridgeRoot_is_the_header_field (Q : Params)
    (hexec : powDigestBytesA (bridgeRootA Q (registryRootS Q [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
               (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
             = Specie.RefChainNative.b1Raw.bridgeRoot) :
    Specie.Machines.BridgeModel.bridgeRootM Q H Specie.Machines.BridgeModel.genesisBridge
      = Specie.RefChainNative.b1Hdr.bridgeRoot := by
  have hb : Specie.Block.PowHeaderRel.rootBytes48
      (Specie.Machines.BridgeModel.bridgeRootM Q H Specie.Machines.BridgeModel.genesisBridge)
      = Specie.RefChainNative.b1Raw.bridgeRoot := by
    rw [← digestBytes_is_rootBytes,
        ← powDigestBytesA_eq (genesisBridgeA_holds Q) (bridgeRoot_canon Q _), hexec]
  show _ = Specie.Block.PowHeaderRel.wordOfRoot Specie.RefChainNative.b1Raw.bridgeRoot
  rw [← hb, wordOfRoot_rootBytes48 (bridgeRoot_canonical Q _)]

theorem b1_b2_bridgeRoot :
    Specie.RefChainNative.b1Hdr.bridgeRoot = Specie.RefChainNative.b2Hdr.bridgeRoot := by
  show Specie.Block.PowHeaderRel.wordOfRoot Specie.RefChainNative.b1Raw.bridgeRoot
      = Specie.Block.PowHeaderRel.wordOfRoot Specie.RefChainNative.b2Raw.bridgeRoot
  rw [exported_bridge_roots_are_the_header_fields.2]

theorem genesis_bridgeStep_is_the_identity (Q : Params) :
    Specie.Machines.BridgeModel.BridgeStepM Q H Specie.Machines.BridgeModel.genesisBridge
      ([] : List (Tx Specie.RefChainPrim.Sg)) ([] : List Release)
      Specie.Machines.BridgeModel.genesisBridge :=
  ⟨Specie.Machines.BridgeModel.genesisBridge.reg, Specie.Machines.BridgeModel.genesisBridge.params,
   ⟨rfl, rfl⟩, (by intro rl hrl; simp at hrl), rfl⟩


def DOM_REGISTRY : Int := 1380271945
def DOM_BRIDGE_ROOT : Int := 1112690516

def QB : Params :=
  { netId := 1, forkSchedule := [(0, 0)], FLOOR := 0, A_MAX := 0, MAX_INPUTS := 0, MAX_OUTPUTS := 0, MAXCB := 0, CAPACITY := 0,
    AGG_LAG := 0, MAX_RELEASE_AMOUNT := 1000000000, REGISTRATION_FEE := 0, DOM_DIGEST := 0, DOM_LAST_OUTPUT := 1279349588, DOM_BRIDGE_MINT := 0,
    DOM_REGISTRY := Specie.RefChainRingTwin.DOM_REGISTRY, DOM_NULLIFIER := 0,
    DOM_BRIDGE_ROOT := Specie.RefChainRingTwin.DOM_BRIDGE_ROOT,
    F_FEE := 0, DOM_CHAIN_ID := 0, DOM_BRIDGE_SALT := 0,
    MAX_BLOCK_LOAD := 0, MAX_PAYLOAD := 0, FORMAT_VERSION := 0, ACCEPTED_RULES := [],
    MAX_TARGET_NBITS := 0, FUTURE_BOUND := 0 }

theorem bridgeRootM_of_tags (Q Q' : Params)
    (hr : Q.DOM_REGISTRY = Q'.DOM_REGISTRY) (hb : Q.DOM_BRIDGE_ROOT = Q'.DOM_BRIDGE_ROOT) :
    Specie.Machines.BridgeModel.bridgeRootM Q H Specie.Machines.BridgeModel.genesisBridge
      = Specie.Machines.BridgeModel.bridgeRootM Q' H Specie.Machines.BridgeModel.genesisBridge := by
  have hleaf : (fun k => Specie.Machines.BridgeModel.regLeafOf Q H (Specie.Machines.BridgeModel.genesisBridge.reg k))
      = (fun k => Specie.Machines.BridgeModel.regLeafOf Q' H (Specie.Machines.BridgeModel.genesisBridge.reg k)) := by
    funext k
    cases h : Specie.Machines.BridgeModel.genesisBridge.reg k with
    | none => simp [Specie.Machines.BridgeModel.regLeafOf, h]
    | some e =>
      simp only [Specie.Machines.BridgeModel.regLeafOf, h, Specie.Machines.BridgeModel.regLeaf,
                 Specie.Machines.BridgeModel.mutableWord, Specie.Machines.BridgeModel.auxWord, hr]
  simp only [Specie.Machines.BridgeModel.bridgeRootM, Specie.Machines.BridgeModel.bridgeStateRootM,
             Specie.Machines.BridgeModel.registryRootM, hleaf, hb]


def ringBytes (a : Array Specie.Poseidon2.K) : List Nat := powDigestBytesA a

private def agree (name : String) (got want : List Nat) : IO Nat :=
  if got == want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: got {got} want {want}"; pure 1

private def differ (name : String) (got want : List Nat) : IO Nat :=
  if got != want then do IO.println s!"  ok    {name}"; pure 0
  else do IO.println s!"  FAIL  {name}: INDISTINGUISHABLE"; pure 1


def discharge : IO Nat := do
  let mut bad := 0
  if h : powDigestBytesA (zRoot 8) = ringRootGenesis then
    have _ := nc_ring_root_genesis h
    IO.println "  ok    discharge genesis: nc_ring_root_genesis APPLIED — gHdr.ringRoot = ringRootM 7 PZ ringG"
  else
    IO.println "  FAIL  discharge genesis: the ladder bytes are not the exported ringRootGenesis"
    bad := bad + 1
  if h : powDigestBytesA (subR leafA1 [slotOf 7 1] 7 0) = ringRootB1 then
    have _ := nc_ring_root_b1 h
    IO.println "  ok    discharge b1: nc_ring_root_b1 APPLIED — b1Hdr.ringRoot = ringRootM 7 PZ ring1"
  else
    IO.println "  FAIL  discharge b1: the pruned root is not the exported ringRootB1"
    bad := bad + 1
  if h : powDigestBytesA (subR leafA2 [slotOf 7 1, slotOf 7 2] 7 0) = ringRootB2 then
    have _ := nc_ring_root_b2 h
    IO.println "  ok    discharge b2: nc_ring_root_b2 APPLIED — b2Hdr.ringRoot = ringRootM 7 PZ ring2"
  else
    IO.println "  FAIL  discharge b2: the pruned root is not the exported ringRootB2"
    bad := bad + 1
  if h : powDigestBytesA (commitA cb2 2) = List.replicate 48 0 then
    IO.println "  FAIL  discharge cb_leaves: the commitment IS the zero word"
    bad := bad + 1
  else
    have _ := b2_cb_leaves h
    IO.println "  ok    discharge cb_leaves: b2_cb_leaves APPLIED — every coinbase commitment ≠ ZERO"
  if h : powDigestBytesA (bridgeRootA QB
            (registryRootS QB [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
            (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO))
          = Specie.RefChainNative.b1Raw.bridgeRoot then
    have _ := genesis_bridgeRoot_is_the_header_field QB h
    IO.println "  ok    discharge bridge: the genesis bridge root IS b1Hdr.bridgeRoot"
  else
    IO.println "  FAIL  discharge bridge: the genesis bridge root is not the header's field"
    bad := bad + 1
  pure bad

def ringMain : IO Unit := do
  let mut bad := 0
  bad := bad + (← agree "ring genesis: the empty ring's ladder IS the exported ringRootGenesis"
                   (ringBytes (zRoot 8)) ringRootGenesis)
  bad := bad + (← agree "ring b1: the pruned depth-7 root IS the exported ringRootB1"
                   (ringBytes (subR leafA1 [slotOf 7 1] 7 0)) ringRootB1)
  bad := bad + (← agree "ring b2: the pruned depth-7 root IS the exported ringRootB2"
                   (ringBytes (subR leafA2 [slotOf 7 1, slotOf 7 2] 7 0)) ringRootB2)
  bad := bad + (← differ "discrimination: depositing into slot 2 instead of 1 DIFFERS"
                   (ringBytes (subR (fun k => if k = 2 then leafA1 (slotOf 7 1) else zRoot 1)
                      [2] 7 0)) ringRootB1)
  bad := bad + (← differ "discrimination: b1's root DIFFERS from genesis's" (ringBytes (subR leafA1 [slotOf 7 1] 7 0))
                   ringRootGenesis)
  bad := bad + (← differ "discrimination: b2's root DIFFERS from b1's"
                   (ringBytes (subR leafA2 [slotOf 7 1, slotOf 7 2] 7 0)) ringRootB1)
  bad := bad + (← differ "cb_leaves: commit H cb2 is NOT the zero word"
                   (ringBytes (commitA cb2 2)) (List.replicate 48 0))
  bad := bad + (← agree "bridge: the genesis bridge root IS the headers' bridgeRoot field"
                   (ringBytes (bridgeRootA QB
                      (registryRootS QB [(0, Specie.Machines.BridgeModel.sentinelEntry)] 30)
                      (nullifierRootS [(0, Specie.Machines.BridgeModel.sentinelNLeaf)] 30) (toA12 ZERO)))
                   Specie.RefChainNative.b1Raw.bridgeRoot)
  bad := bad + (← discharge)
  if bad == 0 then
    IO.println "RING: GREEN -- the three composed root theorems are DISCHARGED, their hypotheses supplied"
    IO.println "            by comparisons EXECUTED here (Lean's evaluator, not the kernel) and licensed by"
    IO.println "            the PROVED subS_holds and sub_zero from formal/kat/BridgeEval.lean."
  else
    IO.println s!"RING: RED -- {bad} comparison(s) failed"

end Specie.RefChainRingTwin

/-- `--run` looks for `main` at the ROOT namespace -/
def main : IO Unit := Specie.RefChainRingTwin.ringMain
