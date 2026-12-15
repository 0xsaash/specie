import Specie.Block.FreeSlot
import Specie.Block.HeaderRanges

/-!
Proves that along any valid chain history the coin state never runs out of free slots: fewer
than 2^30 - 4096 slots are live (`FreeSlot.Room`), so every block's operations can be placed.
The argument charges each occupied slot the larger of its amount and the 21,000-unit floor.
Immature coins are charged the same way, so moving a reward from the ring to its spendable slot
preserves the charge, and bridge reserves count at face value. A block can add two coinbase
floor premiums plus 42 units per transaction (through the security fee on one below-floor
output). The single-position model allows one more floor per block for lock change, unless the
lock-change floor rule holds. The total charge is bounded by the issuance budget, which follows
the height-linked halving schedule.
-/

set_option maxRecDepth 8000


namespace Specie.Block.RoomHistory

open Specie.Protocol Specie.Protocol.SupplyLedger Specie.Machines.LockAuth
open Specie.Block.BlockComposition Specie.Machines.SecFee
open Specie.Machines.BridgeModel

variable {Sig : Type}

/-- The charge of a coin: the larger of its amount and the 21,000-unit floor. -/
def coinWeight (n : Int) := max 21000 n
private def mark (c : Coin) : Coin := { c with amount := coinWeight c.amount }
private def marked (sc : StateCoins) : StateCoins := fun k => (sc k).map mark

private theorem weightedClear (sc : StateCoins) (k : Nat) :
    marked (clearL sc k) = clearL (marked sc) k := by
  funext j
  by_cases h : j = k <;> simp [marked, clearL, h]

private theorem weightedWrite (sc : StateCoins) (k : Nat) (c : Coin) :
    marked (writeL sc k c) = writeL (marked sc) k (mark c) := by
  funext j
  by_cases h : j = k <;> simp [marked, writeL, h]

private def markInput (i : Input Sig) : Input Sig := { i with coin := mark i.coin }
private theorem markedDeletes (ins : List (Input Sig)) (sc : StateCoins) :
    marked (ins.foldl (fun s i => clearL s i.slot) sc) =
      (ins.map markInput).foldl (fun s i => clearL s i.slot) (marked sc) := by
  induction ins generalizing sc with
  | nil => rfl
  | cons i ins ih => simp only [List.foldl_cons, List.map_cons]; rw [ih, weightedClear]; rfl

private theorem writes_le {Q : Params} {α : Type} (slot : α → Nat) (coin : α → Coin)
    (xs : List α) (sc : StateCoins) (range : ∀ x ∈ xs, slot x < Q.CAPACITY) :
    liveTotal Q (marked (xs.foldl (fun s x => writeL s (slot x) (coin x)) sc)) ≤
      liveTotal Q (marked sc) + (xs.map (fun x => coinWeight (coin x).amount)).sum := by
  induction xs generalizing sc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hi := ih (writeL sc (slot x) (coin x)) (fun y hy => range y (by simp [hy]))
    rw [weightedWrite] at hi
    have hx := range x (by simp)
    cases h : sc (slot x) with
    | none =>
      rw [liveTotal_write (by simp [marked, h] : marked sc (slot x) = none) hx] at hi
      simpa [mark, add_assoc] using hi
    | some c =>
      have hs : marked sc (slot x) = some (mark c) := by simp [marked, h]
      rw [liveTotal_write_occupied hs hx] at hi
      change _ ≤ _ + coinWeight _ - coinWeight _ + _ at hi
      have := le_max_left (21000 : Int) c.amount
      unfold coinWeight at *
      omega

def inputWeight (tx : Tx Sig) := (tx.inputs.map (fun i => coinWeight i.coin.amount)).sum
def outputWeight (tx : Tx Sig) := (tx.outputs.map (fun o => coinWeight o.coin.amount)).sum

private theorem txLedger {Q : Params} {sc : StateCoins} {txs : List (Tx Sig)} {k tx}
    (ok : TxStepOk Q sc txs k tx) :
    liveTotal Q (marked (applyTxL (runLedger sc txs k) tx)) ≤
      liveTotal Q (marked (runLedger sc txs k)) - inputWeight tx + outputWeight tx := by
  obtain ⟨hn, _, occ, _, ir, outRange⟩ := ok
  have hw := writes_le (Q := Q) Output.slot Output.coin tx.outputs
    (tx.inputs.foldl (fun s i => clearL s i.slot) (runLedger sc txs k)) outRange
  rw [markedDeletes, liveTotal_clear_list] at hw
  · simpa [applyTxL, inputWeight, outputWeight, List.map_map, Function.comp_def, markInput, mark] using hw
  · simpa [List.map_map, Function.comp_def, markInput] using hn
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨c,hc,ha⟩ := occ i hi
    exact ⟨mark c, by simp [marked,markInput,hc], by simp [markInput,mark,ha]⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact ir i hi

/-- Production rule: the floating output of every lock meets the floor. -/
def LockChangeFloor (tx : Tx Sig) : Prop :=
  ∀ a o mc, tx.kind = .lock a o mc → ∀ out ∈ tx.outputs, 21000 ≤ out.coin.amount

private theorem sum_mono {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private theorem fee_bound {H : Prim} (F : ProtocolFormulas H) {ht s : Int} (hh : 0 ≤ ht) (hs : 0 ≤ s) :
    H.secFee ht s ≤ s / 500 := by
  rw [F.secFee_def ht s hh hs, secFeeOf]
  rcases rate_cases ht with h|h|h|h|h|h <;> rw [h] <;> omega

/-- After fees and lock credits, a transaction adds at most 42 units (20 bps of a floor) of weight. -/
theorem transaction_weight {Q H} {sv : Word → Word → Sig → Prop} {ht bf st run tx}
    (v : ValidTx Q H sv ht bf st run tx) (F : ProtocolFormulas H)
    (hh : 0 ≤ ht) (hb : 0 ≤ bf) (floor : Q.FLOOR = 21000) (reg : 0 ≤ Q.REGISTRATION_FEE)
    (lock : LockChangeFloor tx) :
    outputWeight tx + H.secFee ht (sumIn tx) + lockCredit tx ≤ inputWeight tx + 42 := by
  have nonneg : 0 ≤ sumIn tx := by
    exact List.sum_nonneg (fun x hx => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx; exact (v.amounts.1 i hi).1)
  have covers : sumIn tx ≤ inputWeight tx := sum_mono tx.inputs _ _ (fun i _ => le_max_right _ _)
  have floorIn : 21000 ≤ inputWeight tx := by
    have hn := v.n_in.1
    unfold inputWeight
    cases he : tx.inputs with
    | nil => simp [he] at hn
    | cons i ins =>
      simp only [List.map_cons, List.sum_cons]
      have hp : (0 : Int) ≤ (ins.map (fun j => coinWeight j.coin.amount)).sum :=
        List.sum_nonneg (fun x hx => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact le_trans (by decide) (le_max_left _ _))
      exact le_trans (le_max_left _ _) (Int.le_add_of_nonneg_right hp)
  have rf : 0 ≤ H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length) := by
    rw [F.realizedFee_def]
    apply Int.ediv_nonneg _ (by decide)
    apply mul_nonneg hb
    cases ek : tx.kind <;> simp only [Kind.version, F.vsize_v1, F.vsize_v2, F.vsize_v3] <;> positivity
  have tailCredit : lockCredit tx ≤ tail Q tx := by
    cases ek : tx.kind <;> simp [tail, lockCredit, ek, reg]
  have con := v.conservation
  by_cases above : ∀ o ∈ tx.outputs, 21000 ≤ o.coin.amount
  · have eq : outputWeight tx = sumOut tx := by
      unfold outputWeight sumOut
      congr 1
      exact List.map_congr_left fun o ho => max_eq_right (above o ho)
    omega
  · push Not at above
    obtain ⟨o, ho, dust⟩ := above
    have hl : tx.outputs.length ≤ 1 := by
      by_contra! h
      exact (not_le_of_gt dust) (floor ▸ v.floor (Or.inl h) o ho)
    have one : tx.outputs = [o] := by
      cases he : tx.outputs with
      | nil => simp [he] at ho
      | cons x xs =>
        cases xs with
        | nil => have := (List.mem_singleton.mp (he ▸ ho)).symm; simp [this]
        | cons y ys => simp [he] at hl
    have wo : outputWeight tx = 21000 := by simp [outputWeight, one, coinWeight, max_eq_left dust.le]
    have noCredit : lockCredit tx = 0 := by
      cases ek : tx.kind with
      | spend | register => simp [lockCredit, ek]
      | lock a op mc => exact False.elim ((not_le_of_gt dust) (lock a op mc ek o ho))
    have fee := fee_bound F hh nonneg
    omega

/-- A one-in, one-out consolidation at the terminal rate can move 42 units to coinbase. -/
theorem consolidation_fee_example :
    let sec := secFeeOf (11 * 210000) 21000
    let output := 21000 - 1 - sec
    output = 20957 ∧ coinWeight output + sec = coinWeight 21000 + 42 := by decide

private theorem transaction_weight_legacy {Q H} {sv : Word → Word → Sig → Prop} {ht bf st run tx}
    (v : ValidTx Q H sv ht bf st run tx) (F : ProtocolFormulas H)
    (hh : 0 ≤ ht) (hb : 0 ≤ bf) (floor : Q.FLOOR = 21000) (reg : 0 ≤ Q.REGISTRATION_FEE) :
    outputWeight tx + H.secFee ht (sumIn tx) + lockCredit tx ≤ inputWeight tx + 42 + 21000 := by
  by_cases hasFloor : LockChangeFloor tx
  · linarith [transaction_weight v F hh hb floor reg hasFloor]
  · unfold LockChangeFloor at hasFloor
    push Not at hasFloor
    obtain ⟨a, op, mc, kind, out, ho, dust⟩ := hasFloor
    have length := v.n_out
    rw [kind] at length
    have one : tx.outputs = [out] := by
      cases he : tx.outputs with
      | nil => simp [he] at ho
      | cons x xs =>
        cases xs with
        | nil => have := (List.mem_singleton.mp (he ▸ ho)).symm; simp [this]
        | cons y ys => simp [he] at length
    have wo : outputWeight tx = 21000 := by simp [outputWeight, one, coinWeight, max_eq_left dust.le]
    have covers : sumIn tx ≤ inputWeight tx := sum_mono tx.inputs _ _ (fun i _ => le_max_right _ _)
    have rf : 0 ≤ H.realizedFee bf (H.vsize tx.kind.version tx.inputs.length tx.outputs.length) := by
      rw [F.realizedFee_def, kind, Kind.version, F.vsize_v2]
      apply Int.ediv_nonneg (mul_nonneg hb (by positivity)) (by decide)
    have con := v.conservation
    have opOut := (v.amounts.2.1 out ho).1
    simp only [tail, kind, sumOut, one, List.map_singleton, List.sum_singleton] at con
    rw [kind, one] at rf
    simp only [lockCredit, kind, wo]
    linarith

private theorem runWeight {Q : Params} {H : Prim} (b : Body Sig) (sc : StateCoins) (hh extra : Int) (ex : 0 ≤ extra)
    (steps : ∀ k : Nat, ∀ tx ∈ b.txs[k]?, TxStepOk Q sc b.txs k tx)
    (rules : ∀ k : Nat, ∀ tx ∈ b.txs[k]?, outputWeight tx + H.secFee hh (sumIn tx) + lockCredit tx ≤
      inputWeight tx + 42 + (if k+1 = b.txs.length then extra else 0)) :
    ∀ n, n ≤ b.txs.length →
    liveTotal Q (marked (runLedger sc b.txs n)) +
      ((b.txs.take n).map (fun tx => H.secFee hh (sumIn tx))).sum +
      ((b.txs.take n).map lockCredit).sum ≤ liveTotal Q (marked sc) + 42 * n + (if n = b.txs.length then extra else 0) := by
  intro n
  induction n with
  | zero => simp only [runLedger, List.take_zero, List.map_nil, List.sum_nil, add_zero, Nat.cast_zero, mul_zero]; split <;> omega
  | succ k ih =>
    intro hk
    have hk' : k < b.txs.length := by omega
    let tx := b.txs[k]
    have atK : b.txs[k]? = some tx := List.getElem?_eq_getElem hk'
    have h := txLedger (steps k tx atK)
    have g := rules k tx atK
    have prev := ih (by omega)
    simp only [runLedger, atK, List.take_succ_eq_append_getElem hk', List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, Nat.cast_succ]
    rw [ite_eq_right (Nat.ne_of_lt hk')] at prev
    dsimp [tx] at *
    linarith

private def totalWeight (Q : Params) (d : Nat) (sc : StateCoins) (coins : RingCoins) (reg : RegistryM) :=
  liveTotal Q (marked sc) + ringTotal (Specie.RingModel.ringSlots d) (fun k => (coins k).map mark) +
    reserveTotal (2^30) reg

private theorem cbWeight (cs : List Coin) (pos : ∀ c ∈ cs, 0 ≤ c.amount) :
    (cs.map (fun c => coinWeight c.amount)).sum ≤ (cs.map Coin.amount).sum + 21000 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h := ih (fun x hx => pos x (by simp [hx]))
    have := pos c (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    unfold coinWeight at *
    omega

/-- The reserve pays each release's net and coinbase fee exactly once, even with per-release fees. -/
theorem gross_sum {α : Type} (xs : List α) (gross net fee : α → Int)
    (split : ∀ x ∈ xs, gross x = net x + fee x) :
    (xs.map gross).sum = (xs.map net).sum + (xs.map fee).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun y hy => split y (List.mem_cons_of_mem _ hy))
    have head := split x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    omega

open SupplyBlock

private theorem blockWeight {Q : Params} {H : Prim} {d : Nat}
    (V : ValidBlock Q H sv hid dec pow (Specie.RingModel.ringPopM d) (Specie.RingModel.ringStepM d)
      rr (BridgeStepM Q H) br ra ctx st hdr (b : Body Sig) st' ring' bridge')
    (F : ProtocolFormulas H) (capF : Specie.Block.ClassShape.CapacityFormula H)
    (fl : Q.FLOOR = 21000) (reg : 0 ≤ Q.REGISTRATION_FEE) (maxLoad : Q.MAX_BLOCK_LOAD = 512)
    (hcb : Q.MAXCB = 2) (height : 0 ≤ hdr.height) (bf : 0 ≤ hdr.baseFee)
    (extra : Int) (ex : 0 ≤ extra)
    (locks : ∀ k : Nat, ∀ tx ∈ b.txs[k]?, LockChangeFloor tx ∨ (k+1 = b.txs.length ∧ extra = 21000))
    (inv : StateInv Q H sc st) (rinv : RingInv H coins ctx.ring) (rs : RegSupport (2^30) ctx.bridge.reg)
    (inz : ∀ k : Nat, ∀ tx ∈ b.txs[k]?, ∀ i ∈ tx.inputs, commit H i.coin ≠ ZERO)
    (sa : ∀ k : Nat, ∀ tx ∈ b.txs[k]?, SpendsAgree H (runLedger sc b.txs k) tx) :
    totalWeight Q d (nextLedger H sc b (mpsOf coins (Specie.RingModel.slotOf d hdr.height) b.matured))
      (coinsNext d coins hdr.height b.coinbase) bridge'.reg ≤
      totalWeight Q d sc coins ctx.bridge.reg + H.emission hdr.height + 63504 + extra := by
  let slot := Specie.RingModel.slotOf d hdr.height
  let mps := mpsOf coins slot b.matured
  have heq : b.matured.map Prod.fst = (coins slot).map (commit H) :=
    V.matured_from_ring.trans (rinv.shape slot).1
  have hs := mpsOf_slots (H := H) heq
  have hm := writes_le (Q := Q) Prod.snd Prod.fst mps (runLedger sc b.txs b.txs.length) (by
    intro m hm
    have hmem : m.2 ∈ b.matured.map Prod.snd := hs ▸ List.mem_map_of_mem (f := Prod.snd) hm
    exact (V.inserts_empty _ (List.mem_append_left _ hmem)).1)
  have hr := writes_le (Q := Q) Release.slot (releaseCoin H) b.releases
    (mps.foldl (fun s m => writeL s m.2 m.1) (runLedger sc b.txs b.txs.length)) (by
      intro r hr; exact (V.inserts_empty _ (List.mem_append_right _ (List.mem_map_of_mem hr))).1)
  have relw : b.releases.map (fun r => coinWeight (releaseCoin H r).amount) = b.releases.map Release.net := by
    apply List.map_congr_left
    intro r hr
    apply max_eq_right
    change 21000 ≤ r.net
    have amounts := V.release_amounts r hr
    omega
  rw [relw] at hr
  have txw := runWeight (Q := Q) (H := H) b sc hdr.height extra ex
    (fun k tx ht => txStepOk_of_validBlock inv V.txs V.no_reuse inz sa k tx ht)
    (fun k tx hk => by
      rcases locks k tx hk with hasFloor | ⟨last, rfl⟩
      · have := transaction_weight (V.txs k tx hk) F height bf fl reg hasFloor
        split <;> omega
      · rw [ite_eq_left last]
        exact transaction_weight_legacy (V.txs k tx hk) F height bf fl reg)
    b.txs.length (by rfl)
  rw [List.take_length, ite_eq_left rfl] at txw
  have mfirst : mps.map Prod.fst = coins slot := by
    apply maturedPairs_fst
    rw [List.length_map]; exact (mpsOf_len (H := H) heq).le
  have wm := congrArg (fun cs : List Coin => (cs.map (fun c => coinWeight c.amount)).sum) mfirst
  simp only [List.map_map, Function.comp_def] at wm
  have rstep := ringTotal_replace (ringSlot_lt_model d hdr.height)
    (fun k => (coins k).map mark) (b.coinbase.map mark)
  have ringMap : (fun k => (coinsNext d coins hdr.height b.coinbase k).map mark) =
      fun k => if k = slot then b.coinbase.map mark else (coins k).map mark := by
    funext k; change (if k = slot then b.coinbase else coins k).map mark = _; split <;> rfl
  simp only [List.map_map, Function.comp_def, mark] at rstep
  have hcbw := cbWeight b.coinbase (fun c hc => (V.cb_amounts c hc).1)
  have balance := (bridgeStep_reserve rs V.bridge).2
  have releaseSplit := gross_sum b.releases Release.gross Release.net
    (fun r => releaseFee Q H hdr.height r.gross) (by
      intro r hr
      have net := (V.release_amounts r hr).2.2.2.1
      omega)
  have reward := V.cb_emission
  have load := V.capacity
  rw [capF.load_def, maxLoad, max_le_iff] at load
  have inputs := List.length_le_sum_of_one_le (b.txs.map (fun tx => tx.inputs.length)) (by
    intro i hi; obtain ⟨tx, ht, rfl⟩ := List.mem_map.mp hi
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ht; exact (V.txs k tx hk).n_in.1)
  simp only [List.length_map] at inputs
  have ntx : (b.txs.length : Int) ≤ 512 := le_trans (by exact_mod_cast inputs) load.1
  have ncb : (b.coinbase.length : Int) ≤ 2 := by exact_mod_cast hcb ▸ V.cb_count.2
  unfold totalWeight
  rw [ringMap]
  change liveTotal Q (marked (b.releases.foldl _ _)) + _ + _ ≤ _
  simp only [slot, mps, Specie.RingModel.ringSlots, Specie.RingModel.slotOf, Nat.cast_pow, Nat.cast_ofNat] at *
  rw [rstep, balance, releaseSplit]
  rw [wm] at hm
  rw [reward] at hcbw
  linarith only [hm, hr, txw, hcbw, ntx, ncb]

private def subsidy (n : Nat) : Nat := 50000000 / 2^(n / 210000)
private def bank (n : Nat) : Nat := (420000 - n % 210000) * subsidy n

private theorem bank_step (n : Nat) : bank (n+1) + subsidy (n+1) ≤ bank n := by
  by_cases same : (n + 1) / 210000 = n / 210000
  · have rem : (n+1)%210000 = n%210000 + 1 := by omega
    have coeff : 420000 - n % 210000 = 420000 - (n+1)%210000 + 1 := by omega
    unfold bank subsidy
    rw [same, coeff, Nat.add_mul]; simp
  · have e : (n+1)/210000 = n/210000 + 1 := by omega
    have old : n%210000 = 209999 := by omega
    have newr : (n+1)%210000 = 0 := by omega
    have half : subsidy (n+1) = subsidy n / 2 := by
      unfold subsidy; rw [e, pow_succ, Nat.div_div_eq_div_mul]
    simp only [bank, old, newr, Nat.sub_zero, half]
    omega

private theorem emission_step {H : Prim} (F : ProtocolFormulas H) (n : Nat) :
    H.emission (n+1 : Nat) + (bank (n+1) : Int) ≤ bank n := by
  have he := F.emission_def (n+1 : Nat) (by positivity)
  have era : (((n+1 : Nat) : Int) / 210000).toNat = (n+1) / 210000 := by omega
  rw [he, era]
  have sub : (subsidy (n+1) : Int) = 50000000 / 2^((n+1)/210000) := by
    unfold subsidy; push_cast; rfl
  rw [← sub, add_comm]
  exact_mod_cast bank_step n

private def ResNonneg (r : RegistryM) := ∀ i e, r i = some e → 0 ≤ e.balance

private theorem reserves_step {Q H} {txs : List (Tx Sig)} (h : BridgeStepM Q H b txs rels b')
    (pos : ResNonneg b.reg)
    (locks : ∀ tx ∈ txs, 0 ≤ lockCredit tx) : ResNonneg b'.reg := by
  obtain ⟨r, ps, txSteps, _, relSteps⟩ := h
  have txpos {reg reg' : RegistryM} {p p'} {xs : List (Tx Sig)} (step : TxsStep reg p xs reg' p')
      (start : ResNonneg reg) (credit : ∀ tx ∈ xs, 0 ≤ lockCredit tx) : ResNonneg reg' := by
    induction xs generalizing reg p with
    | nil => exact step.1 ▸ start
    | cons x xs ih =>
      obtain ⟨mid, pm, sx, rest⟩ := step
      apply ih rest _ (fun tx hx => credit tx (by simp [hx]))
      have amt := credit x (by simp)
      unfold TxStep at sx
      cases ek : x.kind with
      | spend => rw [ek] at sx; rw [sx.1]; exact start
      | lock a o mc =>
        rw [ek] at sx
        obtain ⟨i, ⟨old, ho, _⟩, rfl⟩ := sx.1
        intro j z hz
        by_cases eq : j = i
        · subst j; rw [updateBalance_at, ho] at hz
          simp only [Option.map_some, Option.some.injEq] at hz
          subst z; exact add_nonneg (start i old ho) (by simpa [lockCredit, ek] using amt)
        · rw [updateBalance_ne _ _ _ _ eq] at hz; exact start j z hz
      | register cid pars =>
        rw [ek] at sx
        obtain ⟨_, j, lo, old, _, _, low, rfl, _⟩ := sx
        intro i z hz
        dsimp only at hz
        split at hz
        · cases hz; exact le_rfl
        · split at hz
          · cases hz; exact start lo old low.1
          · exact start i z hz
  have relpos {start finish : BridgeM} {xs : List Release} (steps : ReleasesStep Q H start xs finish)
      (hp : ResNonneg start.reg) : ResNonneg finish.reg := by
    induction xs generalizing start with
    | nil => exact steps ▸ hp
    | cons x xs ih =>
      obtain ⟨mid, sx, rest⟩ := steps
      obtain ⟨i, old, ho, _, cover, updated⟩ := sx.2.1
      apply ih rest
      rw [updated]
      intro j z hz
      by_cases eq : j = i
      · subst j; rw [updateBalance_at, ho] at hz
        simp only [Option.map_some, Option.some.injEq] at hz
        subst z; exact sub_nonneg.mpr cover
      · rw [updateBalance_ne _ _ _ _ eq] at hz; exact hp j z hz
  exact relpos relSteps (txpos txSteps pos locks)

private theorem occupied_le {Q : Params} {H : Prim} {d : Nat} {s : State} {sc : StateCoins}
    (cap : Q.CAPACITY = 1073741824) (inv : StateInv Q H sc s) (coins : RingCoins)
    (rp : ResNonneg reg) : 21000 * (FreeSlot.liveCount s : Int) ≤ totalWeight Q d sc coins reg := by
  classical
  have point (k : Nat) : (if s k ≠ ZERO then (21000 : Int) else 0) ≤ amountAt (marked sc) k := by
    cases h : sc k with
    | none => have hz := (inv.none_iff_zero k).1 h; simp [hz, amountAt, marked, h]
    | some c =>
      have nz : s k ≠ ZERO := fun hz => by have := (inv.none_iff_zero k).2 hz; simp_all
      simp [amountAt, marked, h, mark, nz, coinWeight]
  have bound := Finset.sum_le_sum (s := Finset.range (2^30)) (fun k _ => point k)
  have hl : 21000 * (FreeSlot.liveCount s : Int) ≤ liveTotal Q (marked sc) := by
    unfold liveTotal FreeSlot.liveCount
    rw [← Finset.sum_filter] at bound
    simpa only [cap, show (2 : Nat)^30 = 1073741824 by decide, Finset.sum_const, nsmul_eq_mul, mul_comm (21000 : Int)] using bound
  have hr : 0 ≤ ringTotal (Specie.RingModel.ringSlots d) (fun k => (coins k).map mark) := by
    apply Finset.sum_nonneg; intro i _
    apply List.sum_nonneg; intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨c, ⟨old, _, rfl⟩, rfl⟩ := hx
    exact le_trans (by decide : (0:Int) ≤ 21000) (le_max_left _ _)
  have hb : 0 ≤ reserveTotal (2^30) reg := by
    apply Finset.sum_nonneg; intro k _
    unfold balanceAt
    split
    · exact le_rfl
    · rename_i e he; exact rp _ _ he
  unfold totalWeight
  linarith

open ChainHistory HeaderRanges

private theorem historyBound {Q : Params} {H : Prim} {d : Nat} {bs : List (Header × Body Sig × Nat)}
    (chain : Chained d Q H sv hid dec pow rr br ra g st ring bridge sc coins is_
      tip st' ring' bridge' sc' coins' os bs)
    (F : ProtocolFormulas H) (capF : ClassShape.CapacityFormula H) (fl : Q.FLOOR = 21000)
    (reg : 0 ≤ Q.REGISTRATION_FEE) (maxLoad : Q.MAX_BLOCK_LOAD = 512)
    (caps : Q.CAPACITY = 1073741824)
    (extra : Int) (ex : 0 ≤ extra)
    (locks : ∀ b ∈ bs, ∀ k : Nat, ∀ tx ∈ b.2.1.txs[k]?,
      LockChangeFloor tx ∨ (k+1 = b.2.1.txs.length ∧ extra = 21000))
    (inv : StateInv Q H sc st) (rinv : RingInv H coins ring) (rs : RegSupport (2^30) bridge.reg)
    (pos : ResNonneg bridge.reg) (bf : BFOk g) (ht : 0 ≤ g.height)
    (budget : totalWeight Q d sc coins bridge.reg + bank g.height.toNat ≤
      21000000000000 + (63504 + extra) * g.height) :
    21000 * (FreeSlot.liveCount st' : Int) ≤ 21000000000000 + (63504 + extra) * tip.height := by
  induction chain with
  | nil g st ring br sc coins gs =>
    have h := occupied_le (d := d) caps inv coins pos
    linarith [Int.natCast_nonneg (bank g.height.toNat)]
  | @step prev state r b s cs gs ws on ctx hdr body tgt sn rn bn tip sfinal rfinal bfinal scfinal csfinal os tailBlocks
      hpar hring hbr V hmaxcb inz relnz sa work tail ih =>
    subst prev; subst r; subst b
    have hn := V.height
    have hhb : 0 ≤ hdr.height := by omega
    have hbf := bfOk_step F V bf
    have hlocks := locks (hdr, body, tgt) List.mem_cons_self
    have move := blockWeight V F capF fl reg maxLoad hmaxcb hhb (le_trans (by decide) hbf.1)
      extra ex hlocks inv rinv rs inz sa
    obtain ⟨inv', ri', rs'⟩ := run_extend_invariants d V inv rinv rs hmaxcb inz relnz sa
    have pos' := reserves_step V.bridge pos (by
      intro tx ht
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ht
      have vt := V.txs k tx hk
      cases ek : tx.kind with
      | spend | register => simp [lockCredit, ek]
      | lock a o mc => simpa [lockCredit, ek] using (show 0 ≤ a from le_trans (by omega) (vt.lock_amount a o mc ek).1))
    have step := emission_step F ctx.parent.height.toNat
    have heq : ((ctx.parent.height.toNat + 1 : Nat) : Int) = hdr.height := by omega
    have en : ctx.parent.height.toNat + 1 = hdr.height.toNat := by omega
    rw [heq, en] at step
    exact ih (fun block hb => locks block (List.mem_cons_of_mem _ hb)) inv' ri' rs' pos' hbf hhb (by rw [hn] at *; linarith only [move, budget, step])

/-- Room holds if lock change meets the floor, except one extra floor on a block's last transaction. -/
theorem room_of_policy {Q : Params} {H : Prim} {bs : List (Header × Body Sig × Nat)}
    (chain : Chained d Q H sv hid dec pow rr br ra g emptyState genesisRing genesisBridge
      genesisLedger genesisCoins zeroGroups tip st ring bridge sc coins os bs)
    (F : ProtocolFormulas H) (capF : ClassShape.CapacityFormula H) (floor : Q.FLOOR = 21000)
    (reg : 0 ≤ Q.REGISTRATION_FEE) (maxLoad : Q.MAX_BLOCK_LOAD = 512) (cap : Q.CAPACITY = 1073741824)
    (genesis : g.height = 0) (genFee : BFOk g) (height : tip.height ≤ 16777214)
    (extra : Int) (ex : 0 ≤ extra) (bounded : extra ≤ 21000)
    (locks : ∀ b ∈ bs, ∀ k : Nat, ∀ tx ∈ b.2.1.txs[k]?,
      LockChangeFloor tx ∨ (k+1 = b.2.1.txs.length ∧ extra = 21000)) : FreeSlot.Room st := by
  have pos : ResNonneg genesisBridge.reg := by
    intro k e he
    change (if k = 0 then some sentinelEntry else none) = some e at he
    split at he <;> cases he
    exact le_rfl
  have zero : totalWeight Q d genesisLedger genesisCoins genesisBridge.reg = 0 := by
    unfold totalWeight
    have ml : marked genesisLedger = genesisLedger := rfl
    rw [ml, liveTotal_genesis, ringTotal_of_empty (coins := fun k => (genesisCoins k).map mark) (fun _ => rfl), reserveTotal_genesis]
    norm_num
  have h := historyBound chain F capF floor reg maxLoad cap extra ex locks (stateInv_genesis Q H)
    (ringInv_genesis H) (regSupport_genesis (by decide)) pos genFee (by omega)
    (by rw [zero, genesis]; norm_num [bank, subsidy])
  have final := mul_le_mul_of_nonneg_left height (show 0 ≤ 63504 + extra by omega)
  unfold FreeSlot.Room
  omega

/-- Room holds on production histories, where lock change meets the floor. -/
theorem room_of_chain {Q : Params} {H : Prim} {bs : List (Header × Body Sig × Nat)}
    (chain : Chained d Q H sv hid dec pow rr br ra g emptyState genesisRing genesisBridge
      genesisLedger genesisCoins zeroGroups tip st ring bridge sc coins os bs)
    (F : ProtocolFormulas H) (capF : ClassShape.CapacityFormula H) (floor : Q.FLOOR = 21000)
    (reg : 0 ≤ Q.REGISTRATION_FEE) (maxLoad : Q.MAX_BLOCK_LOAD = 512) (cap : Q.CAPACITY = 1073741824)
    (genesis : g.height = 0) (genFee : BFOk g) (height : tip.height ≤ 16777214)
    (locks : ∀ b ∈ bs, ∀ tx ∈ b.2.1.txs, LockChangeFloor tx) : FreeSlot.Room st :=
  room_of_policy chain F capF floor reg maxLoad cap genesis genFee height 0 (by decide) (by decide)
    (fun b hb k tx hk => Or.inl (locks b hb tx (List.mem_of_getElem? hk)))

end Specie.Block.RoomHistory
