import Specie.Block.CV2PayloadInst
import Specie.Block.Sha256CR

/-!
Leaf encoding injectivity and segmentation for the block payload root; no cryptography is used.
Everything is combinatorics of byte strings under explicit range hypotheses that the decoder
supplies (u32 limbs, amounts below 2^64, coinbase counts below 256, matured slots below 2^32).
The coinbase leaf determines its output list, the matured leaf its slot list, and a release leaf
the release record fields it carries. Equal leaf lists give equal coinbase, matured slots,
transactions and releases: the matured leaf is peeled by position (its length class equals that
of release leaves), and the tail is split by length class (transaction 3, release 0 mod 4).
The closing results show each hypothesis is needed: without the tail discriminator, the release
and witness pairing, or the u64 range, distinct bodies can produce the same leaf list.
-/

set_option autoImplicit false

namespace Specie.HP3

open Specie.CV2 Specie.CV2.Enc Specie.CV2.Inst Specie.CV2.Sha256 Specie.Protocol Specie.Machines.LockAuth


def u64dec (b : Array UInt8) : Nat :=
  (b.getD 0 0).toNat + 256 * (b.getD 1 0).toNat + 65536 * (b.getD 2 0).toNat
    + 16777216 * (b.getD 3 0).toNat + 4294967296 * (b.getD 4 0).toNat
    + 1099511627776 * (b.getD 5 0).toNat + 281474976710656 * (b.getD 6 0).toNat
    + 72057594037927936 * (b.getD 7 0).toNat

theorem u64dec_u64le {a : Nat} (ha : a < 18446744073709551616) : u64dec (u64le a) = a := by
  simp only [u64le, u64dec, List.range, List.range.loop, List.foldl, Array.getD]
  simp
  omega

theorem u64le_inj {a b : Nat} (ha : a < 18446744073709551616) (hb : b < 18446744073709551616)
    (h : u64le a = u64le b) : a = b := by
  rw [← u64dec_u64le ha, ← u64dec_u64le hb, h]

theorem u64le_size (a : Nat) : (u64le a).size = 8 := by
  simp [u64le, List.range, List.range.loop, List.foldl]
theorem u32le_size (a : Nat) : (u32le a).size = 4 := by
  simp [u32le, List.range, List.range.loop, List.foldl]
theorem word48_size (xs : List Nat) : (word48 xs).size = 48 := by
  simp [word48, List.range, List.range.loop, List.foldl, u32le_size]


/-- A `flatMap` of fixed-width records is injective when each record encoding is. -/
theorem flatMap_inj_fixed {α β : Type} (f : α → List β) (W : Nat) (hW : 0 < W) :
    ∀ (l1 l2 : List α), (∀ x ∈ l1, (f x).length = W) → (∀ x ∈ l2, (f x).length = W) →
      (∀ x ∈ l1, ∀ y ∈ l2, f x = f y → x = y) → l1.flatMap f = l2.flatMap f → l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ h2 _ h
    cases l2 with
    | nil => rfl
    | cons y t =>
      have := congrArg List.length h
      have hy := h2 y (by simp)
      simp [hy] at this
      omega
  | cons x t ih =>
    intro l2 h1 h2 hi h
    cases l2 with
    | nil =>
      have := congrArg List.length h
      have hx := h1 x (by simp)
      simp [hx] at this
      omega
    | cons y t2 =>
      simp only [List.flatMap_cons] at h
      have hx := h1 x (by simp)
      have hy := h2 y (by simp)
      obtain ⟨e1, e2⟩ := List.append_inj h (by rw [hx, hy])
      have hxy := hi x (by simp) y (by simp) e1
      subst hxy
      rw [ih t2 (fun z hz => h1 z (by simp [hz])) (fun z hz => h2 z (by simp [hz]))
        (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb])) e2]


theorem cb_foldl_toList (ps : List (Nat × List Nat)) (init : Array UInt8) :
    (ps.foldl (fun a p => a ++ u64le p.1 ++ word48 p.2) init).toList
      = init.toList ++ ps.flatMap (fun p => (u64le p.1).toList ++ (word48 p.2).toList) := by
  induction ps generalizing init with
  | nil => simp
  | cons p t ih =>
    simp only [List.foldl_cons, ih, List.flatMap_cons, Array.toList_append]
    simp [List.append_assoc]

/-- The coinbase leaf determines the output list, given count, u64 amount and u32 limb ranges. -/
theorem coinbaseLeafC_inj (o1 o2 : List (Int × Word)) (hl1 : o1.length < 256) (hl2 : o2.length < 256)
    (ha1 : ∀ p ∈ o1, 0 ≤ p.1 ∧ p.1 < 18446744073709551616)
    (ha2 : ∀ p ∈ o2, 0 ≤ p.1 ∧ p.1 < 18446744073709551616)
    (hw1 : ∀ p ∈ o1, LimbsU32 p.2) (hw2 : ∀ p ∈ o2, LimbsU32 p.2)
    (h : coinbaseLeafC o1 = coinbaseLeafC o2) : o1 = o2 := by
  unfold coinbaseLeafC coinbaseLeaf at h
  rw [cb_foldl_toList, cb_foldl_toList] at h
  simp only [List.length_map, List.flatMap_map] at h
  have h1 : [UInt8.ofNat o1.length] ++ o1.flatMap (fun p => (u64le p.1.toNat).toList ++ (word48 (limbsOf p.2)).toList)
      = [UInt8.ofNat o2.length] ++ o2.flatMap (fun p => (u64le p.1.toNat).toList ++ (word48 (limbsOf p.2)).toList) := by
    simpa using h
  obtain ⟨hc, hf⟩ := List.append_inj h1 rfl
  have hcnt : o1.length = o2.length := by
    have := congrArg UInt8.toNat (List.singleton_inj.mp hc)
    simp at this
    omega
  refine flatMap_inj_fixed _ 56 (by omega) o1 o2 ?_ ?_ ?_ hf
  · intro x _; simp [u64le_size, word48_size]
  · intro x _; simp [u64le_size, word48_size]
  · intro x hx y hy hxy
    obtain ⟨e1, e2⟩ := List.append_inj hxy (by simp [u64le_size])
    have e1' := Array.toList_inj.mp e1
    have e2' := Array.toList_inj.mp e2
    have a1 := ha1 x hx
    have a2 := ha2 y hy
    have hn : x.1.toNat = y.1.toNat :=
      u64le_inj (by omega) (by omega) e1'
    have hx1 : x.1 = y.1 := by omega
    have hx2 : x.2 = y.2 := wordBytes_inj (hw1 x hx) (hw2 y hy) e2'
    exact Prod.ext hx1 hx2

theorem flatMap_length_const {α : Type} (f : α → List UInt8) (W : Nat) (hf : ∀ x, (f x).length = W) :
    ∀ l : List α, (l.flatMap f).length = l.length * W
  | [] => by simp
  | x :: t => by
    simp only [List.flatMap_cons, List.length_append, hf, flatMap_length_const f W hf t, List.length_cons]
    ring

/-- The coinbase leaf is `1 + 56 n` bytes for `n` outputs. -/
theorem coinbaseLeafC_length (o : List (Int × Word)) : (coinbaseLeafC o).length = 1 + o.length * 56 := by
  unfold coinbaseLeafC coinbaseLeaf
  rw [cb_foldl_toList, List.length_append]
  have h1 : ∀ x : UInt8, (#[x] : Array UInt8).toList.length = 1 := fun _ => rfl
  rw [h1, List.flatMap_map, flatMap_length_const _ 56 (fun x => by simp [u64le_size, word48_size])]


theorem mat_foldl_toList (ss : List Nat) (init : Array UInt8) :
    (ss.foldl (fun a s => a ++ u32le s) init).toList
      = init.toList ++ ss.flatMap (fun s => (u32le s).toList) := by
  induction ss generalizing init with
  | nil => simp
  | cons s t ih =>
    simp only [List.foldl_cons, ih, List.flatMap_cons, Array.toList_append]
    simp [List.append_assoc]

/-- The matured leaf is `4(1+n)` bytes for `n` slots, the same length class as release leaves. -/
theorem maturedLeafC_length (slots : List Nat) :
    (maturedLeafC slots).length = 4 + slots.length * 4 := by
  unfold maturedLeafC maturedLeaf
  rw [Array.toList_append, mat_foldl_toList, List.length_append]
  have h4 : (u32le slots.length).toList.length = 4 := by simp [u32le_size]
  rw [h4, List.length_append, flatMap_length_const _ 4 (fun x => by simp [u32le_size])]
  simp

/-- The matured leaf determines the slot list, given a count below 2^32 and u32 slots. -/
theorem maturedLeafC_inj (s1 s2 : List Nat)
    (hl1 : s1.length < 4294967296) (hl2 : s2.length < 4294967296)
    (hs1 : ∀ s ∈ s1, s < 4294967296) (hs2 : ∀ s ∈ s2, s < 4294967296)
    (h : maturedLeafC s1 = maturedLeafC s2) : s1 = s2 := by
  unfold maturedLeafC maturedLeaf at h
  rw [Array.toList_append, Array.toList_append, mat_foldl_toList, mat_foldl_toList] at h
  obtain ⟨hc, hf⟩ := List.append_inj h (by simp [u32le_size])
  have hcnt : s1.length = s2.length := u32le_inj hl1 hl2 (Array.toList_inj.mp hc)
  exact flatMap_inj_fixed _ 4 (by omega) s1 s2
    (fun x _ => by simp [u32le_size]) (fun x _ => by simp [u32le_size])
    (fun x hx y hy hxy => u32le_inj (hs1 x hx) (hs2 y hy) (Array.toList_inj.mp hxy)) hf


/-- A release leaf is 188 bytes, so its length class is 0 mod 4. -/
theorem releaseLeafC_length (r : Release) (W : WireWitness) : (releaseLeafC r W).length = 188 := by
  unfold releaseLeafC releaseLeaf
  simp only [Array.toList_append, List.length_append, Array.length_toList, word48_size, u64le_size, u32le_size,
    sha256_size]

private theorem release_wire_fields (amount : Release → Int) (r r' : Release) (wit wit' : Array UInt8)
    (hc : LimbsU32 r.chain) (hc' : LimbsU32 r'.chain) (hd : LimbsU32 r.dest) (hd' : LimbsU32 r'.dest)
    (hn : LimbsU32 r.nf) (hn' : LimbsU32 r'.nf)
    (bounds : 0 ≤ amount r ∧ amount r < 18446744073709551616)
    (bounds' : 0 ≤ amount r' ∧ amount r' < 18446744073709551616)
    (hs : r.slot < 4294967296) (hs' : r'.slot < 4294967296)
    (h : (releaseLeaf (limbsOf r.chain) (amount r).toNat (limbsOf r.dest) (limbsOf r.nf) r.slot wit).toList =
      (releaseLeaf (limbsOf r'.chain) (amount r').toNat (limbsOf r'.dest) (limbsOf r'.nf) r'.slot wit').toList) :
    r.chain = r'.chain ∧ r.nf = r'.nf ∧ amount r = amount r' ∧ r.dest = r'.dest ∧ r.slot = r'.slot := by
  unfold releaseLeaf at h
  simp only [Array.toList_append] at h
  obtain ⟨h1, -⟩ := List.append_inj' h (by simp [sha256_size])
  obtain ⟨h2, e5⟩ := List.append_inj' h1 (by simp [u32le_size])
  obtain ⟨h3, e4⟩ := List.append_inj' h2 (by simp [word48_size])
  obtain ⟨h4, e3⟩ := List.append_inj' h3 (by simp [word48_size])
  obtain ⟨e1, e2⟩ := List.append_inj' h4 (by simp [u64le_size])
  have ec : r.chain = r'.chain := wordBytes_inj hc hc' (Array.toList_inj.mp e1)
  have en : (amount r).toNat = (amount r').toNat := u64le_inj (by omega) (by omega) (Array.toList_inj.mp e2)
  have ed : r.dest = r'.dest := wordBytes_inj hd hd' (Array.toList_inj.mp e3)
  have ef : r.nf = r'.nf := wordBytes_inj hn hn' (Array.toList_inj.mp e4)
  have es : r.slot = r'.slot := u32le_inj hs hs' (Array.toList_inj.mp e5)
  exact ⟨ec, ef, by omega, ed, es⟩

/-- Net-format release leaves determine exactly the fields carried on that wire. -/
theorem legacyReleaseLeafC_fields (r r' : Release) (W W' : WireWitness)
    (hc : LimbsU32 r.chain) (hc' : LimbsU32 r'.chain) (hd : LimbsU32 r.dest) (hd' : LimbsU32 r'.dest)
    (hn : LimbsU32 r.nf) (hn' : LimbsU32 r'.nf)
    (hnet : 0 ≤ r.net ∧ r.net < 18446744073709551616) (hnet' : 0 ≤ r'.net ∧ r'.net < 18446744073709551616)
    (hs : r.slot < 4294967296) (hs' : r'.slot < 4294967296)
    (h : releaseLeafC r W = releaseLeafC r' W') :
    r.chain = r'.chain ∧ r.nf = r'.nf ∧ r.net = r'.net ∧ r.dest = r'.dest ∧ r.slot = r'.slot :=
  release_wire_fields Release.net r r' _ _ hc hc' hd hd' hn hn' hnet hnet' hs hs' h

/-- At one inclusion height, equal batch release leaves determine the whole materialized release. -/
theorem batchReleaseLeafC_record_inj (Q : Params) (H : Prim) (height : Int) (r r' : Release)
    (cnt cnt' : Nat) (W W' : WireWitness)
    (hc : LimbsU32 r.chain) (hc' : LimbsU32 r'.chain) (hd : LimbsU32 r.dest) (hd' : LimbsU32 r'.dest)
    (hn : LimbsU32 r.nf) (hn' : LimbsU32 r'.nf)
    (hg : 0 ≤ r.gross ∧ r.gross < 18446744073709551616)
    (hg' : 0 ≤ r'.gross ∧ r'.gross < 18446744073709551616)
    (hs : r.slot < 4294967296) (hs' : r'.slot < 4294967296)
    (net : r.net = r.gross - releaseFee Q H height r.gross)
    (net' : r'.net = r'.gross - releaseFee Q H height r'.gross)
    (h : batchReleaseLeafC r cnt W = batchReleaseLeafC r' cnt' W') : r = r' := by
  obtain ⟨ec, ef, eg, ed, es⟩ :=
    release_wire_fields Release.gross r r' _ _ hc hc' hd hd' hn hn' hg hg' hs hs' h
  have en : r.net = r'.net := by rw [net, net', eg]
  cases r
  cases r'
  simp only [Release.mk.injEq]
  exact ⟨ec, ef, en, ed, es, eg⟩


/-- Equal images under `F` force equal images under any `G` that `F` determines on the lists. -/
theorem map_eq_of_inj_on {α β γ : Type} (F : α → β) (G : α → γ) :
    ∀ l1 l2 : List α, (∀ x ∈ l1, ∀ y ∈ l2, F x = F y → G x = G y) → l1.map F = l2.map F →
      l1.map G = l2.map G := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ h
    cases l2 with
    | nil => rfl
    | cons y t => simp at h
  | cons x t ih =>
    intro l2 hi h
    cases l2 with
    | nil => simp at h
    | cons y t2 =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨hi x (by simp) y (by simp) h.1,
        ih t2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb])) h.2⟩

/-- Three-way segmentation: parts with three distinct constant classes split equal concatenations. -/
theorem seg3 {β : Type} (c : β → Nat) (a b e : Nat) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (A1 A2 B1 B2 C1 C2 : List β)
    (hA1 : ∀ x ∈ A1, c x = a) (hA2 : ∀ x ∈ A2, c x = a)
    (hB1 : ∀ x ∈ B1, c x = b) (hB2 : ∀ x ∈ B2, c x = b)
    (hC1 : ∀ x ∈ C1, c x = e) (hC2 : ∀ x ∈ C2, c x = e)
    (h : A1 ++ B1 ++ C1 = A2 ++ B2 ++ C2) : A1 = A2 ∧ B1 = B2 ∧ C1 = C2 := by
  have cnt : ∀ k : Nat, (A1 ++ B1 ++ C1).countP (fun x => c x == k) = (A2 ++ B2 ++ C2).countP (fun x => c x == k) := by
    intro k; rw [h]
  have eA := cnt a
  have eB := cnt b
  simp only [List.countP_append] at eA eB
  have l1 : A1.countP (fun x => c x == a) = A1.length := by
    rw [List.countP_eq_length]; intro x hx; simp [hA1 x hx]
  have l2 : A2.countP (fun x => c x == a) = A2.length := by
    rw [List.countP_eq_length]; intro x hx; simp [hA2 x hx]
  have z1 : B1.countP (fun x => c x == a) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hB1 x hx]; omega
  have z2 : B2.countP (fun x => c x == a) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hB2 x hx]; omega
  have z3 : C1.countP (fun x => c x == a) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hC1 x hx]; omega
  have z4 : C2.countP (fun x => c x == a) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hC2 x hx]; omega
  have y1 : A1.countP (fun x => c x == b) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hA1 x hx]; omega
  have y2 : A2.countP (fun x => c x == b) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hA2 x hx]; omega
  have m1 : B1.countP (fun x => c x == b) = B1.length := by
    rw [List.countP_eq_length]; intro x hx; simp [hB1 x hx]
  have m2 : B2.countP (fun x => c x == b) = B2.length := by
    rw [List.countP_eq_length]; intro x hx; simp [hB2 x hx]
  have y3 : C1.countP (fun x => c x == b) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hC1 x hx]; omega
  have y4 : C2.countP (fun x => c x == b) = 0 := by
    rw [List.countP_eq_zero]; intro x hx; simp [hC2 x hx]; omega
  have hlA : A1.length = A2.length := by omega
  have hlB : B1.length = B2.length := by omega
  obtain ⟨e1, e2⟩ := List.append_inj h (by simp [hlA, hlB])
  obtain ⟨e3, e4⟩ := List.append_inj e1 hlA
  exact ⟨e3, e4, e2⟩

/-- The byte-level class of a leaf: its length mod 4. -/
def leafClass (l : List Byte) : Nat := l.length % 4

/-- Class facts a leaf encoder must satisfy on the members of one decoded body. -/
structure LeafClasses {Sig Witness : Type} (E : LeafEnc Sig Witness) (d : Decoded Sig Witness) : Prop where
  cb : d.coinbase ≠ [] → leafClass (E.coinbaseLeaf d.coinbase) = 1
  mat : leafClass (E.maturedLeaf d.maturedSlots) = 0
  tx : ∀ t ∈ d.txs, leafClass (E.txLeaf t) = 3
  rel : ∀ p ∈ d.releases.zip d.witnesses, leafClass (E.releaseLeaf p.1 p.2) = 0

-- The release and witness pairing is a precondition: `zip` truncates silently.
/-- Equal leaf lists give equal coinbase, matured slots, transactions and releases. -/
theorem payloadLeaves_inj {Sig Witness : Type} (E : LeafEnc Sig Witness) (d1 d2 : Decoded Sig Witness)
    (p1 : d1.releases.length = d1.witnesses.length) (p2 : d2.releases.length = d2.witnesses.length)
    (k1 : LeafClasses E d1) (k2 : LeafClasses E d2)
    (inj_cb : d1.coinbase ≠ [] → d2.coinbase ≠ [] →
      E.coinbaseLeaf d1.coinbase = E.coinbaseLeaf d2.coinbase → d1.coinbase = d2.coinbase)
    (inj_mat : E.maturedLeaf d1.maturedSlots = E.maturedLeaf d2.maturedSlots →
      d1.maturedSlots = d2.maturedSlots)
    (inj_tx : ∀ t ∈ d1.txs, ∀ t' ∈ d2.txs, E.txLeaf t = E.txLeaf t' → t = t')
    (inj_rel : ∀ p ∈ d1.releases.zip d1.witnesses, ∀ p' ∈ d2.releases.zip d2.witnesses,
      E.releaseLeaf p.1 p.2 = E.releaseLeaf p'.1 p'.2 → p.1 = p'.1)
    (h : payloadLeaves E d1 = payloadLeaves E d2) :
    d1.coinbase = d2.coinbase ∧ d1.maturedSlots = d2.maturedSlots
      ∧ d1.txs = d2.txs ∧ d1.releases = d2.releases := by
  unfold payloadLeaves at h
  obtain ⟨hcb_eq, hm_eq, htail⟩ : d1.coinbase = d2.coinbase
      ∧ E.maturedLeaf d1.maturedSlots = E.maturedLeaf d2.maturedSlots
      ∧ d1.txs.map E.txLeaf ++ (d1.releases.zip d1.witnesses).map (fun p => E.releaseLeaf p.1 p.2)
        = d2.txs.map E.txLeaf ++ (d2.releases.zip d2.witnesses).map (fun p => E.releaseLeaf p.1 p.2) := by
    by_cases e1 : d1.coinbase.isEmpty <;> by_cases e2 : d2.coinbase.isEmpty <;>
      simp [e1, e2] at h
    ·
      refine ⟨?_, h.1, h.2⟩
      simp at e1 e2; rw [e1, e2]
    ·
      exfalso
      have c0 := k1.mat
      have c1 := k2.cb (by simpa using e2)
      rw [← h.1] at c1
      omega
    ·
      exfalso
      have c1 := k1.cb (by simpa using e1)
      have c0 := k2.mat
      rw [h.1] at c1
      omega
    ·
      refine ⟨?_, h.2.1, h.2.2⟩
      exact inj_cb (by simpa using e1) (by simpa using e2) h.1
  obtain ⟨hB, hC⟩ : d1.txs.map E.txLeaf = d2.txs.map E.txLeaf
      ∧ (d1.releases.zip d1.witnesses).map (fun p => E.releaseLeaf p.1 p.2)
        = (d2.releases.zip d2.witnesses).map (fun p => E.releaseLeaf p.1 p.2) := by
    have htail' : ([] : List (List Byte)) ++ d1.txs.map E.txLeaf
        ++ (d1.releases.zip d1.witnesses).map (fun p => E.releaseLeaf p.1 p.2)
      = ([] : List (List Byte)) ++ d2.txs.map E.txLeaf
        ++ (d2.releases.zip d2.witnesses).map (fun p => E.releaseLeaf p.1 p.2) := htail
    have hseg := seg3 leafClass 1 3 0 (by omega) (by omega) (by omega)
      ([] : List (List Byte)) []
      (d1.txs.map E.txLeaf) (d2.txs.map E.txLeaf)
      ((d1.releases.zip d1.witnesses).map (fun p => E.releaseLeaf p.1 p.2))
      ((d2.releases.zip d2.witnesses).map (fun p => E.releaseLeaf p.1 p.2))
      (fun x hx => by simp at hx) (fun x hx => by simp at hx)
      (fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx; exact k1.tx t ht)
      (fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx; exact k2.tx t ht)
      (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact k1.rel p hp)
      (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact k2.rel p hp)
      htail'
    exact ⟨hseg.2.1, hseg.2.2⟩
  refine ⟨hcb_eq, inj_mat hm_eq, ?_, ?_⟩
  · have := map_eq_of_inj_on E.txLeaf id d1.txs d2.txs (fun x hx y hy hxy => inj_tx x hx y hy hxy) hB
    simpa using this
  · have := map_eq_of_inj_on (fun p : Release × Witness => E.releaseLeaf p.1 p.2) Prod.fst
      (d1.releases.zip d1.witnesses) (d2.releases.zip d2.witnesses)
      (fun x hx y hy hxy => inj_rel x hx y hy hxy) hC
    rw [List.map_fst_zip (by omega), List.map_fst_zip (by omega)] at this
    exact this



/-- If a transaction leaf can equal a release leaf, bodies with different releases collide. -/
theorem segmentation_needs_discriminator {Sig : Type} (E : LeafEnc Sig) (t : Tx Sig) (r : Release)
    (W : WireWitness) (hconf : E.txLeaf t = E.releaseLeaf r W) :
    ∃ d1 d2 : Decoded Sig, payloadLeaves E d1 = payloadLeaves E d2 ∧ d1.releases ≠ d2.releases := by
  refine ⟨⟨0, [], [], [t], [], []⟩, ⟨0, [], [], [], [r], [W]⟩, ?_, ?_⟩
  · simp [payloadLeaves, hconf]
  · simp

/-- `zip` truncates: a release without a witness has the same leaves as a body with neither. -/
theorem pairing_needed {Sig : Type} (E : LeafEnc Sig) (r : Release) :
    ∃ d1 d2 : Decoded Sig, payloadLeaves E d1 = payloadLeaves E d2 ∧ d1.releases ≠ d2.releases
      ∧ d1.releases.length ≠ d1.witnesses.length := by
  refine ⟨⟨0, [], [], [], [r], []⟩, ⟨0, [], [], [], [], []⟩, ?_, ?_, ?_⟩
  · simp [payloadLeaves]
  · simp
  · simp

/-- The u64 range is needed: `u64le` reduces modulo 2^64. -/
theorem u64le_wraps : u64le 18446744073709551616 = u64le 0 := by decide

end Specie.HP3
