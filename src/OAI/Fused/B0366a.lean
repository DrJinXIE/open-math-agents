-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0347
import OAI.Fused.B0349x0
import OAI.Computability.BorderVNP.PackedHistorySubdivisionPointers
import OAI.Computability.BorderVNP.PackedHistoryBoundaryPoints

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidState
section
/-! # Persistent private state of a newly inserted paid term

The auxiliary bits are guessed first; the incident word array follows them.
The strided site fragment uses zero as its intrinsic offset and a single
private factor at local ordinal zero. Only one auxiliary string is accepted
for each incident input. These facts remain true for an empty multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing CellSparse PaidBox
open scoped Classical
open private bits_left bits_right from OAI.Fused.B0349x0

variable {n : ℕ} (w : Fin n → ℕ) (c incoming : ℕ) (starts : Fin n → ℕ)

/-- Two equal-size regions, cable-major and copy-major, of the intrinsic paid-site work bank. -/
def work := c*(∑ r,w r) + c*(∑ r,w r)

/-- Addresses of the actual cable bundles in the current incoming array. -/
def source (r : Fin n) := work w c + starts r

/-- A fresh persistent site with one local box, one layer, and the certified work extent. -/
def born (f : Factor) : Site :=
  ⟨work w c,incoming,[[f]],[(PaidBinding.fragment w c 0 0 (source w c starts) [[f]]).records]⟩

/-- The initial state exposes the true paid fragment, including its whole-bundle ties. -/
theorem directory (f : Factor) :
    (born w c incoming starts f).directory = PaidBinding.fragment w c 0 0 (source w c starts) [[f]] := by
  simp [Site.directory,Site.rows,born,PaidBinding.fragment]

/-- Every canonical incoming bundle lies in the site's current incidence area. -/
def Room : Prop := ∀ r, starts r + c*w r ≤ incoming

private theorem data_fits (room : Room w c incoming starts) (i : Fin c) (k : Fin (∑ r,w r)) :
    let b := (finSigmaFinEquiv (n := w)).symm k
    source w c starts b.1 + i.val*w b.1 + b.2.val < work w c + incoming := by
  intro b
  have h := (finProdFinEquiv (i,b.2)).isLt
  have hi : i.val*w b.1+b.2.val < c*w b.1 := by simpa [Nat.mul_comm,Nat.add_comm] using h
  have hr := room b.1
  unfold source
  omega

private theorem data_congr (room : Room w c incoming starts) {a b : ℕ → Bool}
    (h : ∀ k < work w c + incoming, a k = b k) :
    PaidBinding.data w c (source w c starts) a = PaidBinding.data w c (source w c starts) b := by
  funext i k
  exact h _ (data_fits w c incoming starts room i k)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (starts : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)

local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "f₀" => tableFactor e position a v
local notation3 "source₀" => source ws c starts
local notation3 "born₀" => born ws c incoming starts f₀
local notation3 "dir₀" => PaidBinding.fragment ws c 0 0 source₀ [[f₀]]

/-- On an arbitrary bit bank, the paid site succeeds precisely when its whole
work block is canonical. Each successful copy observes its actual paid-entry address. -/
theorem observe (bank : ℕ → Bool) :
    (born₀).observe bank = if ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t then
      some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ bank i)))) else none := by
  have hrows : (born₀).rows = (dir₀).records := by simp [Site.rows,born]
  have iff' : (∀ r ∈ (born₀).rows, r.Valid (born₀).boxes bank) ↔
      ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t := by
    rw [hrows]
    simpa only [work,born,PaidBinding.fragment,List.length_cons,List.length_nil,zero_lt_one,true_and,Nat.zero_add] using
      PaidBinding.valid_iff ws c 0 0 source₀ [[f₀]] bank
  unfold Site.observe
  by_cases h : ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t
  · have hv := iff'.2 h
    rw [ite_eq_left hv,ite_eq_left h,directory]
    exact PaidBinding.observations c 0 0 e position a v source₀ [[f₀]] bank (by rfl) (hrows ▸ hv)
  · rw [ite_eq_right (mt iff'.1 h),ite_eq_right h]

/-- Every recorded entry and validity test of a newly born paid site depends only
on its complete finite bank. This is the locality invariant needed for inheritance. -/
theorem local_born (room : Room ws c incoming starts) : (born₀).Local := by
  intro b₁ b₂ h
  have hd := data_congr ws c incoming starts room h
  have hc : PaidBinding.canonical ws c source₀ b₁ = PaidBinding.canonical ws c source₀ b₂ := by
    unfold PaidBinding.canonical
    rw [hd]
  have ht : (∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k) ↔
      ∀ k < work ws c, b₂ k = PaidBinding.canonical ws c source₀ b₂ k := by
    rw [hc]
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    rw [h k (hk.trans_le (Nat.le_add_right _ _))]
  rw [observe,observe]
  by_cases hvalid : ∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k
  · rw [ite_eq_left hvalid,ite_eq_left (ht.mp hvalid)]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    rw [hd]
  · rw [ite_eq_right hvalid,ite_eq_right (mt ht.mpr hvalid)]

/-- With a fixed incoming vector, all physical source reads are independent of
the current private work guess. -/
theorem data_fixed (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g₁ g₂ : Fin (work ws c) → Bool) :
    PaidBinding.data ws c source₀ (bits g₁ input) = PaidBinding.data ws c source₀ (bits g₂ input) := by
  funext i k
  let b := (finSigmaFinEquiv (n := ws)).symm k
  let off := starts b.1 + i.val*ws b.1 + b.2.val
  have ht : off < incoming := by
    have h := data_fits ws c incoming starts room i k
    change work ws c + starts b.1 + i.val*ws b.1 + b.2.val < work ws c + incoming at h
    dsimp only [off]
    omega
  let l : Fin incoming := ⟨off,ht⟩
  have hpos : work ws c + starts b.1 + i.val*ws b.1 + b.2.val = work ws c + l.val := by
    dsimp only [l,off]
    omega
  change bits g₁ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val) =
    bits g₂ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val)
  rw [hpos]
  exact (bits_right g₁ input l).trans (bits_right g₂ input l).symm

/-- The unique choice of all intrinsic paid work bits at a fixed input. -/
noncomputable def canonicalWork (input : Fin incoming → Bool) (t : Fin (work ws c)) : Bool :=
  PaidBinding.canonical ws c source₀ (bits (fun _ : Fin (work ws c) => false) input) t.val

/-- At fixed input the actual accepted work is exactly the canonical work vector,
and its entire list is returned before any specialization of an entry. -/
theorem observe_work (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g : Fin (work ws c) → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).observe (bits g input) =
      if g = canonicalWork c incoming e a v starts input then
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) else none := by
  intro b
  let workBits := canonicalWork c incoming e a v starts input
  have hd := data_fixed c incoming e a v starts room input g (fun _ => false)
  have hc : PaidBinding.canonical ws c source₀ (bits g input) = PaidBinding.canonical ws c source₀ b := by
    unfold PaidBinding.canonical
    exact congrArg (fun f => Crossing.CellBox.stageBank (copies := c) (inputBank ws f) (c*∑ r,ws r) (src ws c)) hd
  have hcond : (∀ k < work ws c, bits g input k = PaidBinding.canonical ws c source₀ (bits g input) k) ↔
      g = workBits := by
    rw [hc]
    constructor
    · intro h
      funext k
      exact (bits_left g input k).symm.trans (h k.val k.isLt)
    · rintro rfl k hk
      exact bits_left workBits input ⟨k,hk⟩
  rw [observe]
  by_cases hg : g = workBits
  · rw [ite_eq_left (hcond.mpr hg),ite_eq_left hg]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    exact congrArg (fun f => (false,some (position (⟨a,v,(fun u k => f i ((laneOrder (e.net a) v) (.inl ⟨u,k⟩))),
      (fun u k => f i ((laneOrder (e.net a) v) (.inr ⟨u,k⟩)))⟩ : e.Entry)))) hd
  · rw [ite_eq_right (mt hcond.mp hg),ite_eq_right hg]

/-- Summation over the entire fresh work block leaves exactly one observation
sequence with one genuine position per copy, for any additive interpretation. -/
theorem value_born {R : Type*} [AddCommMonoid R] (room : Room ws c incoming starts)
    (weight : List (Bool × Option ℕ) → R) (input : Fin incoming → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).value weight input =
      weight (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) := by
  intro b
  change (∑ g : Fin (work ws c) → Bool, ((born₀).observe (bits g input)).elim 0 weight) = _
  simp_rw [observe_work c incoming e position a v starts room input]
  simp [apply_ite (fun o => Option.elim o 0 weight),b]

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionLive
section
/-! # Correct pointer, width and charge at every real subdivision cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

/-- Every true hop has its prescribed stripe number even when the old row is frozen. -/
theorem live_edgeIndex (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    (row.siteRoutes r h).edge ⟨e,j⟩ =
      edgeIndex s.edges ⌈L/h⌉₊ (row.edge e,j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h e))) := Fin.ext rfl

omit [CommSemiring K] in
include ready in
theorem original_pointer (e : p.layout.Edge) (side : Bool) :
    (Pointer.old side).value x (row.edge e) = (row.site (if side then p.layout.src e else p.layout.dst e)).val := by
  cases side
  · exact (ready.names.addresses (row.edge e) false).trans
      (congrArg (fun v => (row.site v).val) (dst_slot p.layout row.edge dummy e))
  · exact (ready.names.addresses (row.edge e) true).trans
      (congrArg (fun v => (row.site v).val) (src_slot p.layout row.edge dummy e))

include ready in
/-- The static equality-site offsets and dynamic original endpoints reproduce the
source and destination of the actual equality-subdivided network. -/
theorem physical_pointer (fit : (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w) (e : p.layout.Edge)
    (j : Fin ((r.routes h).interior e+1)) (side : Bool) :
    (pointer s.sites ⌈L/h⌉₊ (row.edge e).val j.val (r.active e) side).value x (row.edge e) =
      ((row.siteRoutes r h).site (if side then (r.subdivided h).layout.src ⟨e,j⟩ else (r.subdivided h).layout.dst ⟨e,j⟩)).val := by
  let extra := ⌈L/h⌉₊
  have interior (he : r.active e) : (r.routes h).interior e = extra := by simp [SiteRoutes.routes,he,extra]
  let site := (row.siteRoutes r h).site
  have old (side : Bool) : (Pointer.old side).value x (row.edge e) =
      (site (.inl (if side then p.layout.src e else p.layout.dst e))).val :=
    original_pointer enum p r row dummy ready e side
  have eqsite (i : Fin ((r.routes h).interior e)) :
      (Pointer.equality (s.sites+extra*(row.edge e).val+i.val)).value x (row.edge e) = (site (.inr ⟨e,i⟩)).val := by
    have hv : (site (.inr ⟨e,i⟩)).val = s.sites+extra*(row.edge e).val+i.val := by
      change s.sites+(i.val+extra*(row.edge e).val) = _
      omega
    change _ % 2^w = _
    rw [← hv]
    exact Nat.mod_eq_of_lt ((site (.inr ⟨e,i⟩)).isLt.trans_le fit)
  have srcFirst : (r.subdivided h).layout.src ⟨e,0⟩ = Sum.inl (p.layout.src e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have dstLast : (r.subdivided h).layout.dst ⟨e,Fin.last ((r.routes h).interior e)⟩ = Sum.inl (p.layout.dst e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have srcInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.src ⟨e,i.succ⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  have dstInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.dst ⟨e,i.castSucc⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  by_cases he : r.active e
  · cases side with
    | true =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Fin.val_zero]
        exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
      · simp only [pointer,he,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (srcInner i).symm)
    | false =>
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_last,interior he,extra]
        exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)
      · have hi : i.val ≠ ⌈L/h⌉₊ := ne_of_lt (i.isLt.trans_eq (interior he))
        simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_castSucc,hi]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (dstInner i).symm)
  · have hz : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,he]
    have hj : j.val=0 := by have := j.isLt; omega
    cases side with
    | true =>
      rw [show j = 0 from Fin.ext hj]
      simp only [pointer,he,Fin.val_zero,ite_true]
      exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
    | false =>
      rw [show j = Fin.last _ from Fin.ext (hj.trans hz.symm)]
      simp only [pointer,he,Fin.val_last,hz,ite_true]
      exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)

include ready in
/-- Every real wire survives with its full width, independent of its new subdivision length. -/
theorem live_width (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    value (fun b => f.eval x ((row.siteRoutes r h).edge ⟨e,j⟩,.inr (.inl b))) = p.layout.width e := by
  intro f
  rw [live_edgeIndex,cableFrame_width,ready.active]
  have hd : j.val=0 ∨ r.active e=true := by
    by_cases he : r.active e
    · exact Or.inr he
    · have hj := j.isLt
      simp [SiteRoutes.routes,he] at hj
      exact Or.inl (congrArg Fin.val hj)
  simp only [Fin.val_castLE,ite_eq_left hd]
  exact (ready.names.widths (row.edge e)).trans (width_slot p.layout row.edge dummy e)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionHoles
section
/-! # Vacant stripe rows of the geometric subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

include ready in
/-- A stripe slot is occupied exactly when the original wire exists and the slot
is its first hop or it carries an active site motion. -/
theorem stripe_range (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge ↔
      i ∈ Set.range row.edge ∧ (j.val=0 ∨ x (.inr (.inl i))=true) := by
  constructor
  · rintro ⟨⟨e,t⟩,ht⟩
    have he := (edgeIndex s.edges ⌈L/h⌉₊).injective ((live_edgeIndex p r row e t).symm.trans ht)
    obtain rfl : row.edge e = i := congrArg Prod.fst he
    refine ⟨⟨e,rfl⟩,?_⟩
    rw [ready.active e]
    by_cases ha : r.active e
    · exact Or.inr ha
    · have hv : t.val = j.val := congrArg (fun z => z.2.val) he
      have hi : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,ha]
      have hlt := t.isLt
      exact Or.inl (by omega)
  · rintro ⟨⟨e,rfl⟩,hj⟩
    rw [ready.active e] at hj
    have fits : j.val < (r.routes h).interior e+1 := by
      rcases hj with hz | ha
      · omega
      · simpa [SiteRoutes.routes,ha] using j.isLt
    let t : Fin ((r.routes h).interior e+1) := ⟨j.val,fits⟩
    exact ⟨⟨e,t⟩,(live_edgeIndex p r row e t).trans (congrArg (edgeIndex _ _) (Prod.ext rfl (Fin.ext rfl)))⟩

private noncomputable def publicName (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- A vacant hop refers to the old padded cable's source site. The input
and output padded layouts may use different finite naming permutations. -/
noncomputable def stripeDummy (i : Fin ((⌈L/h⌉₊+1)*s.edges)) : (r.subdivided h).layout.Site :=
  .inl ((layout p.layout row.edge dummy).src (rowSlot (((edgeIndex s.edges ⌈L/h⌉₊).symm (publicName _ i)).1)))

private theorem dummy_site (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))))).val =
      (storedSite p.layout row.site row.edge dummy i true).val := by
  have hi : publicName _ (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))) = edgeIndex _ _ (i,j) :=
    (publicName _).apply_symm_apply _
  simp only [stripeDummy,hi,Equiv.symm_apply_apply]
  rfl

include ready in
/-- On unused slots both endpoint pointers name the specified dummy site,
and the width and the charge are zero. -/
theorem empty_stripe (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1))
    (vacant : edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∉ Set.range (row.siteRoutes r h).edge) :
    let key := edgeIndex s.edges ⌈L/h⌉₊ (i,j)
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    (∀ side, value (fun b => f.eval x (key,.inr (.inr (side,b)))) =
      ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot key))).val) ∧
    value (fun b => f.eval x (key,.inr (.inl b))) = 0 ∧ f.eval x (key,.inl false) = false := by
  intro key f
  have miss := mt (stripe_range enum p r row dummy ready i j).mpr vacant
  have inactive : x (.inr (.inl i)) = false := by
    by_cases hi : i ∈ Set.range row.edge
    · exact Bool.eq_false_iff.mpr (fun h => miss ⟨hi,Or.inr h⟩)
    · exact ready.hole _ hi
  have zeroMiss : j.val=0 → i ∉ Set.range row.edge := fun hz hi => miss ⟨hi,Or.inl hz⟩
  constructor
  · intro side
    rw [cableFrame_pointer,inactive,dummy_site]
    by_cases hz : j.val=0
    · have unused := unused_row p.layout row.edge dummy i (zeroMiss hz)
      simp only [pointer,Bool.false_eq_true,ite_false,hz,ite_true,Pointer.value]
      rw [ready.names.addresses i side]
      cases side with
      | true => rfl
      | false => exact congrArg (fun a => (row.site a).val) (unused.2.1.trans unused.1.symm)
    · simpa [pointer,hz,Pointer.value] using ready.names.addresses i true
  · constructor
    · rw [cableFrame_width,inactive]
      by_cases hz : j.val=0
      · simpa [hz] using (ready.names.widths i).trans (unused_row p.layout row.edge dummy i (zeroMiss hz)).2.2
      · simp [hz]
    · exact (cableFrame_charge x i j).trans inactive

include ready in
/-- The Boolean occupancy flag identifies the exact range of the subdivision row embedding. -/
theorem stripe_present (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    (cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊).eval x
        (edgeIndex s.edges ⌈L/h⌉₊ (i,j),.inl true) = true ↔
      edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge := by
  rw [cableFrame_present,stripe_range enum p r row dummy ready]
  by_cases hj : j.val=0
  · simpa [hj] using ready.present i
  · simp only [hj,ite_false,false_or]
    exact ⟨fun ha => ⟨by by_contra hn; simp [ready.hole i hn] at ha,ha⟩,And.right⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionSiteInput
section
/-! # The input of each geodesic subdivision site in the sparse rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major numbering of the old sites and the reserved equality sites. -/
def siteIndex (V E extra : ℕ) : Fin V ⊕ (Fin E × Fin extra) ≃ Fin (V+extra*E) :=
  ((Equiv.refl (Fin V)).sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm E extra)))).trans finSumFinEquiv

/-- Input pins after the single endpoint lookup has been shared. -/
abbrev Joined (Move : Type*) (q l V E w : ℕ) :=
  Pins Move q l V E w ⊕ ((Fin E × Bool) × ProductSlots q l)

variable {I : Type*} [Fintype I] {L h : ℝ} {q V E d w : ℕ}

/-- Select the source origin and the fixed hop slot from a row's finite move
field. Retained vertices use the origin template and their own site address. -/
private noncomputable def originBit (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Option (Hop I L h) ⊕ ProductSlots q (d+1) → Expr (Joined (allowedMoves I L) q (d+1) V E w) :=
  match site with
  | .inl v => Sum.elim (fun t => .const (decide (t=none))) (fun j => .input (.inl (.inr (.inr (.inl (v,j))))))
  | .inr (e,j) => Sum.elim (fun t => match t with
      | none => .const false
      | some (m,i) => if i.val=j.val then .input (.inl (.inl (e,.inr m))) else .const false)
    (fun bit => .input (.inr ((e,true),bit)))

/-- Public input selection for one reserved row of the next site's catalog table. -/
noncomputable def originFrame (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Frame (Joined (allowedMoves I L) q (d+1) V E w) (Option (Hop I L h) ⊕ ProductSlots q (d+1)) :=
  (Frame.initial id).step (originBit site)

theorem originFrame_size (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    (originFrame (I := I) (q := q) (d := d) (w := w) site).size ≤
      Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) := by
  apply (Frame.step_size_le _ _ 1 ?_).trans (by simp)
  intro i
  rcases site with v | ⟨e,j⟩ <;> cases i with
  | inr i => rfl
  | inl t =>
    cases t with
    | none => rfl
    | some z =>
      cases z with
      | mk m i =>
        simp only [originBit,Sum.elim_inl]
        first | rfl | split <;> rfl

variable {D : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w)

include ready

/-- Every retained site reads its own original integral tile, even if its name has holes before it. -/
theorem originFrame_old (v : p.layout.Site) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    (originFrame (h := h) (.inl (row.site v))).eval z = Sum.elim (fun t => @decide (t=none) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))) := by
  intro z
  funext j
  cases j with
  | inl j => simp [originFrame,originBit,Expr.eval]
  | inr j => simpa [originFrame,originBit,Expr.eval,z,endpoints] using ready.origins v j

/-- An inserted equality site reads the precise preceding hop and the common source origin
of that physical wire. No representative or deck rank is searched for. -/
theorem originFrame_inner {e : p.layout.Edge} (he : r.active e) (j : Fin ⌈L/h⌉₊) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    let t : Hop I L h := (r.step e he,⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    (originFrame (.inr (row.edge e,j))).eval z = Sum.elim (fun u => @decide (u=some t) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin (p.layout.src e) (enum i) : Deck (d+1)))) := by
  intro z t
  funext u
  cases u with
  | inr bit =>
    simpa [originFrame,originBit,Expr.eval,z] using endpoints_origin enum p r row dummy ready fit e true bit
  | inl v =>
    cases v with
    | none => simp [originFrame,originBit,Expr.eval]
    | some v =>
      rcases v with ⟨m,i⟩
      by_cases hi : i.val=j.val
      · have hj : i=t.2 := Fin.ext hi
        simpa [originFrame,originBit,Expr.eval,hi,z,endpoints,t,hj] using ready.move e he m
      · have hj : i≠t.2 := fun eq => hi (congrArg Fin.val eq)
        simp [originFrame,originBit,Expr.eval,hi,t,Prod.ext_iff,hj]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end
