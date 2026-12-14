-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0030
import OAI.Computability.BorderVNP.PackedInheritedProfileLocal
import OAI.Fused.B0375x1
import OAI.Fused.B0018
import OAI.Fused.W0025a
import OAI.Computability.BorderVNP.PackedSubdivisionIncoming
import OAI.Fused.B0227
import OAI.Fused.W0027a
import OAI.Fused.B0348a
import OAI.Fused.B0223
import OAI.Fused.W0002
import OAI.Fused.W0020
import OAI.Fused.B0194x2
import OAI.Fused.B0256
import OAI.Computability.BorderVNP.PackedHistoryRectangles
import OAI.Fused.B0348ba
import OAI.Fused.B0362
import OAI.Fused.B0361ba
import OAI.Fused.B0076x4
import OAI.Fused.B0338
import OAI.Fused.B0305x1
import OAI.Fused.B0339
import OAI.Fused.B0308x1

-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionRelay
section
/-! # Intrinsic private program of an inserted subdivision relay

An interior site reads only the two physical words on its predecessor and successor
hops. Its sole sparse record equates their lanes at the intrinsic incidence addresses.
A successful relay has one work assignment and contributes the empty observation list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical
open private bits_right from OAI.Fused.B0349x0

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

/-- Incoming hop at an interior subdivision site. -/
def leftHop : Incident G (.inr j) := ⟨⟨j.1,j.2.castSucc⟩,.inr (by simp [Network.subdivide])⟩

/-- Outgoing hop at the same subdivision site. -/
def rightHop : Incident G (.inr j) := ⟨⟨j.1,j.2.succ⟩,.inl (by simp [Network.subdivide])⟩

private noncomputable def first := wireStart G edgeID portID (.inr j) (leftHop N routes j)
private noncomputable def second := wireStart G edgeID portID (.inr j) (rightHop N routes j)

/-- Single compressed equality row for all bits of both adjacent hop words. -/
noncomputable def relayRecord : Record :=
  .equal 1 (N.width j.1) ⟨first N routes edgeID portID j,0,1⟩ ⟨second N routes edgeID portID j,0,1⟩

/-- Relay at birth, with no work or opaque tables and one compressed equality command. -/
noncomputable def relaySite : Site :=
  ⟨0,incoming G (.inr j),[],[[relayRecord N routes edgeID portID j]]⟩

/-- Complete intrinsic lineage of a subdivision relay, prior to any further retention. -/
noncomputable def relayLineage : Site.Lineage (incoming G (.inr j)) :=
  Site.Lineage.start (relaySite N routes edgeID portID j) rfl

/-- One public row, zero private boxes, and zero work slots per inserted site. -/
theorem relay_counts :
    (relayLineage N routes edgeID portID j).program.rows.length = 1 ∧
    (relayLineage N routes edgeID portID j).program.boxes.length = 0 ∧
    (relayLineage N routes edgeID portID j).program.work = 0 := by exact ⟨rfl,rfl,rfl⟩

/-- The finite scalar bank passes exactly when the two addressed hop words agree. -/
theorem relay_valid (bank : ℕ → Bool) :
    (relayRecord N routes edgeID portID j).Valid [] bank ↔
      ∀ k : Fin (N.width j.1),
        bank (wireStart G edgeID portID (.inr j) (leftHop N routes j)+k.val) =
        bank (wireStart G edgeID portID (.inr j) (rightHop N routes j)+k.val) := by
  simp only [relayRecord,Record.Valid,equalValid,Port.atBit,mul_zero,add_zero,mul_one,first,second]
  exact ⟨fun h k => h 0 (by decide) k.val k.isLt,fun h _ _ k hk => h ⟨k,hk⟩⟩

/-- A successful equality check contributes the empty observation. -/
theorem relay_observe (bank : ℕ → Bool) :
    (relaySite N routes edgeID portID j).observe bank =
      if (relayRecord N routes edgeID portID j).Valid [] bank then some [] else none := by
  rw [InheritedProfile.observe_empty_boxes _ rfl]
  simp [relaySite,Site.rows]

/-- Every accessed lane lies inside the intrinsic relay bank. -/
theorem relay_local : (relaySite N routes edgeID portID j).Local := by
  intro f g agree
  have hf := wireEnd_le G edgeID portID (.inr j) (leftHop N routes j)
  have hs := wireEnd_le G edgeID portID (.inr j) (rightHop N routes j)
  change first N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hf
  change second N routes edgeID portID j + N.width j.1 ≤ incoming G (.inr j) at hs
  have eqn : (relayRecord N routes edgeID portID j).Valid [] f ↔ (relayRecord N routes edgeID portID j).Valid [] g := by
    rw [relay_valid,relay_valid]
    apply forall_congr'
    intro k
    have a : f (first N routes edgeID portID j+k.val) = g (first N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    have b : f (second N routes edgeID portID j+k.val) = g (second N routes edgeID portID j+k.val) := by
      apply agree; change _ < 0+incoming G (.inr j); have := k.isLt; omega
    exact (congrArg₂ (·=·) a b).to_iff
  rw [relay_observe,relay_observe,propext eqn]

variable (z : ∀ h : Incident (N.subdivide routes) (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
variable (x : ∀ p : Attached (N.subdivide routes) (.inr j), Fin (bits p.val) → Bool)

/-- Intrinsic word validity coincides with the old tensor's exact physical equality
factor, with all zero-width cases included. -/
theorem relay_valid_inputs (work : Fin 0 → Bool) :
    (relayRecord N routes edgeID portID j).Valid []
        (Inherited.bits work (inputWords G edgeID portID (.inr j) z x)) ↔
      z (leftHop N routes j) = z (rightHop N routes j) := by
  let input := inputWords G edgeID portID (.inr j) z x
  have reads (h : Incident G (.inr j)) (k : Fin ((N.subdivide routes).width h.val)) :
      Inherited.bits work input (wireStart G edgeID portID (.inr j) h+k.val) = z h k := by
    let ord := sourceOrder G edgeID portID (.inr j) (.inl ⟨h,k⟩)
    rw [←wireOrdinal G edgeID portID (.inr j) h k]
    have a : Inherited.bits work input ord.val = input ord := by simpa only [zero_add] using bits_right work input ord
    exact a.trans (inputWords_wire G edgeID portID (.inr j) z x h k)
  rw [relay_valid]
  constructor
  · intro good
    funext k
    exact (reads (leftHop N routes j) k).symm.trans ((good k).trans (reads (rightHop N routes j) k))
  · intro same k
    exact (reads (leftHop N routes j) k).trans ((congrFun same k).trans (reads (rightHop N routes j) k).symm)

/-- Each successful observation fiber is inhabited precisely for the empty sequence
on equal physical hops. Its work type has exactly one element. -/
theorem relay_fiber_nonempty (obs : List (Bool × Option ℕ)) :
    Nonempty ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) ↔
      z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] := by
  constructor
  · rintro ⟨g⟩
    have hg := g.property
    rw [relay_observe] at hg
    split at hg
    · exact ⟨(relay_valid_inputs N routes edgeID portID j z x g.val).mp (by assumption),(Option.some.inj hg).symm⟩
    · contradiction
  · rintro ⟨he,rfl⟩
    refine ⟨⟨fun i => Fin.elim0 i,?_⟩⟩
    rw [relay_observe]
    apply ite_eq_left
    exact (relay_valid_inputs N routes edgeID portID j z x _).mpr he

/-- The native relay table equals the physical subdivision table, for arbitrary
original entries and any weight assigning one to the empty observation. -/
theorem relay_models {R : Type*} [AddCommMonoid R] [One R] (weight : List (Bool × Option ℕ) → R)
    (one : weight [] = 1) (table : N.Tables R) :
    (relaySite N routes edgeID portID j).Models G edgeID portID (.inr j) rfl weight
      (N.subdivideTables routes table) := by
  intro a p
  let input := inputWords G edgeID portID (.inr j) a p
  have term (g : Fin 0 → Bool) : ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight =
      if a (leftHop N routes j) = a (rightHop N routes j) then (1 : R) else 0 := by
    rw [relay_observe]
    change (if (relayRecord N routes edgeID portID j).Valid [] (Inherited.bits g (inputWords G edgeID portID (.inr j) a p))
        then some [] else none).elim 0 weight = _
    rw [propext (relay_valid_inputs N routes edgeID portID j a p g)]
    split <;> simp [one]
  change (∑ g : Fin 0 → Bool, ((relaySite N routes edgeID portID j).observe (Inherited.bits g input)).elim 0 weight) = _
  rw [Fintype.sum_unique]
  exact term _

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionRelayCounts
section
/-! # Exact input and fiber cardinalities of an interior relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

omit [Fintype P] in
private theorem from_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).src ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (rightHop N routes j).val := by
  induction t using Fin.cases with
  | zero => intro h; cases h
  | succ u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.cases_succ] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem to_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).dst ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (leftHop N routes j).val := by
  induction t using Fin.lastCases with
  | last => intro h; simp [Network.subdivide] at h
  | cast u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.lastCases_castSucc] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem incident (h : Incident G (.inr j)) :
    h = leftHop N routes j ∨ h = rightHop N routes j := by
  rcases h.property with hs | hd
  · exact .inr (Subtype.ext (from_relay N routes j h.val.1 h.val.2 hs))
  · exact .inl (Subtype.ext (to_relay N routes j h.val.1 h.val.2 hd))

omit [Fintype P] in
private theorem apart : leftHop N routes j ≠ rightHop N routes j := by
  intro same
  have h := congrArg (fun c : Incident G (.inr j) => c.val.2.val) same
  change j.2.val = j.2.val+1 at h
  omega

private def inputLane (h : Fin (N.width j.1) ⊕ Fin (N.width j.1)) : InputLane G (.inr j) :=
  h.elim (fun k => .inl ⟨leftHop N routes j,k⟩) (fun k => .inl ⟨rightHop N routes j,k⟩)

/-- An interior relay has exactly two incident width-w words and no attached ports,
even if the original routed edge is a self-loop. -/
theorem relay_incoming : incoming G (.inr j) = 2*N.width j.1 := by
  classical
  have bij : Function.Bijective (inputLane N routes j) := by
    constructor
    · rintro (a|a) (b|b) h
      · apply congrArg Sum.inl
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1).elim
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1.symm).elim
      · apply congrArg Sum.inr
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
    · rintro (⟨h,k⟩ | ⟨p,k⟩)
      · rcases incident N routes j h with rfl | rfl
        · exact ⟨.inl k,rfl⟩
        · exact ⟨.inr k,rfl⟩
      · cases p.property
  have card := Fintype.card_congr ((Equiv.ofBijective _ bij).trans (sourceOrder G (Fintype.equivFin _).toEmbedding (Fintype.equivFin _).toEmbedding (.inr j)))
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  omega

/-- Count the work assignments in every fiber: one exactly for equal words and the
empty observation list, zero otherwise. -/
theorem relay_fiber_card (z : ∀ h : Incident G (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
    (x : ∀ p : Attached G (.inr j), Fin (bits p.val) → Bool) (obs : List (Bool × Option ℕ)) :
    Nat.card ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) =
      if z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] then 1 else 0 := by
  let S := (relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs
  have sub : Subsingleton S := by
    change Subsingleton {g : Fin 0 → Bool // _}
    infer_instance
  by_cases h : z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = []
  · rw [ite_eq_left h]
    let _ : Nonempty S := (relay_fiber_nonempty N routes edgeID portID j z x obs).mpr h
    change Nat.card S = 1
    exact Nat.card_of_subsingleton (Classical.choice (inferInstance : Nonempty S))
  · rw [ite_eq_right h]
    let _ : IsEmpty S := not_nonempty_iff.mp (fun e => h ((relay_fiber_nonempty N routes edgeID portID j z x obs).mp e))
    change Nat.card S = 0
    exact Nat.card_of_isEmpty

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionPrivatePrograms
section
/-! # Installing every physical private program of an equality-subdivided pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Carry the earlier birth program and its complete observation fibers across the
actual first-hop, last-hop and exterior-port copies at this site. -/
noncomputable def originalLineage (prior : Site.Lineage (incoming N v)) :
    Site.Lineage (incoming (N.subdivide route) (.inl v)) :=
  ⟨prior.birth,originalProgram N route v oldID newID portID prior.program,
    originalRetention N route v oldID newID portID prior.retention prior.size,rfl⟩

/-- The subdivided pack installs the original endpoint programs at retained sites
and the one-row equality program at every actual intermediate hop. -/
noncomputable def subdividePrivatePrograms (prior : Site.Programs N) : Site.Programs (N.subdivide route)
  | .inl v => originalLineage N route v oldID newID portID (prior v)
  | .inr j => relayLineage N route newID portID j

/-- Every retained original site still points to its own original birth program. -/
theorem subdivide_birth (prior : Site.Programs N) :
    (subdividePrivatePrograms N route oldID newID portID prior (.inl v)).birth = (prior v).birth := rfl

/-- Both the inherited birth program and each new equality relay are local. -/
theorem subdivide_birth_local (prior : Site.Programs N) (locality : ∀ v, (prior v).birth.Local)
    (z : (N.subdivide route).Site) :
    (subdividePrivatePrograms N route oldID newID portID prior z).birth.Local := by
  rcases z with v | j
  · exact locality v
  · exact relay_local N route newID portID j

/-- Every new program models exactly its site in the genuine subdivided network,
including the signed and tagged observations of each retained prior program. -/
theorem subdivide_models {R : Type*} [AddCommMonoid R] [One R] (t : N.Tables R)
    (weight : List (Bool × Option ℕ) → R) (unit : weight [] = 1) (prior : Site.Programs N)
    (locality : ∀ v, (prior v).birth.Local)
    (models : ∀ v, (prior v).program.Models N oldID portID v (prior v).size weight t)
    (z : (N.subdivide route).Site) :
    let next := subdividePrivatePrograms N route oldID newID portID prior z
    next.program.Models (N.subdivide route) newID portID z next.size weight (N.subdivideTables route t) := by
  rcases z with v | j
  · exact original_models N route v oldID newID portID t (prior v).program (prior v).size
      ((prior v).retention.locality (locality v)) weight (models v)
  · exact relay_models N route newID portID j weight unit t

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionCharges
section
/-! # Regional load of the actual private programs installed by subdivision

The geometric subdivision count reserves the prior program at every retained site
and one empty box at every relay. This bound also pays for the public equality rows
and the private work tapes used to implement these boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening InheritedBank CellAddresses
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

set_option maxRecDepth 4096 in
/-- One serialized equality, its guard, and the two packet count prefixes. The
relay has neither private choices nor factor visits in its intrinsic program. -/
theorem relay_charges (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).staticNodes = 1036 ∧
    (relaySite N routes newID portID j).expandedLoad = 0 := ⟨rfl,rfl⟩

private theorem input_rows (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    Fintype.card (Incident N v) + Fintype.card (Attached N v) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  let equiv : Incident N v ≃ {c : N.Edge // True ∧ (N.src c = v ∨ N.dst c = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  rw [Fintype.card_congr equiv]
  have h := tieRows_le N ex prior payload (fun _ => True) v
  unfold tieRows at h
  convert! h using 1
  congr! 2

/-- The raw physical subdivision charge at an old site equals that of the
original site, counting both endpoint records of a loop. -/
theorem raw_records_original (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) (fun u => u = .inl v) =
      localRecords N ex prior payload (fun u => u = v) := by
  let test : (G).Site → Prop := Sum.elim (fun u => u = v) (fun _ => False)
  have eq : test = fun u => u = .inl v := by
    funext u
    apply propext
    rcases u with u | j
    · exact ⟨congrArg Sum.inl, Sum.inl.inj⟩
    · exact ⟨False.elim,fun h => by cases h⟩
  rw [←eq]
  simpa [test] using subdivision_records_eq N routes ex prior payload test

/-- Uniform charge on any tile region of the actual installed endpoint and relay
programs. The constant covers the equality packet and guard and, in expanded
mode, the forced old incidence suffix. -/
theorem privatePrograms_load_le (old : Site.Programs N) (prior payload : N.Site → ℕ)
    (cap : ∀ v, (old v).program.staticNodes ≤ prior v ∧ (old v).program.expandedLoad ≤ payload v)
    (ex : Bool) (test : (G).Site → Prop) :
    let next := subdividePrivatePrograms N routes oldID newID portID old
    localRecords G ex (fun v => (next v).program.staticNodes) (fun v => (next v).program.expandedLoad) test ≤
      1040 * localRecords G ex (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun _ => 0)) test := by
  intro next
  let hist : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let data : (G).Site → ℕ := Sum.elim payload (fun _ => 0)
  let pub := fun v => (next v).program.staticNodes
  let work := fun v => (next v).program.expandedLoad
  apply localRecords_of_singletons G ex hist data pub work
  intro v
  let M := localRecords G ex hist data (fun u => u = v)
  have hM : 1 ≤ M := one_le_siteRecords G ex hist data v
  have hx := exchange_site_records G ex hist data pub work v
  change _ + boxCost ex (hist v) (data v) = M + boxCost ex (pub v) (work v) at hx
  change _ ≤ 1040 * M
  rcases v with v | j
  · have hc := original_program_charges N routes v oldID newID portID (old v).program
    have hs : pub (.inl v) ≤ prior v + 1034 * (Fintype.card (Incident N v) + Fintype.card (Attached N v)) :=
      hc.1.trans (Nat.add_le_add_right (cap v).1 _)
    have he : work (.inl v) ≤ payload v + incoming N v := by
      change (originalProgram N routes v oldID newID portID (old v).program).expandedLoad ≤ _
      rw [hc.2, (old v).size]
      exact Nat.add_le_add_right (cap v).2 _
    have hm := raw_records_original N routes ex prior payload v
    change M = _ at hm
    have hr := (input_rows N ex prior payload v).trans hm.symm.le
    cases ex with
    | false =>
      change _ + (prior v + 1) = M + (pub (.inl v) + 1) at hx
      omega
    | true =>
      have hin : incoming N v ≤ M := (wireCapacity_le N id v prior payload).trans hm.symm.le
      change _ + (prior v + (1 + payload v)) = M + (pub (.inl v) + (1 + work (.inl v))) at hx
      omega
  · have hs : pub (.inr j) = 1036 := (relay_charges N routes newID portID j).1
    have he : work (.inr j) = 0 := (relay_charges N routes newID portID j).2
    cases ex with
    | false =>
      change _ + 1 = M + (pub (.inr j) + 1) at hx
      omega
    | true =>
      change _ + 1 = M + (pub (.inr j) + (1 + work (.inr j))) at hx
      omega

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
section
/-! # Work words at the subdivision and parallel boundaries

Subdivision retains the whole previous extent at an original site and needs
zero work at each inserted relay. Parallelization concatenates the child
rectangles by their permanent product numbering without adding arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero zero_size false_word from OAI.Fused.B0347
open scoped Classical

variable {σ : Type*} [Fintype σ] {s : Shape} {w : ℕ}

/-- Reuse the old width rectangle and route one shared zero to every reserved
intermediate site. Unused old rows retain their previous zero words. -/
noncomputable def subdivision (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    Frame σ (Fin (s.subdivide extra).sites × Fin w) :=
  (parallelFrame prev zero).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr _ => .inr ()

theorem subdivision_size (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    (subdivision extra prev).size ≤ prev.size+1 := by
  simpa [subdivision] using Nat.add_le_add_left (zero_size (σ := σ)) prev.size

/-- Both old and inserted physical programs have exactly the work in this
public table, including subdivisions with inactive or zero-width cables. -/
theorem subdivision_covers {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (r : N.WireRoutes) (rows : Rows s N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (ports : P ↪ Fin np) (prior : Site.Programs N)
    (prev : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (hw : Covers rows.site (fun v => (prior v).program.size) prev x) :
    let next := rows.subdivide r extra fits
    let program := Subdivision.subdividePrivatePrograms N r rows.edge next.edge ports prior
    Covers next.site (fun v => (program v).program.work) (subdivision extra prev) x := by
  intro next program
  have old (i : Fin s.sites) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inl i),j) = prev.eval x (i,j) := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inl]
  have fresh (i : Fin (extra*s.edges)) (j : Fin w) :
      (subdivision extra prev).eval x (finSumFinEquiv (.inr i),j) = false := by
    simp only [subdivision,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,zero,
      Frame.step_eval,StatementCircuit.Expr.eval]
  constructor
  · rintro (v | j)
    · change value (fun j => (subdivision extra prev).eval x (finSumFinEquiv (.inl (rows.site v)),j)) =
        (prior v).program.size
      simpa only [old] using hw.live v
    · let i : Fin (extra*s.edges) := Fin.cast (Nat.mul_comm _ _) (flat (rows.edge j.1) (Fin.castLE (fits j.1) j.2))
      change value (fun k => (subdivision extra prev).eval x (finSumFinEquiv (.inr i),k)) = 0
      simpa only [fresh] using false_word (w := w)
  · intro i hi
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective i
    cases z with
    | inl j =>
      have hj : j ∉ Set.range rows.site := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [old] using hw.hole j hj
    | inr j => simpa only [fresh] using false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedDenseEpochs
section
/-! # Cumulative bank records on complete normalized physical epochs

The measured normalized machine supplies the record factor of each chosen
stage and both public cable orderings. Initial subdivision and final rounding
put its cumulative fields on the actual expansion ordinals and routed sites.
The same per-epoch factor then applies throughout the outer physical tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Epoch Epoch.Round Shortening.Adaptive Packing.InheritedBank
open scoped Classical Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

/-- Fixed factor for the cumulative fields after a full normalized site epoch. -/
noncomputable def SiteSchedule.bankRecordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => loadMultiplier e*(S.source.pattern i).record*S.fanIn) S.finalCap

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route) (fields : ∀ i, RecordData (input i).layout)

/-- Cumulative fields at a given stored histogram over any subarray of the genuine input occurrences. -/
noncomputable def partialBankFields (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) : RecordData (Mch.F.flatPack n hn (run.flat ∘ pick) q).pack.layout :=
  Mch.F.replayBankRecords Mch.saveNames n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q

/-- Every chosen intermediate ordinal inherits the actual subdivided input cap, followed
by one normalized bank multiplier per selected stage. -/
theorem partialBankFields_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q) (run.partialBankFields fields n hn pick q) ex
      ((1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n *
        ((1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M))) := by
  have hin := run.inputFields_bound fields ex M hm
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*(1+M)
  exact Mch.F.replayBankRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records ex init
    (by dsimp [init]; positivity) n hn (run.flat ∘ pick)
    (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i)))
    (fun i => (run.initialSites (pick i)).installedData_within _ ex M (hin (pick i))) q

/-- Cumulative fields of the normalized execution's original flattened summand. -/
noncomputable def expansionBankRecords (j : Fin run.expansion.terms) : RecordData (run.expansion.pack j).layout :=
  let result := run.partialBankFields fields S.rounds le_rfl id (run.enum j)
  ⟨result.prior,result.payload⟩

/-- The flat summand's original ordinal and actual terminal site motion obey the fixed
cumulative bank factor on each routed tile. -/
theorem expansionBankRecords_bound (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) (j : Fin run.expansion.terms) (t) :
    1+localRecords (run.expansion.pack j).layout ex (run.expansionBankRecords fields j).prior
      (run.expansionBankRecords fields j).payload (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤
        S.bankRecordFactor*(1+M) := by
  let q := run.enum j
  let result := run.partialBankFields fields S.rounds le_rfl id q
  have replay := run.partialBankFields_bound fields ex M hm S.rounds le_rfl id q
  have rounded := flat_output_record_bound (Mch.F.terminal run.flat q) (run.out q) result ex (by positivity) replay t
  exact rounded.trans_eq (by unfold SiteSchedule.bankRecordFactor epochRecordFactor; ring)

end SiteExecution
end PackedHistoryCircuit.Normalized

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
open private cap_reindex from OAI.Computability.BorderVNP.PackedSiteRecords
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ} (deep : S.floor+1+S.drop*T ≤ start)

/-- Feed each normalized epoch's actual cumulative fields into the next epoch of the outer tree. -/
noncomputable def denseBankRecordStep (t : ℕ)
    (child : Fin (S.fanIn^S.rounds) → (Factory.ofDenseSchedule U).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofDenseSchedule U).RecordStep child data ((Factory.ofDenseSchedule U).epoch deep t child) S.bankRecordFactor := by
  let F := Factory.ofDenseSchedule U
  by_cases ht : t < T
  · let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := U.run _ (F.levels deep ht).1 _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionBankRecords data,?_⟩
    intro ex B hc j
    have hchild (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hchild ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionBankRecords data j) ex (S.bankRecordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := actual.expansionBankRecords_bound data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hchild i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

/-- The schedule's cumulative bank factor bounds every attained normalized outer history
at every routed site tile after any number of complete epochs. -/
theorem denseBankHistory_bound (bottom : (Factory.ofDenseSchedule U).State bits start 0)
    (base : RecordData bottom.pack.layout) (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : ((Factory.ofDenseSchedule U).histories deep bottom t).Index) :
    SiteCap (((Factory.ofDenseSchedule U).histories deep bottom t).term j).route
      ((Factory.ofDenseSchedule U).historyRecords deep (denseBankRecordStep U deep) bottom base t j) ex (S.bankRecordFactor^t*B) :=
  (Factory.ofDenseSchedule U).historyRecords_bound deep (denseBankRecordStep U deep) bottom base ex B hbase t j

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankEpochFactors
section
/-! # Fixed record multipliers for an actual installed site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing InheritedBank
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- One uniform factor for a complete outer epoch of genuinely stored public site programs. -/
noncomputable def SiteSchedule.publicProgramFactor := 1040*S.bankRecordFactor

/-- A partial sequence of inner stages and its initial subdivision fit the full
epoch factor, before the terminal route is applied. -/
theorem SiteSchedule.partialProgramFactor_le (n : ℕ) (hn : n≤S.rounds) (B : ℕ) :
    (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) ≤
      S.publicProgramFactor*B := by
  let f := 1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let b := 1040*subdiv*B
  have hf : 0 < f := Nat.add_pos_left (by decide : 0 < 1) _
  apply (Nat.mul_le_mul_right b (Nat.pow_le_pow_right hf hn)).trans
  apply (Nat.le_mul_of_pos_left (f^S.rounds*b) (show 0 < 1+S.finalCap by omega)).trans_eq
  change (1+S.finalCap)*(f^S.rounds*(1040*subdiv*B)) = 1040*((1+S.finalCap)*f^S.rounds*subdiv)*B
  ring

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEpochScales
section
/-! # Choosing the two epoch exponents for the calibrated public schedule

The record multiplier, cover loss, copy multiplicity, and sparse row multiplier
come from the same finite schedule. The choices accommodate any further fixed
growth factor of the public program before any input length is supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Packing Cover Epoch
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- The number of source copies combined by the complete epoch. -/
def epochCopies (S : SiteSchedule e) := S.fanIn ^ S.rounds

/-- The multiplicative loss of tile count from the actual congruence drop. -/
def epochCoverLoss (S : SiteSchedule e) := CoverScale.factor (Cube D) ^ S.drop

/-- The row expansion including subdivision stripes and all seed rectangles. -/
noncomputable def epochRowFactor (S : SiteSchedule e) :=
  Shortening.PublicCapacity.epochFactor e S.fanIn S.rounds ⌈S.budget / S.radius⌉₊
    (Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin)

/-- The product inside the logarithm in (7.1), enlarged to cover the public
rectangular arrays and an additional fixed program multiplier. -/
noncomputable def epochGrowth (S : SiteSchedule e) (extra : ℕ) :=
  max (2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor))
    (max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)))

theorem epochCopies_pos (S : SiteSchedule e) : 1 ≤ epochCopies S :=
  Nat.one_le_pow _ _ S.positiveFanIn

theorem epochCoverLoss_pos (S : SiteSchedule e) : 1 ≤ epochCoverLoss S :=
  Nat.one_le_pow _ _ (CoverScale.one_lt_factor (Cube D)).le

theorem epochGrowth_bounds (S : SiteSchedule e) (extra : ℕ) :
    1 ≤ epochGrowth S extra ∧ epochCopies S ≤ epochGrowth S extra ∧
    epochCoverLoss S ≤ epochGrowth S extra ∧ S.recordFactor ≤ epochGrowth S extra ∧
    epochRowFactor S ≤ epochGrowth S extra ∧ extra ≤ epochGrowth S extra := by
  have hc := epochCopies_pos S
  have hq := epochCoverLoss_pos S
  have h1 : epochCopies S ≤ 2 * epochCopies S * epochCoverLoss S :=
    (show epochCopies S ≤ 2*epochCopies S by omega).trans (Nat.le_mul_of_pos_right _ hq)
  have h2 : epochCoverLoss S ≤ 2 * epochCopies S * epochCoverLoss S :=
    Nat.le_mul_of_pos_left _ (by omega)
  let M := 2 * epochCopies S * epochCoverLoss S * (1+S.recordFactor)
  have h3 : 2 * epochCopies S * epochCoverLoss S ≤ M :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 1+S.recordFactor ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : M ≤ epochGrowth S extra := le_max_left ..
  have h6 : max (epochRowFactor S) (max (S.bankRecordFactor+1) (extra+1)) ≤ epochGrowth S extra := le_max_right ..
  omega

/-- Conditions on the rational parameters picked before the stretch exponents. -/
structure EpochScales (S : SiteSchedule e) (a extra : ℕ) where
  /-- Exponent of the initial pack multiplicity. -/
  α : ℚ
  /-- Epoch rate per binary logarithm of processor length. -/
  τ : ℚ
  alpha_pos : 0 < α
  alpha_cube : (α : ℝ) * a < 1 / 10^6
  alpha_small : (α : ℝ) < 1/1000
  tau_pos : 0 < τ
  tau_small : (τ : ℝ) < α/100
  growth : (τ : ℝ) * Real.logb 2 (epochGrowth S extra) < α/10

/-- All growth factors are chosen from the calibrated schedule before the
rational parameters. The cube dimension can be any previously chosen positive integer. -/
theorem exists_epochScales (S : SiteSchedule e) (a extra : ℕ) (ha : 1 ≤ a) :
    Nonempty (EpochScales S a extra) := by
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast (epochGrowth_bounds S extra).1
  obtain ⟨α,τ,ha0,ha1,ht0,ht1,hg⟩ := TeamScales.exists_epoch_scales a ha hG
  have harp : 0 < (α : ℝ) := by exact_mod_cast ha0
  have ar : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have ax : (α : ℝ) < (1/10)/(10^5*(a:ℝ)) := by
    have lifted := (Rat.cast_lt (K := ℝ)).mpr ha1
    push_cast at lifted
    exact lifted
  have ax' := (lt_div_iff₀ (show 0 < 10^5*(a:ℝ) by positivity)).mp ax
  have cube : (α : ℝ)*a < 1/10^6 := by linarith
  have small := mul_le_mul_of_nonneg_left ar harp.le
  exact ⟨⟨α,τ,ha0,cube,by linarith,ht0,by exact_mod_cast ht1,hg⟩⟩

/-- The same saving applies to every fixed positive subfactor of (7.1). -/
theorem EpochScales.rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    {c : ℕ} (hc : 1 ≤ c) (bound : c ≤ epochGrowth S extra) :
    (s.τ : ℝ)*Real.logb 2 c ≤ (s.α : ℝ)/10 := by
  have hτ : 0 ≤ (s.τ : ℝ) := by exact_mod_cast s.tau_pos.le
  have hlog := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ))
    (by exact_mod_cast (zero_lt_one.trans_le hc) : 0 < (c:ℝ))
    (by exact_mod_cast bound : (c:ℝ) ≤ epochGrowth S extra)
  exact (mul_le_mul_of_nonneg_left hlog hτ).trans s.growth.le

/-- The enlarged private descriptors carried by the dense bank construction
use the same saving as the original public records. -/
theorem EpochScales.bank_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ:ℝ)*Real.logb 2 (S.bankRecordFactor+1 : ℕ) ≤ (s.α:ℝ)/10 := by
  apply s.rate (by omega)
  exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section
/-! # Public ranges for the actual selected combining stages

The starting rectangle belongs to the repeated bottom grid, whose repetition
increases widths. Every subdivision and all copies at each combining node
then determine the successor rectangle. The fixed source path gives the
literal number of seeds at every stage, including both the absolute tile
address and the relative bin. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- Largest number of relative bins in the fixed source path. -/
noncomputable def bins := Finset.univ.sup fun i => Fintype.card (S.source.pattern i).bins.Bin

/-- Subdivision capacity for a route at the site's prescribed move budget. -/
noncomputable def interiors := ⌈S.budget/S.radius⌉₊

/-- The depth on the scheduled path just before stage number j. -/
noncomputable def stageLevel (start t j : ℕ) :=
  let word := fun i => (S.source.pattern i).word
  Adaptive.Levels.level word (terminalDepth word S.last start t) S.last j

/-- Number of rows in the full seed-by-bin directory at a combining stage. -/
noncomputable def seedCount (start t j : ℕ) : ℕ :=
  if h : j<S.rounds then Fintype.card (Cube D → Deck (stageLevel S start t (j+1)+1)) *
    Fintype.card (S.source.pattern ⟨j,h⟩).bins.Bin else 0

/-- Initial reserved sites and cables of the repeated public grid. -/
noncomputable def bottom (start : ℕ) := gridShape (CoverScale.sites (Cube D) start)
  (Fintype.card (DeckGrid.Direction (Fintype.card (Cube D))))

/-- The exact geometry rectangle of one child at a public combining node. -/
noncomputable def before (start t j : ℕ) :=
  let seeds := seedCount S start
  let incoming := epochRows e S.fanIn S.rounds (interiors S) seeds (bottom (D := D) start) t
  combineRows e S.fanIn (seeds t) (incoming.subdivide (interiors S)) j

/-- The next public rectangle follows the literal template allocation. -/
theorem before_next (start t j : ℕ) : before S start t (j+1) =
    ((before S start t j).parallel S.fanIn).sew e (seedCount S start t j) := rfl

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- All padded identifiers and words needed by a selected kernel at its
actual scheduled rectangle, with one processor word for both pointers and scores. -/
structure Ranges (r n start t : ℕ) (j : Fin S.rounds) (den cut : ℕ) : Prop where
  /-- Admissible auxiliary depth and selector cutoff. -/
  depth : ∃ d : ℕ, 1≤d ∧ stageLevel S start t (j.val+1)+1 = d+2*(S.source.pattern j).word ∧
    (S.source.pattern j).floor ≤ stageLevel S start t (j.val+1) ∧ cut ≤ stageLevel S start t j.val+1
  /-- The incoming level is exactly two prepared word lengths above the output level. -/
  step : stageLevel S start t j.val = stageLevel S start t (j.val+1)+2*(S.source.pattern j).word
  /-- Score denominators, counts, site rows, seed rows and the two successor name spaces fit. -/
  words :
    let vol := CoverScale.sites (Cube D) (stageLevel S start t (j.val+1))
    let sub := (before S start t j).parallel S.fanIn
    let next := before S start t (j.val+1)
    let W := (2*n*r)^2
    let w := 60*logWidth r n
    let T := 2^w
    den<T ∧ S.fanIn*W<T ∧ packRunWidth vol den S.fanIn W ≤ w ∧
      sub.sites ≤ T ∧ sub.edges ≤ T ∧ seedCount S start t j ≤ T ∧ next.sites ≤ T ∧ next.edges ≤ T ∧
      Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(S.fanIn*W)+1) ≤ w ∧
      w ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ 63*logWidth r n
  /-- The tile rectangle at this stage is a quotient of the original one. -/
  tiles : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ CoverScale.sites (Cube D) start

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduleWorkBudget
section
/-! # Public, local and geometric work on one admissible range of processor sizes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit PackedHistoryCircuit.Normalized Packing TeamScales Filter
open VPVNP.VerifierNetwork Shortening.Adaptive
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Combined Boolean-frame and public-profile pin budget at the actual rounded height. -/
def historyWorkAt (k b d Q : ℕ) (α τ growth A : ℝ) (n r : ℕ) : Prop :=
  let T := epochs τ n
  let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * TeamScales.width n α) * (logWidth r n : ℝ)^d
  ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
    (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
    ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
    everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
    (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
    (∀ j < b*T, Fintype.card (G j) ≤ U) →
    ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
      r * (n : ℝ)^(92/100:ℝ)

/-- Per-cell caps after external sewing, with the pre-sewing record counts. -/
def sewnWorkAt (α τ C A : ℝ) (d n r : ℕ) : Prop :=
  ∀ pub expanded : ℕ,
    (pub : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α →
    (expanded : ℝ) ≤ A*C^(epochs τ n)*TeamScales.width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
    5*TeamScales.width n α*pub ≤ TeamScales.width n (1/100) ∧ 7*expanded ≤ TeamScales.width n (1/5)

/-- The instruction count of the linked evaluator on the source number of teams. -/
def evaluatorWorkAt (a d copies : ℕ) (α τ A B : ℝ) (n r : ℕ) : Prop :=
  let R := teams α τ copies n
  ∀ N core publicSteps localSteps : ℕ,
    core ≤ 2048*(exterior (τ/5) r n+(R+1)^3+N+r+1) →
    (N:ℝ) ≤ A*RoutingISA.Evaluator.publicWork a α r n R →
    (publicSteps:ℝ) ≤ B*RoutingISA.Evaluator.publicWork a α r n R →
    (localSteps:ℝ) ≤ B*RoutingISA.Evaluator.localWork a d α (τ/5) r n R →
    core+publicSteps+localSteps ≤ ticks (τ/5) r n

/-- All three families of budgets hold for one admissible batch-size exponent,
which precedes the constants multiplying the measured costs. -/
structure WorkBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (d Q : ℕ) (ω : ℝ) : Prop where
  history : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω
    (historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) A)
  sewn : ∀ A : ℝ, 0 ≤ A → AdmissibleRange ω (sewnWorkAt s.α s.τ (epochGrowth S extra) A d)
  evaluator : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
    AdmissibleRange ω (evaluatorWorkAt a d (epochCopies S) s.α s.τ A B)

theorem WorkBudget.shrink {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra}
    {d Q : ℕ} {u v : ℝ} (budget : WorkBudget s d Q v) (le : u ≤ v) : WorkBudget s d Q u where
  history A ha := (budget.history A ha).shrink le
  sewn A ha := (budget.sewn A ha).shrink le
  evaluator A B ha hb := (budget.evaluator A B ha hb).shrink le

theorem exists_workBudget {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (d Q : ℕ) : ∃ ω : ℝ, 0 < ω ∧ WorkBudget s d Q ω := by
  have α0 : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have αsmall := s.alpha_small
  have τsmall := s.tau_small
  have caps := epochGrowth_bounds S extra
  have hG : 1 ≤ (epochGrowth S extra : ℝ) := by exact_mod_cast caps.1
  have growth := s.rate (epochCopies_pos S) caps.2.1
  have hcopy : (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by linarith
  obtain ⟨vh,hh,hist⟩ := eventually_compiled_history_92 S.rounds d Q αsmall τ0 τsmall
    S.positiveFanIn hcopy hG s.growth.le
  obtain ⟨vs,hs,sew⟩ := ExternalSew.eventually_sewn_resources αsmall τ0 τsmall
    (epochCopies_pos S) hcopy hG s.growth.le d
  obtain ⟨ve,he,exec⟩ := RoutingISA.Evaluator.eventually_eval_clock a d ha α0.le
    s.alpha_cube (by positivity : 0 < (s.τ : ℝ)/5) (by linarith : (s.τ : ℝ)/5 < 1/25)
  refine ⟨min vh (min vs ve), lt_min hh (lt_min hs he), ⟨?_,?_,?_⟩⟩
  · intro A hA
    exact (show AdmissibleRange vh _ from hist A hA).shrink (min_le_left ..)
  · intro A hA
    exact (show AdmissibleRange vs _ from sew A hA).shrink ((min_le_right ..).trans (min_le_left ..))
  · intro A B hA hB
    apply AdmissibleRange.shrink (v := ve) _ ((min_le_right ..).trans (min_le_right ..))
    filter_upwards [exec A B hA hB, eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 1,
      eventually_ge_atTop 1] with n hn hR one
    intro r hr up N c pub loc hc hN hp hl
    exact hn r _ N c pub loc hr hR up (teams_le (epochCopies_pos S) one τ0.le hcopy) hc hN hp hl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRouteHeaderCapacity
section
/-! # Joint header and link capacities on the chosen epoch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Filter

variable {D m a extra : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}

/-- The chosen epoch exponents simultaneously bound the emitted headers and
guarantee that the actual data and shared incidences fit all native links. -/
theorem EpochScales.eventually_routed_headers (s : EpochScales S (a+1) extra) :
    ∀ᶠ n : ℕ in atTop, Cube.RouteRecords.HeaderFitsAt s.α a n ∧ Cube.RouteRecords.FitsLinksAt s.α ((s.τ:ℝ)/5) n := by
  have ha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  exact (Cube.RouteRecords.eventually_emitted_headers a ha (by linarith [s.alpha_small])).and
    (Cube.RouteRecords.eventually_leg_capacity_of_incidence (by positivity) (by linarith [s.tau_small]) (by linarith [s.tau_small,s.alpha_small]))

end Diagonal

end BorderVNP
end Computability
end OAI
end
