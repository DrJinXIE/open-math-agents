-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0256
import OAI.Fused.B0287x2
import OAI.Fused.B0375x1
import OAI.Fused.B0349x1
import OAI.Fused.B0338
import OAI.Fused.B0365
import OAI.Fused.B0346
import OAI.Fused.B0377x1a
import OAI.Fused.B0364

-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldLanes
section
/-! # The actual input lanes of a retained site after exterior sewing

A host keeps its old internal cables. A formerly supplied scalar bit is
read either at its grouped free slot or at the physical interval cable
for the corresponding exterior pair. An unoccupied old slot reads zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical
open private localSlot from OAI.Fused.B0242
open private fill from OAI.Fused.B0256

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Free] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- A previously visible bit has become a grouped free lane or one endpoint of
a true external cable, possibly a loop at the same retained host. -/
def bundleLane (v : N.Site) :
    (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) → (FineView.layout N lane).attach (B.ports t) = v → InputLane out v
  | .inl f,h => .inr ⟨⟨(freeLane f).1,(aligned f).trans h⟩,(freeLane f).2⟩
  | .inr (false,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩,j⟩
  | .inr (true,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩,j⟩

local notation "slot" => bundleLane N lane B gw freeLane owner aligned

/-- Pull back each original incidence bit through the actual fine view,
exterior cable pairing, and grouping of the free literal and pin slots. -/
noncomputable def sewnLane (v : N.Site) : InputLane N v → Option (InputLane out v)
  | .inl ⟨e,j⟩ => some (.inl ⟨⟨.inl e.val,e.property⟩,j⟩)
  | .inr ⟨a,j⟩ =>
    if h : ∃ p, lane p = ⟨a.val,j⟩ then
      let p := h.choose
      have hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      some (slot v (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply p)).trans hp))
    else none

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Old and new physical site ordinals use their own current edge and port
directories. A missing fine lane has no new source ordinal. -/
noncomputable def sewnRead (v : N.Site) (i : Fin (incoming N v)) : Option (Fin (incoming out v)) :=
  Option.map (sourceOrder out edge port v)
    (sewnLane N lane B gw freeLane owner aligned v ((sourceOrder N oldEdge oldPort v).symm i))

local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

omit [Fintype Free] in
/-- All original incident fields are read at their true new source ordinals
when the exterior pairing and the free port groups supply the table input. -/
theorem sewnRead_table {K : Type*} (T : N.Tables K) (v : N.Site)
    (z : ∀ e : Incident out v, Fin ((out).width e.val) → Bool) (x : ∀ p : Attached out v, Fin (gw p.val) → Bool) :
    let oldZ := fun e : Incident N v => z ⟨.inl e.val,e.property⟩
    let free := fun f : Attached B.layout v => fun _ : Fin 1 => x ⟨(freeLane f.val).1,(aligned f.val).trans f.property⟩ (freeLane f.val).2
    let fine := fun p : Attached (FineView.layout N lane) v => localSlot B v z free (B.ports.symm p.val)
      ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans p.property)
    let oldX := fun a : Attached N v => fun j : Fin (width a.val) => fill lane ⟨a.val,j⟩ fun p hp =>
      fine ⟨p,(congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) hp).trans a.property⟩ 0
    (∀ k, (read₀ v k).elim false (inputWords out edge port v z x) = inputWords N oldEdge oldPort v oldZ oldX k) ∧
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T)) v z x = T v oldZ oldX) := by
  intro oldZ free fine oldX
  refine ⟨?_,rfl⟩
  intro k
  obtain ⟨l,rfl⟩ := (sourceOrder N oldEdge oldPort v).surjective k
  rcases l with ⟨e,j⟩ | ⟨a,j⟩
  · simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some,Option.elim_some]
    exact (inputWords_wire out edge port v z x _ _).trans (inputWords_wire N oldEdge oldPort v oldZ oldX e j).symm
  · rw [inputWords_port N oldEdge oldPort v oldZ oldX a j]
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,oldX,fill]
    split
    · rename_i h
      let p := h.choose
      let hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      have pull (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) (ht : (FineView.layout N lane).attach (B.ports t) = v) :
          inputWords out edge port v z x (sourceOrder out edge port v (slot v t ht)) = localSlot B v z free t ht 0 := by
        rcases t with f | ⟨side,c,j'⟩
        · exact inputWords_port out edge port v z x _ _
        · cases side <;> exact inputWords_wire out edge port v z x _ _
      exact pull (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply _)).trans hp)
    · rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldPortCover
section
/-! # Combining retained cable and free-word interval rows at a sewn site

Each unchanged physical cable has one affine interval. Each old grouped
port contributes its genuine local list of free, linked and zero intervals.
The source directory converts these word offsets to absolute old input
ordinals, including loop edges and zero-width words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped BigOperators Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

/-- The actual old physical wire occupies one interval at its new named sparse row. -/
noncomputable def wireInterval (e : Incident N v) : Interval :=
  ⟨wireStart N oldEdge oldPort v e,N.width e.val,
    some (wireStart out edge port v ⟨.inl e.val,e.property⟩)⟩

/-- Relocate an individual port's within-word interval to the actual old incidence ordinal. -/
def atOffset (start : ℕ) (p : Interval) : Interval := ⟨start+p.oldStart,p.width,p.source⟩

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

/-- A true per-port interval cover and the one-to-one old wire rows together
cover the entire source map of the exterior-sewn private program. -/
theorem covers_port_words (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    Covers ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))) read₀ := by
  let list := (Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun p => (chunks p).map (atOffset (pr p)))
  have mem (p : Interval) (hp : p ∈ list) : (∃ e, wr e = p) ∨
      ∃ a q, q ∈ chunks a ∧ atOffset (pr a) q = p := by
    simpa [list,List.mem_flatMap,List.mem_map] using hp
  have wire (e : Incident N v) (k : Fin (N.width e.val)) :
      (read₀ (ord (.inl ⟨e,k⟩))).map Fin.val = some ((wireStart out edge port v ⟨.inl e.val,e.property⟩)+k.val) := by
    simp only [sewnRead,Equiv.symm_apply_apply,sewnLane,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v ⟨.inl e.val,e.property⟩ k)
  constructor
  · intro p hp
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · exact wireEnd_le N oldEdge oldPort v e
    · exact (Nat.add_assoc _ _ _).trans_le ((Nat.add_le_add_left ((cover a).oldFit q hq) _).trans
        (portEnd_le N oldEdge oldPort v a))
  · intro p hp j hj
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · cases hj
      exact wireEnd_le out edge port v ⟨.inl e.val,e.property⟩
    · exact (cover a).newFit q hq j hj
  · intro p hp i hi k hk
    rcases mem p hp with ⟨e,rfl⟩ | ⟨a,q,hq,rfl⟩
    · let j : Fin (N.width e.val) := ⟨i,hi⟩
      have eqn : k = ord (.inl ⟨e,j⟩) := Fin.ext (hk.trans (wireOrdinal N oldEdge oldPort v e j).symm)
      exact eqn ▸ wire e j
    · let j : Fin (width a.val) := ⟨q.oldStart+i,(Nat.add_lt_add_left hi _).trans_le ((cover a).oldFit q hq)⟩
      have eqn : k = ord (.inr ⟨a,j⟩) := Fin.ext
        (hk.trans ((Nat.add_assoc _ _ _).trans (portOrdinal N oldEdge oldPort v a j).symm))
      rw [eqn]
      exact (cover a).agrees q hq i hi j rfl
  · intro k
    obtain ⟨word,rfl⟩ := (ord).surjective k
    rcases word with ⟨e,j⟩ | ⟨a,j⟩
    · exact ⟨wr e,List.mem_append_left _ (List.mem_map.mpr ⟨e,by simp,rfl⟩),j.val,j.isLt,wireOrdinal N oldEdge oldPort v e j⟩
    · obtain ⟨q,hq,i,hi,eqn⟩ := (cover a).covers j
      refine ⟨atOffset (pr a) q,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩),i,hi,?_⟩
      exact (portOrdinal N oldEdge oldPort v a j).trans ((congrArg (pr a+·) eqn).trans (Nat.add_assoc ..).symm)

/-- The actual emitted canonical row count is bounded by one row per old
incident edge plus the exact sum of the old port interval counts. -/
theorem port_words_count (chunks : Attached N v → List Interval)
    (cover : ∀ p, Covers (chunks p) (fun k : Fin (width p.val) => read₀ (ord (.inr ⟨p,k⟩)))) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + ∑ p, (chunks p).length := by
  have h := intervals_length_le read₀ _ (covers_port_words N lane B gw freeLane owner aligned oldEdge oldPort edge port v chunks cover)
  simpa [List.length_flatMap,List.map_map,Function.comp_def,Finset.sum_toList] using h

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover
section
/-! # Concatenating the per-copy exterior intervals within a grouped port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped BigOperators Classical

/-- The actual copy-major intervals of a grouped word retain their new
source ordinals and shift the old offset by the copy's physical width. -/
noncomputable def copyIntervals (copies width : ℕ) (chunks : Fin copies → List Interval) : List Interval :=
  Finset.univ.toList.flatMap fun i => (chunks i).map (atOffset (i.val*width))

private theorem copyOrdinal {n m : ℕ} (i : Fin n) (j : Fin m) : (finProdFinEquiv (i,j)).val = i.val*m+j.val := by
  change j.val+m*i.val = _
  ac_rfl

/-- Repeated copying preserves the exact source classification of every old
bit, including zero clamps and empty grouped words. -/
theorem copies_cover {copies width next : ℕ} (read : Fin (copies*width) → Option (Fin next))
    (chunks : Fin copies → List Interval) (cover : ∀ i, Covers (chunks i) (fun j => read (finProdFinEquiv (i,j)))) :
    Covers (copyIntervals copies width chunks) read := by
  have mem (p : Interval) (hp : p ∈ copyIntervals copies width chunks) :
      ∃ i q, q ∈ chunks i ∧ atOffset (i.val*width) q = p := by
    simpa [copyIntervals,List.mem_flatMap,List.mem_map] using hp
  constructor
  · intro p hp
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    calc
      (i.val*width+q.oldStart)+q.width = i.val*width+(q.oldStart+q.width) := Nat.add_assoc ..
      _ ≤ i.val*width+width := Nat.add_le_add_left ((cover i).oldFit q hq) _
      _ = (i.val+1)*width := (Nat.succ_mul ..).symm
      _ ≤ copies*width := Nat.mul_le_mul_right width i.isLt
  · intro p hp j hj
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    exact (cover i).newFit q hq j hj
  · intro p hp j hj k hk
    obtain ⟨i,q,hq,rfl⟩ := mem p hp
    let l : Fin width := ⟨q.oldStart+j,(Nat.add_lt_add_left hj _).trans_le ((cover i).oldFit q hq)⟩
    have eqn : k = finProdFinEquiv (i,l) := Fin.ext (hk.trans ((Nat.add_assoc ..).trans (copyOrdinal i l).symm))
    rw [eqn]
    exact (cover i).agrees q hq j hj l rfl
  · intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨q,hq,l,hl,eqn⟩ := (cover i).covers j
    refine ⟨atOffset (i.val*width) q,List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,l,hl,?_⟩
    exact (copyOrdinal i j).trans ((congrArg (i.val*width+·) eqn).trans (Nat.add_assoc ..).symm)

/-- One physical width interval per copy of each genuine per-copy descriptor. -/
theorem copyIntervals_length {copies width : ℕ} (chunks : Fin copies → List Interval) :
    (copyIntervals copies width chunks).length = ∑ i, (chunks i).length := by
  simp [copyIntervals,List.length_flatMap]

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldUnique
section
/-! # Uniqueness of source lanes under concatenation of sparse staging descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- A source ordinal belongs to this row's half-open old interval. -/
def Interval.Hits (p : Interval) (k : ℕ) : Prop := p.oldStart ≤ k ∧ k < p.oldStart+p.width

/-- Two descriptor occurrences share no original lane. This includes empty rows at any offset. -/
def Interval.Separate (p q : Interval) : Prop := ∀ k, p.Hits k → q.Hits k → False

/-- A separated cover selects exactly one physical list index, even when some descriptors
are empty or have equal source fields. -/
theorem Covers.unique_index {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) (disjoint : xs.Pairwise Interval.Separate) (k : Fin old) :
    ∃! i : Fin xs.length, (xs.get i).Hits k.val := by
  obtain ⟨p,hp,j,hj,hk⟩ := covered.covers k
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp hp
  have hit : (xs.get i).Hits k.val := by rw [eq]; unfold Interval.Hits; omega
  refine ⟨i,hit,?_⟩
  intro a ha
  rcases lt_trichotomy a i with h|h|h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint a i h) _ ha hit)
  · exact h
  · exact False.elim ((List.pairwise_iff_get.mp disjoint i a h) _ hit ha)

/-- Filtering the reservations with zero physical width preserves the source map. -/
theorem Covers.keep_positive {old next : ℕ} {xs : List Interval} {read : Fin old → Option (Fin next)}
    (covered : Covers xs read) : Covers (xs.filter (fun p => decide (0 < p.width))) read := by
  refine ⟨fun p hp => covered.oldFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.newFit p (List.mem_filter.mp hp).1,
    fun p hp => covered.agrees p (List.mem_filter.mp hp).1,?_⟩
  intro k
  obtain ⟨p,hp,j,hj,eq⟩ := covered.covers k
  exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true (Nat.zero_lt_of_lt hj)⟩,j,hj,eq⟩

/-- Relocating all rows by the same base preserves disjointness. -/
theorem Interval.Separate.atOffset {p q : Interval} (h : p.Separate q) (base : ℕ) :
    (SewnField.atOffset base p).Separate (SewnField.atOffset base q) := by
  intro k ha hb
  change base+p.oldStart ≤ k ∧ k < base+p.oldStart+p.width at ha
  change base+q.oldStart ≤ k ∧ k < base+q.oldStart+q.width at hb
  exact h (k-base) (by unfold Interval.Hits; omega) (by unfold Interval.Hits; omega)

/-- Assemble independently ordered source words. Their physical bases must identify a unique
word for every shared ordinal. Each word's internal row order is unrestricted. -/
theorem offsetBlocks_separate {ι : Type*} [Fintype ι] (width start : ι → ℕ) (chunks : ι → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width a)
    (unique : ∀ a b (i : Fin (width a)) (j : Fin (width b)), start a+i.val = start b+j.val → a=b)
    (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (start a))).Pairwise Interval.Separate := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.pairwise_map.mpr ((each a).imp fun h => h.atOffset _),?_⟩
  apply (Finset.univ.nodup_toList : (Finset.univ : Finset ι).toList.Pairwise (·≠·)).imp
  intro a b ne p hp q hq k hk hl
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hq
  have pc := within a p pm
  have qc := within b q qm
  change start a+p.oldStart ≤ k ∧ k < start a+p.oldStart+p.width at hk
  change start b+q.oldStart ≤ k ∧ k < start b+q.oldStart+q.width at hl
  exact ne (unique a b ⟨k-start a,by omega⟩ ⟨k-start b,by omega⟩ (by simp only; omega))

/-- The copy-major grouping of physical rows is disjoint on the whole old port word. -/
theorem copyIntervals_separate {copies width : ℕ} (chunks : Fin copies → List Interval)
    (within : ∀ a p, p ∈ chunks a → p.oldStart+p.width ≤ width) (each : ∀ a, (chunks a).Pairwise Interval.Separate) :
    (copyIntervals copies width chunks).Pairwise Interval.Separate := by
  apply offsetBlocks_separate (fun _ => width) (fun a => a.val*width) chunks within _ each
  intro a b i j h
  have eq : finProdFinEquiv (a,i) = finProdFinEquiv (b,j) := Fin.ext (by
    change i.val+width*a.val = j.val+width*b.val
    simpa only [Nat.add_comm,Nat.mul_comm] using h)
  exact congrArg Prod.fst (finProdFinEquiv.injective eq)

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileOrdinal
section
/-! # The actual grouped field lane at a team, tile, and copy offset

An occupied field slot is read exactly at the grouped lane recorded by
the grid. The same statement detects every missing lane of the padded
last tile. All team and port coordinates use their genuine enumerations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)

local notation "g" => blockWidth (r*n) V
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "teams" => teamBlocks groups copies count

/-- The inverse grouped lane lookup uses the same team and team-local
ordinal as the native physical tile run. -/
theorem groupedLane_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (p : PublicPort R r (G.program.length+t) link) :
    groupLane p = ⟨a,finProdFinEquiv (i,j)⟩ ↔
      p.1 = (teams).symm (a.1,i) ∧ (teamOrdinal p).val = a.2.val*g+j.val := by
  let u := teams p.1
  let slot := wiredLane G V hV p.2
  have physical : groupLane p = ⟨(u.1,slot.1),finProdFinEquiv (u.2,slot.2)⟩ := rfl
  have c := wiredLane_coordinates G hV p.2
  change slot.1.val = (teamOrdinal p).val/g ∧ slot.2.val = (teamOrdinal p).val%g at c
  constructor
  · intro eqn
    rw [physical] at eqn
    have hgroup := congrArg Sigma.fst eqn
    have hbit := finProdFinEquiv.injective (congrArg (fun k : Σ _ : Fin groups × Fin V, Fin (copies*g) => k.2) eqn)
    have team : u = (a.1,i) := Prod.ext (congrArg (fun z : Fin groups × Fin V => z.1) hgroup)
      (congrArg (fun z : Fin copies × Fin g => z.1) hbit)
    have tile : slot.1 = a.2 := congrArg Prod.snd hgroup
    have lane : slot.2 = j := congrArg Prod.snd hbit
    refine ⟨(teams).eq_symm_apply.mpr team,?_⟩
    calc
      (teamOrdinal p).val = (teamOrdinal p).val/g*g+(teamOrdinal p).val%g := (Nat.div_add_mod' ..).symm
      _ = a.2.val*g+j.val := by rw [← c.1,← c.2,tile,lane]
  · rintro ⟨ht,ho⟩
    have team : u = (a.1,i) := (teams).eq_symm_apply.mp ht
    have tile : slot.1 = a.2 := Fin.ext (c.1.trans ((Nat.div_eq_iff hg).mpr (by rw [ho]; have := j.isLt; omega)))
    have lane : slot.2 = j := Fin.ext (c.2.trans (by rw [ho]; simp [Nat.mod_eq_of_lt j.isLt]))
    rw [physical,team,tile,lane]

/-- The actual finite lookup classifies exactly the unique linked/free
slot that occupies a named old grouped incidence lane. -/
theorem lookup_grouped_iff (hg : 0 < g) (a : Fin groups × Fin V) (i : Fin copies) (j : Fin g)
    (s : TileRuns.Slot R r (G.program.length+t) link g) :
    TileRuns.lookup ((teams).symm (a.1,i)) a.2.val j = some s ↔
      groupLane (TileRuns.port R r (G.program.length+t) link g s) = ⟨a,finProdFinEquiv (i,j)⟩ :=
  (TileRuns.lookup_some ..).trans (groupedLane_iff G hV count hg a i j _).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileSources
section
/-! # Affine terminal reads on a genuine finite candidate's tile runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

/-- A copy-local port lane as seen at the old site's actual physical ordinal. -/
noncomputable def copyRead (k : Fin g) : Option (Fin (incoming out v)) :=
  read₀ (ord (.inr ⟨a,finProdFinEquiv (i,k)⟩))

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i

private theorem live (k : Fin g) (s : slots) (hs : TileRuns.lookup u a.val.2.val k = some s) :
    ∃ ht : (FineView.layout N groupLane).attach (h.bundle.ports s) = v,
      readAt k = some (sourceOrder out edge port v
        (bundleLane N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room) v s ht)) := by
  have lane : groupLane (h.bundle.ports s) = ⟨a.val,finProdFinEquiv (i,k)⟩ :=
    (lookup_grouped_iff G hV count hg a.val i k s).mp hs
  let ht := (congrArg (fun j : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach j.1) lane).trans a.property
  refine ⟨ht,?_⟩
  have ex : ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := ⟨h.bundle.ports s,lane⟩
  have unique : ex.choose = h.bundle.ports s := (groupLane).injective (ex.choose_spec.trans lane.symm)
  simp only [copyRead,sewnRead,Equiv.symm_apply_apply,sewnLane,dite_eq_left ex,unique,Equiv.symm_apply_apply,
    Option.map_some]

/-- Unoccupied old lanes are precisely zero clamps. -/
theorem copyRead_zero (k : Fin g) (hs : TileRuns.lookup (r:=r) (w:=literalWidth) (link:=link) u a.val.2.val k = none) :
    readAt k = none := by
  have no : ¬ ∃ p, groupLane p = ⟨a.val,finProdFinEquiv (i,k)⟩ := by
    rintro ⟨p,hp⟩
    let s := (TileRuns.port R r literalWidth link g).symm p
    have eqn : TileRuns.lookup u a.val.2.val k = some s :=
      (lookup_grouped_iff G hV count hg a.val i k s).mpr (by simpa [s] using hp)
    simp [hs] at eqn
  simp [copyRead,sewnRead,sewnLane,no]

/-- A live free slot reads its old tile offset inside the actual named
free-port word of the retained host. -/
theorem copyRead_free (k : Fin g) (f : FreePort R r literalWidth) (hs : TileRuns.lookup (link:=link) u a.val.2.val k = some (.inl f)) :
    ∃ p : Attached out v, p.val = (u,a.val.2) ∧
      (readAt k).map Fin.val = some (portStart out edge port v p+k.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inl f) hs
  let p : Attached out v := ⟨(free f).1,(h.groupAligned hg room f).trans ht⟩
  have coord := TileRuns.lookup_free_lane hg room u a.val.2 k f hs
  have lane : (free f).2 = k := congrArg (fun z : Σ _ : FreeBlock R V, Fin g => z.2) coord
  refine ⟨p,congrArg Sigma.fst coord,?_⟩
  rw [yes,Option.map_some]
  apply congrArg some
  exact (portOrdinal out edge port v p (free f).2).trans (congrArg (portStart out edge port v p+·) (congrArg Fin.val lane))

/-- A linked bit reads the given lane of its real interval cable, at the
physical named source or target incidence (including a shared loop). -/
theorem copyRead_cable (k : Fin g) (side : Bool) (c : Cables R r literalWidth link g) (j : Fin (cableWidth c))
    (hs : TileRuns.lookup u a.val.2.val k = some (.inr (side,⟨c,j⟩))) :
    ∃ e : Incident out v, e.val = .inr c ∧
      (readAt k).map Fin.val = some (wireStart out edge port v e+j.val) := by
  obtain ⟨ht,yes⟩ := live G hV count N h hg oldEdge oldPort edge port v a i k (.inr (side,⟨c,j⟩)) hs
  cases side
  · let e : Incident out v := ⟨.inr c,Or.inl ((h.bundle.atEnd c false j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)
  · let e : Incident out v := ⟨.inr c,Or.inr ((h.bundle.atEnd c true j).symm.trans ht)⟩
    refine ⟨e,rfl,?_⟩
    rw [yes,Option.map_some]
    exact congrArg some (wireOrdinal out edge port v e j)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnPortWordDisjoint
section
/-! # Distinct physical cable and grouped-port input intervals at one real sewn site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port v

local notation "wr" => wireInterval N lane B gw owner oldEdge oldPort edge port v
local notation "pr" => portStart N oldEdge oldPort v

omit [Fintype P] in
/-- The source enumeration distinguishes both ends at distinct hosts, one incidence for a
loop, and all attached grouped words. Translating their internal fragments to this same
old ordinal numbering gives pairwise disjoint descriptors over the entire site. -/
theorem port_words_separate (chunks : Attached N v → List Interval)
    (within : ∀ a q, q ∈ chunks a → q.oldStart+q.width ≤ width a.val)
    (separate : ∀ a, (chunks a).Pairwise Interval.Separate) :
    ((Finset.univ.toList.map wr) ++ (Finset.univ.toList.flatMap fun a => (chunks a).map (atOffset (pr a)))).Pairwise
      Interval.Separate := by
  have wireHit (e : Incident N v) (k : ℕ) (hit : (wr e).Hits k) :
      ∃ i : Fin (N.width e.val), (ord (.inl ⟨e,i⟩)).val = k := by
    let start := wireStart N oldEdge oldPort v e
    change start ≤ k ∧ k < start+N.width e.val at hit
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [wireOrdinal]
    change start+(k-start)=k
    omega
  have attachedHit (a : Attached N v) (q : Interval) (hq : q ∈ chunks a) (k : ℕ)
      (hit : (atOffset (pr a) q).Hits k) :
      ∃ i : Fin (width a.val), (ord (.inr ⟨a,i⟩)).val = k := by
    let start := pr a
    change start+q.oldStart ≤ k ∧ k < start+q.oldStart+q.width at hit
    have cap := within a q hq
    refine ⟨⟨k-start,by omega⟩,?_⟩
    rw [portOrdinal]
    change start+(k-start)=k
    omega
  apply List.pairwise_append.mpr
  constructor
  · apply List.pairwise_map.mpr
    apply (Finset.univ.nodup_toList : (Finset.univ : Finset (Incident N v)).toList.Pairwise (·≠·)).imp
    intro a b ne k ha hb
    obtain ⟨i,ai⟩ := wireHit a k ha
    obtain ⟨j,bj⟩ := wireHit b k hb
    have eq := (ord).injective (Fin.ext (ai.trans bj.symm))
    exact ne (congrArg Sigma.fst (Sum.inl.inj eq))
  constructor
  · apply offsetBlocks_separate (fun a : Attached N v => width a.val) pr chunks within _ separate
    intro a b i j eq
    have ordEq := (portOrdinal N oldEdge oldPort v a i).trans (eq.trans (portOrdinal N oldEdge oldPort v b j).symm)
    exact congrArg Sigma.fst (Sum.inr.inj ((ord).injective (Fin.ext ordEq)))
  · intro a ha b hb k h₁ h₂
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨q,hm,rfl⟩ := List.mem_map.mp hb
    obtain ⟨i,eq₁⟩ := wireHit e k h₁
    obtain ⟨j,eq₂⟩ := attachedHit p q hm k h₂
    cases (ord).injective (Fin.ext (eq₁.trans eq₂.symm))

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileCovers
section
/-! # At most six exterior staging intervals per original tile and copy

The true physical pieces, contiguous free region, and clamped tail of one
tile give a complete interval cover of the sparse executable site's old
input. Their source ordinals use the new physical wire and port rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "u" => Equiv.symm tm (Prod.fst (Subtype.val a),i)
local notation "slots" => TileRuns.Slot R r literalWidth link g

local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "tileRun" => TileRuns.Run R r literalWidth link g u (Fin.val (Prod.snd (Subtype.val a)))

/-- Convert a genuine tile fragment into its physical source interval. Empty
fragments at the upper endpoint have no source, and do not access the bank. -/
noncomputable def fragment (q : tileRun) : Interval :=
  ⟨q.first,q.width,if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none⟩

local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i

private theorem fragment_agrees (q : tileRun) (j : ℕ) (hj : j<q.width) (k : Fin g) (hk : k.val=q.first+j) :
    (readAt k).map Fin.val = (fr q).source.map (·+j) := by
  have fit := q.fit
  let first : Fin g := ⟨q.first,by omega⟩
  have hfirst : q.first<g := first.isLt
  rw [fragment]
  simp only [dite_eq_left hfirst]
  change (readAt k).map Fin.val = ((readAt first).map Fin.val).map (·+j)
  have r₀ := q.read 0 (by omega) first (Nat.add_zero _).symm
  have r₁ := q.read j hj k hk
  cases kind : q.kind with
  | zero =>
    rw [kind] at r₀ r₁
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i first r₀,
      copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k r₁]
    rfl
  | «free» =>
    rw [kind] at r₀ r₁
    obtain ⟨f₀,h₀⟩ := r₀
    obtain ⟨f₁,h₁⟩ := r₁
    obtain ⟨p₀,v₀,b₀⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i first f₀ h₀
    obtain ⟨p₁,v₁,b₁⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k f₁ h₁
    have same : p₁ = p₀ := Subtype.ext (v₁.trans v₀.symm)
    rw [b₀,b₁,same,hk]
    simp [first,Nat.add_assoc]
  | cable side c =>
    rw [kind] at r₀ r₁
    obtain ⟨j₀,v₀,h₀⟩ := r₀
    obtain ⟨j₁,v₁,h₁⟩ := r₁
    obtain ⟨e₀,ve₀,b₀⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i first side c j₀ h₀
    obtain ⟨e₁,ve₁,b₁⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j₁ h₁
    have same : e₁=e₀ := Subtype.ext (ve₁.trans ve₀.symm)
    simp [b₀,b₁,same,v₀,v₁]

/-- The physical field, pin and cable pieces cover every live or clamped
old lane in this copy of the retained tile word. -/
theorem tile_cover (small : g ≤ link) :
    Covers ((TileRuns.runs (r:=r) (w:=literalWidth) u a.val.2.val hg small).map fr) readAt := by
  constructor
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact q.fit
  · intro p hp z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    by_cases positive : 0<q.width
    · have fit := q.fit
      let last : Fin g := ⟨q.first+(q.width-1),by omega⟩
      have eqn := fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q (q.width-1) (by omega) last rfl
      rw [hz] at eqn
      cases he : readAt last with
      | none => simp [he] at eqn
      | some s =>
        simp [he] at eqn
        have hs := s.isLt
        change z+q.width ≤ _
        omega
    · have zero : q.width=0 := by omega
      change (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) = some z at hz
      change z+q.width ≤ _
      rw [zero,Nat.add_zero]
      split at hz
      next hl =>
        cases hs : readAt ⟨q.first,hl⟩ with
        | none => simp [hs] at hz
        | some s =>
          simp [hs] at hz
          exact hz ▸ Nat.le_of_lt s.isLt
      next => cases hz
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact fragment_agrees G hV count N h hg oldEdge oldPort edge port v a i q
  · intro k
    obtain ⟨q,hq,j,hj,hk⟩ := TileRuns.runs_cover (r:=r) (w:=literalWidth) u a.val.2.val hg small k
    exact ⟨fr q,List.mem_map.mpr ⟨q,hq,rfl⟩,j,hj,hk⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileSemantic
section
/-! # Scalar meaning of the emitted reconstruction row of a real terminal tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
private theorem tile_room : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

/-- The appended physical row ID is the sparse exterior slot selected by the fixed four-slot naming. -/
theorem tile_piece_id (c : Cables R r w₀ link g) :
    (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

/-- Values of the physical endpoint columns consumed by the tile fragment frame. -/
structure TileColumns : Prop where
  /-- The name of the site that originally hosts the grouped input port. -/
  site : ∀ p, value (x ∘ f.owner (finProdFinEquiv p)) = owner (N.attach p)
  /-- The old site-local input offset of the entire grouped port. -/
  original : ∀ v (a : Attached N v), value (x ∘ f.oldStart (finProdFinEquiv a.val)) =
    portStart N oldEdge oldPort v a
  /-- The new site-local offset of each remaining port. -/
  live : ∀ v (a : Attached out v), value (x ∘ f.newStart (.inr (port a.val))) =
    portStart out edge port v a
  /-- The new site-local offset of the low endpoint, including a shared loop. -/
  source : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) true)) =
    wireStart out edge port ((out).src (.inr c)) ⟨.inr c,Or.inl rfl⟩
  /-- The new site-local offset of the high endpoint, including a shared loop. -/
  dest : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) false)) =
    wireStart out edge port ((out).dst (.inr c)) ⟨.inr c,Or.inr rfl⟩

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room

include hg in
private theorem endpoint_at (s : Bool) (c : Cables R r w₀ link g) (j : Fin (cableWidth c)) (k : Fin g)
    (hk : TileRuns.lookup u a.val.2.val k = some (.inr (s,⟨c,j⟩))) :
    (if s then (out).dst (.inr c) else (out).src (.inr c)) = v := by
  have eq := (lookup_grouped_iff G hV count hg a.val i k (.inr (s,⟨c,j⟩))).mp hk
  have ht := (congrArg (fun p : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach p.1) eq).trans a.property
  have endSite := (h.bundle.atEnd c s j).symm.trans ht
  cases s <;> exact endSite

/-- The live endpoint operand in a positive physical range is the source of the real affine `Grid.fragment`. -/
theorem tile_source (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    (itemAt q).endpoint.map (fun e => value (x ∘ f.newStart e)+(itemAt q).displacement) = (fr q).source := by
  have fit := q.fit
  have low : q.first < g := by omega
  let k : Fin g := ⟨q.first,low⟩
  have live := q.read 0 pos k (Nat.add_zero _).symm
  simp only [fragment,dite_eq_left low]
  change _ = (readAt k).map Fin.val
  cases kind : q.kind with
  | zero =>
    rw [kind] at live
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k live]
    simp [item,kind]
  | «free» =>
    rw [kind] at live
    obtain ⟨z,hz⟩ := live
    obtain ⟨p,eq,rd⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k z hz
    have dest := cols.live v p
    change value (x ∘ f.newStart (.inr (finProdFinEquiv p.val))) = _ at dest
    rw [eq] at dest
    simp only [item,kind,Option.map_some,rd,dest,k]
    rfl
  | cable side c =>
    rw [kind] at live
    obtain ⟨j,hj,hj'⟩ := live
    obtain ⟨e,eq,rd⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j hj'
    simp only [hj,Nat.add_zero] at rd
    rw [rd]
    have vt := endpoint_at G hV count N h hg v a i side c j k hj'
    obtain ⟨z,inc⟩ := e
    change z = Sum.inr c at eq
    subst z
    have named : (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl
    cases side
    · change (out).src (.inr c) = v at vt
      subst v
      have hs := cols.source c
      rw [named] at hs
      simp only [item,kind,Bool.not_false,Option.map_some,Nat.add_zero]
      exact congrArg some hs
    · change (out).dst (.inr c) = v at vt
      subst v
      have hs := cols.dest c
      rw [named] at hs
      simp only [item,kind,Bool.not_true,Option.map_some,Nat.add_zero]
      exact congrArg some hs

/-- A parsed public tile item is the scalar-valued site name and the true old-port fragment after its two old offsets are added. -/
theorem tileItem_parsed (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    f.parsed x (itemAt q) = ⟨owner v,⟨portStart N oldEdge oldPort v a+(i.val*g+q.first),q.width,(fr q).source⟩⟩ := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have previous := cols.original v a
  have site := (cols.site a.val).trans (congrArg owner a.property)
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  change Fragment.Parsed.mk _ (Interval.mk _ _ _) = _
  congr 1
  · simpa only [item,team,Prod.mk.eta] using site
  · congr 1
    · simpa only [item,team,Prod.mk.eta] using congrArg (·+(i.val*g+q.first)) previous

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireRoster
section
/-! # The true old-wire incidence roster in the exterior sewing fragment rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D : ℕ} {A : Type} {bits : A → ℕ} (L : Network D A bits)

/-- One live source interval for each positive-width old cable at a physical site. -/
abbrev Incidences := Σ v : L.Site, {z : Incident L v // 0 < L.width z.val}

variable {m : ℕ} (edgeID : L.Edge ↪ Fin m)

/-- The source owns a loop's unique row. Every other cable has two distinct physical ends. -/
noncomputable def index (a : Incidences L) : Fin (2*m) :=
  ordinal (edgeID a.2.val.val,decide (L.src a.2.val.val = a.1))

/-- Different positive physical incidences get different source slots. -/
theorem index_injective : Function.Injective (index L edgeID) := by
  rintro ⟨v,⟨⟨e,he⟩,we⟩⟩ ⟨u,⟨⟨f,hf⟩,wf⟩⟩ eq
  have pair := ordinal.injective eq
  have ef : e=f := edgeID.injective (congrArg Prod.fst pair)
  subst f
  have side : decide (L.src e=v) = decide (L.src e=u) := congrArg Prod.snd pair
  have loc : v=u := by
    by_cases h : L.src e=v
    · have h' : L.src e=u := of_decide_eq_true (side.symm.trans (decide_eq_true h))
      exact h.symm.trans h'
    · have h' : L.src e≠u := of_decide_eq_false (side.symm.trans (decide_eq_false h))
      exact (he.resolve_left h).symm.trans (hf.resolve_left h')
  subst u
  rfl

variable {s n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)
variable (siteID : L.Site ↪ Fin s) (portID : A ↪ Fin n) (x : τ → Bool)
variable (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
variable (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID)

include beforeOK occupied in
/-- The active set of the actual sparse gate frame is precisely the image of the
positive physical incidences, including on padded directories with empty slots. -/
theorem active_range (i : Fin (2*m)) :
    Fragment.active ((frame F B old present retained).eval x) i = true ↔ i ∈ Set.range (index L edgeID) := by
  obtain ⟨⟨a,src⟩,rfl⟩ := ordinal.surjective i
  rw [frame_active]
  constructor
  · rintro ⟨occ,pos,side⟩
    obtain ⟨e,rfl⟩ := (occupied a).mp occ
    have hp : 0<L.width e := (beforeOK.edge e) ▸ pos
    cases src with
    | true => exact ⟨⟨L.src e,⟨⟨e,Or.inl rfl⟩,hp⟩⟩,by simp [index]⟩
    | false =>
      have unequal := side.resolve_left (by decide)
      have diff : L.src e ≠ L.dst e := by
        intro h
        apply unequal
        change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) =
          value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
        rw [beforeOK.src,beforeOK.dst,h]
      exact ⟨⟨L.dst e,⟨⟨e,Or.inr rfl⟩,hp⟩⟩,by simp [index,diff]⟩
  · rintro ⟨⟨v,⟨⟨e,hv⟩,hp⟩⟩,eq⟩
    have same := ordinal.injective eq
    have ea : edgeID e=a := congrArg Prod.fst same
    have sa : decide (L.src e=v)=src := congrArg Prod.snd same
    subst a
    subst src
    refine ⟨(occupied _).mpr ⟨e,rfl⟩,(beforeOK.edge e).symm ▸ hp,?_⟩
    by_cases hs : L.src e=v
    · exact Or.inl (decide_eq_true hs)
    · right
      have hd := hv.resolve_left hs
      change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) ≠ value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
      rw [beforeOK.src,beforeOK.dst]
      exact fun h => hs ((siteID.injective (F.sites.injective (Fin.ext h))).trans hd)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireImage
section
/-! # Exact physical cable intervals in the actual exterior-sewn directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ)

/-- The stable appended cable rectangle begins after all retained cable slots. -/
def retainedRow (m extra : ℕ) (i : Fin m) : Fin (m+extra) := finSumFinEquiv (.inl i : Fin m ⊕ Fin extra)

/-- The public four-word fragment rows on the concrete pre-sew and appended post-sew fields. -/
noncomputable def sewnFrame : Frame (σ ⊕ Bool) (Fragment.Pin (2*m) w) :=
  frame F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)

variable (hp : p.Valid) {P : Type} (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
variable (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (pre : Views.EndpointData L F siteID edgeID portID (x ∘ Sum.inl))
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)
variable (oldFit : ∀ v, incoming L v < 2^w) (newFit : ∀ v, incoming (finalLayout p hosts) v < 2^w)

local notation3 (prettyPrint := false) "interval" => wireInterval L lane hosts.bundle (fun _ : FreeBlock p.R p.sites => p.g)
  hosts.groupOwner edgeID portID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding

include pre post oldFit newFit in
/-- At its genuine row the decoded fragment is exactly the old cable's affine interval,
with the source ordinal taken at the same site's new sparse cable slot. -/
theorem sewn_parse (v : L.Site) (z : Incident L v) :
    Fragment.parse ((sewnFrame F p name present).eval x) (ordinal (edgeID z.val,decide (L.src z.val=v))) =
      ⟨(F.sites (siteID v)).val,interval v z⟩ := by
  let src := decide (L.src z.val=v)
  let output := finalLayout p hosts
  let rows := mergedEdges p hp edgeID
  let newWire : Incident output v := ⟨.inl z.val,z.property⟩
  have oldStart := Views.incident_value L F siteID edgeID portID pre oldFit v z
  have newStart := Views.incident_value output (FieldExport.fields F p name) siteID rows finProdFinEquiv.toEmbedding
    post newFit v newWire
  have owner : value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)) = (F.sites (siteID v)).val := by
    by_cases h : L.src z.val=v
    · simpa only [src,h,decide_true,Layer.edgeEnd,ite_true] using (pre.src z.val).trans (congrArg (fun u => (F.sites (siteID u)).val) h)
    · simpa only [src,h,decide_false,Layer.edgeEnd,Bool.false_eq_true,ite_false] using (pre.dst z.val).trans
        (congrArg (fun u => (F.sites (siteID u)).val) (z.property.resolve_left h))
  have moved : rows newWire.val = retainedRow m p.slots (edgeID z.val) := rfl
  change value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
    (.inl (Layer.edgeEnd (rows newWire.val) src),j)) = wireStart output rows finProdFinEquiv.toEmbedding v newWire at newStart
  rw [moved] at newStart
  rw [sewnFrame,frame_parse]
  change Fragment.Parsed.mk (value ((x ∘ Sum.inl) ∘ F.ptr (Layer.edgeEnd (edgeID z.val) src)))
    ⟨value (fun j => (Views.frame F).eval (x ∘ Sum.inl) (.inl (Layer.edgeEnd (edgeID z.val) src),j)),
     value ((x ∘ Sum.inl) ∘ F.edgeWidth (edgeID z.val)),some (value (fun j => (Views.frame (FieldExport.fields F p name)).eval x
      (.inl (Layer.edgeEnd (retainedRow m p.slots (edgeID z.val)) src),j)))⟩ = _
  rw [owner,oldStart,pre.edge,newStart]
  rfl

private theorem projected {n w : ℕ} (y : Fragment.Pin n w → Bool) (v : ℕ) :
    Fragment.siteRuns v (Fragment.list y) =
      ((List.finRange n).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=v))).map
        (fun i => (Fragment.parse y i).run) := by
  unfold Fragment.siteRuns Fragment.list
  induction List.finRange n with
  | nil => rfl
  | cons i l ih =>
    cases h : Fragment.active y i <;> by_cases hs : (Fragment.parse y i).site=v <;> simp [h,hs,ih]

variable (live : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range edgeID)

include pre post oldFit newFit live in
/-- Filtering the actual enabled rows at one named site gives precisely its positive-width
old cable intervals in any duplicate-free enumeration of that site's true incident cables. -/
theorem sewn_siteRuns (v : L.Site) (wires : List (Incident L v)) (nodup : wires.Nodup)
    (all : ∀ z, z ∈ wires) :
    (Fragment.siteRuns (F.sites (siteID v)).val (Fragment.list ((sewnFrame F p name present).eval x))).Perm
      ((wires.filter (fun z => decide (0<L.width z.val))).map (interval v)) := by
  let y := (sewnFrame F p name present).eval x
  let owner := (F.sites (siteID v)).val
  let key (z : Incident L v) := ordinal (edgeID z.val,decide (L.src z.val=v))
  let on := (List.finRange (2*m)).filter (fun i => Fragment.active y i && decide ((Fragment.parse y i).site=owner))
  let pos := wires.filter fun z => decide (0<L.width z.val)
  have unique : Function.Injective key := fun a b h => Subtype.ext (edgeID.injective (congrArg Prod.fst (ordinal.injective h)))
  have enabled := active_range L edgeID F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)
    siteID portID x pre live
  have parse := sewn_parse L siteID edgeID portID F p name present hp lane hosts x pre post oldFit newFit
  have mem (i) : i ∈ on ↔ i ∈ pos.map key := by
    simp only [on,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq,List.mem_map,pos]
    constructor
    · rintro ⟨h,here⟩
      obtain ⟨⟨u,⟨z,hz⟩⟩,rfl⟩ := (enabled i).mp h
      have pz := parse u z
      have he : (F.sites (siteID u)).val = owner := (congrArg Fragment.Parsed.site pz).symm.trans here
      have eq : u=v := siteID.injective (F.sites.injective (Fin.ext he))
      subst u
      exact ⟨z,⟨all z,hz⟩,rfl⟩
    · rintro ⟨z,⟨_,hz⟩,rfl⟩
      exact ⟨(enabled (key z)).mpr ⟨⟨v,⟨z,hz⟩⟩,rfl⟩,congrArg Fragment.Parsed.site (parse v z)⟩
  have eq := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((nodup.filter _).map unique)).mpr mem
  rw [projected]
  change (on.map (fun i => (Fragment.parse y i).run)).Perm (pos.map (interval v))
  have out := eq.map fun i => (Fragment.parse y i).run
  rw [List.map_map] at out
  exact out.trans (List.Perm.of_eq (List.map_congr_left fun z _ => congrArg Fragment.Parsed.run (parse v z)))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end
