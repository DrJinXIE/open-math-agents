-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0332
import OAI.Fused.B0328
import OAI.Fused.B0290
import OAI.Fused.B0194x2
import OAI.Fused.B0242
import OAI.Fused.B0286x10

-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativeSerializer
section
/-!
# Wiring the physical site batch into the next endpoint table

The serializer sees the tile and successor catalog wires produced by the
placement circuit. Its other inputs are the interval directory and the public
histogram. All cable rows share this one site batch, including the repeated
requests for the reserved site of an unused cable row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

/-- The two raw cable-field arrays forwarded alongside the generated site payload. -/
abbrev CableFields (e : PaidIdentity K D m) (A : Type*) (edges w : ℕ) :=
  (Serializer.Row edges D × Serializer.DirectoryInput w) ⊕ (A × Option (Fin e.count) × Fin w)

variable {X B : Type*} [Fintype X] [Fintype B] {A : Type} [Fintype A] {sites edges seeds w : ℕ}

/-- Run the geometric circuit once. All directory and histogram columns
are forwarded by wires to the shared successor serializer. -/
noncomputable def preparedSource (e : PaidIdentity K D m)
    (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    Frame (X ⊕ CableFields e A edges w) (Source e B A sites edges seeds w) :=
  parallelFrame (sf.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

/-- The source preparation costs exactly the number of gates in the site batch. -/
theorem preparedSource_size (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B)) :
    (preparedSource (A := A) (edges := edges) (w := w) e sf).size = sf.size := by simp [preparedSource]

/-- Directory and histogram words keep their exact values; the site field
bank contains the outputs of the single geometry circuit. -/
theorem preparedSource_eval (e : PaidIdentity K D m) (sf : Frame X (Fin (siteCapacity e sites seeds) × B))
    (geo : X → Bool) (c : CableFields e A edges w → Bool) :
    (preparedSource e sf).eval (Sum.elim geo c) = Sum.elim (sf.eval geo) c := by
  have h : (Frame.initial (Sum.inl : X → X ⊕ CableFields e A edges w)).eval (Sum.elim geo c) = geo :=
    funext fun _ => by simp
  funext j
  cases j <;> simp [preparedSource,Frame.subst_eval,h]

variable {q : ℕ} {I : Type*} [Fintype I] [NeZero D]

/-- Both circuits at the prescribed static dimensions. For every genuine
directory and histogram the combined circuit gives the sewn network's exact
stable endpoint/width table, occupancy bits, and computed site payloads. -/
theorem serializer_frames (enum : Fin q ≃ I) (pat : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ) (home : Fin sites → Fin copies)
      (seed : A ≃ Fin seeds), siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Next B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w)),
        BatchRows enum pat e S d home sf ∧
        f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k + cost e edges seeds w ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (positive : N.layout.Edge → Bool) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (first : Fin D × Bool) (hist : Counts e N bin perm) geo c,
          SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            Result e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c)
              (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hgeo,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  refine ⟨sf,wire.subst (preparedSource e sf),hgeo,?_,?_⟩
  · rw [Frame.subst_size,preparedSource_size]
    exact Nat.add_le_add hsize hw
  · intro N bin perm positive old rows dummy first hist geo c src
    have hv : (wire.subst (preparedSource e sf)).eval (Sum.elim geo c) = wire.eval (Sum.elim (sf.eval geo) c) := by
      funext j; rw [Frame.subst_eval,preparedSource_eval]
    rw [hv]
    exact hout N bin perm positive old rows dummy first hist _ src

/-- Reindex the row's product-address wires to the factor order used by the
oriented segment reader. The finite successor tag is already the same type. -/
def segmentField (enum : Fin q ≃ I) (S : Finset (HyperbolicHost I)) {l lev : ℕ} (hl : lev+1=l) :
    FieldBit (↥S) I (lev+1) → ProductSlots q l ⊕ ↥S :=
  Sum.elim Sum.inr (fun s => .inl (enum.symm s.1,hl ▸ s.2))

omit [NeZero D] in
/-- The actual quotient encoding from the site serializer agrees bit by bit
with the canonical payload expected by the sparse endpoint type join. -/
theorem quotientRow_siteBits (enum : Fin q ≃ Cube D) (S : Finset (HyperbolicHost (Cube D)))
    {l lev : ℕ} (hl : lev+1=l) (x : SurfaceHost (Cube D) (lev+1)) (hx : relative lev x ∈ S) :
    quotientRow enum S lev hl x ∘ segmentField enum S hl = siteBits x hx := by
  subst l
  funext j
  rcases j with t | ⟨i,j⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,segmentField,Sum.elim_inl,quotientRow,siteBits,
      Sum.elim_inr,decide_eq_true_eq,Subtype.ext_iff]
  · simp only [Function.comp_apply,segmentField,Sum.elim_inr,quotientRow,Sum.elim_inl,
      productWires,Equiv.apply_symm_apply,siteBits]

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativeJoined
section
/-!
# Physical meaning of the sparse endpoint join on the successor table

The emitted geometry fields name the actual sewn quotient sites. Consequently
the single sparse join retrieves a canonical pair for each occupied cable and
two copies of the reserved site for each hole. The charge bit remains a
separate input, since the two endpoint lookups do not depend on it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Correspondence to the sparse type reader's exact site payload, padded
cable directory and occupancy bit on every stable row. -/
structure GeometryTable (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (y : Next B V E w → Bool) : Prop where
  /-- Every quotient site is in the fixed successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- Addresses and widths of all rows, occupied and padded. -/
  names : PublicEndpoints.Represents N sites rows dummy (y ∘ Sum.inl)
  /-- Cable row occupancy is independent of its width or charge. -/
  occupied : ∀ r, y (.inr r) = true ↔ r ∈ Set.range rows
  /-- Actual site fields in the next-stage reader's wire order. -/
  payload : ∀ v j, y (.inl (.inl (sites v,field j))) = siteBits (pos v) (valid v) j

/-- Physical occupied and padded endpoint pairs read by the sparse join.
The same joined payload works for any choice of downstream charge wires. -/
theorem GeometryTable.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {y : Next B V E w → Bool} (g : GeometryTable S N sites rows dummy pos field y)
    (charge : Fin E → Bool) (fit : V ≤ 2^w) :
    let input : Raw B V E w w → Bool := Sum.elim charge (y ∘ Sum.inl)
    let output := (expand B w fit).eval input
    (∀ e, output ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      output ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro input out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field input fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field input fit g.names g.payload⟩

variable {q m : ℕ} [NeZero D] {K : Type*} [Field K] {A : Type} [Fintype A]
variable (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (geo : BatchPorts q pat S d copies sites seeds → Bool)
    (reads : PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval geo) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  have valid := actual_sites e N bin perm positive lev pat S g counts a.copyMotion a.oldLift a.oldDeck
    a.oldType a.moved a.code a.chartEq a.deck a.projects
  refine ⟨valid,result.rows,result.occupied,?_⟩
  intro v j
  let field := segmentField enum (pat.nextSites e S) hl
  have h := batch.placement_rows_of_reads N bin perm enum pat e S home lev hl g a old seed.toEmbedding geo reads
    positive counts v (field j)
  exact (result.sites (_,field j)).trans (h.trans (congrFun
    (quotientRow_siteBits enum (pat.nextSites e S) hl _ (valid v)) j))

/-- The source circuit and serializer give exactly the representation consumed
by the sparse geometric join in the next round, for every histogram branch. -/
theorem placement_geometry (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) {d copies sites edges seeds w : ℕ}
    (home : Fin sites → Fin copies) {sf : Frame (BatchPorts q pat S d copies sites seeds)
      (Fin (siteCapacity e sites seeds) × (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)))}
    (batch : BatchRows enum pat e S d home sf) (lev : ℕ) (hl : lev+1=d+2*pat.depth)
    (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites)
    (rows : N.layout.Edge ↪ Fin edges) (seed : A ≃ Fin seeds)
    (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
    (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1)
    (hp : ∀ v, pick (home (old v)) = a.copyMotion v) (hs : ∀ v, shift (home (old v)) = a.oldDeck v)
    (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (counts : Counts e N bin perm)
    (c : CableFields e A edges w → Bool)
    (y : Next (ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)) (siteCapacity e sites seeds)
      (edgeCapacity e edges seeds) w → Bool)
    (result : Result e N bin perm positive old rows seed dummy first counts
      (Sum.elim (sf.eval (placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift)) c) y) :
    GeometryTable (pat.nextSites e S) (output e N bin perm positive first counts).layout
      (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first counts rows seed.toEmbedding)
      dummy (g.postSites N bin perm e positive counts) (segmentField enum (pat.nextSites e S) hl) y := by
  exact placement_geometry_of_reads N bin perm enum pat e S home batch lev hl g a old rows seed dummy _
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hs)
    positive first counts c y result

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicRelativeCharged
section
/-! # The physical site, pointer and charge banks on the next classifier's input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Exact row contract for the next geometric classifier. Holes have false
charge, width zero, and a duplicate endpoint pointing at their reserved site. -/
structure SegmentReady (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (mask : N.Edge → Bool) (x : Raw B V E w w → Bool) : Prop where
  /-- Every site belongs to the successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- The real stable pointer and width fields, including padding. -/
  names : PublicEndpoints.Represents N sites rows dummy (x ∘ Sum.inr)
  /-- The queried site payload is in the classifier's exact factor order. -/
  payload : ∀ v j, x (.inr (.inl (sites v,field j))) = siteBits (pos v) (valid v) j
  /-- The real post-mask is forwarded on every occupied cable. -/
  charge : ∀ z, x (.inl (rows z)) = mask z
  /-- Empty reserved cable numbers have a false charge. -/
  hole : ∀ i, i ∉ Set.range rows → x (.inl i) = false

/-- The actual charge-bearing frame yields both physical endpoints for a
live cable and the same reserved endpoint twice for a hole. -/
theorem SegmentReady.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}
    (g : SegmentReady S N sites rows dummy pos field mask x) (fit : V ≤ 2^w) :
    let joined := (expand B w fit).eval x
    (∀ e, joined ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      joined ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field x fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field x fit g.names g.payload⟩

variable {K : Type*} [Field K] [NeZero D] {A : Type} [Fintype A]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem uniformOccupiedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro A instA P bits d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hbatch,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  let read := occupiedSegmentInput e B sites edges w seed wire
  let f := read.subst (preparedSource e sf)
  refine ⟨sf,f,hbatch,?_,?_⟩
  · rw [show f.size = sf.size + read.size by simp [f,preparedSource_size]]
    rw [show read.size = (segmentInput e B sites edges w seed wire).size from occupiedSegmentInput_size ..]
    exact Nat.add_le_add hsize ((segmentInput_size e B sites edges w seed wire).trans (Nat.add_le_add_right hw _))
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  let z := Sum.elim (sf.eval geo) c
  have result := hout N bin perm positive old rows dummy first hist z src
  have geom := placement_geometry_of_reads N bin perm enum pat e S home hbatch lev hl g a old rows seed dummy geo reads
    positive first hist c (wire.eval z) result
  have heval : f.eval (Sum.elim geo c) = read.eval z := by
    funext j
    simp only [f,Frame.subst_eval,preparedSource_eval,z]
  rw [heval]
  refine ⟨?_,occupiedSegmentInput_occupied e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  rw [show read.eval z ∘ Sum.inr = (segmentInput e B sites edges w seed wire).eval z from occupiedSegmentInput_raw ..]
  refine ⟨geom.valid,segmentInput_rows e B sites edges w seed wire z N bin perm positive old rows dummy first hist result,
    ?_,segmentInput_charge e B sites edges w seed wire z N bin perm positive old rows dummy first hist src result,
    segmentInput_hole e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  intro v j
  exact (segmentInput_table e B sites edges w seed wire z _).trans (geom.payload v j)

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem occupiedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,make⟩ := uniformOccupiedGeometry_frames enum pat e S
  exact ⟨C,k,make (A := A) (P := P) (bits := bits)⟩

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := occupiedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f.select Sum.inr,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  have out := (hr N bin perm lev hl g a old rows dummy geo reads positive first hist c src).1
  have eq : (f.select Sum.inr).eval (Sum.elim geo c) = f.eval (Sum.elim geo c) ∘ Sum.inr :=
    funext fun _ => Frame.select_eval ..
  rwa [eq]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1),
          (∀ v, pick (home (old v)) = a.copyMotion v) → (∀ v, shift (home (old v)) = a.oldDeck v) →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            let geo := placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := chargedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy pick shift hp hshift positive first hist c geo src
  exact hr N bin perm lev hl g a old rows dummy geo
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hshift)
    positive first hist c src

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicParallelFrame
section
/-!
# Merging public tables from a fixed group of successor packs

Child site and cable rows occupy disjoint rectangles. Site payloads, charge
bits and width words are copied by wires. Each endpoint pointer is increased
by the start of its child's site rectangle with one binary addition. No scan
of possible sites or private payloads is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Uniform numbering of one rectangular row block per child. -/
def flat (i : Fin copies) (r : Fin V) : Fin (copies*V) := finProdFinEquiv (i,r)

/-- Row offset in the actual increasing integer order. -/
theorem flat_val (i : Fin copies) (r : Fin V) : (flat i r).val = r.val + V*i.val := rfl

/-- Inverting the stable name recovers the child and the original row. -/
theorem unflat_flat (i : Fin copies) (r : Fin V) : finProdFinEquiv.symm (flat i r) = (i,r) :=
  finProdFinEquiv.symm_apply_apply _

/-- All columns read by a parallel merge. The pointer statement applies to
every well-sized address, including those on reserved hole records. -/
structure MergeRows (f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) : Prop where
  /-- Every public bit at every site is passed through, including any auxiliary payload columns. -/
  site : ∀ x i r j, f.eval x (.inr (.inl (flat i r,j))) = x (i,.inr (.inl (r,j)))
  /-- The child charge bits pass through at the corresponding global cable names. -/
  mask : ∀ x i r, f.eval x (.inl (flat i r)) = x (i,.inl r)
  /-- The complete width words pass through bit by bit. -/
  width : ∀ x i r j, f.eval x (.inr (.inr (flat i r,.inl j))) = x (i,.inr (.inr (r,.inl j)))
  /-- A well-sized endpoint address is translated to its child's site rectangle. -/
  address : ∀ x i r side,
    let ptr := PublicEndpoints.address (fun j => x (i,.inr j)) r side
    ptr + V*i.val < 2^w →
      PublicEndpoints.address ((f.eval x) ∘ Sum.inr) (flat i r) side = ptr + V*i.val

private def plus (a : ℕ) : WidthExpr Unit := .binary .add (.field ()) (.const a)

/-- One shared word-adder per source or destination pointer. The bound is
linear in the number of child cable records and quadratic in word width,
independently of the number of other site or cable bits. -/
theorem merge_frames (B : Type*) [Fintype B] (copies V E w : ℕ) :
    ∃ f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w),
      f.size ≤ 1 + copies*E*600*(w+1)^2 ∧ MergeRows f := by
  let Lane := Fin copies × Fin E × Bool
  let get (z : Lane) (j : Unit × Fin w) : Fin copies × Raw B V E w w :=
    (z.1,.inr (.inr (z.2.1,.inr (z.2.2,j.2))))
  let add (z : Lane) := ((plus (V*z.1.val)).frame w).subst (Frame.initial (get z))
  obtain ⟨bank,hs,he⟩ := exists_parallelFrames add
  let read (p : Raw B (copies*V) (copies*E) w w) : (Fin copies × Raw B V E w w) ⊕ (Σ _ : Lane, Fin w) :=
    match p with
    | .inl u => let r := finProdFinEquiv.symm u; .inl (r.1,.inl r.2)
    | .inr (.inl (u,j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inl (r.2,j)))
    | .inr (.inr (u,.inl j)) => let r := finProdFinEquiv.symm u; .inl (r.1,.inr (.inr (r.2,.inl j)))
    | .inr (.inr (u,.inr (side,j))) => let r := finProdFinEquiv.symm u; .inr ⟨(r.1,r.2,side),j⟩
  let f := bank.withInput.select read
  refine ⟨f,?_,⟨?_,?_,?_,?_⟩⟩
  · have bound (z : Lane) : (add z).size ≤ 3*(100*(w+1)^2) := by
      simpa only [add,Frame.subst_size,Frame.initial_size,zero_add,plus,WidthExpr.nodes] using (plus (V*z.1.val)).frame_size w
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)
    simp only [Finset.sum_const,Finset.card_univ,Lane,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_id] at h
    apply (show f.size = bank.size by simp [f]).le.trans
    apply hs.trans (Nat.add_le_add_left (h.trans_eq ?_) 1)
    ring
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r j
    simp only [f,Frame.select_eval,read,unflat_flat,Frame.withInput_eval_inl]
  · intro x i r side ptr fits
    let z : Unit × Fin w → Bool := fun j => x (i,.inr (.inr (r,.inr (side,j.2))))
    have readWord : (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) =
        ((plus (V*i.val)).frame w).eval z := by
      funext j
      simp only [f,read,Frame.select_eval,unflat_flat,Frame.withInput_eval_inr,he,add,Frame.subst_eval]
      exact congrArg (fun y => ((plus (V*i.val)).frame w).eval y j) (funext fun k => Frame.initial_eval _ _ _)
    change value (fun j => f.eval x (.inr (.inr (flat i r,.inr (side,j))))) = _
    rw [readWord]
    have hfit : (plus (V*i.val)).Fits w (fun t => value (fun j => z (t,j))) := by
      change ptr < 2^w ∧ V*i.val < 2^w ∧ ptr + V*i.val < 2^w
      omega
    exact (plus (V*i.val)).frame_value w z hfit

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicParallelNames
section
/-!
# Stable geometry and cable names across the disjoint union of packs

The public rectangles use the product ordering of copy and row. A hole in
the union belongs to exactly one child's rectangle and points at the very
same child dummy site. This remains true when the allocator internally
permutes its padded slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Stable names for a sigma family of site or cable records. -/
def parallelName {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V) :
    (Σ i, X i) ↪ Fin (copies*V) where
  toFun z := flat z.1 (names z.1 z.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h := finProdFinEquiv.injective eq
    obtain rfl : i=j := congrArg Prod.fst h
    obtain rfl : x=y := (names i).injective (congrArg Prod.snd h)
    rfl

/-- Occupancy of a global rectangle entry is exactly occupancy of the local row. -/
theorem parallelName_mem {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V)
    (i : Fin copies) (r : Fin V) :
    flat i r ∈ Set.range (parallelName names) ↔ r ∈ Set.range (names i) := by
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    have hh := finProdFinEquiv.injective h
    obtain rfl : j=i := congrArg Prod.fst hh
    exact ⟨v,congrArg Prod.snd hh⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i,v⟩,rfl⟩

private noncomputable def slotNumber (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- Reserved site of the global padded slot. Undo the global slot permutation
before reading the child, then apply the local slot permutation. -/
noncomputable def parallelDummy {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (r : Fin (copies*E)) : Σ i, X i :=
  let z := finProdFinEquiv.symm (slotNumber _ r)
  ⟨z.1,dummy z.1 (rowSlot z.2)⟩

/-- The site behind a global hole is precisely the reserved site in its child. -/
theorem parallelDummy_slot {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (i : Fin copies) (r : Fin E) :
    parallelDummy dummy (rowSlot (flat i r)) = ⟨i,dummy i (rowSlot r)⟩ := by
  have h : slotNumber _ (rowSlot (flat i r)) = flat i r := (slotNumber _).apply_symm_apply _
  exact congrArg (fun z : Fin copies × Fin E => (⟨z.1,dummy z.1 (rowSlot z.2)⟩ : Σ i, X i))
    ((congrArg finProdFinEquiv.symm h).trans (unflat_flat i r))

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

private theorem stored_occupied {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (e : N.Edge) (side : Bool) : storedSite N s r pad (r e) side = s (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg s (dst_slot N r pad e)
  · exact congrArg s (src_slot N r pad e)

private theorem stored_unused {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (i : Fin E) (hi : i ∉ Set.range r) (side : Bool) : storedSite N s r pad i side = s (pad (rowSlot i)) := by
  cases side
  · exact congrArg s (unused_row N r pad i hi).2.1
  · exact congrArg s (unused_row N r pad i hi).1

/-- The parallel padded source or destination site is the child padded site at the exact global offset. -/
theorem storedSite_parallel (i : Fin copies) (r : Fin E) (side : Bool) :
    storedSite (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) (flat i r) side =
      flat i (storedSite (input i).layout (sites i) (rows i) (dummy i) r side) := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    change storedSite _ _ _ _ (parallelName rows ⟨i,u⟩) side = _
    refine (stored_occupied (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) ⟨i,u⟩ side).trans ?_
    refine Eq.trans ?_ (congrArg (flat i) (stored_occupied (input i).layout (sites i) (rows i) (dummy i) u side)).symm
    cases side <;> rfl
  · rw [stored_unused (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (flat i r) (fun hh => h ((parallelName_mem rows i r).mp hh)) side,
      stored_unused (input i).layout (sites i) (rows i) (dummy i) r h side,
      parallelDummy_slot]
    rfl

/-- Width at every global row, including a hole, is exactly the child row's width. -/
theorem storedWidth_parallel (i : Fin copies) (r : Fin E) :
    storedWidth (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r) =
      storedWidth (input i).layout (rows i) (dummy i) r := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    exact (width_slot (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) ⟨i,u⟩).trans
      (width_slot (input i).layout (rows i) (dummy i) u).symm
  · exact (unused_row (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r)
      (fun hh => h ((parallelName_mem rows i r).mp hh))).2.2.trans ((unused_row (input i).layout (rows i) (dummy i) r h).2.2.symm)

/-- The global public arrays preserve the complete actual parallel layout,
all opaque payload fields, live masks, false hole masks and local geometric
catalogs. The only width condition concerns the size of the combined site IDs. -/
theorem merge_ready {S : Finset (HyperbolicHost (Cube D))}
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (hchild : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (merge : MergeRows f) :
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => pos v.1 v.2) field (fun c => mask c.1 c.2) (f.eval fun z => x z.1 z.2) := by
  let z : Fin copies × Raw B V E w w → Bool := fun t => x t.1 t.2
  refine ⟨fun v => (hchild v.1).valid v.2,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j side
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change address ((f.eval z) ∘ Sum.inr) (flat i r) side = _
    let v := storedSite (input i).layout (sites i) (rows i) (dummy i) r side
    have hloc : address (fun b => z (i,.inr b)) r side = v.val := (hchild i).names.addresses r side
    have hbound : v.val + V*i.val < 2^w := (flat i v).isLt.trans_le fit
    refine (merge.address z i r side (hloc ▸ hbound)).trans ?_
    rw [hloc]
    exact (congrArg Fin.val (storedSite_parallel input sites rows dummy i r side)).symm
  · intro j
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change value (fun b => f.eval z (.inr (.inr (flat i r,.inl b)))) = _
    simp only [merge.width,z]
    exact ((hchild i).names.widths r).trans (storedWidth_parallel input rows dummy i r).symm
  · rintro ⟨i,v⟩ j
    exact (merge.site z i (sites i v) (field j)).trans ((hchild i).payload v j)
  · rintro ⟨i,e⟩
    exact (merge.mask z i (rows i e)).trans ((hchild i).charge e)
  · intro j hj
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (merge.mask z i r).trans ((hchild i).hole r (fun hh => hj ((parallelName_mem rows i r).mpr hh)))

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicDirectoryOccupancyMerge
section
/-! # Merging the independent cable presence column

Each child occupies one public rectangle. Its presence column follows the same
permutation as its cable rows, while the existing merge translates its pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)

variable {B X : Type*} [Fintype B] [Fintype X] {copies V E w : ℕ}

/-- One Boolean frame for presence and the existing merged table. Presence is direct wiring. -/
noncomputable def occupiedMerge
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w) :=
  let child : Frame (Fin copies × (Fin E ⊕ Raw B V E w w)) (Fin copies × Raw B V E w w) :=
    Frame.initial fun z => (z.1,.inr z.2)
  (merge.subst child).withInput.select (Sum.elim (fun j =>
    let z := finProdFinEquiv.symm j
    Sum.inl (z.1,Sum.inl z.2)) Sum.inr)

/-- The merged table uses no extra gates for the presence column. -/
theorem occupiedMerge_size
    (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)) :
    (occupiedMerge merge).size = merge.size := by
  simp [occupiedMerge]

variable (merge : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
variable (x : Fin copies × (Fin E ⊕ Raw B V E w w) → Bool)

/-- The merged segment table is precisely the ordinary merger applied to the child tables. -/
theorem occupiedMerge_raw :
    (occupiedMerge merge).eval x ∘ Sum.inr = merge.eval (fun z => x (z.1,.inr z.2)) := by
  funext j
  simp only [Function.comp_apply,occupiedMerge,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval]
  apply congrArg (fun t => merge.eval t j)
  funext z
  exact Frame.initial_eval _ _ _

/-- Reading the presence column at a flat row reads the corresponding child bit. -/
theorem occupiedMerge_flag (i : Fin copies) (r : Fin E) :
    (occupiedMerge merge).eval x (.inl (flat i r)) = x (i,.inl r) := by
  simp only [occupiedMerge,Frame.select_eval,Sum.elim_inl,unflat_flat,Frame.withInput_eval_inl]

/-- The global presence bit holds exactly on the stable names of the parallel layout. -/
theorem occupiedMerge_occupied {Edge : Fin copies → Type*} (rows : ∀ i, Edge i ↪ Fin E)
    (present : ∀ i r, x (i,.inl r) = true ↔ r ∈ Set.range (rows i))
    (j : Fin (copies*E)) :
    (occupiedMerge merge).eval x (.inl j) = true ↔ j ∈ Set.range (parallelName rows) := by
  obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [show finProdFinEquiv (i,r) = flat i r from rfl,occupiedMerge_flag,present,parallelName_mem]

/-- Build every occupied child once before applying the merged directory reader.
The budget includes the shared pointer-offset circuit and no additional occupancy gates. -/
theorem occupied_children_frames (child : Fin copies → Frame X (Fin E ⊕ Raw B V E w w)) :
    ∃ (g : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w))
      (out : Frame X (Fin (copies*E) ⊕ Raw B (copies*V) (copies*E) w w)),
      MergeRows g ∧ out.size ≤ 2 + (∑ i, (child i).size) + copies*E*600*(w+1)^2 ∧
      ∀ y, out.eval y = (occupiedMerge g).eval (fun z => (child z.1).eval y z.2) := by
  obtain ⟨g,hg,hr⟩ := merge_frames B copies V E w
  obtain ⟨f,hf,he⟩ := exists_parallelFrames child
  let bank := f.select (fun j : Fin copies × (Fin E ⊕ Raw B V E w w) => ⟨j.1,j.2⟩)
  refine ⟨g,(occupiedMerge g).subst bank,hr,?_,?_⟩
  · simp only [Frame.subst_size,occupiedMerge_size,bank,Frame.select_size]
    omega
  · intro y
    have hbank : bank.eval y = fun z => (child z.1).eval y z.2 := by
      funext z
      simp only [bank,Frame.select_eval,he]
    funext j
    rw [Frame.subst_eval,hbank]

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSubdivisionRows
section
/-!
# Physical row embeddings at epoch boundaries

The sparse rectangles from the capacity recurrence contain the actual sites
and cables. Subdivision preserves all original site IDs and reserves a fixed
range of equality-site and hop numbers for each prior cable, including holes.
Rounding and flattening the external port list leave the same ID maps available.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Epoch Cover Crossing CombiningStep PublicEndpoints PublicParallel Adaptive Packing
open scoped Classical

variable {D m : ℕ} {P : Type*} {bits : P → ℕ}

/-- Concrete embeddings of the physical layout into a pair of reserved row arrays. -/
structure Rows (s : Shape) (N : Network D P bits) where
  /-- Stable site row. -/
  site : N.Site ↪ Fin s.sites
  /-- Stable cable row, including space for unused IDs. -/
  edge : N.Edge ↪ Fin s.edges

/-- An ordered run of at most `limit` pieces of each physical edge is stored
in the rectangle for that edge's public ID. -/
private def stripe {E : Type*} {n limit : ℕ} (row : E ↪ Fin n)
    (length : E → ℕ) (fits : ∀ e, length e ≤ limit) :
    (Σ e, Fin (length e)) ↪ Fin (limit*n) where
  toFun z := Fin.cast (Nat.mul_comm n limit) (flat (row z.1) (Fin.castLE (fits z.1) z.2))
  inj' := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    have h := finProdFinEquiv.injective (Fin.cast_injective _ he)
    obtain rfl : e=f := row.injective (congrArg Prod.fst h)
    obtain rfl : i=j := Fin.ext (congrArg (fun v => v.2.val) h)
    rfl

namespace Rows

variable {s : Shape} {N : Network D P bits}

/-- Embed an actual wire subdivision at the precise capacities of the public
recurrence. Source and destination sides of an old cable use the same stripe. -/
def subdivide (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) : Rows (s.subdivide extra) (N.subdivide r) where
  site := (old.site.sumMap (stripe old.edge r.interior fits)).trans finSumFinEquiv.toEmbedding
  edge := stripe old.edge (fun e => r.interior e+1) (fun e => Nat.succ_le_succ (fits e))

/-- Retained sites keep their exact integer ID under subdivision. -/
theorem subdivide_old (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (v : N.Site) :
    ((old.subdivide r extra fits).site (.inl v)).val = (old.site v).val := rfl

/-- The `j`th equality site of a real cable is in its fixed reserved stripe. -/
theorem subdivide_inner (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e)) :
    ((old.subdivide r extra fits).site (.inr ⟨e,j⟩)).val =
      s.sites + (j.val + extra*(old.edge e).val) := rfl

/-- Hop zero is reserved even for an inactive cable with no inserted sites. -/
theorem subdivide_hop (old : Rows s N) (r : Network.WireRoutes N) (extra : ℕ)
    (fits : ∀ e, r.interior e ≤ extra) (e : N.Edge) (j : Fin (r.interior e+1)) :
    ((old.subdivide r extra fits).edge ⟨e,j⟩).val =
      j.val + (extra+1)*(old.edge e).val := rfl

/-- The route compiler needs at most the fixed number of equality sites from
the move catalog. This includes inactive and zero-width cables. -/
theorem route_interior_le {I : Type*} [Fintype I] {K : Type*} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L) (h : ℝ) (e : p.layout.Edge) :
    (s.routes h).interior e ≤ ⌈L/h⌉₊ := by
  simp [SiteRoutes.routes]
  split <;> omega

/-- Actual equality-subdivided input pack of the new epoch, on these same
reserved site and cable rectangles. -/
noncomputable def siteRoutes {I : Type*} [Fintype I] {K : Type*} [CommSemiring K] {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (old : Rows s p.layout) (r : SiteRoutes p I d L) (h : ℝ) :
    Rows (s.subdivide ⌈L/h⌉₊) (r.subdivided h).layout :=
  old.subdivide (r.routes h) _ (route_interior_le r h)

/-- Port flattening at a rounded epoch boundary preserves the exact layout
numbers, including the physical row of every original private box. -/
def flatten {k b : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {p : Pack D (Port k P b) (width bits k b) K} (old : Rows s p.layout) :
    Rows s (flattenPack b p).layout := ⟨old.site,old.edge⟩

/-- Dense physical ranking changes the allocator order but keeps its sparse
query IDs and its entire site table. -/
noncomputable def dense (old : Rows s N) : Rows s (Names.denseLayout N old.edge) :=
  ⟨old.site,densePublicRows N old.edge⟩

/-- Each child has an entire reserved rectangle in the genuine parallel pack. -/
def parallel {fan : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {p : Fin fan → Pack D P bits K}
    (child : ∀ i, Rows s (p i).layout) : Rows (s.parallel fan) (parallelPacks p).layout :=
  ⟨parallelName (fun i => (child i).site),parallelName (fun i => (child i).edge)⟩

/-- Complete sparse output row embedding at an actual shortening histogram. -/
noncomputable def sew [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (hist : Counts e p bin perm) (first : Fin D × Bool) (old : Rows s p.layout)
    {seeds : ℕ} (seed : A ↪ Fin seeds) :
    Rows (s.sew e seeds) (output e p bin perm positive first hist).layout :=
  ⟨StaticRows.siteRows e p old.site seed,StaticRows.outputRows e p bin perm positive first hist old.edge seed⟩

/-- Counts of physical rows never exceed either reserved rectangle. -/
theorem cards (r : Rows s N) : Fintype.card N.Site ≤ s.sites ∧ Fintype.card N.Edge ≤ s.edges := by
  exact ⟨(Fintype.card_le_of_injective _ r.site.injective).trans_eq (Fintype.card_fin _),
    (Fintype.card_le_of_injective _ r.edge.injective).trans_eq (Fintype.card_fin _)⟩

end Rows
end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end
