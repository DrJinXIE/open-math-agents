-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0374x0
import OAI.Fused.B0242
import OAI.Computability.BorderVNP.PackedHistoryDenseStep
import OAI.Fused.B0021
import OAI.Computability.BorderVNP.ShortenPublicParallelStage
import OAI.Fused.B0365
import OAI.Fused.B0357

-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
section
/-! # One physical scanner allocation for all sampled source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyAllocation
open private from_cells from_bundles from OAI.Fused.B0374x0

/-- A new sample of the same actual cell headers uses the same receiving
banks and the same owned-task output reservations, including for false counts. -/
theorem ReportAllocation.of_same {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {layout : ReportLayout} {cs ds : List (ReportCell layout)} {q : ReportCursor}
    (room : ReportAllocation pre post banks layout cs q) (same : eraseReportBits cs=eraseReportBits ds) :
    ReportAllocation pre post banks layout ds q := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  exact room.tape _ _

/-- Every power address read from a resampled report belongs to the original
source bundle. In particular its parameter ordinal and digit place are fixed. -/
theorem report_positions_of_same {layout : ReportLayout} {cs ds : List (ReportCell layout)}
    (same : eraseReportBits cs=eraseReportBits ds) {coordinate wordWidth : ℕ}
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth) :
    ∀ c∈ds, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<coordinate ∧ p.place<wordWidth := by
  let rows : ReportAssignments cs := ⟨ds,same.symm⟩
  let tape := (reportAssignmentEquiv cs).symm rows
  have eq : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←eq]
  intro c hc b hb p hp
  obtain ⟨origin,original,pos,rfl⟩ := from_cells _ cs 0 hc
  obtain ⟨bundle,member,offset,rfl⟩ := from_bundles _ origin.bundles _ hb
  exact source origin original bundle member p hp

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedDenseStep
section
/-! # Specialized profile expansion in the serializer's actual row order

The native stage sorts all incoming cables by stable row ID before choosing
interval endpoints. Apply the crossing on that very layout, then reindex
the successor by its physical output storage. All layouts and history
indices belong to the reference field, whereas the scalar entries used by
the private tables can lie in the finite field of the chosen branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k d next exp : ℕ} [NeZero D] {I P B : Type} [Fintype I] [Fintype B]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E] {child : Fin k → PlacedPack D P bits K I d}

variable (s : Stage m B next child) (input : ∀ i, Tracked Team Param Gadget exp (child i).pack.layout)

/-- Merge the child tags with the child index retained on every power position. -/
noncomputable def merged : Tracked (Fin k × Team) Param Gadget exp (raw child).layout :=
  ⟨Network.parallelTables (fun i => (child i).pack.layout) (fun i => (input i).tags),
    PowerWords.parallel (fun i => (input i).tags) (fun i => (input i).words)⟩

/-- The tagged input at the slots where the public interval allocator reads it. -/
noncomputable def ordered : Tracked (Fin k × Team) Param Gadget exp s.input.layout :=
  (Storage.dense (raw child).layout s.slot).tracked (merged input)

variable (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

/-- The tags and full power words on the sorted-stage output at this public profile. -/
noncomputable def stageOutput (q : s.Index e) :
    Tracked (Fin k × Team) Param Gadget exp (s.result e q).pack.layout := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  exact ⟨(roundTags src s.label s.perm (e.specialize y hy) pos s.orient (0,false) q).table,
    roundWords src s.label s.perm (e.specialize y hy) pos s.orient (0,false) tags.words q⟩

/-- Sum of the actual sorted-profile outputs over the specialized field. -/
theorem stage_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports fun z : Fin k × P => bits z.2) :
    (∏ i, ((input i).valued values).tensor (fun p => x (i,p))) =
      ∑ q : s.Index e, ((stageOutput s input e y hy pos q).valued values).tensor x := by
  let tags := ordered s input
  let src : Pack D (Fin k × P) (fun z => bits z.2) (Entry Param Gadget) := ⟨s.input.layout,tags.tags⟩
  refine (Network.parallel_value (fun i => (child i).pack.layout)
    (fun i v z p => interpret values ((input i).tags v z p)) x).symm.trans ?_
  refine ((Storage.dense (raw child).layout s.slot).tracked_tensor (merged input) values x).symm.trans ?_
  refine (roundTags_sum src s.label s.perm (e.specialize y hy) pos s.orient (0,false) values lookup x).trans ?_
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems (s.Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDenseReady
section
/-! # Reading the complete saved cable directory at a normalized physical node

The physical table carries both the segment fields and a separate presence
column. Dense saving preserves the sparse public queries at their exact row
numbers, including the queries for zero-width occupied cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

/-- The public site and cable addresses and the site reserved for each virtual row. -/
structure Directory (p : PlacedPack D P bits K (Cube D) lev) (V E : ℕ) where
  /-- Injective site names in the prepared rectangle. -/
  sites : p.pack.layout.Site ↪ Fin V
  /-- Injective cable names in the prepared rectangle. -/
  cables : p.pack.layout.Edge ↪ Fin E
  /-- Site used by the dummy loop at each vacant cable slot. -/
  dummy : Fin E → p.pack.layout.Site

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- The charged geometry and the independently readable presence column of a stored pack. -/
structure Reads (x : Fin E ⊕ Raw Data V E w w → Bool) : Prop where
  /-- Catalog membership, exact site payload, pointers, widths and charge for the next classifier. -/
  geometry : SegmentReady S p.pack.layout a.sites a.cables a.dummy p.site field p.charged (x ∘ Sum.inr)
  /-- Presence is read independently of charge and width. -/
  present : ∀ j, x (.inl j) = true ↔ j ∈ Set.range a.cables

/-- The same physical rows after saving the pack in dense cable order. -/
noncomputable def dense : Directory (p.dense a.cables) V E :=
  ⟨a.sites,PublicEndpoints.densePublicRows p.pack.layout a.cables,a.dummy⟩

/-- Saving the cable order preserves every actual site name. -/
theorem dense_sites : a.dense.sites = a.sites := rfl

/-- The densely saved cable retains precisely its original stable sparse row. -/
theorem dense_cable (z : p.pack.layout.Edge) :
    a.dense.cables (Names.denseSlot p.pack.layout a.cables z) = a.cables z :=
  PublicEndpoints.densePublicRows_slot p.pack.layout a.cables z

/-- On every assignment the ready table continues to describe the densely stored successor. -/
theorem reads_dense {x : Fin E ⊕ Raw Data V E w w → Bool} (h : a.Reads S field x) :
    a.dense.Reads S field x := by
  refine ⟨PublicParallel.dense_ready h.geometry,?_⟩
  intro j
  exact (h.present j).trans (by
    change j ∈ Set.range a.cables ↔ j ∈ Set.range (PublicEndpoints.densePublicRows p.pack.layout a.cables)
    rw [PublicEndpoints.densePublicRows_range])

end Directory

private noncomputable def sewnRows {D m nEdges nSeeds : ℕ} [NeZero D] {K : Type*} [Field K]
    {P A : Type} [Fintype A] {bits : P → ℕ} (e : PaidIdentity K D m) (N : Pack D P bits K)
    (label : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (orient : N.layout.Edge → Bool)
    (hist : CombiningStep.Counts e N label perm) (old : N.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds) :
    (CombiningStep.output e N label perm orient (0,false) hist).layout.Edge ↪ Fin (edgeCapacity e nEdges nSeeds) :=
  outputRows e N label perm orient (0,false) hist old seed

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

set_option maxHeartbeats 1600000 in
/-- Exact saved directory at a histogram of the densely sorted physical stage.
Its cable rows are the actual old-band, hook, residual and bank candidates of
the successor serializer. -/
noncomputable def directory (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) →
      SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) :
    Directory (s.result e hist) (siteCapacity e nSites nSeeds) (edgeCapacity e s.rowCount nSeeds) :=
  by
    let N := s.input
    let out := CombiningStep.output e N s.label s.perm s.orient (0,false) hist
    let cols : N.layout.Edge ↪ Fin s.rowCount := CutCircuit.denseRows (raw child).layout s.slot
    refine ⟨?_,?_,?_⟩
    · change SiteShape e N _ ↪ Fin _
      exact siteRows e N old seed
    · change out.layout.Edge ↪ Fin _
      exact sewnRows e N s.label s.perm s.orient hist cols seed
    · exact dummy

/-- The old vertices and new bank sites are stored at exactly the row numbers
computed by the public site directory. These names are unaffected by the
subsequent dense cable save. -/
theorem directory_sites (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) : (s.directory e old seed dummy hist).sites = siteRows e s.input old seed := rfl

/-- Stable numeric cable row, with the actual sorted old cable, cut band,
or seed-template cable used by the native serializer. -/
noncomputable def cableNumber (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) : ℕ :=
  (outputRows e s.input s.label s.perm s.orient (0,false) hist
    (CutCircuit.denseRows (raw child).layout s.slot) seed z).val

/-- The actual saved directory uses the serializer's numeric cable rows. -/
theorem directory_cableNumber (old : (raw child).layout.Site ↪ Fin nSites)
    (seed : ((Cube D → Deck (d'+1)) × B) ↪ Fin nSeeds)
    (dummy : Fin (edgeCapacity e s.rowCount nSeeds) → SiteShape e s.input ((Cube D → Deck (d'+1)) × B))
    (hist : s.Index e) (z : (s.result e hist).pack.layout.Edge) :
    ((s.directory e old seed dummy hist).cables z).val = s.cableNumber e seed hist z := rfl

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedEndpointTransport
section
/-! # Recovering the pre-save endpoints from the real node output

The stable sparse cable name travels with each cable through the second
dense sort. The saved pointer and width words therefore describe the
original combining step as well as its stored presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

/-- Select the endpoint and metadata pins of a physical field table from a
common source that also exposes the old operands and histogram. -/
def Fields.mapPins {s e p c d k w : ℕ} {σ τ : Type*} (F : Fields s e p c d k w σ) (select : σ → τ) :
    Fields s e p c d k w τ where
  sites := F.sites
  cells := F.cells
  owner i := select ∘ F.owner i
  ptr i := select ∘ F.ptr i
  edgeWidth i := select ∘ F.edgeWidth i
  auxWidth i := select ∘ F.auxWidth i
  portWidth i := select ∘ F.portWidth i

/-- Change only the types of the scheduled site and cable rectangles. -/
def Fields.castRect {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') : Fields V' E' np C d k w σ := by
  subst V'; subst E'
  exact f

/-- Scheduled rectangle transport preserves the numeric site key at every
row, including the unused site rows. -/
theorem Fields.castRect_site {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') (i : Fin V') :
    ((f.castRect hv he).sites i).val = (f.sites (Fin.cast hv.symm i)).val := by
  subst V'; subst E'; rfl

end Packing.CellAddressCircuit

namespace Packing.Inherited.Views

open Crossing Shortening Shortening.PublicEndpoints Cover Epoch PackedHistoryCircuit.Normalized CellAddressCircuit ParseBatchSort
open scoped Classical BorderVNP.Epoch.Cube

variable {D V E np C d k w lev : ℕ} {P K σ : Type} {bits : P → ℕ}
variable (p saved : PlacedPack D P bits K (Cube D) lev) (dir : Directory p V E) (names : Directory saved V E)
variable (F : Fields V E np C d k w σ) (port : P ↪ Fin np)

/-- Reading the selected public operands in a combined frame gives the same
endpoint receipt on the combined input assignment. -/
theorem EndpointData.mapPins {N : Network D P bits} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {τ : Type*} {x : σ → Bool} (select : σ → τ) (y : τ → Bool) (same : y ∘ select = x)
    (h : EndpointData N F v a port x) : EndpointData N (F.mapPins select) v a port y := by
  subst x
  exact ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

/-- Undo the actual dense save, preserving every cable's sparse name,
endpoints and width, all attached ports, and every unoccupied row. -/
theorem EndpointData.of_named_save {x : σ → Bool} (stored : saved = p.dense dir.cables) (hs : HEq names dir.dense)
    (h : EndpointData saved.pack.layout F names.sites names.cables port x) :
    EndpointData p.pack.layout F dir.sites dir.cables port x := by
  subst saved
  cases eq_of_heq hs
  let N := p.pack.layout
  let old (z : N.Edge) := Names.denseSlot N dir.cables z
  have same (z : N.Edge) : dir.dense.cables (old z) = dir.cables z := dir.dense_cable z
  constructor
  · intro z
    have src : (p.dense dir.cables).pack.layout.src (old z) = N.src z := Names.src_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inl a)))) (same z).symm).trans
      ((h.src (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) src))
  · intro z
    have dst : (p.dense dir.cables).pack.layout.dst (old z) = N.dst z := Names.dst_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inr a)))) (same z).symm).trans
      ((h.dst (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) dst))
  · exact h.attach
  · intro z
    have width : (p.dense dir.cables).pack.layout.width (old z) = N.width z := Names.width_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.edgeWidth a)) (same z).symm).trans ((h.edge (old z)).trans width)
  · exact h.port
  · intro i hi
    apply h.edgeHole i
    rintro ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := (Names.denseSlot N dir.cables).surjective a
    exact hi ⟨z,(same z).symm⟩
  · exact h.portHole

/-- Numeric agreement of the two row assignments transports every physical
endpoint to the original emitter's static rectangles. -/
theorem EndpointData.castRect {N : Network D P bits} {V' E' : ℕ} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {v' : N.Site ↪ Fin V'} {a' : N.Edge ↪ Fin E'} {x : σ → Bool} (hv : V = V') (he : E = E')
    (hnv : ∀ i, (v i).val = (v' i).val) (hne : ∀ i, (a i).val = (a' i).val)
    (h : EndpointData N F v a port x) : EndpointData N (F.castRect hv he) v' a' port x := by
  subst V'; subst E'
  have eqv : v = v' := DFunLike.ext _ _ fun i => Fin.ext (hnv i)
  have eqa : a = a' := DFunLike.ext _ _ fun i => Fin.ext (hne i)
  subst v'; subst a'; exact h

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportCableTransport
section
/-! # Reindexing the issued report fields to the native cable rectangle

The geometry export counts the sewn cables in its own sparse array.  The signed
arena reserves that same number of cable rows.  Transport along this equality
preserves the branch representation and the absolute addresses of its output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}

/-- Transport of the cable rectangle preserves the entire embedding of cell codes. -/
@[simp] theorem CellAddressCircuit.Fields.castRect_cells (he : m = m') :
    (F.castRect rfl he).cells = F.cells := by
  subst m'
  rfl

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {x : σ → Bool}

/-- Every actual cable keeps its ordinal and the transported fields represent
the same sites, endpoints, widths and holes. -/
theorem CellAddressPhysical.Represents.castCables (he : m = m')
    (h : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites (edges.trans (finCongr he).toEmbedding) ports (F.castRect rfl he) x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

variable [Fintype σ] {J A o W : ℕ} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ}

/-- The issued word-addressed RAM image is also the image of the reindexed fields. -/
theorem Image.castCables (he : m = m') {mem : ℕ → ℕ} (h : Image F old live x origin mem) :
    Image (F.castRect rfl he) old live x origin mem := by
  subst m'
  exact h

/-- The report's private staging and internal-wire views form exactly the
same output frame after the cable rectangle is reindexed. -/
theorem castCables_withPrivateViews (he : m = m') (rest : Frame σ (Outputs o w)) :
    withPrivateViews (F.castRect rfl he) old rest = withPrivateViews F old rest := by
  subst m'
  rfl

/-- Reuse the word receipt of the geometry program at every appended output,
including the absolute offset past the original triples and routing arrays. -/
theorem castCables_privateWords (he : m = m') {mem : ℕ → Word W} {rest : Frame σ (Outputs o w)}
    (h : ∀ i : Fin ((C+(J+C))+o),
      mem (origin+m*3+count m C J A+i.val) =
        word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j)))) :
    ∀ i : Fin ((C+(J+C))+o), mem (origin+m'*3+count m' C J A+i.val) =
      word W (value fun j => (withPrivateViews (F.castRect rfl he) old rest).eval x (.inl (i,j))) := by
  subst m'
  exact h

end RoutingOutputs

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportPrivateWords
section
/-! # Word readback of the private views on a report with no trailing outputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit GeometryFrameEncoding VPVNP.BurstRAM VPVNP.VerifierNetwork
open RoutingISA DiagonalResidueRAM ParseBatchSort

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] {F : Fields s m n C d k w σ}
    {old : Fin J → Fin s} {x : σ → Bool} {origin : ℕ} {mem : Memory W}

/-- When all the appended words are private fields, the original native
readback gives the full word array used by the report continuation. -/
theorem privateWords_without_tail (rest : Frame σ (Outputs 0 w))
    (saved : ∀ i : Fin (C+(J+C)), readings mem (origin+m*3+count m C J A+i.val) =
      value (fun j => (privateViews F old).eval x (i,j))) :
    ∀ i : Fin ((C+(J+C))+0), mem (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j))) := by
  intro i
  let j : Fin (C+(J+C)) := i
  change mem (origin+m*3+count m C J A+(j.castAdd 0).val) =
    word W (value fun z => (withPrivateViews F old rest).eval x (.inl (j.castAdd 0,z)))
  simp only [withPrivateViews,GeometryOutput.prepend_first,Fin.val_castAdd]
  rw [←saved j]
  apply Fin.ext
  exact (Nat.mod_eq_of_lt (mem _).isLt).symm

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalHostReportRectangles
section
/-! # Reading original host geometry through the planner's cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}
    {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {cell : N.Site → Fin C}
    {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s} {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n}
    {x : σ → Bool}

/-- A native table represented after the checked cable reindexing still
represents the same original sparse identifiers. -/
theorem CellAddressPhysical.Represents.of_castCables (same : m=m')
    (h : Represents N cell aux sites (edges.trans (finCongr same).toEmbedding) ports (F.castRect rfl same) x) :
    Represents N cell aux sites edges ports F x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete physical geometry image before the canonical placement is
also the image of the original network rectangle. -/
theorem Image.of_castCables [Fintype σ] (same : m=m') {J A : ℕ} {old : Fin J → Fin s}
    {live : Fin A → Fin n} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image (F.castRect rfl same) old live x origin mem) : Image F old live x origin mem := by
  subst m'
  exact h

end RoutingOutputs
end Packing

end BorderVNP
end Computability
end OAI
end
