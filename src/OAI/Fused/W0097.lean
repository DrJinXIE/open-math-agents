-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0081
import OAI.Fused.W0071
import OAI.Fused.W0047
import OAI.Fused.W0087
import OAI.Fused.W0086
import OAI.Fused.W0057
import OAI.Fused.W0063
import OAI.Fused.W0069
import OAI.Computability.BorderVNP.PackedNativeDemandPlacement
import OAI.Fused.B0374x0
import OAI.Fused.W0012
import OAI.Fused.B0357
import OAI.Fused.W0082
import OAI.Fused.W0065
import OAI.Fused.B0312
import OAI.Fused.W0033
import OAI.Fused.W0036
import OAI.Fused.W0067a

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorFragmentReportWords
section
/-! # Original words at a finite scalar reporter return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA.Evaluator ScheduleClock
open private host_order from OAI.Fused.W0047

/-- The immutable part of the primary frame and the actual cell bank pointers
at a scalar report exit. A signed report may additionally write the descriptor count at frame word 35. -/
structure ReportWords (a : Layout) (frame : ℕ) (initial written result : ℕ → ℕ) (signed : Bool := false) : Prop where
  primary : frame+112 ≤ a.cube.header.header
  lower : ∀ x < a.cube.header.header, x≠frame+13 → x≠frame+46 → x≠frame+90 → (signed = true → x≠frame+35) → result x=initial x
  banks : ∀ c<a.cube.cells, result (a.cube.hostDirectory+c*2+1)=written (a.cube.hostDirectory+c*2+1)

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local notation "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- A chronological report can only touch its assigned banks and report
directories. Below those banks the opened control count is the one extra
primary word changed by the four opening passes. -/
theorem Layout.report_words {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {entry : Memory w} {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (H) frame (readings entry) w)
    (place : OpenSuffix.Placement (H) a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry) {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (dir : Reports.Directory pub opened.val.2.2 a.before banks (a.controlRows team frame offsets control live ports)
      source scalars digits) (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2) :
    ReportWords a frame initial written (readings reported.val.2.2) := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [base] using valid
  have img := ((OpenSuffix.run (H) atFrame).sound opened.property).2
  rw [base] at img
  have opening (x : ℕ) (low : x<a.cube.cellBank) (ne : x≠frame+90) :
      readings reported.val.2.2 x=readings entry x :=
    (dir.low reported _ (bankAt.symm ▸ low)).trans ((congrFun img x).trans (a.open_image_low owner hdr place x low ne))
  obtain ⟨headBelow,_,_,hostBelow,_,_⟩ := host_order a.cube
  refine ⟨keep.primary,fun x hx n13 n46 n90 _ => (opening x (hx.trans_le headBelow) n90).trans
    (keep.lower x hx n13 n46),?_⟩
  intro c hc
  obtain ⟨first,pubEnd,link,ownerEnd,pairEnd,hostEnd,_,_⟩ := a.cube.writer_order
  have before := keep.primary
  have inTable : a.cube.publicBase ≤ a.cube.hostDirectory+c*2+1 ∧
      a.cube.hostDirectory+c*2+1 < a.cube.records := by omega
  exact (opening _ (by omega) (by omega)).trans (keep.tables _ inTable.1 inTable.2)

variable {a : Layout} {initial written result : ℕ → ℕ} {signed : Bool} (h : ReportWords a frame initial written result signed)

include h

/-- Original primary words outside the three updated counters. -/
theorem ReportWords.frame_word (j : ℕ) (old : j<112) (a13 : j≠13) (a46 : j≠46) (a90 : j≠90)
    (a35 : signed = true → j≠35 := by simp) :
    result (frame+j)=initial (frame+j) := by
  have low := h.primary
  exact h.lower _ (by omega) (by omega) (by omega) (by omega) (by intro hs; have := a35 hs; omega)

/-- The whole geometry buffer survives the report below the secondary arena. -/
theorem ReportWords.geometry (x : ℕ) (lo : frame+112 ≤ x) (hi : x<a.cube.header.header) : result x=initial x :=
  h.lower x hi (by omega) (by omega) (by omega) (by intro; omega)

/-- All native label chooser frame words remain available at the later report. -/
theorem ReportWords.labelLayout : LabelIndex.layout frame result = LabelIndex.layout frame initial := by
  dsimp only [LabelIndex.layout]
  congr 1 <;> exact h.frame_word _ (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)

/-- Endpoints decoded by the reported fragment generator are exactly the
earlier populated endpoints, including all zero-width cable slots. -/
theorem ReportWords.endpoints (e : LabelIndex.Endpoints (LabelIndex.layout frame initial) initial)
    {origin cableCount raw count : ℕ} (cables : initial (frame+6)=origin) (edges : initial (frame+7)=cableCount)
    (delivery : initial (frame+8)=raw) (entries : initial (frame+9)=count)
    (cableLow : frame+112 ≤ origin) (cableHigh : origin+3*cableCount ≤ a.cube.header.header)
    (rawLow : frame+112 ≤ raw) (rawHigh : raw+7*count ≤ a.cube.header.header) :
    LabelIndex.Endpoints (LabelIndex.layout frame result) result := by
  rw [h.labelLayout]
  constructor
  · intro i hi
    have src := (e.cables i hi).1
    have dst := (e.cables i hi).2
    change i < initial (frame+7) at hi
    rw [edges] at hi
    dsimp only [LabelIndex.cableAt,LabelIndex.layout] at src dst ⊢
    rw [cables] at src dst ⊢
    rw [h.geometry (origin+i*3) (by omega) (by omega),h.geometry (origin+i*3+1) (by omega) (by omega)]
    exact ⟨src,dst⟩
  · intro i hi
    have row := e.deliveries i hi
    change i < initial (frame+9) at hi
    rw [entries] at hi
    dsimp only [LabelIndex.deliveryAt,LabelIndex.layout] at row ⊢
    rw [delivery] at row ⊢
    rw [h.geometry (raw+i*7+4) (by omega) (by omega)]
    exact row

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportedFragmentInput
section
/-! # The actual fragment directory on a finite report matrix return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator ScheduleClock BorderVNP.Cube Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice

variable {W w s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (reported : Memory W) (a : Layout)
    (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local notation "head" => readings pub 0
local notation "rows" => (dir.directory pp lp)
local notation "firstFree" => (raw+7*dir.candidates)
local notation "origin" => (Allocation.dest firstFree profile gates words width)
local notation "tables" => (bases origin a.cube.cables a.cube.cells dir.entries)
local notation "ctl" => (controlsBase origin a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites))

set_option maxHeartbeats 500000 in
/-- The fragment input on a real report exit, using the original physical
geometry, the private placement, and the retained directory of the native
writer. In particular all thirty-seven controls still read their emitted
values, and the fragment width field addresses the genuine cable table. -/
theorem ReportWords.fragment_input {signed : Bool} {geom placed : Memory W} {written input : ℕ → ℕ} {teams gap : ℕ}
    {original : Fin dir.entries → N.Site} {live : Fin (dir.teams*dir.sites) → P}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings geom))
    (place : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings geom) dir.entries (readings placed))
    {readerIn readerGuess readerGates : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=Allocation.stop firstFree profile gates words width W)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)+
      ((a.cube.cells+(dir.entries+a.cube.cells))+(37+tail))) ≤ words)
    (base : head+112 ≤ raw) (rawAt : readings placed (head+8)=raw)
    (capacity : (rows).length+a.cube.header.d.choose 2 ≤ a.cube.maxRows)
    (controlWords : ∀ i : Fin 37, written (ctl+i.val)=a.controls i.val)
    (axis : Fin (a.cube.n+1)) :
    let initial := readings (Directory.ISA.publish placed head raw rows)
    Header head origin a.cube.cables a.cube.cells dir.entries initial →
    initial (head+92)=ctl → initial (head+72)=a.cube.hostDirectory →
    LabelIndex.Endpoints (LabelIndex.layout head initial) initial →
    NativeEntry a.cube head ctl axis teams input initial written →
    ReportWords a head initial written (readings reported) signed →
    ∃ fr : FragmentDirectoryInput pub reported,
      fr.bucket=a.fragments.bucket (fr.layout.stream (readings reported)).length ∧
      a.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=a.cube.cables ∧ fr.layout.count≤a.cube.maxRows ∧
      fr.control=ctl ∧ (∀ i : Fin 37, readings reported (ctl+i.val)=a.controls i.val) ∧
      FragmentRows.SparseGeometry a fr.layout (tables).ends ctl := by
  intro initial header control bank endpoints entry retained
  have rawBound := dir.directory_length_le pp lp
  have start : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have before : ctl+37 ≤ a.cube.header.header :=
    cube ▸ FragmentRows.controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have offsets : origin+5*a.cube.cables+a.cube.cells ≤ ctl ∧
      (tables).ends+2*a.cube.cables+a.cube.cells ≤ ctl := by
    dsimp only [controlsBase,bases]
    omega
  obtain ⟨startLimit,_,_,lastQuad⟩ := FragmentRows.arena_order a
  have limit := (FragmentRows.fragment_limit_le a W readerIn readerGuess readerGates).trans_lt high
  have countFits : (rows).length < 2^W := by omega
  have countAt : initial (head+9)=(rows).length := by
    change (Directory.ISA.publish placed head raw rows (head+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt countFits
  have originalAt : initial (head+8)=raw :=
    (congrArg Fin.val (CableTriples.published_outside placed head raw rows (head+8) (by omega) (.inl (by omega)))).trans rawAt
  have saved (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) (n90 : j≠90) (n35 : j≠35) :=
    retained.frame_word j hj n13 n46 n90 (fun _ => n35)
  have header' : Header head origin a.cube.cables a.cube.cells dir.entries (readings reported) :=
    ⟨(saved 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cables,
     (saved 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.edges,
     (saved 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.cells,
     (saved 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.privatePairs,
     (saved 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.livePairs,
     (saved 87 (by decide) (by decide) (by decide) (by decide) (by decide)).trans header.ends⟩
  have ctrl := (saved 92 (by decide) (by decide) (by decide) (by decide) (by decide)).trans control
  have host := (saved 72 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bank
  have rawPtr := (saved 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans originalAt
  have rowCount := (saved 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countAt
  have wordsKept (i : Fin 37) : readings reported (ctl+i.val)=a.controls i.val := by
    have hi := i.isLt
    exact (retained.geometry _ (by omega) (by omega)).trans
      ((entry.low _ (by omega)).symm.trans (controlWords i))
  have geomKept (z : ℕ) (lo : origin ≤ z) (hi : z<origin+5*a.cube.cables+a.cube.cells) :
      readings reported z=readings geom z :=
    (retained.geometry z (by omega) (by omega)).trans
      (published_geometry pp lp place base start z lo (by dsimp only [bases]; omega))
  have ep := retained.endpoints endpoints header.cables header.edges originalAt countAt
    (by omega) (by omega) base (by omega)
  obtain ⟨scheduled,_,assigned⟩ := entry.image
  let fr := FragmentDirectoryInput.ofPublication pub reported a N cell aux siteID edgeID portID F rep codes fits stride
    dir pp lp raw profile gates words width tail high cube complete header' ctrl wordsKept base rawPtr rowCount
    (by omega) host image geomKept axis assigned retained.banks ep
  have e : fr.layout.host.count=a.cube.cables := header'.edges
  have n : fr.layout.count≤a.cube.maxRows := rowCount.trans_le (by omega)
  have sup : fr.layout.supplied=(tables).ends+2*a.cube.cables := by
    change readings reported (head+87)+2*readings reported (head+7)=_
    rw [header'.ends,header'.edges]
  exact ⟨fr,rfl,header'.cells.symm,e,n,rfl,wordsKept,ctrl,before,host,sup,sup ▸ offsets.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellKey
section
/-! # Actual cell bank addresses under an injective public numbering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.CellAddresses
open private endRow from OAI.Fused.B0061x1
open private offset from OAI.Fused.W0005a
open private start_congr from OAI.Fused.W0086
open scoped Classical

variable {D s m np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (code : C ↪ ℕ) (c : C)
local notation3 "key" => fun v => code (cell v)

private def inside : N.InsideEdge key (code c) ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [code.injective.eq_iff]

private def boundary : Boundary N key (code c) ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg code h)⟩,
    e.property.imp (fun h => code.injective h) (fun h => code.injective h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (code.injective h)⟩,
    e.property.imp (congrArg code) (congrArg code)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N key (code c) ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell code c) (Equiv.subtypeEquivRight fun _ => code.injective.eq_iff)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key (code c)) :
    suppliedRow N key (code c) edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell code c t) := by
  rcases t with e | p
  · have ends : endRow N key (code c) edgeID e = endRow N cell c edgeID (boundary N cell code c e) := by
      simp only [endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,code.injective.eq_iff]
      by_cases h : cell (N.src e.val.val) = c <;> simp [h]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key (code c))) (j : Fintype (Supplied N cell c))
    (t : Supplied N key (code c)) :
    @CellSlabs.start _ i (suppliedRow N key (code c) edgeID portID) (suppliedWidth N key (code c)) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell code c t) :=
  @start_congr _ _ i j (supplied N cell code c) _ _ _ _ (supplied_number N cell code c edgeID portID)
    (fun z => by cases z <;> rfl) t

/-- Numeric private and supplied bank sizes are independent of the injective cell name. -/
theorem bankSizes : guessedSize N key (code c)=guessedSize N cell c ∧ siteSize N key (code c) size=siteSize N cell c size ∧
    suppliedSize N key (code c)=suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · unfold guessedSize
    convert! Fintype.sum_equiv (inside N cell code c) (fun e => N.width e.val) (fun e => N.width e.val)
      (fun _ => rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let eqv : {v : N.Site // key v=code c} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
    unfold siteSize
    convert! Fintype.sum_equiv eqv (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl)
      using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · unfold suppliedSize
    convert! Fintype.sum_equiv (supplied N cell code c) (suppliedWidth N key (code c)) (suppliedWidth N cell c)
      (fun z => by cases z <;> rfl) using 1
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- First address of the supplied bank after internal wires and site slabs. -/
theorem external : externalBase N key (code c) size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := bankSizes N cell code c state
  exact congrArg₂ Nat.add g s

/-- First address of a selected site slab after an injective renaming. -/
theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key (code c) siteID size ⟨v.val,congrArg code v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (code (cell v)) = (code c)} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => code.injective.eq_iff
  apply congrArg₂ Nat.add (bankSizes N cell code c state).1
  apply @start_congr _ _ _ _ eqv <;> intro _ <;> rfl

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @start_congr _ _ _ _ (inside N cell code c) <;> intro _ <;> rfl
  · have hn : code (cell (N.src e.val)) ≠ code (cell (N.dst e.val)) := fun H => h (code.injective H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell code c state)
    apply supplied_start N cell code c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key (code c) edgeID portID size ⟨v.val,congrArg code v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell code c state)
  apply supplied_start N cell code c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_key (v : N.Site) :
    Placement.ties N key (code (cell v)) siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell code (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell code (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell code (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellKeyDirectory
section
/-! # Identifying the real natural-numbered packet with an arbitrarily named field cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged.CellKey

open Crossing Packing Packing.Inherited Packing.Inherited.Placement CellSparse
open private padded_lt mem_padded prefix_sum from OAI.Fused.W0057
open scoped Classical

variable {D ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)

private abbrev Resident := {v : N.Site // cell v=c}
private def slot : Resident N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID

private theorem ordered :
    (orderedSites N cell c siteID).Pairwise (fun x y => siteID x.val < siteID y.val) := by
  let id := slot N cell c siteID
  let _ := LinearOrder.lift' id id.injective
  let fin : Fintype (Resident N cell c) := @Subtype.fintype _ (fun v => cell v=c)
    (fun _ => Classical.propDecidable _) N.finiteSite
  exact (Finset.sortedLT_sort (@Finset.univ _ fin)).pairwise

private theorem prefix_total (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val = ∑ u : Resident N cell c,
      if siteID u.val < siteID v.val then (state u.val).boxes.length else 0 := by
  let xs := orderedSites N cell c siteID
  rw [boxBase,dite_eq_left v.property,List.length_flatMap]
  have whole : xs.toFinset=Finset.univ := by ext u; simp [xs,orderedSites]
  exact prefix_sum (slot N cell c siteID) xs (Finset.sort_nodup _ _) whole (ordered N cell c siteID)
    (fun u => (state u.val).boxes.length) v (by simp [xs,orderedSites])

variable (code : C ↪ ℕ) (owner : Fin ns → ℕ) (aligned : ∀ v, owner (siteID v)=code (cell v))

include aligned in
/-- Filtering the padded public table returns the original sites in their actual sparse ID order. -/
theorem ordered_public : (orderedSites N cell c siteID).map Subtype.val = FinalCell.sites siteID owner (code c) := by
  let left := (orderedSites N cell c siteID).map Subtype.val
  have hleft : left.Nodup := (Finset.sort_nodup _ _).map Subtype.val_injective
  have perm : left.Perm (FinalCell.sites siteID owner (code c)) :=
    (List.perm_ext_iff_of_nodup hleft (FinalCell.sites_nodup siteID owner _)).2 (by
      intro v
      rw [mem_padded N (fun v => code (cell v)) (code c) siteID owner aligned v,code.injective.eq_iff]
      constructor
      · rintro h
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
        exact u.property
      · intro h
        exact List.mem_map.mpr ⟨⟨v,h⟩,by simp [orderedSites],rfl⟩)
  let _ := LinearOrder.lift' siteID siteID.injective
  have a : left.Pairwise (· ≤ ·) := List.pairwise_map.mpr ((ordered N cell c siteID).imp (fun h => le_of_lt h))
  have b : (FinalCell.sites siteID owner (code c)).Pairwise (· ≤ ·) := (padded_lt N (code c) siteID owner).imp (fun h => le_of_lt h)
  exact perm.eq_of_pairwise' a b

include aligned in
/-- The true sparse box ordinal computed in the numeric cell equals the original site's box prefix. -/
theorem first_box (state : N.Site → Site) (v : Resident N cell c) :
    boxBase N cell c siteID state v.val=FinalCell.firstBox siteID owner state v.val := by
  let key := fun u => code (cell u)
  let ev : Resident N cell c ≃ Resident N key (code c) :=
    Equiv.subtypeEquivRight (fun _ => code.injective.eq_iff.symm)
  let vn := ev v
  have h := boxBase_public N key (code c) siteID owner aligned state vn
  have both := (prefix_total N key (code c) siteID state vn).symm.trans h
  refine (prefix_total N cell c siteID state v).trans (Eq.trans ?_ both)
  let term (u : N.Site) := if siteID u < siteID v.val then (state u).boxes.length else 0
  convert! Fintype.sum_equiv ev (fun u => term u.val) (fun u => term u.val) (fun _ => rfl) using 1
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

include aligned in
/-- The complete physically numbered field directory equals the merged mathematical packet
at the original named cell. This includes rebased interval records, private box IDs and every report address. -/
theorem packet_directory [Fintype P] {M np : ℕ} (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
    (state : N.Site → Site) (reports : List (List ℕ)) :
    Placement.packet N cell c siteID edgeID portID state reports =
      FinalCell.directory owner N (fun v => code (cell v)) siteID edgeID portID state (code c) reports := by
  let xs := orderedSites N cell c siteID
  have order := ordered_public N cell c siteID code owner aligned
  unfold Placement.packet FinalCell.directory mergedSiteDirectory Directory.mergeSites
  rw [←order,List.flatMap_map,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro v _
  have box := first_box N cell c siteID code owner aligned state v
  rcases v with ⟨v,hv⟩
  subst c
  unfold siteRows FinalCell.binding
  rw [box,binding_key N cell code siteID edgeID portID state v]
  have slab := site N cell code (cell v) siteID state ⟨v,rfl⟩
  exact congrArg (fun a => (state v).placedRows a (FinalCell.firstBox siteID owner state v) ++
    Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩) slab.symm

end FiniteEvaluator.Merged.CellKey

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedEmitted
section
/-! # The genuine geometry-emitted field validator in the numeric owned-cell table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open FiniteEvaluator FiniteEvaluator.Merged RoutingISA
open scoped Classical

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n)
    (portID : P ↪ Fin p) (state : N.Site → Site)
local notation3 "code" => number.toEmbedding.trans Fin.valEmbedding
local notation3 "key" => fun v => (number (cell v)).val
local notation3 "s₀" c => Merged.site N cell c siteID edgeID portID state

/-- The true sparse geometry compiler writes the merged validator of the
original field cell, even when that cell is named by an arbitrary semantic
type. Its literal box roster, immutable history records, rebased bindings
and bit-major report addresses are read in native row order. -/
theorem emitted_validator {F : Type*} [Fintype F] (c : A) (digits H : ℕ)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ)
    (input : Fin (s₀ c).incoming → Bool) (claim : Fin (Fintype.card F) → Fin digits → Bool)
    (named : ∀ v, cells (siteID v)=number (cell v))
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N key siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N key (key v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (privateWidth : (G₀).privateWires (number c).castSucc=(s₀ c).work)
    (report : (G₀).reports (number c).castSucc=Reports.fields (s₀ c).size (Fintype.card F) digits) :
    TypedBatch.cellInput ((G₀).placed (number c).castSucc H slot fs pub desc ext scratch burst
      (List.ofFn input++FiniteScalarRounds.stream F claim))=Merged.validator (s₀ c) digits input claim := by
  have body := placed_directory S L boxes sh lh priv rep args x y cells off box N key siteID edgeID portID state
    (number c) H slot fs pub desc ext scratch burst (List.ofFn input++FiniteScalarRounds.stream F claim)
    historical final table bitBase boxBase
  rw [report] at body
  have source := body.trans (CellKey.packet_directory N cell c siteID code (fun j => (cells j).val)
    (fun v => congrArg Fin.val (named v)) edgeID portID state _).symm
  rw [← Merged.report_directory] at source
  unfold TypedBatch.cellInput Merged.validator
  rw [source]
  exact congrArg (fun k => (⟨_,k,List.ofFn input++FiniteScalarRounds.stream F claim⟩ : CompactMachine.CellInput)) privateWidth

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportPrivateSlotBound
section
/-! # The actual allocated interval of every original signed report descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses Directory Directory.PrivateBank RoutingISA
open private prefix_le from OAI.Fused.B0357
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)

/-- An actual original description occupies a subinterval of its receiving
cell's private descriptor store, after both the supplied inputs and report gap. -/
theorem private_description_interval (j : Fin dir.entries) :
    let c := cell (old j)
    let offset := (destination N cell edge port dir old live gap (.inl j)).2
    suppliedSize N cell c+gap ≤ offset ∧ offset+dir.description ≤ suppliedSize N cell c+gap+dir.entries*dir.description := by
  intro c offset
  let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin C → Fin C)
  let sizes := Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)
  let key := reserveID (C:=C) (suppliedID N cell edge port)
  let byRow (i : ℕ) := if h : i<dir.entries then (cell (old ⟨i,h⟩)).val else 0
  have decode (i : Fin dir.entries) : byRow i.val=(cell (old i)).val := dite_eq_left i.isLt
  have eq : offset=DataSlabs.size sc sizes c+PrivatePlacement.prefixCounts byRow dir.description j.val c.val :=
    base_private sc (cell ∘ old) key sizes dir.description byRow decode j
  have volume : DataSlabs.size sc sizes c=suppliedSize N cell c+gap := by
    rw [show DataSlabs.size sc sizes c=_ from reservedSize (fun x : SuppliedWord N cell => x.1) (supplyWidth N cell) gap c,
      dataSlabs_size]
  have prefixBound := prefix_le byRow dir.description j.val c.val
  have endBound := Nat.mul_le_mul_right dir.description (show j.val+1≤dir.entries from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at endBound
  omega

end Packing.RoutingOutputs.NativeDemands

namespace DiagonalTallyCellReports.ReportDirectory

open Crossing Packing Packing.CellAddresses Packing.BundleDirectory RoutingISA
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

/-- All compact rows of an actual routed source have disjoint report and
descriptor regions once the report tail and per-cell volume fit the native
arena. The private header address is the one from the typed native demand. -/
theorem source_description_intervals {D C ns np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ns) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap start stride : ℕ) (l : ReportLayout) (src : Fin dir.entries → ReportBundle)
    (state : N.Site → Packing.Inherited.Site) (team : ℕ) (who size : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (slots : ∀ j, (src j).header.siteSlot=start+(cell (old j)).val*stride+
      (destination N cell edge port dir old live gap (.inl j)).2)
    (strideBound : ∀ c : Fin C, suppliedSize N cell c+gap+dir.entries*dir.description ≤ stride) :
    let key := fun v => (cell v).val
    let rows := sourceCells l (cell ∘ old) src team who (fun c => start+c*stride) (fun n => suppliedSize N key n) size digits
    (∀ c∈rows,c.tailWidth≤gap) → SiteIntervals rows dir.description stride := by
  intro key rows tail c hc b hb
  have mem := hc
  change c ∈ ((List.range C).filter _).map _ at mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  change b ∈ (sourceRows (cell ∘ old) i).map src at hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have eq : (cell (old j)).val=i := mem_sourceRows.mp hj
  let home := cell (old j)
  have keyWidth : suppliedSize N key i=suppliedSize N cell home := by
    rw [←eq]
    exact (FiniteEvaluator.Merged.CellKey.bankSizes N cell Fin.valEmbedding home state).2.2
  have within := private_description_interval N cell edge port dir old live gap j
  have reportGap := tail _ hc
  have storage := strideBound home
  change start+i*stride+suppliedSize N key i+_≤(src j).header.siteSlot ∧
    (src j).header.siteSlot+dir.description ≤ start+i*stride+stride
  rw [slots,eq,keyWidth]
  dsimp only [home] at storage ⊢
  omega

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalFragmentPlacements
section
/-! # Canonical private and live entries at a returned fragment bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing RoutingISA Directory CellAddresses CellAddressCircuit CellAddressPhysical
open Diagonal.ExternalSew

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
local notation3 (prettyPrint := false) "priv" => privatePair N cell edge port dir old live gap

/-- Once the report's supplied column has been read, every canonical original cell box
starts past it. The stronger displacement includes every bit of its reserved report gap. -/
theorem private_after_returned_supply (out : ℕ → ℕ) (base : ℕ)
    (counts : ∀ c : Fin C, out (base+c.val)=suppliedSize N cell c) (j : Fin dir.entries) :
    out (base+(priv j.val).1)+gap ≤ (priv j.val).2 := by
  have hk := keyPair N cell edge port dir old live gap (.inl j)
  have owner : (priv j.val).1=(cell (old j)).val := congrArg Prod.fst hk
  have slot : (priv j.val).2=(destination N cell edge port dir old live gap (.inl j)).2 := congrArg Prod.snd hk
  rw [owner,counts,slot]
  exact (private_description_interval N cell edge port dir old live gap j).1

end Packing.RoutingOutputs.NativeDemands

namespace Diagonal.ExternalSew

open Crossing Packing Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open private reserve_val from OAI.Fused.B0251x0

variable {D C ne np R V g r w link J desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edge : N.Edge ↪ Fin ne) (port : FreeBlock R V ↪ Fin np) (old : Fin J ↪ N.Site) (gap : ℕ)
local notation3 (prettyPrint := false) "dir" => freeDirectory R r w link V g J desc
local notation3 (prettyPrint := false) "live" => Function.Embedding.refl (FreeBlock R V)

/-- The canonical signed directory locates every free block by its supplied-port slab
even if its cell has emitted no positive private description. -/
theorem live_pair_slots :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  intro a
  refine (NativeDemands.keyPair N cell edge port dir old live gap (.inr a)).trans ?_
  apply Prod.ext
  · rfl
  change DataSlabs.base
    (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) id) (cell ∘ old))
    (numbered (reserveID (C:=C) (suppliedID N cell edge port)))
    (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc))
    (.inl (.inl (suppliedPort N cell a)))=_
  rw [base_supplied,reserve_val,base_supplied]
  exact dataSlabs_base N cell edge port _ (.inr ⟨a,rfl⟩)

/-- The signed live directory uses the actual supplied row and offset of every
free block, as measured by the original returned geometry. -/
theorem canonical_live_placement {ns levels k b rw : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ)
    (site : N.Site ↪ Fin ns) (F : Fields ns ne np C levels k b σ) (x : σ → Bool)
    (net : Represents N cell aux site edge port F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (frame origin : ℕ) (before after : ℕ → ℕ)
    (img : Image F (site ∘ old) (port ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout frame origin ne C J desc gap).Image before J after)
    (room : (privateLayout frame origin ne C J desc gap).Fits rw before) :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  have keys := NativeDemands.returned_key_placements N cell edge port dir old live gap (fun _ => rfl)
    aux site F x net ids wireFit frame origin before after img run room
  have actual := live_placement_of_image N cell edge port aux site F net ids wireFit old frame origin desc gap before after img run
  exact fun a => (keys (.inr a)).trans (actual a)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparsePatchedCells
section
/-! # Field-cell preparation on the actual patched and compressed RAM

The original chunk headers and private sections are read before the
supplemental splice. The sparse writer then replaces the exterior operands.
The same returned memory gives the owner, scalar report lengths, packet
descriptors and compressed bits required by the two finite private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA Evaluator CellPacket CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} (X : Inputs pub m)

/-- Frame, count and scalar tail fields at the actual RAM after the supplemental patch. -/
structure PatchedFields (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (mem : Memory w) : Prop where
  frame : l.Fields (readings mem)
  width : readings mem (l.frame+30)=w
  count : readings mem (l.frame+90)=l.before raw l.cells
  owners : ∀ c < l.cells, readings mem (l.call c)=l.owner raw c
  tails : ∀ c < l.cells, readings mem (l.tails+c)=raw (l.tails+c)

/-- Transport the genuine task publication through the supplemental stores.
The rank and owner words come from the native builder on the exact stable
bucket image. The tail words remain the actual per-global-cell report sizes. -/
theorem Inputs.patched_fields {Site : Type} (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (merge : X.merge=fun i => (src i).cell)
    (width : X.bucketImage (X.tasks.frame+30)=w)
    (control : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k))
    (apart : Reports.MetaOutside X.tasks X.count src) : PatchedFields X.tasks X.bucketImage X.patched := by
  let l := X.tasks
  have built := X.built_words ready mac s
  have keep (a : ℕ) (h : ∀ i < X.count, (src i).cell.Outside a) :
      readings X.patched a=l.published X.bucketImage a := by
    have original := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count)
      a (fun i _ hi => merge ▸ h i hi))
    exact original.trans (congrFun built a)
  have frame (k : ℕ) (hk : k < 112) (ne : k≠90) :
      readings X.patched (l.frame+k)=X.bucketImage (l.frame+k) :=
    (keep _ (fun i hi => (apart i hi).1 k hk)).trans (l.published_field X.bucketImage ready.taskRoom ne hk)
  have header (k : ℕ) (hk : k < 8) : readings X.patched (l.control+k)=X.bucketImage (l.control+k) :=
    (keep _ (fun i hi => (apart i hi).2.1 k hk)).trans (Batch.task_published_outside l X.bucketImage _ (control k hk))
  have live : l.Fields (readings X.patched) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := ready.taskFields.outer
    obtain ⟨i,j,k,p,q,r,t,v⟩ := ready.taskFields.header
    exact ⟨⟨(frame 0 (by decide) (by decide)).trans a,(frame 7 (by decide) (by decide)).trans b,
      (frame 14 (by decide) (by decide)).trans c,(frame 15 (by decide) (by decide)).trans d,
      (frame 72 (by decide) (by decide)).trans e,(frame 87 (by decide) (by decide)).trans f,
      (frame 89 (by decide) (by decide)).trans g,(frame 92 (by decide) (by decide)).trans h⟩,
      ⟨(header 0 (by decide)).trans i,(header 1 (by decide)).trans j,(header 2 (by decide)).trans k,
       (header 3 (by decide)).trans p,(header 4 (by decide)).trans q,(header 5 (by decide)).trans r,
       (header 6 (by decide)).trans t,(header 7 (by decide)).trans v⟩⟩
  refine ⟨live,(frame 30 (by decide) (by decide)).trans width,?_,?_,?_⟩
  · exact (keep _ (fun i hi => (apart i hi).1 90 (by decide))).trans (Function.update_self ..)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).2)).trans (l.published_owner X.bucketImage ready.taskRoom hc)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).1)).trans
      (Batch.task_published_outside l X.bucketImage _ (ready.taskRoom.input c hc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Genuine patched task headers, original descriptors and private chunk
sources suffice for both finite calls at the computed compressed memory. -/
theorem Inputs.cells_prepared {Site : Type} {F : Type*} [Fintype F] {n : ℕ}
    (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (merge : X.merge=fun i => (src i).cell) (width : X.bucketImage (X.tasks.frame+30)=w)
    (controlClear : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k)) (splice : Reports.MetaOutside X.tasks X.count src)
    (count : X.count=X.tasks.before X.bucketImage X.tasks.cells) (total : X.exterior.count=X.count)
    (table : X.exterior.tasks=X.tasks.tasks)
    (original : ∀ i < X.count, ScheduleClock.MergeFields (src i) X.tasks.tasks X.controls i X.built)
    (ranges : ScheduleClock.MergeRanges src X.count X.tasks.tasks X.controls)
    (safe : SparseExterior.Protected X.exterior X.owned (fun i => (src i).typed))
    (apart : Reports.SparseMetaOutside X.tasks X.exterior X.owned)
    (arenas : X.tasks.Arenas X.bucketImage w (fun i => (X.owned i).typed X.exterior (src i).typed))
    (control : X.tasks.SourceRange X.tasks.control 8) (tails : X.tasks.SourceRange X.tasks.tails X.tasks.cells)
    (call : ∀ i < X.count, (src i).callRow=X.tasks.call (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (zero : ∀ i < X.count, (src i).extra=[])
    (field : ∀ i < X.count, (X.owned i).field=fields (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (data : ∀ i < X.count, (X.owned i).field.tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < X.count, X.bucketImage (X.tasks.tails+TypedTaskBuilder.globalCell X.tasks X.bucketImage i)=
      (FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < X.count, 2*digits i*Fintype.card F < CompactMachine.nativeClock n)
    (cap : ∀ i < X.count, (((X.owned i).typed X.exterior (src i).typed).cell.burst w).length≤TeamScales.width n (1/2))
    (legal : ∀ i < X.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (X.owned i).field ≤ n^25) :
    let cells := Reports.sparseInputs X.tasks X.bucketImage (fun i => (X.owned i).supplemental X.exterior (src i)) fields digits claims
    Cells.Prepared cells pub X.imageMemory n (.sparse fields) ∧
      ∀ c < X.tasks.cells, readings X.imageMemory (X.tasks.call c)=X.tasks.owner X.bucketImage c := by
  intro cells
  let ret := (return_unique X ready mac s).exists.choose
  have final := (return_facts X ready ret).2.2
  have wordEq := X.eq_imageMemory ret.val.2.2 final
  have post : readings X.imageMemory=X.image := wordEq ▸ final
  have scalars := X.patched_fields ready mac s src merge width controlClear splice
  have source (i : ℕ) (hi : i < X.exterior.count) :
      (src i).typed.Stored X.patched X.exterior.tasks i ∧
      WordsAt (readings X.patched) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks) ∧
      ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings X.patched) := by
    rw [Inputs.patched,merge,table]
    exact ranges.sources X.built original i (total ▸ hi)
  have readyCells := Reports.sparsePrepared pub X.patched X.imageMemory X.tasks X.bucketImage src X.exterior
    X.owned fields digits claims ready.taskFrame scalars.frame scalars.width scalars.count (total.trans count) table post
    safe apart ready.taskRoom arenas control tails (fun i hi => (source i hi).1)
    (fun i hi => (source i hi).2.1) (fun i hi => (source i hi).2.2) scalars.owners
    (total ▸ call) (total ▸ zero) (total ▸ field) (fun i hi => field i (total ▸ hi) ▸ data i (total ▸ hi))
    (fun i hi => (scalars.tails _ (TypedTaskBuilder.global_spec X.tasks X.bucketImage (count ▸ total ▸ hi)).1).trans (tail i (total ▸ hi)))
    (total ▸ scalar) (total ▸ cap) (total ▸ legal)
  refine ⟨readyCells,?_⟩
  intro c hc
  have actual := SparseExterior.written_preserve X.exterior X.owned (readings X.patched) (i:=0)
    (Nat.zero_le X.exterior.count) (X.tasks.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
  exact (congrFun post _).trans (actual.trans (scalars.owners c hc))

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseCellWindows
section
/-! # Compressed field-cell operands in the actual signed task windows

The public owner and scratch starts are read from the seven-word task table.
The fixed-stride compressed region lies strictly below that table. The
frame, scalar tail words and global call owner survive all sparse updates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator DiagonalTallyAllocation FiniteEvaluator SparseExterior CellPacket.Supplement
open private output_windows from OAI.Fused.W0033

variable (a : Layout) (team frame offsets ctl count w : ℕ) (raw : ℕ → ℕ)
variable (os : ℕ → SparseExterior.Owned)
local notation "l" => a.tasks team frame offsets ctl
local notation "sl" => batchLayout a frame ctl count

/-- Every scalar and call field needed after exterior encoding is outside
all sparse writes. Both the allocation header and the per-cell scalar tails
are true retained input ranges of the private dispatcher. -/
theorem Layout.field_windows (place : a.SparsePlacement frame ctl)
    (global : ∀ i < count, (os i).global<a.fragments.cells) (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride) :
    Reports.SparseMetaOutside l sl os ∧ (l).SourceRange ctl 8 ∧ (l).SourceRange (l).tails (l).cells ∧
      ∀ k < 8, ¬(l).outputAt (ctl+k) := by
  have ord := a.sparse_order place.cells
  have early := place.beforeControl
  have base := place.beforeBank
  have frag : a.fragments.start≤a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have below : ctl+8≤a.fragments.external := by omega
  have extent : a.before.tailWidths+a.cube.cells≤a.before.limit := by
    rw [a.before.footprint]
    change a.before.start+a.cube.cells≤a.before.start+16*a.p.report.cells+_+_
    have h := place.cells
    omega
  have old : a.fragments.limit≤a.before.tailWidths := le_rfl
  have limit : a.fragments.external≤a.fragments.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have calls : a.before.limit≤(l).scratch := by
    change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells
    omega
  have tailLo : a.fragments.limit≤a.before.limit := old.trans ((Nat.le_add_right ..).trans extent)
  refine ⟨?_,⟨(below.trans limit).trans (tailLo.trans calls),.inl ((below.trans limit).trans tailLo)⟩,
    ⟨extent.trans calls,.inl extent⟩,?_⟩
  · intro i hi
    have safe {addr : ℕ} (h : inputRegion a count addr) := inputRegion_outside a frame ctl count os global width hi h
    refine ⟨fun k hk => safe (.inl (by change frame+k<a.fragments.external; omega)),
      fun k hk => safe (.inl (by change ctl+k<a.fragments.external; omega)),?_⟩
    intro c hc
    change c<a.cube.cells at hc
    refine ⟨safe (.inr (.inl ⟨?_,?_⟩)),safe (.inr (.inl ⟨?_,?_⟩))⟩
    · change a.fragments.limit≤a.before.tailWidths+c; omega
    · change a.before.tailWidths+c<a.before.limit+3*a.cube.cells; omega
    · change a.fragments.limit≤a.before.limit+3*c; omega
    · change a.before.limit+3*c<a.before.limit+3*a.cube.cells; omega
  · intro k hk
    change ¬((a.before.limit+3*a.cube.cells ≤ ctl+k ∧ _) ∨
      (∃ c < a.cube.cells, ctl+k=a.before.limit+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|h) <;> omega

/-- The observed seven task words determine the allocator's scratch, burst
and dispatch row for the genuine compact rank. -/
private theorem task_starts (t : TypedTaskBuilder.Layout) (mem : ℕ → ℕ) (built : Memory w)
    (room : t.Room mem w) (published : readings built=t.published mem) (i : ℕ) (hi : i<t.before mem t.cells)
    (row : TypedBatch.Task) (stored : row.Stored built t.tasks i) :
    let c := TypedTaskBuilder.globalCell t mem i
    row.callRow=t.call c ∧ row.cell.scratchBase=t.scratch+t.scratchStride*c ∧
      row.cell.burstBase=t.bursts+t.burstStride*c := by
  intro c
  obtain ⟨hc,own,rank⟩ := TypedTaskBuilder.global_spec t mem hi
  change t.before mem c=i at rank
  have get (k : Fin 7) : readings built (t.tasks+7*i+k.val)=(t.row mem c)[k.val]'(by simpa only [TypedTaskBuilder.Layout.row,List.length_cons,List.length_nil] using k.isLt) := by
    have selected := t.image_word mem room hc le_rfl own k
    have fresh := room.outputs.2
    rw [rank] at selected
    rw [published,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : t.tasks+7*i+k.val≠t.frame+90)]
    exact selected
  obtain ⟨_,_,_,_,scratch,burst,call⟩ := stored
  exact ⟨call.symm.trans (get 6),scratch.symm.trans (get 4),burst.symm.trans (get 5)⟩

/-- All allocation fields for the sparse finite private cell call follow from
the real seven-word headers, their source-window endpoints and compressed
payload sizes. The global cells are recovered by compact rank. -/
theorem Layout.compressed_arenas {Site : Type} (src : ℕ → Batch.Owned Site) (built : Memory w)
    (room : (l).Room raw w) (published : readings built=(l).published raw)
    (card : count=(l).before raw (l).cells) (stored : ∀ i < count, (src i).typed.Stored built (l).tasks i)
    (global : ∀ i < count, (os i).global<a.fragments.cells)
    (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride)
    (descriptors : ∀ i < count, (src i).typed.cell.descriptorBase+3*(src i).typed.cell.chunks.length≤a.before.limit)
    (chunks : ∀ i < count, ∀ c ∈ (src i).typed.cell.chunks, c.endSource≤a.before.limit)
    (sizes : ∀ i < count, ((os i).typed sl (src i).typed).cell.payload.length≤a.p.scratchStride ∧
      (((os i).typed sl (src i).typed).cell.burst w).length≤a.p.burstStride) :
    (l).Arenas raw w (fun i => (os i).typed sl (src i).typed) ∧
      ∀ i < count, (src i).callRow=(l).call (TypedTaskBuilder.globalCell l raw i) := by
  have starts (i : ℕ) (hi : i<count) := task_starts w l raw built room published i (card ▸ hi) (src i).typed (stored i hi)
  have below : a.fragments.counts≤a.before.limit := by
    rw [a.before.footprint]
    have before : a.before.start=a.fragments.limit := rfl
    have after : a.fragments.counts≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit]; omega
    omega
  have source (base size : ℕ) (small : base+size≤a.before.limit) : (l).SourceRange base size :=
    ⟨small.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl small⟩
  constructor
  · constructor
    · change a.before.limit+3*a.cube.cells≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega
    · exact le_rfl
    · exact le_rfl
    · exact fun i hi => starts i (card ▸ hi)
    · exact fun i hi => source _ _ (descriptors i (card ▸ hi))
    · intro i hi
      exact source _ _ ((output_windows a frame ctl count os global width i (card ▸ hi)).2.1.trans below)
    · intro i hi c hc
      have e := chunks i (card ▸ hi) c hc
      exact ⟨e.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl e⟩
    · exact fun i hi => sizes i (card ▸ hi)
  · exact fun i hi => (starts i hi).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseCellSections
section
/-! # Original finite cell sections in the signed sparse arena

The genuine geometric prefix, private box chunks, patched geometry suffix
and merged count occupy their published ranges. Their endpoints protect
the metadata and supply the input bounds of the sparse finite dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator CellSparse CellSparse.Packet CellPacket CellPacket.Supplement
open DiagonalTallyAllocation FiniteEvaluator SparseExterior TypedTaskBuilder

variable {Site : Type} (a : Layout)

/-- Bounds on the actual original chunk stream and patched geometric suffix.
These are read from their published locations in the signed sparse arena. -/
structure Layout.CellSections (o : Batch.Owned Site) : Prop where
  prefixEnd : o.placed.descriptorBase+(descriptors (prefixChunks o.placed)).length=o.layout.tail
  descriptors : o.layout.tail+12≤a.fragments.external
  inputs : ∀ c ∈ prefixChunks o.placed, c.endSource≤a.fragments.external
  geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length≤a.fragments.external
  merged : a.fragments.limit≤o.layout.merged ∧ o.layout.merged+1≤a.before.limit
  supplement : a.fragments.limit≤o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length≤a.before.limit

/-- All patched descriptor, original-box, geometry and count sources end below
the typed task windows, including empty records. -/
theorem Layout.CellSections.ranges {o : Batch.Owned Site} (sections : a.CellSections o) :
    o.typed.cell.descriptorBase+3*o.typed.cell.chunks.length≤a.before.limit ∧
      ∀ c ∈ o.typed.cell.chunks, c.endSource≤a.before.limit := by
  have low : a.fragments.external≤a.before.limit := by
    rw [a.before.footprint]
    have start : a.before.start=a.fragments.limit := rfl
    have room : a.fragments.external≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
    omega
  have prefixEnd := sections.prefixEnd
  rw [descriptors_length] at prefixEnd
  constructor
  · change o.placed.descriptorBase+3*(prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra).length≤_
    rw [List.length_append,show (tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add,←Nat.add_assoc,prefixEnd]
    exact sections.descriptors.trans low
  · intro c hc
    change c ∈ prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra at hc
    rcases List.mem_append.mp hc with before|after
    · exact (sections.inputs c before).trans low
    · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at after
      have geom := sections.geometry.trans low
      have merged := sections.merged.2
      have supplement := sections.supplement.2
      rcases after with rfl|rfl|rfl|rfl <;> simp only [Chunk.endSource,List.length_cons,List.length_nil] <;> omega

variable {w : ℕ} (team frame offsets ctl live ports : ℕ) (raw : ℕ → ℕ)
variable (placed : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => Batch.produced R raw placed geometry extra
local notation "taskCount" => TypedTaskBuilder.Layout.before (CellControlRows.Layout.toLayout R) raw (TypedTaskBuilder.Layout.cells (CellControlRows.Layout.toLayout R))

/-- All primary words, eight task controls, per-cell report tails and global
call owners are disjoint from the real merged counts and twelve patched
descriptor words of every owned cell. -/
theorem Layout.produced_meta (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((placed c).parts.length+3)) : Reports.MetaOutside (R).toLayout taskCount src := by
  have order := a.sparse_order place.cells
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have bank : a.cube.cellBank≤a.before.merged := order.1.trans (order.2.1.trans (frag.trans order.2.2.1))
  have tails : a.before.tailWidths+a.cube.cells≤a.before.merged := by
    have cells := place.cells
    dsimp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]
    change a.before.tailWidths+a.cube.cells≤a.before.tailWidths+a.p.report.cells+_+_
    omega
  have low : a.cube.cellBank≤a.before.tailWidths := order.1.trans (order.2.1.trans frag)
  have limit : a.before.merged+a.cube.cells≤a.before.limit :=
    order.2.2.2.1.trans ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  intro i hi
  obtain ⟨merged,_,endAt,beginAt⟩ := produced_addresses R raw placed geometry extra room hi span
  have gc : globalCell (R).toLayout raw i<a.cube.cells := (global_spec (R).toLayout raw hi).1
  change (src i).layout.merged=a.before.merged+globalCell (R).toLayout raw i at merged
  change (src i).layout.tail+12<a.p.sorted+a.p.padded at endAt
  change a.p.sorted≤(src i).layout.tail at beginAt
  have before := place.beforeBank
  have primary := place.primary
  have ctlStart := place.beforeControl
  have sorted := place.sortedBank
  have away (z : ℕ) (sort : z<a.p.sorted ∨ a.p.sorted+a.p.padded≤z)
      (mrg : z<a.before.merged ∨ a.before.merged+a.cube.cells≤z) : (src i).cell.Outside z := by
    change z≠(src i).layout.merged ∧ (z<(src i).layout.tail ∨ (src i).layout.tail+12≤z)
    omega
  refine ⟨fun j hj => away (frame+j) (.inl (by omega)) (.inl (by omega)),?_,?_⟩
  · intro j hj
    have sep := place.controller
    exact away (ctl+j) (by omega) (.inl (by omega))
  · intro c hc
    change c<a.cube.cells at hc
    exact ⟨away (a.before.tailWidths+c) (.inr (by omega)) (.inl (by omega)),
      away (a.before.limit+3*c) (.inr (by omega)) (.inr (by omega))⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProducedSections
section
/-! # Source intervals of the actual signed sparse tasks

The public packet supplies the geometry beneath the sorted marker bank. Each
opaque chunk instead uses its receiving site's bounded slot. After the two
sources are concatenated, only the per-cell supplement and its merged count
address the later report allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder
open private chunk_intervals from OAI.Fused.W0036

variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => Batch.produced R raw p geom extra
local notation "num" => (R).before raw (R).cells

/-- In native owner order every row of the genuine descriptor prefix and all
supplemental/merged operands lie in the sparse writer's protected source regions.
Only opaque slots that occur in a particular cell's packet require a bound. -/
theorem Layout.produced_signed_sections (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1 =
      3*((p c).parts.length+3))
    (publicEnd : ∀ c < (R).cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (p c).boxes →
      (p c).slot j+(p c).headerWidth+(boxBody ((p c).factors j)).length ≤ a.fragments.external)
    (supp : ∀ c < (R).cells, ((extra c).flatMap record).length ≤ (R).stride)
    (ends : ∀ i < num, (src i).placed.descriptorBase+(descriptors (prefixChunks (src i).placed)).length=(src i).layout.tail)
    {i : ℕ} (hi : i < num) : a.CellSections (src i) := by
  let c := globalCell (R).toLayout raw i
  have hc : c < (R).cells := (global_spec (R).toLayout raw hi).1
  have order := a.sparse_order place.cells
  have stop : a.fragments.start ≤ a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]
    omega
  have sorted : (R).sorted+(R).padded ≤ a.fragments.external :=
    place.sortedBank.trans (order.1.trans (order.2.1.trans stop))
  have positions := produced_addresses R raw p geom extra room hi span
  have whole : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have atEnd := publicEnd c hc
  rw [whole,List.flatMap_append,List.flatMap_singleton] at atEnd
  simp only [Part.publicBuffer,List.length_append] at atEnd
  have old := chunk_intervals (p c).slot (p c).headerWidth (p c).factors (prefixParts (p c)) (p c).publicBase
    (R).sorted 0 a.fragments.external (by omega) (by
      intro j member
      have inside : Sum.inr j ∈ (p c).boxes := by
        obtain h | h := List.mem_cons.mp member
        · contradiction
        · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
          cases b with
          | inl fs => contradiction
          | inr k => cases eq; exact hb
      exact ⟨Nat.zero_le _,slots c hc j inside⟩)
  have lower : a.fragments.limit ≤ a.before.supplement := Nat.le_add_right ..
  have total := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt (hc.trans_le place.cells))
  rw [Nat.succ_mul] at total
  change c*a.before.bound.supplementStride+a.before.bound.supplementStride ≤ a.before.bound.cells*a.before.bound.supplementStride at total
  have tail : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride ≤ a.before.limit := by
    change a.before.counters ≤ a.before.limit
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have upper := supp c hc
  change ((extra c).flatMap record).length ≤ a.before.bound.supplementStride at upper
  refine ⟨ends i hi,positions.2.2.1.le.trans sorted,?_,?_,?_,?_⟩
  · intro chunk member
    rcases old chunk member with lo | ⟨_,h⟩
    · exact lo.trans ((Nat.le_add_right ..).trans sorted)
    · exact h
  · change geom c+1+((p c).rows.flatMap record).length+(fieldList vector (p c).reports).length ≤ a.fragments.external
    rw [geometry c hc]
    simp only [fieldList,List.length_cons] at atEnd ⊢
    omega
  · change a.fragments.limit ≤ a.before.merged+c ∧ a.before.merged+c+1 ≤ a.before.limit
    have bound : c+1 ≤ a.cube.cells := hc
    have merged := order.2.2.1
    have later := order.2.2.2.1
    have last := order.2.2.2.2.1
    omega
  · change a.fragments.limit ≤ a.before.supplement+a.before.bound.supplementStride*c ∧
      a.before.supplement+a.before.bound.supplementStride*c+((extra c).flatMap record).length ≤ a.before.limit
    rw [Nat.mul_comm a.before.bound.supplementStride c]
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
