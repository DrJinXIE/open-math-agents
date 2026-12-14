-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0108
import OAI.Fused.W0104b
import OAI.Fused.W0079
import OAI.Fused.B0360
import Mathlib.Data.List.NodupEquivFin
import OAI.Fused.W0102
import OAI.Fused.W0098
import OAI.Fused.B0378x0
import OAI.Fused.W0086
import OAI.Fused.W0040
import OAI.Fused.W0089b
import OAI.Fused.W0034b
import OAI.Fused.W0052a
import OAI.Fused.W0071
import OAI.Fused.W0100
import OAI.Computability.BorderVNP.PackedTerminalRoutingCapacity
import OAI.Computability.BorderVNP.PackedSelectedEpochOffset
import OAI.Fused.B0076x4

-- SOURCE OAI.Computability.BorderVNP.PackedEncodedCellIncidence
section
/-! # The true finite owner's incoming wire and port bits at the native cell numeral -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellSparse
open scoped Classical
open private wire port from OAI.Fused.W0086

variable {D m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C) (state : N.Site → Site)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np)
local notation3 "key" => fun v => (cell v).val
local notation3 "size" => fun v => (state v).size
local notation3 "widths" => FinalReports.bank_sizes N cell state c

/-- Encoding the cell by its physical numeral preserves every incident cable
and argument port of its canonical incoming vector, including loops. -/
theorem canonical_nat (v : {v : N.Site // cell v=c}) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    Placement.canonical N key c.val edgeID portID ⟨v.val,congrArg Fin.val v.property⟩
      (g ∘ Fin.cast widths.1) (x ∘ Fin.cast widths.2.2) =
      Placement.canonical N cell c edgeID portID v g x := by
  let a : Fin (siteSize N cell c size) → Bool := fun _ => false
  let vv : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
  apply congrArg₂ (inputWords N edgeID portID v.val)
  · funext e j
    have num := wire_at N key c.val edgeID portID size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
      (x ∘ Fin.cast widths.2.2) vv e j
    rw [bank_nat N cell c state g a x,wire N cell c edgeID portID state v e] at num
    exact num.symm.trans (wire_at N cell c edgeID portID size g a x v e j)
  · funext p j
    have num := port_at N key c.val edgeID portID size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
      (x ∘ Fin.cast widths.2.2) vv p j
    rw [bank_nat N cell c state g a x,port N cell c edgeID portID state v p] at num
    exact num.symm.trans (port_at N cell c edgeID portID size g a x v p j)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellFiniteTagged
section
/-! # The native cell guard classifies the true finite owner's staged physical term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse Diagonal.CellEntries
open scoped Classical

variable {D m np ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C)
variable (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np)
variable (state : Site.Programs N) (owner : Fin ns → ℕ)
local notation3 "key" => fun v => (cell v).val
local notation3 "progs" => fun v => (state v).program
local notation3 "size" => fun v => (state v).program.size
local notation3 "widths" => FinalReports.bank_sizes N cell progs c

private def recast {s : Site} {x y : Fin s.incoming → Bool} {Param Gadget : Type*}
    {ok : (Fin s.work → Bool) → Prop} {tag : Entry Param Gadget} {num : Gadget ↪ ℕ}
    (eq : x=y) (h : s.TagRead y ok tag num) : s.TagRead x ok tag num where
  work := h.work
  observations := h.observations
  chosen := h.chosen
  read g os good := eq ▸ h.read g os good
  count := h.count

/-- Every site of the finite cell appears in its native sorted owner list. -/
theorem mem_sites_of_owner {V : Type} (id : V ↪ Fin ns) (owner : Fin ns → ℕ) (v : V) (c : ℕ) (atCell : owner (id v)=c) :
    v ∈ sites id owner c :=
  List.mem_filterMap.mpr ⟨id v,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [atCell]⟩,Function.partialInv_left id.injective v⟩

/-- The actual merged directory reads the supplied, wire and site banks of the
original finite cell. Passing characterizes all its owned physical sites, even
when its public row list is empty or some site emits no observations. -/
theorem guarded_finite_tagged_iff {Param Gadget : Type*} (number : Gadget ↪ ℕ)
    (tag : N.Site → Entry Param Gadget) (compatible : (v : N.Site) → (Fin (state v).birth.work → Bool) → Prop)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (read : (v : {v : N.Site // cell v=c}) → (state v.val).birth.TagRead
      ((state v.val).retention.readInput (Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size))
      (compatible v.val) (tag v.val) number)
    (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=(cell v).val)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (selected : ∀ v : {v : N.Site // cell v=c}, compatible v.val ((state v.val).originalWord (siteWords N cell c siteID size a v)))
    (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c.val
    let obs := fun v : N.Site => if hv : cell v=c then (read ⟨v,hv⟩).observations else []
    (directory owner N key siteID edgeID portID progs c.val reports).guardedObservations
      (lookup (bank N cell c size g a x)) = some out ↔
      live.flatMap obs=out ∧ ∀ v : {v : N.Site // cell v=c},
        let inputs := Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size
        tag v.val ≠ 0 ∧ siteWords N cell c siteID size a v =
          Fin.append ((state v.val).retention.complete inputs (read v).work) inputs := by
  intro live obs
  let fromNat (v : {v : N.Site // key v=c.val}) : {v : N.Site // cell v=c} := ⟨v.val,Fin.ext v.property⟩
  let gn := g ∘ Fin.cast widths.1
  let xn := x ∘ Fin.cast widths.2.2
  let an := a ∘ Fin.cast widths.2.1
  let actual (v : {v : N.Site // cell v=c}) := Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size
  let native (v : {v : N.Site // key v=c.val}) := currentInput N key edgeID portID state c.val gn xn v
  have inputEq (v : {v : N.Site // key v=c.val}) : native v = actual (fromNat v) :=
    congrArg (· ∘ Fin.cast (state v.val).size) (FinalTies.canonical_nat N cell c progs edgeID portID (fromNat v) g x)
  let numRead (v : {v : N.Site // key v=c.val}) :=
    recast (congrArg (state v.val).retention.readInput (inputEq v)) (read (fromNat v))
  have siteEq (v : {v : N.Site // key v=c.val}) :
      siteWords N key c.val siteID size an v = siteWords N cell c siteID size a (fromNat v) :=
    FinalTies.siteWords_nat N cell c progs siteID a (fromNat v)
  have sel (v : {v : N.Site // key v=c.val}) :
      compatible v.val ((state v.val).originalWord (siteWords N key c.val siteID size an v)) := by
    rw [siteEq v]
    exact selected (fromNat v)
  have checked := guarded_tagged_iff N key siteID edgeID portID state owner c.val gn xn number tag compatible
    numRead reports ho birthLocal schema relative an sel out
  let chunks := fun v : N.Site => if hv : key v=c.val then (numRead ⟨v,hv⟩).observations else []
  have same : live.flatMap chunks=live.flatMap obs := by
    apply List.flatMap_congr
    intro v hv
    have he := (ho v).symm.trans (site_owner siteID owner hv)
    have eqn : cell v=c := Fin.ext he
    simp only [chunks,obs,dite_eq_left (show key v=c.val from he),dite_eq_left eqn]
    rfl
  have banks := FinalTies.bank_nat N cell c progs g a x
  change bank N key c.val size gn an xn=bank N cell c size g a x at banks
  constructor
  · intro returned
    obtain ⟨flat,all⟩ := checked.mp (banks ▸ returned)
    refine ⟨same.symm.trans flat,?_⟩
    intro v
    have hv := mem_sites_of_owner siteID owner v.val c.val ((ho v.val).trans (congrArg Fin.val v.property))
    let vn : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
    have one := all v.val hv
    change tag v.val≠0 ∧ siteWords N key c.val siteID size an vn =
      Fin.append ((state v.val).retention.complete (native vn) (read v).work) (native vn) at one
    rw [siteEq vn,inputEq vn] at one
    exact one
  · rintro ⟨flat,all⟩
    rw [← banks]
    apply checked.mpr
    refine ⟨same.trans flat,?_⟩
    intro v hv
    let vn : {v : N.Site // key v=c.val} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
    change tag v≠0 ∧ siteWords N key c.val siteID size an vn =
      Fin.append ((state v).retention.complete (native vn) (read (fromNat vn)).work) (native vn)
    rw [siteEq vn,inputEq vn]
    exact all (fromNat vn)

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedNativeCellGuard
section
/-! # The native cell guard for arbitrary, initially unvalidated raw private bits

The source witness is extracted from the actual finite private vector. Its
carried birth predicate holds even if the vector fails a later wiring check.
The merged checked directory then recognizes exactly the physical nonzero
tags and the expected complete site words for that extracted witness.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

variable {D ns ne np C : ℕ} {P J Param Gadget : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (supply : Routed (b:=b) (s:=s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))
    (q : Routed (b:=b) (s:=s) owners) (c : Fin C)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 "z" => extractBottom N cell siteID size owners slabs mult whereAt q raw
local notation3 "g" => privateWires N cell size c (raw c)
local notation3 "a" => privateStaging N cell size c (raw c)
local notation3 "here" => tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
local notation3 "entry" => (fun v : {v : N.Site // cell v=c} =>
  tags z v.val (localWire N cell edgeID portID owners supply q c g v) (localPort N cell edgeID portID owners supply q c v))
local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model

private def retag {s : Site} {x : Fin s.incoming → Bool} {ok : (Fin s.work → Bool) → Prop}
    {newTag oldTag : Entry Param Gadget} {number : Gadget ↪ ℕ} (eq : newTag=oldTag) (r : Site.TagRead s x ok oldTag number) : Site.TagRead s x ok newTag number where
  work := r.work
  observations := r.observations
  chosen := r.chosen
  read u os h := eq ▸ r.read u os h
  count := eq ▸ r.count

/-- For each finite cell, the authentic compact guard pins the unique complete
staging words of the extracted source and the exact true tag observations. -/
theorem tagged_native_cell_guard (owner : Fin ns → ℕ) (reports : List (List ℕ))
    (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)
    (out : List (Bool × Option ℕ)) :
    let live := FinalCell.sites siteID owner c.val
    let chunks := fun v : N.Site => if hv : cell v=c then (here ⟨v,hv⟩).observations else []
    (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program)
      c.val reports).guardedObservations (lookup (bank N cell c size g a (supply q c))) = some out ↔
      live.flatMap chunks=out ∧ (∀ v : {v : N.Site // cell v=c}, entry v ≠ 0) ∧
        siteWords N cell c siteID size a = expected z q c g := by
  intro live chunks
  let tag := fun v : N.Site => if hv : cell v=c then entry ⟨v,hv⟩ else 0
  let ok := fun (v : N.Site) (w : Fin (state v).birth.work → Bool) =>
    carryPred host (birthPredicate slabs mult z) v (extendWork w)
  let read := fun v : {v : N.Site // cell v=c} =>
    retag (show tag v.val=entry v from dite_eq_left v.property) (here v)
  have sel (v : {v : N.Site // cell v=c}) : ok v.val ((state v.val).originalWord (siteWords N cell c siteID size a v)) := by
    obtain ⟨v,rfl⟩ := v
    exact extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw v
  have native := FinalCell.guarded_finite_tagged_iff N cell c siteID edgeID portID state owner number tag ok g a (supply q c)
    read reports ho birthLocal schema relative sel out
  apply native.trans
  constructor
  · rintro ⟨flat,each⟩
    refine ⟨flat,?_,funext fun v => (each v).2⟩
    intro v
    have nz := (each v).1
    simpa only [tag,dite_eq_left v.property] using nz
  · rintro ⟨flat,nonzero,staging⟩
    refine ⟨flat,fun v => ⟨?_,congrFun staging v⟩⟩
    simpa only [tag,dite_eq_left v.property] using nonzero v

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReturnedCellRead
section
/-! # Scalar operands on the actual returned private count tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing CellSparse Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open private countPart_injective from OAI.Computability.BorderVNP.DiagonalCheckedCellReport
open scoped Classical

/-- The public site list, in increasing physical row order and with empty slots removed. -/
noncomputable def cellSiteOrder {V : Type} {C ns : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C) :
    Fin (FinalCell.sites id owner c.val).length ≃ {v // cell v=c} :=
  ((FinalCell.sites_nodup id owner c.val).getEquiv _).trans (Equiv.subtypeEquivRight fun v => by
    constructor
    · intro hv
      exact Fin.ext ((ho v).symm.trans (FinalCell.site_owner id owner hv))
    · intro hv
      exact FinalCell.mem_sites_of_owner id owner v c.val ((ho v).trans (congrArg Fin.val hv)))

/-- Observations in the passed directory occur in the same order as the native cell rows. -/
theorem cellSiteOrder_flatMap {V α : Type} {C ns : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C)
    (reads : {v // cell v=c} → List α) :
    (List.ofFn (cellSiteOrder cell id owner ho c)).flatMap reads =
      (FinalCell.sites id owner c.val).flatMap (fun v => if h : cell v=c then reads ⟨v,h⟩ else []) := by
  let l := FinalCell.sites id owner c.val
  let order := cellSiteOrder cell id owner ho c
  let chunk := fun v => if h : cell v=c then reads ⟨v,h⟩ else []
  have eq : (List.ofFn order).map Subtype.val = l := by
    rw [List.map_ofFn]
    exact List.ofFn_get l
  have part (v : {v // cell v=c}) : reads v = chunk v.val := by
    simp only [chunk,dite_eq_left v.property]
  calc
    _ = (List.ofFn order).flatMap (chunk ∘ Subtype.val) := congrArg (fun f => (List.ofFn order).flatMap f) (funext part)
    _ = ((List.ofFn order).map Subtype.val).flatMap chunk := by simp only [Function.comp_def,List.flatMap_map]
    _ = _ := congrArg (List.flatMap chunk) eq

variable {l : ReportLayout} {V : Type} {C ns w n : ℕ} (cell : V → Fin C) (id : V ↪ Fin ns)
    (owner : Fin ns → ℕ) (ho : ∀ v, owner (id v)=(cell v).val) (c : Fin C)
    (s : AssignedCell l) (pass : s.Passing w n) (r : ReportCell l)
    (canonical : r.bits=s.spelling) (seen : {v // cell v=c} → List (Bool × Option ℕ))
    (split : (FinalCell.sites id owner c.val).flatMap (fun v => if h : cell v=c then seen ⟨v,h⟩ else []) =
      s.observations) (refs : Fin l.gadgets → ℕ)

/-- A canonical native return checks every reported digit against the observations of
the original compact cell. The address is relative to its actual private and boundary
bit prefix, independently of the position of this cell in the outer report table. -/
noncomputable def returnedCellRead : CellRead {v // cell v=c} l.gadgets where
  count := (FinalCell.sites id owner c.val).length
  order := cellSiteOrder cell id owner ho c
  directory := s.initial
  bank := lookup (s.pre++r.bits)
  reportLength := (congrArg List.length pass.layout).trans (countFields_length ..)
  observed := seen
  reads := (Directory.guarded_some.mp (pass.seen r.bits)).2.trans (congrArg some
    (split.symm.trans (cellSiteOrder_flatMap cell id owner ho c seen).symm))
  pass := by
    have parts := List.append_inj (show countPart r.counts ++ (r.bundles.flatMap fun b => List.ofFn b.uses) =
      countPart (observationCounts s.observations l.gadgets l.countWidth) ++ useTape s.pre s.bundles from canonical)
      (by rw [countPart_length,countPart_length])
    have valid := (r.checkedCounts s.pre s.observations pass.range pass.fit).mpr (countPart_injective parts.1)
    have length : s.pre.length = s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
    rw [length,←pass.layout] at valid
    rw [pass.unsigned.weight_guarded,ite_eq_left (show ∃ os, _ from ⟨_,pass.seen r.bits,valid⟩)]
    decide
  zeroAddr := l.zeroAddr
  references := refs

/-- The relative count fields checked by the sparse evaluator and the physical
digits read by the writer start at the same offset in this cell. -/
theorem returnedCellRead_fields (prefixSize : r.privateWires+r.supplied = s.privateWires+s.boundary.length) :
    let read := returnedCellRead cell id owner ho c s pass r canonical seen split refs
    read.directory.reportedCounts = countFields (r.privateWires+r.supplied) l.gadgets l.countWidth ∧
      ∀ g j, r.counts g j = read.bank (r.privateWires+r.supplied+g.val*l.countWidth+j.val) := by
  intro read
  rw [prefixSize]
  refine ⟨pass.layout,?_⟩
  intro g j
  have length : s.pre.length = s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  change r.counts g j = lookup (s.pre++r.bits) (s.privateWires+s.boundary.length+g.val*l.countWidth+j.val)
  rw [←length]
  exact ((r.bankRead s.pre).1 g j).symm

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenAttainedMeasures
section
/-! # Physical tape bounds using only the reached epoch and round rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
open private combine_congr from OAI.Fused.W0102

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Bounds on real increments are needed only up to the selected terminal epoch. The
estimate counts every earlier parallel child, with exact physical capacities at both
outer boundaries and inner source stages. -/
theorem measure_bounds (M : Measure) (base : Format) (T C : ℕ)
    (initial : M.count base ≤ C*physicalRows (boundaryShape S start 0))
    (subdiv : ∀ t < T, subIncrement S start w M t ≤ C*physicalRows (before S start t 0))
    (fresh : ∀ t < T, ∀ j < S.rounds, roundIncrement S start w M t j ≤ C*physicalRows (before S start t (j+1))) :
    (∀ t ≤ T, M.count (epoch S start w base t) ≤
      ((t*(S.rounds+1)+1)*C)*physicalRows (boundaryShape S start t)) ∧
    ∀ t < T, ∀ j ≤ S.rounds, M.count (stage S start w base t j) ≤
      ((t*(S.rounds+1)+j+2)*C)*physicalRows (before S start t j) := by
  let sub := fun t => if t<T then subIncrement S start w M t else 0
  let new := fun t j => if t<T ∧ j<S.rounds then roundIncrement S start w M t j else 0
  have su (t) : sub t ≤ C*physicalRows (before S start t 0) := by
    dsimp only [sub]; split
    · exact subdiv t (by assumption)
    · exact Nat.zero_le _
  have fr (t j) : new t j ≤ C*physicalRows (before S start t (j+1)) := by
    dsimp only [new]; split
    · rename_i h
      exact fresh t h.1 j h.2
    · exact Nat.zero_le _
  have bounds := historySlots_le S start (M.count base) C sub new initial su fr
  have compare (t baseSize j : ℕ) (ht : t<T) (hj : j≤S.rounds) :
      combineSlots S.fanIn (roundIncrement S start w M t) baseSize j =
        combineSlots S.fanIn (new t) baseSize j :=
    combine_congr _ _ _ _ _ (fun i h => (ite_eq_left (And.intro ht (h.trans_le hj))).symm)
  have prev (t : ℕ) (ht : t≤T) : M.count (epoch S start w base t) =
      epochSlots S.fanIn S.rounds sub new (M.count base) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t<T := ht
      rw [epoch_next,stage_from_epoch_count S start w M base t S.rounds le_rfl,ih lt.le,epochSlots]
      simp only [sub,ite_eq_left lt]
      exact compare t _ _ lt le_rfl
  refine ⟨fun t ht => (prev t ht).trans_le (bounds.1 t),?_⟩
  intro t ht j hj
  have atNode := stage_from_epoch_count S start w M base t j hj
  rw [prev t ht.le,compare t _ j ht hj] at atNode
  have source : sub t = subIncrement S start w M t := ite_eq_left ht
  rw [←source] at atNode
  exact atNode.trans_le (bounds.2 t j)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeSave
section
/-! # Public row sections on the exact sparse name table of a named save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)
open private live_old from OAI.Fused.W0098
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

local notation3 "dir" => run.directory i c hist

include carry image in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The carried child tape is a complete old-row section in the very same
physical directory used to save the chosen histogram. -/
theorem carried_section :
    (S.parallel k).Section ((f.eval x) ∘ parallelPin) ((dir).sites.trans Fin.valEmbedding)
      (fun v => v.elim (fun z => (states z.1 z.2).rows) (fun _ => [])) := by
  have old := live_old i c S oldRoom x states image
  constructor
  · rintro ⟨j,a⟩ hrow alive
    have ha : a ∈ S.rows := by
      change (j,a) ∈ (List.finRange k).flatMap (fun t => S.rows.map (t,·)) at hrow
      obtain ⟨t,_,hm⟩ := List.mem_flatMap.mp hrow
      obtain ⟨u,ha,hz⟩ := List.mem_map.mp hm
      have hu : u = a := congrArg Prod.snd hz
      exact hu ▸ ha
    have present : x (j,.inl (a,.inl ())) = true := (carry.active x j a) ▸ alive
    obtain ⟨v,hv⟩ := (image j).owners a ha present
    have he := carry.owner x j a ((c j).val.names.sites v) hv
    exact ⟨.inl ⟨j,v⟩,he.trans (SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩).symm⟩
  · rintro (⟨j,v⟩|⟨a,v⟩)
    · rw [S.parallel_at]
      change _ = ((states j v).rows.map marked)
      have key := SourcePath.NamedRun.retained_sites path last high V E w cap keep hk run i c hist ⟨j,v⟩
      change ((dir).sites (.inl ⟨j,v⟩)).val = ((Fin.castLEEmb newRoom) (flat j ((c j).val.names.sites v))).val at key
      rw [show ((dir).sites.trans Fin.valEmbedding) (.inl ⟨j,v⟩) = _ from key,
        parallel_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old]
      exact (image j).records v
    · rw [S.parallel_at]
      change _ = []
      apply fresh_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x old
      obtain ⟨_,seed,names⟩ := run.site_numbers i c
      intro j u
      change (flat j u).val ≠ ((dir).sites (.inr ⟨a,v⟩)).val
      rw [names]
      have bound : k*V i.val ≤
          ((siteRows e (run.program.stage i c).input (parallelName fun j => (c j).val.names.sites)
            seed.toEmbedding) (.inr ⟨a,v⟩)).val := Nat.le_add_right _ _
      exact Nat.ne_of_lt ((flat j u).isLt.trans_le bound)

section Dense

variable {Q : Type} {widths : Q → ℕ} {D' lev nSite nEdge : ℕ} {K' : Type}
    {fin fin' : Fintype Q} {d₀ : ℕ} (before after : PlacedPack D' Q widths K' (Cube D') lev)
    (source : Directory before nSite nEdge) (saved : Directory after nSite nEdge)
    (st : after = before.dense source.cables) (names : HEq saved source.dense)
    (programs : @Site.Programs D' Q fin widths before.pack.layout) (bits₀ : Pins R B d₀ → Bool)

omit [Fintype R] [Fintype B] in
include names in
/-- After the stable cable sort, the saved host has the same public row fields and
the exact program transported by the concrete private history recursion. -/
theorem dense_image (h : S.Image bits₀ (source.sites.trans Fin.valEmbedding) (fun v => (programs v).program)) :
    S.Image bits₀ (saved.sites.trans Fin.valEmbedding)
      (fun v => (carryPrivatePrograms before after source.cables st (fin' := fin') programs v).program) := by
  subst after
  cases eq_of_heq names
  exact h

end Dense

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedCarry
section
/-! # Executable child history carry on the physical saved site rectangle

The public circuit is chosen before the child states and histogram. Its
only input wires are aliases for the immutable child tapes. The selected
histogram determines the actual receiving site's directory address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open VPVNP.VerifierNetwork
open scoped Classical

variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {k s d w : ℕ}
    (oldRoom : s ≤ 2^d) (newRoom : k*s ≤ 2^w) (childPin : Fin k × Pins R B d → σ)

/-- Public gate sequence for rekeying and preserving all child tapes in one
common input array. The aliasing step has no Boolean gates. -/
noncomputable def carryFrame : Frame σ (Pins (Fin k × R) (Fin k × B) w) :=
  parallelFramePins ((exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom)
    (Fin.castLEEmb newRoom)).choose.subst (Frame.initial childPin))

/-- Each child pays only its owner-key lookup. Reindexing the pins introduces
no additional gates, even when the common input also carries geometry. -/
theorem carryFrame_size :
    (carryFrame oldRoom newRoom childPin).size ≤ 1+k*lookupCost s (Fintype.card R) d w := by
  simpa only [carryFrame,parallelFramePins,Frame.select_size,Frame.subst_size,
    Frame.initial_size,Nat.zero_add] using
    (exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)).choose_spec.1

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing Packing.Inherited Inherited.FrozenTape
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m b k last high w d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
    (oldRoom : V i.val ≤ 2^d)
    (physicalFit : siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) ≤ 2^w)
    (childPin : Fin k × Pins R B d → σ) (x : σ → Bool)
    (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)

local notation3 "st" => r.program.stage i c
local notation3 "seed" => (r.directorySeed i).toEmbedding
local notation3 "site₁" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) seed

include q in
set_option backward.isDefEq.respectTransparency false in
/-- Every carried row is the row of the genuine old child at the address of
the saved physical directory. The fresh sites receive empty carried sections.
The circuit and its size bound are uniform in both child choices and histogram. -/
theorem carried_tape
    (image : ∀ j : Fin k, S.Image (fun pin => x (childPin (j,pin))) ((c j).val.names.sites.trans Fin.valEmbedding)
      (fun v => (old j v).program)) :
    let newRoom := (Nat.le_add_right _ _).trans physicalFit
    (S.parallel k).Section ((carryFrame oldRoom newRoom childPin).eval x)
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding))
      (carriedRows e (st).input (fun z => (old z.1 z.2).program)) := by
  intro newRoom
  let pass := exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom)
  let frame := pass.choose
  have h := carried_section r i c q S oldRoom newRoom frame pass.choose_spec.2 (x ∘ childPin)
    (fun j v => (old j v).program) image
  have bitsEq : (carryFrame oldRoom newRoom childPin).eval x = (frame.eval (x ∘ childPin)) ∘ parallelPin := by
    funext z
    simp only [carryFrame,parallelFramePins,Frame.select_eval,Frame.subst_eval,Function.comp_apply]
    exact congrArg (fun y => frame.eval y (parallelPin z)) (funext fun _ => Frame.initial_eval _ _ _)
  have keyEq : ((r.directory i c q).sites.trans Fin.valEmbedding) =
      ((site₁).trans ((Fin.castLEEmb physicalFit).trans Fin.valEmbedding)) := by
    apply DFunLike.ext
    exact (r.directorySeed_spec i c q).1
  rw [bitsEq,← keyEq]
  exact h

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSharedNode
section
/-! # One native node for geometry, work, clipped intervals and the complete row tape

The measured selector and checked successor are run on the same old words. The
actual histogram, earlier immutable rows and the new geometry remain accessible
to the record writers. Vacant old widths are masked once before all writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Shared

open Crossing Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals Shortening.StaticRows
open DirectoryCircuit CellAddressCircuit PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

/-- Source, measured old fields, returned widths and guard before masking. -/
abbrev Front (Input Measured Widths : Type) := Input ⊕ (Measured ⊕ (Widths ⊕ Unit))
/-- The whole shared assignment after computing the old-width mask. -/
abbrev Context (Input Measured Widths : Type) (rows w : ℕ) := OldFields.Pin (Front Input Measured Widths) rows w

/-- The measured old operand in the unmasked source. -/
def operand {X Y Z : Type} (y : Y) : Front X Y Z := .inr (.inl y)
/-- An original child or histogram bit in the masked shared source. -/
def input {X Y Z : Type} {rows w : ℕ} (x : X) : Context X Y Z rows w := .inl (.inl x)
/-- A selected measurement bit in the masked shared source. -/
def selected {X Y Z : Type} {rows w : ℕ} (y : Y) : Context X Y Z rows w := .inl (operand y)
/-- A returned geometry or width bit in the masked shared source. -/
def widths {X Y Z : Type} {rows w : ℕ} (z : Z) : Context X Y Z rows w := .inl (.inr (.inr (.inl z)))
/-- The bank acceptance flag emitted by the checked width and geometry pass. -/
def guard {X Y Z : Type} {rows w : ℕ} : Context X Y Z rows w := .inl (.inr (.inr (.inr ())))
/-- One of the two shared Boolean constant wires. -/
def literal {X Y Z : Type} {rows w : ℕ} (b : Bool) : Context X Y Z rows w := .inr (.inr b)

variable {D rows w : ℕ} {Input MeasuredInput A Widths : Type}
    [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] (O : Operands MeasuredInput A D rows w)
    (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))

/-- Run both selected passes and keep every original histogram and child tape wire. -/
noncomputable def front : Frame Input (Front Input O.Pin Widths) :=
  (parallelFrame (O.frame.subst (Frame.initial fromGeo)) next).withInput

/-- The sole preparatory mask for old holes and the two shared literal wires. -/
noncomputable def source : Frame Input (Context Input O.Pin Widths rows w) :=
  (OldFields.frame (mapPins (operand (X := Input) (Z := Widths)) O.pop) (mapColumns operand O.col)).subst
    (front O fromGeo next)

theorem source_size : (source O fromGeo next).size ≤ O.frame.size+next.size+(rows*w+2)*3 := by
  simp only [source,front,Frame.subst_size,Frame.initial_size,zero_add,Frame.withInput_size,parallelFrame_size]
  exact Nat.add_le_add_left (OldFields.frame_size _ _) _

theorem source_input (x : Input → Bool) (z : Input) :
    (source O fromGeo next).eval x (input z) = x z := by
  simp only [source,input,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inl]

theorem source_selected (x : Input → Bool) (z : O.Pin) :
    (source O fromGeo next).eval x (selected z) = O.frame.eval (x ∘ fromGeo) z := by
  simp only [source,selected,operand,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,
    parallelFrame_eval_inl]
  exact congrArg (fun y => O.frame.eval y z) (funext fun j => Frame.initial_eval fromGeo x j)

theorem source_widths (x : Input → Bool) (z : Widths) :
    (source O fromGeo next).eval x (widths z) = next.eval x (.inl z) := by
  simp only [source,widths,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_guard (x : Input → Bool) :
    (source O fromGeo next).eval x guard = next.eval x (.inr ()) := by
  simp only [source,guard,Frame.subst_eval,OldFields.original,front,Frame.withInput_eval_inr,parallelFrame_eval_inr]

theorem source_literal (x : Input → Bool) (b : Bool) :
    (source O fromGeo next).eval x (literal b) = b := by
  simp only [source,literal,Frame.subst_eval,OldFields.literal]

variable {Tape : Type} [Fintype Tape] (emit : Frame (Context Input O.Pin Widths rows w) Tape)

/-- The width-augmented geometry and guard keep their checked outputs; the complete
tape is installed next to them in the very same returned node. -/
noncomputable def install : Frame Input ((Widths ⊕ Tape) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ widths) Sum.inr) (fun _ => .inl guard))).subst
    (source O fromGeo next)

theorem install_size : (install O fromGeo next emit).size ≤
    O.frame.size+next.size+(rows*w+2)*3+emit.size := by
  simp only [install,Frame.subst_size,Frame.select_size,Frame.withInput_size]
  exact Nat.add_le_add_right (source_size O fromGeo next) _

theorem install_widths (x : Input → Bool) (z : Widths) :
    (install O fromGeo next emit).eval x (.inl (.inl z)) = next.eval x (.inl z) := by
  simp [install,source_widths]

theorem install_guard (x : Input → Bool) :
    (install O fromGeo next emit).eval x (.inr ()) = next.eval x (.inr ()) := by
  simp [install,source_guard]

theorem install_tape (x : Input → Bool) (z : Tape) :
    (install O fromGeo next emit).eval x (.inl (.inr z)) = emit.eval ((source O fromGeo next).eval x) z := by
  simp [install]

end Packing.Inherited.FrozenTape.Shared

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedInstall
section
/-! # Installing the emitted shortening-node tape on the exact saved site programs

The site and cable assignments come from one seed enumeration on the actual
named program. The second dense cable sort carries the complete row image
to that program's attained successor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows DirectoryCircuit
open Shortening.CombiningStep PackedHistoryCircuit.Normalized
open scoped Classical

variable {D m : ℕ} [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A]
    {bits : P → ℕ} (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {s s' n n' old np d : ℕ} (site : (output e p bin perm positive first q).layout.Site ↪ Fin s)
    (site' : (output e p bin perm positive first q).layout.Site ↪ Fin s')
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin n)
    (edge' : (output e p bin perm positive first q).layout.Edge ↪ Fin n')
    (original : p.layout.Edge ↪ Fin old) (port : P ↪ Fin np) (seedName : A → ℕ) (position : e.Entry → ℕ)
    (state : p.layout.Site → Site) {R B : Type*} (S : Schema R B) (x : Pins R B d → Bool)

/-- Equality of numeric names and of their public capacities transports every
row and each site's program across the two physical rectangle casts. -/
theorem round_image_cast (hs : s = s') (hn : n = n') (vs : ∀ v,(site v).val=(site' v).val)
    (ve : ∀ z,(edge z).val=(edge' z).val)
    (h : S.Image x (site.trans Fin.valEmbedding)
      (roundSites e p bin perm positive first q seedName position site edge port state
        (fun v => Layer.orderedCuts p original port v e bin perm seedName positive first q edge))) :
    S.Image x (site'.trans Fin.valEmbedding)
      (roundSites e p bin perm positive first q seedName position site' edge' port state
        (fun v => Layer.orderedCuts p original port v e bin perm seedName positive first q edge')) := by
  subst s'; subst n'
  have siteEq : site = site' := DFunLike.ext _ _ fun v => Fin.ext (vs v)
  have edgeEq : edge = edge' := DFunLike.ext _ _ fun z => Fin.ext (ve z)
  simpa only [siteEq,edgeEq] using h

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (port : P ↪ Fin np)
    (names : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)) → ℕ)
    (position : e.Entry → ℕ) (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    {R B : Type*} (S : Schema R B) {d : ℕ} (out : FrozenTape.Pins R B d → Bool)

local notation3 "st" => r.program.stage i c
local notation3 "dir" => r.directory i c q
local notation3 "seed" => (r.directorySeed i).toEmbedding
local notation3 "source" => raw (fun j => (c j).val.placed)
local notation3 "priorID" => CutCircuit.denseRows (source).layout (st).slot
local notation3 "port₁" => Parallel.nestedPorts k port (i.val+1)
local notation3 "site₁" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) seed
local notation3 (prettyPrint := false) "edge₁" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q priorID seed

set_option backward.isDefEq.respectTransparency false in
/-- On the attained histogram, the concrete node image is the full image of the
actual saved private programs. This uses both real directory-number equations
from the same seed choice, and the named run's exact second dense sort. -/
theorem installed_tape
    (sRect : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))))
    (eRect : E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))))
    (himg : S.Image out ((site₁).trans Fin.valEmbedding)
      (roundSites e (st).input (st).label (st).perm (st).orient (0,false) q (names i) position site₁ edge₁ port₁
        (fun z => (old z.1 z.2).program)
        (fun v => Layer.orderedCuts (st).input priorID port₁ v e (st).label (st).perm (names i) (st).orient (0,false) q edge₁))) :
    S.Image out ((r.program.advance i c q).val.names.sites.trans Fin.valEmbedding)
      (fun v => (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows port names) position i c q old v).program) := by
  have physical := r.directorySeed_spec i c q
  have rowCount : (st).rowCount = k*E i.val := (r.installed i c).capacity
  have he : edgeCapacity e (st).rowCount (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) = E (i.val+1) := by rw [rowCount]; exact eRect.symm
  have saved := FrozenTape.round_image_cast e (st).input (st).label (st).perm (st).orient (0,false) q site₁
    (dir).sites edge₁ (dir).cables priorID port₁ (names i) position (fun z => (old z.1 z.2).program) S out
    sRect.symm he (fun v => (physical.1 v).symm) (fun z => (physical.2 z).symm) himg
  let programs := (st).privatePrograms e q old (dir).sites (dir).cables port₁ (names i) position
  have actual : S.Image out ((dir).sites.trans Fin.valEmbedding) (fun v => (programs v).program) := by
    have same := funext ((st).privatePrograms_program e q old (dir).sites (dir).cables port₁ (names i) position)
    rw [show (fun v => (programs v).program) = _ from same]
    exact saved
  exact FrozenTape.dense_image S ((st).result e q) (r.program.advance i c q).val.placed dir
    (r.program.advance i c q).val.names (r.stored i c q) (r.saved_names i c q) programs out actual

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTerminalMeasure
section
/-! # Physical size of the actual terminal record and payload schemas

The measurement follows the named subdivision and combining writers at every attained
stage. It includes their carried child records and the complete public payload-bit types.
At the terminal physical directory, the final binding tape contributes one additional
nine-word interval row for each of the two reserved cable ends and each supplied port.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellPacketGeometry.History
open private epoch_le_logWidth from OAI.Fused.B0076x4
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- One constant covers the bottom row factor, the retained/seed/hook template, and the
subdivision's endpoint and relay arity. It depends only on the fixed paid construction. -/
noncomputable def stageCoefficient (H : ℕ) := max H (max 18 (roundSlots e (0,false)))

/-- An attained epoch contains exactly the previous chronological writer's rows plus
the subdivision and all fresh nodes of its parallel tree, as measured by the actual format. -/
theorem attained_measure_le (start w T H : ℕ) (base : Format) (M : Measure)
    (deep : S.floor+1+S.drop*T ≤ start)
    (initial : M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0)) :
    M.count (epoch S start w base T) ≤ ((T*(S.rounds+1)+1)*(stageCoefficient (e := e) H*(w+1)))*
      physicalRows (boundaryShape S start T) := by
  let C := stageCoefficient (e := e) H
  have hb : H ≤ C := le_max_left ..
  have hs : 18 ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hf : roundSlots e (0,false) ≤ C := (le_max_right ..).trans (le_max_right ..)
  apply (measure_bounds S start w M base T (C*(w+1))
    (initial.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))) ?_ ?_).1 T le_rfl
  · intro t _
    let old := boundaryShape S start t
    have portRoom : portSlots S start t 0 ≤ old.sites := by
      simpa only [portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
    have h := subdivision_measure_le M old _ (interiors S) w portRoom
    exact h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)).trans_eq (by
      change C*physicalRows (old.subdivide (interiors S))*(w+1) = C*(w+1)*physicalRows (old.subdivide (interiors S))
      ring))
  · intro t ht j hj
    let old := (before S start t j).parallel S.fanIn
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    have slots : portSlots S start t (j+1) ≤ old.sites := by
      change S.fanIn^(j+1)*_ ≤ S.fanIn*_
      rw [pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t j)
    have bound := fresh_measure_le e M old _ (seedCount S start t j) w A slots (stage_seeds S start deep ht ⟨j,hj⟩)
    rw [roundIncrement,dite_eq_left hj]
    exact bound.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)).trans_eq (by
      rw [before_next]; dsimp only [old]; ring))

/-- The true boundary's site and cable count is dominated by the terminal routing rectangle,
including unused exterior and original-source reservations. -/
theorem physicalRows_le_routing (s : Shape) (cells original live : ℕ) :
    physicalRows s ≤ routingRows s cells original live := by
  unfold physicalRows routingRows CellAddressCircuit.count
  omega

/-- Uniform terminal bounds on reserved slot type, traversed rows, immutable scalar tags
and physical payload bits. The constant precedes the length, team count and bottom geometry. -/
theorem eventually_measures {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ (base : Format) (M : Measure), M.count base ≤ H*(w+1)*physicalRows (boundaryShape S start 0) →
      ∀ cells original live : ℕ, M.count (epoch S start w base T) ≤
        C*routingRows (boundaryShape S start T) cells original live*(logWidth r n)^2 := by
  let C := (S.rounds+2)*stageCoefficient (e := e) H*61
  refine ⟨C,?_⟩
  have τ : 0 ≤ (scale.τ:ℝ) := by exact_mod_cast scale.tau_pos.le
  have τ1 : (scale.τ:ℝ) ≤ 1 := by linarith [scale.tau_small,scale.alpha_small]
  filter_upwards [eventually_offsets S scale,eventually_ge_atTop 1] with n off hn
  intro r hr start T w base M initial cells orig live
  let L := logWidth r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have time : T ≤ L := by exact_mod_cast epoch_le_logWidth τ τ1 hn hr
  have count := attained_measure_le S start w T H base M (off r hr).1 initial
  let R := routingRows (boundaryShape S start T) cells orig live
  have reg := physicalRows_le_routing (boundaryShape S start T) cells orig live
  have levels : T*(S.rounds+1)+1 ≤ (S.rounds+2)*L := by
    nlinarith only [Nat.mul_le_mul_right (S.rounds+1) time,hL]
  have word : w+1 ≤ 61*L := by change 60*L+1 ≤ _; omega
  exact count.trans ((Nat.mul_le_mul (Nat.mul_le_mul levels (Nat.mul_le_mul_left _ word)) reg).trans_eq
    (by dsimp only [C,L]; ring))

/-- The actual final binding rows use nine scalar tags each, with two cable-end slots and a
port slot for each of the terminal public row reservations. -/
theorem final_roster_le (s : Shape) (cells original live w : ℕ) :
    let L := FinalTies.tieSchema (s.edges+4*live) live w
    L.rows.length+tagWords L ≤ 10*routingRows s cells original live := by
  intro L
  have tags : tagWords L = L.rows.length*9 := by
    change ((L.rows.map fun _ => 9).sum) = L.rows.length*9
    simp [Nat.mul_comm]
  rw [tags,show L.rows.length = _ from final_length w (s.edges+4*live) live]
  unfold routingRows CellAddressCircuit.count
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTerminalRoster
section
/-! # Terminal packet-source volume of the routed seed and selected history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal Diagonal.ExternalSew TeamScales Filter CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- The row count of the routed seed grid is part of the actual bottom physical rectangle. -/
theorem seed_tiles_le (depth : ℕ) :
    GridHosts.tileCount (Fintype.card (Cube D)) depth ≤ physicalRows (boundaryShape S (depth+1) 0) := by
  have eqn : GridHosts.tileCount (Fintype.card (Cube D)) depth = CoverScale.sites (Cube D) (depth+1) := by
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  rw [eqn]
  exact Nat.le_add_right _ _

/-- Reserved bit pins of the final binding writer, including all zero-width candidates. -/
theorem final_payload_le (shape : Shape) (cells original live w : ℕ) :
    Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
      9*routingRows shape cells original live*w := by
  have h : (shape.edges+4*live)*2+live ≤ routingRows shape cells original live := by
    unfold routingRows CellAddressCircuit.count; omega
  simp only [FinalTies.Row,Subdivision.Gates.Old,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  exact (Nat.mul_le_mul_right (9*w) h).trans_eq (by ring)

local notation3 "q" => Fintype.card (Cube D)

/-- The genuine bottom frame may reserve up to a fixed number of disabled slots per tile.
The cumulative chronological record source, all its bit pins, and the actual final binding
rows fit the terminal routing rectangle times a quadratic logarithm. The fixed constant is
chosen before the input length, number of teams, public row IDs and hidden verifier. -/
theorem eventually_seed_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount q depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+
          Fintype.card G.Payload+Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  let seedCap := 9*(2+2*Fintype.card (Direction q))+H
  obtain ⟨C,counts⟩ := eventually_measures S scale seedCap
  refine ⟨3*C+550,?_⟩
  filter_upwards [counts,eventually_ge_atTop 1] with n use hn
  intro r hr start depth T w qe qa order position channels groups copies holes vacant cells original live base G shape L
  let log := logWidth r n
  let R := routingRows shape cells original live
  have pos : 0 < start := Nat.succ_pos _
  have d : depth+1 = start := by change start-1+1 = start; omega
  have tiles : GridHosts.tileCount q depth ≤ physicalRows (boundaryShape S start 0) := d ▸ seed_tiles_le S depth
  have one : 1 ≤ log := by
    rw [show log = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have measured (M : Measure) : M.count G ≤ C*R*log^2 := by
    apply use r hr base M ?_ cells original live
    exact (Seed.bottom_measure_le n r order position channels groups copies holes w H M vacant).trans
      (Nat.mul_le_mul_left _ tiles)
  have row : G.schema.rows.length ≤ C*R*log^2 := measured .rows
  have tag : tagWords G.schema ≤ C*R*log^2 := measured .words
  have payload : Fintype.card G.Payload ≤ C*R*log^2 := measured .payload
  have front : L.rows.length+tagWords L ≤ 10*R*log^2 :=
    (final_roster_le shape cells original live w).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ one))
  have pin := final_payload_le shape cells original live w
  have square : log ≤ log^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right log one
  have last : Fintype.card (FinalTies.Row (shape.edges+4*live) live × Fin 9 × Fin w) ≤ 540*R*log^2 := by
    exact pin.trans ((Nat.mul_le_mul_left (9*R) (Nat.mul_le_mul_left 60 square)).trans_eq (by ring))
  rw [show (3*C+550)*R*log^2 = 3*(C*R*log^2)+10*R*log^2+540*R*log^2 by ring]
  omega

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end
