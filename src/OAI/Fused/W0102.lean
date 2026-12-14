-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0088
import OAI.Computability.BorderVNP.PackedFinalCellSparseClock
import OAI.Fused.W0086
import OAI.Fused.W0080
import OAI.Fused.W0078
import OAI.Fused.W0089b
import OAI.Fused.W0085
import OAI.Fused.B0370x1
import OAI.Fused.W0053
import OAI.Fused.W0091

-- SOURCE OAI.Computability.BorderVNP.PackedScheduledSparseCell
section
/-! # A scheduled physical private call at a genuine owner-sorted cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
open private load from OAI.Fused.W0053

/-- The private budget in the common selected stretch schedule applies to the
actual supplemented cell. Its inputs are the inherited loads, physical sparse
field, and genuine original bundle rows at that length. -/
theorem scheduled_sparse_cell {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3) :
    let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
      (supplements (countBase N cell state c+gadgets*digits) bundles)
    let words := CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)
    words.length ≤ TeamScales.width order (1/2) ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 ∧
      ∑ o ∈ choices SparseExterior.driver order words, o.2.value = input.weight := by
  let extra := supplements (countBase N cell state c+gadgets*digits) bundles
  let input := withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values) extra
  have total : suppliedSize N cell c + gadgets*digits + (bundles.map Bundle.useBits).sum ≤ E := by omega
  have checks := supplement_resources N state cell hin hexp bundles hsum total hboxes
  have cert := wiring_clock_format hn hr hH hM hE hhigh hz N cell siteID edgeID portID owner state c gadgets digits
    field.values howner hin hschema hpub hexp hg hd hdigits hscalar hrows htables hfactors extra checks.1 checks.2.1 checks.2.2
  exact scheduled M E w input.privateWires _ hM hE hw hwn input.directory field extent hord hpos
    cert.static cert.compact cert.records cert.reports cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedBoxReplay
section
/-! # The complete factor roster on a selected named inner history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Epoch Epoch.Round Cover
open Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
local notation3 "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)
variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val)
    (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Every attained original histogram has the same public slot array, with
the actual original factors in the repeated input rows and all holes preserved. -/
theorem replayPrivatePrograms_roster (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → States 0)
    (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : (r.program.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let state := RowTrace.state r.program.system n hn (leavesEquiv k _ n flat) q
    let input := nestedPrivatePrograms (fun a : States 0 => a.val.placed.pack) n flat initial
    Realizes state.val.names.sites
      (fun v => (r.program.replayPrivatePrograms r.saveNames rows number n hn (leavesEquiv k _ n flat) input q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n) := by
  intro state input
  let valid := fun (n : ℕ) (x : States n) (pr : Site.Programs x.val.placed.pack.layout) =>
    Realizes x.val.names.sites (fun v => (pr v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base n)
  have start : Program.LeavesWithin (view := fun _ (a : States _) => a.val.placed) valid n (leavesEquiv k _ n flat) input :=
    Program.nestedLeaves_within (fun _ (a : States _) => a.val.placed) valid n flat initial leaf
  exact r.program.replayPrivatePrograms_invariant r.saveNames rows number valid
    (fun i c q old h => r.savePrivatePrograms_roster rows number rect base i c q old h) n hn _ input start q

/-- The actual terminal flatten keeps every prescribed public row at its native
site index, including unused slots and original private table references. -/
theorem flatPrivatePrograms_roster (flat : Fin (k^b) → States 0) (initial : ∀ z, Site.Programs (flat z).val.placed.pack.layout)
    (leaf : ∀ z, Realizes (flat z).val.names.sites (fun v => (initial z v).program.boxes) base)
    (q : r.program.Hist flat) :
    let state := RowTrace.state r.program.system b le_rfl (leavesEquiv k _ b flat) q
    Realizes state.val.names.sites
      (fun v => (r.program.flatPrivatePrograms r.saveNames rows number flat initial q v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base b) := by
  intro state
  exact r.replayPrivatePrograms_roster rows number rect base b le_rfl flat initial leaf q

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedScheduledPlacedCall
section
/-! # Resource bounds for the actually placed sparse call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
open private load from OAI.Fused.W0053

/-- The native task that restored this augmented logical cell satisfies both
the word bound on the physical burst and the interpreter's time bound
on every sampled digit. -/
theorem scheduled_placed_call {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3)
    {Origin : Type} (placed : CellPacket.Placed Origin) (extra : List Record)
    (read : SparseExterior.logicalCell placed extra field =
      withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
        (supplements (countBase N cell state c+gadgets*digits) bundles)) :
    let input := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)).length ≤ TeamScales.width order (1/2) ∧
      input.directory.ProfileWidths ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 := by
  intro input
  have bound := scheduled_sparse_cell scheduled hn hr hH hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits hord hpos hscalar hrows htables hfactors
    bundles hsum supplied tail extent hboxes
  have base := directory_profileWidths owner N cell siteID edgeID portID state c
    (DiagonalTallyCellReports.countFields (countBase N cell state c) gadgets digits) (fun v _ => hschema v)
  dsimp only [input]
  rw [read]
  refine ⟨bound.1,?_,bound.2.1⟩
  intro row hr
  rcases List.mem_append.mp hr with rowOld | rowNew
  · exact base row rowOld
  · exact wiring_profile (supplements_wiring _ bundles row rowNew)

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
section
/-! # The public box roster on every return of a compiled outer epoch

The native histogram consumes the subdivided child array and fills the fixed
rectangles of its paid templates. Its returned site numbers preserve this
array across the final port flattening.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem returnedRoster {D : ℕ} {K : Type*} {P : Type} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout)
    {body : p.layout.Site → List (List Factor)} {known : Fin s.sites → List (List Factor)}
    (h : BoxRoster.Realizes rows.site body known) :
    BoxRoster.Realizes (returnedRows (p := p) hs rows).site body (known ∘ finCongr (congrArg Shape.sites hs)) := by
  subst s'
  exact h

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "d" => offset S start t
local notation "counts" => SourcePath.NamedRun.rosterSeeds S.source S.last (S.high d)

/-- Every actual histogram of the compiled outer epoch returns the same public
roster when all children realize the given padded input roster. -/
theorem epochBoxRoster (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (counts i))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : ∀ i, BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) :
    BoxRoster.Realizes (A.epoch.term c q).val.rows.site
      (fun v => (A.epoch.privatePrograms rows c old number q v).program.boxes)
      (SourcePath.NamedRun.boxRoster (src := S.source) (last := S.last) (high := S.high d)
        (k := S.fanIn) (V := V) number rect
        (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) S.rounds
        ∘ finCongr (congrArg Shape.sites endShape)) := by
  let flat := (A.epoch.run c).flat
  let initial := A.epoch.installedPrivatePrograms rows c old
  let input := BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth
  have leaf := fun i => A.installedBoxRoster rows c old i known (hprev i)
  have root := A.program.flatPrivatePrograms_roster rows number rect input flat initial leaf q
  let p := flattenPack S.rounds (A.epoch.F.terminal flat q).pack
  let dir := ((A.returned c).run.root q).val.names
  let nativeRows : Rows ⟨V S.rounds,E S.rounds⟩ p.layout := (Terminal.boundaryRows dir).flatten
  change BoxRoster.Realizes ((A.returned c).rows q).site _ _
  rw [(A.returned c).rows_eq q]
  exact returnedRoster p endShape nativeRows root

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedHistoryBoxRoster
section
/-! # The padded box roster on the selected schedule

Starting from the initial factor tables, each epoch extends the site array
with relay slots and appends the scheduled template rectangles. Every private
history of the selected machine realizes this array at its physical site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited PublicCapacity EnrichedOuter CellSparse Diagonal.ExternalSew
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (start : ℕ) (number : e.Entry → ℕ)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))

/-- Fixed table bodies on the full outer site rectangle, including every unused slot. -/
noncomputable def historyRoster : (t : ℕ) → Fin (boundaryShape S start t).sites → List (List Factor)
  | 0 => initialRoster
  | t+1 => BoxRoster.steps (b := S.rounds) (k := S.fanIn) (V := fun j => (before S start t j).sites)
      e number (fun i => seedCount S start t i.val) (fun _ => rfl)
      (BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
        (historyRoster t)) S.rounds

omit [NeZero D] in
private theorem steps_congr {b k : ℕ} {V : ℕ → ℕ} {n₁ n₂ : Fin b → ℕ} (h : n₁ = n₂)
    (r₁ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₁ i))
    (r₂ : ∀ i, V (i.val+1) = StaticRows.siteCapacity e (k*V i.val) (n₂ i))
    (base : Fin (V 0) → List (List Factor)) :
    BoxRoster.steps e number n₁ r₁ base = BoxRoster.steps e number n₂ r₂ base := by
  subst n₂
  rfl

variable {S start} {P : Type} [Fintype P] {bits : P → ℕ} {T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

/-- Every attained history realizes the same scheduled table roster as the initial
tables propagate through the actual private programs and returned site directories. -/
theorem Compiled.historyBoxRoster (C : Compiled bits deep budget cap w)
    (rows : ∀ n hn, (C.machine n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (t : ℕ) (ht : t ≤ T) (q : (packHistory bottom C.machine.epoch t).Index) :
    BoxRoster.Realizes ((packHistory bottom C.machine.epoch t).term q).val.rows.site
      (fun v => (C.machine.historyPrivatePrograms rows number bottom base t ht q v).program.boxes)
      (historyRoster S start number initialRoster t) := by
  refine C.machine.historyPrivatePrograms_roster rows number (historyRoster S start number initialRoster)
    bottom base initial ?_ t ht q
  intro n hn c old previous z
  let oldRoster := historyRoster S start number initialRoster n
  let extended := BoxRoster.subdivided (s := boundaryShape S start n) (interiors S) oldRoster
  let native := SourcePath.NamedRun.rosterSeeds S.source S.last (S.high (offset S start n))
  have counts : native = fun i => seedCount S start n i.val := funext (stageSeeds_offset S deep hn)
  have rect (i : Fin S.rounds) : (before S start n (i.val+1)).sites =
      StaticRows.siteCapacity e (S.fanIn*(before S start n i.val).sites) (native i) := by
    rw [congrFun counts i]
    rfl
  have step := (C.atLevel n hn).epochBoxRoster (rows n hn) number rect c old oldRoster previous z
  have agree := steps_congr (k := S.fanIn) (V := fun j => (before S start n j).sites)
    number counts rect (fun _ => rfl) extended
  change BoxRoster.Realizes _ _ (BoxRoster.steps (k := S.fanIn) (V := fun j => (before S start n j).sites)
    e number (fun i : Fin S.rounds => seedCount S start n i.val) (fun _ => rfl) extended S.rounds)
  rw [← agree]
  exact step

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedSchemas
section
/-! # Fixed cumulative record formats for all physical epochs

A child first receives its subdivision records. The subsequent path has one
complete copy of this child format at each of its leaves. Flattening and the
outer return use the format of the path's root without appending another
record. All types are fixed by the public schedule and capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicCapacity Cover Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Full old endpoint/relay block installed separately for each child at the start of an epoch. -/
noncomputable def installed (t : ℕ) (prior : Format) : Format :=
  prior.append (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- The public template for this epoch, beginning with one already subdivided child. -/
noncomputable def pathFrom (t : ℕ) (prior : Format) (j : ℕ) : Format :=
  inner S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn (fun i => (before S start t i).edges)
    (portSlots S start t 0) w (installed S start w t prior) j

/-- The cumulative format at each actual outer boundary. The root of the complete inner tree
is also the source tape of the flattened outer return. -/
noncomputable def epoch (base : Format) : ℕ → Format
  | 0 => base
  | t+1 => pathFrom S start w t (epoch base t) S.rounds

/-- Actual inner state format of an epoch entered with the full saved previous history. -/
noncomputable def stage (base : Format) (t j : ℕ) : Format :=
  pathFrom S start w t (epoch S start w base t) j

/-- The original bottom frame supplies exactly this initial format. -/
@[simp] theorem epoch_zero (base : Format) : epoch S start w base 0 = base := rfl

/-- Subdivision is the first chronological append in each of the outer fan's true children. -/
theorem stage_zero (base : Format) (t : ℕ) :
    stage S start w base t 0 = installed S start w t (epoch S start w base t) := rfl

/-- Flattening ports and final outer placement reuse the root format of the attained inner path. -/
theorem epoch_next (base : Format) (t : ℕ) :
    epoch S start w base (t+1) = stage S start w base t S.rounds := rfl

/-- The named nested-port capacity equals the row-major exterior port count of the same schedule. -/
theorem stage_ports (t j : ℕ) : Parallel.nestedCapacity S.fanIn (portSlots S start t 0) j = portSlots S start t j := by
  rw [nested_ports]; simp [portSlots]

/-- Real seed cardinality on an attained epoch, before any histogram is read. -/
theorem stage_seeds {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    Fintype.card (Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i) = seedCount S start t i :=
  stageSeeds_offset S deep ht i

/-- Exact successor format in the physical schedule's child, cable, argument and seed order.
The inherited port count is the named replay's nested capacity, measured by `stage_ports`. -/
theorem stage_next (base : Format) (t : ℕ) (i : Fin S.rounds) :
    stage S start w base t (i.val+1) =
      innerRound S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
        (fun j => (before S start t j).edges) (portSlots S start t 0) w i
        (stage S start w base t i.val) :=
  inner_next S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn
    (fun j => (before S start t j).edges) (portSlots S start t 0) w
    (installed S start w t (epoch S start w base t)) i

/-- Complete raw public output at a saved outer site/cable boundary. -/
noncomputable abbrev outerPins (base : Format) (t : ℕ) :=
  (epoch S start w base t).Output (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t)
    (boundaryShape S start t).sites w w

/-- Complete named inner output, including the two measured per-site widths and all retained records. -/
noncomputable abbrev stagePins (base : Format) (t j : ℕ) :=
  (stage S start w base t j).Output
    (S.source.StatePins S.last (S.high (EnrichedOuter.offset S start t))
      (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w

/-- Total state dimensions after adding the earlier record chronology to the returned route. -/
theorem outerPins_card (base : Format) (t : ℕ) :
    Fintype.card (outerPins S start w base t) =
      Fintype.card (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t) +
      (boundaryShape S start t).sites*(2*w) +
      (Fintype.card (epoch S start w base t).Rows*(1+w)+Fintype.card (epoch S start w base t).Payload) :=
  Format.output_card ..

/-- The actual inputs and outputs of subdivision include all leaves of the inner combining tree. -/
theorem pre_card (base : Format) (t : ℕ) :
    Fintype.card (Fin (EnrichedOuter.fan S) × outerPins S start w base t) =
      S.fanIn^S.rounds * Fintype.card (outerPins S start w base t) ∧
    Fintype.card (Fin (EnrichedOuter.fan S) × stagePins S start w base t 0) =
      S.fanIn^S.rounds * Fintype.card (stagePins S start w base t 0) := by
  simp only [Fintype.card_prod,Fintype.card_fin,EnrichedOuter.fan,true_and]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalAugmentedPins
section
/-! # Zero-gate terminal geometry, private extent and chronology on the actual augmented history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {a w d active reserve : ℕ}
variable (S : Format)

local notation "allInputs" => ((X ⊕ Fin reserve) ⊕ S.Output Geo a w d)

/-- Retain the full terminal state for post-sewing work and history adapters. -/
noncomputable def saved : Frame allInputs (S.Output Geo a w d) := Frame.initial Sum.inr

@[simp] theorem saved_size : (saved (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size=0 := rfl

/-- Select a terminal route or geometry bit from the saved full outer program. -/
noncomputable def route : Frame allInputs Geo := Frame.initial fun i => .inr (.inl (.inl i))

/-- The width used by the address/export stage. The false column is the true
private work width and the true column is the installed full site extent. -/
noncomputable def width (extent : Bool) : Frame allInputs (Fin a × Fin w) := Frame.initial fun z => .inr (.inl (.inr (z.1,extent,z.2)))

/-- Every frozen enable, owner and scalar field comes from the very same saved
terminal history. No additional evaluation of the chronological tree is needed. -/
noncomputable def history : Frame allInputs (Pins S.Rows S.Payload d) := Frame.initial fun z => .inr (.inr z)

@[simp] theorem route_size : (route (X := X) (a := a) (w := w) (d := d) (reserve := reserve) S (Geo := Geo)).size = 0 := rfl
@[simp] theorem width_size (b : Bool) : (width (X := X) (Geo := Geo) (d := d) (reserve := reserve) (a := a) (w := w) S b).size = 0 := rfl
@[simp] theorem history_size : (history (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size = 0 := rfl

variable (aug : Frame (X ⊕ G) ((S.Output Geo a w d) ⊕ Unit)) (ord : G ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (raw : Fin reserve → Bool)
local notation3 "out₀" => fun j : S.Output Geo a w d => aug.eval (Sum.elim x (readProfile ord fit raw)) (.inl j)
local notation3 "branch₀" => Retained.branch aug ord fit x raw

/-- The complete numerical and chronological saved state, at the actual native
profile literal, is exposed directly on these three input selections. -/
theorem read :
    (route S).eval branch₀ = (fun i => out₀ (.inl (.inl i))) ∧
    (∀ b, (width S b).eval branch₀ = fun z => out₀ (.inl (.inr (z.1,b,z.2)))) ∧
    (history S).eval branch₀ = fun j => out₀ (.inr j) := by
  refine ⟨funext fun j => ?_,fun b => funext fun j => ?_,funext fun j => ?_⟩
  · simp [route,Retained.branch]
  · simp [width,Retained.branch]
  · simp [history,Retained.branch]

/-- The input bank for post-sewing transformations and original tape projection
is exactly the augmented history output evaluated on the active broadcast. -/
theorem saved_read : (saved S).eval branch₀ = out₀ := by
  funext j; simp [saved,Retained.branch]

/-- Transport the selected schedule's actual semantic image onto the history
pins consumed by the joined terminal packet. -/
theorem image {A : Type} (siteID : A ↪ Fin a) (program : A → Site) (g : G → Bool)
    (code : readProfile ord fit raw=g)
    (selected : S.schema.Image (fun j => aug.eval (Sum.elim x g) (.inl (.inr j)))
      (siteID.trans Fin.valEmbedding) program) :
    S.schema.Image ((history S).eval branch₀) (siteID.trans Fin.valEmbedding) program := by
  rw [(read S aug ord fit x raw).2.2,code]
  exact selected

end PackedHistoryCircuit.Retained.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedMeasures
section
/-! # Exact measures at every saved boundary and every attained selected subround

The increments use the actual finite seed type selected at that epoch, the routed
endpoint rectangle, the parallel old cable capacity, and the grouped external port
count. In particular, payload bits are counted independently of the roster length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Row, roster, scalar, or bit cost of the actual subdivision block. -/
noncomputable def subIncrement (M : Measure) (t : ℕ) :=
  M.count (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- Row, roster, scalar, or bit cost of the actual three fresh rectangles at an
attained round of the schedule. -/
noncomputable def roundIncrement (M : Measure) (t j : ℕ) :=
  if hj : j < S.rounds then
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    M.count (freshFormat e A ((before S start t j).parallel S.fanIn).edges (portSlots S start t (j+1)) w)
  else 0

/-- Inside an epoch, every fresh node measure is added to all carried children. -/
theorem stage_from_epoch_count (M : Measure) (base : Format) (t j : ℕ) (hj : j ≤ S.rounds) :
    M.count (stage S start w base t j) = combineSlots S.fanIn (roundIncrement S start w M t)
      (M.count (epoch S start w base t)+subIncrement S start w M t) j := by
  induction j with
  | zero => rw [stage_zero,installed,M.append]; rfl
  | succ j ih =>
    have lt : j < S.rounds := hj
    rw [stage_next S start w base t ⟨j,lt⟩,innerRound,Measure.round,combineSlots,ih lt.le,stage_ports]
    simp only [roundIncrement,dite_eq_left lt,Shape.parallel]
    apply congrArg (fun z => _ + M.count z)
    exact congrArg (fun fin => @freshFormat D m _ K _ e _ fin _ _ w) (Subsingleton.elim _ _)

/-- At all outer boundaries the physical measures obey the exact outer cardinality
recurrence, with no previously computed child tape omitted. -/
theorem epoch_count (M : Measure) (base : Format) (t : ℕ) :
    M.count (epoch S start w base t) = epochSlots S.fanIn S.rounds (subIncrement S start w M)
      (roundIncrement S start w M) (M.count base) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [epoch_next,stage_from_epoch_count S start w M base t S.rounds le_rfl,ih]
    rfl

/-- Exact physical row, scalar and bit counts at a node of the true nested tree. -/
theorem stage_count (M : Measure) (base : Format) (t j : ℕ) (hj : j ≤ S.rounds) :
    M.count (stage S start w base t j) = combineSlots S.fanIn (roundIncrement S start w M t)
      (epochSlots S.fanIn S.rounds (subIncrement S start w M) (roundIncrement S start w M) (M.count base) t +
        subIncrement S start w M t) j := by
  rw [stage_from_epoch_count S start w M base t j hj,epoch_count S start w M base t]

/-- Subdivision row cardinality is exactly the number charged by the public owner-lookup tree. -/
theorem sub_slots (t : ℕ) : subIncrement S start w .slots t = subdividedSlots S start t := rfl

/-- The true finite seed type has the very same row cardinality as the indexed directory
used in the proved outer resource recurrence. -/
theorem round_slots {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (i : Fin S.rounds) :
    roundIncrement S start w .slots t i.val = freshSlots S start t i.val := by
  rw [roundIncrement,dite_eq_left i.isLt]
  let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) i
  let old := ((before S start t i.val).parallel S.fanIn).edges
  let n := portSlots S start t (i.val+1)
  change Fintype.card (RoundRows e (0,false) A old n) =
    Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t i.val)) old n)
  have a : Fintype.card A = seedCount S start t i.val := stage_seeds S start deep ht i
  simp only [RoundRows,Fintype.card_sum,main_card,a,Fintype.card_fin]

private theorem combine_congr (k base : ℕ) (f g : ℕ → ℕ) (j : ℕ) (he : ∀ i<j, f i = g i) :
    combineSlots k f base j = combineSlots k g base j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [combineSlots,combineSlots,ih (fun i h => he i (Nat.lt_succ_of_lt h)),he j (Nat.lt_succ_self j)]

/-- The actual finite row type at a completed epoch has the exact slot count used by
the parallel carry gate bound. -/
theorem epoch_slots (base : Format) {T : ℕ} (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t ≤ T) :
    Fintype.card (epoch S start w base t).Rows =
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t := by
  change Measure.slots.count (epoch S start w base t) = _
  induction t with
  | zero => rfl
  | succ t ih =>
    have lt : t < T := ht
    rw [epoch_next,stage_from_epoch_count S start w .slots base t S.rounds le_rfl,ih lt.le,sub_slots,epochSlots]
    apply combine_congr
    intro i hi
    exact round_slots S start w deep lt ⟨i,hi⟩

/-- At every attained subround the actual finite row type is precisely the prior
immutable roster charged in the selected schedule's resource estimate. -/
theorem stage_slots (base : Format) {T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start)
    (ht : t < T) (j : ℕ) (hj : j ≤ S.rounds) :
    Fintype.card (stage S start w base t j).Rows = priorSlots S start (Fintype.card base.Rows) t j := by
  change Measure.slots.count (stage S start w base t j) = _
  rw [stage_from_epoch_count S start w .slots base t j hj,sub_slots]
  change combineSlots S.fanIn _ (Fintype.card (epoch S start w base t).Rows+_) j = _
  rw [epoch_slots S start w base deep ht.le]
  apply combine_congr
  intro i hi
  exact round_slots S start w deep ht ⟨i,hi.trans_le hj⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedResultFields
section
/-! # The unsorted physical endpoint table in the shared selected-node frame

The actual geometric node emits the sparse source and destination words.
The exterior words are the static grouped header, and each inactive
width is zero. These fields supply the native saved bank emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open CellAddressCircuit Shortening.PublicEndpoints PackedHistoryCircuit.TerminalCells

/-- Static fields in the common source frame, using the geometric output
selectors, literal bit selectors, and fixed successor rectangle sizes. -/
def Ports.sharedResultFields {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) :
    Fields v' e' np 1 w 0 w τ :=
  ((endpointFields fit pin header.host header.width).castRect sv se).mapPins select

/-- Each successor site key is its actual row ordinal in the frozen
rectangle, also after pin selection and capacity transport. -/
theorem Ports.sharedResultSite {np v e v' e' w : ℕ} {B σ τ : Type*}
    (header : Ports np) (fit : v ≤ 2^w) (pin : Inputs B v e w w → σ)
    (sv : v = v') (se : e = e') (select : σ ⊕ Bool → τ) (i : Fin v') :
    ((header.sharedResultFields fit pin sv se select).sites i).val = i.val :=
  (endpointFields fit pin header.host header.width).castRect_site sv se i

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
variable (header : WorkWords.Ports np) (port : Port k P i.val ↪ Fin np)
    (oldReads : ∀ j, header.Reads (c j).val.placed.pack.layout (c j).val.names.sites port)
    (small : (WorkWords.PortTable.mk _ port header).Widths (Shortening.Adaptive.width bits k i.val) w)
local notation3 (prettyPrint := false) "next" => header.parallel k (V i.val)
local notation3 (prettyPrint := false) "portRows" => Parallel.portRows k port
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

include oldReads small in
/-- The literal output of the selected geometry node supplies all seven
endpoint columns on its original combining result. -/
theorem rawResultPortEndpoints (fit : V (i.val+1) ≤ 2^w) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout
      (TerminalCells.endpointFields fit pin (next).host (next).width) (dir).sites (dir).cables portRows
      ((constants _).eval geom) := by
  intro pin
  let result := (st).result e q
  let saved := result.dense (dir).cables
  let n := (dir).dense
  have hw := small.parallel k (V i.val)
  have portRead : (next).Reads saved.pack.layout n.sites portRows := by
    refine ⟨?_,hw.live,hw.holes⟩
    rintro ⟨j,z⟩
    have pair := finProdFinEquiv.symm_apply_apply (j,port z)
    have prior := NamedRun.retained_sites path last high V E w cap keep hk r i c q ⟨j,(c j).val.placed.pack.layout.attach z⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).1.val * V i.val +
      header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port z))).2 =
      ((dir).sites (.inl ⟨j,(c j).val.placed.pack.layout.attach z⟩)).val
    rw [pair,(oldReads j).attach,prior]
    change j.val * V i.val + _ = _ + V i.val * j.val
    ac_rfl
  let fields := TerminalCells.endpointFields fit pin (next).host (next).width
  have endpoints := TerminalCells.named_endpoints fit pin (next).host (next).width saved.pack.layout n.sites n.cables
    (dir).dummy portRows geom (r.geometry_endpoints i c q) portRead.attach portRead.size hw.fit portRead.hole
  exact Views.EndpointData.of_named_save result saved dir n fields portRows rfl HEq.rfl endpoints

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding

include oldReads small in
/-- The selected successor fields in the combined source represent every
original output endpoint at its actual static arithmetic name. -/
theorem sharedResultEndpoints (fit : V (i.val+1) ≤ 2^w)
    (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom) :
    let pin := fun z : Inputs (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
      (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
      (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : path.StatePins last high V E w (i.val+1))
    Views.EndpointData ((st).result e q).pack.layout ((next).sharedResultFields (w := w) (v := V (i.val+1)) (e := E (i.val+1)) fit pin sv se select)
      site (r.resultCableRows i c q) portRows y := by
  intro pin
  have nativeEnds := r.rawResultPortEndpoints i c q header port oldReads small fit
  let F := TerminalCells.endpointFields fit pin (next).host (next).width
  have sized := r.resultFieldRows i c q F portRows sv se nativeEnds
  exact Views.EndpointData.mapPins (F.castRect sv se) portRows select y wires sized

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkWrapped
section
/-! # Width readback on the wrapped physical epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}

/-- The assigned physical boundary pins, including the two per-site widths. -/
noncomputable abbrev OuterWidthPins (S : SiteSchedule e) (start : ℕ) (shape : ℕ → Shape) (w t : ℕ) :=
  WithWidths (Pins S start shape w t) (shape t).sites w

/-- The assigned physical pins of one source stage, including the two per-site widths. -/
noncomputable abbrev InnerWidthPins (S : SiteSchedule e) (start t : ℕ) (V E : ℕ → ℕ) (w j : ℕ) :=
  WithWidths (S.source.StatePins S.last (S.high (offset S start t)) V E w j) (V j) w

local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "next" => WithWidths (outer (t+1)) (Shape.sites (shape (t+1))) w
local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "stages" => (fun j => WithWidths (stagePins j) (V j) w)
local notation "counts" => Count S start t (fun _ => w)
local notation "admitted" => Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget)

/-- Full geometric words, live work and extent, and zeros in all vacant width slots of the
actual physical boundary state. -/
structure WidthReads (a : State S start P bits shape outer t) (programs : Site.Programs a.pack.layout)
    (z : child → Bool) : Prop where
  geometry : z ∘ Sum.inl = a.words
  covers : ∀ b, WorkWords.Covers a.rows.site
    (fun v => if b then (programs v).program.size else (programs v).program.work) (assignedColumn b) z

namespace Compilation

variable (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (preFrame : Frame (Fin (fan S) × OuterWidthPins S start shape w t) (Fin (fan S) × InnerWidthPins S start t V E w 0))
    (step : Steps S.fanIn S.rounds (InnerWidthPins S start t V E w) (Count S start t (fun _ => w)))

/-- One augmented physical step, wrapping its actual width subdivision, shared inner nodes,
and geometric return with the two retained root width columns. -/
noncomputable def widthStep : Frame ((Fin (fan S) × child) ⊕ Slot S.fanIn counts S.rounds) (Result next) :=
  wrappedEpoch (W := stages) (G := counts) preFrame step A.widthPost

/-- Exactly the subdivision gates, the inner history gates, and the original terminal placement. -/
theorem widthStep_size : (A.widthStep preFrame step).size = preFrame.size + (flatEpoch step).size + A.post.size :=
  (wrappedEpoch_size preFrame step A.widthPost).trans (congrArg (_+·) A.widthPost_size)

variable (rows : A.epoch.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (q : A.epoch.F.Hist (A.epoch.run c).flat) (x : Fin (fan S) × OuterWidthPins S start shape w t → Bool)

/-- The augmented root assignment reached by the real histogram in this wrapped step. -/
noncomputable def widthRoot : stages S.rounds → Bool := fun j => (flatEpoch (k := S.fanIn) (b := S.rounds) (W := stages) (G := counts) step).eval (Sum.elim (preFrame.eval x)
    ((A.epoch.run c).word A.epoch.room q)) (.inl j)

/-- The last inner traversal has read the whole assigned root and its true replayed programs. -/
structure RootWidthReads (y : stages S.rounds → Bool) : Prop where
  geometry : y ∘ Sum.inl = ((A.returned c).run.root q).val.words
  covers : ∀ b, WorkWords.Covers (((A.returned c).run.root q).val.names.sites)
    (fun v => let p := (A.rootPrivate rows c old number q v).program
              if b then p.size else p.work) (assignedColumn b) y

/-- The wrapped circuit on the canonical count words returns the complete boundary assignment
and both width columns on this actual physical successor. -/
theorem widthStep_read (childRead : ∀ i, WidthReads (c i).val (old i) (fun j => x (i,j)))
    (rootRead : A.RootWidthReads rows number c old q (A.widthRoot preFrame step c q x)) :
    WidthReads (A.epoch.term c q).val (A.epoch.privatePrograms rows c old number q)
      (fun j => (A.widthStep preFrame step).eval (Sum.elim x ((A.epoch.run c).word A.epoch.room q)) (.inl j)) := by
  let y := A.widthRoot preFrame step c q x
  rw [widthStep,wrappedEpoch_state]
  constructor
  · funext j
    have oldWords : (fun a : Fin (fan S) × outer t => x (a.1,.inl a.2)) = childWords c :=
      funext fun a => congrFun (childRead a.1).geometry a.2
    change A.widthPost.eval (Sum.elim x y) (.inl j) = A.post.eval
      (Sum.elim (childWords c) ((A.returned c).run.root q).val.words) j
    rw [A.widthPost_geo,oldWords,rootRead.geometry]
  · exact fun b => A.widthPost_covers rows c old number q x y b (rootRead.covers b)

end Compilation
end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkCompiledTree
section
/-! # The complete width-augmented tree on the selected machine's native histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords EnrichedOuter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

local notation "bounds" => boundaryShape S start
local notation "outer" => Boundary.Pins S start bounds w
local notation "aug" => (fun t => WithWidths (outer t) (Shape.sites (bounds t)) w)
local notation "sites" => (fun t j => Shape.sites (before S start t j))
local notation "edges" => (fun t j => Shape.edges (before S start t j))
local notation "inner" => (fun t j => WithWidths
  (S.source.StatePins S.last (S.high (offset S start t)) (sites t) (edges t) w j) (sites t j) w)
local notation "guesses" => Machine.Guess S start (fun _ _ => w)
local notation "admitted" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits) (shape := bounds) (w := w) budget)

variable (C : Compiled bits deep budget cap w)

/-- The fixed batched subdivision and width-augmented source nodes on every active processor
rectangle. The outer return uses the minimizing frame of the same compilation. -/
structure WidthFrames (C : Compiled bits deep budget cap w) where
  /-- Subdivision frame that converts the width-augmented outer children to the inner leaf inputs. -/
  pre : ∀ t, t<T → Frame (Fin (fan S) × aug t) (Fin (fan S) × inner t 0)
  /-- Crossing-round circuits on the width-augmented inner states and their count pins. -/
  innerStep : ∀ t, t<T → Steps S.fanIn S.rounds (inner t) (Count S start t (fun _ => w))

variable {C} (frames : WidthFrames C)

/-- The native width-bearing outer circuit steps. Each step is one wrapped physical epoch. -/
noncomputable def WidthFrames.steps : Steps (fan S) T aug guesses :=
  fun t ht => (C.atLevel t ht).widthStep (frames.pre t ht) (frames.innerStep t ht)

variable (rows : ∀ t ht, (C.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (invariant : ∀ t (a : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t), Site.Programs a.val.pack.layout → Prop)

/-- Local inner readback on the actual canonical word, and the numerical or placement
invariants needed by the succeeding subdivision. -/
def WidthFrames.InnerReads : Prop :=
  ∀ t (ht : t<T) (c : Fin (fan S) → admitted t) (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (y : Fin (fan S) → aug t → Bool),
    (∀ i, invariant t (c i) (old i) ∧ Boundary.WidthReads (c i).val (old i) (y i)) →
    ∀ q : (C.machine t ht).F.Hist ((C.machine t ht).run c).flat,
    let A := C.atLevel t ht
    let x := fun z : Fin (fan S) × aug t => y z.1 z.2
    invariant (t+1) (A.epoch.term c q) (A.epoch.privatePrograms (rows t ht) c old number q) ∧
    A.RootWidthReads (rows t ht) number c old q (A.widthRoot (frames.pre t ht) (frames.innerStep t ht) c q x)

private theorem transferChoice {α I : Type*} (program : α → Type*) (test : ∀ a : α, program a → I → Prop)
    {a b : ProfileSum α} (h : a=b) (p : ∀ q : b.Index, program (b.term q)) (z : b.Index → I)
    (ok : ∀ q, test (b.term q) (p q) (z q)) :
    ∀ q : a.Index, test (a.term q)
      ((Eq.mpr (congrArg (fun r : ProfileSum α => ∀ q : r.Index, program (r.term q)) h) p) q)
      (z (Equiv.cast (congrArg ProfileSum.Index h) q)) := by
  subst b; exact ok

variable {σ : Type} [Fintype σ] (base : Frame σ (Boundary.OuterWidthPins S start (boundaryShape S start) w 0)) (x : σ → Bool)
    (seed : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0) (old : Site.Programs seed.val.pack.layout)

/-- The output of the complete augmented circuit on each native packed histogram has
exact geometry and both named widths of its actual recursively installed programs. -/
theorem WidthFrames.pack_read (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (n : ℕ) (hn : n ≤ T)
    (q : (packHistory seed C.machine.epoch n).Index) :
    Boundary.WidthReads ((packHistory seed C.machine.epoch n).term q).val
      (C.machine.historyPrivatePrograms rows number seed old n hn q)
      (output frames.steps n hn (repeatLeaf (fan S) base n) x (C.machine.packBits seed n hn q)) := by
  let read t (a : admitted t) (p : Site.Programs a.val.pack.layout) (y : aug t → Bool) :=
    invariant t a p ∧ Boundary.WidthReads a.val p y
  apply (C.machine.private_pack_output seed frames.steps rows number read base x old startRead ?_ n hn q).2
  intro t ht c programs y childRead
  let E := C.machine t ht
  let test (a : admitted (t+1)) (p : Site.Programs a.val.pack.layout) (g : guesses t → Bool) :=
    read (t+1) a p (fun j => (frames.steps t ht).eval (Sum.elim (fun z => y z.1 z.2) g) (.inl j))
  have hlocal (j : E.F.Hist (E.run c).flat) :
      test (E.term c j) (E.privatePrograms (rows t ht) c programs number j) ((E.run c).word E.room j) := by
    obtain ⟨inv,root⟩ := ok t ht c programs y childRead j
    exact ⟨inv,(C.atLevel t ht).widthStep_read (frames.pre t ht) (frames.innerStep t ht) (rows t ht) number c
      programs j (fun z => y z.1 z.2) (fun i => (childRead i).2) root⟩
  have he : C.machine.epoch t c = E.choice c := dite_eq_left ht
  exact transferChoice (fun a : admitted (t+1) => Site.Programs a.val.pack.layout) test he
    (E.privatePrograms (rows t ht) c programs number) ((E.run c).word E.room) hlocal

/-- In the flattened terminal network the same site directory indexes the work and complete
extent of the true terminal program at each host, and every vacant word is zero. -/
theorem WidthFrames.terminal_read
    (startRead : invariant 0 seed old ∧ Boundary.WidthReads seed.val old (base.eval x))
    (ok : frames.InnerReads rows number invariant) (q : (packHistory seed C.machine.epoch T).Index) :
    let a := ((packHistory seed C.machine.epoch T).term q).val
    let y := output frames.steps T le_rfl (repeatLeaf (fan S) base T) x (C.machine.packBits seed T le_rfl q)
    y ∘ Sum.inl = a.words ∧ ∀ b, WorkWords.Covers a.rows.flatten.site
      (fun v => let p := (C.machine.terminalPrivatePrograms rows number seed old q v).program
                if b then p.size else p.work) (assignedColumn b) y := by
  let h := frames.pack_read rows number invariant base x seed old startRead ok T le_rfl q
  exact ⟨h.geometry,h.covers⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end
