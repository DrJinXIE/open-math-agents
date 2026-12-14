-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Fused.W0049
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.PackedRoutedBirthCompilerRows
import OAI.Fused.W0026b
import OAI.Fused.W0041
import OAI.Fused.B0375x0
import OAI.Fused.W0055
import OAI.Fused.W0056
import OAI.Fused.W0044
import OAI.Fused.W0016
import OAI.Fused.W0031
import OAI.Fused.W0036
import OAI.Fused.B0254
import OAI.Fused.W0043

-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
section
/-! # Compiler row bounds after physical cable subdivision

Retaining an old site adds only equality rows. Each newly born interior site
has one equality row and empty box storage. Hence subdividing the actual cables
preserves the two fixed template bounds independently of the hop count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse Shortening
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np) {K : Type*} [Field K] {k : ℕ} (e : PaidIdentity K D k)

/-- The original program keeps its one-copy tables and gains only bounded
equality rows when its physical incidence words move to the selected hops. -/
theorem originalProgram_compilerRows (v : N.Site) (s : Site) (h : s.CompilerRows e) :
    (originalProgram N routes v oldID newID portID s).CompilerRows e :=
  ⟨s.schema_retain h.1 _ _,s.rowBound_retain h.2.1 (by omega) _ _,h.2.2.retain _ _⟩

/-- A newly inserted relay has exactly one equality row, including on a
zero-width cable, and its one-copy table list is empty. -/
theorem relaySite_compilerRows (j : (a : N.Edge) × Fin (routes.interior a)) :
    (relaySite N routes newID portID j).CompilerRows e := by
  apply Site.CompilerRows.of_initial
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨trivial,trivial⟩
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact Nat.le_refl 9
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

/-- The actual subdivided program at every physical site satisfies the same
invariant as the program on the original cable network. -/
theorem subdividePrivatePrograms_compilerRows (prior : Site.Programs N)
    (h : ∀ v, (prior v).program.CompilerRows e) (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.CompilerRows e := by
  cases z with
  | inl v => exact originalProgram_compilerRows N routes oldID newID portID e v _ (h v)
  | inr j => exact relaySite_compilerRows N routes newID portID e j

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedBornCompilerFields
section
/-! # Compiler fields of the physical prewired batch at the initial history

Every emitted seed uses its selected Boolean verifier, actual Cayley cables
and grouped external lanes. The published one-copy box capacity bounds every
relative field independently of the number of copies or the global ID range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedFieldsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

set_option maxHeartbeats 2000000 in
/-- The genuine initial program satisfies the complete compiler invariant at any
relative scale containing its eight-row Boolean tables and public one-copy
capacity. Its private input includes the actual report suffix and every zero row. -/
theorem seedBorn_compilerFields (copies V U : ℕ) (h8 : 8 ≤ V) (room : K₀ ≤ V) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e V U := by
  have tri := W.routedFine_trivalent position
  have extent := W.seedBorn_room position c
  have relative : 3*S₀ + incoming (W.seedGrouped position) c + S₀ ≤ V :=
    ((Nat.le_add_left _ _).trans extent).trans room
  refine ⟨born_compilerRows (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ e tri,?_⟩
  exact born_splitFields (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ V U
    (fun v => ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)) h8
    (W.seed_stride_le position c) (W.seed_sites_le position c) relative

/-- The published seed capacity, enlarged only to accommodate an eight-entry
gate, gives the invariant without a field-size assumption on the caller. -/
theorem seedBorn_compilerFields_canonical (copies U : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e (max 8 K₀) U :=
  W.seedBorn_compilerFields position code siteID edgeID portID channelID groupID c e copies (max 8 K₀) U
    (le_max_left ..) (le_max_right ..)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignedSeedGuards
section
/-! # Guard conditions at the actual original signed verifier banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedGuardDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

/-- The actual sparse original-site program is local and has only relative
box operands; the finite addresses in the cell can therefore be relocated. -/
theorem seedBorn_guard (copies : ℕ) :
    let a := W.seedBorn position code siteID edgeID portID channelID groupID c copies
    a.Local ∧ a.RelativeBoxes := by
  intro a
  constructor
  · exact born_local (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ (3*S₀) S₀ copies
      (W.seed_stride_le position c) (W.seedSlab position code siteID edgeID portID c).reportFits
  · exact born_relative (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepFragments
section
/-! # Reader operands through the emitted fragments and stable cell buckets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Both the live-fragment writer and the stable cell bucketer retain every physical word below their output arrays. -/
theorem afterFragments_word {w : ℕ} {before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (floor x : ℕ) (low : x<floor)
    (reserved : floor ≤ l.control ∧ floor ≤ l.quads ∧ floor ≤ b.pairs ∧ floor ≤ b.triples ∧ floor ≤ b.cursors) :
    after x=before x := by
  apply Fin.ext
  change readings after x=readings before x
  have across : readings after x=readings middle x := second.other x (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
  rw [across,first,FragmentRows.Layout.image,Function.update_of_ne (by omega : x≠l.control+29),
    Packing.BottomReports.Writer.write_outside _ _ _ _ (.inl (by omega))]

/-- The real fragment emitter updates only quadruples and control-directory slot 29.
The following stable bucketer writes only its three reserved arrays. -/
theorem afterFragments {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ l.control ∧ A.next ≤ l.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors) :
    ReaderKept A entries pins boot pinMem after := by
  apply old.advance
  intro x hx
  exact afterFragments_word l b first second A.next x (hx.below packet index) reserved

end RoutingISA.ReaderKept

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Scalar lower bounds of all later actual write regions, derived from the
single geometry placement above the physical pin arrays. The indirect geometry
controls and the sorted descriptor table have their own addressed placements. -/
theorem Layout.reader_bounds (a : Layout) (A : StartupArena) (team frame offsets control : ℕ)
    (placement : A.next ≤ a.cube.header.header) :
    let t := a.tasks team frame offsets control
    A.next ≤ a.cube.cellBank ∧ A.next ≤ a.cube.stop ∧ A.next ≤ a.fragments.quads ∧
    A.next ≤ a.fragments.pairs ∧ A.next ≤ a.fragments.triples ∧ A.next ≤ a.fragments.cursors ∧
    A.next ≤ a.fragments.external ∧ A.next ≤ a.fragments.counts ∧ A.next ≤ a.before.start ∧
    A.next ≤ a.before.merged ∧ A.next ≤ t.calls ∧ A.next ≤ t.tasks ∧ A.next ≤ a.after.start := by
  intro t
  have upper := a.cube.group_order
  have bounds := a.cube.writer_order
  have pc : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
  have cc : a.cube.cellBank ≤ a.cube.stop := Nat.le_add_right ..
  have fg : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have orderF : a.fragments.start ≤ a.fragments.quads ∧ a.fragments.quads ≤ a.fragments.pairs ∧
      a.fragments.pairs ≤ a.fragments.triples ∧ a.fragments.triples ≤ a.fragments.cursors ∧
      a.fragments.cursors ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.counts :=
    ⟨le_rfl,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩
  have countEnd : a.fragments.counts ≤ a.before.start := by
    change a.fragments.counts ≤ a.fragments.counts+a.fragments.cells+1; omega
  have mb : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  obtain ⟨calls,tasks,endAt,_⟩ := a.task_bounds team frame offsets control
  change a.before.merged ≤ t.calls at calls
  change a.before.merged ≤ t.tasks at tasks
  have ac : t.calls ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepArguments
section
/-! # Every true argument-building stage of the signed machine preserves the residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyCellReports
open CellPacket.Supplement.Batch

/-- From the report return to the end of all private calls. The intermediate
states are the native fragment and bucket output, compact task publication,
supplemental patch, sparse exterior encoding and typed serialization. -/
theorem afterArguments {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {boot pinMem before emitted bucketed tasksAt encoded : Memory w}
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (placedFragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧
      A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (p : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fit : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((p c).parts.length+3))
    (frame : rows.frame=A.frame)
    (placedTasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (placedExterior : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    (typed : ℕ → TypedBatch.Task) (arena : rows.toLayout.Arenas (readings bucketed) w typed)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) p geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written l owned (readings patched) l.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        ReaderKept A entries pins boot pinMem final := by
  intro expanded count patched sparse s es t final calls
  have bucketKeep := afterFragments frags b emit bucket old packet index placedFragments
  have supKeep := afterSupplement rows bucketed tasksAt p geom extra fit taskImage span bucketKeep frame packet index placedTasks
  have exteriorKeep := afterSparse l owned sparse supKeep packet index placedExterior
  exact afterTypedCalls rows.toLayout (readings bucketed) arena calls exteriorKeep packet index placedTasks.1

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoom
section
/-! # Addresses of all original signed header reads in the physical startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalTallyRAM DiagonalTallyAllocation DiagonalResidueRAM

variable {reserve axes groups cap width w : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)

/-- The subtotal array begins after the positive bit, padded profile and the
actual upper-triangle spelling of the declaration. -/
def rawAddress (A : StartupArena) (reserve axes groups cap : ℕ) : ℕ :=
  A.broadcastBase+1+reserve+Cube.DeclarationBits.length axes groups cap

local notation "raw" => rawAddress A reserve axes groups cap

/-- The last subtotal bit is strictly before the first private pin position.
The sparse signed program may therefore replay the same bits through every
choice of pins and every later cell preparation. -/
theorem rawAddress_room (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    A.frame+112 ≤ raw ∧ raw+l.cube.teams*l.dim*width=A.ibase ∧ A.ibase ≤ A.next := by
  refine ⟨?_,?_,?_⟩
  · unfold rawAddress StartupArena.broadcastBase StartupArena.dense; omega
  · rw [StartupArena.ibase,exactWidth]
    unfold rawAddress PositiveFields.width; omega
  · unfold StartupArena.next StartupArena.hbase; omega

/-- The chosen fixed address and physical word ceiling suffice for every numerical
room condition of the genuine parsed-claim suffix, for all legal operand counts. -/
theorem finishSeedRoom {u v k : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (placement : A.next ≤ l.cube.header.header) (endFit : l.endAddress w u v k<2^w) :
    A.frame+101<l.after.start ∧ A.frame+45 ≤ raw ∧ raw+l.cube.teams*l.dim*width ≤ l.after.start ∧
    l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+l.dim*w<2^w ∧
    l.dim<2^w ∧ l.after.localBase<2^w ∧ raw<2^w := by
  obtain ⟨low,last,pins⟩ := rawAddress_room l A exactWidth
  have high := (l.reader_bounds A 0 A.frame 0 0 placement).2.2.2.2.2.2.2.2.2.2.2.2
  have lower : l.after.start ≤ l.after.localBase := by
    have fresh : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact fresh.trans (Nat.le_add_right ..)
  unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits at endFit
  omega

/-- All header-seed reads are on the low side of every later public workspace. -/
theorem seedRead_before_pins {x : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (read : headerSeedRead A.frame raw (l.cube.teams*l.dim*width) x) : x<A.ibase := by
  obtain ⟨low,last,_⟩ := rawAddress_room l A exactWidth
  exact headerSeedRead_below read (by omega) last.le

/-- The private pin choice affects only the row and column banks after the
subtotal bit interval, including the saved pin position for every physical lane. -/
theorem HeaderSeed.afterPins {pub : Arg → Word w} {team : ℕ} {m : Memory w} {pins : Pins.Layout}
    (chosen : ℕ → Bool) (seed : HeaderSeed l p pub raw team m)
    (frame : (pub 0).val=A.frame) (ibase : pins.ibase=A.ibase) (hbase : pins.hbase=A.hbase)
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    HeaderSeed l p pub raw team (Pins.preparedMemory pins chosen m pins.count) := by
  apply seed.transfer
  intro x read
  have before := seedRead_before_pins l A exactWidth (frame ▸ read)
  apply Pins.preparedMemory_other
  · intro i _; rw [ibase]; omega
  · intro i _ _; rw [hbase]; unfold StartupArena.hbase; omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderReplay
section
/-! # Retaining the parsed subtotal array through real cell argument preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube
open DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator CellPacket.Supplement.Batch

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local notation "raw" => rawAddress A reserve axes groups cap
local notation "seed" => HeaderSeed l p pub raw team

include frame size

/-- The four physical open stages retain the parsed tally from the output of the
owned vertex scan. Their only earlier write is the count of the compact cell list. -/
theorem HeaderSeed.afterControls (H : OpenSuffix.Inputs) {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (old : seed m) (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt)
    (host : let h := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < h.count,∀ side,h.Owned (readings m) i side → A.next ≤ h.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterControls_word H ready run A.next x ((seedRead_before_pins l A size hx).trans_le next)
    (frame ▸ headerSeedRead_other hx lower (j:=90) (by decide) (by decide)) host tables

/-- Realized dynamic cell reports retain the common subtotal words and boot
addresses while they publish the new sparse descriptor count. -/
theorem HeaderSeed.afterReports {banks : CellBanks.Layout} {layout : ReportLayout} {cs : List (ReportCell layout)}
    {q : ReportCursor} {m mt : Memory w} (old : seed m) (alloc : ReportAllocation l.before l.after banks layout cs q)
    (image : readings mt=applyWrites (readings m) (prepareWrites cs q)) (head : layout.frame=A.frame)
    (placed : A.next ≤ banks.bankStart) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterReports_word alloc image x ((seedRead_before_pins l A size hx).trans_le (next.trans placed))
    (head ▸ headerSeedRead_other hx lower (j:=35) (by decide) (by decide))

/-- The complete executed argument preparation and private calls retain the
signed boot words and the originally transmitted claim. No report address is
inferred from the sparse exterior subsequently passed to the private cell. -/
theorem HeaderSeed.afterArguments {before emitted bucketed tasksAt encoded : Memory w} (old : seed before)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (fragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (packet : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((packet c).parts.length+3))
    (head : rows.frame=A.frame)
    (tasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (ext : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (exterior : A.next ≤ ext.compact ∧ A.next ≤ ext.tasks ∧ A.next ≤ ext.counts)
    (typed : ℕ → TypedBatch.Task) (ar : rows.toLayout.Arenas (readings bucketed) w typed)
    {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) packet geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written ext owned (readings patched) ext.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        seed final := by
  intro expanded count patched compact s es t final calls
  apply old.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have low := (seedRead_before_pins l A size hx).trans_le next
  have apart := headerSeedRead_other hx lower (j:=90) (by decide) (by decide)
  exact (ReaderKept.afterTypedCalls_word rows.toLayout (readings bucketed) ar calls x (low.trans_le tasks.1)).trans
    ((ReaderKept.afterSparse_word ext owned compact A.next x low exterior).trans
      ((ReaderKept.afterSupplement_word rows bucketed tasksAt packet geom extra room taskImage span A.next x low
        (head ▸ apart) tasks).trans (ReaderKept.afterFragments_word frags b emit bucket A.next x low fragments)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoute
section
/-! # The parsed signed claim at the genuine route and owned traversal return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots JointHeader SignedTaskArena
open private detOfUnsigned from OAI.Fused.B0323x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
variable {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
variable {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
variable {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
  Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {count : ℕ}

set_option maxRecDepth 9000 in
/-- The original parsed header lies below all packet banks. Every genuine route,
fixed table installation and owned traversal preserves each of its physical words
except the two published frame counts. -/
theorem SharedWriters.returned_header_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (lo : x<sa.cube.header.header)
    (shared : x≠(F.pub u 0).val+13) (owned : x≠(F.pub u 0).val+46) :
    readings (F.output u) x=src u x := by
  have setup := writer.owned_setup symbols handoff receipt u
  let frame := CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  let base := CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  obtain ⟨_,installed⟩ := handoff.install u
  have install := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
    frame base sa.id (handoff.fits u) (handoff.fields u)
  have image := ((install.asTest (detOfUnsigned _ (CubeConstants.install_unsigned sa.id).1)).sound installed).2
  have below : x<sa.cube.stop := by
    obtain ⟨_,_,_,publicBase,pair,cell⟩ := sa.cube.separated
    have primary := sa.cube.group_order.1
    omega
  have kept := ReaderKept.afterOwned_word sa.cube template sa.id image setup (F.path u) x ⟨by omega,below⟩ owned
  have old := writer.returned_static sa.cube (readings (H u).pub 0) count (handoff.table u) u x
    (lo.trans_le (Evaluator.secondary_le_records sa.cube)) (by rw [handoff.frame]; simpa only [handoff.pub,readings] using shared)
  exact (congrArg Fin.val kept).trans old

/-- On the positive branch the original arbitrary parsed claim, the descriptor
pointer and machine width all survive into the recovered owned return. -/
theorem SharedWriters.returned_header_seed {reserve axes groups cap width : ℕ}
    (A : StartupArena) (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (prior : Memory w) (frame : (F.pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width reserve axes groups cap sa.cube.teams sa.dim width)
    (position : A.next ≤ sa.cube.header.header) :
    let raw := rawAddress A reserve axes groups cap
    HeaderSeed sa p (F.pub u) raw u.val prior →
    (∀ x,headerSeedRead A.frame raw (sa.cube.teams*sa.dim*width) x → src u x=readings prior x) →
    HeaderSeed sa p (F.pub u) raw u.val (F.output u) := by
  intro raw seed before
  apply seed.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,endPins⟩ := rawAddress_room sa A size
  have under := (seedRead_before_pins sa A size hx).trans_le (endPins.trans position)
  exact Fin.ext ((writer.returned_header_word sa symbols handoff receipt u x under
    (frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide))
    (frame ▸ headerSeedRead_other hx lower (j:=46) (by decide) (by decide))).trans (before x hx))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepActual
section
/-! # Recovering reader words from actual returns and length-only allocation bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation DiagonalTallyRAM

/-- Any real pin return initiates the four-region preservation theorem, including
when the team has no guesses. The guess is recovered from the physical run. -/
theorem of_pin_return {w : ℕ} (A : StartupArena) (l : Pins.Layout) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (boot : Memory w) (bank : Bank w) (p : Pins.Return pub mac bank boot)
    (frame : Pins.Frame l (readings pub) (readings boot)) (frameFit : readings pub 0+24 < 2^w)
    (teams : 0 < l.teams) (stride : l.stride < 2^w) (count : l.count < 2^w)
    (width : l.width ≤ l.count) (fit : Pins.LoopFits w l)
    (entries pins : ℕ) (packet : entries*w ≤ A.copied) (row : l.ibase=A.ibase) (col : l.hbase=A.hbase) :
    ReaderKept A entries pins boot p.val.2.2 p.val.2.2 := by
  obtain ⟨E,eff⟩ := Pins.preparePins_exact l pub mac boot bank frame frameFit teams stride count width fit
  obtain ⟨bits,rfl⟩ := E.surjective p
  rw [(eff bits).2.2.2.2]
  exact of_prepared A l (Pins.extendGuess bits) boot entries pins packet row col

/-- The actual length-only fragment arena is placed above the reader's full pin
arrays, and the only low indirect store uses the geometric controls. Thus every
return of the linked row emitter and stable bucketer retains the reader image. -/
theorem after_fragment_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (l : SignedTaskArena.Layout) (ctl u v k : ℕ) :
    let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
    f.Fits w (readings m) → readings m (readings pub 0+92)=ctl →
    (∀ i : Fin 37, readings m (ctl+i.val)=l.controls i.val) → readings pub 0+112 ≤ ctl →
    ctl+37 ≤ l.fragments.quads → f.host.count=l.cube.cables →
    readings m (readings pub 0+9) ≤ l.cube.maxRows → readings m (readings pub 0+11)=l.cube.cells →
    l.endAddress w u v k < 2^w → A.next ≤ l.cube.header.header → A.next ≤ ctl →
    entries*w ≤ A.copied → pins ≤ A.count →
    ∀ {boot pinMem es t mt}, ReaderKept A entries pins boot pinMem m →
      Runs pub mac FragmentRows.emitBucket r m es t mt → ReaderKept A entries pins boot pinMem mt := by
  intro f fit ptr words low below cables raw cells hi placed ctrl packet index boot pinMem es t mt kept run
  obtain ⟨_,_,_,rr,_,_,s,middle,_,first,_,result⟩ := FragmentRows.emitBucket_run pub mac r m l ctl u v k fit ptr words
    low below cables raw cells hi
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) rr
  have all := l.reader_bounds A 0 (pub 0).val 0 ctl placed
  have control : f.control=ctl := ptr
  have quads : f.quads=l.fragments.quads := by
    change readings m (readings m (readings pub 0+92)+28)=l.fragments.quads
    rw [ptr]
    exact words ⟨28,by decide⟩
  apply afterFragments f _ first result kept packet index
  exact ⟨control ▸ ctrl,quads ▸ all.2.2.1,all.2.2.2.1,all.2.2.2.2.1,all.2.2.2.2.2.1⟩

/-- All returns of the complete sparse external compression code preserve the
original reader words, with no condition on their values. -/
theorem after_sparse_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {boot pinMem : Memory w} (r : Bank w) (m : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (frame : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frameFit : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    {es t mt} (path : Runs pub mac SparseExterior.prepare r m es t mt) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨_,_,_,canonical,_,image,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) r m l owned frame loaded
    frameFit header initial safe
  obtain ⟨_,_,rfl⟩ := path.unique_of_deterministic (by decide) canonical
  exact afterSparse l owned image old packet index room

/-- The genuine signed subtotal suffix uses a reached, count-dependent record
interval, while the reader's original fields lie below the entire reservation
for all legal counts. This uses only the public geometry floor and the occupied
count bound to discharge the two lower-address requirements. -/
theorem after_finish {w : ℕ} (A : StartupArena) (entries pins : ℕ) (l : SignedTaskArena.Layout)
    (raw dim teams team width : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List DiagonalTallyMaterialize.Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < l.after.start, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput (l.after.arenaFor os.length raw dim teams team width) pub mu os xs l.after.descriptors)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (placement : A.next ≤ l.cube.header.header) (capacity : os.length ≤ l.after.bound.operands)
    (before : ReaderKept A entries pins boot pinMem m) : ReaderKept A entries pins boot pinMem mt := by
  have bounds := l.reader_bounds A team (pub 0).val 0 0 placement
  have reserve : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
  have fit := l.after.arena_lower capacity raw dim teams team width
  exact signedFinish_readerKept A entries pins pub mac _ s u boot pinMem m mu earlier os xs _ l.after.start
    prepared selected input run frame packet index ⟨by omega,by omega⟩ before

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderWriters
section
/-! # The original signed header on the shared writer’s physical input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA.Evaluator RoutingISA.Transmission

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local notation "raw" => rawAddress A reserve axes groups cap
local notation "seed" => HeaderSeed l p pub raw team

include frame size in
/-- Reconstruction, private slot placement, and the actual demand-directory
publication preserve the previously copied claim in the post-pin image. -/
theorem HeaderSeed.afterEpochs {o : ℕ} {s t : Bank w} {pinMem : Memory w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (input : seed pinMem)
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s pinMem fresh dest clock out es t geom)
    (placement : PrivatePlacement.Layout) (image : placement.Image (readings geom) placement.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row)
    (low : A.next ≤ fresh ∧ A.next ≤ placement.raw ∧ A.next ≤ placement.scratch ∧ A.next ≤ base) :
    seed (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  exact ReaderKept.afterEpochs_word geometry placement image base rows A.next x low
    ((seedRead_before_pins l A size hx).trans_le next) (frame ▸ headerSeedRead_other hx lower (j:=9) (by decide) (by decide))

include frame size in
/-- From the actual public schedule return, the genuine shared-row writer’s input
contains the same parsed fields and reference operands as the original geometry. -/
theorem HeaderSeed.sharedInput {R : ℕ} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration l.cube.n l.cube.header.d} {group : Fin l.cube.header.d → Fin (R+1)} {pins : Pins.Layout}
    {s t : Bank w} {mem mt : Memory w} {es}
    (H : WriterHistory l.cube.n (Tally.selectorWidth l.cube.n l.cube.K l.cube.h) pub mac s mem es t mt)
    (cert : ReturnedWriters l.cube D pp lp owner decl group pins H) (input : seed mem)
    (placed : A.next ≤ l.cube.header.header) : seed H.sharedInput := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have primary := (seedRead_before_pins l A size hx).trans_le (next.trans placed)
  have ne : x≠(pub 0).val+13 := frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide)
  have data : x<(DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    cert.emission.demand.records ▸ primary.trans_le (secondary_le_records l.cube)
  rw [H.dataImage cert.emission.demand.ready,DataWriter.publish,Function.update_of_ne ne,
    Directory.ISA.putWords_outside _ _ _ _ (.inl data)]
  exact cert.low x primary

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderFinish
section
/-! # Addressed reader sources on the chosen positive team's native finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube SignedTaskArena
open TeamContraction.ProcessorSlots DiagonalTallyRAM DiagonalTallyMaterialize DiagonalResidueRAM
open scoped BigOperators

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- From the supplied records and their local subtotal, the actual positive
team's chosen returning bank keeps the original reader operands and contains
the global sums of the same physical rows. The suffix has no guess tape. -/
theorem reader_finish (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (entryCount pins raw d teams team width : ℕ)
    (os : List Operand) (rows : Fin teams → Fin d → ℕ)
    (bank : Bank w) (selected : Memory w) (events : List (TeamRAM.Event w))
    (pd : l.dim=d) (pt : l.cube.teams=teams) :
    let mac := install gen n S.routines
    let r := cellBank S.pub mac p.2.val.2.1 p.2.val.2.2
    let ar := l.after.arenaFor os.length raw d teams team width
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      r p.2.val.2.2 events bank selected →
    (∀ k < l.after.start, k ≠ (S.pub 0).val+35 → selected k=p.2.val.2.2 k) →
    ∀ input : AlignedAllocationInput ar S.pub selected os (broadcast width rows) l.after.descriptors,
    (∀ c : Fin d, ar.localRow os c.val=rows ⟨team,input.fit.team⟩ c) →
    (∀ i c, rows i c<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    (S.pub 0).val=A.frame → entryCount*w ≤ A.copied → pins ≤ A.count →
    A.next ≤ l.cube.header.header → os.length ≤ l.after.bound.operands →
    ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
      ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 (S.finish p ok).val.2.2 ∧
      ∀ c : Fin d,∀ j<w, (S.finish p ok).val.2.2 (l.tallyBits+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  intro mac r ar prep keep input localCounts rowFit sumFit frame packet ix geom cap before
  obtain ⟨es,t,mt,run,_,_,sum⟩ := signedFinish_runs ar S.pub mac r bank p.2.val.2.2 selected events
    os l.after.descriptors (traceCost events) rows prep le_rfl input localCounts rowFit sumFit
  have saved := ReaderKept.after_finish A entryCount pins l raw d teams team width S.pub mac
    r bank S.memory (S.pins p.1).val.2.2 p.2.val.2.2 selected events os (broadcast width rows)
    prep keep input run frame packet ix geom cap before
  rw [(S.finish_matches p ok run).2.2]
  refine ⟨saved,?_⟩
  have dst : (ar.bitFrame w).dst=l.tallyBits := by
    simpa only [pd,pt] using l.tallyBits_actual cap raw team width w
  intro c j hj
  rw [←dst]
  exact sum c j hj

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI
end
