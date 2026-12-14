-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0112
import OAI.Fused.W0121
import OAI.Fused.W0080
import OAI.Fused.W0115
import OAI.Fused.B0378x0
import OAI.Fused.W0111
import OAI.Fused.W0113
import OAI.Fused.W0078
import OAI.Fused.W0059
import OAI.Fused.B0364
import OAI.Fused.W0119
import OAI.Fused.W0100
import OAI.Fused.W0109p1
import OAI.Fused.W0122

-- SOURCE OAI.Computability.BorderVNP.PackedBankTerminalSiteCaps
section
/-! # The three terminal compiler bounds from a selected machine's bottom programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Inherited PhysicalEpochs EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) (bottom : Admissible
      (Boundary.Good (S := S) (start := start) (bits := bits) (shape := boundaryShape S start) (w := w) budget) 0)
    (base : Site.Programs bottom.val.pack.layout)

/-- The selected terminal compiler has a small public load, a separate full stored
load and a local scalar limit on every actual site. -/
theorem Compiled.terminalCompilerCaps (hm : 0 < m) (Bpub Bfull U₀ : ℕ)
    (pub : SiteCap bottom.val.route base.bankFields false Bpub)
    (full : SiteCap bottom.val.route base.fullFields true Bfull)
    (scalar : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size))) (q : (packHistory bottom C.machine.epoch T).Index)
    (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) :
    let state := ((packHistory bottom C.machine.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := C.machine.terminalPrivatePrograms (C.privateSiteRows leaf seeds) number bottom base q
    let owner := fun v => code (reduceMove (depth S start T) (state.route.origin v))
    let L := S.publicProgramFactor^T*Bfull
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    1+FinalCell.publicLoad N owner (fun v => (pr v).program) c ≤ S.publicProgramFactor^T*Bpub ∧
    (∀ ex, 1+localRecords N ex (fun v => (pr v).program.staticNodes) (fun v => (pr v).program.expandedLoad)
      (fun v => owner v=c) ≤ L) ∧
    ∀ v, (pr v).program.ScalarBound (max U₀ (coeff*(L+1))) := by
  intro state N pr owner L coeff
  have expanded : SiteCap bottom.val.route base.bankFields true Bfull := by
    intro tile
    have fit := bankRecords_le bottom.val.pack.layout base base.fullFields true (fun v => ⟨(base v).program.publicNodes_le_staticNodes,le_rfl⟩)
      (fun v => reduceMove (depth S start 0) (bottom.val.route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (full tile)
  exact ⟨C.machine.terminalPrivatePrograms_publicLoad (C.privateSiteRows leaf seeds) number bottom base Bpub pub q code c,
    fun ex => C.machine.terminalPrivatePrograms_fullLoad (C.privateSiteRows leaf seeds) number bottom base Bfull full q code c ex,
    C.terminalPrivatePrograms_localScalars_of_extent leaf seeds number bottom base hm Bfull U₀ expanded scalar q⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReachedSparseInputs
section
/-! # Sparse packet submission on the exact reached public preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock CellMacro.Generator
open CellDispatch CellPacket CellSparse
open scoped Classical

variable {R n w axes b h K s : ℕ} (id : TableEntry axes b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) {u : Fin (R+1)} (p : (U u).Prefix id)

local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "v" => visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv (U u).pub mac
  (v).reports.val.2.1 (v).reports.val.2.2).symm (v).arguments

/-- The patched memory and returned typed arguments are those of the
genuine preparation; both the originating logical row and its physical
compressed bits survive relocation along the stated native return. -/
theorem source_of_launched {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload := by
  change built=sparseMemory id U p at address
  subst built
  let data : SparseSource id U p := ⟨arg,decoded⟩
  exact ⟨data,rows,bits⟩

/-- The ownership, allocation, and sparse operand facts of the issued
native task survive the same memory identification. The clock can therefore
be checked on the very source used to reconstruct the private cell. -/
theorem source_of_recorded_launch {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    {Site : Type} (arena : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (places : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : ProducedRoster arena l raw places geometry extra arg)
    (saved : (m : Memory w) → SparseCallInput (U u).pub m → Prop) (more : saved built arg) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload ∧
      ProducedRoster arena l raw places geometry extra data.source ∧ saved _ data.source := by
  change built=sparseMemory id U p at address
  subst built
  exact ⟨⟨arg,decoded⟩,rows,bits,roster,more⟩

/-- The suffix returned by the real argument patch ends at precisely the
final state of the positive prefix, even if that prefix's subsequent
private checks or reader entry reject. -/
theorem argument_returned_state : (v).arguments.val.2 = p.2.val.2 := by
  let F := SignedPrep.visitsEquiv id (U u).pub mac ((U u).pins p.1).val.2.1 ((U u).pins p.1).val.2.2
  calc
    _ = (F (F.symm p.2)).val.2 := (SignedPrep.visitsEquiv_outState id (U u).pub mac (v)).symm
    _ = _ := congrArg (fun z => z.val.2) (F.apply_symm_apply p.2)

/-- The same sparse physical submission already yields generated private
cells on the terminal prefix memory. The canonical report and sparse-word
readbacks are available before any independent private bank is selected. -/
theorem submitted_source_and_calls {built : Memory w} {bank : Bank w}
    (address : built=(stages).2.1.val.2.2) (arg : SparseCallInput (U u).pub built)
    (decoded : SparseArgumentCells n arg) (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    (last : Returns (.block [Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) (U u).pub mac bank built)
    (returned : last.val.2=(v).arguments.val.2)
    (generated : ∃ c : GeneratedCells SparseExterior.driver n (U u).pub last.val.2.2,
      c.cell=input ∧ c.payload=decoded.rows.payload) :
    (∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload) ∧
    ∃ c : GeneratedCells SparseExterior.driver n (U u).pub p.2.val.2.2,
      c.cell=input ∧ c.payload=payload := by
  refine ⟨source_of_launched id U p address arg decoded input payload rows bits,?_⟩
  have ending := congrArg Prod.snd (returned.trans (argument_returned_state id U p))
  rw [←ending]
  obtain ⟨c,read,raw⟩ := generated
  exact ⟨c,read,raw.trans bits⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrefixSparseLauncher
section
/-! # The actual signed sparse task launcher at a returning native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1600000 in
/-- Submit the padded geometry, immutable typed rows, source segments and
reported bits at the actual argument cut. The very same submission certifies
the source roster used by the per-team clock and the cells inspected at the
final byte of this public preparation. -/
theorem SparseEmission.launched_on_prefix {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (ownerOrder : ∀ i, (row i).number.val=idx i.val)
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length)
    (description : ℕ)
    (originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description)
    (sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride)
    (stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built)
    (sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride)
    (paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25)
    (address : patch.built=(stages).2.1.val.2.2)
    (last : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac bank patch.built)
    (returned : last.val.2=(visit).arguments.val.2) :
    (∃ data : PinStart.SparseSource id U p, data.logicalAt=logical ∧
      data.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra data.source ∧
      data.source.count=num ∧ data.source.owned=os ∧ data.source.tasks=task ∧
      (∀ i : Fin num, data.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells))) ∧
    ∃ out : GeneratedCells SparseExterior.driver n pub p.2.val.2.2, out.cell=logical ∧
      out.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) := by
  obtain ⟨arg,decoded,inputs,bytes,roster,len,owners,tasks,here,runs⟩ :=
    e.signed_call_input mac bank patch row place geo limit fp word controls taskFields ownerOrder rank publicEnd geometry
      description originals sup stored sizes paid
  let saved := fun (m : Memory w) (a : SparseCallInput pub m) =>
    a.count=num ∧ a.owned=os ∧ a.tasks=task ∧ ∀ i : Fin num, a.owned i.val=(row i).owned (fit:=fit) (cells:=cells)
  refine ⟨PinStart.source_of_recorded_launch id U p address arg decoded _ _ inputs bytes a R raw patch.placed patch.geometry
    patch.extra roster saved ⟨len,owners,tasks,here⟩,?_⟩
  obtain ⟨out,localCells,bits,_⟩ := runs last
  have reached := congrArg Prod.snd (returned.trans (PinStart.argument_returned_state id U p))
  rw [←reached]
  exact ⟨out,localCells,bits.trans bytes⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSewnRoster
section
/-! # The actual appended sewing interval rows in the public chronological tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellPacketGeometry.History PackedHistoryCircuit.Normalized.SelectedSchedule Shortening.PublicCapacity
open scoped BigOperators

namespace Sewn

open private tags count from OAI.Fused.B0378x0

/-- Each of the two row shapes contributes once at each allocated interval
ordinal, irrespective of which physical owner is active. -/
theorem schema_scalar_volume (n w : ℕ) :
    (schema n w).rows.length + tagWords (schema n w) = 17*n := by
  have fields (xs : List (Fin n)) :
      (((xs.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum) =
        15*xs.length := by
    induction xs with
    | nil => simp
    | cons i tail ih =>
      change 6+ (9+(((tail.flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum)) =
        15*(tail.length+1)
      omega
  have h := fields (List.finRange n)
  simp only [List.length_finRange] at h
  have rows : (schema n w).rows.length = 2*n := by
    simp [schema,List.length_flatMap,Nat.mul_comm]
  unfold tagWords
  rw [rows]
  change 2*n+(((List.finRange n).flatMap fun i => [(i,false),(i,true)]).map fun r => ((schema n w).tags r).length).sum =
    17*n
  omega

end Sewn

namespace ProgramSchemas

open Crossing Cover Epoch DeckGrid PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal Diagonal.ExternalSew TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Both true sparse schemas consumed by the signed and field packet join:
the complete chosen history followed by its sewn endpoint intervals, then
the final absolute binding rows. The constant is uniform in processor count,
degree of padding and every realized public or private input branch. -/
theorem eventually_sewn_roster {a x : ℕ} (scale : EpochScales S a x) (H : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ≃ (Fin (Fintype.card (Cube D)) → Deck (depth+2)))
        (position : (Fin (Fintype.card (Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin (Fintype.card (Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Cube D))) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount (Fintype.card (Cube D)) depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ H*GridHosts.tileCount (Fintype.card (Cube D)) depth → ∀ cells original live : ℕ,
        let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
        let G := epoch S start w base T
        let shape := boundaryShape S start T
        let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
        let L := FinalTies.tieSchema (shape.edges+4*live) live w
        F.rows.length+tagWords F+L.rows.length+tagWords L ≤
          C*routingRows shape cells original live*(logWidth r n)^2 := by
  obtain ⟨C,accepted⟩ := eventually_seed_roster S scale H
  refine ⟨C+17,?_⟩
  filter_upwards [accepted,eventually_ge_atTop 1] with n fit hn
  intro r hr start depth T w qe qa order position channels groups copies holes h cells original live base G shape F L
  let R := routingRows shape cells original live
  have prior := fit r hr order position channels groups copies holes h cells original live
  change G.schema.rows.length+tagWords G.schema+L.rows.length+tagWords L+_+_ ≤ C*R*(logWidth r n)^2 at prior
  have slots : 2*shape.edges+6*live ≤ R := by unfold R routingRows CellAddressCircuit.count; omega
  have sew := Sewn.schema_scalar_volume (2*shape.edges+6*live) w
  have pow : 1≤(logWidth r n)^2 := Nat.succ_le_of_lt (pow_pos (GeometryAdviceRate.indexWidths hr hn).1 _)
  have newCap := Nat.mul_le_mul_left 17 (slots.trans (Nat.le_mul_of_pos_right R pow))
  dsimp only [F]
  rw [Schema.append_length,Schema.append_words]
  change _ ≤ (C+17)*R*(logWidth r n)^2
  have bound : (C+17)*R*(logWidth r n)^2 = C*R*(logWidth r n)^2+17*(R*(logWidth r n)^2) := by ring
  rw [bound]
  omega

end ProgramSchemas
end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalScheduledSourceRate
section
/-! # Uniform signed packet volume on the calibrated processor grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "q" => Fintype.card (Cube D)

/-- Sparse source words of the *actual* signed terminal including the live
site-sewing interval records, final absolute binding tape, scheduled one-copy
paid/original boxes, transmitted original pointer bank and the spare report
cell. The rectangle uses the genuine transmitted original count. -/
theorem eventually_scheduled_sourceVolume {a x : ℕ} (scale : EpochScales S a x) (holesCap g digitsCap digitsDegree : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let w := 60*logWidth r n
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
        (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies holes : ℕ),
        holes≤holesCap*GridHosts.tileCount q depth → ∀ cells live : ℕ,
        let shape := boundaryShape S start T
        ∀ (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
          (positive : 0<shape.sites) (digits : ℕ), digits≤digitsCap*(logWidth r n)^digitsDegree →
          let base := Format.bottom (Seed.rows n r order position channels groups copies) holes w
          let G := epoch S start w base T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live w
          let boxes := scheduledBoxes dir count number positive
          let report := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=digits) (E:=Fin dir.entries)
          sourceVolume F L boxes report ≤ A*routingRows shape cells dir.entries live*(logWidth r n)^(max 2 digitsDegree) := by
  obtain ⟨A,roster⟩ := eventually_sewn_roster S scale holesCap
  refine ⟨(3+BoxRoster.paidWordLimit e)*(A+4+g*(1+digitsCap)),?_⟩
  filter_upwards [roster,eventually_ge_atTop 1] with n issued hn
  intro r hr start depth T w qe qa order position channels groups copies holes hholes cells live shape
    dir count number positive digits hd base G F L boxes report
  let R := routingRows shape cells dir.entries live
  let H := logWidth r n
  let d := max 2 digitsDegree
  let U := R*H^d
  have pins := issued r hr order position channels groups copies holes hholes cells dir.entries live
  change F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*R*H^2 at pins
  have hh : 1≤H := (GeometryAdviceRate.indexWidths hr hn).1
  have one : 1≤R := by unfold R routingRows; omega
  have sites : shape.sites≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have cs : cells≤R := by unfold R routingRows CellAddressCircuit.count; omega
  have orig : dir.entries≤R := by unfold R routingRows; omega
  have large : R≤U := Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (pow_pos hh _))
  have digitsPower : H^digitsDegree≤H^d := Nat.pow_le_pow_right hh (le_max_right ..)
  have schemaPower : H^2≤H^d := Nat.pow_le_pow_right hh (le_max_left ..)
  have cg : cells*g≤g*U := (Nat.mul_le_mul_right g (cs.trans large)).trans_eq (Nat.mul_comm ..)
  have cd : cells*g*digits ≤ g*digitsCap*U := by
    calc
      _ ≤ (R*g)*(digitsCap*H^digitsDegree) := Nat.mul_le_mul (Nat.mul_le_mul_right g cs) hd
      _ ≤ (R*g)*(digitsCap*H^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ digitsPower)
      _ = _ := by dsimp only [U]; ring
  have charge : 1+shape.sites+cells*(1+g*(1+digits))+F.rows.length+tagWords F+L.rows.length+tagWords L+dir.entries ≤
      (A+4+g*(1+digitsCap))*U := by
    have schema : F.rows.length+tagWords F+L.rows.length+tagWords L ≤ A*U :=
      pins.trans ((Nat.mul_le_mul_left _ schemaPower).trans_eq (by dsimp only [U]; ring))
    nlinarith only [one.trans large,sites.trans large,cs.trans large,orig.trans large,cg,cd,schema]
  exact (scheduledBoxes_sourceVolume (g:=g) (digits:=digits) (C:=cells) dir count number positive F L).trans
    ((Nat.mul_le_mul_left _ charge).trans_eq (by dsimp only [U,R,H,d]; ring))

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedIndexRange
section
/-! # Hardware index limits of the two retained signed packet tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Filter TeamScales Diagonal Packing Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords Shortening.PublicCapacity TerminalCells CellSparse.Packet
open scoped Classical

/-- The row and factor counts of the terminal directory are independent of its
final binding-word width. Early geometry words can stay short when the signed
report and final bindings use the full hardware word. -/
theorem signedSource_width_irrel {R B Orig E : Type} [Fintype E]
    {s C m n : ℕ} (S : Schema R B) (boxes : Fin s → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E)) (u v : ℕ) :
    sourceVolume S (Inherited.FinalTies.tieSchema m n u) boxes rep =
    sourceVolume S (Inherited.FinalTies.tieSchema m n v) boxes rep := rfl

/-- A fixed number of times any polynomial in the logarithmic report width
and the signed rectangle fits an actual native word. The threshold is uniform
in the batch count, including one. -/
theorem eventually_signed_packet_room (A degree E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ rows vol : ℕ, rows ≤ r*n →
      vol ≤ A*rows*(logWidth r n)^degree →
      256*vol+2*rows+1 < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_polynomial_words (256*A+3) (degree+1) E] with n all
  intro r hr rows vol rowCap cap
  let z := r*n+1
  have logFit : logWidth r n ≤ z := by
    rw [public_logWidth]
    apply Nat.clog_le_of_le_pow
    change 2*n*r ≤ 2^(r*n+1)
    rw [pow_succ]
    have h := Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := r*n)).le
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  have room : rows ≤ z := rowCap.trans (Nat.le_succ _)
  have zpos : 1 ≤ z := Nat.succ_pos _
  have grow : z ≤ z^(degree+1) := (Nat.le_mul_of_pos_left _ (Nat.pow_pos zpos)).trans_eq (pow_succ ..).symm
  have volBound : vol ≤ A*z^(degree+1) := cap.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ room)
    (Nat.pow_le_pow_left logFit degree)).trans_eq (by rw [pow_succ]; ring))
  apply lt_of_le_of_lt _ (all r hr)
  change 256*vol+2*rows+1 ≤ (256*A+3)*z^(degree+1)
  have scaled := Nat.mul_le_mul_left 256 volBound
  have remaining := room.trans grow
  have pos := zpos.trans grow
  simp only [Nat.add_mul,Nat.mul_assoc] at scaled ⊢
  omega

/-- The common sparse volume gives all five ordered packet sort depths and
the strict site and row bounds used by the signed index encoders. -/
theorem signedPacket_depths {Row B U V E Orig : Type} [Fintype E] {s C cap W : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin s → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (th : ∀ r, (T.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (room : 256*sourceVolume S T boxes rep < 2^W) :
    let tpl := template S T boxes sh th priv rep
    let l := (roster s S T).length
    s < 2^W ∧ C < 2^W ∧ l < 2^W ∧
    tpl.publicDepth ≤ W ∧ tpl.chunkDepth ≤ W ∧ tpl.recordDepth ≤ W ∧
    Nat.clog 2 (l+(C+1)) ≤ W ∧ Nat.clog 2 ((s+1)+l) ≤ W := by
  intro tpl l
  let volume := sourceVolume S T boxes rep
  have pay : 4*tpl.publicVolume ≤ 2^W := (Nat.mul_le_mul_left 4
    (publicVolume_le_source S T boxes sh th priv rep)).trans (by
      change 4*(64*volume) ≤ 2^W
      change 256*volume < 2^W at room
      omega)
  obtain ⟨pub,chunk,recDepth,clog⟩ := packet_depths tpl pay
  have rows : (s+1)+l ≤ 3*volume ∧ C ≤ volume := by
    dsimp only [l,volume,sourceVolume,roster]
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,List.length_finRange]
    omega
  change 256*volume < 2^W at room
  exact ⟨by omega,by omega,by omega,pub,chunk,recDepth,clog,Nat.clog_le_of_le_pow (by omega)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedHeaderDepth
section
/-! # Actual marked-sort dimensions of the resident original bundle banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open Inherited.FrozenTape CellPacketGeometry.History CellSparse.Packet

/-- The six words of each original bundle are sorted between the initial
and final marker of each cell. Both RAM banks use this common power-of-two
rectangle. -/
def markedDepth (cells originals : ℕ) : ℕ := Nat.clog 2 (cells+6*originals+cells)

/-- The signed scalar volume already pays for every original descriptor and
every cell marker. Thus the real sort depth fits a native index, and both
padded banks together use at most 32 routing rows of words per row. -/
theorem signed_header_depth {Row B U V : Type} {sites cells J g digits native rows : ℕ}
    (S : Schema Row B) (T : Schema U V) (boxes : Fin sites → List (Source.Box (Fin J)))
    (one : 1 ≤ rows) (cs : cells ≤ rows) (js : J ≤ rows)
    (room : 256*sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
      (digits:=digits) (E:=Fin J)) < 2^native) :
    let b := markedDepth cells J
    cells+6*J+cells ≤ 2^b ∧ b ≤ native ∧ 2^b ≤ 16*rows ∧ 2^b+2^b ≤ 32*rows := by
  intro b
  let len := cells+6*J+cells
  let volume := sourceVolume S T boxes (FinalReports.Spare.reports (C:=cells) (g:=g)
    (digits:=digits) (E:=Fin J))
  have counts : len ≤ 8*volume := by
    dsimp only [len,volume]; rw [FinalReports.Spare.sourceVolume_eq]
    simp only [Fintype.card_fin]
    omega
  have padded : 2^b ≤ 16*rows := by
    by_cases empty : len=0
    · change 2^Nat.clog 2 len ≤ _
      simp [empty]; omega
    · exact (TeamSorting.padding_lt_twice (Nat.pos_of_ne_zero empty)).le.trans (by dsimp only [len]; omega)
  have fits : len ≤ 2^native := counts.trans (by change 256*volume < 2^native at room; omega)
  exact ⟨Nat.le_pow_clog (by decide : 1<2) len,Nat.clog_le_of_le_pow fits,padded,by omega⟩

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedSelectedRange
section
/-! # The signed packet's actual two schemas and all its native word fits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch DeckGrid Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.Normalized.EnrichedOuter Diagonal Diagonal.ExternalSew TeamScales Filter
open Cover.AddressCircuit CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- Fixed terminal tag capacity, independent of the length, chart and every
profile of the chronology. It includes the two sewn interval row shapes. -/
noncomputable def signedTagCapacity : ℕ := max 9 (birthTagBound e (0,false))

/-- Both word widths on the selected native signed tape. Its chronological
records retain their short scalar fields; the binding and report tables use
the actual hardware word. The same native capacity fits both anchor sorts
and every level of the ordered packet. -/
theorem eventually_signed_directory_bounds {a x : ℕ} (scale : EpochScales S a x)
    (holesCap g E : ℕ) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let depth := start-1
      let T := epochs scale.τ n
      let log := logWidth r n
      let w := 60*log
      let native := log^(E+2)
      let tiles := CoverScale.sites (Cube D) start
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S start T)
      let live := teams scale.α scale.τ (fan S) n*tiles
      let shape := boundaryShape S start T
      let cap := signedTagCapacity (e := e)
      ∀ {qe qa : ℕ} (order : Fin (GridHosts.tileCount axes depth) ≃ (Fin axes → Deck (depth+2)))
        (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (channels : ((Fin axes → Deck (depth+2)) × Direction axes) ↪ Fin qe)
        (groups : Fin (GridHosts.tileCount axes depth) ↪ Fin qa) (copies holes : ℕ),
        holes ≤ holesCap*GridHosts.tileCount axes depth →
        ∀ (dir : Directory.Layout) (_sites : dir.sites=tiles) (count : dir.entries=(fan S)^T*dir.sites)
          (number : e.Entry → ℕ) (positive : 0<shape.sites),
          let G := epoch S start w (Format.bottom (Seed.rows n r order position channels groups copies) holes w) T
          let F := G.schema.append (Sewn.schema (2*shape.edges+6*live) w)
          let L := FinalTies.tieSchema (shape.edges+4*live) live native
          let boxes := scheduledBoxes dir count number positive
          let rep := FinalReports.Spare.reports (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let priv := FinalReports.Spare.priv (C:=cells) (g:=g) (digits:=native) (E:=Fin dir.entries)
          let rows := routingRows shape cells dir.entries live
          sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) ∧
          (256*sourceVolume F L boxes rep+2*rows+1 < 2^native ∧
            keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧ Nat.clog 2 rows ≤ native ∧
            w ≤ native ∧ cells+1 < 2^w ∧ shape.sites ≤ 2^w) ∧
          (∀ z, F.width z ≤ native) ∧ (∀ z, L.width z ≤ native) ∧
          ∃ sh : ∀ z, (F.tags z).length ≤ cap, ∃ th : ∀ z, (L.tags z).length ≤ cap,
          let tpl := template F L boxes sh th priv rep
          let len := (roster shape.sites F L).length
          shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
          tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
          Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native := by
  obtain ⟨A,source⟩ := eventually_scheduled_sourceVolume S scale holesCap g 1 (E+2)
  refine ⟨A,?_⟩
  filter_upwards [source,eventually_signed_packet_room A (max 2 (E+2)) E,
    eventually_compiled_dimensions S scale,eventually_ge_atTop (2^(360*axes+60))] with n numerator capacity dim hn
  intro r hr start depth T log w native tiles cells live shape cap qe qa order position channels groups copies holes holesBound
    dir siteCount count number positive G F L boxes rep priv rows
  let seed := Seed.rows n r order position channels groups copies
  let base := Format.bottom seed holes w
  have dims := dim r hr
  have rowFit : rows≤r*n := by
    change routingRows shape cells dir.entries live ≤ r*n
    rw [count,siteCount]
    exact dims.2.2.1
  have num := numerator r hr order position channels groups copies holes holesBound cells live dir count number positive
    native (by change native≤1*native; omega)
  have volume : sourceVolume F L boxes rep ≤ A*rows*log^(max 2 (E+2)) := by
    rw [signedSource_width_irrel F boxes rep native w]
    exact num
  have range := capacity r hr rows (sourceVolume F L boxes rep) rowFit volume
  have low : 360*axes+60 ≤ log := by
    change 360*axes+60 ≤ logWidth r n
    rw [public_logWidth,← Nat.clog_pow 2 (360*axes+60) (by decide)]
    exact Nat.clog_mono_right 2 (hn.trans ((Nat.le_mul_of_pos_left n (by decide : 0<2)).trans (Nat.le_mul_of_pos_right _ hr)))
  have maxWidth : (360*axes+60)*log ≤ native :=
    (Nat.mul_le_mul_right log low).trans ((sq log).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have large : w ≤ native := (Nat.mul_le_mul_right log (Nat.le_add_left 60 (360*axes))).trans maxWidth
  have keySize : keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native := dims.2.2.2.1.trans maxWidth
  have logs : Nat.clog 2 rows ≤ native := by
    change Nat.clog 2 (routingRows shape cells dir.entries live) ≤ native
    rw [count,siteCount]
    exact dims.2.2.2.2.2.1.trans maxWidth
  have rowWords : rows+1 < 2^w := by
    have npos : 0 < n := (Nat.two_pow_pos _).trans_le hn
    have rn : r*n+1 ≤ 2*n*r := by nlinarith only [Nat.mul_pos npos hr]
    have boxed : 2*n*r ≤ 2^log := by
      change 2*n*r ≤ 2^logWidth r n
      rw [public_logWidth]
      exact Nat.le_pow_clog (by decide) _
    exact ((Nat.succ_le_succ rowFit).trans (rn.trans boxed)).trans_lt (Nat.pow_lt_pow_right (by decide) (by
      change log < 60*log
      omega))
  have cellsSmall : cells+1 < 2^w := (Nat.succ_le_succ (show cells ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega)).trans_lt rowWords
  have sitesSmall : shape.sites ≤ 2^w := (show shape.sites ≤ rows by
    dsimp only [rows,routingRows,CellAddressCircuit.count]; omega).trans (by omega)
  have h9 : 9 ≤ cap := le_max_left ..
  have initial : base.Bounded cap native := Format.bounded_bottom seed holes w
    (fun v u hu => (Seed.row_fields n r order position channels groups copies v u hu).elim
      (fun h => h.le.trans ((by decide : 5≤9).trans h9)) (fun h => h.le.trans h9)) large
  have prior := (all_bounded S start w h9 (le_max_right ..) large base initial).1 T
  have full := prior.append (Sewn.schema_bounded (2*shape.edges+6*live) w h9 large)
  have fixar (z : FinalTies.Row (shape.edges+4*live) live) : (L.tags z).length ≤ cap := by
    change (List.ofFn Layer.kind).length ≤ cap
    simpa only [List.length_ofFn] using h9
  exact ⟨volume,⟨range,keySize,logs,large,cellsSmall,sitesSmall⟩,full.width,fun _ => le_rfl,full.fields,fixar,
    signedPacket_depths F L boxes full.fields fixar priv rep
      ((Nat.le_add_right (256*sourceVolume F L boxes rep) (2*rows)).trans_lt ((Nat.le_succ _).trans_lt range))⟩

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedProducerCost
section
/-! # Gate counts of the genuine signed terminal packet producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit VPVNP.VerifierNetwork PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t entries : ℕ} {Z H R₀ B : Type}
  [Fintype Z] [Fintype H] [Fintype R₀] [Fintype B]
  (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
  (boxes : Fin s.sites → List (Source.Box (Fin entries))) (entry : Fin entries → Fin s.sites)
  (old : Frame (Z ⊕ H) (Pins R₀ B t)) (valid : Z) (S : Schema R₀ B)
  (arena stride gap desc g digits : ℕ)

/-- Uniform size estimate for the cell addresses, scalar report words and
pointers in a terminal report frame. Both physical scalar field orders use
the same bound. -/
def ReportFieldBound (shape : Shape) (n C entries d k w g digits size : ℕ) : Prop :=
  ∀ R W, 1+CellAddressCircuit.count shape.sites shape.edges n C ≤ R → C+entries+1 ≤ R →
    d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W →
      size ≤ 8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2

variable (fieldSource : Frame (Z ⊕ H) (FinalReports.Spare.Field C g digits (Fin entries) × Fin w))

local notation3 (prettyPrint := false) "feedAny" => feeds (s:=s) F occupied portUsed boxes old fieldSource valid
local notation3 (prettyPrint := false) "feed₀" => feeds (s:=s) F occupied portUsed boxes old
  (SignedFields.liveFrame F boxes entry arena stride gap desc g digits) valid
local notation3 "R₀₀" => 1+CellAddressCircuit.count s.sites s.edges n C+entries+n
local notation3 "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin entries)
local notation3 (prettyPrint := false) "volume₀" => sourceVolume S (FinalTies.tieSchema s.edges n w) boxes report₀

/-- Aggregate gate count for a physical terminal tape with either scalar field order. -/
theorem reportFeeds_size (bound : ReportFieldBound s n C entries d k w g digits fieldSource.size) (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feedAny).history.size+(feedAny).binding.size+(feedAny).table.size+(feedAny).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  let R := R₀₀
  have base : 1+CellAddressCircuit.count s.sites s.edges n C ≤ R := by dsimp only [R]; omega
  have orig : C+entries+1 ≤ R := by dsimp only [R,CellAddressCircuit.count]; omega
  have second : 1+CellAddressCircuit.count s.sites s.edges n C+CellAddressCircuit.count s.sites s.edges n s.sites ≤ 8*R := by
    dsimp only [R,CellAddressCircuit.count]; omega
  have log : Nat.clog 2 (8*R) ≤ W+3 := by
    apply Nat.clog_le_of_le_pow
    have h := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) widths.2.2.2)
    simpa only [pow_add,show (2:ℕ)^3=8 by decide,Nat.mul_comm 8] using Nat.mul_le_mul_left 8 h
  have b := FinalTies.terminalTape_cubic (shape:=s) F occupied portUsed second
    (W:=W+3) ⟨by omega,by omega,by omega,log⟩
  have cube : (W+3+1)^3 ≤ 64*(W+1)^3 := (Nat.pow_le_pow_left (by omega : W+3+1≤4*(W+1)) 3).trans_eq (by ring)
  have b' : (FinalTies.terminalTape (s:=s) F occupied portUsed).size ≤ 9472000*R*(W+1)^3 :=
    b.trans ((Nat.mul_le_mul_left (18500*(8*R)) cube).trans_eq (by ring))
  have tb := TerminalTable.bank_cubic F boxes R W base widths
  have fs := bound R W base orig widths
  have words : C+C*g*digits ≤ volume₀ := by rw [FinalReports.Spare.sourceVolume_eq]; omega
  have per : w*(100*(w+1))≤100*(W+1)^3 := by
    calc
      _ ≤ (W+1)*(100*(W+1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have fields : (C+C*g*digits)*w*(100*(w+1))≤100*volume₀*(W+1)^3 := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm 100] using Nat.mul_le_mul words per
  have rowPositive : 0 < R := by dsimp only [R]; omega
  have pos : 1 ≤ R*(W+1)^3 := Nat.mul_pos rowPositive (pow_pos (Nat.succ_pos W) 3)
  simp only [feeds,lift_size,Frame.select_size]
  change _ ≤ old.size+(10000000*R+100*volume₀)*(W+1)^3
  simp only [Nat.add_mul,Nat.mul_assoc] at b' tb fs fields ⊢
  omega

/-- Signed subtotal frame on the actual live inputs satisfies the packet field bound. -/
theorem signedReportFieldBound : ReportFieldBound s n C entries d k w g digits
    (SignedFields.liveFrame (H:=H) F boxes entry arena stride gap desc g digits).size := by
  intro R L base orig sizes
  simpa only [SignedFields.liveFrame_size] using
    SignedFields.frame_cubic F boxes entry arena stride gap desc g digits R L base orig sizes

/-- Cost of the actual site-key binding table, absolute-address and stable
box prefix scans, original pointers, and real signed subtotal fields. The
shared chronological frame enters exactly once. -/
theorem signedFeeds_size (W : ℕ) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R₀₀≤W) :
    (feed₀).history.size+(feed₀).binding.size+(feed₀).table.size+(feed₀).field.size ≤
      old.size+(10000000*R₀₀+100*volume₀)*(W+1)^3 := by
  exact reportFeeds_size (s:=s) F occupied portUsed boxes old valid S g digits _
    (signedReportFieldBound F boxes entry arena stride gap desc g digits) W widths

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalStagedHistorySource
section
/-! # The real post-sewing chronological source on the final staging bus -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.CellAddressCircuit VPVNP.VerifierNetwork
open private oldWire staged_old from OAI.Fused.W0109p1

variable {Z H Out Γ : Type} [Fintype Z] [Fintype H] [Fintype Out] [Fintype Γ]
    {s w : ℕ} (history : Frame ((Z ⊕ Bool) ⊕ H) Out)

/-- Read the original geometry and the retained history while the same input
also exposes the newly computed post-sewing site extent. -/
noncomputable def stagedHistory : Frame (StagedWires Z s w ⊕ H) Out :=
  history.subst (Frame.initial (Sum.map oldWire id))

@[simp] theorem stagedHistory_size :
    (stagedHistory (s:=s) (w:=w) history).size = history.size := by
  simp [stagedHistory]

/-- The projected chronological bank reads exactly its original shared
inputs on every execution of the actual new-extent computation. -/
theorem stagedHistory_eval {m n C d k : ℕ} (F : Fields s m n C d k w (Z ⊕ Bool))
    (source : Frame Γ (Z ⊕ Bool)) (x : Γ → Bool) (h : H → Bool) :
    (stagedHistory history).eval (Sum.elim ((stagedSource F source).eval x) h) =
      history.eval (Sum.elim (source.eval x) h) := by
  funext o
  simp only [stagedHistory,Frame.subst_eval]
  congr 1
  funext z
  rcases z with z | z
  · exact (Frame.initial_eval ..).trans (staged_old F source x z)
  · exact Frame.initial_eval ..

end PackedHistoryCircuit.TerminalCells

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.TerminalCells

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- The actual history input for the signed packet on the staged bus. Both
the old-cable and team/tile operands have already been included in this bound. -/
theorem staged_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    let old := Sewn.terminalHistory (Geo:=Geo) previous F.sites raw
    (stagedHistory (s:=shape.sites) (w:=w) old).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  simpa only [stagedHistory_size] using
    terminal_physical_history_cubic (Geo:=Geo) G hV count hg small shape F name present previous original hw logs

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalSignedGridSourceCost
section
/-! # The three physical input costs of the staged signed terminal packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

omit [Fintype I] in
/-- The signed packet counts the real scanned site extents, retained bus,
and both exterior-fragment passes at the same physical grid dimensions.
Together they are linear in the actual routing rectangle at fixed word width. -/
theorem signedGridSource_size {L : ℕ} (key : keyWidth q (d+1) ≤ L) (cells : b ≤ L) (bits : w ≤ L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L) :
    (source).size+(saved).size+(past).size ≤ 1900000*routingRows shape C J live*(L+1)^3 := by
  let rows := routingRows shape C J live
  have base : 1+count shape.sites (shape.edges+(p).slots) live C ≤ rows := by
    change 1+count shape.sites (shape.edges+4*(R+1)*tiles) live C ≤ 1+count shape.sites (shape.edges+4*live) live C+J+live
    rw [Nat.mul_assoc 4]
    omega
  have first := frozen_staged_cost (X:=X) (reserve:=reserve) enum number cf fmt read p vf
    host width mark base key cells bits logs
  have last := Grid.staged_physical_history_cubic (Geo:=Geo) G htiles mult hg small shape F mark present fmt J bits logs
  apply (Nat.add_le_add first last).trans
  change 433004*rows*(L+1)^3+1463400*rows*(L+1)^3 ≤ 1900000*rows*(L+1)^3
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end
