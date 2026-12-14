-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0031
import OAI.Fused.W0028
import OAI.Fused.W0015
import OAI.Fused.W0029
import OAI.Fused.W0039
import OAI.Computability.BorderVNP.CubeScatterSharedArenaEmission
import OAI.Fused.W0021
import OAI.Fused.B0346
import OAI.Fused.B0368x2
import OAI.Fused.B0368x1
import OAI.Fused.B0269x0

-- SOURCE OAI.Computability.BorderVNP.CubeScatterOwnedStaticWords
section
/-! # Transporting all earlier geometry and public table words to the physical host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- All source words below the public routing records that are outside the mutable
owned-group arrays survive the actual shared writer, transmission, constant installer,
and owned-group execution. This covers both the low geometric cable directory and the
higher public label, ordinal, pair and receiving-cell directories. -/
theorem SharedWriters.owned_output_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ g.frame+13) (directory : x ≠ readings (F.pub u) 0+46) :
    readings (F.output u) x = src u x := by
  have old : F.output u x = F.input u x := by
    rcases extent with low | high
    · exact CubeTriple.native_return_low (writer.owned_setup symbols handoff receipt u) (F.path u) x low directory
    · exact (writer.owned_readback symbols handoff receipt u).above x high
  have region := ar.writer_order
  have stop : ar.records ≤ ar.stop := (Nat.le_add_right ..).trans (region.2.2.2.2.2.2.1.trans region.2.2.2.2.2.2.2)
  obtain ⟨_,install⟩ := handoff.install u
  have kept := TeamHistory.install_before (H u) (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id (handoff.fits u) (handoff.fields u) install x (before.trans_le stop)
  exact (congrArg Fin.val old).trans ((congrArg Fin.val kept).trans
    (writer.returned_static ar (readings (H u).pub 0) count (handoff.table u) u x before emitter))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentOwnedWords
section
/-! # Actual delivered cell-bank words across the cube installer and owned-group scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Fused.B0323x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- Preserve the word delivered by the returning transmission, at any high
cell-bank address outside the entire fixed cube-constant deck. -/
theorem SharedWriters.owned_delivery_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (high : ar.publicBase ≤ x)
    (outside : x < ar.stop ∨ CubeConstants.arenaEnd ar.stop id ≤ x) :
    F.output u x = (H u).history.val.2.2 x := by
  refine ((writer.owned_readback symbols handoff receipt u).above x high).trans ?_
  obtain ⟨_,installed⟩ := handoff.install u
  let deck := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
  let base := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
  rcases outside with low | beyond
  · exact TeamHistory.install_before (H u) deck base id (handoff.fits u) (handoff.fields u) installed x low
  · have run := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
      deck base id (handoff.fits u) (handoff.fields u)
    have hit := (run.asTest (detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound installed
    have endIDs : base+(CubeConstants.ids id).length ≤ x := beyond
    have endRecipe : deck.recipes+(CubeConstants.recipes ar.n ar.b ar.h ar.K ar.s).length ≤ x :=
      (Nat.le_add_right base _).trans endIDs
    have after : ar.stop+2 ≤ x := (Nat.le_add_right _ _).trans endRecipe
    exact Fin.ext ((congrFun hit.2 x).trans (CubeConstants.image_outside deck base id _ x
      (by change x ≠ ar.stop; omega) (by change x ≠ ar.stop+1; omega) (.inr endRecipe) (.inr endIDs)))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupPrefix
section
/-! # Checked execution of the first seven public scheduling stages in the fixed arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader Finset

/-- From the physical primary words and copied declaration, execute label selection,
directed intervals, powers, the static and dynamic header, the first-minimum test and
checked group assignment. Surplus declaration codes reject before any group arithmetic. -/
theorem groupPrefix_of_arena {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost frame (readings m)
    let wl := weightLayout a frame (readCode (a.n+1) decl.1)
    let tl := teamLayout a r
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = r+1 → a.teams = r+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(r+1) < 2^w →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro frame raw physical ext labelTicks wl tl pins eq primary extent alpha blocks stride high fitted count teams reserved budget million scaled
  obtain ⟨es,mid,selected,run,cost,atLabel,groups⟩ := groupPrefix_pinned pub f a old fresh gates outputs width off ell
    mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
  obtain ⟨low,cell⟩ := labelPrefix_preserved pub mac fitted run
  have limit := pins.arenaOperand a old fresh G.length gates outputs width off ell (k := 48)
    (value := a.publicBase) rfl (by have := a.separated; omega)
  change readings m (frame+48) = a.publicBase at limit
  refine ⟨es,mid,selected,run,cost,atLabel,fun x h => low x (limit ▸ h),?_⟩
  intro input groupNo rows mass
  by_cases valid : declarationInRange decl
  · have assigned := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected
      G claims pad decl r X atLabel eq primary extent (cell.trans count) teams reserved budget
      alpha blocks stride high million scaled valid (mass valid)
    exact groups wl tl X rfl assigned (mass valid) rfl rfl rfl rfl
  · obtain ⟨_,_,_,_,_,_,_,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
      mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
    refine ⟨fun h => (valid h.1).elim,?_⟩
    intro fs u mu path
    let initial := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
    let remaining := [CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (initial++remaining)) reg m fs u mu at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp
      ((Runs.block_append_iff (by simp [initial]) (by simp [remaining])).mp path)
    exact (valid (first.sound early).1).elim

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedCanonicalPrefix
section
/-! # The honest public group prefix at the rounded physical epoch parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP.BurstRAM Crossing Physical MeanChoice LabelIndex TeamScales Filter
open RoutingISA RoutingISA.LocalRow RoutingISA.CubeHeaderInstall TeamContraction.JointHeader Tally

universe u v t

/-- The actual canonical seven-stage preparation returns at every sufficiently
large epoch. Its selected memory is reached by real label and cable-interval
code. Its final memory contains the physical chosen coordinate, all true
subtotals, and the actual greedy owners computed from the populated deliveries. -/
theorem PacketFormat.eventually_canonical_groupPrefix {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ {netDim : ℕ} {P : Type v} {bits : P → ℕ} {Cell : Type}
      [Fintype Cell] [DecidableEq Cell] {A : Type t} [Fintype A] (r R w d blocks : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs slotWidth off ell : ℕ)
      (G : List Bool) (claims : List (List Bool)) (pad cells cables maxRows cellStride : ℕ)
      (select : Packet n d blocks → Selector n p.K p.h) (reg : Bank w)
      (producer : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (before : Memory w) (dest : ℕ)
      (N : Network netDim P bits) (cell : N.Site → Cell) (recv : A → Cell) (size : A → ℕ) (M : ℕ),
      let X := exterior ξ r k
      let frame := (pub 0).val
      let stat := geometryInputs fresh G.length gates outputs slotWidth w d n blocks p.b p.h p.s
      let a : CubeArena.Layout := ⟨stat,n,p.b,p.h,p.K,p.s,cells,cables,maxRows,R+1,cellStride⟩
      let m := Packing.Directory.ISA.publish before frame dest (producer.directory pp lp)
      let dir := LabelIndex.layout frame (readings m)
      let decl := broadcast p.b p.s select
      let raw := TeamContraction.JointHeader.padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
      let ext := jointFields (a.extension old) fresh G.length gates outputs slotWidth off ell d n blocks p.b p.h p.s
      let i := chosen p.b p.s select
      let wl := weightLayout a frame i.val
      let tl := teamLayout a R
      let clock := (labelPrefixCost frame (readings m)+publicBootCost a f.dst) +
        (minimumCost n+(ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1)))
      ∀ (fit : LabelPrefixFits frame w (readings m)) (cellNum : Cell ≃ Fin dir.cells)
        (edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount) (dataOrd : A ↪ Fin dir.deliveryCount),
        RowPlacement (networkRows N cell recv size) (fromTables dir (readings m) fit.endpoints) cellNum
          (edgeOrd.sumMap dataOrd) → PackedLabelBudget N cell recv size ((X*(R+1) : ℕ) : ℝ) M (d^(n+1)) →
        producer.teams = R+1 → producer.processors = r → producer.literal = literal α k →
        0 < producer.fields → 0 < producer.block → producer.fields ≤ 2 →
        producer.entries*producer.description ≤ producer.teams*producer.processors*(producer.literal/2) →
        dir.deliveries = dest → dir.deliveryCount = (producer.directory pp lp).length → frame+9 < dest →
        (∀ j : Fin (producer.directory pp lp).length, ∀ t ∈ (producer.directory pp lp)[j.val].words, t < 2^w) →
        1 ≤ r → (R+1 : ℝ) ≤ (k : ℝ)^(2*α) → d = alphabet α k →
        blocks = blocksFor (X*(R+1) : ℕ) (p.h*p.b) (d^(n+1)) →
        BootPins pub f ext raw m → frame+112 ≤ stat.header → f.dst+raw.length ≤ stat.header →
        0 < d → 0 < blocks → 0 < bankWidth n p.b p.h p.K p.s → a.stop < 2^w →
        readings m (frame+11) = cells → f.teams = R+1 → (old 0).val = X →
        1000000 < 2^w → 1000000*X*(R+1) < 2^w →
        ∃ es mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected ∧
          traceCost es ≤ labelPrefixCost frame (readings m) ∧
          let input := powerHeaderImage a f.dst (readings selected)
          let groupNo := fun g : Fin d => (TeamNative.owner R (wl.weight input) g.val).val
          (∑ j ∈ Finset.range d, wl.weight input j) < 2^w ∧ capacities wl tl X input ∧
          BoundedRun pub mac (groupPrefix n (selectorWidth n p.K p.h)) reg m clock (fun z =>
            ScheduleResult wl tl input z.mem ∧ a.ScannerWords frame f.team i.val groupNo (readings pub) z.mem
              (subtotals itemRow (crossCount p.b p.s select) i) ∧ ∀ x < stat.header, z.mem x = readings m x) := by
  filter_upwards [p.eventually_directory_capacity hη fixed hα hξ hgap] with k caps
  intro netDim P bits Cell _ _ A _ r R w d blocks pub mac f old fresh gates outputs slotWidth off ell G claims pad cells cables maxRows
    cellStride select reg producer pp lp before dest N cell recv size M X frame stat a m dir decl raw ext i wl tl
    clock fit cellNum edgeOrd dataOrd place labelBudget teams proc lit fields block f2 tails pd count floor fitted
    hr hR groups bCount pins primary extent positive bpos stride high cellCount processors budget million scaled
  have valid := broadcast_passes_minimum p.b p.s select
  have ix : readCode (n+1) decl.1 = i.val := by simp [decl,i,broadcast,readCode,writeCode]
  let D : LengthDeclaration n d := (i,fun u j => readCode _ (decl.2 u j))
  have passes : passesLengths p.b p.s select D := by
    apply (passesLengths_iff ..).mpr
    simp [D,decl,i,broadcast,readCode,writeCode]
  obtain ⟨es,mid,selected,ran,ticks,here,low,next⟩ := groupPrefix_of_arena pub f a old fresh gates outputs
    slotWidth off ell mac reg m G claims pad decl R X pins rfl primary extent positive bpos stride high fit
    cellCount processors rfl budget million scaled
  refine ⟨es,mid,selected,ran,ticks,?_⟩
  intro input groupNo
  have check := publicBoot_pinned a old fresh gates outputs slotWidth off ell mac mid G claims pad decl here
    rfl primary extent positive bpos stride high
  obtain ⟨_,bootReg,bootMem,_,_,decoded⟩ := check.complete valid.1
  have mem : readings bootMem = input := decoded.1
  have labelFit : a.alphabet < 2^w := by
    have hd : d ≤ d*d := Nat.le_mul_of_pos_right _ positive
    have growth := Nat.pow_le_pow_left hd (n+1)
    have enough : (d*d)^(n+1) ≤ (d*d)^(n+1)*2*blocks*bankWidth n p.b p.h p.K p.s := by
      calc _ ≤ _*2 := by omega
           _ ≤ _*blocks := Nat.le_mul_of_pos_right _ bpos
           _ ≤ _*bankWidth n p.b p.h p.K p.s := Nat.le_mul_of_pos_right _ stride
    have pk : d^(n+1) ≤ a.packetEnd := growth.trans (enough.trans (Nat.le_add_left ..))
    have b := arenaExtents a
    have si : a.packetEnd+8+a.h ≤ a.powerBase := b.2.1
    change d^(n+1) < 2^w
    omega
  have data := groupImage_pinned pub mac f a old fresh G.length gates outputs slotWidth off ell reg m pins ran fit high
    labelFit cellCount positive i decl (.ofWords bootReg bootMem) decoded
  have preEq : readings (Packing.Directory.ISA.publish before frame dir.deliveries (producer.directory pp lp)) = readings m := by
    rw [pd]
  have selectedCount : readings selected (frame+11) = cells := by
    have base : stat.header ≤ a.publicBase := header_le_publicBase a
    exact (low _ (by omega)).trans cellCount
  have mkFrame (mass : (∑ j ∈ Finset.range wl.groups, wl.weight (readings bootMem) j) < 2^w) :
      CheckedFrame wl tl (readings bootMem) w X := by
    have h := checkedFrame_of_pins pub f a old fresh gates outputs slotWidth off ell mac mid selected G claims pad decl
      R X here rfl primary extent selectedCount processors rfl budget positive bpos stride high million scaled valid.1
    rw [mem] at mass ⊢
    rw [ix] at h
    exact h mass
  have general := @caps netDim P bits Cell _ _ A _ r w wl tl blocks dir producer pp lp frame before N cell recv size cellNum edgeOrd dataOrd M D select
    pub mac bootReg bootMem
  dsimp only at general
  rw [preEq] at general
  have budgetRoom := budgetFits_of_arena a w frame R X rfl primary high million scaled
  have calcCap := general fit.endpoints cellCount.symm positive place labelBudget teams proc lit fields block f2 tails count
    (pd ▸ floor) fitted hr hR groups bCount passes (mem ▸ data) rfl budgetRoom mkFrame
  rw [mem] at calcCap
  refine ⟨calcCap.1,calcCap.2,?_⟩
  have execute := next (fun _ => by rw [ix]; exact calcCap.1)
  rw [ix] at execute
  apply (execute.complete ⟨valid.1,valid.2,calcCap.2⟩).mono le_rfl
  rintro z ⟨scheduled,words,rest⟩
  refine ⟨scheduled,?_,rest⟩
  have wraw : a.ScannerWords frame f.team (readCode (n+1) decl.1) groupNo (readings pub) z.mem
      (fun u j => readCode (a.header.cap+1) (decl.2 u j)) := ix ▸ words
  exact CubeArena.Layout.ScannerWords.of_canonicalBroadcast a select decl rfl rfl wraw

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedCanonicalInput
section
/-! # Accepted group capacities on each real return from label selection -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- Inputs used by the signed writer schedule on an honest, already published
physical table. The budget refers to the memory reached by the native prefix. -/
structure CanonicalInput {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (ext : Fin 81 → Word w) (raw : List Bool)
    (R X index : ℕ) (reg : Bank w) (m : Memory w) : Prop where
  /-- The copied public broadcast and reference operands. -/
  boot : BootPins pub f ext raw m
  /-- Sparse endpoints, arithmetic and scratch room for label selection. -/
  fit : LabelPrefixFits (pub 0).val w (readings m)
  /-- Number of physical cells in the published frame. -/
  cells : readings m ((pub 0).val+11) = a.cells
  /-- The physical budget holds on every returned selected memory. -/
  guard : ∀ {tr mid selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
    reg m tr mid selected →
    let input := powerHeaderImage a f.dst (readings selected)
    let wl := weightLayout a (pub 0).val index
    (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input

/-- The two public selection passes have unique returned memory, so a capacity
proof on one reached state covers every native return. -/
theorem canonicalInput_of_selected {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {f : BroadcastFrame} {a : CubeArena.Layout} {ext : Fin 81 → Word w} {raw : List Bool}
    {R X index : ℕ} {reg : Bank w} {m selected : Memory w} {tr mid}
    (boot : BootPins pub f ext raw m) (fit : LabelPrefixFits (pub 0).val w (readings m))
    (cells : readings m ((pub 0).val+11) = a.cells)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected)
    (bounds : let input := powerHeaderImage a f.dst (readings selected)
              let wl := weightLayout a (pub 0).val index
              (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input) :
    CanonicalInput pub mac f a ext raw R X index reg m := by
  refine ⟨boot,fit,cells,?_⟩
  intro es t mt other
  obtain ⟨_,_,rfl⟩ := other.unique_of_deterministic (by decide) run
  exact bounds

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePinnedEntry
section
/-! # Complete execution through the physical demand-compiler entry from the pinned cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader

/-- Charge for the two native directories between group assignment and the compiler for data demands. -/
def directoryTicks (a : CubeArena.Layout) (frame : ℕ) :=
  (CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter frame).count*(24+27*(a.n+1)))

/-- The actual header controls all nine public stages. Their success criterion includes
the binary declaration range, the first minimizing coordinate and the genuine team capacities.
Every successful return contains the physical owner words and retains the raw source directory. -/
theorem beforeWriters_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let axis := Fin.ofNat (a.n+1) index
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings m)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = R+1 → a.teams = R+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings m (frame+92)=controls ∧ readings m (controls+9)=a.cellBank ∧ readings m (controls+10)=a.cellStride →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner R (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) s m ticks
          (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
          (fun z => NativeEntry a frame controls axis R input (readings m) z.mem ∧
            DirectorySources a frame controls axis (fun mem => a.ScannerWords frame f.team index groupNo (readings pub) mem rows) w z.mem) := by
  intro frame raw physical ext index axis wl tl labelTicks ticks pins shape primary extent two blocks bank room fit cells teams reserved budget million scaled ctl controlWords
  have alpha : 0 < a.header.d := by omega
  obtain ⟨tr,mid,selected,run,cost,atLabel,kept,first⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell mac s m G claims pad decl R X
    pins shape primary extent alpha blocks bank room fit cells teams reserved budget million scaled
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input groupNo rows mass
  have group := first mass
  by_cases valid : declarationInRange decl
  · have high : a.header.header ≤ a.publicBase := header_le_publicBase a
    have cellCount := (kept (frame+11) (by omega)).trans cells
    have checked := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected G claims pad decl R X
      atLabel shape primary extent cellCount teams reserved budget alpha blocks bank room million scaled valid (mass valid)
    have idx : axis.val = index := Nat.mod_eq_of_lt valid.1
    have cf : GroupWeights.CheckedFrame (weightLayout a frame axis.val) tl input w X := by
      rw [idx]; exact checked
    apply beforeWriters_test a controls axis input _ cf _ (DirectoryPointers.of_boot a old fresh G.length gates outputs width off ell controls pins controlWords room)
      two bank primary ctl room
    exact group.mono le_rfl Iff.rfl (fun _ z => ⟨by rw [idx]; exact z.1,z.2⟩)
  · refine ⟨fun h => (valid h.1).elim,?_⟩
    intro es t mt path
    let core := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (core++[CellBanks.install,PairDirectory.directory])) s m es t mt at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp ((Runs.block_append_iff (by simp [core]) (by simp)).mp path)
    exact (valid (group.sound early).1.1).elim

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteEmitterInputs
section
/-! # Physical writer operands obtained from the nine-stage group computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission Packing.Directory
open private public_image_word from OAI.Fused.B0382x0

variable {w R : ℕ}

/-- The true slotted input directory and geometric allocation for the native data writer. -/
structure SlottedWriter (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pins : Pins.Layout) (pub : Arg → Word w) (slotted : Memory w) (base : ℕ) {I : Type*} [Fintype I]
    (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ) where
  pinFrame : Pins.Frame pins (readings pub) (readings slotted)
  pointers : readings slotted ((pub 0).val+8)=base ∧ readings slotted ((pub 0).val+12)=ar.records ∧
    readings slotted ((pub 0).val+72)=ar.hostDirectory
  rawStart : (pub 0).val+112 ≤ base
  rawEnd : base+(D.directory pp lp).length*7 ≤ ar.header.header
  teams : D.teams = pins.teams
  fields : 0 < D.fields
  tailRoom : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2)
  active : 0 < pins.teams
  processors : D.processors = pins.processors
  literal : D.literal = pins.literal
  tapeRoom : pins.processors*pins.stride ≤ ar.pairBase
  substituteRoom : pins.ibase+pins.count ≤ ar.pairBase
  /-- The typed slot of every compact delivery in its actual receiving-cell bank. -/
  placement : BankPlacement D pp lp I cell id width
  destinations : D.DestinationBounds
  slabs : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {slotted data : Memory w} {base controls team : ℕ}
variable {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "rawList" => D.directory pp lp
local notation "rawLen" => List.length (D.directory pp lp)
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "shared" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))

/-- Complete data and shared writer inputs at an actual prefix return. -/
structure PreparedEmission (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (m : Memory w) : Prop where
  demand : DemandInput ar D pp lp owner pub m
  pinLayout : (DataWriter.layout (readings pub) (readings m)).pins = pins
  sharedFields : let emit := DataWriter.layout (readings pub) (readings m)
                 (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fields
                   (readings (DataWriter.publish emit pub m))
  sharedFit : let emit := DataWriter.layout (readings pub) (readings m)
              (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fits w
                (readings (DataWriter.publish emit pub m))
  symbols : let emit := DataWriter.layout (readings pub) (readings m)
            SymbolFrame (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length)
              (readings (DataWriter.publish emit pub m)) ar.header.blocks ar.K ar.h decl group

/-- The actual prefix image supplies every operand of both subsequent writers. Equality of
receiving owners is only required on the genuinely populated cells. -/
theorem SlottedWriter.emission (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (native : NativeEntry ar (pub 0).val controls decl.1 R input (readings initialRAM) (readings data))
    (sources : DirectorySources ar (pub 0).val controls decl.1 (fun m => ar.ScannerWords (pub 0).val team decl.1.val
      (fun x => (group x).val) (readings pub) m decl.2) w (readings data))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : rawLen+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    PreparedEmission ar D pp lp owner decl group pins pub data := by
  obtain ⟨dem,pk⟩ := native.demand ar controls decl.1 input D pp lp pins slotted data base P.pinFrame P.pointers
    P.rawStart P.rawEnd P.teams P.fields P.tailRoom ((Nat.le_add_right ..).trans rows) fit P.active P.processors
    P.literal P.tapeRoom P.substituteRoom P.placement P.destinations P.slabs
  have finalDem : DemandInput ar D pp lp owner pub data := by
    refine ⟨dem.ready,dem.records,dem.count,dem.raw,?_⟩
    intro i
    have bound := BankPlacement.populated_cell_lt P.placement P.destinations i
    simpa only [cells _ bound] using dem.cells i
  obtain ⟨ms,mc,scanner,bank,pair⟩ := sources
  let banks := ar.cellWriter (pub 0).val controls decl.1
  let pairs := ar.pairWriter (pub 0).val
  let emit := DataWriter.layout (readings pub) (readings data)
  have out : emit.output = ar.records := dem.records
  have count : emit.count = rawLen := dem.count.symm
  obtain ⟨ok,fields,_⟩ := ar.shared_emission pub mac reg team decl.1 (fun x => (group x).val) decl.2 ms mc data banks pairs
    scanner bank pair low axes rfl rfl cap fit out (count.symm ▸ rows)
  have continued := scanner.transfer axes low (out := readings (DataWriter.publish emit pub data))
    (fun x hx ne => public_image_word ar (readings ms) pub banks pairs emit mc data bank pair rfl rfl out x hx ne)
  have sy : SymbolFrame shared (readings (DataWriter.publish emit pub data)) ar.header.blocks ar.K ar.h decl group :=
    ⟨⟨rfl,rfl,rfl,continued.table,ar.rowSelectorBits_eq⟩,continued.owners⟩
  exact ⟨finalDem,pk,by simpa only [← count] using fields,by simpa only [← count] using ok,sy⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteGuardColumns
section
/-! # The exact source-row columns of the label and budget guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- All seven source columns fit before any group or data writer executes. -/
theorem SlottedWriter.source_words (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) (i : Fin (D.directory pp lp).length) :
    ∀ x ∈ (D.directory pp lp)[i.val].words, x < 2^w := by
  obtain ⟨_,_,_,_,_,_,_,stop⟩ := a.writer_order
  obtain ⟨_,_,_,_,bank,_⟩ := a.separated
  apply D.populated_words_fit_of_slabs pp lp P.destinations P.fields P.tailRoom
  · rw [P.teams,← P.pinFrame.teams]
    exact (slotted _).isLt.le
  · rw [P.processors,← P.pinFrame.processors]
    exact (slotted _).isLt.le
  · have fields := P.destinations.fields
    omega
  · rw [P.literal,← P.pinFrame.literal]
    exact (slotted _).isLt
  · intro k
    rw [P.placement.entry]
    have := (cell (P.placement.key k)).isLt
    obtain ⟨_,labels,grp,own,pair,host,rec,_⟩ := a.writer_order
    omega
  · intro k
    rw [P.placement.entry,← P.placement.width_eq k]
    have h := (DataSlabs.base_end_le cell id width (P.placement.key k)).trans (P.slabs _)
    have scale := Nat.le_mul_of_pos_left a.cellStride (Nat.zero_lt_of_lt (cell (P.placement.key k)).isLt)
    change a.cellBank+a.cells*a.cellStride < 2^w at arenaFit
    exact h.trans (by omega)

/-- Match each row in the actual pre-label publication with the true receiver and width used
by the group histogram. The source slab allocation supplies the original word bounds. -/
theorem SlottedWriter.guard_columns (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) :
    let rows := D.directory pp lp
    let frame := (pub 0).val
    let mem := ISA.publish slotted frame base rows
    let dir := LabelIndex.layout frame (readings mem)
    dir.deliveryCount=rows.length ∧ ∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings mem) i.val =
      (rows[i.val].cell,rows[i.val].width) := by
  intro rows frame mem dir
  have low := P.rawStart
  have high := P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have start : frame+9 < base := by dsimp only [frame]; omega
  have num : rows.length < 2^w := by change base+rows.length*7 ≤ _ at high; omega
  have f8 : dir.deliveries=base := by
    change readings mem (frame+8)=base
    have keep : mem (frame+8)=slotted (frame+8) := by
      rw [show mem=ISA.publish slotted frame base rows from rfl,ISA.publish,Function.update_of_ne (by omega : frame+8 ≠ frame+9),
        ISA.putWords_outside _ _ _ _ (.inl (by omega))]
    exact (congrArg Fin.val keep).trans P.pointers.1
  refine ⟨(congrArg Fin.val (ISA.publish_read slotted frame base rows start).1).trans (DiagonalResidueRAM.word_val _ _ num),?_⟩
  intro i
  have atRow := Packing.CableTriples.deliveryAt_publish slotted frame dir rows (by rw [f8]; exact start) i
    (P.source_words arenaFit i)
  rw [f8] at atRow
  exact atRow

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCompleteSchedule
section
/-! # Complete success and inverse readback of the physical public group schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission

variable {w R : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {slotted : Memory w}
variable {base controls team ticks : ℕ} {decl : LengthDeclaration ar.n ar.header.d} {ok : Prop}
variable {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "entries" => List.length (D.directory pp lp)
local notation "g" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "selectorBits" => Tally.selectorWidth ar.n ar.K ar.h

/-- The state properties discharged by the true first nine native passes. -/
def WriterSources (ar : CubeArena.Layout) (frame controls team R : ℕ) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (args : Arg → ℕ) (input orig m : ℕ → ℕ) (w : ℕ) : Prop :=
  NativeEntry ar frame controls decl.1 R input orig m ∧
    DirectorySources ar frame controls decl.1
      (fun z => ar.ScannerWords frame team decl.1.val (fun x => (group x).val) args z decl.2) w m

/-- The actual shared writer and the true source inventory retained by a normal native return. -/
structure ReturnedWriters (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {m mt : Memory w} {es : List (TeamRAM.Event w)}
    (H : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac r m es t mt) : Prop where
  emission : PreparedEmission ar D pp lp owner decl group pins pub H.dataInput
  low : ∀ x < ar.header.header, H.dataInput x = m x
  written : (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Emitted
    (readings H.sharedInput) (readings mt)

/-- Final shared writer source facts, on the actual reached intermediate RAM. -/
theorem ReturnedWriters.shared_inputs {t : Bank w} {mt : Memory w} {es : List (TeamRAM.Event w)}
    {H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt}
    (cert : ReturnedWriters ar D pp lp owner decl group pins H) :
    (g).Fields (readings H.sharedInput) ∧ (g).Fits w (readings H.sharedInput) ∧
      SymbolFrame g (readings H.sharedInput) ar.header.blocks ar.K ar.h decl group := by
  rw [H.dataImage cert.emission.demand.ready]
  exact ⟨cert.emission.sharedFields,cert.emission.sharedFit,cert.emission.symbols⟩

/-- Successful native executions are exactly those admitted by the real prefix. Both directions
use the slotted input, decoded group/cell/label-pair directories and physically computed writer addresses. -/
theorem SlottedWriter.complete_schedule (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (first : TestRun pub mac (.block (beforeWriters ar.n selectorBits)) r initialRAM ticks ok (fun z =>
      WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) z.mem w))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ok → ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : entries+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    (ok → ∃ es t mt, ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H ∧
      traceCost es ≤ ticks + (DataWriter.setup.slots+entries*(DataWriter.step.slots+1)+5+SharedRows.budget ar.header.d)) ∧
    (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n selectorBits) r initialRAM es t mt → ok ∧
      ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt, ReturnedWriters ar D pp lp owner decl group pins H) := by
  have cert {dataReg : Bank w} {data : Memory w} (pass : ok)
      (entry : WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) (readings data) w) :=
    P.emission mac dataReg entry.1 entry.2 cells low axes (cap pass) rows fit
  constructor
  · intro pass
    obtain ⟨ps,u,mu,rs,cost,entry⟩ := first.complete pass
    have out := cert (dataReg := u) pass entry
    let emit := DataWriter.layout (readings pub) (readings mu)
    let sharedInput := DataWriter.publish emit pub mu
    have rd := out.demand.ready
    obtain ⟨ds,v,dataRun,dataTicks⟩ := DataWriter.program_runs pub mac u mu rd.frame rd.teams rd.stride rd.output rd.separate rd.rows
    obtain ⟨ss,t,mt,sharedRun,sharedTicks,emitted⟩ :=
      SharedRows.run_program pub mac g v sharedInput out.sharedFit rfl out.sharedFields
    let H := WriterHistory.mk (n := ar.n) (bits := selectorBits) u mu v sharedInput ps ds ss rs dataRun sharedRun rfl
    have kept (x : ℕ) (hx : x < ar.header.header) : mu x = initialRAM x := Fin.ext (entry.1.low x hx)
    refine ⟨ps++(ds++ss),t,mt,H,⟨out,kept,emitted⟩,?_⟩
    rw [cost_append,cost_append]
    have count : emit.count = entries := out.demand.count.symm
    change traceCost ds ≤ DataWriter.setup.slots+emit.count*(DataWriter.step.slots+1)+5 at dataTicks
    rw [count] at dataTicks
    change traceCost ss ≤ SharedRows.budget ar.header.d at sharedTicks
    omega
  · intro es t mt run
    obtain ⟨H⟩ := scheduleGroups_writerHistory run
    obtain ⟨pass,entry⟩ := first.sound H.prefixRun
    have out := cert (dataReg := H.dataRegs) pass entry
    have shared := H.emitted out.demand.ready g rfl out.sharedFit out.sharedFields
    rw [← H.dataImage out.demand.ready] at shared
    exact ⟨pass,H,out,fun x hx => Fin.ext (entry.1.low x hx),shared⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePinnedSchedule
section
/-! # Pinned execution and rejection of the eleven-stage public schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w R : ℕ}

/-- The exact success criterion, clock and written row inventory for the native schedule at one team. -/
def PublicSchedule (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (ticks : ℕ) (pass : Prop) : Prop :=
  (pass → ∃ es t mt, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
    ReturnedWriters ar D pp lp owner decl group pins H ∧ traceCost es ≤ ticks) ∧
  (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) reg m es t mt → pass ∧
    ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H)

/-- Charge of both real descriptor writers after the public cell and pair directories. -/
def writerTicks (dataCount groups : ℕ) : ℕ :=
  DataWriter.setup.slots+dataCount*(DataWriter.step.slots+1)+5+SharedRows.budget groups

variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule_with_sources (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
            (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,test⟩ := beforeWriters_pinned pub f a old fresh gates outputs width off ell controls
    mac reg initialRAM G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget
    million scaled control pointers
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input group owner pass mass
  let Q := fun z : NatState => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w
  have before : TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass Q := by
    by_cases good : declarationInRange rawDecl
    · have ix : axis.val = index := Nat.mod_eq_of_lt good.1
      exact (test mass).mono le_rfl Iff.rfl (fun z h => ⟨h.1,by simpa only [Q,decl,ix] using h.2⟩)
    · exact ⟨fun passed => (good passed.1).elim,fun path => (good ((test mass).sound path).1.1).elim⟩
  have axes : a.header.a = a.n+1 := by rw [shape]; rfl
  exact ⟨before,P.complete_schedule before (fun _ _ => rfl) low axes
    (fun passed p j => Nat.lt_succ_iff.mp (passed.1.2 p j)) rows fit⟩

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,full⟩ := P.pinned_schedule_with_sources f old fresh gates outputs width off ell controls
    mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget million
    scaled control pointers rows
  exact ⟨tr,mid,selected,run,cost,kept,fun mass => (full mass).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteScheduledGuard
section
/-! # The actual checked-budget subtrace of the returned group program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube VPVNP.BurstRAM

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The physical check runs on the same RAM that the group prefix returns. Its event
stream is a genuine chronological suffix of the group's public event stream. -/
theorem groupPrefix_budget_return (run : Runs pub mac (LocalRow.groupPrefix n bits) r m es t mt) :
    ∃ prior tail u, es = prior++tail ∧ Runs pub mac TeamBudget.check u mt tail t mt := by
  let first := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum]
  change Runs pub mac (.block (first++[GroupWeights.checkedSchedule])) r m es t mt at run
  obtain ⟨v,mv,fs,gs,h,_,group⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : first ≠ []) (by decide : [GroupWeights.checkedSchedule] ≠ [])).mp run)
  obtain ⟨u,mu,ds,hs,k,_,guard⟩ := Runs.seq_iff.mp group
  have back := guard.memory_eq_of_storeFree (by decide)
  subst mu
  exact ⟨fs++ds,hs,u,by rw [h,k,List.append_assoc],guard⟩

/-- The actual group, capacity check and directory continuation within a return of the entire schedule. -/
theorem WriterHistory.groupBudget (H : WriterHistory n bits pub mac r m es t mt) :
    ∃ v mv first rest u prior guard,
      H.prefixTrace = first++rest ∧ Runs pub mac (LocalRow.groupPrefix n bits) r m first v mv ∧
      first = prior++guard ∧ Runs pub mac TeamBudget.check u mv guard v mv ∧
      Runs pub mac (.seq CellBanks.install PairDirectory.directory) v mv rest H.dataRegs H.dataInput := by
  let ps := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  have split : Runs pub mac (.block (ps++[CellBanks.install,PairDirectory.directory])) r m H.prefixTrace H.dataRegs H.dataInput :=
    H.prefixRun
  obtain ⟨v,mv,fs,gs,whole,first,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : ps ≠ []) (by decide : [CellBanks.install,PairDirectory.directory] ≠ [])).mp split)
  obtain ⟨prev,guard,u,sub,pass⟩ := groupPrefix_budget_return (n := n) (bits := bits) first
  exact ⟨v,mv,fs,gs,u,prev,guard,whole,first,sub,pass,tail⟩

/-- Numeric room and the physical frame of the guard on the actual post-assignment memory. -/
theorem scheduled_budget_frame {l : GroupWeights.Layout} {team : TeamNative.Layout} {X : ℕ}
    {orig : ℕ → ℕ} (checked : GroupWeights.CheckedFrame l team orig w X)
    (assigned : GroupWeights.ScheduleResult l team orig (readings mt)) (base : (pub 0).val = l.frame) :
    let budget : TeamBudget.Layout := ⟨team.r+1,X,team.totals⟩
    budget.Fields (readings pub 0) (readings mt) ∧ budget.Fits (readings pub 0) w := by
  intro budget
  change budget.Fields (pub 0).val (readings mt) ∧ budget.Fits (pub 0).val w
  rw [base]
  have keep (j : ℕ) (hj : j ∈ [1,31,76]) : readings mt (l.frame+j) = orig (l.frame+j) :=
    assigned.other _ (checked.keepBudget j hj).1 (checked.keepBudget j hj).2.1 (checked.keepBudget j hj).2.2
  exact ⟨⟨(keep 1 (by decide)).trans checked.budgetFields.teams,(keep 31 (by decide)).trans checked.budgetFields.X₀,
    (keep 76 (by decide)).trans checked.budgetFields.totals⟩,checked.budgetFits⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
