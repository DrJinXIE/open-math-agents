-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0016
import OAI.Fused.W0015
import OAI.Fused.B0355x0
import OAI.Fused.B0374x0
import OAI.Fused.W0017
import OAI.Fused.B0390x1
import OAI.Fused.W0021
import OAI.Fused.W0010
import OAI.Fused.B0357
import OAI.Fused.W0008
import OAI.Fused.B0324

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenRoom
section
/-! # Word bounds for the signed bundle and cell-control writers

The cable offset and live-port arrays occupy the geometry region. The host
directory precedes the receiving-cell banks. After the immutable cube deck and
fragment workspace, the report allocation reserves the two compact header
tables followed by the bundle ranges and payloads. This order also proves the
non-aliasing premises for the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation

variable {t : Layout} {frame offsets control live ports bundles width w : ℕ}

/-- Address placements and size ceilings for one reached public geometry. -/
structure Layout.OpenRoom (t : Layout) (frame offsets control live ports bundles width w : ℕ) : Prop where
  primary : frame+112 ≤ t.cube.hostDirectory
  offsetsLow : frame+112 ≤ offsets
  offsetsEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.cellBank
  liveLow : frame+112 ≤ live
  liveEnd : live+2*ports+t.cube.cells ≤ t.cube.cellBank
  controlEnd : control+37 ≤ t.cube.header.header
  payloadEnd : t.p.bundlePayload+width ≤ t.cube.header.header
  rankEnd : t.p.bundleInverse+width ≤ t.cube.header.header
  markers : t.cube.cells+6*bundles+t.cube.cells ≤ width
  cells : t.cube.cells ≤ t.p.report.cells
  bundles : bundles ≤ t.p.report.bundles
  top : t.before.limit < 2^w

/-- The secondary header and full native host directory precede the receiving
banks, which in turn precede the signed report controls. -/
theorem Layout.open_table_order (t : Layout) :
    t.cube.header.header ≤ t.cube.cellBank ∧ t.cube.hostDirectory+2*t.cube.cells ≤ t.cube.cellBank ∧
    t.cube.cellBank ≤ t.before.start := by
  have pairBank : t.cube.pairBase ≤ t.cube.cellBank := Nat.le_add_right ..
  have header := t.cube.group_order.1.trans t.cube.separated.2.2.2.1
  have records : t.cube.records ≤ t.cube.pairBase := by
    dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd]
    omega
  have deck : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  exact ⟨header.trans pairBank,records.trans pairBank,
    t.cube.separated.2.2.2.2.2.trans (deck.trans t.constants_le_before)⟩

private theorem before_order (a : BeforeTasks) :
    a.start ≤ a.supplement ∧ a.supplement+a.bound.supplementStride*a.bound.cells=a.counters ∧
    a.counters+2*a.bound.cells=a.merged ∧ a.merged+a.bound.cells=a.four ∧
    a.four+4*a.bound.cells=a.six ∧ a.six+6*a.bound.cells=a.ranges ∧
    a.ranges+2*a.bound.cells=a.bundleTable ∧ a.bundleTable+6*a.bound.bundles=a.limit := by
  refine ⟨Nat.le_add_right ..,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [BeforeTasks.counters,Nat.mul_comm a.bound.cells a.bound.supplementStride]

section

variable (room : t.OpenRoom frame offsets control live ports bundles width w)
include room

/-- The two input sort banks lie below both compacted output arrays, whose
full length-only capacity fits in the machine address width. -/
theorem Layout.OpenRoom.bundle_fit : (t.bundleLayout frame control bundles).Fits w width := by
  obtain ⟨hdr,bank,start⟩ := t.open_table_order
  obtain ⟨sp,ct,mg,four,six,ranges,rows,last⟩ := before_order t.before
  have cell : t.cube.cells ≤ t.before.bound.cells := room.cells
  have bundle : bundles ≤ t.before.bound.bundles := room.bundles
  have primary := room.primary
  have controlEnd := room.controlEnd
  have payloadEnd := room.payloadEnd
  have rankEnd := room.rankEnd
  have top := room.top
  constructor
  · change frame+92 < 2^w; omega
  · change control+21 < 2^w; omega
  · exact room.markers
  · change t.p.bundlePayload+width < 2^w; omega
  · change t.p.bundleInverse+width < 2^w; omega
  · change t.before.ranges+2*t.cube.cells < 2^w; omega
  · change t.before.bundleTable+6*bundles < 2^w; omega
  · exact Or.inl (show t.before.ranges+2*t.cube.cells ≤ t.before.bundleTable by omega)
  · exact Or.inr (show t.p.bundleInverse+width ≤ t.before.ranges by omega)
  · exact Or.inr (show t.p.bundlePayload+width ≤ t.before.ranges by omega)
  · exact Or.inr (show t.p.bundleInverse+width ≤ t.before.bundleTable by omega)
  · exact Or.inr (show t.p.bundlePayload+width ≤ t.before.bundleTable by omega)

/-- The true signed cell-control layout is safe for every reached ownership
choice. Even its two per-cell bundle ordinal reads lie outside both tables
being written and outside the published frame count. -/
theorem Layout.OpenRoom.controls_fit (team : ℕ) : (t.controlRows team frame offsets control live ports).Room w := by
  obtain ⟨hdr,bank,start⟩ := t.open_table_order
  obtain ⟨sp,ct,mg,four,six,ranges,rows,last⟩ := before_order t.before
  have primary := room.primary
  have offsetsLow := room.offsetsLow
  have offsetsEnd := room.offsetsEnd
  have liveLow := room.liveLow
  have liveEnd := room.liveEnd
  have controlEnd := room.controlEnd
  have top := room.top
  have cell : t.cube.cells ≤ t.before.bound.cells := room.cells
  have supplement := Nat.mul_le_mul_left t.before.bound.supplementStride cell
  constructor
  · change frame+112 < 2^w ∧ control+19 < 2^w; omega
  · change t.cube.hostDirectory+2*t.cube.cells < 2^w ∧
      offsets+2*t.cube.cables+t.cube.cells < 2^w ∧ live+2*ports+t.cube.cells < 2^w ∧ t.before.ranges+2*t.cube.cells < 2^w
    omega
  · change t.before.four+4*t.cube.cells < 2^w ∧ t.before.six+6*t.cube.cells < 2^w; omega
  · change t.before.supplement+t.before.bound.supplementStride*t.cube.cells < 2^w ∧
      t.before.counters+2*t.cube.cells < 2^w ∧ t.before.merged+t.cube.cells < 2^w
    omega
  · intro c hc a ha hout
    change c < t.cube.cells at hc
    change a=t.cube.hostDirectory+2*c ∨ a=t.cube.hostDirectory+2*c+1 ∨
      a=offsets+2*t.cube.cables+c ∨ a=live+2*ports+c ∨ a=t.before.ranges+2*c ∨ a=t.before.ranges+2*c+1 at ha
    change (t.before.four ≤ a ∧ a < t.before.four+4*t.cube.cells) ∨
      (t.before.six ≤ a ∧ a < t.before.six+6*t.cube.cells) ∨ a=frame+90 at hout
    omega
  · change (t.before.four+4*t.cube.cells ≤ t.before.six ∨ t.before.six+6*t.cube.cells ≤ t.before.four) ∧
      frame+112 ≤ t.before.four ∧ frame+112 ≤ t.before.six
    omega

end

/-- The end of the signed reader covers all pre-task report reservations,
including the two compact tables and the bundle ranges and output. -/
theorem Layout.before_limit_le_endAddress (t : Layout) (w u v k : ℕ) : t.before.limit ≤ t.endAddress w u v k := by
  have tasks : t.before.limit ≤ t.after.start := by
    dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]
    omega
  have tally : t.after.start ≤ t.after.localBase := by
    rw [AfterTasks.localBase,t.after.footprint]
    omega
  apply (tasks.trans tally).trans
  dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits]
  omega

/-- Specialize the room proof to actual geometry output addresses. The sort
banks are a pair of adjacent blocks at the chosen output column. The geometry
allocator places every used output column before the secondary cube header. -/
theorem Layout.openRoom_of_geometry (t : Layout) {frame fresh profile gates outputs bits J ports bundles width w sortColumn u v k : ℕ}
    (low : frame+112 ≤ fresh)
    (routing : t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells J ports+
      ((t.cube.cells+(J+t.cube.cells))+37)) ≤ outputs)
    (sort : sortColumn+2*width ≤ outputs)
    (cube : t.cube.header.header = GeometryAdvice.Allocation.stop fresh profile gates outputs bits w)
    (payload : t.p.bundlePayload = GeometryAdvice.Allocation.dest fresh profile gates outputs bits+sortColumn)
    (rank : t.p.bundleInverse = t.p.bundlePayload+width)
    (markers : t.cube.cells+6*bundles+t.cube.cells ≤ width)
    (cells : t.cube.cells ≤ t.p.report.cells) (count : bundles ≤ t.p.report.bundles)
    (word : t.endAddress w u v k < 2^w) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs bits
    let tables := RoutingOutputs.bases origin t.cube.cables t.cube.cells J
    t.OpenRoom frame tables.ends (RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports)
      tables.livePairs ports bundles width w := by
  intro origin tables
  have afterFrame : frame+112 ≤ origin := by
    dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have endCols : origin+outputs ≤ t.cube.header.header := by
    rw [cube]
    dsimp only [GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,origin]; omega
  have hdrBank := t.open_table_order.1
  obtain ⟨hdr,_,_,_,_,_,power,powers,group,team,owner,pair,_⟩ := t.cube.group_order
  have ctl : RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports+37 ≤ origin+outputs := by
    dsimp only [RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count] at routing ⊢
    omega
  constructor
  · omega
  · dsimp only [tables,RoutingOutputs.bases]; omega
  · dsimp only [tables,RoutingOutputs.controlsBase,RoutingOutputs.bases] at ctl ⊢; omega
  · dsimp only [tables,RoutingOutputs.bases]; omega
  · dsimp only [tables,RoutingOutputs.controlsBase,RoutingOutputs.bases] at ctl ⊢; omega
  · exact ctl.trans endCols
  · change t.p.bundlePayload=origin+sortColumn at payload; omega
  · change t.p.bundlePayload=origin+sortColumn at payload; omega
  · exact markers
  · exact cells
  · exact count
  · exact (t.before_limit_le_endAddress w u v k).trans_lt word

/-- The concrete signed profile emits routing words, private markers, 28 task
controls and nine fragment controls, then the chosen prefix, both marked
header banks, and the remaining outputs. Its literal output arity supplies
the two output-room premises directly. -/
theorem Layout.openRoom_of_profile (t : Layout) {frame fresh profile gates bits J ports b q o w u v k : ℕ}
    (low : frame+112 ≤ fresh)
    (markers : t.cube.cells+6*J+t.cube.cells ≤ 2^b)
    (cells : t.cube.cells ≤ t.p.report.cells) (count : J ≤ t.p.report.bundles)
    (word : t.endAddress w u v k < 2^w) :
    let outputs := t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells J ports+
      ((t.cube.cells+(J+t.cube.cells))+(28+(9+(q+((2^b+2^b)+o))))))
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs bits
    let tables := RoutingOutputs.bases origin t.cube.cables t.cube.cells J
    let control := RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports
    t.cube.header.header = GeometryAdvice.Allocation.stop fresh profile gates outputs bits w →
    t.p.bundlePayload = control+37+q → t.p.bundleInverse = t.p.bundlePayload+2^b →
    t.OpenRoom frame tables.ends control tables.livePairs ports J (2^b) w := by
  intro outputs origin tables control cube payload rank
  let sortColumn := t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells J ports+
    (t.cube.cells+(J+t.cube.cells))+37+q
  apply t.openRoom_of_geometry (sortColumn:=sortColumn) low _ _ cube _ rank markers cells count word
  · dsimp only [outputs]; omega
  · dsimp only [sortColumn,outputs]; omega
  · rw [payload]
    change control+37+q=origin+sortColumn
    dsimp only [control,sortColumn,RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count]
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeStopWord
section
/-! # The cube's last address in a fitted evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- A word which holds the signed evaluator's end address also holds every
address up to the end of its cube. The constant deck precedes the task arena. -/
theorem Layout.cube_stop_lt_word (t : Layout) {w u v k : ℕ}
    (fit : t.endAddress w u v k < 2^w) : t.cube.stop < 2^w := by
  apply lt_of_le_of_lt _ ((t.before_limit_le_endAddress w u v k).trans_lt fit)
  apply le_trans _ (show t.before.start ≤ t.before.limit by rw [t.before.footprint]; omega)
  apply le_trans _ t.constants_le_before
  unfold CubeConstants.arenaEnd CubeConstants.idBase
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
section
/-! # Word bounds for all controls of the installed signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace RoutingISA.SignedTaskArena

open DiagonalTallyAllocation

/-- The two starts and the two strides printed by the typed task builder fit
in the area below the post-task buffers whenever a receiving cell exists. -/
private theorem taskWindowBounds (t : Layout) (cells : 0 < t.cube.cells) :
    let a := t.tasks 0 0 0 0
    a.scratch ≤ t.after.start ∧ a.bursts ≤ t.after.start ∧
      a.scratchStride ≤ t.after.start ∧ a.burstStride ≤ t.after.start := by
  have scratch := Nat.le_mul_of_pos_right t.p.scratchStride cells
  have burst := Nat.le_mul_of_pos_right t.p.burstStride cells
  dsimp only [Layout.tasks,TypedTaskBuilder.Layout.windows,Layout.after,TypedTaskBuilder.Layout.windowsEnd]
  omega

/-- The physical end of the residue reader covers even unused post-task buffers. -/
private theorem postRoom (t : Layout) (w u v k : ℕ) : t.after.localBase ≤ t.endAddress w u v k := by
  dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits]
  omega

/-- The cell bank and its actual per-cell stride both lie below the reserved
report and typed-task regions. -/
private theorem bankBounds (t : Layout) (cells : 0 < t.cube.cells) :
    t.cube.cellBank ≤ t.before.start ∧ t.cube.cellStride ≤ t.before.start := by
  have stop : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have hi := stop.trans t.constants_le_before
  change t.cube.cellBank+t.cube.cells*t.cube.cellStride ≤ t.before.start at hi
  have h := Nat.le_mul_of_pos_left t.cube.cellStride cells
  omega

/-- All 37 published control words fit the physical machine word. Addresses of
the task, report and fragment banks, and the strides they reserve, are bounded
by the installed reader endpoint. Only the external sort and scanner scalars
require their own width bounds. -/
theorem Layout.controls_word_of_scalars (t : Layout) {w u v k : ℕ}
    (endFits : t.endAddress w u v k < 2^w) (cells : 0 < t.cube.cells)
    (reportCells : 0 < t.p.report.cells) (count : t.p.report.countWidth ≤ w)
    (sorted : t.p.sorted < 2^w) (padded : t.p.padded < 2^w) (stops : t.p.stops < 2^w)
    (payload : t.p.bundlePayload < 2^w) (inverse : t.p.bundleInverse < 2^w)
    (gap : t.p.privateGap < 2^w) (site : t.p.siteWidth < 2^w) (body : t.p.bodyCap < 2^w)
    (i : Fin 37) : t.controls i.val < 2^w := by
  have pre := (t.before_limit_le_endAddress w u v k).trans_lt endFits
  have post := (postRoom t w u v k).trans_lt endFits
  have preStart : t.before.start < 2^w := by
    rw [t.before.footprint] at pre
    omega
  have postStart : t.after.start < 2^w := by
    rw [AfterTasks.localBase,t.after.footprint] at post
    omega
  obtain ⟨scratch,bursts,scratchStride,burstStride⟩ := taskWindowBounds t cells
  obtain ⟨bank,stride⟩ := bankBounds t cells
  unfold Layout.controls
  apply t.fragments.controls_fit _ preStart cells _ i.val i.isLt
  apply t.after.controls_fit reportCells count site body post
  apply t.before.controls_fit t.after rfl reportCells pre post
  intro j _
  split
  all_goals first
    | assumption
    | exact scratch.trans_lt postStart
    | exact bursts.trans_lt postStart
    | exact scratchStride.trans_lt postStart
    | exact burstStride.trans_lt postStart
    | exact bank.trans_lt preStart
    | exact stride.trans_lt preStart
    | exact Nat.two_pow_pos w

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportedEndAddressTerm
section
/-! # Using the dimensions of a returned evaluator's address bound -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Recover the evaluator, word width and three dimensions from a proof
that its end address fits in a word. -/
def reportedEndAddressOperands (bounded : Expr) : MetaM (Array Expr) := do
  let some comparison ← whnfUntil (← inferType bounded) ``LT.lt
    | throwError "expected a strict address bound"
  let #[_, _, left, _] := comparison.getAppArgs | throwError "unexpected address comparison"
  let some address ← whnfUntil left ``RoutingISA.SignedTaskArena.Layout.endAddress
    | throwError "expected the evaluator's end address"
  let parameters := address.getAppArgs
  unless parameters.size == 5 do
    throwError "expected the evaluator, word width and three address dimensions"
  return parameters

/-- Apply the cube's address bound with the dimensions stored in the return. -/
elab "cubeStopAtReportedEnd% " measured:term:max : term => do
  let bounded ← elabTerm measured none
  let parameters ← reportedEndAddressOperands bounded
  return mkAppN (mkConst ``RoutingISA.SignedTaskArena.Layout.cube_stop_lt_word) (parameters.push bounded)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeArenaDictionary
section
/-! # The native cube lookup on every history in a physical field arena

Actual decoder words and received strict-row buffers instantiate the team
setup. The same fixed field deck serves the whole private fiber. Each native
return carries the prepared lookup at its actual memory endpoint, including
the source separation needed for the intervening private cell routines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (task : Fin (R+1) → TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
variable (regs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis (V.owners R (Sigma.fst (Prod.fst raw)))
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "single" => CubeArena.Layout.singleBank arena
local notation "vbase" => CubeArena.Layout.vertexBase arena
local notation "stop" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "srcRows" => sharedWords decl (Assignment.Routed.physicalShared (V.owners R) (Prod.fst raw))

/-- The native cube lookup inputs as allocated in the true team frame,
including its published visit count and actual selected-word destination. -/
noncomputable def allocatedInputs (t : Fin (R+1)) :=
  let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
  let dst := (CubeAllocation.after arena table B (task t) sw bw).ids
  V.cubeInputs R raw t packet f rfl table fresh dst

/-- Budget of the physically scheduled group traversal at its actual team frame. -/
noncomputable def ownedTicks (t : Fin (R+1)) :=
  let l := (arena).scanner (readings (pub t) 0) t.val (axis).val (arena).rowSelectorBits
  4+(ticks l (wordOwner number) (physicalCostAt l L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11)

/-- All returning group histories, in both directions, produce the actual field
lookup inputs. Only real scanner words, received buffers, boot table and numeric
allocation bounds are required. -/
theorem arena_dictionary
    (room : ∀ t, (arena).ReplayRoom w (readings (pub t) 0))
    (scanner : ∀ t, (arena).ScannerWords (readings (pub t) 0) t.val (axis).val number (readings (pub t)) (readings (initial t)) (Prod.snd decl))
    (received : ∀ t, (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (initial t))
    (boot : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      CubeDeck.At table f fresh (readings (initial t)))
    (frameWords : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      Frame.resident {f with count:=readings (initial t) ((pub t 0).val+46)} (readings (pub t)) (readings (initial t)))
    (tableWord : ∀ t, readings (initial t) ((pub t 0).val+47)=ptr)
    (dstWord : ∀ t, readings (initial t) ((pub t 0).val+71)=(CubeAllocation.after arena table B (task t) sw bw).ids)
    (word : ∀ t, (CubeAllocation.after arena table B (task t) sw bw).packed ≤ 2^w)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ CubeTriple.Histories pub mac regs initial L.dimension L.bitWidth L.copies L.alternatives L.supply,
      ∀ f, let next := V.withPrivate R raw f
        let Y := V.allocatedInputs R next header profile cells cables maxRows stride table B task sw bw
        (∀ t, let out := E f t
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
            traceCost out.val.1 ≤ V.ownedTicks R raw header profile cells cables maxRows stride pub t ∧
            CubePacket.Prepared (Y t) (pub t) out.val.2.2 ∧
            CubePacket.Sources (Y t) (CubeAllocation.tasks arena table B (task t) sw bw)) ∧
          (∏ t, ∏ i, (Y t).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let scan (t : Fin (R+1)) := (arena).scanner (readings (pub t) 0) t.val (axis).val (arena).rowSelectorBits
  let A := V.bankData R raw packet single
  let actual := (arena).header.header+13
  let claim := (arena).header.header+13+(arena).header.entries
  have setup (t : Fin (R+1)) : PhysicalSetup (l := scan t) A number power vbase stop actual claim (decl).2 (pub t) (initial t) :=
    (arena).replaySetup (V.owners R) Fin.valEmbedding raw.1 t (pub t) (initial t) decl srcRows rfl rfl
      (room t) (scanner t) (received t)
  obtain ⟨E,cert⟩ := V.native_owned_dictionary R raw scan (fun _ => packet) (fun _ => single) (fun _ => power)
    (fun _ => vbase) (fun _ => stop) (fun _ => actual) (fun _ => claim) (decl).2 pub mac regs initial setup
  refine ⟨E,fun f => ?_⟩
  let next := V.withPrivate R raw f
  obtain ⟨vis,product⟩ := cert f
  constructor
  · intro t
    obtain ⟨bits,cost,h,_⟩ := vis t
    have ready := V.cube_ready_of_readback R next t header profile cells cables maxRows stride table B (task t) sw bw
      (pub t) (initial t) (E f t).val.2.2 h (boot t) (frameWords t) (tableWord t) (dstWord t) (room t).primary (word t)
    exact ⟨bits,cost,ready⟩
  · refine (Finset.prod_congr rfl fun t _ => ?_).trans product
    exact V.cubeInputs_product R next t packet _ rfl table fresh _ fixed

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeInstalledArena
section
/-! # Actual initialization and group histories in the allocated field arena

The native initializer writes the static Boolean field deck using four primary
frame pointers. It has one return and preserves the scanner and the delivered
shared rows. Prepending that return extends the private assignment dictionary
to the complete installer and traversal, with the actual final cube operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeDeck

open BorderVNP.Cube BorderVNP.Cube.Tally RoutingISA VPVNP.BurstRAM
variable {w n b h K s : ℕ} {F : Type*} [Fintype F] (table : TableEntry n b h K s → F)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {m : Memory w}

/-- Prepending the actual constant installer is a bijection on the returns of
every subsequent native program, keeping its final bank and memory. -/
noncomputable def prepend (c : Code) (x : Evaluator.Returns (install table) pub mac r m) :
    Evaluator.Returns c pub mac x.val.2.1 x.val.2.2 ≃ Evaluator.Returns (.seq (install table) c) pub mac r m := by
  let J := Evaluator.seqReturnEquiv (install table) c pub mac r m
  apply Equiv.ofBijective (fun y => J ⟨x,y⟩)
  constructor
  · intro y z h
    exact eq_of_heq (Sigma.mk.inj (J.injective h)).2
  · intro q
    obtain ⟨⟨v,y⟩,h⟩ := J.surjective q
    have det (p : Code) (hp : p.unsigned=true) : p.deterministic=true := by
      induction p <;> simp_all [Code.unsigned,Code.deterministic]
    obtain ⟨trace,regs,mem⟩ := v.property.unique_of_deterministic (det _ (CubeConstants.install_unsigned _).1) x.property
    obtain rfl : v=x := Subtype.ext (Prod.ext trace (Prod.ext regs mem))
    exact ⟨y,h⟩

/-- The initializer events precede the traversal, whose terminal memory and
register bank are the result of the actual combined program. -/
theorem prepend_val (c : Code) (x : Evaluator.Returns (install table) pub mac r m)
    (y : Evaluator.Returns c pub mac x.val.2.1 x.val.2.2) :
    (prepend table c x y).val=(x.val.1++y.val.1,y.val.2) := rfl

end FiniteEvaluator.CubeDeck

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (task : Fin (R+1) → TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
variable (regs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis (V.owners R (Sigma.fst (Prod.fst raw)))
local notation "fresh" => CubeArena.Layout.stop arena
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "srcRows" => sharedWords decl (Assignment.Routed.physicalShared (V.owners R) (Prod.fst raw))

/-- Complete installer and traversal histories over the physical shared rows.
The fixed scalar deck is produced by the genuine first program from the frame
pointers. Every true return belongs to exactly one compatible private fiber
and supplies the allocated lookup in its own terminal memory. -/
theorem installed_arena_dictionary
    (room : ∀ t, (arena).ReplayRoom w (readings (pub t) 0))
    (scanner : ∀ t, (arena).ScannerWords (readings (pub t) 0) t.val (axis).val number (readings (pub t)) (readings (initial t)) (Prod.snd decl))
    (received : ∀ t, (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (initial t))
    (frameWords : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      Frame.resident {f with count:=readings (initial t) ((pub t 0).val+46)} (readings (pub t)) (readings (initial t)))
    (tableWord : ∀ t, readings (initial t) ((pub t 0).val+47)=ptr)
    (dstWord : ∀ t, readings (initial t) ((pub t 0).val+71)=(CubeAllocation.after arena table B (task t) sw bw).ids)
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : ∀ t, (CubeAllocation.after arena table B (task t) sw bw).packed ≤ 2^w)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((t : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        (pub t) (mac t) (regs t) (initial t)),
      ∀ f, let next := V.withPrivate R raw f
        let Y := V.allocatedInputs R next header profile cells cables maxRows stride table B task sw bw
        (∀ t, let out := E f t
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots + V.ownedTicks R raw header profile cells cables maxRows stride pub t ∧
            CubePacket.Prepared (Y t) (pub t) out.val.2.2 ∧
            CubePacket.Sources (Y t) (CubeAllocation.tasks arena table B (task t) sw bw)) ∧
          (∏ t, ∏ i, (Y t).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let fr (t : Fin (R+1)) := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
  let A := V.bankData R raw (arena).header.packetBase (arena).singleBank
  have space (t : Fin (R+1)) : (pub t 0).val+112 ≤ fresh ∧ CubeConstants.arenaEnd fresh (CubeDeck.entry table) < 2^w := by
    have length := congrArg List.length (V.numbered_pairs R raw t)
    have cap : (V.teamPairs R raw t).length ≤ (arena).vertexCap := length.symm ▸ CubeAllocation.team_count arena axis number t.val
    obtain ⟨lo,ds,_,_,rf,dst,top⟩ := CubeAllocation.rooms arena table B (task t) sw bw A rfl cap (room t).primary (word t)
    exact ⟨lo,ds.trans_lt (by omega)⟩
  have one (t : Fin (R+1)) : ∃ x : Evaluator.Returns (CubeDeck.install table) (pub t) (mac t) (regs t) (initial t),
      DiagonalResidueRAM.TraceOK x.val.1 [] x.val.1.length ∧ traceCost x.val.1 ≤ (CubeDeck.install table).slots ∧
        CubeDeck.At table (fr t) fresh (readings x.val.2.2) ∧ ∀ j < fresh, x.val.2.2 j=initial t j := by
    obtain ⟨_,_,recipes,_,_,zero,one,_,_⟩ := frameWords t
    obtain ⟨es,u,mu,run,cost,deck,keep,clean⟩ := CubeDeck.install_run table (fr t) fresh (pub t) (mac t) (regs t)
      (initial t) (space t).1 (space t).2 wide ⟨zero,one,recipes,tableWord t⟩
    exact ⟨⟨(es,u,mu),run⟩,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,cost,deck,keep⟩
  choose init ok cost boot kept using one
  let loaded (t : Fin (R+1)) := (init t).val.2.2
  have below (t : Fin (R+1)) (j : ℕ) (hj : j < 112) :
      readings (loaded t) ((pub t 0).val+j)=readings (initial t) ((pub t 0).val+j) :=
    congrArg Fin.val (kept t _ (by have := (space t).1; omega))
  have dir : (arena).pairDirectory ≤ fresh :=
    (arena).source_order.2.2.trans ((Nat.le_add_right _ _).trans (arena).separated.2.2.2.2.2)
  have newWords (t : Fin (R+1)) := (scanner t).transfer (room t).axes (room t).primary
    (out := readings (loaded t)) (fun j hj _ => congrArg Fin.val (kept t j (hj.trans_le dir)))
  have newViews (t : Fin (R+1)) : (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (loaded t) := by
    intro p side owned
    apply (received t p side owned).congr
    intro j hj
    have high := hj.2
    change j < (arena).pairBase+(arena).pairStride*(L.alphabet*L.alphabet) at high
    have eqn : (arena).pairBase+(arena).pairStride*(L.alphabet*L.alphabet) = (arena).cellBank := by
      rw [Nat.mul_comm (arena).pairStride,←pow_two]; rfl
    exact kept t j ((high.trans_le eqn.le).trans_le (arena).separated.2.2.2.2.2)
  have newFrame (t : Fin (R+1)) : Frame.resident {(fr t) with count:=readings (loaded t) ((pub t 0).val+46)}
      (readings (pub t)) (readings (loaded t)) := by
    have orig := frameWords t
    dsimp only [Frame.resident] at orig ⊢
    exact ⟨rfl,(below t 78 (by decide)).trans orig.2.1,(below t 79 (by decide)).trans orig.2.2.1,
      (below t 80 (by decide)).trans orig.2.2.2.1,(below t 45 (by decide)).trans orig.2.2.2.2.1,
      (below t 81 (by decide)).trans orig.2.2.2.2.2.1,(below t 82 (by decide)).trans orig.2.2.2.2.2.2.1,
      (below t 83 (by decide)).trans orig.2.2.2.2.2.2.2.1,(below t 84 (by decide)).trans orig.2.2.2.2.2.2.2.2⟩
  obtain ⟨E,cert⟩ := V.arena_dictionary R raw header profile cells cables maxRows stride table B task sw bw pub mac
    (fun t => (init t).val.2.1) loaded room newWords newViews boot newFrame
    (fun t => (below t 47 (by decide)).trans (tableWord t)) (fun t => (below t 71 (by decide)).trans (dstWord t)) word fixed
  let c := ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply
  let J := Equiv.piCongrRight (fun t => CubeDeck.prepend table c (init t))
  refine ⟨E.trans J,fun f => ?_⟩
  obtain ⟨teams,prod⟩ := cert f
  refine ⟨fun t => ?_,prod⟩
  obtain ⟨bits,charge,prepared,sources⟩ := teams t
  change DiagonalResidueRAM.TraceOK ((init t).val.1++(E f t).val.1) _ ((init t).val.1++(E f t).val.1).length ∧ traceCost ((init t).val.1++(E f t).val.1) ≤ _ ∧ _
  exact ⟨by simpa only [List.nil_append,List.length_append] using (ok t).append bits,
    (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add (cost t) charge),prepared,sources⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeInputs
section
/-! # True signed-arena finite field lookup after the reconstructed physical team return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally FiniteEvaluator RoutingISA
open VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (u : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)

local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar
local notation "fresh" => CubeArena.Layout.stop ar
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))

/-- The field plan uses the same signed task layout, fixed scalar ID table and sparse
fragment reservation as the machine's length-only extension. -/
noncomputable def signedPlanArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ)
    (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (p : SignedTaskArena.Parameters) : SignedTaskArena.Layout :=
  ⟨planArena L R header profile cells cables maxRows stride,CubeDeck.entry table,p⟩

local notation "signed" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "f" => SignedTaskArena.Layout.lookupFrame signed (List.length (teamPairs V R raw u))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (SignedTaskArena.Layout.after signed)

/-- The exact lookup whose descriptor and reference outputs follow all fragment,
report and private call reservations in the signed evaluator. -/
noncomputable def signedInputs :=
  V.cubeInputs R raw u packet f rfl table fresh dst

local notation "Y" => signedInputs V R raw u header profile cells cables maxRows stride table params

set_option maxHeartbeats 1600000 in
/-- For an allocated signed layout every original lookup operand is in the
primary frame, the earlier packet/triple area, or the actual fixed field deck. -/
theorem signedRead_location (pub : Arg → Word w) {addr : ℕ} (read : CubePacket.ReadAt Y pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨ (packet ≤ addr ∧ addr<(ar).cellBank) ∨
      (fresh ≤ addr ∧ addr<CubeConstants.arenaEnd fresh (CubeDeck.entry table)) := by
  let A := V.bankData R raw packet single
  have bounded : (V.teamPairs R raw u).length ≤ (ar).vertexCap :=
    (congrArg List.length (V.numbered_pairs R raw u)).symm ▸ CubeAllocation.team_count ar axis number u.val
  exact CubeAllocation.read_location_frame ar table f dst rfl A rfl bounded (V.teamVisit R raw packet u)
    (fun i => ⟨((V.teamPairs R raw u).get i).1,rfl⟩) D pub read

set_option maxHeartbeats 1600000 in
/-- Source readiness and all generated lookup addresses for the signed task windows,
including the physical fragment area preceding those windows. -/
theorem signed_cube_of_readback (pub : Arg → Word w) (initial mem : Memory w) (offsets control : ℕ)
    (read : CubeTriple.Readback (l := (ar).scanner (pub 0).val u.val (axis).val (ar).rowSelectorBits)
      (V.bankData R raw packet single) number (ar).powerBase (ar).vertexBase (ar).publicBase initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (frameWords : Frame.resident {f with count := readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47) = CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
    (dstWord : readings initial ((pub 0).val+71) = dst)
    (primary : (pub 0).val+112 ≤ header) (fit : (signed).after.packed ≤ 2^w)
    (countRoom : (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth) :
    CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y ((signed).tasks u.val (pub 0).val offsets control) := by
  let A := V.bankData R raw packet single
  have length := congrArg List.length (V.numbered_pairs R raw u)
  have bounded : (V.teamPairs R raw u).length ≤ (ar).vertexCap := length.symm ▸ CubeAllocation.team_count ar axis number u.val
  have place : (ar).publicBase ≤ fresh := (ar).separated.2.2.2.1.trans ((Nat.le_add_right ..).trans (ar).separated.2.2.2.2.2)
  have triple := V.team_triples R raw u packet single (ar).vertexBase mem read.triples
  have views x (who : V.owners R raw.1.1 (x.row axis).1=u) := read.views x (congrArg Fin.val who)
  have deck := read.deck table f f fresh place boot
  have frame := read.resident f (pub := pub) rfl length.symm frameWords
  obtain ⟨frameRoom,deckRoom,tripleRoom,banks,rows,refs,word⟩ :=
    (signed).lookup_rooms A rfl bounded countRoom digits primary fit
  have ranges := (signed).lookup_sources u.val (pub 0).val offsets control A rfl bounded
  exact ⟨V.cubeInputs_original R raw u packet f rfl table fresh dst single deck frame triple views
    ((read.field 47 (by decide) (by decide)).trans tableWord) ((read.field 71 (by decide) (by decide)).trans dstWord)
    frameRoom deckRoom tripleRoom (fun j => banks ((V.teamPairs R raw u).get j).1) rows refs word,
    V.cubeInputs_sources R raw u packet f rfl table fresh dst _ ranges.1 ranges.2.1
      (fun j => ranges.2.2 ((V.teamPairs R raw u).get j).1)⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenControls
section
/-! # Reading the two marked sort banks and the signed controls after host scatter

Only the physical endpoint cells are written by the host copy. The compact
bundle producer then writes the allocated range and row tables. Consequently
the geometry's stable-sort certificate and the signed controls supply the
actual subroutine inputs at both boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellPacketGeometry RoutingISA.CellPacket

/-- Reading the same two physical banks preserves the complete stable bundle
certificate, including the exact range and source words for each global cell. -/
theorem SectionSpec.transfer {C N b dest : ℕ} {owner : Fin N → Fin C} {header : Fin N → BundleHeader}
    {rect : C+6*N+C ≤ 2^b} {m m' : ℕ → ℕ} (h : SectionSpec rect owner header m dest)
    (keep : ∀ a, dest ≤ a → a < dest+2^b+2^b → m' a=m a) : SectionSpec rect owner header m' dest := by
  have rank (i : Fin (2^b)) : m' (dest+(2^b+i.val)) = m (dest+(2^b+i.val)) := by
    have hi := i.isLt
    exact keep _ (by omega) (by omega)
  refine ⟨fun i => (rank i).trans_lt (h.rankBound i),fun c => ?_,fun c => ?_⟩
  · simpa only [rank] using h.markerOrder c
  · obtain ⟨len,words⟩ := h.cell c
    simp only [sectionRange] at len words
    simp only [sectionRange,rank]
    refine ⟨len,fun i => ?_⟩
    have hi := i.isLt
    have ordered := h.markerOrder c
    have stop := h.rankBound (Markers.stop rect c)
    change m' (dest+m (dest+(2^b+(Markers.start rect c).val))+1+i.val) = _
    rw [keep _ (by omega) (by omega)]
    exact words i

end Packing.BottomReports.BundleSort

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}

/-- The ten ordinary frame locations consumed by the two physical producers. -/
structure Layout.OpenFields (t : Layout) (team frame offsets control live ports bundles : ℕ) (m : ℕ → ℕ) : Prop where
  teamWord : m frame=team
  cells : m (frame+15)=t.cube.cells
  bundlesWord : m (frame+66)=bundles
  banks : m (frame+72)=t.cube.hostDirectory
  offsetsWord : m (frame+87)=offsets
  cables : m (frame+7)=t.cube.cables
  liveWord : m (frame+65)=live
  portsWord : m (frame+1)*m (frame+67)=ports
  controlWord : m (frame+92)=control

/-- The routing header gives the cable, offset and live pointers. The remaining
operands are the processor team, cell and bundle counts, physical bank and
secondary-control pointers from the signed frame. -/
theorem Layout.OpenFields.of_header {origin : ℕ} {m : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin t.cube.cables t.cube.cells bundles m)
    (teamWord : m frame=team) (cells : m (frame+15)=t.cube.cells) (bundle : m (frame+66)=bundles)
    (bank : m (frame+72)=t.cube.hostDirectory) (portsWord : m (frame+1)*m (frame+67)=ports)
    (ctrl : m (frame+92)=control) :
    t.OpenFields team frame (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends control
      (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).livePairs ports bundles m :=
  ⟨teamWord,cells,bundle,bank,hdr.ends,hdr.edges,hdr.livePairs,portsWord,ctrl⟩

/-- The raw frame remains sufficient on any later image preserving its actually
addressed words. In particular the private count at index 46 is unrestricted. -/
theorem Layout.OpenFields.transfer {m m' : ℕ → ℕ} (h : t.OpenFields team frame offsets control live ports bundles m)
    (keep : ∀ i ∈ [0,1,7,15,65,66,67,72,87,92], m' (frame+i)=m (frame+i)) :
    t.OpenFields team frame offsets control live ports bundles m' := by
  have first := keep 0 (by decide)
  simp only [Nat.add_zero] at first
  exact ⟨first.trans h.teamWord,(keep 15 (by decide)).trans h.cells,(keep 66 (by decide)).trans h.bundlesWord,
    (keep 72 (by decide)).trans h.banks,(keep 87 (by decide)).trans h.offsetsWord,
    (keep 7 (by decide)).trans h.cables,(keep 65 (by decide)).trans h.liveWord,
    by rw [keep 1 (by decide),keep 67 (by decide),h.portsWord],(keep 92 (by decide)).trans h.controlWord⟩

/-- The four directory words and eight row-control operands are the actual
published signed vector, for every team and every number of retained bundles. -/
theorem Layout.OpenFields.inputs {m : ℕ → ℕ} (f : t.OpenFields team frame offsets control live ports bundles m)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) :
    (t.bundleLayout frame control bundles).loaded frame m ∧ (t.controlRows team frame offsets control live ports).Fields m := by
  exact ⟨⟨rfl,f.cells,f.bundlesWord,f.controlWord,ctl 18,ctl 19,ctl 20,ctl 21⟩,
    ⟨⟨f.teamWord,f.cells,f.banks,f.offsetsWord,f.cables,f.liveWord,f.portsWord,f.controlWord⟩,
      ⟨ctl 11,ctl 12,ctl 13,ctl 14,ctl 15,ctl 16,ctl 17,ctl 18⟩⟩⟩

variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BundleHeader)

local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- Geometry and signed frame at the entry of the suffix imply all memory
preconditions of both directory writers on their actual intermediate images. -/
theorem Layout.open_inputs_read {m : ℕ → ℕ} (f : t.OpenFields team frame offsets control live ports bundles m)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val)
    (rect : t.cube.cells+6*bundles+t.cube.cells ≤ 2^b)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec rect owner header m t.p.bundlePayload)
    (primary : frame+112 ≤ t.cube.cellBank) (directory : control+37 ≤ t.cube.cellBank)
    (sorted : t.p.bundleInverse+2^b ≤ t.cube.cellBank)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    (H).bundles.loaded frame (OpenSuffix.hostImage frame m) ∧
      (H).bundles.Sections (H).groups (H).sortWidth (OpenSuffix.hostImage frame m) ∧
      BundleDirectory.«prefix» (H).groups (H).bundles.cells=(H).bundles.bundles ∧
      (H).control.Fields ((H).bundleImage frame m) := by
  have host (a : ℕ) (lo : a<t.cube.cellBank) : OpenSuffix.hostImage frame m a=m a :=
    HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (lo.trans_le (hostDest i hi side own)))
  have retained := sort.transfer (m':=OpenSuffix.hostImage frame m) (fun a _ hi => host a (by omega))
  have loaded := (f.transfer t (fun i hi => host _ (by simp at hi; omega))).inputs t
    (fun i => (host _ (by have := i.isLt; omega)).trans (ctl i))
  have deck := t.constants_le_before
  have cell := t.cube.separated.2.2.2.2.2
  have base : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before le_rfl rfl rfl rfl rfl
  have after (a : ℕ) (lo : a<t.cube.cellBank) : (H).bundleImage frame m a=m a :=
    ((H).bundles.image_outside _ _ _ _ (.inl (lo.trans_le (cell.trans (base.trans (deck.trans clear.ranges)))))
      (.inl (lo.trans_le (cell.trans (base.trans (deck.trans clear.bundles)))))).trans (host a lo)
  have fields := (f.transfer t (fun i hi => after _ (by simp at hi; omega))).inputs t
    (fun i => (after _ (by have := i.isLt; omega)).trans (ctl i))
  exact ⟨loaded.1,(H).bundles.sections_of_sort owner header rect _ bank retained,
    BundleDirectory.prefix_groups owner header,fields.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenReady
section
/-! # Complete signed precondition of the four-program cube suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BundleHeader)

local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- The true header fields, the marked sort from the physical geometry, and the
numerical allocation suffice to execute the complete suffix. Each intermediate
load is discharged on the actual memory image of its preceding instructions. -/
theorem Layout.ready_of_signed {m : ℕ → ℕ} (fields : t.OpenFields team frame offsets control live ports bundles m)
    (controlWords : ∀ i : Fin 37, m (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header m t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame m) (padFit : (Padding.Layout.fromFrame frame m).Fits w m)
    (hostFit : (HostScatter.Layout.fromFrame frame m).Fits w m)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    OpenSuffix.Ready (H) frame m w := by
  obtain ⟨hdr,banks,_⟩ := t.open_table_order
  have low : frame+112 ≤ t.cube.cellBank := by have := room.primary; omega
  obtain ⟨load,sections,total,rows⟩ := t.open_inputs_read owner header fields controlWords room.markers bank sort
    low (room.controlEnd.trans hdr) (room.rankEnd.trans hdr) hostDest
  exact ⟨padding,padFit,hostFit,padding.frameEnd,padding.declarationEnd,load,room.bundle_fit,sections,total,
    rfl,rows,room.controls_fit team⟩

/-- The profile bank certificate and signed controls can be read at their
original execution. Their entire lower geometry region and the ten indicated
frame fields suffice at entry to the post-ownership suffix. -/
theorem Layout.ready_of_resident {m profile : ℕ → ℕ}
    (fields : t.OpenFields team frame offsets control live ports bundles profile)
    (controlWords : ∀ i : Fin 37, profile (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header profile t.p.bundlePayload)
    (frameWords : ∀ i ∈ [0,1,7,15,65,66,67,72,87,92], m (frame+i)=profile (frame+i))
    (geometry : ∀ a, control ≤ a → a<t.cube.header.header → m a=profile a)
    (payload : control ≤ t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame m) (padFit : (Padding.Layout.fromFrame frame m).Fits w m)
    (hostFit : (HostScatter.Layout.fromFrame frame m).Fits w m)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    OpenSuffix.Ready (H) frame m w := by
  have retained := sort.transfer (m':=m) (fun a lo hi => geometry a (payload.trans lo)
    (by have h := room.rankEnd; omega))
  exact t.ready_of_signed owner header (fields.transfer t frameWords) (fun i =>
    (geometry _ (Nat.le_add_right ..) (by have h := i.isLt; have hc := room.controlEnd; omega)).trans (controlWords i))
    room bank retained padding padFit hostFit hostDest

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPreparationWeight
section
/-! # Field weights of the real preparation paths

Each accepted sequence of public reads, routing choices, packet scatters and
report guesses contributes a unit before the private calls. The proof follows
the actual instruction counter and registers, including every binary choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor BorderVNP.Cube BorderVNP.Cube.Tally
open private groups_native owned_native from OAI.Fused.W0008

variable {F : Type*} {dim b h K d w p r m g a k : ℕ} {Q Γ : Type}

private theorem native_sign (action : CallAction w (PrivateRAM.LogConfig w p r))
    {bits old t sg} (step : (TeamOpcode.nativeAction action).advance bits old = some (t,sg)) :
    sg=.plus := by
  cases action with
  | finish v => cases v <;> contradiction
  | reject => contradiction
  | _ =>
    cases bits with
    | nil => cases old with
      | nil => simp_all [TeamOpcode.nativeAction,Instr.advance]
      | cons x xs => cases xs <;> simp_all [TeamOpcode.nativeAction,Instr.advance]
    | cons bit bs => cases bs <;> cases old <;> simp_all [TeamOpcode.nativeAction,Instr.advance]

private theorem path_native [Field F] (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m a) (fuel : ℕ)
    (tags : ∀ pc, P.tag pc=.native) (s : TeamOpcode.State w p r) (es : List (TeamRAM.Event w))
    (valid : Local (P.fetch pub (TeamSiteEvents.macros lib fuel)) s es) :
    pathProduct P pub lib ret fuel s es = 1 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨_,next,advance,rest⟩ := valid
    have hp : e.sign=.plus := by
      have step := advance
      simp only [TeamOpcode.Program.fetch,tags] at step
      split at step
      · exact native_sign _ step
      · cases step
    have factor : eventWeight lib ret fuel (TeamOpcode.prepare P pub s).1 e=1 := by
      simp only [TeamOpcode.prepare,tags]
      split <;> simp [eventWeight,hp,Sign.value]
    simpa only [pathProduct,foldEvents,advance,factor,one_mul] using ih next rest

/-- All physical paths in a program compiled entirely to ordinary native tags
have field weight one, with the complete original choice and probe chronology. -/
theorem weight_native [Field F] (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : Returns Q Γ F m 8) (fuel : ℕ) {c s mem es t mt}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) c s mem es t mt) (native : c.nativeOnly=true) :
    weight pub lib ret fuel c s es=1 :=
  path_native _ _ _ _ _ (c.program_tag_native native) _ _ (execute_spec run.execute).1

/-- Every instruction in the assembled field evaluator preceding its validators
and field-return calls has an ordinary native opcode. -/
theorem preparation_nativeOnly [Fintype F] (table : TableEntry dim b h K d → F) :
    (preparation table).nativeOnly=true := by
  have constants := (CubeConstants.install (fun e => CubeWord.encode (table e))).nativeOnly_of_unsigned
    (CubeConstants.install_unsigned _).1
  simp only [preparation,preparationStages,List.foldr,openCells,Code.block,Code.nativeOnly,constants,groups_native,owned_native,
    show preparePins.nativeOnly=true by decide,show Evaluator.epochPlacement.nativeOnly=true by decide,
    show Packing.Directory.ISA.program.nativeOnly=true by decide,show Evaluator.route.nativeOnly=true by decide,
    show Padding.verify.nativeOnly=true by decide,show HostScatter.program.nativeOnly=true by decide,
    show Packing.BundleDirectory.program.nativeOnly=true by decide,show CellControlRows.program.nativeOnly=true by decide,
    show prepareTasks.nativeOnly=true by decide,Bool.and_self]

/-- The authentic positive-branch prefix contributes one and each of its events
costs at most one binary choice and zero extra word probes. -/
theorem preparation_weight [Field F] [Fintype F] (table : TableEntry dim b h K d → F)
    (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : Returns Q Γ F m 8) (fuel : ℕ)
    {s mem es t mt} (run : Runs pub (TeamSiteEvents.macros lib fuel) (preparation table) s mem es t mt) :
    weight pub lib ret fuel (preparation table) s es=1 ∧ TeamContraction.Within (traceCost es) 0 1 es :=
  ⟨weight_native pub lib ret fuel run (preparation_nativeOnly table),run.nativeOnly_limits (preparation_nativeOnly table)⟩

open RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical

variable [Field F] [Fintype F] (table : TableEntry dim b h K d → F)
variable (pub : Arg → Word w) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
variable (N : ℕ) (bank : Bank w) {pre hs : List (TeamRAM.Event w)} {post loaded : Bank w} {after mb : Memory w}
local notation "cfuel" => CompactMachine.nativeClock N
local notation "clib" => Cells.library F
local notation "cret" => Cells.terminals F
local notation "mac" => TeamSiteEvents.macros (w := w) clib cfuel

variable (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) wideStartup bank (Evaluator.processorMemory fields w) pre post after)
variable (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock N)) readBroadcast post after hs loaded mb)
variable (stable : f.Stable (readings loaded)) (high : (mb f.dst).val ≠ 0)
variable (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks)
local notation "startBank" => Function.update loaded 10 (mb f.dst)
local notation "remaining" => ticks-(pre.length+hs.length+2)
local notation "M" => Evaluator.processorMachine (program table) pub mac bank fields
local notation "Prefix" => Evaluator.BoundedReturns (preparation table) pub mac startBank mb remaining burst clock

include startup header stable high fit

/-- Every true bounded preparation history contributes the field values of its
owned validators, its scalar count readback, and the table entries selected by
its actual cube visits. -/
theorem program_positive_factors (wide : 2*Fintype.card F<w) (privateFit : 2*Fintype.card F<cfuel)
    (oneWord : 1≤TeamScales.width N (1/2)) (words : TeamScales.width N (1/2) ≤ burst) (choices : N^25 ≤ clock) :
    letI := Fintype.ofFinite Prefix
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    ∀ (X : Prefix → Cells.Inputs F) (Y : Prefix → CubePacket.Inputs dim b h K d F),
      (∀ x : Prefix, let mem := x.val.val.2.2
        Cells.Prepared (X x) pub mem N ∧ CubePacket.Prepared (Y x) pub mem ∧
          CubePacket.Sources (Y x) (X x).layout ∧ (Y x).entry = table ∧
          (X x).validatorCost pub mem+(X x).scalarCost+(Y x).cost ≤ remaining-traceCost x.val.val.1) →
      (∑ p : NativePath M ticks burst clock, weight pub clib cret cfuel (program table) bank p.val) =
        ∑ x : Prefix, let mem := x.val.val.2.2
          let localFrame := CellDispatch.Frame.ofMemory pub mem
          ((((localFrame.ownedRows mem 0 localFrame.count).map (fun i => ((X x).cells i).weight)).prod : ℤ) : F) *
              (X x).outputs.prod * ∏ i, table (((Y x).visits i).entry (Y x).demand) := by
  intro X Y prepared
  apply (program_positive_prepared table pub fields f N bank startup header stable high ticks burst clock fit
    wide privateFit oneWord words choices X Y prepared).trans
  apply Finset.sum_congr rfl
  intro x _
  rw [(preparation_weight table pub clib cret cfuel x.val.property).1,one_mul]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportFactors
section
/-! # Numerical value of the actual finite field report continuations

The full native task history is indexed by the matrices guessed at its owned
cells. After each such history the signed compact validators and scalar readers
act on the resulting RAM. The owned cube data survive these histories, so all
of them use the same numerical product of addressed cube entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped Classical BigOperators

variable {F : Type*} [Field F] [Fintype F] {w n b h K s : ℕ}

/-- The signed checks on the compact cell inputs, cast to the field and multiplied
by the actual scalar-report readback from the same owned rows. -/
noncomputable def Cells.Inputs.hostFactor (X : Cells.Inputs F) (pub : Arg → Word w) (mem : Memory w) : F :=
  let f := CellDispatch.Frame.ofMemory pub mem
  ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod

namespace TaskReadback

open CellPacket.Supplement

variable (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (N : ℕ)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ)
variable (start : Setup pub mem reports rows tasks supp count controls)
variable {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
variable (original : CubePacket.Prepared Y pub mem) (fields : reports.scalars=Fintype.card F)

section
variable (codec : Cells.Codec)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank mem
local notation "Values" => Matrices F reports.digits rows

include start placed original fields in
/-- Exact field sum of the two final pieces of the assembled positive branch,
beginning immediately before the real report choices. -/
theorem report_factors_for (ticks burst clock : ℕ) (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ E : Values ≃ Hist, (∀ c : Values, ∀ i : Fin rows.length,
      ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N codec ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel (.seq prepareTasks privateReturns) bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i := by
  obtain ⟨decode,physical⟩ := return_equiv pub mac Y reports rows tasks supp count controls bank mem start placed original
  have sized (i : Fin rows.length) : rows[i].bits.length=reports.digits*Fintype.card F := by
    obtain ⟨_,_,_,_,dim⟩ := start.rooms i
    simpa only [fields,Nat.mul_comm] using dim
  let E := (matrixEquiv F reports.digits rows sized).trans decode.symm
  have bits (c : Values) : (matrixEquiv F reports.digits rows sized c).val=(E c).val.1.flatMap TeamRAM.Event.choices := by
    simpa only [E,Equiv.trans_apply,Equiv.apply_symm_apply] using (physical (E c)).1
  refine ⟨E,fun c i => ?_,?_⟩
  · rw [← bits c]
    exact matrixEquiv_read F reports.digits rows sized c i
  · intro X done
    have choices : 1 ≤ clock := by
      have pos : N≠0 := by rintro rfl; norm_num [TeamScales.width,Real.zero_rpow] at oneWord
      exact (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero pos)).trans choiceCap
    let Bnd := Evaluator.BoundedReturns prepareTasks pub mac bank mem ticks burst clock
    let := Fintype.ofFinite Bnd
    have within (c : Values) : Within ticks burst clock (E c).val.1 :=
      ((E c).property.nativeOnly_limits (by decide)).mono (by have := (done c).2.2; omega) (Nat.zero_le _) choices
    let real : Values ≃ Bnd := E.trans ⟨fun x => ⟨x,by simpa only [Equiv.apply_symm_apply] using within (E.symm x)⟩,
      Subtype.val,fun _ => rfl,fun _ => rfl⟩
    rw [boundedWeight_seq,← real.sum_comp,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨cells,src,time⟩ := done c
    have observed := (physical (E c)).2.1
    have after := CubePacket.Prepared.post (X c) cells Y observed src
    change weight pub lib ret fuel prepareTasks bank (E c).val.1 *
        boundedWeight pub lib ret fuel privateReturns (E c).val.2.1 (E c).val.2.2 (ticks-traceCost (E c).val.1) burst clock =
      (X c).hostFactor pub (E c).val.2.2 * ∏ i, Y.scalar i
    rw [weight_native pub lib ret fuel (E c).property (by decide),one_mul]
    exact CellsCube.bounded_prepared_for (X c) Y pub codec (E c).val.2.1 (E c).val.2.2 N _ _ _ cells after wide privateRoom oneWord
      (by omega) wordCap choiceCap

end

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank mem
local notation "Values" => Matrices F reports.digits rows

include start placed original fields in
/-- Exact field sum of the two final pieces of the assembled positive branch,
beginning immediately before the real report choices. -/
theorem report_factors (ticks burst clock : ℕ) (wide : 2*Fintype.card F<w) (privateRoom : 2*Fintype.card F<fuel)
    (oneWord : 1 ≤ TeamScales.width N (1/2)) (wordCap : TeamScales.width N (1/2) ≤ burst)
    (choiceCap : N^25 ≤ clock) :
    ∃ E : Values ≃ Hist, (∀ c : Values, ∀ i : Fin rows.length,
      ((Reports.rebit rows ((E c).val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∀ X : Values → Cells.Inputs F, (∀ c : Values, let out := E c
        Cells.Prepared (X c) pub out.val.2.2 N ∧ CubePacket.Sources Y (X c).layout ∧
        traceCost out.val.1+(X c).validatorCost pub out.val.2.2+(X c).scalarCost+Y.cost ≤ ticks) →
      boundedWeight pub lib ret fuel (.seq prepareTasks privateReturns) bank mem ticks burst clock =
        (∑ c : Values, (X c).hostFactor pub (E c).val.2.2) * ∏ i, Y.scalar i :=
  report_factors_for pub bank mem N Y reports rows tasks supp count controls start placed original fields .dense
    ticks burst clock wide privateRoom oneWord wordCap choiceCap

end TaskReadback
end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end
