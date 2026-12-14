-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0048
import OAI.Fused.W0029
import OAI.Fused.W0054
import OAI.Fused.W0046
import OAI.Fused.W0050
import OAI.Fused.W0044
import OAI.Fused.W0036
import OAI.Fused.W0008
import OAI.Fused.W0020
import OAI.Computability.BorderVNP.DiagonalNativeTallyClock
import OAI.Computability.BorderVNP.DiagonalTallyReturningOperands
import OAI.Fused.W0035
import OAI.Fused.W0016
import OAI.Fused.B0325
import OAI.Fused.W0019

-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeArgumentRoster
section
/-! # Dispatch owner readback on the complete native signed argument stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- All genuine returns from the three argument writers have the published packed
pointers and words at the exact memory produced by their consecutive execution. -/
theorem SparseCallInput.return_memory (src : SparseCallInput pub m)
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    r.val.2.2=TypedBatch.written src.compressed src.tasks src.count := by
  obtain ⟨es,t,first,_,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m src.merge src.frame src.pointer src.length src.base
    src.indirect src.taskRoom src.controlRoom src.source src.apart
  let patched := written m src.merge src.count
  obtain ⟨bs,u,mu,second,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) t patched src.layout src.owned
    src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have same : mu=src.compressed := funext fun a => Fin.ext (congrFun (effect.trans src.image.symm) a)
  subst mu
  obtain ⟨xs,v,last,_,_⟩ := TypedBatch.entry_run pub mac u src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact (r.property.unique_of_deterministic (by decide) (first.seq (second.seq last))).2.2

/-- From the true sparse source and its actual encoded writes, the final native
typed return reads the same complete roster as the preceding patched memory. -/
theorem SparseCallInput.return_roster (src : SparseCallInput pub m) (f : Frame) (owner : ℕ → ℕ)
    (old : OwnerTable pub (written m src.merge src.count) f owner)
    (registers : ∀ i < src.layout.count, ∀ k ∈ [0,14,15], (src.owned i).Outside src.layout i (src.layout.frame+k))
    (owners : ∀ i < src.layout.count, ∀ j < f.count, (src.owned i).Outside src.layout i (f.address j))
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  let patched := written m src.merge src.count
  have keep (a : ℕ) (clear : ∀ i < src.layout.count, (src.owned i).Outside src.layout i a) :
      src.compressed a=patched a := by
    apply Fin.ext
    change readings src.compressed a = readings patched a
    rw [src.image]
    exact SparseExterior.written_preserve src.layout src.owned (readings patched) (i:=0) (Nat.zero_le _) a
      fun i _ hi => clear i hi
  have compact : OwnerTable pub src.compressed f owner := old.kept
    (fun k hk => keep _ (src.root ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)
  rw [src.return_memory r]
  obtain ⟨frame,column⟩ := src.typed.control.survives
  rw [compact.frame] at column
  refine ⟨frame.trans compact.frame,fun i hi => ?_⟩
  change (TypedBatch.written src.compressed src.tasks src.count (f.address i)).val=_
  rw [column i hi]; exact compact.atRow i hi

/-- On an actual return of the six signed argument stages, the full native row
count, order and ownership are precisely the ones read by the real typed-task
builder. The allocator's three disjoint windows prove preservation of both the
owner and frame columns through the subsequent sparse writes. -/
theorem ownerTable_on_arguments {Site : Type} (r : Returns SignedPrep.arguments pub mac s m)
    (rows : CellControlRows.Layout) (arena : SignedTaskArena.Layout) (ctl : ℕ)
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm r
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2,
    (pub 0).val=rows.frame → rows.toLayout.Fields old → rows.toLayout.Room old w →
    (∀ c < rows.cells, old (rows.sorted+rows.padded+(rows.stops+c))-old (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) →
    rows.frame+16 ≤ rows.sorted → rows.frame+16 ≤ rows.merged →
    rows.sorted+rows.padded ≤ rows.calls → rows.merged+rows.cells ≤ rows.calls →
    src.merge=(fun i => (produced rows old p geom extra i).cell) → src.count=rows.before old rows.cells →
    src.layout=SparseExterior.batchLayout arena rows.frame ctl src.count →
    (∀ i < src.count, (src.owned i).global < arena.fragments.cells) →
    (∀ i < src.count, (src.owned i).field.bytes.length ≤ arena.fragments.stride) →
    rows.frame+112 ≤ arena.fragments.external → rows.calls=arena.before.limit → rows.cells ≤ arena.cube.cells →
    OwnerTable pub r.val.2.2 ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner old) := by
  intro parts old src fp fields room span low low' high high' merge count layout global width early calls cells
  obtain ⟨es,t,mt,builder,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2 rows.toLayout
    fp fields room
  have actual : readings parts.2.1.val.2.2=rows.toLayout.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) builder).2.2]
    exact image
  let f := Frame.mk rows.team rows.calls rows.cells
  have patched : OwnerTable pub (written parts.2.1.val.2.2 src.merge src.count) f (rows.owner old) := by
    rw [merge,count]
    exact ownerTable_supplemented rows old p geom extra fp fields room actual span ⟨low,low'⟩ ⟨high,high'⟩
  have guards := SparseExterior.frame_owners_outside arena rows.frame ctl src.count src.owned f global width early calls cells
  have result := src.return_roster f (rows.owner old) patched (by
    rw [layout]
    intro i hi k hk
    have small : k < 112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact guards.1 i hi k small) (by rw [layout]; exact guards.2) parts.2.2
  have endState := congrArg (fun r : Returns SignedPrep.arguments pub mac s m => r.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply r)
  change parts.2.2.val.2.2=r.val.2.2 at endState
  rw [←endState]; exact result

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReportReconstruction
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The physical per-team suffix returned by the joint native report bijection -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {w : ℕ}

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
    (constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u))

local notation "Q" => Matching ar owners decl raw
set_option quotPrecheck false in
local notation "End" => OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2)

/-- On any simultaneous proposal, the suffix for each team consists of its
selected four control calls, sampled chronological report, and actual fitted
argument return after those same report words. -/
theorem nativeOwnedReportEquiv_rebuilt (owned : End ≃ Q) (pins : Q → Prop)
    (controlsAt : Q → Fin (R+1) → OpenSuffix.Inputs)
    (controlPaths : ∀ a : Q, let z := owned.symm a
      OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a))
    (data : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
      LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2)
    (a : Subtype pins) (rows : (u : Fin (R+1)) → ReportAssignments (data a u).cells) (u : Fin (R+1)) :
    let physical := owned.symm a.val u
    let ctl := ((controlPaths a.val).returns.mpr a.property).some u
    let d := data a u
    let tail := (fittedReportTailEquiv ctl (d.seed ctl) (d.argumentsFit ctl)).symm (rows u)
    let input := (nativeOwnedReportEquiv ar owners decl raw id pub mac reg mem constants owned pins
      controlsAt controlPaths data).symm ⟨a,rows⟩
    input u=(inputCut id (pub u) (mac u) (constants u)).symm ⟨physical,tail⟩ := by
  rfl

/-- Unsorting the declared report rows restores the unique compatible
physical word table and leaves every proposed report on its original team. -/
theorem jointRowReportsEquiv_rebuilt
    (pins : ∀ raw : SharedWords ar decl, Matching ar owners decl raw.val → Prop)
    (layout : ∀ (raw : SharedWords ar decl), Subtype (pins raw) → Fin (R+1) → ReportLayout)
    (cells : ∀ (raw : SharedWords ar decl) (a : Subtype (pins raw)) (u : Fin (R+1)), List (ReportCell (layout raw a u)))
    (pn : PinnedDeclared ar owners decl pins)
    (rows : let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
      (u : Fin (R+1)) → ReportAssignments (cells x.1 x.2 u)) :
    let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
    (jointRowReportsEquiv ar owners decl pins layout cells).symm ⟨pn,rows⟩=⟨x.1,x.2,rows⟩ := by
  rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedTerminalPayload
section
/-! # Scalar counts on the record payload of the full enriched physical history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BigOperators BorderVNP.Epoch.Cube
open private move from OAI.Computability.BorderVNP.DiagonalFactoryReplay
attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate nested team labels in the actual outer recursion. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

omit [∀ j, Fintype (W j)] in
private theorem transported_bound {n : ℕ} {c : Fin (fan S) → Admissible good n}
    {r : ∀ i, RecordData (c i).val.pack.layout} {p q : ProfileSum (Admissible good (n+1))}
    (eq : p = q) (tag : ∀ j : p.Index, Tracked (Port (fan S) Team (n+1)) Param Gadget exp (p.term j).val.pack.layout)
    (recs : ReturnedFields c r p) (h : ∀ j, PayloadBound (tag j).tags (recs.field j).payload) :
    ∀ j : q.Index, PayloadBound
      ((move (V := fun a => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout) eq tag j).tags)
      (((congrArg (ReturnedFields c r) eq.symm).mpr recs).field j).payload := by
  subst q
  exact h

variable (y : e.Entry → E)
  (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
  (pos : e.Entry → Gadget)

/-- One active enriched outer node preserves the scalar count against the actual
payload recorded by this same node's returned-field operation. -/
theorem node_payloadBound (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (r : ∀ i, RecordData (c i).val.pack.layout) (old : ∀ i, PayloadBound (tag i).tags (r i).payload)
    (q : (M.epoch n c).Index) :
    PayloadBound (advance M y hy pos n c tag q).tags ((M.nodeRecords n c r).field q).payload := by
  let : Fintype (Port (fan S) P n) := portFintype
  let epoch := M n hn
  have h (i : (epoch.choice c).Index) :
      PayloadBound (emit epoch y hy pos c tag i).tags ((epoch.returnedFields c r).field i).payload :=
    EnrichedSiteReplay.term_payloadBound epoch.saveNames y hy pos (epoch.run c) tag r old i
  have eq : M.epoch n c = epoch.choice c := dite_eq_left hn
  unfold advance EnrichedOuter.Machine.nodeRecords
  rw [dite_eq_left hn,dite_eq_left hn]
  exact transported_bound eq.symm (emit epoch y hy pos c tag) (epoch.returnedFields c r) h q

variable [Fintype Hidden] (bottom : Admissible good 0)
  (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
  (fields : RecordData bottom.val.pack.layout)

omit [Fintype Hidden] in
/-- All recursively computed specialized scalar occurrences are covered by the
corresponding original or paid box at the same terminal histogram, even when
several different private bottom assignments share a public transcript. -/
theorem history_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (n : ℕ) (hn : n ≤ T) (z : Fin ((fan S)^n) → Hidden) (q : (packHistory bottom M.epoch n).Index) :
    PayloadBound (Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
      (advance M y hy pos) n z q).tags (M.historyFields bottom fields n q).payload := by
  induction n with
  | zero => exact leaf (z 0)
  | succ n ih =>
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let tags (i : Fin (fan S)) := Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch
      base (advance M y hy pos) n (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)
    let r (i : Fin (fan S)) := M.historyFields bottom fields n (q.1 i)
    exact node_payloadBound M y hy pos n (Nat.lt_of_succ_le hn) c tags r
      (fun i => ih (by omega) (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)) q.2

omit [Fintype Hidden] in
/-- The flattened row-major terminal tag table uses the same site charge as the
true complete public history's accumulated `RecordData.payload`. -/
theorem terminal_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    PayloadBound (terminal M y hy pos bottom base q z).flat.tags (M.historyFields bottom fields T q).payload := by
  have h := history_payloadBound M y hy pos bottom base fields leaf T le_rfl z q
  exact fun v wires _ g => h v wires _ g

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFinishInput
section
/-! # The shared subtotal field at a genuine post-cell native state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize (Operand)
open private finish_det from OAI.Fused.B0324
open scoped BigOperators

variable {T dim width w : ℕ}

/-- The canonical finite bit vector for the actual natural subtotal rows, in
the public team/coordinate/little-endian order. -/
def canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) (i : Fin (T*dim*width)) : Bool :=
  (DiagonalTallyRAM.broadcast width rows).flatten[i.val]'(i.isLt.trans_eq (flat_length rows width).symm)

theorem ofFn_canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) :
    List.ofFn (canonicalSubtotals width rows) = (DiagonalTallyRAM.broadcast width rows).flatten := by
  apply List.ext_getElem (List.length_ofFn.trans (flat_length rows width).symm)
  intro i hi _
  simp only [canonicalSubtotals,List.getElem_ofFn]

/-- Real state and input of the selected-ID and aligned tally suffix. The claim
bank is arbitrary. Its comparison with the local row is performed by the native
program. The operand order and counts come from the actual completed cell path. -/
structure FinishInput (t : Fin T) (rows : Fin T → Fin dim → ℕ) (width : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
    (fields : List (List Bool)) where
  /-- The reserved output arena for this team. -/
  post : AfterTasks
  /-- Address of its copied common subtotal field. -/
  raw : ℕ
  /-- The ordered cell and cube occurrences actually supplied. -/
  operands : List Operand
  /-- Events of the selected-ID and operand producer. -/
  earlier : List (TeamRAM.Event w)
  /-- Registers at entry to the aligned allocator. -/
  bank : Bank w
  /-- Memory at entry to the aligned allocator. -/
  selected : Memory w
  prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
    state mem earlier bank selected
  allocation : AlignedAllocationInput (post.arenaFor operands.length raw dim T t.val width)
    pub selected operands fields post.descriptors
  counts : ∀ c : Fin dim, (post.arenaFor operands.length raw dim T t.val width).localRow operands c = rows t c
  capacity : operands.length ≤ post.bound.operands

variable {t : Fin T} {rows : Fin T → Fin dim → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w} {xs : List (List Bool)}
local notation "Finish" => finishExpansion signedOccurrences
local notation "Result" => Returns Finish pub mac state mem

/-- Every successful finish at this actual native start constrains its own
transmitted row, also on subsequent zero-valued matrix continuations. -/
theorem FinishInput.sound (h : FinishInput t rows width pub mac state mem xs) (z : Result) (c : Fin dim) :
    fieldWord w xs t c = word w (rows t c) := by
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  have check := signedFinish_sound a pub mac state h.bank mem h.selected h.earlier h.operands xs h.post.descriptors
    h.prepare h.allocation z.property c.val c.isLt
  rw [h.counts c,show a.team=t.val from rfl,claimWord_fieldWord a.frame (show a.dim=dim from rfl) xs t c] at check
  exact check.symm

/-- On the canonical subtotal word the linked finish really runs. Its result
retains the complete chronological unsigned trace and all serialized totals at
the fixed, count-independent address read by the residue stage. -/
theorem FinishInput.complete (h : FinishInput t rows width pub mac state mem xs)
    (canonical : xs = DiagonalTallyRAM.broadcast width rows)
    (bounded : ∀ i c, rows i c < 2^width) (sumFit : ∀ c, ∑ i, rows i c < 2^w) :
    ∃ z : Result, let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
      traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim,∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i, rows i c).testBit j).toNat) := by
  subst xs
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  obtain ⟨es,z,mz,run,ticks,neutral,output⟩ := signedFinish_runs a pub mac state h.bank mem h.selected
    h.earlier h.operands h.post.descriptors (traceCost h.earlier) rows h.prepare le_rfl h.allocation h.counts bounded sumFit
  refine ⟨⟨(es,z,mz),run⟩,ticks,neutral,?_⟩
  intro c j hj
  exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ output c j hj

/-- All true finish returns of a fixed post-cell state coincide, down to the
complete event sequence, registers and shared output memory. -/
theorem finish_eq (x y : Result) : x=y := by
  obtain ⟨trace,reg,ram⟩ := x.property.unique_of_deterministic
    (finish_det signedOccurrences signedOccurrences_deterministic) y.property
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFinishClaim
section
/-! # Eliminating exactly one shared claim from all true native finishing runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM
open scoped BigOperators Classical

variable {reserve axes groups cap T dim width w : ℕ}
local notation "Finish" => finishExpansion signedOccurrences

/-- Fix all source profile and cube bits, varying only the proposed shared
subtotal bank as the true native contraction does. -/
def withSubtotals (p : (PositiveFields reserve axes groups cap T dim width)) (raw : (Fin (T*dim*width) → Bool)) : (PositiveFields reserve axes groups cap T dim width) := {p with subtotals := raw}

theorem canonical_tallyWords (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) :
    (p.withSubtotals (canonicalSubtotals width rows)).tallyWords = DiagonalTallyRAM.broadcast width rows := by
  unfold tallyWords withSubtotals
  rw [ofFn_canonicalSubtotals,splitFields_broadcast]

/-- At one genuine collection of post-cell states, the all-team condition is
equivalent to equality of the complete raw common claim with its true bit vector. -/
theorem finishes_iff (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) (pub : Fin T → Arg → Word w)
    (mac : Fin T → TeamOpcode.Macros w 8) (state : Fin T → Bank w) (mem : Fin T → Memory w)
    (input : ∀ u, FinishInput u rows width (pub u) (mac u) (state u) (mem u) p.tallyWords)
    (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w) :
    (∀ u, Nonempty (Returns Finish (pub u) (mac u) (state u) (mem u))) ↔ p.subtotals = canonicalSubtotals width rows := by
  constructor
  · intro returns
    have unique := JointHeader.unique_claim_bits rows wordFit bounded
    have canonical := ofFn_canonicalSubtotals width rows
    apply List.ofFn_inj.mp
    apply Eq.trans _ canonical.symm
    exact unique.unique (y₁:=List.ofFn p.subtotals) (y₂:=(DiagonalTallyRAM.broadcast width rows).flatten)
      ⟨List.length_ofFn,fun u c => (input u).sound (returns u).some c⟩
      ⟨flat_length rows width,fun u c => by rw [splitFields_broadcast,fieldWord_broadcast rows bounded]⟩
  · intro eq u
    have xs : p.tallyWords = DiagonalTallyRAM.broadcast width rows := by
      unfold tallyWords
      rw [eq,ofFn_canonicalSubtotals,splitFields_broadcast]
    exact ⟨((input u).complete xs bounded sumFit).choose⟩

variable (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ)
variable (pub : (Fin (T*dim*width) → Bool) → Fin T → Arg → Word w) (mac : (Fin (T*dim*width) → Bool) → Fin T → TeamOpcode.Macros w 8)
variable (state : (Fin (T*dim*width) → Bool) → Fin T → Bank w) (mem : (Fin (T*dim*width) → Bool) → Fin T → Memory w)
variable (input : ∀ raw u, FinishInput u rows width (pub raw u) (mac raw u) (state raw u) (mem raw u)
    (p.withSubtotals raw).tallyWords)
variable (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w)

/-- The genuinely dependent claim and all actual native finishing histories have
multiplicity exactly one. Even their starting memories may depend on the raw claim. -/
noncomputable def finishClaimEquiv : (Σ raw : (Fin (T*dim*width) → Bool), (u : Fin T) →
    Returns Finish (pub raw u) (mac raw u) (state raw u) (mem raw u)) ≃ Unit := by
  let canonical := canonicalSubtotals width rows
  let result := fun u : Fin T => ((input canonical u).complete (canonical_tallyWords p rows) bounded sumFit).choose
  refine { toFun := fun _ => ()
           invFun := fun _ => ⟨canonical,result⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨raw,path⟩
  have eq : raw=canonical := (finishes_iff (p.withSubtotals raw) rows (pub raw) (mac raw) (state raw)
    (mem raw) (input raw) wordFit bounded sumFit).mp (fun u => ⟨path u⟩)
  subst raw
  exact congrArg (Sigma.mk canonical) (funext fun u => finish_eq (result u) (path u))

/-- The inverse puts the canonical digits on the wire. -/
theorem finishClaimEquiv_raw :
    ((finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()).1 = canonicalSubtotals width rows := rfl

/-- The inverse retains the actual final memory. Its serialized total cells are
at the physical address needed by the entry reader, even when the reader returns zero. -/
theorem finishClaimEquiv_output (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let final := (finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()
    let h := input final.1 u
    (final.2 u).val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
      word w (((∑ v,rows v c).testBit j).toNat) := by
  exact ((input (canonicalSubtotals width rows) u).complete (canonical_tallyWords p rows) bounded sumFit).choose_spec.2.2 c j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFinishTeam
section
/-! # The unique transmitted subtotal bank on a genuine joint private candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {axes box lanes selectors symbols w T n reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- A fixed routing, pin and original private candidate as the shared claim is
varied. Every native prefix carries its actual report and builder memory. The
selected operand receipt counts that same source candidate at each possible claim. -/
structure PositiveClaimCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : (PositiveFields reserve axes groups cap T dim width)) where
  /-- Natural subtotal rows of the original physical source. -/
  rows : Fin T → Fin dim → ℕ
  /-- Physical positive teams at each proposed shared claim. -/
  team : (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The ordered owned cells of the actual team preparations. -/
  joined : ∀ raw (a : (u : Fin T) → (team raw u).Prefix),
    JoinedCells (fun u => (team raw u).pub) (fun u => (team raw u).postMemory) (fun u => (team raw u).generated) a
  /-- Native prefixes and private bit vectors at each claim. -/
  candidate : ∀ raw, PositiveAssignment (team raw) (joined raw)
  /-- The selected operand and allocation receipt at each post-cell state. -/
  input : ∀ raw u, let S := team raw u
    let a := (candidate raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace PositiveClaimCandidate

variable {p : (PositiveFields reserve axes groups cap T dim width)} (X : PositiveClaimCandidate id gen n w p)

/-- The shared bit vector of this candidate’s actual subtotal rows. -/
abbrev canonical := PositiveFields.canonicalSubtotals width X.rows

/-- On all actual finishing states, success is equivalent to transmitting the
one true claim. This comparison precedes and is independent of the lead residue. -/
theorem tallyReturns_iff (raw : (Fin (T*dim*width) → Bool)) :
    (∀ u, (X.team raw u).tallyReturns ((X.candidate raw).1 u)) ↔ raw=X.canonical :=
  PositiveFields.finishes_iff (p.withSubtotals raw) X.rows _ _ _ _ (X.input raw) X.widthFit X.rowFit X.sumFit

/-- The original private cell bank at its true reports. -/
noncomputable abbrev canonicalCellWeight := (X.joined X.canonical (X.candidate X.canonical).1).privateWeight (X.candidate X.canonical).2

/-- For this passing private candidate, the full positive predicate forces and
is forced by its canonical raw field. No condition is imposed on residue values. -/
theorem pass_iff (ok : X.canonicalCellWeight ≠ 0) (raw : (Fin (T*dim*width) → Bool)) :
    positivePass (X.team raw) (X.joined raw) (X.candidate raw) ↔ raw=X.canonical := by
  constructor
  · intro accepted
    exact (X.tallyReturns_iff raw).mp accepted.2
  · rintro rfl
    exact ⟨ok,(X.tallyReturns_iff X.canonical).mpr rfl⟩

/-- The selected native finish used by the actual entry reader stores the sum
of this original candidate's counts at every numbered bit of its fixed output. -/
theorem finish_output (raw : (Fin (T*dim*width) → Bool)) (pass : positivePass (X.team raw) (X.joined raw) (X.candidate raw))
    (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let h := X.input raw u
    ((X.team raw u).finish ((X.candidate raw).1 u) (pass.2 u)).val.2.2
      (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) = word w (((∑ v,X.rows v c).testBit j).toNat) := by
  have eq := (X.tallyReturns_iff raw).mp pass.2
  subst raw
  let h := X.input X.canonical u
  obtain ⟨z,_,_,image⟩ := h.complete (PositiveFields.canonical_tallyWords p X.rows) X.rowFit X.sumFit
  have same := PositiveFields.finish_eq ((X.team X.canonical u).finish ((X.candidate X.canonical).1 u) (pass.2 u)) z
  rw [same]
  exact image c j hj

/-- Forget the only returning shared claim while retaining the full source
candidate. The inverse installs the prescribed digits in precisely its native
prefix family, so the reader can reuse the returned memory above. -/
def sourceClaimEquiv {Source : Type*} (A : Source → PositiveClaimCandidate id gen n w p)
    (ok : ∀ a,(A a).canonicalCellWeight ≠ 0) :
    (Σ a : Source, {raw : (Fin (T*dim*width) → Bool) // positivePass ((A a).team raw) ((A a).joined raw) ((A a).candidate raw)}) ≃ Source where
  toFun x := x.1
  invFun a := ⟨a,(A a).canonical,((A a).pass_iff (ok a) _).mpr rfl⟩
  left_inv := by
    rintro ⟨a,raw,h⟩
    exact congrArg (Sigma.mk a) (Subtype.ext (((A a).pass_iff (ok a) _).mp h).symm)
  right_inv _ := rfl

end PositiveClaimCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
section
/-! # Signed tally time and serialized words on every returning shared claim -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalResidueRAM

/-- A single team's returning aligned program writes the bits of the sum
of the actual claims in the header. Other teams may have guessed arbitrary
rows and the sum is taken at the physical machine word width. -/
theorem aligned_return_claim {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (input : AlignedAllocationInput a pub m os xs p) {es t mt}
    (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, ∀ j<w, mt ((a.bitFrame w).dst+(c*w+j)) =
      word w (((∑ i : Fin a.teams,claimWord (w:=w) a.frame xs i.val c).val.testBit j).toNat) := by
  obtain ⟨_,u,mu,align,_,image,_⟩ := alignTallies_runs pub mac s m _ _ input.seed.2.1 input.seed.2.2.1
    (by have := input.frameFit; omega) (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have h := input.after_align image
  obtain ⟨v,mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) align
  subst v
  subst mv
  obtain ⟨_,q,mq,alloc,_,out,dir,frame,ptr⟩ := allocateTallies_runs a pub mac u mu p h.seed h.fit h.frameFit
  obtain ⟨z,mz,_,_,_,first,ev⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) alloc
  subst z
  subst mz
  have source := a.source_after_allocation pub mu mq os xs p h.fit out dir frame ptr h.operands
    h.operandsDisjoint h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths
  have same := evaluateTallies_sound a pub mac q mq os xs p source ev
  obtain ⟨_,_,_,canonical,_,_,bits⟩ := evaluateTallies_runs a pub mac q mq os xs p source same
  obtain ⟨_,_,rfl⟩ := ev.unique_of_deterministic (by decide) canonical
  exact bits

end DiagonalTallyRAM

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyRAM DiagonalResidueRAM

/-- The real ID and cube-operand writer followed by the signed allocator has a
uniformly charged returning trace, even prior to checking the other teams. Its
serializer always writes the low bits of its own physically asserted column. -/
theorem FinishInput.returned {T dim width w : ℕ} {t : Fin T} {rows : Fin T → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {fields : List (List Bool)} (h : FinishInput t rows width pub mac state mem fields)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
    traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,claimWord (w:=w) a.frame fields i.val c.val).val.testBit j).toNat) := by
  intro a
  obtain ⟨u,mu,ps,tail,order,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) h.prepare
  have ticks := aligned_return_cost a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  have bits := aligned_return_claim a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  refine ⟨?_,fun c j hj => ?_⟩
  · rw [order,show traceCost (h.earlier++tail)=traceCost h.earlier+traceCost tail from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add_left ticks _
  · exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ bits c.val c.isLt j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalClaimFinish
section
/-! # The genuine local finish receipt on an arbitrary returning team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyRAM
open DiagonalTallyMaterialize DiagonalResidueRAM

/-- Build the signed native finish receipt without a passing path on any
other team. The rows here are the actual words in the proposed header.
The native guards force this team's raw operands to have valid coordinates
and unwrapped local sums. Its own row comparison then proves that its
decoded header words are exactly those local sums. -/
theorem localFinishOfReturn {w dim teams width raw : ℕ} (team : Fin teams) (post : AfterTasks)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state start : Bank w) (mem selected : Memory w)
    (events : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem events start selected)
    (seed : SelectedSeed post pub mem raw dim teams team.val width)
    (keep : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied selected post.fresh post.descriptors os)
    (count : (selected ((pub 0).val+35)).val=os.length) (capacity : os.length ≤ post.bound.operands)
    (apart : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (data : DiagonalTallyBits.WordsAt mem raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := post.arenaFor os.length raw dim teams team.val width
    let rows := fun (i : Fin teams) (c : Fin dim) => (claimWord (w := w) a.frame xs i.val c.val).val
    ∃ h : FinishInput team rows width pub mac state mem xs,
      h.post=post ∧ h.raw=raw ∧ h.operands=os ∧ h.earlier=events ∧ h.selected=selected := by
  intro a rows
  obtain ⟨u,mu,_,_,_,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨_,us,mus⟩ := first.unique_of_deterministic (by decide) prepare
  subst u
  subst mu
  have read (i : ℕ) (hi : i ≤ 101) (hne : i≠35) :
      selected ((pub 0).val+i)=mem ((pub 0).val+i) := keep _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by rw [post.footprint]; omega
  have low : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit : a.Fits w (pub 0).val :=
    post.arena_fits capacity (by omega) (by omega) room team.isLt teamsFit widthFit wpos
  have initial : a.alignedSeed pub selected post.descriptors := by
    refine post.aligned_seed pub selected raw dim teams team.val width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_
    · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
    · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
    · rw [read 36 (by decide) (by decide)]; exact seed.common.1
    · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
    · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
    · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
    · rw [read 44 (by decide) (by decide)]; exact seed.words.1
    · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  obtain ⟨coords,sums⟩ := a.guards_of_aligned pub mac start selected os post.descriptors initial fit
    (by omega) (supplied_mono _ (post.arena_lower capacity raw dim teams team.val width) _ _ operands) apart rfl aligned
  have input := seed.alignedInput post pub mem selected raw dim teams team.val width os xs keep frame rawLo rawHi room
    team.isLt teamsFit widthFit wpos operands count capacity apart coords sums data length sizes
  have matching := alignedAllocateAndEvaluate_sound a pub mac start selected os xs post.descriptors input aligned
  have total (c : Fin dim) : a.localRow os c.val=rows team c := by
    exact (word_val w _ (sums c.val c.isLt)).symm.trans (congrArg Fin.val (matching c.val c.isLt))
  exact ⟨⟨post,raw,os,events,start,selected,prepare,input,total,capacity⟩,rfl,rfl,rfl,rfl,rfl⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedFinishWindow
section
/-! # The selected public finish window on each returning private-call suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports DiagonalTallyAllocation
open BorderVNP.Cube

/-- The measured cube-ID writer, actual report descriptor list, and physically
owned vertices bound every returning finish at the already allocated phase
window, including a finish which will feed a zero residue entry. -/
theorem FinishInput.returned_phase {teams dim width w : ℕ} {t : Fin teams} {rows : Fin teams → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {xs : List (List Bool)} (receipt : FinishInput t rows width pub mac state mem xs)
    {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    {n b h K s packetWidth vertices units pubWords powers : ℕ}
    (cubeRecords : Fin vertices → Operand)
    (actual : receipt.operands=cellOperands cs q++List.ofFn cubeRecords)
    (widthOne : ∀ v, (cubeRecords v).digits.length=1)
    (writer : traceCost receipt.earlier ≤ selectedOperandsTicks vertices packetWidth)
    (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (wordFit : width ≤ w)
    (nonempty : 1 ≤ units) (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s * units)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    traceCost z.val.1 ≤ cubeCoefficient n b h K s packetWidth*units +
      64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+
      512*(teams+1)*(dim+1)*(w+1) := by
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw dim teams t.val width
  have clock := (receipt.returned z).1
  have cost := alignedWork_le a cs q vertices cubeRecords widthOne pubWords powers w countFields use
    (by change receipt.operands.length=_; rw [actual]) wordFit
  change alignTallies.slots+allocateTallies.slots+a.work w (cellOperands cs q++List.ofFn cubeRecords) ≤
    64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1) at cost
  rw [←actual] at cost
  change traceCost receipt.earlier ≤ packetIDTicks vertices packetWidth at writer
  exact clock.trans ((Nat.add_le_add writer cost).trans (finish_window nonempty visited))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReaderClock
section
/-! # Native reader time on a lead-team return with arbitrary other claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena RoutingISA.Evaluator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Charge the true immutable gate table on the memory of any returning signed
finish. The lead pin run supplies the row and column bits, and the returned
allocator supplies the possibly wrapped words from the other teams' claims. -/
theorem ChosenReader.returnedClaimTicks {sites t link inner length : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) {loadedBank : Bank w} (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    {startBank : Bank w} {startMem : Memory w} {claim : List (List Bool)} {claimWidth : ℕ}
    {rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ}
    (receipt : PositiveFields.FinishInput 0 rows claimWidth pub mac startBank startMem claim)
    (finish : Returns (Evaluator.finishExpansion Evaluator.signedOccurrences) pub mac startBank startMem)
    (bankOut : finish.val.2.2=out) :

    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr loadedBank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    receipt.post.localBase+(par+Fintype.card J)+(T+1)*(par+Fintype.card J)+(par+Fintype.card J)+(par+Fintype.card J)+1=l.tallyBits →
    ∀ next : Returns Evaluator.leadEntry pub mac finish.val.2.1 out, traceCost next.val.1 ≤ 7+reader.charge := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom output next
  have pklen : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  apply reader.leadTicks_le pub mac finish.val.2.1 out (l.valuation w) start A.dense A.ibase A.hbase l.tallyBits
    extension _ next
  intro _
  refine ⟨addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_⟩
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw (par+Fintype.card J) (T+1) (0 : Fin (T+1)).val claimWidth
  let value (c : Fin (par+Fintype.card J)) := (∑ i : Fin (T+1), DiagonalTallyRAM.claimWord (w:=w) a.frame claim i.val c.val).val
  let power (i : Fin par) := value (Fin.castAdd (Fintype.card J) i)
  let gadget (g : J) := value (Fin.natAdd par (Fintype.equivFin J g))
  refine ⟨_,sourceAddress_value out A.ibase A.hbase l.tallyBits row col power gadget
    (fun j => (kept.row j.val j.isLt).trans (pinSource.1 j)) (fun j => (kept.col j.val j.isLt).trans (pinSource.2 j)) ?_ ?_⟩
  · intro i j
    have bit := (receipt.returned finish).2 (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [power,value,a,Fin.val_zero,Fin.val_castAdd,Nat.add_assoc,word,wordBit] using bit
  · intro g j
    have bit := (receipt.returned finish).2 (Fin.natAdd par (Fintype.equivFin J g)) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [gadget,value,a,Fin.val_zero,Fin.val_natAdd,Nat.add_assoc,word,wordBit] using bit

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalFinishReceipt
section
/-! # The signed finish receipt for the parsed header of a physical path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)
variable {reserve axes groups cap width : ℕ} (p : PositiveFields reserve axes groups cap T (l.parameters+l.gadgets) width)

local notation "rows" => physicalRow slot tags x pos words label team a
local notation "cs" => teamReports tags words label team a t o reports
local notation "Finish" => Evaluator.finishExpansion Evaluator.signedOccurrences

/-- The chronological operands whose addresses the team's selected-ID suffix
actually materializes, including all repeated table entries. -/
noncomputable abbrev receiptOperands (post : AfterTasks) (q : ReportCursor) (frame trueAddr : ℕ) : List Operand :=
  let earlier := cellOperands cs q
  let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
  earlier++f.packetOperands frame trueAddr (fun i => (pathPacketID pos a (o.vertices i).val).val)

/-- A positive-header receipt at the actual post-cell state. The common claim is read
from the parsed bit bank. The local counts are obtained independently, from the
checked cells and native packet lookups of this same physical path. -/
noncomputable def finishReceipt (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw trueAddr : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+T*(l.parameters+l.gadgets)*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair cs u = (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (rawBits : DiagonalTallyBits.WordsAt mem raw p.tallyWords)
    (bounded : ∀ j, rows t j<2^w) :
    let os := receiptOperands tags pos words label team a t o reports post q (pub 0).val trueAddr
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    FinishInput t rows width pub mac state mem p.tallyWords := by
  intro os suppliedRows count capacity sep
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82)
    trueAddr (pathPacketID pos a (o.vertices i).val).val
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have claims := signedClaim_source slot tags x pos words label team a t o uses cells packets post pub mac
    state bank mem selected es raw width os p.tallyWords prepared seed kept frame rawLo rawHi room teamsFit
    widthFit wpos suppliedRows count capacity sep rawBits p.tallyWords_length p.tallyWords_width perm
    useBit siteID bounded prepared
  exact ⟨post,raw,os,es,bank,selected,prepared,claims.1,claims.2,capacity⟩

omit [Fintype Cell] in
/-- On the canonical claim, every actual finish returns the typed path tally in
the query bank, with the parameter powers summed across their routed owner teams. -/
theorem finishReceipt_physical_bits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w)
    (mem : Memory w) (receipt : FinishInput t rows width pub mac state mem p.tallyWords)
    (canonical : p.subtotals = canonicalSubtotals width rows)
    (bounded : ∀ i c,rows i c<2^width) (sumFit : ∀ c, ∑ i,rows i c<2^w)
    (z : Evaluator.Returns Finish pub mac state mem) (c : Fin (l.parameters+l.gadgets)) (j : ℕ) (hj : j<w) :
    z.val.2.2 (receipt.post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
    word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  have eq : p.tallyWords=DiagonalTallyRAM.broadcast width rows := by
    change splitFields width (T*(l.parameters+l.gadgets)) (List.ofFn p.subtotals) = _
    rw [canonical,ofFn_canonicalSubtotals,splitFields_broadcast]
  obtain ⟨z',_,_,actual⟩ := receipt.complete eq bounded sumFit
  rw [finish_eq z z']
  exact (actual c j hj).trans (congrArg (fun v : ℕ => word w (v.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end
