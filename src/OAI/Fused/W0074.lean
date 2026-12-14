-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0349x1
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Fused.W0041
import OAI.Fused.W0020
import OAI.Fused.W0044
import OAI.Fused.W0055
import OAI.Fused.B0365
import OAI.Fused.W0054
import OAI.Fused.W0029
import OAI.Fused.B0382x1
import Lean.Elab.Term

-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldSchema
section
/-! # Exterior sewing preserves the site's private compiler formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing CellSparse Inherited

/-- Relative factor addresses at every true birth are retained verbatim. -/
theorem stage_relativeBoxes (s : Site) (n : ℕ) (runs : List Interval) (relative : s.RelativeBoxes) :
    (stage s n runs).RelativeBoxes := relative

/-- Every newly appended zero or equality interval meets the existing row
and profile-width schema, without adding any box reference. -/
theorem stage_schema (s : Site) (n : ℕ) (runs : List Interval) (schema : s.Schema) :
    (stage s n runs).Schema := by
  intro r hr
  rw [stage_rows] at hr
  rcases List.mem_append.mp hr with old | extra
  · exact schema r old
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp extra
    cases h : p.source <;> simp only [Interval.record,h] <;> exact ⟨trivial,trivial⟩

/-- The longest new exterior staging row is one nine-word equality.
All prior row/table/code/relative-address bounds therefore continue
to hold on the complete exterior-sewn compiler input. -/
theorem stage_compilerFields {D m : ℕ} {F : Type*} [Field F] (e : PaidIdentity F D m)
    (s : Site) (n : ℕ) (runs : List Interval) (L U : ℕ) (before : s.CompilerFields e L U) :
    (stage s n runs).CompilerFields e L U := by
  refine ⟨⟨stage_schema s n runs before.1.1,?_,before.1.2.2⟩,before.2⟩
  intro r hr
  rw [stage_rows] at hr
  rcases List.mem_append.mp hr with old | extra
  · exact before.1.2.1 r old
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp extra
    cases h : p.source with
    | none =>
      rw [Interval.record,h]
      change 6 ≤ 16*(e.count+1)
      omega
    | some j =>
      rw [Interval.record,h]
      change 9 ≤ 16*(e.count+1)
      omega

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointFiberColumn
section
/-! # The accepted native path fiber and its signed prime-field column -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 1200000

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {teamPred r multBits tally w pin exp : ℕ} (reader : ChosenReader chart (teamPred+1) r multBits tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => (Fin ((h+2)*pin) → Bool)
local notation "Idx" => Index (Fin (Module.finrank (ZMod R.p) chart.E)) (Fin h) (chart.pinRadius (teamPred+1) r)
local notation "Counts" => Tally (Fin (teamPred+1)) (Fin h) (G.Entry ⊕ ι) exp

variable {dim box lanes selectors symbols n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} {X : Type} [Fintype X] (S : X → Fin (teamPred+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (teamPred+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ b, Fintype (Path b)]
    (assigned : ∀ b, Path b → Tally (Fin (teamPred+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

/-- Path-level data for a live native column. The bijection accounts for the
entire exterior, all private pin guesses, public profiles, cube selectors,
shared and local bits, owned cell witnesses and subtotal checks. The memory
image refers to the actual output of the unique finishing run on that path. -/
structure NativeColumnFiber (j : Idx) where
  /-- Decode every accepted complete native assignment, with its inverse. -/
  path : AcceptedExterior S joint ≃ (Σ b : Raw, Path b)
  /-- Passing Boolean private validators contribute unit sign on these cells. -/
  cellSign : ∀ a : AcceptedExterior S joint, (joint a.1 a.2.val.1).privateWeight a.2.val.2 = 1
  /-- The finish stage retained each processor's literal team number. -/
  team : ∀ (a : AcceptedExterior S joint) u, ((S a.1 u).finish (a.2.val.1 u) (a.2.property.2 u)).val.2.2
    ((S a.1 u).pub 0).val = u.val
  /-- Physical lead input to the installed finite-field reader. -/
  image : ∀ a : AcceptedExterior S joint, let p := path a
    let t := assigned p.1 p.2
    ReaderImage reader (S a.1 0).pub ((S a.1 0).finish (a.2.val.1 0) (a.2.property.2 0)).val.2.2 p.1
      ((boxPinCodec h reader.rankFits reader.boxFits).encode j) t.exponents (fun l => ∑ u, t.counts u l)

/-- Sum the values of the complete physical preparations using their decoded
rows and genuine reader-memory images. An invalid substituted raw code is
handled by the reader's real zero contribution. -/
theorem NativeColumnFiber.sum {j : Idx} (F : NativeColumnFiber reader S joint Path assigned j)
    (bounds : ∀ b a, let t := assigned b a
      ResidueIndex.Fits (chart.pinRadius (teamPred+1) r) (parameterShift t.exponents) ∧
      (∀ i, t.exponents i < 2^tally) ∧ (∀ l, ∑ u, t.counts u l < 2^multBits) ∧
      (∀ l, ∑ u, t.counts u l < 2^tally)) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    ((∑ a : AcceptedExterior S joint, positiveWeight (S a.1) (joint a.1) a.2.val : ℤ) : ZMod R.p) =
      ∑ i : Idx, ∑ a : Path (codec.encode i), entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
        (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
        (signedEquations chart.E k s ord chart.advice) (assigned (codec.encode i) a).exponents i j
        ((assigned (codec.encode i) a).coefficient chart.gadgets) := by
  intro codec
  let amount := fun (b : Raw) (a : Path b) (i : Idx) => entryWeight R.p (Module.finBasis (ZMod R.p) chart.E)
    (chart.pinRadius (teamPred+1) r) (R.p^reader.power) (pow_pos R.prime.pos reader.power)
    (signedEquations chart.E k s ord chart.advice) (assigned b a).exponents i j ((assigned b a).coefficient chart.gadgets)
  rw [Int.cast_sum]
  refine (Fintype.sum_equiv F.path _ (fun p => (codec.decode p.1).elim 0 (amount p.1 p.2)) ?_).trans ?_
  · intro a
    let p := F.path a
    obtain ⟨range,powers,mult,gadgets⟩ := bounds p.1 p.2
    exact joint_entry reader (S a.1) (joint a.1) a.2.val a.2.property p.1 j (assigned p.1 p.2)
      (F.cellSign a) (F.team a) (F.image a) range powers mult gadgets
  · rw [Fintype.sum_sigma]
    exact codec.sum_decode_paths Path amount

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockReportWords
section
/-! # Supplemental records and counts after a native report return

The report pass writes one binding for each original marked position and
one padding binding per retained site. Each cell's two counters describe
the exact consecutive scalar array left at its allocated supplemental address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse CellSparse.Packet CellPacket Packing.BottomReports
open private append_words from OAI.Fused.B0301x2
open private row_length from OAI.Fused.B0363x0
open private bundleCursor_tape from OAI.Fused.W0055

private theorem previous_count (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).previousRows=q.previousRows+(bindingRows bs q).length := by
  have nrows (f : Writer.Frame) (rel : ℕ → ℕ) (n : ℕ) : (f.rows rel n).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Writer.Frame.rows,ih]
  induction bs generalizing q with
  | nil => simp [bindingRows]
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,LocalReportCursor.advance,bindingRows,List.length_append,ReportBundle.rows,
      nrows,List.length_cons,List.length_nil]
    omega

private theorem bundle_words (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈bundleWrites l bs q, WordsAt m b.address b.data) :
    WordsAt m q.supplement ((bindingRows bs q).flatMap record) := by
  induction bs generalizing q with
  | nil => exact fun i => i.elim0
  | cons b bs ih =>
    rw [bindingRows,List.flatMap_append]
    apply append_words
    · apply resident ⟨q.supplement,(b.rows q).flatMap record⟩
      exact List.mem_append_left _ (by simp [ReportBundle.writes])
    · have next := ih (q.advance b) (fun x hx => resident x (List.mem_append_right _ hx))
      simpa only [LocalReportCursor.advance,row_length,Nat.add_assoc] using next

/-- The real array of checker records and its two scalar counts at one
global cell's pre-task addresses. The cursor is the one at entry to this cell. -/
def ReportCell.SupplementStored {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) : Prop :=
  let rows := bindingRows c.bundles (c.localStart q)
  WordsAt m (l.supplement+c.number*l.supplementStride) (rows.flatMap record) ∧
    m (l.counters+2*c.number)=rows.length ∧ m (l.counters+2*c.number+1)=(rows.flatMap record).length

private theorem cell_stored {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈c.writes q, WordsAt m b.address b.data) : c.SupplementStored q m := by
  have binds := bundle_words l c.bundles (c.localStart q) m (fun b hb =>
    resident b (List.mem_append_left _ (List.mem_append_right _ hb)))
  let stop := c.localEnd q
  let diff := stop.supplement-(l.supplement+c.number*l.supplementStride)
  have both := resident ⟨l.counters+2*c.number,[stop.previousRows,diff]⟩
    (List.mem_append_right _ List.mem_cons_self)
  have count : m (l.counters+2*c.number)=stop.previousRows := both ⟨0,(by decide : 0<2)⟩
  have words : m (l.counters+2*c.number+1)=diff := both ⟨1,(by decide : 1<2)⟩
  have rows := previous_count c.bundles (c.localStart q)
  have endAt := (bundle_fold_fields c.bundles (c.localStart q)).2.2.2
  change stop.previousRows=0+_ at rows
  change stop.supplement=l.supplement+c.number*l.supplementStride+supplementWords c.bundles at endAt
  refine ⟨binds,count.trans (by simpa only [Nat.zero_add] using rows),words.trans ?_⟩
  change stop.supplement-(l.supplement+c.number*l.supplementStride)=_
  rw [endAt,Nat.add_sub_cancel_left,binding_words]
  rfl

private def StoredCells {l : ReportLayout} (m : ℕ → ℕ) : List (ReportCell l) → ReportCursor → Prop
  | [],_ => True
  | c::cs,q => c.SupplementStored q m ∧ StoredCells m cs (c.after q)

private theorem stored_cells {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ)
    (resident : ∀ b∈cellWrites cs q, WordsAt m b.address b.data) : StoredCells m cs q := by
  induction cs generalizing q with
  | nil => trivial
  | cons c cs ih =>
    exact ⟨cell_stored c q m (fun x hx => resident x (List.mem_append_left _ hx)),
      ih (c.after q) (fun x hx => resident x (List.mem_append_right _ hx))⟩

private theorem stored_at {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ)
    (stored : StoredCells m cs q) (i : Fin cs.length) :
    cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) m := by
  induction cs generalizing q with
  | nil => exact i.elim0
  | cons c cs ih =>
    cases i using Fin.cases with
    | zero => exact stored.1
    | succ j => exact ih (c.after q) stored.2 j

private theorem binding_tape (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) :
    bindingRows (tapeBundles a p bs) q=bindingRows bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    change b.rows q++bindingRows (tapeBundles a (p+b.useCount) bs) (q.advance b)=_
    rw [ih]
    rfl

private theorem stored_tape {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l))
    (q : ReportCursor) (m : ℕ → ℕ) : StoredCells m (tapeCells a p cs) q ↔ StoredCells m cs q := by
  induction cs generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have tail : (c.withTape a p).after q=c.after q := bundleCursor_tape ..
    have binds : bindingRows (c.withTape a p).bundles ((c.withTape a p).localStart q)=bindingRows c.bundles (c.localStart q) :=
      binding_tape ..
    simp only [tapeCells,StoredCells,tail,ih,ReportCell.SupplementStored,binds]
    rfl

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {pre : DiagonalTallyAllocation.BeforeTasks} {post : DiagonalTallyAllocation.AfterTasks} {banks : CellBanks.Layout}

/-- At every actual native report return the original physical cell has its
ordered binding words and exact record and scalar counts, independently of
the count digits and expanded use flags consumed by that return. -/
theorem report_return_supplement (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (x : Returns prepareCellReports pub mac s m)
    (i : Fin cs.length) : cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) (readings x.val.2.2) := by
  let tape := (reportReturnEquiv seed mac s).symm x
  let rows := cellsOfTape cs tape
  have real := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=x from Equiv.apply_symm_apply ..,prepareWrites_image] at real
  have chosen : ReportAllocation pre post banks l rows q := alloc.tape _ _
  have stored := stored_cells rows q (readings x.val.2.2) (fun b hb => by
    rw [real]
    exact writes_readback _ _ chosen.prepareWrites_pairwise _ (List.mem_append_left _ hb))
  exact stored_at cs q _ ((stored_tape _ _ cs q _).mp stored) i

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedVisitReconstruction
section
/-! # Chronological readback of a rebuilt signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube

variable {w dim b h K s : ℕ} (id : TableEntry dim b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {start : Bank w} {initial : Memory w}

/-- Replaying a fitted public schedule, the original routed RAM and the
owned reconstruction returns exactly the seven physical visits, including
their complete intermediate register files and memories. -/
theorem visits_rebuilt (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (tail : LocalTail pub mac o.val.2.1 o.val.2.2) :
    (visitsEquiv id pub mac start initial).symm
      ((fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩) =
      ⟨sched,r,c,o,tail.1,tail.2.1,tail.2.2⟩ := by
  apply (visitsEquiv id pub mac start initial).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The projected route and owned-run state omit the dependent type of the
following reports. They suffice for transporting the public scanner receipts. -/
theorem visits_rebuilt_observation (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (tail : LocalTail pub mac o.val.2.1 o.val.2.2) :
    let full := (fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩
    let vis := (visitsEquiv id pub mac start initial).symm full
    (vis.routing.val,vis.constants.val,vis.owned.val)=(r.val,c.val,o.val) :=
  congrArg (fun v : Visits id pub mac start initial => (v.routing.val,v.constants.val,v.owned.val))
    (visits_rebuilt id sched empty r c o tail)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The actual control, returned report and typed-argument suffix of a reconstructed source path -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports

variable {w dim b h K s : ℕ} (id : TableEntry dim b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {start : Bank w} {initial : Memory w}

/-- The inverse of the fitted report traversal preserves the actual full
return at all three final cuts, including its chosen report stream. -/
theorem visits_rebuilt_tail (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (ctl : Returns controls pub mac o.val.2.1 o.val.2.2)
    (d : LocalReportData pub mac o.val.2.1 o.val.2.2) (rows : ReportAssignments d.cells) :
    let report := assignedReportReturnEquiv (d.seed ctl) mac ctl.val.2.1 rows
    let args := (arguments_returns (d.argumentsFit ctl rows)).some
    let tail := (fittedReportTailEquiv ctl (d.seed ctl) (d.argumentsFit ctl)).symm rows
    let full := (fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩
    let v := (visitsEquiv id pub mac start initial).symm full
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,report.val,args.val) := by
  intro report args tail full v
  have eqn := visits_rebuilt id sched empty r c o tail
  exact congrArg (fun x : Visits id pub mac start initial => (x.controls.val,x.reports.val,x.arguments.val)) eqn

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three actual terminal visits of a fully reconstructed report execution -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyCellReports

variable {w dim b h K s : ℕ} (id : TableEntry dim b h K s → ℕ)
    {World Team : Type*} (pub : World → Team → Arg → Word w)
    (mac : World → Team → TeamOpcode.Macros w 8) (reg : World → Team → Bank w) (mem : World → Team → Memory w)

set_option maxHeartbeats 500000 in
/-- A joint preparation matching the actual scheduled replay has the three
same terminal cuts as its owned scanner on each receiving team. Equality of
the entire report proposal includes all proposed digits, before any test of
the private cells. The three returned values live in homogeneous types even
when the start states of their dependent paths differ. -/
theorem returned_report_visits (world : World)
    (scheduleAt : ∀ u, Returns (schedule dim K h) (pub world u) (mac world u) (reg world u) (mem world u))
    (empty : ∀ u, (scheduleAt u).val.1.flatMap TeamRAM.Event.choices=[])
    (routed : ∀ u, Returns route (pub world u) (mac world u) (scheduleAt u).val.2.1 (scheduleAt u).val.2.2)
    (inputs : ∀ u, Returns (signedInputs id (TeamRows.ownedGroups dim b h K s)) (pub world u) (mac world u)
      (routed u).val.2.1 (routed u).val.2.2)
    (full : Σ x : World, ∀ u : Team, Returns
      (prepareExpansion epochPlacement (scheduleGroups dim (selectorWidth dim K h))
        (signedInputs id (TeamRows.ownedGroups dim b h K s)))
      (pub x u) (mac x u) (reg x u) (mem x u))
    (whole : full=⟨world,fun u => (fixedScheduleEquiv id (scheduleAt u) (empty u)) ⟨routed u,inputs u⟩⟩) (u : Team)
    (constant : Returns (CubeConstants.install id) (pub world u) (mac world u) (routed u).val.2.1 (routed u).val.2.2)
    (owned : Returns (TeamRows.ownedGroups dim b h K s) (pub world u) (mac world u) constant.val.2.1 constant.val.2.2)
    (ctl : Returns controls (pub world u) (mac world u) owned.val.2.1 owned.val.2.2)
    (data : LocalReportData (pub world u) (mac world u) owned.val.2.1 owned.val.2.2)
    (bits : ReportAssignments data.cells)
    (localInput : inputs u=(inputCut id (pub world u) (mac world u) constant).symm
      ⟨owned,(fittedReportTailEquiv ctl (data.seed ctl) (data.argumentsFit ctl)).symm bits⟩) :
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    let r := assignedReportReturnEquiv (data.seed ctl) (mac full.1 u) ctl.val.2.1 bits
    let a := (arguments_returns (data.argumentsFit ctl bits)).some
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,r.val,a.val) := by
  subst full
  dsimp only
  rw [localInput]
  exact visits_rebuilt_tail id (scheduleAt u) (empty u) (routed u) constant owned ctl data bits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedCheckedMinimum
section
/-! # Recovering the physical owned assignment after the native minimum test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical
open scoped BigOperators

/-- The native range test and minimum test read the actual coordinate of
the same decoded binary declaration, including all its dense totals. -/
theorem decoded_firstMinimum (ar : CubeArena.Layout) (c : CheckedBroadcast ar)
    (checked : LocalRow.declaredMinimum c.val) :
    (decodedBroadcast ar c.val).1=firstMinimum (fun j => ∑ pair,(decodedBroadcast ar c.val).2 pair j) := by
  apply Fin.ext
  simpa only [decodedBroadcast,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt c.property.1,LocalRow.declaredMinimum] using checked

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit
open private recover_decoded declaredTeam_eq from OAI.Fused.W0031

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

variable (F : TeamRows.Returns (Fin (R+1)) ar w) {constTemplate : Frame} {fixedCount : ℕ}

open scoped BigOperators

/-- Once the physical prefix has proved its least declaration coordinate,
all the actual owned lower-triangle scans and routed common words determine
their unique distributed assignment, including empty intervals. -/
theorem SharedWriters.recover_owned_minimum (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group constTemplate id fixedCount F) (copies : 1 ≤ ar.K)
    (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (least : decl.1 = firstMinimum (fun j => ∑ pair, decl.2 pair j)) :
    ∃! q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners,
      ObservedOwned ar decl group F owners (f.receivedRows g group) q := by
  obtain ⟨scans⟩ := writer.physical_scans ar decl group symbols constTemplate id fixedCount handoff.banks handoff.spacing
    copies handoff.room handoff.table handoff.frame handoff.source handoff.fits handoff.fields (fun u => by
      obtain ⟨events,install⟩ := handoff.install u
      exact ⟨events,F.initialRegs u,F.input u,F.events u,F.finalRegs u,F.output u,install,
        by simpa only [handoff.pub,handoff.macros] using F.path u⟩)
  obtain ⟨select,⟨word,⟨checked⟩⟩,_⟩ := scans.recover
  have passing := (TeamRows.rows_and_minimum_iff group ar.b ar.s select decl).mp
    ⟨fun _ _ _ => checked.row_counts labels packets (handoff.room anchor).capFit _,least⟩
  have valid : ∀ sym : Symbols ar.header.d,
      (decodeSelectors ar.n ar.K ar.h (packetVisits ar.header.blocks decl.1 sym).length
        ((f.receivedRows g group sym).take
          (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk sym.val.1 sym.val.2)))).isSome := by
    intro sym
    rw [word,commonSelectors_decode]
    rfl
  obtain ⟨shared,emits,_⟩ := writer.decode_received symbols valid (fun other prefixes =>
    (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (word sym))) ▸ passing)
  exact recover_decoded ar decl group F _ writer symbols handoff shared emits
    (scheduled.trans (declaredTeam_eq ar decl label recv dataWidth shared))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalMinimumOwnedEquiv
section
/-! # The actual owned traversal on the already checked least coordinate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit
open scoped BigOperators
open private declaredTeam_eq from OAI.Fused.W0031

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

/-- These premises consist of the true routed buffers, the installed constant operands,
and the decoded declaration and least-coordinate checks. The input declaration has passed the native minimum test. The program constructs
every assignment's native history and recovers the original assignment on every return. -/
noncomputable def SharedWriters.minimumOwnedEquiv (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) :
    OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) ≃
      Matching ar owners decl (f.receivedRows g group) := by
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  apply ownedEquiv ar owners decl (f.receivedRows g group) pub mac regs mem
  · intro z
    let F := ownedHistory ar pub mac regs mem z
    have handoff : OwnedHandoff f g src ar decl group template id count F :=
      ⟨fun _ => rfl,fun _ => rfl,banks,spacing,room,table,fp,source,fit,fields,
        fun u => ⟨_,(installed u).property⟩⟩
    obtain ⟨q,obs,_⟩ := writer.recover_owned_minimum ar decl label recv dataWidth group id F
      scheduled symbols handoff copies labels packets least
    exact ⟨q,obs.allocation.symm ▸ obs⟩
  · intro q u
    have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
    have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
      (Routed.physicalShared owners q.val)
    have assigned : group=owners q.val.1 := scheduled.trans
      ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
    have emits := (Routed.encode_shared owners q.val).symm.trans q.property.2
    obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
      banks spacing (room u) (table u) (fp u) (source u) (fit u) (fields u) (installed u).property
    exact ar.replaySetup owners Fin.valEmbedding q.val u (H u).pub (mem u) decl (f.receivedRows g group)
      shape emits (room u) (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
      (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

/-- Read the actual endpoint banks and all selector and tape digits of the
chosen assignment after the minimum check. -/
theorem SharedWriters.minimumOwnedReceipt (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j))
    (z : OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2)) :
    let E := writer.minimumOwnedEquiv ar decl label recv dataWidth group template id count scheduled symbols
      banks spacing room table fp source fit fields installed copies labels packets least
    let F := ownedHistory ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) z
    ObservedOwned ar decl group F owners (f.receivedRows g group) (E z).val := by
  intro E F
  let q := E z
  have known : ObservedOwned ar decl (owners q.val.1) F owners (f.receivedRows g group) q.val := by
    dsimp only [q,E,F]
    unfold SharedWriters.minimumOwnedEquiv
    apply ownedEquiv_receipt
  have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
  have same := declaredTeam_eq (R:=R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
    (Routed.physicalShared owners q.val)
  have assigned : group=owners q.val.1 := scheduled.trans
    ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans same)
  exact Eq.mp (congrArg (fun h => ObservedOwned ar decl h F owners (f.receivedRows g group) q.val) assigned.symm) known

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReplayPhysicalRows
section
/-! # Canonical delivery of a length-correct shared word on the replayed exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem) (raw : SharedWords ar decl)

local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "callMem" => fun u => (F.schedule z.1 u).val.2.2
local notation3 (prettyPrint := false) "callReg" => fun u => (F.schedule z.1 u).val.2.1

/-- Read the same original shared bits after replaying the real route at
the reconstructed exterior, including all choices made by co-owned rows. -/
theorem PreparationFrame.replay_receivedRows :
    readRouteRows F.row F.rows F.group (fun u => (z.2 u).val.2.2) = raw.val := by
  let E := exteriorNativeRoutesEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess
    F.rows decl fixed header F.length pub mac (fun x u => (F.schedule x u).val.2.1)
    (fun x u => (F.schedule x u).val.2.2) F.initialized F.copies F.emitted F.fitted F.records F.count
    F.dataCount F.room F.frame
  exact congrArg Subtype.val (E.apply_symm_apply raw)

/-- The inverse pre-call route has a genuine delivered-row witness on its own
receiver. Its instruction operands, both final banks and all shared words
match the issued native returns before the constant table is installed. -/
theorem PreparationFrame.replayDelivery :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val := by
  obtain ⟨H,f,tab,row,_,writer,endState,pinned,read⟩ :=
    (F.initialized z.1).ownedDelivery (mac z.1) callReg z.2
      (F.emitted z.1) (F.fitted z.1) F.records F.count F.room
  exact ⟨H,f,tab,row,writer,endState,pinned,(read F.group).trans (F.replay_receivedRows fixed raw)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReplaySignedBuilder
section
/-! # Using the physically returned cube and report builder on the same replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {bank : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}

/-- The routed return's selected host pins and all of its original ordered
report cells, prior to any choices of their private digits. -/
def DeliveredBuilder.matchesSource (B : DeliveredBuilder ar owners decl raw id pub mac bank mem) (S : SourceReports ar owners) : Prop :=
  (∀ q, B.pins q ↔ S.pins q.val) ∧ ∀ (q : Subtype B.pins) u, SameReportCells
    (B.localRows q u).cells (S.cells q.val.val u)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- Transfer a signed installed constant/owner/report scan from its original
native delivered words to the replay indices of the public packet. The true
delivery, substituted pins and final hardware banks are supplied here for
every physically admissible array, including the zero-valued ones. -/
noncomputable def PreparationFrame.buildersOnReturned
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        Nonempty (DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2))) :
    F.Builders fixed id owners := by
  intro raw
  apply Classical.choice
  obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
  let z := F.replay fixed raw
  obtain ⟨B⟩ := installAt raw H f ft fr writer actual pinned read
  have p : (fun u => (H u).pub)=pub z.1 := funext fun u => (actual u).1
  have op : (fun u => (H u).macros)=mac z.1 := funext fun u => (actual u).2.1
  have reg : (fun u => (H u).history.val.2.1)=fun u => (z.2 u).val.2.1 :=
    funext fun u => congrArg Prod.fst (actual u).2.2
  have word : (fun u => (H u).history.val.2.2)=fun u => (z.2 u).val.2.2 :=
    funext fun u => congrArg Prod.snd (actual u).2.2
  rw [read,p,op,reg,word] at B
  exact ⟨B⟩

/-- Choose the native builders and their agreement simultaneously. This
ensures the canonical host guard and source report inventory used in the
prefix equivalence are exactly those of the very same installed builder. -/
theorem PreparationFrame.sourceBuildersOnReturned (S : SourceReports ar owners)
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∃ B : DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2), B.matchesSource S) :
    ∃ B : F.Builders fixed id owners, F.SourceAgreement fixed S B := by
  classical
  have which (raw : SharedWords ar decl) : ∃ B : DeliveredBuilder ar owners decl raw.val id
      (pub (F.replay fixed raw).1) (mac (F.replay fixed raw).1)
      (fun u => ((F.replay fixed raw).2 u).val.2.1) (fun u => ((F.replay fixed raw).2 u).val.2.2),
      B.matchesSource S := by
    obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
    let z := F.replay fixed raw
    have packet := installAt raw H f ft fr writer actual pinned read
    have p : (fun u => (H u).pub)=pub z.1 := funext fun u => (actual u).1
    have op : (fun u => (H u).macros)=mac z.1 := funext fun u => (actual u).2.1
    have reg : (fun u => (H u).history.val.2.1)=fun u => (z.2 u).val.2.1 :=
      funext fun u => congrArg Prod.fst (actual u).2.2
    have word : (fun u => (H u).history.val.2.2)=fun u => (z.2 u).val.2.2 :=
      funext fun u => congrArg Prod.snd (actual u).2.2
    rw [read,p,op,reg,word] at packet
    exact packet
  choose B actual using which
  exact ⟨B,fun raw => (actual raw).1,fun raw => (actual raw).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportSpine
section
/-! # Original calendar operands from a measured route

The route checker and the physical readback take the same calendar arguments.
The registrar also records the actual word entries and the checker for those
entries. These term elaborators reuse those recorded arguments when applying
the corresponding operation to a particular original report. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

private partial def recordedApplication (expression : Expr) : MetaM Expr := do
  let term := (← instantiateMVars expression).consumeMData.headBeta
  match term.getAppFn with
  | .const .. => return term
  | .fvar id =>
    let some value := (← id.getDecl).value? | throwError "expected a recorded calendar application"
    recordedApplication (mkAppN value term.getAppArgs)
  | _ => throwError "expected a recorded calendar operation"

private def argumentsThrough (application : Expr) (last : Name) : MetaM (Array Expr) := do
  let mut type := (← getConstInfo application.getAppFn.constName!).type
  let mut args := #[]
  for x in application.getAppArgs do
    unless type.isForall do break
    args := args.push x
    if type.bindingName! == last then return args
    type := type.bindingBody!
  throwError "no recorded calendar parameter {last} in {application.getAppFn.constName?}"

private def calendarOperation (source : Syntax) (last : Option Name) (operation : Syntax)
    (tail : Array (TSyntax `term)) : TermElabM Expr := do
  let recorded ← recordedApplication (← elabTerm source none)
  let args ← match last with
    | none => pure recorded.getAppArgs
    | some binder => argumentsThrough recorded binder
  let op ← realizeGlobalConstNoOverloadWithInfo operation
  let levels := recorded.getAppFn.constLevels!
  unless (← getConstInfo op).levelParams.length == levels.length do
    throwError "the calendar and its source operation have different universe parameters"
  let rest ← tail.mapM fun x => elabTerm x none
  return mkAppN (mkConst op levels) (args ++ rest)

/-- Apply the readback to the actual checker's calendar, pin, history, and subtotal. -/
elab "originalCheckedReadback% " source:term:max " using " op:ident " at " "[" xs:term,* "]" : term =>
  calendarOperation source none op xs.getElems

/-- Apply a source operation with the calendar operands through the named
parameter, followed by the supplied original field and team coordinates. -/
elab "originalCalibratedOperation% " source:term:max " through " last:ident
    " using " op:ident " at " "[" xs:term,* "]" : term =>
  calendarOperation source (some last.getId) op xs.getElems

private def originalArgument (application : Expr) (name : Name) : MetaM Expr := do
  let args ← argumentsThrough application name
  return args.back!

/-- Form the declaration for a pinned original route at the very arena of
this readback's selected sites. The route itself records its owner map and
team index, so these need no new inference from the ambient calendar. -/
elab "originalCheckedDeclaration% " family:term:max " at " pinned:term:max : term => do
  let sites ← elabTerm family none
  let .forallE _ declared _ _ ← whnf (← inferType sites)
    | throwError "expected the original readback's selected sites"
  let some field ← whnfUntil declared ``RoutingISA.Evaluator.SignedPrep.CheckedBroadcast
    | throwError "expected the original checked broadcast arena"
  let arena := field.getAppArgs.back!
  let route := mkProj ``Subtype 0 (← elabTerm pinned none)
  let some original ← whnfUntil (← inferType route) ``Cube.Physical.NativeAssignments.Routed
    | throwError "expected a pinned native route"
  let owners ← originalArgument original `owners
  let team ← originalArgument original `Team
  let some teams ← whnfUntil team ``Fin | throwError "expected the finite team index of an original route"
  let count := mkApp (mkConst ``Nat.pred) teams.getAppArgs.back!
  return mkAppN (← mkConstWithLevelParams ``RoutingISA.Evaluator.SignedPrep.routeBroadcast) #[count,arena,owners,route]

end Diagonal

end BorderVNP
end Computability
end OAI
end
