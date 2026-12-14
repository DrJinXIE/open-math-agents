-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0008
import OAI.Fused.B0324
import OAI.Fused.B0374x0
import OAI.Computability.BorderVNP.PackedBankBirthCharges
import OAI.Computability.BorderVNP.PackedInheritedProfileState
import OAI.Fused.W0001b

-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepCoupling
section
/-! # Chronological choices of the signed pre-cell evaluation

Expose the actual states at the route, owned-group and bottom-report boundaries.
The geometry circuit's interpreter admits a free-input opcode in its static code.
On the physical table with zero free inputs its successful trace draws no bits.
A single such trace suffices to recover the public prefix of every joint return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally
open private groups_native from OAI.Fused.W0008

variable {dim b h K sym w : ℕ}
variable (id : TableEntry dim b h K sym → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

private abbrev ownerProgram := TeamRows.ownedGroups dim b h K sym
private abbrev groupProgram := scheduleGroups dim (selectorWidth dim K h)

/-- Native profile, geometric placements, row checks and physical routing directory. -/
def schedule (dim K h : ℕ) : Code := beforeRoute epochPlacement (scheduleGroups dim (selectorWidth dim K h))

/-- Post-scatter banks and report control records prepared from actual incoming bits. -/
def controls : Code := .block [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]

/-- Assemble the actual compact cell tasks from the published report and host-cell banks. -/
def arguments : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare,TypedBatch.entry]

/-- Task-record construction and the supplemental writes before typed serialization. -/
def beforeTyped : Code := .block [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- The producer and serializer touch exactly the same event sequence as the compact
argument stage in the actual signed evaluator. -/
theorem arguments_split {s m es t mt} :
    Runs pub mac arguments s m es t mt ↔ Runs pub mac (.seq beforeTyped TypedBatch.entry) s m es t mt :=
  Runs.block_append_iff (a := [FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare])
    (b := [TypedBatch.entry]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private noncomputable abbrev prepared := prepareExpansion epochPlacement (groupProgram (dim := dim) (K := K) (h := h))
  (signedInputs id (ownerProgram (dim := dim) (b := b) (h := h) (K := K) (sym := sym)))

private abbrev following {c : Code} {s : Bank w} {m : Memory w}
    (p : Returns c pub mac s m) (d : Code) := Returns d pub mac p.val.2.1 p.val.2.2

/-- One real return at each cut of the evaluation before the private calls. Each
later stage begins in the exact register bank and memory produced by its predecessor. -/
structure Visits (s : Bank w) (m : Memory w) where
  /-- Fitted profile and concrete emitted public tables. -/
  profile : Returns (schedule dim K h) pub mac s m
  /-- Complete four-pass routing return. -/
  routing : following pub mac profile route
  /-- Installed constant words and cube recipe tables. -/
  constants : following pub mac routing (CubeConstants.install id)
  /-- Owned packet and singleton scans. -/
  owned : following pub mac constants (TeamRows.ownedGroups dim b h K sym)
  /-- Zero tail checks, host copies and emitted cell controls. -/
  controls : following pub mac owned SignedPrep.controls
  /-- Actual bottom report choices. -/
  reports : following pub mac controls DiagonalTallyCellReports.prepareCellReports
  /-- Serialized arguments to the private cell dispatcher. -/
  arguments : following pub mac reports SignedPrep.arguments

private theorem input_iff (owned : Code) {s m es t mt} :
    Runs pub mac (signedInputs id owned) s m es t mt ↔
      Runs pub mac (.seq (CubeConstants.install id) (.seq owned (.seq controls
        (.seq DiagonalTallyCellReports.prepareCellReports arguments)))) s m es t mt := by
  let a := [Padding.verify,HostScatter.program,Packing.BundleDirectory.program,CellControlRows.program]
  let l := [DiagonalTallyCellReports.prepareCellReports,FragmentRows.program,FragmentBucket.program,TypedTaskBuilder.program,
    CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  change Runs pub mac (.seq _ (.seq owned (.block (a++l)))) _ _ _ _ _ ↔
    Runs pub mac (.seq _ (.seq owned (.seq (.block a) (.block l)))) _ _ _ _ _
  simp only [Runs.seq_iff, Runs.block_append_iff (a := a) (b := l) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)]

private theorem cut {c : Code} {s m} (p q : Returns c pub mac s m) {l l' : List (TeamRAM.Event w)}
    (e : p.val.1 ++ l = q.val.1 ++ l') : p=q ∧ l=l' := by
  obtain ⟨ev,st,mm⟩ := p.property.eq_of_shared_events q.property e
  exact ⟨Subtype.ext (Prod.ext ev (Prod.ext st mm)),List.append_cancel_left (ev ▸ e)⟩

/-- The five physical phases after routing, up to the completed private call arguments. -/
noncomputable def inputVisitsEquiv (owned : Code) (s : Bank w) (m : Memory w) :
    (Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) ≃
      Returns (signedInputs id owned) pub mac s m := by
  let go (v : Σ c : Returns (CubeConstants.install id) pub mac s m,
      Σ o : following pub mac c owned, Σ d : following pub mac o controls,
      Σ f : following pub mac d DiagonalTallyCellReports.prepareCellReports, following pub mac f arguments) :
      Returns (signedInputs id owned) pub mac s m :=
    ⟨(v.1.val.1 ++ (v.2.1.val.1 ++ (v.2.2.1.val.1 ++ (v.2.2.2.1.val.1 ++ v.2.2.2.2.val.1))),v.2.2.2.2.val.2),
      (input_iff id pub mac owned).mpr (v.1.property.seq (v.2.1.property.seq
        (v.2.2.1.property.seq (v.2.2.2.1.property.seq v.2.2.2.2.property))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨c,o,d,f,a⟩ ⟨c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) =
      (c'.val.1 ++ (o'.val.1 ++ (d'.val.1 ++ (f'.val.1 ++ a'.val.1))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac owned).mp run)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- The input constructor appends the five concrete traces in visitation order. -/
theorem inputVisitsEquiv_val (owned : Code) {s m}
    (c : Returns (CubeConstants.install id) pub mac s m)
    (o : following pub mac c owned) (d : following pub mac o controls)
    (f : following pub mac d DiagonalTallyCellReports.prepareCellReports) (a : following pub mac f arguments) :
    (inputVisitsEquiv id pub mac owned s m ⟨c,o,d,f,a⟩).val =
      (c.val.1 ++ (o.val.1 ++ (d.val.1 ++ (f.val.1 ++ a.val.1))),a.val.2) := rfl

private theorem preparation_iff {s m es t mt} : Runs pub mac (prepared id) s m es t mt ↔
    Runs pub mac (.seq (schedule dim K h) (.seq route (signedInputs id (TeamRows.ownedGroups dim b h K sym)))) s m es t mt :=
  Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,scheduleGroups dim (selectorWidth dim K h)])
    (b := [route,signedInputs id (TeamRows.ownedGroups dim b h K sym)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- Every successful native preparation gives one chronological sequence of physical
stage returns, including its exact final bank and memory. This also covers early
rejection in any individual stage. -/
noncomputable def visitsEquiv (s : Bank w) (m : Memory w) :
    Visits id pub mac s m ≃ Returns (prepared id) pub mac s m := by
  let go (v : Visits id pub mac s m) : Returns (prepared id) pub mac s m :=
    ⟨(v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2),
      (preparation_iff id pub mac).mpr (v.profile.property.seq (v.routing.property.seq
        ((input_iff id pub mac _).mpr (v.constants.property.seq (v.owned.property.seq
          (v.controls.property.seq (v.reports.property.seq v.arguments.property)))))))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨p,r,c,o,d,f,a⟩ ⟨p',r',c',o',d',f',a'⟩ eq
    have vals := congrArg Subtype.val eq
    change (p.val.1++(r.val.1++(c.val.1++(o.val.1++(d.val.1++(f.val.1++a.val.1))))),a.val.2) =
      (p'.val.1++(r'.val.1++(c'.val.1++(o'.val.1++(d'.val.1++(f'.val.1++a'.val.1))))),a'.val.2) at vals
    obtain ⟨head,last⟩ := Prod.mk.inj vals
    obtain ⟨rfl,head⟩ := cut pub mac p p' head
    obtain ⟨rfl,head⟩ := cut pub mac r r' head
    obtain ⟨rfl,head⟩ := cut pub mac c c' head
    obtain ⟨rfl,head⟩ := cut pub mac o o' head
    obtain ⟨rfl,head⟩ := cut pub mac d d' head
    obtain ⟨rfl,head⟩ := cut pub mac f f' head
    obtain rfl : a=a' := Subtype.ext (Prod.ext head last)
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨_,_,_,_,rfl,rp,rest⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    obtain ⟨_,_,_,_,rfl,rr,inputs⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rc,rest⟩ := Runs.seq_iff.mp ((input_iff id pub mac _).mp inputs)
    obtain ⟨_,_,_,_,rfl,ro,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rd,rest⟩ := Runs.seq_iff.mp rest
    obtain ⟨_,_,_,_,rfl,rf,ra⟩ := Runs.seq_iff.mp rest
    exact ⟨⟨⟨(_,_,_),rp⟩,⟨(_,_,_),rr⟩,⟨(_,_,_),rc⟩,⟨(_,_,_),ro⟩,
      ⟨(_,_,_),rd⟩,⟨(_,_,_),rf⟩,⟨(_,_,_),ra⟩⟩,rfl⟩

/-- Concatenation of the seven real event streams and exact final state. -/
theorem visitsEquiv_val {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val =
    (v.profile.val.1 ++ (v.routing.val.1 ++ (v.constants.val.1 ++ (v.owned.val.1 ++
      (v.controls.val.1 ++ (v.reports.val.1 ++ v.arguments.val.1))))),v.arguments.val.2) := rfl

/-- The joint cut exposes the real register bank and complete RAM passed to the private cells. -/
theorem visitsEquiv_outState {s m} (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.2 = v.arguments.val.2 := rfl

/-- Each of the seven native stages is charged on its own true event stream. -/
theorem cost {s m} (v : Visits id pub mac s m) :
    traceCost (visitsEquiv id pub mac s m v).val.1 =
      traceCost v.profile.val.1 + (traceCost v.routing.val.1 + (traceCost v.constants.val.1 +
        (traceCost v.owned.val.1 + (traceCost v.controls.val.1 +
          (traceCost v.reports.val.1 + traceCost v.arguments.val.1))))) := by
  simp only [visitsEquiv_val,Transmission.cost_append]

/-- The three disjoint choice streams following the public profile. -/
structure Tapes where
  /-- Choice bits read by the co-located transfers during routing. -/
  transfer : List Bool
  /-- Choice bits read while scanning the team’s owned packets and singleton slots. -/
  owned : List Bool
  /-- Choice bits read by the bottom report producer. -/
  report : List Bool
  deriving DecidableEq

/-- Bits read by co-located transfers, private packet/singleton slots, and bottom reports. -/
def tapes {s m} (v : Visits id pub mac s m) : Tapes :=
  ⟨v.routing.val.1.flatMap TeamRAM.Event.choices,v.owned.val.1.flatMap TeamRAM.Event.choices,
    v.reports.val.1.flatMap TeamRAM.Event.choices⟩

/-- An actual ordinary return on an empty private tape is the unique return
from that state, even when the interpreter contains dormant choice opcodes. -/
theorem return_eq_of_empty {c : Code} {s m} (native : c.nativeOnly=true) (p r : Returns c pub mac s m)
    (noBits : p.val.1.flatMap TeamRAM.Event.choices=[]) : p=r := by
  have same := DiagonalResidueRAM.unique_returns (c.program_tag_native native) p.property r.property
    (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [noBits])
  exact Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))

private theorem schedule_native (n K h : ℕ) : (schedule n K h).nativeOnly=true := by
  simp only [schedule,beforeRoute,Code.block,Code.nativeOnly,groups_native,
      show epochPlacement.nativeOnly=true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,Bool.and_self]

/-- The complete private stream of the returned preparation, after stripping its
unique public prefix and all deterministic state construction. -/
theorem choices {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) (v : Visits id pub mac s m) :
    (visitsEquiv id pub mac s m v).val.1.flatMap TeamRAM.Event.choices =
    (tapes id pub mac v).transfer ++ ((tapes id pub mac v).owned ++ (tapes id pub mac v).report) := by
  have peq := return_eq_of_empty pub mac (schedule_native ..) p v.profile empty
  have const : v.constants.val.1.flatMap TeamRAM.Event.choices=[] :=
    List.flatMap_eq_nil_iff.mpr fun e he => (v.constants.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have first : v.profile.val.1.flatMap TeamRAM.Event.choices=[] := peq ▸ empty
  simp only [visitsEquiv_val,List.flatMap_append,first,const,Pins.noChoices v.controls.property (by decide),
    Pins.noChoices v.arguments.property (by decide),List.append_nil,List.nil_append,tapes]

/-- At fixed physical inputs and substituted pins, two passing triples of stage
choices give distinct complete native preparations. -/
theorem tapes_injective {s m} (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    Function.Injective (tapes id pub mac (s := s) (m := m)) := by
  intro a b eq
  let e := visitsEquiv id pub mac s m
  have same : (e a).val.1.flatMap TeamRAM.Event.choices = (e b).val.1.flatMap TeamRAM.Event.choices := by
    let flat (x : Tapes) := x.transfer ++ (x.owned ++ x.report)
    exact (choices id pub mac p empty a).trans ((congrArg flat eq).trans (choices id pub mac p empty b).symm)
  have ends := DiagonalResidueRAM.unique_returns ((prepared id).program_tag_native (signedPrepare_nativeOnly id))
    (e a).property (e b).property (tail := []) (tail' := []) (congrArg (· ++ []) same)
  exact e.injective (Subtype.ext (Prod.ext ends.1 (Prod.ext ends.2.1 ends.2.2)))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportTail
section
/-! # Physically prepared report assignments before private cell dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- All real local continuations from the just-returned owned-group state. -/
abbrev LocalTail (s : Bank w) (m : Memory w) :=
  Σ d : Returns controls pub mac s m,
    Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2

private theorem deterministic_eq {c : Code} {s m} (det : c.deterministic=true)
    (x y : Returns c pub mac s m) : x=y := by
  obtain ⟨ev,reg,mem⟩ := x.property.unique_of_deterministic det y.property
  exact Subtype.ext (Prod.ext ev (Prod.ext reg mem))

/-- Reindex the real continuation by the per-cell physical report assignments. A
report is retained precisely when the actual compact task serializer returns at
its own post-report state. Every such state and every chronological bit is kept. -/
noncomputable def checkedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description) :
    let report := assignedReportReturnEquiv seed mac d.val.2.1
    LocalTail pub mac s m ≃ {rows : ReportAssignments cs //
      Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} := by
  intro report
  let localAt (y : Returns controls pub mac s m) :=
    Σ r : Returns prepareCellReports pub mac y.val.2.1 y.val.2.2, Returns arguments pub mac r.val.2.1 r.val.2.2
  let once : localAt d ≃ LocalTail pub mac s m := Equiv.ofBijective (Sigma.mk d) ⟨
    fun _ _ e => eq_of_heq (Sigma.mk.inj e).2,
    fun ⟨d',t⟩ => by
      obtain rfl := deterministic_eq pub mac (by decide) d d'
      exact ⟨t,rfl⟩⟩
  let chooseArgs : (Σ rows : ReportAssignments cs, Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2) ≃
      {rows : ReportAssignments cs // Nonempty (Returns arguments pub mac (report rows).val.2.1 (report rows).val.2.2)} :=
    { toFun x := ⟨x.1,⟨x.2⟩⟩
      invFun x := ⟨x.val,x.property.some⟩
      left_inv := fun ⟨r,a⟩ => congrArg (Sigma.mk r) (deterministic_eq pub mac (by decide) _ a)
      right_inv _ := rfl }
  exact once.symm.trans ((Equiv.sigmaCongrLeft' report.symm).trans chooseArgs)

/-- If the concrete post-report task buffers fit for every assignment, its physical
argument run closes the acceptance condition. This map retains every report once. -/
noncomputable def allReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      Nonempty (Returns arguments pub mac r.val.2.1 r.val.2.2)) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  (checkedReportTailEquiv pub mac d seed).trans (Equiv.subtypeUnivEquiv fitted)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepPublic
section
/-! # Recovering the public profile from every native signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally GeometryFrameEncoding

variable {w dim K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

private theorem groups_deterministic (n bits : ℕ) : (scheduleGroups n bits).deterministic=true := by
  simp only [scheduleGroups,Code.block,Code.deterministic,CubeHeaderInstall.install_deterministic,
    show LabelIndex.directoryProgram.deterministic=true by decide,show NativeIntervals.prepare.deterministic=true by decide,
    show CubePowers.install.deterministic=true by decide,show HeaderDecode.program.deterministic=true by decide,
    show CubeLengths.minimum.deterministic=true by decide,show GroupWeights.checkedSchedule.deterministic=true by decide,
    show CellBanks.install.deterministic=true by decide,show PairDirectory.directory.deterministic=true by decide,
    show Transmission.DataWriter.program.deterministic=true by decide,show SharedRows.program.deterministic=true by decide,
    Bool.and_self]

/-- The concrete geometry evaluator runs before any routing operation. The rest
of the public schedule introduces no choices, including all its validation branches. -/
theorem schedule_geometry (p : Returns (schedule dim K h) pub mac s m) :
    ∃ e : Returns GeometryAdvice.reconstruct pub mac s m,
      p.val.1.flatMap TeamRAM.Event.choices=e.val.1.flatMap TeamRAM.Event.choices := by
  have first : Runs pub mac (.seq (.seq GeometryAdvice.reconstruct PrivatePlacement.program)
    (.seq Packing.Directory.ISA.program (scheduleGroups dim (selectorWidth dim K h)))) s m
    p.val.1 p.val.2.1 p.val.2.2 := p.property
  obtain ⟨_,_,es,fs,eq,epoch,rest⟩ := Runs.seq_iff.mp first
  obtain ⟨_,_,a,d,ea,geom,place⟩ := Runs.seq_iff.mp epoch
  have no := Pins.noChoices rest (by
    simp only [Code.deterministic,show Packing.Directory.ISA.program.deterministic=true by decide,
      groups_deterministic,Bool.and_self])
  exact ⟨⟨(_,_,_),geom⟩,by simp only [eq,ea,List.flatMap_append,no,Pins.noChoices place (by decide),List.append_nil]⟩

variable {u o b : ℕ} (f : BroadcastFrame) (a : GeometryAdvice.Stripe) (L : Pins.Layout)
    (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (physical : GeometryAdvice.PhysicalInput pub m f a L P l base start src t x)

include fit space layout physical in
/-- A returned native public schedule forces its *actual* selected profile to be valid
and consumes zero private bits. The interpreter's free-input instruction is dormant
because the actual physical table has `Fin 0` free inputs. -/
theorem schedule_profile (p : Returns (schedule dim K h) pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧ p.val.1.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨g,ge⟩ := schedule_geometry p
  have valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    cases v : GeometryOutput.validBit t (Sum.elim x Fin.elim0) with
    | false => exact (GeometryAdvice.reconstruct_invalid pub mac s m f a L P l base start src t x
        fit space layout physical v g.property).elim
    | true => rfl
  obtain ⟨es,z,mz,r,_cost,bits,_image⟩ := GeometryAdvice.reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout physical valid
  let e : Returns GeometryAdvice.reconstruct pub mac s m := ⟨(es,z,mz),r⟩
  have eq := return_eq_of_empty pub mac (by decide) e g bits
  exact ⟨valid,ge.trans ((congrArg (fun p : Returns GeometryAdvice.reconstruct pub mac s m =>
    p.val.1.flatMap TeamRAM.Event.choices) eq).symm.trans bits)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProfileBirthCharges
section
/-! # Cumulative costs of the intrinsic origin and terminal programs

Every compressed terminal hook is charged to its own live sewn edge at
that terminal. The origin and terminal work areas have the exact fixed-profile
shape and do not introduce any private factor visit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  Inherited InheritedBank BankPacket BankJoint BankSite BankCharges CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (a : S)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (binName : S → ℕ)

private noncomputable abbrev fields := raw e p bin perm positive first q a siteID edgeID portID

/-- The entire origin directory has precisely its static template and
the selected auxiliary rectangular capacity. -/
theorem origin_charges :
    let s := originSite e p bin perm positive first q a siteID edgeID portID
    let j := blocks p.layout bin perm m a
    s.staticNodes = staticLoad e first (.inl ()) ∧ s.expandedLoad = volume e j (q a).val (.inl ()) := by
  intro s j
  let x := originWords e (fields e p bin perm positive first q a siteID edgeID portID)
  have hrows : s.rows = (format e first (.inl ())).2.map (RecordCode.read x) ++ [] := by
    simp [s,originSite,Site.rows,format,x,fields,emitted,BankJoint.rows]
    rfl
  have h := s.birth_metrics e (fun _ => 0) first (.inl ()) x [] j (q a).val rfl hrows (by simp) trivial
  refine ⟨by simpa using h.1,?_⟩
  have hw : s.work = volume e j (q a).val (.inl ()) := rfl
  rw [← hw]
  simpa only [bankUses,Nat.add_zero] using h.2

/-- The terminal's actual compact hook rows each fit a distinct gather wire
charged at this exact newly inserted terminal. -/
theorem terminal_hooks_le (t : Fin D × Bool) :
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length ≤
      tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q site) site := by
  intro site
  rw [hookRows_length]
  let G := L e p bin perm positive first q
  let Old := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let E := {c : G.Edge // gathered e p bin perm positive first q site c ∧ (G.src c = site ∨ G.dst c = site)}
  let side (z : Old) := decide (positive z.val = t.2)
  let edge (z : Old) := seedHook e p bin perm a t.1 z (side z)
  have dst (z : Old) : G.dst (edge z) = site := by
    apply (hook_fields e p bin perm positive first q binName a t.1 z (side z)).2.1.trans
    have he : (if side z then positive z.val else !(positive z.val)) = t.2 := by
      cases hp : positive z.val <;> cases ht : t.2 <;> simp [side,hp,ht]
    rw [he]
    rfl
  let f (z : Old) : E := ⟨edge z,trivial,Or.inr (dst z)⟩
  let recover : G.Edge → Option p.layout.Edge :=
    Sum.elim (Sum.elim (fun z => some z.val.1) (fun z => some z.val.1)) (fun _ => none)
  have back (z : Old) : recover (f z).val = some z.val := by
    change recover (seedHook e p bin perm a t.1 z (side z)) = _
    cases side z <;> rfl
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (Option.some.inj ((back x).symm.trans ((congrArg (fun z : E => recover z.val) h).trans (back y))))
  exact (Fintype.card_le_of_injective f inj).trans (Nat.le_add_right _ _)

/-- Exact costs of the terminal program before relocation. Every additional
word and guard comes from the actual stable cable-ordered hook row list. -/
theorem terminal_charges (t : Fin D × Bool) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let rows := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    let v : TemplateSite e := .inr (.inl t)
    s.staticNodes = staticLoad e first v + 1034*rows.length ∧
      s.expandedLoad = volume e (blocks p.layout bin perm m a) (q a).val v := by
  intro s rows v
  let x := terminalWords e (fields e p bin perm positive first q a siteID edgeID portID) t
  have hrows : s.rows = (format e first v).2.map (RecordCode.read x) ++ rows := by
    simp [s,terminalSite,Site.rows,format,x,fields,emitted,BankJoint.rows,v,rows]
    rfl
  have he : ∀ r ∈ rows, ∃ n w a b, r = .equal n w a b := by
    intro r hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  have h := s.birth_metrics e (fun _ => 0) first v x rows (blocks p.layout bin perm m a) (q a).val
    rfl hrows he trivial
  refine ⟨h.1,?_⟩
  have hw : s.work = volume e (blocks p.layout bin perm m a) (q a).val v := rfl
  rw [← hw]
  simpa only [v,bankUses,Nat.add_zero] using h.2

/-- The actual born terminal fits the cumulative static and expanded charges
propagated in the selected physical history. -/
theorem terminal_within (t : Fin D × Bool) (prior payload : p.layout.Site → ℕ) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior site ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload site := by
  obtain ⟨hs,hv⟩ := terminal_charges e p bin perm positive first q a siteID edgeID portID binName t
  refine ⟨hs.le.trans (Nat.add_le_add_left (Nat.mul_le_mul (by decide : 1034 ≤ 1100) ?_) _),hv.le⟩
  exact terminal_hooks_le e p bin perm positive first q a siteID edgeID portID binName t

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRoundSites
section
/-! # The site programs installed by a complete selected crossing round

Each retained site's next cut list comes in the public pass's actual order.
All newly inserted origin, terminal and paid sites use their intrinsic physical
programs. The exact programs satisfy the cumulative physical load recurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedBank InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- The actual persistent programs at all sites of the chosen physical output.
Retained interval lists may be supplied in the stable public sort order. -/
noncomputable def roundSites : (L e p bin perm positive first q).Site → Site
  | .inl v => (old v).retain (incoming (L e p bin perm positive first q) (.inl v)) (cuts v)
  | .inr ⟨a,.inl _⟩ => originSite e p bin perm positive first q a siteID edgeID portID
  | .inr ⟨a,.inr (.inl t)⟩ => terminalSite e p bin perm positive first q a siteID edgeID portID binName t
  | .inr ⟨a,.inr (.inr ⟨i,v⟩)⟩ => PaidSite.physical e p bin perm positive first q a i v edgeID portID position

private noncomputable abbrev installed := roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Each stored program's current input area has the exact physical size of
its incident cable and external port words. -/
theorem roundSites_incoming (v : (L e p bin perm positive first q).Site) :
    (installed e p bin perm positive first q binName position siteID edgeID portID old cuts v).incoming =
      incoming (L e p bin perm positive first q) v := by
  rcases v with v | ⟨a,(_ | _ | ⟨i,v⟩)⟩ <;> rfl

set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full syntax and expanded work/visit count of every installed program
fit the cumulative fields on this physical layout. Only the length of the
stable cut list enters the size bound. -/
theorem roundSites_charged (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L e p bin perm positive first q).Site) :
    let s := installed e p bin perm positive first q binName position siteID edgeID portID old cuts v
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior v ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload v := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · dsimp only [installed,roundSites,nextPrior,Sum.elim_inl,nextPayload]
    rw [(old v).staticNodes_retain,(old v).expandedLoad_retain,hlen v,hin v,incoming_eq_widths p.layout v]
    exact ⟨Nat.add_le_add (hold v).1 (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right (hold v).2 _⟩
  · obtain ⟨hs,hv⟩ := origin_charges e p bin perm positive first q a siteID edgeID portID
    exact ⟨hs.le.trans (Nat.le_add_right _ _),hv.le⟩
  · exact terminal_within e p bin perm positive first q a siteID edgeID portID binName t prior payload
  · have h := PaidSite.born_charges e position first i v (blocks p.layout bin perm m a) (q a).val
      (incoming (L e p bin perm positive first q) (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩))
      (PaidSite.starts e p bin perm positive first q a i v edgeID portID)
    exact ⟨h.1.le.trans (Nat.le_add_right _ _),h.2.le⟩

/-- Every ordering of the canonical emitted cut list has the required physical
length, without any gate assumption concerning the classical cable enumeration. -/
theorem cuts_length_of_perm {oldE : ℕ} (oldID : p.layout.Edge ↪ Fin oldE)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID)) (v : p.layout.Site) :
    (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v) :=
  (sorted v).length_eq.trans (layerCuts_length portID e p bin perm binName positive first q v oldID edgeID)

/-- For an actual region, the retained and fresh sparse programs have the
fixed-factor resource bound of the selected crossing's physical records. -/
theorem roundSites_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (test : (L e p bin perm positive first q).Site → Prop) :
    let N := L e p bin perm positive first q
    let site := installed e p bin perm positive first q binName position siteID edgeID portID old cuts
    localRecords N ex (fun v => (site v).staticNodes) (fun v => (site v).expandedLoad) test ≤
      loadMultiplier e * localRecords N ex (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  intro N site
  refine le_trans ?_ (output_load_le e p bin perm positive first q ex prior payload test)
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  have ⟨hs,hp⟩ := roundSites_charged e p bin perm positive first q binName position siteID edgeID portID
    old cuts prior payload hin hold hlen v
  by_cases ht : test v
  · simp only [ht,ite_true]
    cases ex
    · exact Nat.add_le_add_right hs _
    · exact Nat.add_le_add hs (Nat.add_le_add_left hp 1)
  · simp only [ht,ite_false,le_refl]

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
