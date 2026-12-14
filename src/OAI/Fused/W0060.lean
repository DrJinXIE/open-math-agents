-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0043
import OAI.Fused.W0039
import OAI.Fused.W0014b
import OAI.Fused.B0346
import OAI.Fused.W0031
import OAI.Fused.B0390x1
import OAI.Fused.W0018a
import OAI.Fused.B0382x1
import OAI.Fused.W0013
import OAI.Fused.B0299x2
import OAI.Fused.B0380x0

-- SOURCE OAI.Computability.BorderVNP.CubeRouteNativeGuardInput
section
/-! # Binding the native group-budget guard to the real compacted source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

/-- Renumber the finite data inventory while retaining each receiving cell and width. -/
theorem PhysicalImage.comp {l : Layout} {orig : ℕ → ℕ} {n blocks b K h : ℕ} {decl : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {A B : Type*} [Fintype A] [Fintype B]
    {recv : A → Fin l.cells} {width : A → ℕ} (im : PhysicalImage l orig blocks b K h decl label recv width)
    (order : B ≃ A) : PhysicalImage l orig blocks b K h decl label (recv ∘ order) (width ∘ order) :=
  { im with demands := fun c => (im.demands c).trans (order.sum_comp (fun i => if recv i=c then width i else 0)).symm }

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset

/-- The real compact data directory, decoded header and label-prefix run construct every numerical
and state input required by the table capacity theorem. In particular, the receiving owner is
read at the actual published cell of each positive-width source row. -/
theorem native_guard_inventory {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame) (a : CubeArena.Layout)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (m : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) (rows : List Packing.Directory.Row) (selected : Memory w) {es mid}
    (labelRun : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) rawDecl.1)
    let D : LengthDeclaration a.n a.header.d := ⟨axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j)⟩
    let dir := LabelIndex.layout frame (readings m)
    let wl := weightLayout a frame axis.val
    let tl := teamLayout a R
    let orig := powerHeaderImage a f.dst (readings selected)
    let group := fun g : Fin a.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := a.receivingOwner frame axis R orig
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → declarationInRange rawDecl →
      (∑ i ∈ range a.header.d, wl.weight orig i) < 2^w → dir.deliveryCount=rows.length →
      (∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings m) i.val=(rows[i.val].cell,rows[i.val].width)) →
      ∃ (label : Fin a.cells → Label (a.n+1) a.header.d) (recv : Fin rows.length → Fin a.cells),
        PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv (fun i => rows[i.val].width) ∧
        CheckedFrame wl tl orig w X ∧ (∀ i : Fin rows.length, (recv i).val=rows[i.val].cell ∧
          owner rows[i.val].cell=group (label (recv i) axis)) ∧
        ∀ {t mt fs}, Runs pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m fs t mt →
          ScheduleResult wl tl orig (readings mt) ∧ ∀ x : Fin a.header.d, readings mt (a.ownerBase+x.val)=(group x).val := by
  intro frame raw physical ext axis D dir wl tl orig group owner pins shape low copied positive blocks bank fit labels cells
    teams reserved budget million scaled valid mass rowCount cols
  have axisEq : axis.val=readCode (a.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
  obtain ⟨tr,t,ms,first,_,atLabel,kept,seven⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell
    mac reg m G claims pad rawDecl R X pins shape low copied positive blocks bank fit labels cells teams reserved budget million scaled
  have terminal := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  have preserved := (kept (frame+11) (by have := header_le_publicBase a; omega)).trans cells
  have actualMass : (∑ i ∈ range a.header.d, (weightLayout a frame (readCode (a.n+1) rawDecl.1)).weight orig i) < 2^w := by
    rw [← axisEq]
    exact mass
  have setup := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac t selected G claims pad rawDecl
    R X atLabel shape low copied preserved teams reserved budget positive blocks bank fit million scaled valid actualMass
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad rawDecl atLabel shape low copied
    positive blocks bank fit
  obtain ⟨_,out,mout,_,_,decoded⟩ := boot.complete valid
  have alphaFit : a.alphabet < 2^w := by
    have large : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive labels.endpoints a.n
  let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm labels.endpoints
  let order := finCongr rowCount.symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have image : PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv size :=
    groupImage_pinned pub mac f a old fresh G.length gates outputs width off ell reg m pins labelRun labels fit alphaFit
      cells positive axis rawDecl (.ofWords out mout) decoded
  have eqWidth : size ∘ order=fun i : Fin rows.length => rows[i.val].width := by
    funext i
    exact congrArg Prod.snd (cols i)
  have eqCell (i : Fin rows.length) : (recv (order i)).val=rows[i.val].cell := congrArg Prod.fst (cols i)
  refine ⟨label,recv ∘ order,eqWidth ▸ image.comp order,?_,?_,?_⟩
  · change CheckedFrame (weightLayout a frame axis.val) tl orig w X
    rw [axisEq]
    exact setup
  · intro i
    refine ⟨eqCell i,?_⟩
    change TeamNative.owner R (wl.weight orig) (wl.symbol orig rows[i.val].cell)=TeamNative.owner R (wl.weight orig) (label (recv (order i)) axis).val
    rw [← eqCell i,image.symbol_eq]
  · intro t' mt fs prefixRun
    obtain ⟨sched,scanner,_⟩ := ((seven (fun _ => actualMass)).sound prefixRun).2
    constructor
    · change ScheduleResult (weightLayout a frame axis.val) tl orig (readings mt)
      rw [axisEq]
      exact sched
    · intro x
      change readings mt (a.ownerBase+x.val)=(TeamNative.owner R ((weightLayout a frame axis.val).weight orig) x.val).val
      rw [axisEq]
      exact scanner.owners x

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteRawHistogram
section
/-! # Every in-range raw candidate has a fitted weight accumulator before its capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

/-- Summing over the real cell table counts each physical source delivery exactly once. -/
theorem PhysicalImage.sum_demands {l : Layout} {m : ℕ → ℕ} {n blocks b K h : ℕ}
    {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {A : Type*} [Fintype A] {recv : A → Fin l.cells} {size : A → ℕ} (im : PhysicalImage l m blocks b K h D label recv size) :
    ∑ c ∈ range l.cells, m (l.demands+c) = ∑ i, size i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [im.demands]
  rw [sum_comm]
  simp

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset Transmission Packing.Directory

variable {w : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- Reconstruct the entire incoming column and the decoded declaration directly from the slotted
geometry. This bound applies before any capacity guard or row checker runs, including at false
declarations whose values fit the header cap. -/
theorem SlottedWriter.raw_histogram_room (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (mac : TeamOpcode.Macros w 8)
    (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let frame := (pub 0).val
    let rows := D.directory pp lp
    let m := ISA.publish slotted frame base rows
    let raw := padded (spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs bitWidth off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let wl := weightLayout a frame index
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → 0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      ∀ {fs out selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m fs out selected →
        declarationInRange decl → ∑ s ∈ range a.header.d, wl.weight (powerHeaderImage a f.dst (readings selected)) s < 2^w := by
  intro frame rows m raw physical ext index wl boot shape low copied positive blocks stride arenaFit fit count
    processors block two room es out selected labelRun valid
  obtain ⟨tr,r,ms,first,_,_,_,decodedTest⟩ := labelBoot_pinned pub f a old fresh gates outputs bitWidth off ell
    mac reg m G claims pad decl boot shape low copied positive blocks stride arenaFit fit
  have memEq := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  obtain ⟨_,z,mz,_,_,decoded⟩ := decodedTest.complete valid
  let dir := LabelIndex.layout frame (readings m)
  let axis := Fin.ofNat (a.n+1) index
  have alphaFit : a.alphabet < 2^w := by
    have bound : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  have image := groupImage_pinned pub mac f a old fresh G.length gates outputs bitWidth off ell reg m boot
    labelRun fit arenaFit alphaFit count positive axis decl (.ofWords z mz) decoded
  obtain ⟨nrows,columns⟩ := P.guard_columns arenaFit
  let order := finCongr (show dir.deliveryCount=rows.length from nrows).symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have volume : (∑ i, size i) = (rows.map Row.width).sum := by
    rw [← order.sum_comp size]
    have col (i : Fin rows.length) : size (order i)=rows[i.val].width := congrArg Prod.snd (columns i)
    simp_rw [col]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  have source := D.populated_width pp lp processors P.fields block P.tailRoom
  have data : ∑ c ∈ range a.cells, readings mz (a.demands+c) ≤ 3*D.teams*(D.processors*D.literal) := by
    rw [show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1]
    have sumD : (∑ c ∈ range a.cells, powerHeaderImage a f.dst (readings selected) (a.demands+c))=∑ i, size i := image.sum_demands
    rw [sumD,volume]
    calc
      _ ≤ D.teams*((D.fields+1)*(D.processors*D.literal)) := source
      _ ≤ D.teams*(3*(D.processors*D.literal)) := by gcongr; omega
      _ = _ := by ring
  have rawCap := rawHistogram_le a (readings pub) f.dst frame index decl (readings selected) (.ofWords z mz) decoded
    valid valid.1 positive
  change (∑ s ∈ range a.header.d, wl.weight (readings mz) s) ≤ 1000000*(a.stop+∑ c ∈ range a.cells,
    readings mz (a.demands+c))+2*a.stop at rawCap
  rw [← (show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1)]
  exact rawCap.trans_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left data _)) _).trans_lt room)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteAllDeclarations
section
/-! # The real public schedule on every binary candidate declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w : ℕ}
variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- The native eleven-pass schedule succeeds exactly when the raw range, least coordinate and
physical load guards hold. All histogram words fit prior to the guards from the concrete geometry
and literal source room, including at incorrect row declarations. -/
theorem SlottedWriter.raw_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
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
      0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit
    dirFit cellNum teams reserved budget million scaled control pointers processors block fields rawRoom rows
  obtain ⟨tr,mid,selected,run,cost,keep,finish⟩ := P.pinned_schedule_with_sources f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum
    teams reserved budget million scaled control pointers rows
  have mass := P.raw_histogram_room f old fresh gates outputs width off ell mac reg G claims pad rawDecl boot shape
    low copied (by omega) blocks bank fit dirFit cellNum processors block fields rawRoom run
  exact ⟨tr,mid,selected,run,cost,keep,finish mass⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorRouteScheduleOwners
section
/-! # Advertised group ownership on the finite field network

The native histogram uses the advertised crossing lengths and the actual sparse delivery
columns. At the public cell enumeration the label scan picks the same labels as the mean
packet plan. Consequently the greedy team for each group agrees before the shared payload
has been checked. Vacant rows and deliveries of width zero make no contribution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex

variable {l : Layout} {dir : LabelIndex.Layout} {before : ℕ → ℕ} {ep : Endpoints dir before}
variable {D n : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Each native delivery contributes its exact width to the selected coordinate of
its original receiving cell. This includes zero-width rows with relocated dummy endpoints. -/
theorem directory_incoming_eq (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (size : A → ℕ)
    (number : C ≃ Fin dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount} (place : RowPlacement (networkRows N cell recv size)
      (fromTables dir before ep) number (edgeOrd.sumMap dataOrd)) (cells : l.cells=dir.cells)
    (positive : 0 < l.groups) (axis : Fin (n+1)) (s : Fin l.groups) :
    incomingWidth (directoryLabel cells positive ep n) (directoryRecv cells ep)
        (fun j => (deliveryAt dir before j.val).2) axis s =
      incomingWidth (meanPackedLabel N cell recv size ((List.finRange dir.cells).map number.symm) n l.groups positive)
        recv size axis s := by
  symm
  apply Fintype.sum_of_injective dataOrd dataOrd.injective
  · intro j miss
    have zero := place.unused (.inr j) (by
      rintro ⟨e|a,eq⟩
      · contradiction
      · exact miss ⟨a,Sum.inr.inj eq⟩)
    change (deliveryAt dir before j.val).2=0 at zero
    simp [zero]
  · intro a
    have row := place.live (.inr a)
    change rowEquivalent (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
      (.delivery (number (recv a)) (size a)) at row
    rcases row with eq | ⟨zs,zt⟩
    · obtain ⟨dst,sz⟩ := Traffic.delivery.inj eq
      have key : finCongr cells (directoryRecv cells ep (dataOrd a)) = number (recv a) :=
        Fin.ext (congrArg Fin.val dst)
      simp only [directoryLabel,key,sz,decoded_tableCodes N cell recv size dir before ep number place]
    · change (deliveryAt dir before (dataOrd a).val).2=0 at zs
      change size a=0 at zt
      simp [zs,zt]

end Cube.GroupWeights

namespace FiniteDiagonal.FieldRawLayout

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open RoutingISA RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader
open VPVNP.BurstRAM
open private loads_congr from OAI.Fused.B0299x2

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
local notation "ar" => planArena L R header profile cells cables maxRows stride

/-- The native schedule on any in-range advertised declaration uses exactly the greedy
teams of the finite field plan. The placement refers to the original public RAM and the
label/interval run is the one returned by the public scheduling prefix. -/
theorem pinned_declared_team (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (reg : Bank w) (mem : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : L.Declaration) {log mid selected}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg mem log mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let dir := LabelIndex.layout frame (readings mem)
    let input := powerHeaderImage ar f.dst (readings selected)
    BootPins pub f ext raw mem → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ positive : 0 < L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings mem), readings mem (frame+11)=cells →
      declarationInRange rawDecl →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings mem) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm) L.dimension L.alphabet positive →
      (fun g : Fin L.alphabet => TeamNative.owner R ((weightLayout ar frame index).weight input) g.val) =
        declaredTeam ar decl L.label V.recv V.dataWidth R := by
  intro frame raw physical ext index axis decl dir input boot shape low copied positive blocks bank stop fit count
    valid number edgeOrd dataOrd placement labels
  obtain ⟨_,_,out,first,_,_,_,decoded⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell
    mac reg mem G claims pad rawDecl boot shape low copied positive blocks bank stop fit
  have same := (first.unique_of_deterministic (by decide) run).2.2
  subst out
  obtain ⟨_,endRegs,endMem,_,_,read⟩ := decoded.complete valid
  have alphabetFit : (ar).alphabet < 2^w := by
    have bound : (ar).alphabet ≤ (ar).alphabet^2 := by
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,lim⟩ := (ar).writer_order
    omega
  let wl := weightLayout ar frame axis.val
  have image := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg mem boot run
    fit stop alphabetFit count positive axis rawDecl (.ofWords endRegs endMem) read
  have weights (g : Fin L.alphabet) :
      wl.weight input g.val=declarationWeight L.blocks L.bitWidth L.alternatives L.copies decl L.label V.recv V.dataWidth g.val := by
    rw [image.weight_eq g]
    simp only [declarationWeight,dite_eq_left g.isLt,Fin.eta]
    apply congrArg (fun k => TeamNative.scaledWeight (incidentWidth L.blocks L.alternatives L.copies decl g) k
      (groupRaw (L.blocks*(L.copies*L.bitWidth)) axis g))
    exact (directory_incoming_eq N L.cell V.recv V.dataWidth number placement (l:=wl) count.symm positive axis g).trans
      (congrArg (fun lab => incomingWidth lab V.recv V.dataWidth axis g) labels.symm)
  have ordinal : axis.val=index := Nat.mod_eq_of_lt valid.1
  rw [← ordinal]
  funext g
  apply congrArg firstMinimum
  exact loads_congr R g.val _ _ (fun j hj => weights ⟨j,hj.trans g.isLt⟩)


open RoutingISA.Evaluator RoutingISA.Transmission

variable {dirLayout : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
variable {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin cells} {id : I ↪ ℕ} {sizes : I → ℕ}
local notation "rows" => Packing.Directory.Layout.directory dirLayout pp lp
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base rows

/-- Run the complete native scheduling and descriptor-writing program at the declared
teams of the field network. Out-of-range candidates have no schedule return, even if
some decoded coordinate is represented by a wrapped machine index. -/
theorem field_schedule (placement : SlottedWriter ar dirLayout pp lp pins pub slotted base cell id sizes)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (rawDecl : L.Declaration) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let group := declaredTeam ar decl L.label V.recv V.dataWidth R
    let dir := LabelIndex.layout frame (readings initialRAM)
    let wl := weightLayout ar frame index
    let tl := teamLayout ar R
    let ticks := ((labelPrefixCost frame (readings initialRAM)+publicBootCost ar f.dst)+(minimumCost L.dimension+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks ar frame
    BootPins pub f ext raw initialRAM → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ alphabet : 2 ≤ L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings initialRAM), readings initialRAM (frame+11)=cells →
      f.teams=R+1 → (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w →
      controls+10 < header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=(ar).cellBank ∧
        readings initialRAM (controls+10)=(ar).cellStride →
      0 < dirLayout.processors → 0 < dirLayout.block → dirLayout.fields ≤ 2 →
      1000000*((ar).stop+3*dirLayout.teams*(dirLayout.processors*dirLayout.literal))+2*(ar).stop < 2^w →
      (rows).length+L.alphabet.choose 2 ≤ maxRows →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings initialRAM) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm)
        L.dimension L.alphabet (by omega) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelPrefixCost frame (readings initialRAM) ∧
        (∀ x < (ar).publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage ar f.dst (readings selected)
        let owner := (ar).receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters L.dimension (selectorWidth L.dimension L.alternatives L.copies))) reg initialRAM
          ticks pass (fun z => WriterSources ar frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule ar dirLayout pp lp owner decl group pins pub mac reg initialRAM
          (ticks+writerTicks (rows).length L.alphabet) pass := by
  intro frame raw physical ext index axis decl group dir wl tl ticks boot shape low copied two blocks bank stop
    fit count team budget million scaled control pointers processors block fields rawRoom rowRoom number edgeOrd dataOrd
    traffic labels
  obtain ⟨tr,mid,selected,run,clock,keep,before,full⟩ := placement.raw_schedule f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank stop fit count team rfl
    budget million scaled control pointers processors block fields rawRoom rowRoom
  refine ⟨tr,mid,selected,run,clock,keep,?_⟩
  intro input owner pass
  by_cases valid : declarationInRange rawDecl
  · have same := V.pinned_declared_team R header profile cells cables maxRows stride pub mac f old fresh gates outputs
      width off ell reg initialRAM G claims pad rawDecl run boot shape low copied (by omega) blocks bank stop fit count
      valid number edgeOrd dataOrd traffic labels
    change (fun g : Fin L.alphabet => TeamNative.owner R (wl.weight input) g.val)=group at same
    rw [← same]
    exact ⟨before,full⟩
  · exact ⟨⟨fun h => (valid h.1).elim, fun h => (valid (before.sound h).1.1).elim⟩,
      fun h => (valid h.1).elim, fun h => (valid (full.2 h).1.1).elim⟩

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal

/-- The plan used by the actual ascending mean scan satisfies the label identity
in the advertised-team schedule at its original, possibly permuted cell numbers. -/
theorem meanPlan_directory_labels {D m d cells : ℕ} {P : Type} {bits : P → ℕ} {F : Type*} [Field F]
    {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] (N : Network D P bits)
    (cell : N.Site → C) (recv : A → C) (size : A → ℕ) (edgeOrd : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (unique : cs.Nodup) (cover : cs.toFinset=Finset.univ) (cube : FixedCube F)
    (positive : 0<d) {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv size W M (d^(cube.pred+1)))
    (number : C ≃ Fin cells) (ascending : (List.finRange cells).map number.symm=cs) :
    (meanPlan N cell recv size edgeOrd cs unique cover cube positive budget).label =
      meanPackedLabel N cell recv size ((List.finRange cells).map number.symm) cube.pred d positive := by
  rw [ascending]
  rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteRouteNumberedImage
section
/-! # Original finite cell and delivery numbers in the public histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex RoutingISA

variable {l : Layout} {dir : LabelIndex.Layout} {before m : ℕ → ℕ} {ep : Endpoints dir before}
    {D n blocks b K h : ℕ} {P : Type*} {bits : P → ℕ} {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → Fin l.cells) (recv : A → Fin l.cells) (width : A → ℕ)
    (same : l.cells=dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv width) (fromTables dir before ep)
      (finCongr same) (edgeOrd.sumMap dataOrd))

private theorem finRange_cast {x y : ℕ} (e : x=y) :
    (List.finRange y).map (finCongr e).symm = List.finRange x := by
  subst y
  exact List.map_id _

include placed in
/-- Reading the emitted fixed-order rows recovers exactly the source operands'
widths at each original numeric cell and its ascending conditional-mean label.
Slots in the native allocated directory which carry zero bits contribute zero. -/
theorem numbered_directory_image (pos : 0<l.groups) (decl : LengthDeclaration n l.groups)
    (native : PhysicalImage l m blocks b K h decl (directoryLabel same pos ep n)
      (directoryRecv same ep) (fun j => (deliveryAt dir before j.val).2)) :
    PhysicalImage l m blocks b K h decl
      (meanPackedLabel N cell recv width (List.finRange l.cells) n l.groups pos) recv width := by
  refine ⟨native.axes,native.axis,native.rows,native.selectors,native.alphabet,native.blockCount,
    native.blockWidth,?_,?_⟩
  · intro c
    have code := decoded_tableCodes N cell recv width dir before ep (finCongr same) placed n l.groups pos c
    rw [finRange_cast same] at code
    exact (native.labels c).trans (congrArg (fun value => (finFunctionFinEquiv value).val) code)
  · intro c
    rw [native.demands c]
    symm
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j unused
      have empty := placed.unused (.inr j) (by
        rintro ⟨i|a,eq⟩
        · contradiction
        · exact unused ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2=0 at empty
      simp [empty]
    · intro a
      have correct := placed.live (.inr a)
      change rowEquivalent
        (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
        (.delivery ((finCongr same) (recv a)) (width a)) at correct
      rcases correct with eq | ⟨empty,zero⟩
      · obtain ⟨dest,size⟩ := Traffic.delivery.inj eq
        have index : directoryRecv same ep (dataOrd a) = recv a := Fin.ext (congrArg (fun j : Fin dir.cells => j.val) dest)
        rw [index,size]
      · change (deliveryAt dir before (dataOrd a).val).2=0 at empty
        change width a=0 at zero
        simp only [empty,zero,ite_self]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepRange
section
/-! # Range, minimum and load guards forced by the actual signed public phase

Cut an arbitrary returning preparation at its physical geometry, directory
and group-schedule instructions. The genuine pinned prefix consumes no
private bits, so its returned registers and published directory are the ones
in this run. The eleven-stage schedule then excludes every malformed raw
declaration before routing or private cells can return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s reg : Bank w} {m input : Memory w}

/-- Cut the actual profile return at the end of the genuine pinned geometry
and private-directory publication, retaining every event of the group suffix. -/
theorem groups_after_pinned {n K h : ℕ} {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg input)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule n K h) pub mac s m) :
    ∃ suffix, Runs pub mac (scheduleGroups n (selectorWidth n K h)) reg input suffix r.val.2.1 r.val.2.2 ∧
      r.val.1=pre++suffix := by
  have cut : Runs pub mac (.seq (.seq epochPlacement Packing.Directory.ISA.program) (scheduleGroups n (selectorWidth n K h)))
      s m r.val.1 r.val.2.1 r.val.2.2 :=
    (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program])
      (b := [scheduleGroups n (selectorWidth n K h)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp r.property
  obtain ⟨t,mt,es,fs,trace,prior,post⟩ := Runs.seq_iff.mp cut
  let orig : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(pre,reg,input),prefixRun⟩
  let observed : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(es,t,mt),prior⟩
  have eqn := return_eq_of_empty pub mac (show (Code.seq epochPlacement Packing.Directory.ISA.program).nativeOnly=true by decide)
    orig observed noBits
  obtain ⟨rfl,rfl,rfl⟩ : pre=es ∧ reg=t ∧ input=mt :=
    ⟨congrArg (fun z => z.val.1) eqn,congrArg (fun z => z.val.2.1) eqn,congrArg (fun z => z.val.2.2) eqn⟩
  exact ⟨fs,post,trace⟩

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
variable (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
variable (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
variable (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
variable (R X : ℕ)

local notation3 "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 "raw" => padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
local notation3 "physical" => geometryInputs fresh G.length gates outputs width w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
local notation3 "ext" => jointFields (ar.extension old) fresh G.length gates outputs width off ell ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s

/-- Physical input words and numeric room for the raw scheduler on the pinned
processor. All fields are prior to any range or minimum test of the declaration. -/
structure PinnedRawInput : Prop where
  boot : BootPins pub f ext raw published
  geometry : ar.header=physical
  frameSpace : (pub 0).val+112 ≤ ar.header.header
  copied : f.dst+(raw).length ≤ ar.header.header
  alphabet : 2 ≤ ar.header.d
  blocks : 0 < ar.header.blocks
  bank : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  arena : ar.stop < 2^w
  labels : LabelPrefixFits (pub 0).val w (readings published)
  cells : readings published ((pub 0).val+11)=ar.cells
  teamCount : f.teams=R+1
  teamArena : ar.teams=R+1
  budget : (old 0).val=X
  million : 1000000 < 2^w
  scaled : 1000000*X*(R+1) < 2^w
  controlLow : controls+10 < ar.header.header
  pointers : readings published ((pub 0).val+92)=controls ∧ readings published (controls+9)=ar.cellBank ∧
    readings published (controls+10)=ar.cellStride
  processors : 0 < D.processors
  payload : 0 < D.block
  fields : D.fields ≤ 2
  rawSpace : 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w
  records : (D.directory pp lp).length+ar.header.d.choose 2 ≤ ar.maxRows

variable (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
  f old fresh gates outputs width off ell controls G claims pad rawDecl R X)

local notation3 "wl" => weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)
local notation3 "tl" => teamLayout ar R

include P room in
/-- A complete signed profile return forces the declared coordinate and every
row word in range, the actual least coordinate, and all team and global load
guards on the genuine native chooser and interval image. -/
theorem raw_guards {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg published)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule ar.n ar.K ar.h) pub mac s m) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ x < ar.publicBase, readings selected x=readings published x) ∧
      capacities wl tl X (powerHeaderImage ar f.dst (readings selected)) := by
  obtain ⟨es,actual,_⟩ := groups_after_pinned prefixRun noBits r
  obtain ⟨tr,mid,selected,chooser,_,low,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad rawDecl R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨range,least,cap⟩,_⟩ := test.2 actual
  exact ⟨range,least,tr,mid,selected,chooser,low,cap⟩

include P room in
/-- An out-of-range coordinate or row word, or a wrong least coordinate, has
an empty fiber of complete signed preparations at these original pinned inputs. -/
theorem visits_empty_of_bad_raw {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg published)
    (noBits : pre.flatMap TeamRAM.Event.choices=[])
    (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (bad : ¬(declarationInRange rawDecl ∧ declaredMinimum rawDecl)) :
    IsEmpty (Visits table pub mac s m) := by
  refine ⟨fun visit => bad ?_⟩
  obtain ⟨range,least,_⟩ := raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room
    prefixRun noBits visit.profile
  exact ⟨range,least⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedAdmittedWriters
section
/-! # The complete native group writer for an admitted signed broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing TeamContraction CubeHeaderInstall VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LocalRow JointHeader

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells}
  {id : I ↪ ℕ} {widths : I → ℕ} (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "published" => Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "dec" => Prod.mk axis (fun p j => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "initial" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings published)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "owners" m => fun j : Fin ar.header.d => TeamNative.owner R ((wl).weight (initial m)) j.val

include P in
/-- A declaration passing the true label and histogram guards yields a physical
eleven-stage return with its writer receipts and measured charge. Its first
label memory is available for comparison across different exterior assignments. -/
theorem admitted_writers
    (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad word R X)
    (range : declarationInRange word) (minimum : declaredMinimum word)
    (admitted : ∀ {es z m}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg
      published es z m → capacities wl tl X (initial m)) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase, readings selected j=readings published j) ∧
      TestRun pub mac (.block (beforeWriters ar.n (selectorWidth ar.n ar.K ar.h))) reg published
        ticks (declarationInRange word ∧ declaredMinimum word ∧ capacities wl tl X (initial selected))
        (fun h => WriterSources ar (pub 0).val controls f.team R dec (owners selected) (readings pub)
          (initial selected) (readings published) h.mem w) ∧
      ∃ events endReg out, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published events endReg out,
        ReturnedWriters ar D pp lp (ar.receivingOwner (pub 0).val axis R (initial selected)) dec (owners selected)
          pins H ∧ traceCost events ≤ ticks+writerTicks (D.directory pp lp).length ar.header.d := by
  obtain ⟨es,z,selected,run,cost,low,source,forward⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  exact ⟨es,z,selected,run,cost,low,source,forward.1 ⟨range,minimum,admitted run⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalHostDataTerm
section
/-! # Applying the host reader to the returned slotted writer and its actual packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- The original writer fixes the slot type, its finite enumeration and the three address maps.
They are common to the teams whose returned writers will use them. -/
private def returnedSlotInventory (writers : Expr) : TermElabM (Array Expr) := do
  forallBoundedTelescope (← inferType writers) (some 1) fun teams writerType => do
    unless teams.size == 1 do throwError "expected one returned writer per team"
    let some writer ← whnfUntil writerType ``SlottedWriter | throwError "expected the returned SlottedWriter"
    let operands := writer.getAppArgs
    let inventory := operands.extract (operands.size - 5) operands.size
    unless inventory.size == 5 do throwError "incomplete slotted writer inventory"
    for operand in inventory do
      if operand.containsFVar teams[0]!.fvarId! then throwError "the slot inventory varies by team"
    return inventory

/-- The raw input records the common volume used when the pinned packet was opened. -/
private def returnedPacketVolume (rawInputs : Expr) : TermElabM Expr := do
  forallBoundedTelescope (← inferType rawInputs) (some 1) fun teams inputType => do
    unless teams.size == 1 do throwError "expected one raw input per team"
    let some input ← whnfUntil inputType ``PinnedRawInput | throwError "expected the returned PinnedRawInput"
    let volume := input.getAppArgs.back!
    if volume.containsFVar teams[0]!.fvarId! then throwError "the packet volume varies by team"
    return volume

/-- Supply the original host reader from the first slot after its capacity bound through the
shared read. The packet fixes the volume and decoded declaration. The actual writer receipt
fixes the register bank. The resulting reader takes the original pin inputs next. -/
elab (name := nativeHostDataTerm) "nativeHostData% " callee:ident
    &"from" "[" frames:term "," processors:term "," guess:term "," inputs:term "," team:term "," writes:term "]"
    &"buffer" "[" old:term "," fresh:term "," gates:term "," outputs:term "," width:term "," off:term "," ell:term ","
      ctl:term "," bits:term "," claims:term "," pad:term "," raw:term "]"
    &"opening" rawInput:term:max &"reports" reg:term:max issued:term:max &"reads" shared:term:max : term => do
  let read (source : Term) : TermElabM Expr := elabTerm source none
  let reader ← elabTerm (← `(@$callee)) none
  let writers ← read writes
  let inventory ← returnedSlotInventory writers
  let rawFields ← read rawInput
  let volume ← returnedPacketVolume rawFields
  let source := inventory ++ #[← read frames, ← read processors, ← read guess, ← read inputs, ← read team, writers]
  let packet := #[← read old, ← read fresh, ← read gates, ← read outputs, ← read width, ← read off, ← read ell,
    ← read ctl, volume, ← read bits, ← read claims, ← read pad, ← read raw, rawFields]
  let atDecode := mkAppN reader (source ++ packet)
  let .forallE name domain _ _ ← whnf (← inferType atDecode) | throwError "missing the decoded declaration"
  unless name.eraseMacroScopes == `decoded do throwError "expected the decoded declaration, got {name}"
  let some equality ← whnfUntil domain ``Eq | throwError "the decoded declaration must be an equality"
  let decoded ← mkEqRefl equality.getAppArgs[1]!
  let afterRead := mkAppN atDecode #[decoded, ← read reg, ← read issued, ← read shared]
  let .forallE next _ _ _ ← whnf (← inferType afterRead) | throwError "missing the native pin continuation"
  unless next.eraseMacroScopes == `input do throwError "expected the native pin input, got {next}"
  return afterRead

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockFinitePrefix
section
/-! # The finite field processor's physical clock before the private suffix

The eleven group-schedule fragments use the frame left by the delivery
publication. The subsequent transmission loop charges each incident row,
including local ones, and the two-hop validators use the rounded link capacity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical LocalRow Transmission TeamScales Filter Finset
open private groups_deterministic from OAI.Fused.W0018a

/-- The precise clock returned by the real pinned schedule on a candidate declaration. -/
def rawScheduleTicks (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ) :=
  ((labelPrefixCost frame before+publicBootCost a saved)+(minimumCost a.n+
    (GroupWeights.ticks (weightLayout a frame index)+TeamNative.assignmentTicks (teamLayout a R)+
      (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame+writerTicks dataCount a.header.d

/-- The actual decoded cell count, number of product labels, populated demands,
and header coordinate count identify each native loop with its calibrated charge. -/
theorem rawScheduleTicks_eq (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ)
    (cells : before (frame+11)=a.cells) (labels : before (frame+56)=a.alphabet) (rows : before (frame+9)=dataCount)
    (axes : a.header.a=a.n+1) :
    let l := LabelIndex.layout frame before
    rawScheduleTicks a frame saved index R dataCount before =
      descriptorTicks l before (l.labels-1) (a.n+1) (weightLayout a frame index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  intro l
  have c : l.cells=a.cells := cells
  have z : l.labels=a.alphabet := labels
  have d : l.deliveryCount=dataCount := rows
  change l.labels=a.header.d^(a.n+1) at z
  simp only [rawScheduleTicks,labelPrefixCost,publicBootCost,minimumCost,directoryTicks,writerTicks,
    descriptorTicks,declarationTicks,GroupWeights.checkedTicks,teamLayout,CubeHeaderInstall.Inputs.cost,
    CubeHeaderInstall.Inputs.decoder,CubeArena.Layout.pairWriter,PairDirectory.Layout.count,PairDirectory.Layout.Z]
  change _=LabelIndex.directoryTicks l (l.labels-1) before+_+_+_+_+(CellBanks.setup.slots+l.cells*15+1)+
    (30+(l.labels*l.labels)*(24+27*(a.n+1)))+(DataWriter.setup.slots+l.deliveryCount*(DataWriter.step.slots+1)+5)+
    SharedRows.budget a.header.d+_
  rw [c,d,z,axes]
  simp only [l,HeaderDecode.cost]
  ring

/-- The schedule run used in the finite return fiber is charged by the same
physical allowance on every returning path from these published words. -/
theorem rawSchedule_return {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration a.n a.header.d} {group : Fin a.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} {pass : Prop} (saved index : ℕ)
    (clocked : PublicSchedule a D pp lp owner decl group pins pub mac s m
      (rawScheduleTicks a (pub 0).val saved index R (D.directory pp lp).length (readings m)) pass)
    (cells : readings m ((pub 0).val+11)=a.cells) (labels : readings m ((pub 0).val+56)=a.alphabet)
    (rows : readings m ((pub 0).val+9)=(D.directory pp lp).length) (axes : a.header.a=a.n+1)
    (z : Returns (scheduleGroups a.n (Tally.selectorWidth a.n a.K a.h)) pub mac s m) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost z.val.1 ≤ descriptorTicks l (readings m) (l.labels-1) (a.n+1) (weightLayout a (pub 0).val index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  obtain ⟨_,_,_,history,_,charge⟩ := clocked.1 (clocked.2 z.property).1
  rw [(z.property.unique_of_deterministic (groups_deterministic ..) history.runs).1]
  exact charge.trans_eq (rawScheduleTicks_eq a _ _ _ _ _ _ cells labels rows axes)

/-- Bound the actual route setup and full endpoint transmission allowance.
Nonlocal traffic is bounded by the same scheduled source table used for
the real local and remote transmission bits. -/
theorem finiteRouteTicks_le {w base n : ℕ} {ξ : ℝ} (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Range w) (self : Word w) (u : Fin l.teams) (fit : f.Fits w base) (same : f.teams=l.teams)
    (link : f.link=TeamScales.link ξ f.teams n) (labels : ∀ i<l.count, (row i).first<l.teams ∧ (row i).second<l.teams)
    (sent : ℕ) (outgoing : 256*sent ≤ exterior ξ f.processors n)
    (endpoints : ∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤ sent+exterior ξ f.processors n/256)
    (readback : (∑ i ∈ range l.count, (actual i).incident self) = ∑ i ∈ range l.count, endpointWidth (row i) u.val) :
    routeSetupBudget l row f+256*(1+l.count+∑ i ∈ range l.count, (actual i).incident self) ≤
      2048*(exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := exterior ξ f.processors n
  have demand (v : Fin l.teams) : ∑ j, Routing.demand (l.widthMatrix row) v j ≤ X/64 := by
    rw [l.demand_sum_eq row labels]
    have le : (∑ i ∈ range l.count, (row i).exteriorWidth v.val) ≤ ∑ i ∈ range l.count, endpointWidth (row i) v.val := by
      apply sum_le_sum
      intro i _
      unfold TableRow.exteriorWidth endpointWidth
      split_ifs <;> omega
    have cap := le.trans (endpoints v)
    dsimp only [X]
    omega
  have checked := routingCheckTicks_le f l row fit same ξ n link demand
  have setup : routeSetupBudget l row f ≤ routingCheckTicks f l row := by unfold routeSetupBudget routingCheckTicks; omega
  have real := endpoints u
  rw [readback]
  omega

/-- Measured startup, geometry, publication and the native schedule/route leave
at least half the original integer clock for the private field computation. -/
theorem finitePrefix_remaining {front publication schedule route ticks : ℕ}
    (startup : 4*front ≤ ticks) (published : 8*publication ≤ ticks) (routed : 8*(schedule+route) ≤ ticks) :
    schedule+route ≤ ticks-(front+publication) ∧
      ticks/2 ≤ (ticks-(front+publication))-(schedule+route) := by omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedScheduledBudget
section
/-! # The native team budget on the scheduled RAM of a returned signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM
open private canonicalRead from OAI.Fused.W0039

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)

include P room in
set_option maxHeartbeats 1200000 in
/-- The actual returning writer has passed the native group checks. They
control every realization of its exact greedy assignment on the same
returned label/interval output, including the one stored by NativeEntry. -/
theorem WriterHistory.pinned_budget_on_return {reg doneReg : Bank w} {es : List (TeamRAM.Event w)} {doneMem : Memory w}
    (W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published es doneReg doneMem)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg published)
    (select : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h)
    (spells : (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
      rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s select) :
    let decl := Scatter.Assignment.Routed.trueDeclaration ar.b ar.s select
    let tl := teamLayout ar R
    let prof := powerHeaderImage ar f.dst (readings z.val.2.2)
    ∀ scheduled : ℕ → ℕ, GroupWeights.ScheduleResult (weightLayout ar (pub 0).val decl.1.val) tl prof scheduled →
      (TeamBudget.Layout.mk (R+1) X tl.totals).Passes scheduled := by
  intro decl tl prof scheduled elected
  obtain ⟨tr,mid,selected,chooser,_,_,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad raw R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨_,_,cap⟩,_⟩ := test.2 W.runs
  obtain rfl : selected=z.val.2.2 := (chooser.unique_of_deterministic (by decide) z.property).2.2
  have shape : ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s := by rw [room.geometry]; rfl
  have axis : decl.1.val=readCode (ar.n+1) raw.1 := (canonicalRead select raw shape spells).1.symm
  apply (elected.passes_iff X).mpr
  rw [axis]
  exact cap

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCommonOwners
section
/-! # A common team assignment from the actual public data, labels and declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission Packing.Directory

variable (a : CubeArena.Layout) (frame : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
local notation "weights" => weightLayout a frame axis.val

private theorem array_word (m : ℕ → ℕ) (saved : ℕ) {x : ℕ} (lo : a.publicBase ≤ x) (hi : x < a.powerBase) :
    powerHeaderImage a saved m x = m x := by
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) m) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inr ((arena_label_arrays a).1.trans lo))]
  simp [CubePowers.image,show ¬a.powerBase ≤ x by omega]

/-- The power and header passes retain precisely the label and incoming demand of every cell. -/
theorem cell_words_after_header (m : ℕ → ℕ) (saved c : ℕ) (hc : c < a.cells) :
    powerHeaderImage a saved m (a.publicBase+c) = m (a.publicBase+c) ∧
      powerHeaderImage a saved m (a.demands+c) = m (a.demands+c) := by
  obtain ⟨_,endLabels,startData,endData,widths⟩ := arena_label_arrays a
  exact ⟨array_word a m saved (by omega) (by omega),array_word a m saved (by omega) (by omega)⟩

/-- The shared dense declaration seen by the physical group schedule is exactly the table
in the pinned nine-stage return. This holds through both intervening directory writers. -/
theorem NativeEntry.stored_rows {w controls : ℕ} {input orig final : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
    (entry : NativeEntry a frame controls axis R input orig final)
    (sources : DirectorySources a frame controls axis P w final)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1)
    (table : ∀ m, P m → CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows) :
    CubeLengths.StoredRows input (a.header.header+13+a.header.entries) rows := by
  obtain ⟨assigned,res,im⟩ := entry.image
  obtain ⟨ms,mc,prop,cells,pairs⟩ := sources
  have stored := table (readings ms) prop
  intro u v j
  let x := a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).val
  have rowLt := (CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).isLt
  have below : x < a.header.packetBase := by
    change _ < a.header.d*a.header.d*(a.n+1) at rowLt
    simp only [x,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
    omega
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have hp := (arena_label_arrays a).1
  have actual := scheduled_before a res im.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (x:=x) (by omega)
  have after := pairs.outside x (Or.inl (by change x < a.pairDirectory; omega))
  have c := (a.cellWriter frame controls axis).written_outside (readings ms) (a.cellWriter frame controls axis).cells x
    (Or.inl (by change x < a.hostDirectory; omega))
  change input x = _
  rw [← actual,after,congrFun cells x,c]
  exact stored u v j

private theorem row_word {m : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (stored : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows)
    (s t : ℕ) (hs : s < a.header.d) (ht : t < a.header.d) :
    m ((weights).rowAddr s t) = rows (Sym2.mk ⟨min s t,(min_le_left s t).trans_lt hs⟩ ⟨max s t,max_lt hs ht⟩) axis := by
  let x : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let y : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have le : x ≤ y := (min_le_left s t).trans (le_max_left s t)
  have read := stored x y axis
  rw [CubeLengths.entryOrder_val,ite_eq_left le] at read
  simpa only [x,y,weightLayout,GroupWeights.Layout.rowAddr,Nat.add_assoc] using read

private theorem loads_prefix (left right : ℕ → ℕ) (k : ℕ) (eq : ∀ j < k, left j=right j) :
    TeamNative.loads R left k=TeamNative.loads R right k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TeamNative.loads,TeamNative.loads,ih (fun j hj => eq j (by omega)),eq k (by omega)]

/-- The same physical declaration and actual native per-cell words force the same integer
histogram, greedy owner of each symbol and receiving team of each placed cell. -/
theorem common_owners {u v : ℕ → ℕ} (positive : 0 < a.header.d)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (first : CubeLengths.StoredRows u (a.header.header+13+a.header.entries) rows)
    (second : CubeLengths.StoredRows v (a.header.header+13+a.header.entries) rows)
    (cells : ∀ c < a.cells, u (a.publicBase+c)=v (a.publicBase+c) ∧ u (a.demands+c)=v (a.demands+c)) :
    (∀ s < a.header.d, (weights).weight u s=(weights).weight v s) ∧
      (∀ s : Fin a.header.d, TeamNative.owner R ((weights).weight u) s.val =
        TeamNative.owner R ((weights).weight v) s.val) ∧
      ∀ c < a.cells, a.receivingOwner frame axis R u c = a.receivingOwner frame axis R v c := by
  have symbol (c : ℕ) (hc : c < a.cells) : (weights).symbol u c = (weights).symbol v c := by
    change u (a.publicBase+c)/_ % _ = v (a.publicBase+c)/_ % _
    rw [(cells c hc).1]
  have same (s : ℕ) (hs : s < a.header.d) : (weights).weight u s=(weights).weight v s := by
    unfold GroupWeights.Layout.weight
    congr 1
    · apply Finset.sum_congr rfl
      intro q _
      have modLt := Nat.mod_lt q positive
      unfold GroupWeights.Layout.rowCharge
      rw [show (weights).groups = a.header.d from rfl]
      rw [row_word a frame axis first s (q%a.header.d) hs modLt,row_word a frame axis second s (q%a.header.d) hs modLt]
    · apply Finset.sum_congr rfl
      intro c hc
      have inside : c < a.cells := Finset.mem_range.mp hc
      unfold GroupWeights.Layout.dataCharge
      rw [symbol c inside]
      change (if _ then u (a.demands+c) else 0) = if _ then v (a.demands+c) else 0
      rw [(cells c inside).2]
  have owners (s : Fin a.header.d) : TeamNative.owner R ((weights).weight u) s.val =
      TeamNative.owner R ((weights).weight v) s.val :=
    congrArg firstMinimum (loads_prefix R _ _ s.val (fun j hj => same j (hj.trans s.isLt)))
  refine ⟨same,owners,fun c hc => ?_⟩
  unfold CubeArena.Layout.receivingOwner
  rw [symbol c hc]
  exact owners ⟨(weights).symbol v c,Nat.mod_lt _ positive⟩

/-- Reindex the data compiler's placement by the common receiver assignment, using
only cell numbers that actually occur in its positive-width directory. -/
theorem DemandInput.congr_owner {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {w : ℕ}
    {pub : Arg → Word w} {m : Memory w} {u v : ℕ → Fin (R+1)} (h : DemandInput a D pp lp u pub m)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, u c=v c) : DemandInput a D pp lp v pub m := by
  refine ⟨h.ready,h.records,h.count,h.raw,fun i => ?_⟩
  have eq := same _ (BankPlacement.populated_cell_lt place bounds i)
  exact ⟨(h.cells i).1.trans (congrArg Fin.val eq),(h.cells i).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
