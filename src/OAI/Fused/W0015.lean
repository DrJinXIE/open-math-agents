-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0008
import OAI.Fused.B0208
import OAI.Fused.B0341
import OAI.Fused.B0368x1
import OAI.Fused.B0320x1
import OAI.Computability.BorderVNP.PackedRoutingTeamAgreement
import OAI.Fused.B0357
import OAI.Fused.W0006
import OAI.Fused.B0239
import OAI.Fused.B0252x2
import OAI.Fused.B0252x0
import OAI.Fused.B0299x2
import OAI.Fused.B0346
import OAI.Fused.B0381x1
import OAI.Computability.BorderVNP.CubeScatterArenaAllocation

-- SOURCE OAI.Computability.BorderVNP.CubeRouteScheduledWriters
section
/-! # The two descriptor writers reached by the actual signed schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube RoutingISA.Transmission VPVNP.BurstRAM

/-- The native schedule preceding the two transmission writers, through the installation of the pair directory. -/
def beforeWriters (n bits : ℕ) : List Code := [LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n bits, HeaderDecode.program, CubeLengths.minimum, GroupWeights.checkedSchedule,
  CellBanks.install, PairDirectory.directory]

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- A decomposition of the actual signed schedule at the two writer entry states. -/
structure WriterHistory (n bits : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Registers on entering the data-demand writer. -/
  dataRegs : Bank w
  /-- RAM after installation of the receiving-cell and label-pair directories. -/
  dataInput : Memory w
  /-- Registers after publishing the data prefix. -/
  sharedRegs : Bank w
  /-- RAM containing the seven-word data records before appending shared rows. -/
  sharedInput : Memory w
  /-- Events through the final pair-directory installation. -/
  prefixTrace : List (TeamRAM.Event w)
  /-- Events that lower and publish the data-demand prefix. -/
  dataTrace : List (TeamRAM.Event w)
  /-- Events that append the strict-pair records and publish the total count. -/
  sharedTrace : List (TeamRAM.Event w)
  prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m prefixTrace dataRegs dataInput
  dataRun : Runs pub mac DataWriter.program dataRegs dataInput dataTrace sharedRegs sharedInput
  sharedRun : Runs pub mac SharedRows.program sharedRegs sharedInput sharedTrace t mt
  chronological : es = prefixTrace ++ (dataTrace ++ sharedTrace)

/-- Any real return of the entire scheduling program decomposes at these actual boundaries. -/
theorem scheduleGroups_writerHistory (run : Runs pub mac (scheduleGroups n bits) r m es t mt) :
    Nonempty (WriterHistory n bits pub mac r m es t mt) := by
  change Runs pub mac (.block ((beforeWriters n bits) ++ [DataWriter.program,SharedRows.program])) r m es t mt at run
  obtain ⟨u,mu,fs,gs,et,prefixRun,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mp run)
  obtain ⟨v,mv,ds,ss,ts,dataRun,sharedRun⟩ := Runs.seq_iff.mp tail
  exact ⟨⟨u,mu,v,mv,fs,ds,ss,prefixRun,dataRun,sharedRun,ts ▸ et⟩⟩

/-- Conversely these native returns give the return of the entire public schedule with its exact trace. -/
theorem WriterHistory.runs (H : WriterHistory n bits pub mac r m es t mt) : Runs pub mac (scheduleGroups n bits) r m es t mt := by
  rw [H.chronological]
  apply (Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mpr
  exact H.prefixRun.seq (H.dataRun.seq H.sharedRun)

/-- The native data compiler's address and width constraints on its genuine input image. -/
structure DataReady (pub : Arg → Word w) (m : Memory w) : Prop where
  frame : (pub 0).val+72 < 2^w
  teams : 0 < (DataWriter.layout (readings pub) (readings m)).pins.teams
  stride : (DataWriter.layout (readings pub) (readings m)).pins.stride < 2^w
  output : let d := DataWriter.layout (readings pub) (readings m)
           d.output+d.count*7 < 2^w
  separate : DataWriter.Separate (DataWriter.layout (readings pub) (readings m)) (readings m)
  rows : let d := DataWriter.layout (readings pub) (readings m)
         ∀ i < d.count, DataWriter.RowFits w d (readings m) i

/-- The actual compiler return is the complete seven-word record prefix, plus its published row count. -/
theorem WriterHistory.dataImage (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput) :
    H.sharedInput = DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput := by
  obtain ⟨_,_,run,_⟩ := DataWriter.program_runs pub mac H.dataRegs H.dataInput ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  exact (H.dataRun.unique_of_deterministic (by decide) run).2.2

/-- The real completed schedule contains the shared suffix written directly after the populated data prefix. -/
theorem WriterHistory.emitted (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput))) :
    g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)) (readings mt) := by
  have eqn := H.dataImage ok
  rw [← eqn] at fit fields ⊢
  exact (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fit base fields).asTest (by decide)).sound H.sharedRun).2

/-- The matching forward construction. The inputs are measured at the real return of the prefix;
both descriptor writers then run with no additional choices. -/
theorem scheduleGroups_complete_writers {u : Bank w} {mu : Memory w} {ps : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m ps u mu) (ok : DataReady pub mu)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu))) :
    ∃ es t mt, Runs pub mac (scheduleGroups n bits) r m es t mt ∧
      g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)) (readings mt) := by
  obtain ⟨ds,v,rd,_⟩ := DataWriter.program_runs pub mac u mu ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  obtain ⟨ss,t,mt,rs,_,image⟩ := SharedRows.run_program pub mac g v _ fit base fields
  exact ⟨_,t,mt,(WriterHistory.mk u mu v _ ps ds ss prefixRun rd rs rfl).runs,image⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteNativePlacement
section
/-! # Native descriptor placement in the physical pair-before-cell allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Cube BorderVNP.TeamContraction
open Packing.Directory BorderVNP.Cube.Physical

variable {w R n bits q a blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- All seven descriptor words fit. The team number and width are original machine words;
the new source and destination addresses have already been checked by the data writer. -/
theorem DataReady.record_fitted {m : Memory w} (ok : DataReady pub m) (i : ℕ)
    (hi : i < (DataWriter.layout (readings pub) (readings m)).count) (raw : Row)
    (atRow : DataWriter.demandAt (readings m) ((DataWriter.layout (readings pub) (readings m)).input+i*7) = raw) :
    ∀ x ∈ DataWriter.record (DataWriter.layout (readings pub) (readings m)) (readings m) raw, x < 2^w := by
  let d := DataWriter.layout (readings pub) (readings m)
  have fit := ok.rows i hi
  have dest := fit.destination
  have src := fit.source
  have lt (z : ℕ) : readings m z < 2^w := (m z).isLt
  have one : 1 < 2^w := by have := ok.frame; omega
  subst raw
  intro x hx
  simp only [DataWriter.record,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one
  · exact lt _
  · exact lt _
  · exact lt _
  · exact src
  · omega
  · exact dest

/-- The decoded populated demand prefix and true receiving bank of each record at the actual data-writer entry. -/
structure DemandInput (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (pub : Arg → Word w) (m : Memory w) : Prop where
  ready : DataReady pub m
  records : (DataWriter.layout (readings pub) (readings m)).output = ar.records
  count : (D.directory pp lp).length = (DataWriter.layout (readings pub) (readings m)).count
  raw : ∀ i : Fin (D.directory pp lp).length, DataWriter.demandAt (readings m)
    ((DataWriter.layout (readings pub) (readings m)).input+i.val*7) = (D.directory pp lp)[i.val]
  cells : ∀ i : Fin (D.directory pp lp).length, let emit := DataWriter.layout (readings pub) (readings m)
    let c := (D.directory pp lp)[i.val].cell
    readings m (emit.owners+c*2) = (owner c).val ∧ readings m (emit.owners+c*2+1) = ar.cellBank+c*ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {g : SharedRows.Layout} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {frame : ℕ}
local notation "items" => D.directory pp lp
local notation "count" => g.dataCount+g.groups.choose 2
local notation "table" => ar.table frame (g.dataCount+g.groups.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner blocks K h decl group

/-- The actual seven-word writers determine both the common scheduler records and
the full cell placement read later by the evaluator's routing pass. -/
theorem WriterHistory.placed (H : WriterHistory n bits pub mac r m es t mt)
    (demand : DemandInput ar D pp lp owner pub H.dataInput)
    (base : (pub 0).val = frame) (gFrame : g.frame = frame) (gRecords : g.records = ar.records)
    (gCount : g.dataCount = (items).length) (gBanks : g.banks = ar.pairBase)
    (gStride : g.stride = ar.pairStride) (gGroups : g.groups = ar.header.d)
    (enough : 2 < ar.teams) (frameLow : frame+31 ≤ ar.records) (countFit : count ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (fields : g.Fields (readings H.sharedInput)) (fitted : g.Fits w (readings H.sharedInput))
    (symbols : SymbolFrame g (readings H.sharedInput) blocks K h decl group)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (cellRoom : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride)
    (procs : D.processors = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.processors)
    (literal : D.literal = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.literal)
    (inputLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.processors*p.stride ≤ ar.pairBase)
    (subLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.ibase+p.count ≤ ar.pairBase) :
    let emit := DataWriter.layout (readings pub) (readings H.dataInput)
    g.Emitted (readings H.sharedInput) (readings mt) ∧ (table).recordsMatch row (readings mt) ∧
      WrittenPlacement table row mt pub D pp lp (fun c => (owner c).val) ar.cellBank ar.cellStride emit.pins := by
  intro emit
  have im := H.dataImage demand.ready
  have shared := (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fitted (base.trans gFrame.symm) fields).asTest
    (by decide)).sound H.sharedRun).2
  refine ⟨shared,?_⟩
  rw [im] at shared fitted symbols
  have fr := gFrame.trans base.symm
  have output := gRecords.trans demand.records.symm
  have sched : (table).records = emit.output := demand.records.symm
  have prefixCount := gCount.trans demand.count
  have sep : (pub 0).val+13 < emit.output := by rw [base,demand.records]; omega
  have recFit (i : Fin (items).length) := demand.ready.record_fitted i.val (demand.count ▸ i.isLt) (items)[i.val] (demand.raw i)
  have allocated := ar.table_allocated enough frameLow countFit arenaFit
  have bounds := ar.bank_bounds frame count w emit.pins countFit inputLow subLow arenaFit.le
  have pairLow : ar.pairBase ≤ ar.cellBank := (Nat.le_add_right ..).trans bounds.1
  have pairFit : g.banks+g.stride*g.groups^2 ≤ 2^w := by
    rw [gBanks,gStride,gGroups]
    exact bounds.1.trans ((Nat.le_add_right ..).trans bounds.2.1)
  have hw : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have high := demand.ready.frame
    have tiny : 2^w = 1 := by simp [hz]
    omega
  constructor
  · exact RouteRecords.recordsMatch_of_writers (D.directory pp lp) owner blocks K h decl group table g emit pub H.dataInput (readings mt) shared symbols fr output sched
      prefixCount demand.count rfl (.inl sep) demand.raw recFit (fun i => (demand.cells i).1)
  · apply WrittenPlacement.of_disjoint_writers pub allocated.1 emit g shared fitted fr output sched prefixCount D pp lp
      (fun c => (owner c).val) ar.cellBank ar.cellStride demand.count rfl (.inl sep) demand.raw recFit demand.cells
      placement bound cellRoom hw procs literal (inputLow.trans pairLow) (subLow.trans pairLow) (allocated.2.trans pairLow)
    · exact Or.inr (by simpa only [gBanks,gStride,gGroups] using bounds.1)
    · exact bounds.2.1
    · exact gBanks.symm ▸ bounds.2.2
    · exact pairFit

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCommonDemands
section
/-! # The native compact directory depends only on the actually placed private and live words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The same injected private entries and live ports, with the same cell assignment
and widths, give one ordered directory on all physical processor memories. -/
theorem BankPlacement.directory_eq {d : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {C : ℕ} {cell : A → Fin C} {id : A ↪ ℕ} {width : A → ℕ}
    (left : BankPlacement d pp lp A cell id width) (right : BankPlacement d pp' lp' A cell id width)
    (keys : ∀ k, left.key k=right.key k) (bound : d.DestinationBounds) : d.directory pp lp = d.directory pp' lp' := by
  apply d.directory_congr_keys pp lp pp' lp' bound
  intro k
  rw [left.entry,right.entry,keys]

end Packing.Directory

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

/-- A physical data input may be indexed by the canonical common list of populated demands. -/
theorem DemandInput.congr_directory {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {R w : ℕ} {owner : ℕ → Fin (R+1)} {pub : Arg → Word w} {m : Memory w}
    (h : DemandInput a D pp lp owner pub m) (eq : D.directory pp lp = D.directory pp' lp') :
    DemandInput a D pp' lp' owner pub m := by
  refine ⟨h.ready,h.records,eq ▸ h.count,?_,?_⟩
  · exact transfer eq (fun i row => DataWriter.demandAt (readings m)
      ((DataWriter.layout (readings pub) (readings m)).input+i*7)=row) h.raw
  · let emit := DataWriter.layout (readings pub) (readings m)
    exact transfer eq (fun _ row => readings m (emit.owners+row.cell*2)=(owner row.cell).val ∧
      readings m (emit.owners+row.cell*2+1)=a.cellBank+row.cell*a.cellStride) h.cells
where
  transfer {l r : List Packing.Directory.Row} (same : l = r) (P : ℕ → Packing.Directory.Row → Prop)
      (rows : ∀ i : Fin l.length, P i.val l[i.val]) : ∀ i : Fin r.length, P i.val r[i.val] := by subst r; exact rows

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePackedDemands
section
/-! # One ordered compacted demand list from the actual private and live geometry on every team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical

/-- Genuine geometry images of the same packed network yield one common list of data demands.
The selected memories and the locations of their placement tables may vary by team. Only
positive-width records contribute to the physical list. -/
theorem packed_exterior_directory {K s m n C d k b W : ℕ} {T : Type*} (ref : T) {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : T → Fields s m n C d k b σ) (x : T → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : T → ℕ) (gap : ℕ) (before after : T → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp ref) (lp ref) := by
  intro pp lp u
  let place (t : T) := (geometry t).networkPlacement N cell aux siteID edgeID portID
    (F t) (net t) (ids t) fit D original live width (head t) (origin t) gap (before t) (after t) (placed t) (room t)
  exact (place u).directory_eq (place ref) (fun _ => rfl) bounds

/-- Reading the canonical directory from team zero. -/
theorem packed_common_directory {R K s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fin (R+1) → Fields s m n C d k b σ) (x : Fin (R+1) → σ → Bool)
    (net : ∀ u, Represents N cell aux siteID edgeID portID (F u) (x u))
    (ids : ∀ u c, ((F u).cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin D.entries → N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (width : ∀ t, bits (live t)=D.block) (bounds : D.DestinationBounds)
    (head origin : Fin (R+1) → ℕ) (gap : ℕ) (before after : Fin (R+1) → ℕ → ℕ)
    (geometry : ∀ u, Image (F u) (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) (origin u) (before u))
    (placed : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Image (before u) D.entries (after u))
    (room : ∀ u, (privateLayout (head u) (origin u) m C D.entries D.description gap).Fits W (before u)) :
    let pp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).privatePairs
    let lp := fun u => Directory.ISA.placement (after u) (bases (origin u) m C D.entries).livePairs
    ∀ u, D.directory (pp u) (lp u) = D.directory (pp 0) (lp 0) :=
  packed_exterior_directory 0 D N cell aux siteID edgeID portID F x net ids fit original live width bounds
    head origin gap before after geometry placed room

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
section
/-! # A real free lane reads its own emitting directory's receiver -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission BorderVNP.Cube VPVNP.BurstRAM

variable {D R r K link V g m n C w entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0<g) (room : r*(2*K+R*link)≤V*g) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "dir" => freeDirectory R r K link V g entries desc

private theorem free_source_row (z : FreePort R r K) :
    let a := freeLane hg room z
    ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
      (lp (a.1.1.val*V+a.1.2.val)).1 := by
  have row (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin K) :
      let a := freeLane hg room (fromField u p f j)
      ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
        (lp (a.1.1.val*V+a.1.2.val)).1 := by
    obtain ⟨r,mem,_,_,_,_,_,_,same,_⟩ := freeLane_delivered hg room entries desc pp lp u p f j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by simpa only [List.get_eq_getElem] using (congrArg Directory.Row.cell hi).trans same⟩
  rcases z with ⟨u,p,j|j⟩
  · exact row u p 0 j
  · exact row u p 1 j

/-- The physical descriptor writer's actual owner word agrees with its routing destination
at every live literal or private input lane, including cells that have just one such lane. -/
theorem free_owner_on_writer {ar : CubeArena.Layout} {pub : Arg → Word w} {mem : Memory w} {owner : ℕ → Fin (R+1)}
    (demand : DemandInput ar dir pp lp owner pub mem) (placement : LivePlacement N cell edgeID portID lp)
    (z : FreePort R r K) :
    let c := cell (N.attach (freeLane hg room z).1)
    readings mem ((DataWriter.layout (readings pub) (readings mem)).owners+2*c.val)=(owner c.val).val := by
  intro c
  obtain ⟨i,h⟩ := free_source_row hg room pp lp z (entries:=entries) (desc:=desc)
  have atCell : ((dir).directory pp lp)[i.val].cell=c.val :=
    h.trans (congrArg Prod.fst (placement (freeLane hg room z).1))
  simpa only [atCell,Nat.mul_comm 2] using (demand.cells i).1

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
section
/-! # Reading the actual joint cube arena's eight padding literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeArena VPVNP.BurstRAM Tally
open private public_bounds from OAI.Fused.W0006

/-- The padding verifier is a projection of the full native arena's literal field encoder. -/
theorem arena_operand (L : CubeArena.Layout) {j v : ℕ}
    (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s j = some v) : L.operand j = some v := by
  unfold Pointers.operand at field
  split at field <;> simp_all [CubeArena.Layout.operand,arenaPointers,CubeArena.Layout.alphabet]

/-- The actual length-only 81-word cube extension spells every padding operand exactly,
using one whole-arena room bound and the fixed packet stride bound. -/
theorem arena_literal {w : ℕ} (L : CubeArena.Layout) (old : Fin 81 → Word w)
    (fit : L.stop < 2^w) (bankFit : bankWidth L.n L.b L.h L.K L.s < 2^w)
    (j : Fin 81) (v : ℕ) (field : (arenaPointers L).operand L.n L.header.d L.b L.h L.K L.s (31+j.val) = some v) :
    (L.extension old j).val = v := by
  obtain ⟨widths,powers,owners,triples,vertices⟩ := public_bounds L
  have singles := L.separated.2.1.trans vertices
  have Z : L.alphabet ≤ L.alphabet^2 := by
    by_cases zero : L.alphabet=0
    · simp [zero]
    · rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)
  have range : v < 2^w := by
    unfold Pointers.operand at field
    split at field <;> simp only [Option.some.injEq,reduceCtorEq] at field <;> try contradiction
    all_goals subst v
    all_goals first
      | exact bankFit
      | exact (show selectorWidth L.n L.K L.h ≤ bankWidth L.n L.b L.h L.K L.s from by unfold bankWidth supplyBase; omega).trans_lt bankFit
      | change L.alphabet < _; omega
      | dsimp only [arenaPointers]; omega
  simp [CubeArena.Layout.extension,arena_operand L field,TeamTapeInputEmit.word,Nat.mod_eq_of_lt range]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingMetadata
section
/-! # Preserving the actual width, owner and three-word directory images

The native scheduler writes its weights, team totals and owners after the width
array. Cell-bank setup writes at or above the host directory. The three packet
fields sit between the owner array and that directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA Tally

/-- Exactly the three ranges read by the metadata stages of the native padding guard. -/
def Pointers.Metadata (P : Pointers) (n d a : ℕ) : Prop :=
  (P.owners ≤ a ∧ a < P.owners+d) ∨
  (P.widths ≤ a ∧ a < P.widths+d^(n+1)*d^(n+1)) ∨
  (P.triples ≤ a ∧ a < P.triples+3*(d^(n+1)*d^(n+1)))

/-- Transfer the three actual native producer readouts through an arbitrary later pass
that leaves these addresses intact. -/
theorem TableReadback.transfer {P : Pointers} {d n : ℕ} {before after sched widths triples : ℕ → ℕ}
    {teams : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    (initial : TableReadback P d n before teams sched interval widths pair triples)
    (preserved : ∀ a, P.Metadata n d a → after a = before a) :
    TableReadback P d n after teams sched interval widths pair triples := by
  constructor
  · intro g
    exact (preserved _ (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left g.isLt _⟩)).trans (initial.owner g)
  · intro k hk
    exact (preserved _ (Or.inr (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩))).trans (initial.width k hk)
  · intro k hk f hf
    exact (preserved _ (Or.inr (Or.inr ⟨by omega,by omega⟩))).trans (initial.fields k hk f hf)

/-- Every addressed padding metadata word precedes the true transmission directory
and lies outside both packet and singleton output reservations. -/
theorem arena_metadata_range (L : CubeArena.Layout) (a : ℕ)
    (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.vertexBase ≤ a ∧ a < L.records := by
  have cut : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  rcases hit with h | h | h
  all_goals
    dsimp only [arenaPointers,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,CubeArena.Layout.pairDirectory,
      CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,CubeArena.Layout.groupWeights,
      CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.alphabet] at h ⊢
    simp only [pow_two] at h ⊢
    omega

/-- After real group-weight scheduling, cell-bank installation and packet-directory
construction, all three original readouts coexist at the actual arena addresses. -/
theorem tableReadback_after_pair (L : CubeArena.Layout) {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout} {cellBanks : CellBanks.Layout}
    {before scheduled directed table : ℕ → ℕ} (count : ℕ)
    (aligned : weights.groups = L.header.d ∧ weights.weights = L.groupWeights ∧ teams.totals = L.teamTotals ∧
      teams.owners = L.ownerBase ∧ interval.widths = L.widthBase ∧ cellBanks.dest = L.hostDirectory ∧ pair.table = L.pairDirectory)
    (widthsKept : ∀ k < L.alphabet^2, before (L.widthBase+k) = directed (interval.widths+k))
    (schedule : GroupWeights.ScheduleResult weights teams before scheduled)
    (image : PairDirectory.Image pair (cellBanks.written scheduled count) pair.count table) :
    TableReadback (arenaPointers L) L.header.d L.n table teams scheduled interval directed pair table := by
  obtain ⟨groups,ws,totals,os,_,cs,ps⟩ := aligned
  have widthsEnd : L.widthBase+L.alphabet^2 ≤ L.groupWeights := by
    unfold CubeArena.Layout.groupWeights CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  have mid : L.groupWeights ≤ L.teamTotals ∧ L.teamTotals ≤ L.ownerBase := by
    dsimp only [CubeArena.Layout.teamTotals,CubeArena.Layout.ownerBase]; omega
  have oh : L.ownerBase+L.header.d ≤ L.pairDirectory := le_rfl
  have ph : L.pairDirectory ≤ L.hostDirectory := Nat.le_add_right ..
  have kept (a : ℕ) (low : a < L.pairDirectory) : table a = scheduled a :=
    (image.outside a (Or.inl (ps ▸ low))).trans
      (cellBanks.written_outside scheduled count a (Or.inl (cs ▸ low.trans_le ph)))
  constructor
  · intro g
    change table (L.ownerBase+g.val) = _
    rw [os]
    exact kept _ ((Nat.add_lt_add_left g.isLt _).trans_le oh)
  · intro k hk
    change table (L.widthBase+k) = _
    change k < L.alphabet*L.alphabet at hk
    rw [← pow_two] at hk
    have low := (Nat.add_lt_add_left hk L.widthBase).trans_le widthsEnd
    rw [kept _ (low.trans_le (mid.1.trans (mid.2.trans ((Nat.le_add_right _ _).trans oh))))]
    apply (schedule.other _ ?_ ?_ ?_).trans (widthsKept k hk)
    · intro u _; rw [ws]; omega
    · intro j; rw [totals]; omega
    · intro u _; rw [os]; omega
  · intro k _ f _
    rw [ps]; rfl

/-- Between the native directed-interval return and the greedy scheduler, the powers
install and both declaration stages leave all occupied-width words intact. -/
theorem widths_after_prepare (L : CubeArena.Layout) (directed : ℕ → ℕ) (broadcast k : ℕ)
    (hk : k < L.alphabet^2) :
    (L.header.decoder broadcast).finalImage
      (L.header.image L.n (selectorWidth L.n L.K L.h)
        (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) (L.widthBase+k) = directed (L.widthBase+k) := by
  have start : L.header.packetBase ≤ L.widthBase := by
    have packet : L.header.packetBase ≤ L.packetEnd := Nat.le_add_right ..
    have single : L.packetEnd ≤ L.singleBank := by unfold CubeArena.Layout.singleBank; omega
    have pub : L.vertexBase ≤ L.widthBase := by
      unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
        CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
      omega
    exact packet.trans (single.trans (L.separated.2.1.trans pub))
  change L.header.header+13+2*L.header.entries+L.header.a ≤ L.widthBase at start
  rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ L.header.header+5; omega)
    (Or.inr (by change L.header.header+13+L.header.entries+(L.header.decoder broadcast).entries ≤ _;
                 have eq : (L.header.decoder broadcast).entries=L.header.entries := rfl; rw [eq]; omega))
    (Or.inr (by change L.header.header+13+2*L.header.entries+L.header.a ≤ _; omega))]
  have upper : L.widthBase+k < L.powerBase := by unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  simp [CubeHeaderInstall.Inputs.image,CubePowers.image,show ¬L.widthBase+k < L.header.header+13 by omega,upper.not_ge]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaPreserveGroups
section
/-! # Public words surviving the complete native grouping schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube

/-- All public group tables start after the secondary header, packet and vertex banks. -/
theorem Layout.group_order (a : Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.publicBase ≤ a.cableMean ∧
    a.publicBase ≤ a.dataMean ∧ a.publicBase ≤ a.widthBase ∧ a.publicBase ≤ a.ordinalBase ∧
    a.publicBase ≤ a.powerBase ∧ a.powerBase+(a.n+1) ≤ a.groupWeights ∧
    a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase ∧
    a.ownerBase ≤ a.pairDirectory ∧ a.pairDirectory ≤ a.hostDirectory ∧ a.hostDirectory ≤ a.records := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,Layout.heads,Layout.nodes,Layout.demands,
    Layout.cableMean,Layout.dataMean,Layout.widthBase,Layout.ordinalBase,Layout.powerBase,Layout.groupWeights,
    Layout.teamTotals,Layout.ownerBase,Layout.pairDirectory,Layout.hostDirectory,Layout.records]
  omega

/-- Label initialization and every assignment preserve the whole region below
the label output, including both the raw demand directory and pin array. -/
theorem label_before (L : Layout) (l : LabelIndex.Layout) (p : LabelTrial.Frame)
    (before : ℕ → ℕ) (z c : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated l) (endpoints : LabelIndex.Endpoints l before)
    (heads : l.heads=L.heads) (labels : p.labels=L.publicBase) (bins : p.cables=L.cableMean ∧ p.data=L.dataMean)
    {x : ℕ} (hx : x < L.publicBase) :
    p.prefix z rows (LabelIndex.image l before).mem c x = before x := by
  obtain ⟨_,hh,hc,hd,_⟩ := L.group_order
  rw [p.prefix_off z rows _ c x]
  · exact (LabelIndex.image_view l before alloc endpoints).input x (heads ▸ hx.trans_le hh)
  · intro i _ eq
    unfold LabelTrial.Frame.cacheAddr at eq
    split at eq <;> omega
  · intro j _; rw [labels]; omega

/-- The directed-interval pass, positional powers, static declaration, dynamic
declaration and read-only minimum check all preserve the old low input. -/
theorem declaration_before (L : Layout) {l : NativeIntervals.Layout} {old directed : ℕ → ℕ}
    (image : l.Image old l.count directed) (wi : l.widths=L.widthBase) (oi : l.ordinals=L.ordinalBase)
    (bits broadcast : ℕ) {x : ℕ} (hx : x < L.header.header) :
    (L.header.decoder broadcast).finalImage (L.header.image L.n bits
      (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) x = old x := by
  obtain ⟨low,_,_,_,hw,ho,hp,_⟩ := L.group_order
  rw [(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ x ∧ x < L.header.header+13) by omega),
      CubePowers.image,ite_eq_right (show ¬(L.powerBase ≤ x ∧ x - L.powerBase < L.n+1) by omega)]
    apply image.outside <;> omega
  · change x ≠ L.header.header+5; omega
  · left; change x < L.header.header+13+L.header.entries; omega
  · left; change x < L.header.header+13+2*L.header.entries; omega

/-- Greedy scheduling, the two-word cell-bank installer and the pair-directory
traversal retain all earlier arrays, including the complete power table. -/
theorem scheduled_before (L : Layout) {g : GroupWeights.Layout} {team : TeamNative.Layout}
    {c : CellBanks.Layout} {p : PairDirectory.Layout} {old scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team old scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.groupWeights) :
    table x = old x := by
  obtain ⟨_,_,_,_,_,_,_,_,tot,own,pair,cell,_⟩ := L.group_order
  obtain ⟨ws,ts,os,cs,ps⟩ := fields
  rw [pairs.outside x (.inl (by omega)),c.written_outside scheduled c.cells x (.inl (by omega))]
  exact weights.other x (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)

/-- A word below the secondary header survives every native stage from
entry of the label chooser through the published pair directory, immediately
before the transmission data writer. -/
theorem before_data (L : Layout) (lab : LabelIndex.Layout) (choice : LabelTrial.Frame)
    (orig : ℕ → ℕ) (z : ℕ) (rows : ℕ → List LabelTrial.Incident)
    (alloc : LabelIndex.Allocated lab) (endpoints : LabelIndex.Endpoints lab orig)
    (heads : lab.heads=L.heads) (labels : choice.labels=L.publicBase)
    (bins : choice.cables=L.cableMean ∧ choice.data=L.dataMean)
    {interval : NativeIntervals.Layout} {directed : ℕ → ℕ}
    (image : interval.Image (choice.prefix z rows (LabelIndex.image lab orig).mem lab.cells) interval.count directed)
    (wi : interval.widths=L.widthBase) (oi : interval.ordinals=L.ordinalBase) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled table : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) directed))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count table)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) {x : ℕ} (hx : x < L.header.header) :
    table x = orig x := by
  obtain ⟨low,_,_,_,_,_,power,group,_⟩ := L.group_order
  rw [scheduled_before L weights pairs fields (by omega),declaration_before L image wi oi bits broadcast hx]
  exact label_before L lab choice orig z lab.cells rows alloc endpoints heads labels bins (hx.trans_le low)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDataLayouts
section
/-! # Physical layouts of the two directories preceding the data writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM

/-- Cell receiving addresses, using the actual declared coordinate and its positional divisor. -/
def Layout.cellWriter (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) : CellBanks.Layout :=
  ⟨frame,a.cells,a.header.d,a.publicBase,a.ownerBase,a.hostDirectory,a.cellBank,a.cellStride,
    a.powerBase,a.header.header,controls,axis.val,a.header.d^axis.val⟩

/-- Three words per ordered pair of product labels in the public pair directory. -/
def Layout.pairWriter (a : Layout) (frame : ℕ) : PairDirectory.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,a.header.blocks,a.pairDirectory⟩

/-- Address ordering around the two native output directories. -/
theorem Layout.writer_order (a : Layout) :
    a.header.header+13 ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.groupWeights ∧
    a.groupWeights ≤ a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory ∧
    a.pairDirectory+3*a.alphabet^2 = a.hostDirectory ∧ a.hostDirectory+2*a.cells = a.records ∧
    a.records+7*a.maxRows ≤ a.pairBase ∧ a.pairBase ≤ a.stop := by
  obtain ⟨_,heads,_,_,_,_,power,_,_,_,_,_⟩ := a.group_order
  have hp : a.header.packetBase ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
    omega
  dsimp only [CubeHeaderInstall.Inputs.packetBase] at hp
  refine ⟨by omega,?_,?_,rfl,rfl,rfl,?_,?_⟩
  · dsimp only [Layout.groupWeights,Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,
      Layout.cableMean,Layout.demands,Layout.nodes,Layout.heads]; omega
  · dsimp only [Layout.ownerBase,Layout.teamTotals]; omega
  · dsimp only [Layout.pairBase,TableLayout.reserveEnd]; omega
  · dsimp only [Layout.stop,Layout.cellBank]; omega

/-- All field arithmetic of the cell-bank installer fits into the one physical arena. -/
theorem Layout.cellWriter_fits (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) {w : ℕ}
    (positive : 0 < a.header.d) (low : frame+112 ≤ a.header.header)
    (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    (a.cellWriter frame controls axis).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have hp : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have ha := axis.isLt
  constructor <;> dsimp only [cellWriter] <;> first | exact positive | exact pow_pos positive _ | exact room | omega

/-- The same allocator also covers unscaled pair ranks, binary vertex numbers, and
all scaled packet ordinals, even if no physical blocks are required. -/
theorem Layout.pairWriter_fits (a : Layout) (frame : ℕ) {w : ℕ}
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : frame+112 ≤ a.header.header) (room : a.stop < 2^w) : (a.pairWriter frame).Fits w := by
  obtain ⟨hh,lab,gw,own,pair,host,rec,stop⟩ := a.writer_order
  have group : a.powerBase+(a.n+1) = a.groupWeights := rfl
  have positive : 0 < a.header.d := by omega
  have sym : a.header.d ≤ a.alphabet := by
    exact (pow_one a.header.d ▸ Nat.pow_le_pow_right positive (by omega : 1 ≤ a.n+1))
  have binary : 2^(a.n+1) ≤ a.alphabet := Nat.pow_le_pow_left two _
  have alph : 0 < a.alphabet := pow_pos positive _
  have small := Nat.le_mul_of_pos_right a.alphabet alph
  have square := Nat.mul_le_mul sym sym
  have pkt : a.packetEnd ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank]; omega
  have used := Nat.le_mul_of_pos_right ((a.alphabet*a.alphabet)*2*a.header.blocks) bank
  have exactEnd : a.packetEnd = a.header.packetBase + (a.alphabet*a.alphabet)*2*a.header.blocks*
      Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by simp [Layout.packetEnd,CubeHeaderInstall.bankStop,mul_pow,Layout.alphabet]
  have count : (a.pairWriter frame).count = a.alphabet*a.alphabet := rfl
  rw [pow_two] at pair
  refine ⟨positive,?_,?_,?_,?_,?_,?_,?_⟩
  · change a.n+1 < _; omega
  · change a.header.d*a.header.d < _; omega
  · change 2^(a.n+1) < _; omega
  · change 2*((a.pairWriter frame).count)*(a.header.blocks+1) < _
    rw [count,Nat.mul_add,Nat.mul_one,Nat.mul_comm 2 (a.alphabet*a.alphabet)]
    omega
  · change a.pairDirectory+3*((a.pairWriter frame).count) < _
    rw [count]; omega
  · change frame+91 < _; omega
  · change a.header.header+7 < _; omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDemandEntry
section
/-! # Reading the raw packed demands and the assigned cell banks at the native data-writer entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission CubeArena Packing.Directory
open DiagonalResidueRAM (word_val)

variable {w R : ℕ} {pub : Arg → Word w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}

private theorem populated_positive (i : Fin (D.directory pp lp).length) : 0 < (D.directory pp lp)[i.val].width := by
  obtain ⟨_,_,_,h⟩ := (D.mem_directory_iff pp lp _).mp (List.getElem_mem i.isLt)
  exact h

/-- The selected raw demand's receiving cell is in the physical allocation, including
when its position resulted from splitting a field at a processor boundary. -/
theorem BankPlacement.populated_cell_lt {I : Type*} [Fintype I] {C : ℕ} {cell : I → Fin C}
    {id : I ↪ ℕ} {width : I → ℕ} (place : Packing.Directory.BankPlacement D pp lp I cell id width)
    (bound : D.DestinationBounds) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  let b : D.PopulatedBit pp lp := ⟨i,⟨0,populated_positive i⟩⟩
  let x := D.rawBit pp lp b
  let k := D.destinationKey pp lp bound x
  have col := (D.destinationKey_placement pp lp bound x).1
  change (D.row pp lp x.1).cell = (D.keyPlacement pp lp k.1).1 at col
  rw [place.entry] at col
  rw [D.populatedRow pp lp i]
  exact col ▸ (cell (place.key k.1)).isLt

/-- The word-level data writer decodes a physical pin frame without changing any of its dimensions. -/
theorem dataWriter_pins {L : Pins.Layout} {pub : Arg → ℕ} {m : ℕ → ℕ} (h : Pins.Frame L pub m) :
    (DataWriter.layout pub m).pins = L := by
  rcases L with ⟨t,T,p,l,k,w,I,H,S⟩
  simp only [DataWriter.layout,h.team,h.teams,h.processors,h.literal,h.link,h.width,h.ibase,h.hbase,h.starbase]

private theorem demand_congr (m v : ℕ → ℕ) (a : ℕ) (h : ∀ j < 7, m (a+j)=v (a+j)) :
    DataWriter.demandAt m a = DataWriter.demandAt v a := by
  unfold DataWriter.demandAt
  congr 1 <;> first | exact h 0 (by decide) | exact h 1 (by decide) | exact h 2 (by decide) |
    exact h 3 (by decide) | exact h 4 (by decide) | exact h 5 (by decide) | exact h 6 (by decide)

/-- At the actual post-group memory, reading the previously published seven-word directory
and the two-word cell assignments gives all numeric conditions of the native data writer.
The common arena sentinel and the physical packed-cell bounds cover every generated address. -/
theorem DemandInput.of_publication (ar : CubeArena.Layout) (L : Pins.Layout)
    (slotted entry : Memory w) (base : ℕ) (owner : ℕ → Fin (R+1))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = ar.records ∧
      readings slotted ((pub 0).val+72) = ar.hostDirectory)
    (keep : ∀ x < ar.header.header, readings entry x =
      readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)) x)
    (host : ∀ c < ar.cells, readings entry (ar.hostDirectory+c*2) = (owner c).val ∧
      readings entry (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ ar.header.header)
    (sameTeams : D.teams = L.teams) (fields : 0 < D.fields)
    (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ ar.maxRows) (room : ar.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (input : L.processors*L.stride ≤ ar.pairBase) (substitute : L.ibase+L.count ≤ ar.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride) :
    DemandInput ar D pp lp owner pub entry ∧ (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  let items := D.directory pp lp
  let d := DataWriter.layout (readings pub) (readings entry)
  let f := (pub 0).val
  let published := Packing.Directory.ISA.publish slotted f base items
  have frame (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : readings entry (f+j) = readings slotted (f+j) := by
    rw [keep _ (by dsimp only [f]; omega)]
    exact congrArg Fin.val (show published (f+j) = slotted (f+j) by
      dsimp only [published]; rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : f+j ≠ f+9),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (by dsimp only [f]; omega))])
  have fld (j : ℕ) (hj : j < 112) (ne : j ≠ 9) : frameField (readings pub) (readings entry) j =
      frameField (readings pub) (readings slotted) j := frame j hj ne
  have pins : d.pins = L := by
    apply dataWriter_pins
    constructor <;> first | exact (fld _ (by decide) (by decide)).trans pinFrame.team |
      exact (fld _ (by decide) (by decide)).trans pinFrame.teams | exact (fld _ (by decide) (by decide)).trans pinFrame.processors |
      exact (fld _ (by decide) (by decide)).trans pinFrame.literal | exact (fld _ (by decide) (by decide)).trans pinFrame.link |
      exact (fld _ (by decide) (by decide)).trans pinFrame.ibase | exact (fld _ (by decide) (by decide)).trans pinFrame.hbase |
      exact (fld _ (by decide) (by decide)).trans pinFrame.width | exact (fld _ (by decide) (by decide)).trans pinFrame.starbase
  obtain ⟨head,lab,gw,own,pair,hostDir,rec,stop⟩ := ar.writer_order
  have len : items.length < 2^w := by change base+items.length*7 ≤ _ at endRaw; omega
  have ct : d.count = items.length := by
    change readings entry (f+9) = items.length
    rw [keep _ (by dsimp only [f]; omega)]
    exact (congrArg Fin.val (Packing.Directory.ISA.publish_read slotted f base items (by dsimp only [f]; omega)).1).trans
      (word_val _ _ len)
  have src : d.input = base := (frame 8 (by decide) (by decide)).trans pointers.1
  have dst : d.output = ar.records := (frame 12 (by decide) (by decide)).trans pointers.2.1
  have ownBase : d.owners = ar.hostDirectory := (frame 72 (by decide) (by decide)).trans pointers.2.2
  have fitted (i : Fin items.length) := D.populated_words_fit_of_slabs pp lp bound fields tails
    (W:=w) (by rw [sameTeams,← pinFrame.teams]; exact (slotted _).isLt.le)
    (by rw [processors,← pinFrame.processors]; exact (slotted _).isLt.le)
    (by have := bound.fields; omega)
    (by rw [literal,← pinFrame.literal]; exact (slotted _).isLt)
    (fun k => by rw [place.entry]; have := (cell (place.key k)).isLt; omega)
    (fun k => by
      rw [place.entry,← place.width_eq k]
      have h := (DataSlabs.base_end_le cell id width (place.key k)).trans (fitBank _)
      have pos := Nat.zero_lt_of_lt (cell (place.key k)).isLt
      have scale := Nat.le_mul_of_pos_left ar.cellStride pos
      change ar.cellBank+ar.cells*ar.cellStride < _ at room
      exact h.trans (by omega)) i
  have atRow (i : Fin items.length) : DataWriter.demandAt (readings entry) (d.input+i.val*7) = items[i.val] := by
    rw [src]
    apply (demand_congr (readings entry) (readings published) _ ?_).trans
      (DataWriter.demandAt_published slotted f base items (by dsimp only [f]; omega) i (fitted i))
    intro j hj
    apply keep
    change base+items.length*7 ≤ _ at endRaw
    have := i.isLt; omega
  have ownerRead (i : Fin items.length) := host items[i.val].cell (BankPlacement.populated_cell_lt place bound i)
  have cellFit (i : Fin items.length) : items[i.val].cell < ar.cells := BankPlacement.populated_cell_lt place bound i
  change base+items.length*7 ≤ ar.header.header at endRaw
  have prefit : 0 < L.processors := processors ▸ bound.processors
  have strideFit : L.stride < 2^w :=
    ((Nat.le_mul_of_pos_left _ prefit).trans (input.trans stop)).trans_lt room
  refine ⟨⟨?_,dst,ct.symm,atRow,fun i => ?_⟩,pins⟩
  · constructor
    · omega
    · change 0 < d.pins.teams; rwa [pins]
    · change d.pins.stride < _; rwa [pins]
    · change d.output+d.count*7 < _; rw [dst,ct]; change items.length ≤ _ at rows; omega
    · constructor
      · left; rw [src,ct,dst]; omega
      · intro i hi
        let j : Fin items.length := ⟨i,ct ▸ hi⟩
        change d.owners+(DataWriter.demandAt _ _).cell*2+2 ≤ d.output ∨ _
        rw [atRow j,ownBase,dst]; left; have := cellFit j; omega
    · change ∀ i < d.count, DataWriter.RowFits w d (readings entry) i
      intro i hi
      let j : Fin items.length := ⟨i,ct ▸ hi⟩
      have hr := atRow j
      have positive := populated_positive (D:=D) (pp:=pp) (lp:=lp) j
      have limit := place.deliveredAt_lt bound ar.cellBank ar.cellStride fitBank ⟨j,⟨0,positive⟩⟩
      change ar.cellBank+items[j.val].cell*ar.cellStride+items[j.val].slot+0 < ar.stop at limit
      constructor
      · rw [src]; have := j.isLt; change i < items.length at this; omega
      · rw [hr,ownBase]; have := cellFit j; omega
      · change readings entry (d.owners+(DataWriter.demandAt _ _).cell*2+1)+(DataWriter.demandAt _ _).slot < _
        rw [hr,ownBase,(ownerRead j).2]; omega
      · rw [hr,pins]
        exact (D.source_below pp lp (List.getElem_mem j.isLt) bound.processors positive L processors literal
          ar.pairBase input substitute).trans_le (stop.trans room.le)
  · change readings entry (d.owners+_*2) = _ ∧ readings entry (d.owners+_*2+1) = _
    rw [ownBase]; exact ownerRead i

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaPreservePadding
section
/-! # The actual padding verifier's field and table reads after native owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Padding metadata lies above the *end* of the vertex output directory. -/
theorem Layout.padding_range (L : Layout) {a : ℕ} (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.publicBase ≤ a ∧ a < L.records := by
  obtain ⟨_,_,_,_,wi,_,power,g,t,o,p,_⟩ := L.group_order
  constructor
  · rcases hit with h | h | h
    all_goals dsimp only [arenaPointers] at h; omega
  · exact (arena_metadata_range L _ hit).2

/-- The immutable lookup installer writes at and above the end of the entire cube arena. -/
theorem Layout.constants_before (L : Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry L.n L.b L.h L.K L.s → ℕ) (m : ℕ → ℕ) {x : ℕ} (hx : x < L.stop) :
    CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id m x = m x := by
  apply CubeConstants.image_outside
  · exact hx.ne
  · change x ≠ L.stop+1; omega
  · left; change x < L.stop+2; omega
  · left; unfold CubeConstants.idBase; omega

/-- One physical word across all stages following the public pair-directory
writer. The route lower-region equality comes from `route_before_records`;
the owned return is the native traversal's checked output, including its actual
vertex-count publication. -/
theorem Layout.padding_word {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame = (pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {x : ℕ} (below : x < L.records) (count : x ≠ (pub 0).val+13)
    (keep : (x ∈ source scanner L.powerBase L.n ∧ x ≠ scanner.frame+46) ∨ L.publicBase ≤ x) :
    final x = m x := by
  have own : final x = installed x := keep.elim (fun h => returned.sourceWords _ h.1 h.2) (returned.above x)
  have endAt : L.records ≤ L.stop := by
    unfold Layout.stop Layout.cellBank Layout.pairBase TableLayout.reserveEnd; omega
  apply own.trans
  apply Fin.ext
  change readings installed x = readings m x
  rw [written,L.constants_before f id (readings postRoute) (below.trans_le endAt)]
  exact (congrArg Fin.val (routed x below)).trans
    (emitted_before_records emit pub m shared primary records x (arena ▸ below) count)

/-- All eight literal operands and the three primary header controls are
in the protected input portion of the actual owned-row scan. -/
theorem primary_padding_read {scanner : TeamRowPrepare.Layout} {power n k : ℕ}
    (hk : k = 0 ∨ k ∈ fixedFields) :
    scanner.frame+k ∈ source scanner power n ∧ scanner.frame+k ≠ scanner.frame+46 ∧
    scanner.frame+k ≠ scanner.frame+13 := by
  have bounds : k < 112 ∧ k ≠ 46 ∧ k ≠ 13 := by
    rcases hk with rfl | h
    · decide
    · simp [fixedFields] at h
      omega
  exact ⟨primary bounds.1,by omega,by omega⟩

/-- The three metadata arrays written by genuine native producers survive
the routing, cube constants and the entire owned traversal in the actual
memory that enters `Padding.verify`. -/
theorem Layout.padding_tables {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primary : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x = preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    {scanner : TeamRowPrepare.Layout} {blocks : ℕ}
    {A : Data L.n scanner.d blocks L.b L.h L.K L.s} {owner : Fin scanner.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback A owner L.powerBase L.vertexBase L.publicBase installed final)
    {team : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    {scheduled widths table : ℕ → ℕ}
    (metadata : TableReadback (arenaPointers L) L.header.d L.n (readings m) team scheduled interval widths pair table)
    (low : (pub 0).val+112 ≤ L.header.header) :
    TableReadback (arenaPointers L) L.header.d L.n (readings final) team scheduled interval widths pair table := by
  apply metadata.transfer
  intro x hit
  obtain ⟨hi,lo⟩ := L.padding_range hit
  have hx : (pub 0).val+112 ≤ x := low.trans (L.group_order.1.trans hi)
  exact congrArg Fin.val (L.padding_word pub emit shared primary records arena routed f id written returned
    lo (by omega) (Or.inr hi))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end
