-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0029
import OAI.Fused.W0056
import OAI.Fused.W0048
import OAI.Fused.W0043
import OAI.Fused.B0320x1
import OAI.Computability.BorderVNP.DiagonalExternalFragmentScatter
import OAI.Computability.BorderVNP.PackedCompilerRows
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Fused.W0053
import OAI.Fused.W0050
import OAI.Fused.W0057
import OAI.Fused.W0049
import OAI.Fused.W0055
import OAI.Fused.W0052a
import OAI.Fused.W0024
import OAI.Fused.W0019

-- SOURCE OAI.Computability.BorderVNP.FragmentDirectoryInputArena
section
/-! # The schedule clock's fragment inputs at the actual signed-arena addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

variable {w u v k ctl : ℕ} (pub : Arg → Word w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem

/-- Construct the argument stage's real fragment input from its post-report RAM.
The emitter's three scans determine the occupied row count. Its count store and
the signed arena's preserved scalar controls supply the bucketer's header. -/
noncomputable def FragmentDirectoryInput.ofArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (low : head+112 ≤ ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count = a.cube.cables) (raw : mem (head+9) ≤ a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w) :
    FragmentDirectoryInput pub m := by
  let info := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  refine ⟨f,a.fragments.bucket ((f).stream mem).length,ctl,rfl,fit,?_,rfl,cellCount.symm,
    info.1,info.2.1,info.2.2.1,info.2.2.2⟩
  change a.fragments.quads = mem (mem (head+92)+28)
  rw [ptr]
  exact (words ⟨28,by decide⟩).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentDirectoryInputPublication
section
/-! # The argument clock input of a genuine routing geometry publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open GeometryAdvice

variable {W w J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (m : Memory W)
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "ctl" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride in
/-- The geometric representation, preserved native output columns and published
cell banks determine the entire argument-stage fragment input at the current
physical memory. Its dynamic row count comes from the compacted directory. -/
noncomputable def FragmentDirectoryInput.ofPublication {geo input scheduled written : ℕ → ℕ}
    {readerIn readerGuess readerGates teams : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=ctl) (controls : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory) (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head ctl axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) : FragmentDirectoryInput pub m := by
  have fitting := FragmentRows.fits_of_publication a N cell aux siteID edgeID portID F rep codes fits stride dir pp lp
    raw profile gates words width W tail high cube complete header ctrl (controls ⟨28,by decide⟩) base rawAt count
    capacity host image keep axis assigned banks endpoints
  have low : head+112 ≤ ctl := by
    dsimp only [controlsBase,bases,Allocation.dest,Allocation.temp]
    omega
  have geom := FragmentRows.controls_before_header (fresh := firstFree) (u := profile) (k := gates) (b := width) (w := W) complete
  have within : ctl+37 ≤ a.cube.header.header := cube ▸ geom
  have before := within.trans (FragmentRows.arena_order a).1
  exact ofArena pub m a fitting ctrl controls low before header.edges (count ▸ capacity) header.cells high

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentNativeWords
section
/-! # Sparse exterior sources in a genuine recovered owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar W}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local notation "axis" => chosen ar.b ar.s q.1
local notation "host" => hostLayout F.pub F.output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding F.pub F.output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

set_option quotPrecheck false in
local notation "single" => fun x => lookup q.2 (.inl x)
set_option quotPrecheck false in
local notation "bitsAtEnd" => fun side j => readEnd single (demands q.2) side (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap j)

include writer symbols handoff receipt tab in
/-- Every actual host destination contains the one recovered physical assignment's
endpoint bit or the program's true raw literal/substitution. The two ordered
fields need no input convention on their unused and padded lanes. -/
theorem native_source_words_at_inputs (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  have packets : (fun t => (host t).packets) = fun _ => ar.header.packetBase := funext fun t => (pointers t).1
  have singles : (fun t => (host t).singles) = fun _ => ar.singleBank := funext fun t => (pointers t).2
  have banks : EndBanks axis group (fun t => (host t).packets) (fun t => (host t).singles)
      (fun t => readings (F.output t)) single (demands q.2) ar.K ar.s := by
    rw [packets,singles,←receipt.allocation]
    exact receipt.recovered.endBanks
  constructor
  · intro side e j
    exact host_crossing_word N cell edgeID portID il ord row label axis group Fin.valEmbedding F.pub F.output
      origin stride tab banks cap side e j
  · intro z a c
    let pos := laneAddress lp a
    let who := group (label c axis)
    let addr := origin+c.val*stride+pos.2
    have atCell : pos.1 = c.val := congrArg Prod.fst (place a.1)
    have atPos := placedOrdinal N cell edgeID portID place c ⟨a.1,rfl⟩ a.2
    change pos = _ at atPos
    have limit : pos.2 < suppliedSize N cell c := by rw [atPos]; exact Fin.isLt _
    have kept := host_prefix_free_lane N cell edgeID portID place (tab.cables who) origin stride
      (tab.bases who) tab.room (host who).count le_rfl a
    dsimp only at kept
    change (host who).prefix (readings (F.output who)) (host who).count
      (origin+pos.1*stride+pos.2) = readings (F.output who) (origin+pos.1*stride+pos.2) at kept
    rw [atCell] at kept
    have high : ar.publicBase ≤ origin := bank ▸ (ar.separated.2.2.2.1.trans (Nat.le_add_right ..))
    have below : addr < ar.stop := by
      change origin+c.val*stride+pos.2 < _
      rw [bank,step]
      exact FragmentRows.cell_address (c.isLt.trans_le cells) (step ▸ limit.trans_le (tab.room c))
    have old := writer.owned_delivery_word symbols handoff receipt who addr (by dsimp [addr]; omega) (.inl below)
    have field := received_free_word f hg room input subst z
    have posOwner : owner pos.1 = who := (congrArg owner atCell).trans (assigned z)
    dsimp only at field
    change (H (owner pos.1)).history.val.2.2 (origin+pos.1*stride+(lp (a.1.1.val*V+a.1.2.val)).2+a.2.val) =
      Fin.ofNat _ (freeBits G input z).toNat at field
    rw [posOwner,atCell,Nat.add_assoc] at field
    have word : (H who).history.val.2.2 addr = Fin.ofNat _ (freeBits G input z).toNat := field
    have lim : 1 < 2^W := Nat.one_lt_pow f.word.ne' (by decide)
    refine kept.trans ((congrArg Fin.val (old.trans word)).trans ?_)
    cases freeBits G input z <;> simp [Nat.mod_eq_of_lt lim]

include writer symbols handoff receipt tab in
/-- A global receiving schedule also supplies the lane-specific owner reads. -/
theorem native_source_words (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val = group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  exact native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg room place
    input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers bank step cells

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryCompilerRows
section
/-! # Fixed compiler rows through the actual selected private history

Every attained child carries its own executable private programs. A public
crossing stage installs their retained and fresh site programs, and the dense
save reorders the cables. Induction on the actual histogram trace carries the
fixed row bounds through both operations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- Each private lineage exposes precisely the executable retained or born
site installed at its true host by the crossing stage. -/
theorem privatePrograms_program (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seedName position siteID edgeID portID
        (fun u => (old u.1 u.2).program)
        (fun u => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot) portID
          u e s.label s.perm seedName s.orient (0,false) q edgeID) v := by
  rcases v with oldV | fresh <;> rfl

set_option maxHeartbeats 1800000 in
/-- On each attained histogram, every current site is exactly the installed
site of the selected crossing, with the same fixed compiler bounds. -/
theorem privatePrograms_compilerRows (prior : ∀ j v, ((old j v).program).CompilerRows e)
    (v : (s.result e q).pack.layout.Site) :
    ((s.privatePrograms e q old siteID edgeID portID seedName position v).program).CompilerRows e := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_compilerRows e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

/-- The local scalar address and global signed ID scales hold on each
selected installed one-copy table. -/
theorem privatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, position z ≤ U) (prior : ∀ j v, (old j v).program.SplitFields V U)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SplitFields V U := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_splitFields e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ localSize globalIDs (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] [Field K] in
private theorem carry_forall {E : ℕ} {P : Type} {b : P → ℕ} {fin fin' : Fintype P} {d : ℕ}
    (Q : Site → Prop) (p saved : PlacedPack D P b K I d) (edges : p.pack.layout.Edge ↪ Fin E)
    (h : saved = p.dense edges) (u : @Site.Programs D P fin b p.pack.layout) (good : ∀ v, Q (u v).program) :
    ∀ v, Q ((carryPrivatePrograms p saved edges h (fin' := fin') u v).program) := by
  subst saved
  exact good

set_option maxHeartbeats 1800000 in
/-- Reindexing the selected programs through the exact saved cable order
preserves any pointwise property of the executable site program. -/
theorem savePrivatePrograms_forall (Q : Site → Prop) (i : Fin rounds) (c : Fin k → A i.val)
    (q : (F.stage i c).Index e) (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (step : ∀ v, Q (((F.stage i c).privatePrograms e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program)) :
    ∀ v, Q ((F.savePrivatePrograms store rows number i c q old v).program) := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carry_forall Q (st.result e q) (view (i.val+1) (F.advance i c q)) (store.number i c q)
    (store.stored i c q) next step

set_option maxHeartbeats 1800000 in
/-- A depth-indexed site invariant that holds at each selected private
transition holds on every replayed program. The induction follows the same
child and histogram indices as the native history. -/
theorem replayPrivatePrograms_induction (Q : ℕ → Site → Prop)
    (step : ∀ (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j v, Q i.val (old j v).program) → ∀ v,
      Q (i.val+1) (((F.stage i c).privatePrograms e q old (rows.sites i c q)
        (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number v).program))
    (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, Q 0 (initial v).program) (q : (F.system.histories n hn a).Index) :
    ∀ v, Q n ((F.replayPrivatePrograms store rows number n hn a initial q v).program) := by
  let good := fun (i : ℕ) (x : A i) (pr : Site.Programs (view i x).pack.layout) => ∀ v, Q i (pr v).program
  apply F.replayPrivatePrograms_invariant store rows number good
    (fun i c q old prior => F.savePrivatePrograms_forall store rows number (Q (i.val+1)) i c q old
      (step i c q old prior)) n hn a initial ?_ q
  clear q hn
  induction n with
  | zero => exact bottom
  | succ n ih =>
    intro j
    exact ih (a j) (subInitial (view := view) n a initial j) (fun v => bottom ⟨j,v⟩)

set_option maxHeartbeats 1800000 in
/-- At every actual attained state, the compiler receives the same fixed
per-record and per-factor bounds chosen from the paid identity, and its
selector widths remain valid. -/
theorem replayPrivatePrograms_compilerRows (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.CompilerRows e) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.CompilerRows e)
    (fun i c q old h => (F.stage i c).privatePrograms_compilerRows e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- The same true selected history carries the separate local scalar and
global ID scales. An ID's numeric value is independent of the dimension of
the factor table containing it. -/
theorem replayPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (globalIDs : ∀ z, number z ≤ U) (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SplitFields V U) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SplitFields V U)
    (fun i c q old h => (F.stage i c).privatePrograms_splitFields e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number localSize globalIDs h) n hn a initial bottom q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFlatCompilerRows
section
/-! # Compiler bounds of the flattened private programs returned by an epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Flattening the input site banks in row-major order preserves every
pointwise property of their current executable programs. -/
theorem nestedPrivatePrograms_forall (Q : Site → Prop) (n : ℕ) (flat : Fin (k^n) → X)
    (initial : ∀ i, Site.Programs (leaf (flat i)).layout) (h : ∀ i v, Q (initial i v).program) :
    ∀ v, Q ((nestedPrivatePrograms leaf n flat initial v).program) := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rintro ⟨j,v⟩
    exact ih (fun z => flat (copyIndex k n (j,z))) (fun z => initial (copyIndex k n (j,z)))
      (fun z => h (copyIndex k n (j,z))) v

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- All flattened output programs meet the fixed compiler row bounds of the
paid identity when the actual independent input banks do. -/
theorem flatPrivatePrograms_compilerRows (base : ∀ i v, (initial i v).program.CompilerRows e) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.CompilerRows e :=
  F.replayPrivatePrograms_compilerRows store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.CompilerRows e) _ flat initial base) q

/-- Local scalar fields and global IDs retain their separate uniform scales
through the actual dense save and flattening at the end of the epoch. -/
theorem flatPrivatePrograms_splitFields {V U : ℕ} (localSize : tableLimit e ≤ V)
    (ids : ∀ z, number z ≤ U) (base : ∀ i v, (initial i v).program.SplitFields V U) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SplitFields V U :=
  F.replayPrivatePrograms_splitFields store rows number localSize ids rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) (fun s => s.SplitFields V U) _ flat initial base) q

end Program

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySignFree
section
/-! # Sign-free private factors along the true selected histories

The crossing identity's scalar is read through its reported entry ID. No
negative local multiplier is introduced by retaining a source program,
installing a paid site, subdividing a cable, or flattening the selected banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np)

/-- The selected original sites retain their one-copy factors, and each new
hop is a pure equality with an empty factor list. -/
theorem subdividePrivatePrograms_signFree (prior : Site.Programs N) (h : ∀ v, (prior v).program.SignFree)
    (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.SignFree := by
  rcases z with v | j
  · exact h v
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

/-- At each retained or fresh site, the executable program on this attained
histogram uses only sign-free factors. -/
theorem privatePrograms_signFree (prior : ∀ j v, (old j v).program.SignFree)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position v).program.SignFree := by
  rw [s.privatePrograms_program e q old siteID edgeID portID seedName position v]
  exact roundSites_signFree e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID _ _ (fun u => prior u.1 u.2) v

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Every site of the true selected dense replay preserves the absence of a
local sign factor from the original independent banks. -/
theorem replayPrivatePrograms_signFree (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (bottom : ∀ v, (initial v).program.SignFree) (q : (F.system.histories n hn a).Index) :
    ∀ v, (F.replayPrivatePrograms store rows number n hn a initial q v).program.SignFree :=
  F.replayPrivatePrograms_induction store rows number (fun _ s => s.SignFree)
    (fun i c q old h => (F.stage i c).privatePrograms_signFree e q old (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn a initial bottom q

/-- Flattening the actual bank histories in their copy order retains sign-free
private factors at every returned site. -/
theorem flatPrivatePrograms_signFree (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (base : ∀ i v, (initial i v).program.SignFree) :
    ∀ v, (F.flatPrivatePrograms store rows number flat initial q v).program.SignFree :=
  F.replayPrivatePrograms_signFree store rows number rounds le_rfl (leavesEquiv k _ rounds flat)
    (nestedPrivatePrograms _ _ flat initial)
    (nestedPrivatePrograms_forall (fun x => (view 0 x).pack) Site.SignFree _ flat initial base) q

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNodeFrame
section
/-! # Compiling a scheduled node on the actual named child arrays

The dense-receipt circuit reads the canonical product tile and catalog fields
from the children's stored pins. Reindexing its outputs to the scheduled
successor rectangle preserves the gate count, the selected receipt, and the
accepted history words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- A single choice of compiler constants covers every scheduled depth and
rectangle. The circuit reads the supplied named predecessor words and returns
the scheduled-node semantics for all accepted histograms, with precisely the
native front-end and dense serializer gate bound. -/
theorem scheduledNode_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T l, k*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+k*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound k V E w data (Fintype.card src.bins.types) q (lev+1) src.word vol T +
              SelectedNodeCost.backend (Fintype.card src.bins.Bin) ((sitePattern (n := src.word) src.bins).bins)
                q src.word C p F s k V E seeds d l) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := selectedOperands_frames src hm
  refine ⟨P₀,cut,front,C,p,F,s,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed
  subst old
  intro vol q data hden fits run fitsV fitsSeed fitsV' fitsE' hword
  let Data := ProductSlots q (lev+2*src.word+1) ⊕ ↥S
  let field := segmentField (factorEnum D) S (lev := lev+2*src.word) rfl
  have hw : W < 2^w := (Nat.le_mul_of_pos_left W hk).trans_lt fits
  obtain ⟨O,native,keySize,oldCost,cost,reads⟩ := make (P := P) (bits := bits) lev d k floor hd level hk (by omega)
    (Data := Data) V E seeds W w field seed hden hw run fitsV fitsSeed (hv ▸ fitsV') (he ▸ fitsE') hword
  obtain ⟨f,hsize,hsem⟩ := node_from_native.{u,v} (P := P) (bits := bits) src hm hk level seed
    hs hv he fits native O keySize oldCost (by
      intro Extra child prep ready cap
      exact reads (fun i => (child i).placed) (fun i => (child i).names.sites) (fun i => (child i).names.cables)
        (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) prep
        (fun i => (ready i).present) (fun i => (ready i).geometry) cap)
  refine ⟨f,?_,hsem⟩
  intro T l hE hW hD hL hG
  rw [hsize]
  exact cost T l hE hW hD hL hG

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNodeEnvelope
section
/-! # Row and word budget for an actual scheduled node

The canonical payload uses three Boolean wires per quaternion position and one
tag per finite catalog element. This gives a fixed linear depth bound on its
width. The circuit cost includes its validity flag and all histogram inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows Shortening.PublicPopulation BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- Gates, conjunction, and histogram words of a scheduled combining frame
have one row-volume factor times a fixed power of the logarithmic address
budget. The full named-state receipt is retained for the very same frame. -/
theorem scheduledNode_envelope (hm : 0 < m) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (old lev d k : ℕ) (hold : old=lev+2*src.word)
        (_ : src.floor ≤ lev) (_ : 1 ≤ d) (_ : lev+1=d+2*src.word) (hk : 0<k)
        (_ : cut ≤ old+1) (V E V' E' seeds W w : ℕ) (S' : Finset (HyperbolicHost (Cube D)))
        (_ : S'=src.bins.successorSites src.word e)
        (_ : V'=siteCapacity e (k*V) seeds) (_ : E'=edgeCapacity e (k*E) seeds)
        (_ : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → k*W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → V' ≤ 2^w → E' ≤ 2^w →
        Nat.clog 2 (DirectoryCircuit.widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
          (Pins S' (lev+1) V' E' w ⊕ Unit),
          (∀ T, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            f.size+(2*k+4)+Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          NodeRun.{u,v} (P := P) (bits := bits) src hold hk S' W f := by
  obtain ⟨P₀,cut,front,C,p,F,s,hP,make⟩ := scheduledNode_frames.{u,v} src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  let G := 90*q+S.card
  obtain ⟨A,z,hcost⟩ := SelectedNodeCost.bound_le front (Fintype.card src.bins.types) bins bank
    e.count q src.word G 1 C p F s
  refine ⟨P₀,cut,A,z,hP,?_⟩
  intro P bits old lev d k hold floor hd level hk hcut V E V' E' seeds W w S' hs hv he seed vol den fits run fitV fitSeed fitV' fitE' hword
  obtain ⟨f,hf,hsem⟩ := make (P := P) (bits := bits) old lev d k hold floor hd level hk hcut
    V E V' E' seeds W w S' hs hv he seed den fits run fitV fitSeed fitV' fitE' hword
  refine ⟨f,?_,hsem⟩
  intro T hV hE hw
  let data := Fintype.card (ProductSlots q (old+1) ⊕ ↥S)
  have payload : data ≤ G*(lev+1+2*src.word+1)^1 := by
    have hr : S.card ≤ S.card*(old+2) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [data,ProductSlots,StackFrame.Slots,AddressCircuit.width,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_bool,Fintype.card_coe,G,pow_one]
    rw [show lev+1+2*src.word+1 = old+2 by omega]
    nlinarith only [hr]
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have hwords : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,hh⟩ := hcost k V E w data lev d vol T seeds hV hE hw
    (depth_le_clog_tiles (Cube D) (lev+1)) level payload hvol
  rw [hwords]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (hf T l hE hw hd' hkey hterms) _) _).trans hh

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryOuterPrivateSites
section
/-! # Retained private work on every attained enriched outer history

A full epoch starts from the actual child edge directories, installs its
routed subdivisions, executes the chosen normalized histogram, and flattens
its returned ports. The outer recursion follows the machine's own branch
indices and provides the private site tapes on exactly its terminal state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Present the same stored site programs using another enumeration of the same finite ports. -/
noncomputable def changePrivateInstance {D : ℕ} {Q : Type} {widths : Q → ℕ} (N : Network D Q widths)
    {fin fin' : Fintype Q} (old : @Site.Programs D Q fin widths N) : @Site.Programs D Q fin' widths N :=
  fun v => (old v).castWidth (incoming_instances N v)

/-- Transport the entire program family along the stored equality of its layout. -/
def samePrivatePrograms {N M : Network D P bits} (h : N = M) (old : Site.Programs N) : Site.Programs M :=
  h ▸ old

/-- The private birth at the stored original host is unchanged by this layout equality. -/
theorem samePrivatePrograms_birth {N M : Network D P bits} (h : N = M) (old : Site.Programs N) (v : N.Site) :
    (samePrivatePrograms h old ((Retains.ofEq h).site v)).birth = (old v).birth := by
  subst M
  rfl

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Real initial subdivision of one child, including the true old/new cable and port rows. -/
noncomputable def installedPrivatePrograms (i : Fin (fan S)) : Site.Programs (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  exact samePrivatePrograms saved (Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior))

/-- The subdivision of the actual child still exposes the same original birth at its retained endpoint. -/
theorem installedPrivatePrograms_birth (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.installedPrivatePrograms rows c old i
      ((enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site v)).birth =
      (old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let atOld := (Retains.ofEq orig).site v
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  exact (samePrivatePrograms_birth saved installed (.inl atOld)).trans
    ((Subdivision.subdivide_birth a.pack.layout (a.routes.routes S.radius) atOld raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)).trans
      (samePrivatePrograms_birth orig (old i) v))

/-- Executable private banks at the actual saved outer state produced by this histogram. -/
noncomputable def privatePrograms (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat) :
    Site.Programs ((E.term c q).val.pack.layout) :=
  changePrivateInstance _ (E.F.flatPrivatePrograms E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q)

/-- The child bank's birth is preserved at its actual final host after this entire epoch. -/
theorem privatePrograms_birth (number : e.Entry → ℕ) (q : E.F.Hist (E.run c).flat)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (E.privatePrograms rows c old number q ((enrichedEpochHosts (E.run c) E.saveNames q).site ⟨i,v⟩)).birth =
      (old i v).birth :=
  (E.F.flatPrivatePrograms_birth E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old)
    q i _).trans (E.installedPrivatePrograms_birth rows c old i v)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- The complete physical program family emitted by one active outer step. -/
noncomputable def stepPrivatePrograms {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) :
    ∀ q : (M.epoch n c).Index, Site.Programs ((M.epoch n c).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact (M n hn).privatePrograms (rows n hn) c old number

/-- Every original child birth is retained on the host traced by this true outer step. -/
theorem stepPrivatePrograms_birth {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (i : Fin (fan S)) (v : (c i).val.pack.layout.Site) :
    (M.stepPrivatePrograms rows number hn c old q ((enrichedStepHosts M hn c q).site ⟨i,v⟩)).birth =
      (old i v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (g : hosts y)
      (h : ∀ j : y.Index, (f j ((g j).site ⟨i,v⟩)).birth = (old i v).birth) :
      ∀ j : z.Index, ((Eq.mpr (congrArg family he) f) j (((Eq.mpr (congrArg hosts he) g) j).site ⟨i,v⟩)).birth =
        (old i v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    (fun j => (M n hn).privatePrograms_birth (rows n hn) c old number j i v) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Full recursive private bank of the actual attained outer history. -/
noncomputable def historyPrivatePrograms :
    (n : ℕ) → n ≤ T → (q : (packHistory bottom M.epoch n).Index) →
    Site.Programs ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => base
  | n+1, hn, q =>
    M.stepPrivatePrograms rows number (Nat.lt_of_succ_le hn)
      (fun j => (packHistory bottom M.epoch n).term (q.1 j))
      (fun j => historyPrivatePrograms n (Nat.le_of_succ_le hn) (q.1 j)) q.2

/-- At the actual host of every nested original site the complete outer history
preserves the intrinsic birth program of that site's original bottom copy. -/
theorem historyPrivatePrograms_birth (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout.Site) :
    (M.historyPrivatePrograms rows number bottom base n hn q ((enrichedNestedHosts M bottom n hn q).site v)).birth =
      (base (originalNames (fun _ : Unit => bottom.val.pack) n (fun _ => ()) v).2).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    let atChild := (enrichedNestedHosts M bottom n hl.le (q.1 v.1)).site v.2
    exact (M.stepPrivatePrograms_birth rows number hl c old q.2 v.1 atChild).trans (ih hl.le (q.1 v.1) v.2)

variable (q : (packHistory bottom M.epoch T).Index)

/-- Executable site programs of the genuine flattened terminal network of the chosen outer history. -/
noncomputable def terminalPrivatePrograms :
    Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout := fun v =>
  (M.historyPrivatePrograms rows number bottom base T le_rfl q v).castWidth
    ((incoming_instances _ _).trans (Flat.incoming_eq T ((packHistory bottom M.epoch T).term q).val.pack v).symm)

/-- The retained bank at the row-major original leaf address has exactly its original
birth tape and observation fiber, through every intervening subdivision and histogram. -/
theorem terminalPrivatePrograms_birth (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :
    (M.terminalPrivatePrograms rows number bottom base q ((enrichedOuterHosts M bottom q).site ⟨i,v⟩)).birth =
      (base v).birth := by
  let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let u := orig.symm ⟨i,v⟩
  have hb := M.historyPrivatePrograms_birth rows number bottom base T le_rfl q u
  exact hb.trans (congrArg (fun x : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    (base x.2).birth) (orig.apply_symm_apply ⟨i,v⟩))

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBirthCases
section
/-! # The original or fixed-template source of every private birth box

Every saved output host is either a retained input host or was created by a
real subdivision or paid sewing step. A fresh relay, origin or terminal has
no factor box. A fresh paid host has precisely the singleton one-copy factor
of its designated site in the fixed paid identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

variable {D m : ℕ} {K : Type} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The complete list of boxes permitted at a newly born host of a physical step. -/
def FreshBoxes (s : Site) : Prop :=
  s.boxes = [] ∨ ∃ a : Fin e.count, ∃ v : (e.net a).Site, s.boxes = [[PaidBox.tableFactor e number a v]]

/-- The intrinsic program at a new host reads only its own finite bank.
Its factor list records whether the host contributes a paid table. -/
def FreshBirth (s : Site) : Prop := s.Local ∧ FreshBoxes e number s

variable {k d d' : ℕ} [NeZero D] {P I B : Type} [Fintype P] [Fintype I] [Fintype B]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seed : ((I → Deck (d'+1)) × B) → ℕ)

namespace Stage

/-- Classify every output site of one selected normalized crossing, before the second
cable sort. The returned old host is the real child at the indicated parallel address. -/
theorem privateBirthCases (v : (s.result e q).pack.layout.Site) :
    (∃ u, (normalizedStage e s q).site u = v) ∨
      FreshBirth e number (s.privatePrograms e q old siteID edgeID portID seed number v).birth := by
  rcases v with u | ⟨b,(_ | _ | ⟨a,v⟩)⟩
  · exact .inl ⟨u,rfl⟩
  · exact .inr ⟨InheritedProfile.origin_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID,.inl rfl⟩
  · exact .inr ⟨InheritedProfile.terminal_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID seed _,.inl rfl⟩
  · exact .inr ⟨PaidSite.physical_local e s.input s.label s.perm s.orient (0,false) q b a v edgeID portID number,
      .inr ⟨a,v,rfl⟩⟩

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The second dense cable save transports the same classification to the state's
actual stable host. Its fresh boxes are still those of the selected public step. -/
theorem savePrivateBirthCases (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (v : (view (i.val+1) (F.advance i c q)).pack.layout.Site) :
    (∃ u, (F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site u) = v) ∨
      FreshBirth e number (F.savePrivatePrograms store rows number i c q old v).birth := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
  obtain ⟨w,rfl⟩ := (F.siteStorage store i c q).site.surjective v
  rcases st.privateBirthCases e number q old _ _ _ _ w with ⟨u,he⟩ | h
  · exact .inl ⟨u,congrArg (F.siteStorage store i c q).site he⟩
  · exact .inr ((congrArg (FreshBirth e number)
      (carryPrivatePrograms_birth _ _ _ _ next w)).mpr h)

/-- Every actual normalized histogram site outside its retained original-host map
has an empty or fixed paid box table. -/
theorem replayPrivateBirthCases (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index) (v : (view n (RowTrace.state F.system n hn a q)).pack.layout.Site) :
    (∃ u, (normalizedAncestry F (F.siteStorage store) n hn a q).site u = v) ∨
      FreshBirth e number (F.replayPrivatePrograms store rows number n hn a initial q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    rcases F.savePrivateBirthCases store rows number i c q.2 old v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (a j) (src j) (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨j,w⟩)).mpr h)
    · exact .inr h

/-- For a whole inner epoch with row-major flat original leaf addresses. -/
theorem flatPrivateBirthCases (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (v : (flattenPack rounds (F.terminal flat q).pack).layout.Site) :
    (∃ u, (normalizedHosts F (namesStorage F store) flat q).site u = v) ∨
      FreshBirth e number (F.flatPrivatePrograms store rows number flat initial q v).birth := by
  let leaf := fun z => (view 0 z).pack
  let src := nestedPrivatePrograms leaf rounds flat initial
  rcases F.replayPrivateBirthCases store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q v with ⟨u,rfl⟩ | h
  · refine .inl ⟨originalNames leaf rounds flat u,?_⟩
    exact congrArg (normalizedAncestry F (F.siteStorage store) rounds le_rfl (leavesEquiv k _ rounds flat) q).site
      ((originalNames leaf rounds flat).symm_apply_apply u)
  · exact .inr h

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterBirthCases
section
/-! # Complete birth-box classification at every host of the actual outer machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

universe u

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
private theorem sameHost_surj {N M : Network D P bits} (eq : N = M) : Function.Surjective (Retains.ofEq eq).site := by
  subst M
  exact fun x => ⟨x,rfl⟩

variable {m start T : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ)

/-- Each newly inserted subdivision vertex has no box. Every other vertex is the retained
endpoint of one of the actual child's original hosts. -/
theorem installedPrivateBirthCases (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    (∃ u, (enrichedInstalledHosts (E.run c).flat (E.run c).initialSites (E.run c).originalPack i).site u = v) ∨
      FreshBirth e number (E.installedPrivatePrograms rows c old i v).birth := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let installed := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) (changePrivateInstance _ prior)
  obtain ⟨u,rfl⟩ := sameHost_surj saved v
  rcases u with u | relay
  · obtain ⟨w,rfl⟩ := sameHost_surj orig u
    exact .inl ⟨w,rfl⟩
  · apply Or.inr
    exact (congrArg (FreshBirth e number) (samePrivatePrograms_birth saved installed (.inr relay))).mpr
      ⟨Subdivision.relay_local a.pack.layout (a.routes.routes S.radius) new.edge (rows.ports 0) relay,.inl rfl⟩

/-- A complete selected inner epoch retains actual input hosts or starts a new
empty or paid template, including those arising from its initial subdivision. -/
theorem privateBirthCases (q : E.F.Hist (E.run c).flat) (v : ((E.term c q).val.pack).layout.Site) :
    (∃ u, (enrichedEpochHosts (E.run c) E.saveNames q).site u = v) ∨
      FreshBirth e number (E.privatePrograms rows c old number q v).birth := by
  rcases E.F.flatPrivateBirthCases E.saveNames rows number (E.run c).flat (E.installedPrivatePrograms rows c old) q v with
    ⟨⟨i,w⟩,rfl⟩ | h
  · rcases E.installedPrivateBirthCases rows c old number i w with ⟨u,rfl⟩ | h
    · exact .inl ⟨⟨i,u⟩,rfl⟩
    · exact .inr ((congrArg (FreshBirth e number) (E.F.flatPrivatePrograms_birth E.saveNames rows number
        (E.run c).flat (E.installedPrivatePrograms rows c old) q i w)).mpr h)
  · exact .inr h

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

/-- Classify the true outer profile index before recurring down its child addresses. -/
theorem stepPrivateBirthCases {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout) (q : (M.epoch n c).Index)
    (v : ((M.epoch n c).term q).val.pack.layout.Site) :
    (∃ u, (enrichedStepHosts M hn c q).site u = v) ∨
      FreshBirth e number (M.stepPrivatePrograms rows number hn c old q v).birth := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y) (g : hosts y)
      (h : ∀ j v, (∃ u, (g j).site u = v) ∨ FreshBirth e number (f j v).birth) :
      ∀ j : z.Index, ∀ v, (∃ u, ((Eq.mpr (congrArg hosts he) g) j).site u = v) ∨
        FreshBirth e number ((Eq.mpr (congrArg family he) f) j v).birth := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames)
    ((M n hn).privateBirthCases (rows n hn) c old number) q v

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Every host of an attained outer history has an original bottom address or a
genuine empty or paid-identity birth box. -/
theorem historyPrivateBirthCases (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index)
    (v : ((packHistory bottom M.epoch n).term q).val.pack.layout.Site) :
    (∃ u, (enrichedNestedHosts M bottom n hn q).site u = v) ∨
      FreshBirth e number (M.historyPrivatePrograms rows number bottom base n hn q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c := fun j : Fin (fan S) => H.term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    rcases M.stepPrivateBirthCases rows number hl c old q.2 v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (M.stepPrivatePrograms_birth rows number hl c old q.2 j w)).mpr h)
    · exact .inr h

/-- At any actual flattened host, either a unique row-major bottom source is retained
there, or its complete birth box list is empty or the singleton fixed paid template. -/
theorem terminalPrivateBirthInfo (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBirth e number (M.terminalPrivatePrograms rows number bottom base q v).birth := by
  rcases M.historyPrivateBirthCases rows number bottom base T le_rfl q v with ⟨u,rfl⟩ | h
  · let orig := originalNames (k := fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
    exact .inl ⟨orig u,congrArg (enrichedNestedHosts M bottom T le_rfl q).site (orig.symm_apply_apply u)⟩
  · exact .inr h

/-- Every terminal birth either retains a bottom site or has precisely the
factor list of a newly introduced relay or paid site. -/
theorem terminalPrivateBirthCases (q : (packHistory bottom M.epoch T).Index)
    (v : (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site) :
    (∃ u, (enrichedOuterHosts M bottom q).site u = v) ∨
      FreshBoxes e number (M.terminalPrivatePrograms rows number bottom base q v).birth :=
  (M.terminalPrivateBirthInfo rows number bottom base q v).imp_right And.right

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end
