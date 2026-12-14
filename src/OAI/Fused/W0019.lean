-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0324
import OAI.Fused.B0325
import OAI.Fused.W0008
import OAI.Fused.B0358
import OAI.Fused.B0107x0
import OAI.Fused.W0004
import OAI.Fused.B0374x1
import OAI.Fused.B0300x5
import OAI.Fused.B0348a
import OAI.Fused.W0011
import OAI.Fused.B0374x0
import OAI.Fused.B0364
import OAI.Fused.B0363x0
import OAI.Fused.B0340x0
import OAI.Fused.B0384ba

-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRouteWindow
section
/-! # The measured cost of the four real routing passes at a prepared signed branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset TeamContraction.ProcessorSlots
open private route_iff from OAI.Fused.B0294x7
open private prepare_iff from OAI.Fused.B0324
variable {w : ℕ}

/-- The native range scan pays the selected role's real per-bit rate, including the
smaller rate for outbound original data. This holds for every accepted word spelling. -/
theorem transmission_image_cost {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) (hf : (pub 0).val=l.frame)
    (loaded : l.frameFields before) (f : BroadcastFrame) (atFrame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : RouteRanges l pub m) (z : TableReturn pub mac s m) :
    let team := directoryFrame pub m 0
    traceCost z.val.1 ≤ setup.slots+(20+decision.depth)*l.count+
      (∑ i ∈ range l.count, (tableRange l m i).teamCost team)+1 := by
  intro team
  let a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have spans (i : ℕ) (hi : i < (directoryFrame pub m 13).val) : ScheduledRange f _ (rows i) :=
    ScheduledRange.of_table image al rowsFit initial f teams (count ▸ hi)
  have teamVal : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have table := image_directory image al pub hf loaded
    (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
  have safe := allTableArithmetic rows team a teamVal (directoryFrame pub m 13).val spans
    (fun i hi => teams.symm ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i (count ▸ hi)))
  obtain ⟨bits,permit,_,stream⟩ := table_sound rows pub mac m s table safe z.property
  have cost := (table_return_effects rows pub mac m s bits (table bits) permit z stream).2.1
  simpa only [count] using cost

/-- Charge the exact startup, pin and all four routing stages to the paper's physical core
budget. The post-schedule row fields are read from the actual returned scheduler memory. -/
theorem coreTicks_covers_route (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val=l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (used pinTicks count : ℕ) (startup : used ≤ jointBudget count w+f.readTicks+2)
    (pins : pinTicks ≤ pinSetup.slots+17*(f.processors*f.literal)+1) :
    ∃ mt : Memory w, l.Image row (readings m) (readings mt) ∧
      ∀ z : Returns route pub mac s m, used+pinTicks+traceCost z.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0) := by
  obtain ⟨es,t,mt,pre,ct,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  change l.Image row (readings m) (readings mt) at image
  have test := route_checks pub mac t mt image al ordered rowsFit hf loaded f im fit teams capacity
  refine ⟨mt,image,?_⟩
  rintro ⟨⟨fs,q,mq⟩,go⟩
  obtain ⟨x,mx,as,bs,rfl,begin,transmit⟩ := Runs.seq_iff.mp (route_iff.mp go)
  obtain ⟨y,my,cs,ds,rfl,schedule,checks⟩ := Runs.seq_iff.mp begin
  obtain ⟨rfl,rfl,rfl⟩ := schedule.unique_of_deterministic (by decide) pre
  obtain ⟨rfl,passed⟩ := test.sound checks
  obtain ⟨hs,_,valid,cost⟩ := test.complete passed
  obtain ⟨rfl,_,_⟩ := checks.unique_of_deterministic (by decide) valid
  have scan := transmission_image_cost pub mac x _ image al ordered rowsFit initial hf loaded f
    (image.broadcast_of_ordered ordered hf im) fit teams capacity (ranges _ image) ⟨(bs,q,mq),transmit⟩
  change used+pinTicks+traceCost ((cs++ds)++bs) ≤ _
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at ct cost scan ⊢
  unfold coreTicks routingCheckTicks
  omega

/-- Charge the same routing kernel when the physical history interpreter already supplies
a combined startup, pin and pre-route charge. The arithmetic cancels both fixed prefix
allowances, which prevents charging the literal input scan twice. -/
theorem coreTicks_covers_profile_route (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val=l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (count prefixCost beforeTicks : ℕ)
    (paid : prefixCost ≤ (jointBudget count w+f.readTicks+2)+(pinSetup.slots+17*(f.processors*f.literal)+1)+beforeTicks) :
    ∃ mt : Memory w, l.Image row (readings m) (readings mt) ∧
      ∀ z : Returns route pub mac s m, prefixCost+traceCost z.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0)+beforeTicks := by
  obtain ⟨mt,image,cost⟩ := coreTicks_covers_route l row pub mac s m al ordered rowsFit hf loaded initial
    f im fit teams capacity ranges (jointBudget count w+f.readTicks+2) (pinSetup.slots+17*(f.processors*f.literal)+1)
    count le_rfl le_rfl
  exact ⟨mt,image,fun z => by have hz := cost z; omega⟩

/-- Decompose the true public preparation trace into the deterministic public table work,
the four charged routing passes, and the true local input construction. -/
theorem preparation_charges {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (epochs groups args : Code) (z : Returns (prepareExpansion epochs groups args) pub mac s m) :
    ∃ p : Returns (beforeRoute epochs groups) pub mac s m,
      ∃ r : Returns route pub mac p.val.2.1 p.val.2.2,
        ∃ a : Returns args pub mac r.val.2.1 r.val.2.2,
          z.val.2 = a.val.2 ∧ traceCost z.val.1 = traceCost p.val.1+traceCost r.val.1+traceCost a.val.1 := by
  obtain ⟨u,mu,bs,other,ev,pre,tail⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups args).mp z.property)
  obtain ⟨v,mv,rs,gs,rfl,route,input⟩ := Runs.seq_iff.mp tail
  refine ⟨⟨(bs,u,mu),pre⟩,⟨(rs,v,mv),route⟩,⟨(gs,z.val.2),input⟩,rfl,?_⟩
  rw [ev]
  simp only [traceCost,VPVNP.RAMBuckets.cost_append,Nat.add_assoc]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePhysicalWindow
section
/-! # Phase charges on the actual signed evaluator after a positive common tag -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

/-- Construct the residual window when the authenticating profile already includes the
charged startup and pins. This permits one measured bound for the initial geometry,
published directory, group scheduler and actual routing passes together. -/
def SignedStageWindow.ofJoinedCharges (used limit core beforeTicks argumentsCalls tallyTicks readerTicks : ℕ)
    (fits : core+beforeTicks+argumentsCalls+tallyTicks+readerTicks ≤ limit)
    (routeFit : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
        used+traceCost (pins b).val.1+traceCost p.val.1+traceCost z.val.1 ≤ core+beforeTicks)
    (arguments : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
      ∀ a : Returns args pub mac z.val.2.1 z.val.2.2,
        traceCost a.val.1+privateDirectoryTicks pub a.val.2.2 ≤ argumentsCalls)
    (tally : ∀ b (p : SignedPreps id pub routines gen n s m pins b)
      (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac c.val.2.1 c.val.2.2),
        traceCost z.val.1 ≤ tallyTicks)
    (reader : ∀ b (x : SignedExpansions id pub routines gen n s m pins b)
      (z : Returns leadEntry pub mac x.val.2.1 x.val.2.2), traceCost z.val.1 ≤ readerTicks) :
    SignedStageWindow id pub routines gen n s m pins used limit where
  tallyTicks := tallyTicks
  readerTicks := readerTicks
  tally := tally
  reader := reader
  fitted := by
    intro b p
    obtain ⟨pre,z,a,output,measured⟩ := preparation_charges epochPlacement groups args p
    rw [output,measured]
    have hz := routeFit b pre z
    have ha := arguments b pre z a
    omega

/-- Construct the actual residual window from measured before-route, core, argument/call,
tally and reader allowances. Each dependent state is the output of the preceding native
code. A prepared prefix still contributes to the finite prefix domain when a later test fails. -/
def SignedStageWindow.ofCharges (used limit core beforeTicks argumentsCalls tallyTicks readerTicks : ℕ)
    (fits : core+beforeTicks+argumentsCalls+tallyTicks+readerTicks ≤ limit)
    (before : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
        traceCost p.val.1 ≤ beforeTicks)
    (coreFit : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
        used+traceCost (pins b).val.1+traceCost z.val.1 ≤ core)
    (arguments : ∀ b : Fin k → Bool,
      ∀ p : Returns (beforeRoute epochPlacement groups) pub mac (pins b).val.2.1 (pins b).val.2.2,
      ∀ z : Returns route pub mac p.val.2.1 p.val.2.2,
      ∀ a : Returns args pub mac z.val.2.1 z.val.2.2,
        traceCost a.val.1+privateDirectoryTicks pub a.val.2.2 ≤ argumentsCalls)
    (tally : ∀ b (p : SignedPreps id pub routines gen n s m pins b)
      (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac c.val.2.1 c.val.2.2),
        traceCost z.val.1 ≤ tallyTicks)
    (reader : ∀ b (x : SignedExpansions id pub routines gen n s m pins b)
      (z : Returns leadEntry pub mac x.val.2.1 x.val.2.2), traceCost z.val.1 ≤ readerTicks) :
    SignedStageWindow id pub routines gen n s m pins used limit :=
  SignedStageWindow.ofJoinedCharges id pub routines gen n s m pins used limit core beforeTicks argumentsCalls tallyTicks readerTicks
    fits (fun b p z => by have hp := before b p; have hz := coreFit b p z; omega) arguments tally reader

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReaderClock
section
/-! # The true lead-reader clock on the selected Fourier chart -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
open scoped Classical BigOperators
variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
variable [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E] {teams r multBits tally W pin : ℕ}
local notation "h" => pairedTableParameters (k+1) s
local notation "query" => Board.Physical h pin tally (G.Entry ⊕ ι)
local notation "guess" reader => Guess (Fin h) (ChosenReader.gridRank reader) (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)

/-- Actual gate, word, query and binary-guess counts bound both native staging and the subsequent
matrix reader. The charged team-number guard costs six more ordinary instructions. -/
theorem ChosenReader.stagedTicks_le (reader : ChosenReader chart teams r multBits tally W pin) :
    prepareTicks (Fintype.card query) reader.gates W + ticks reader.gates (Fintype.card (guess reader)) ≤ reader.charge := by
  let x : ReaderSizes := ⟨h,adviceGateBudget (2*(k+1)) k s,Fintype.card (G.Entry ⊕ ι),multBits,pin,tally,
    Module.finrank (ZMod R.p) chart.E,reader.gridRank,W,R.p,R.p^reader.power,chart.pinRadius teams r,
    (R.p^reader.power-1)*chart.degreeSum,reader.gridCard⟩
  have hp : Fintype.card query = x.publicBits := by simp [Board.Physical,ReaderSizes.publicBits,x]
  have hg : Fintype.card (guess reader) = x.guessBits := by
    simp [ReaderSizes.guessBits,ResidueEntryBudget.guessWidth,x]
  let B := x.publicBits + x.guessBits + reader.gates + W
  have ht := staged_ticks_le (B := B) (u := Fintype.card query) (v := Fintype.card (guess reader))
    (k := reader.gates) (w := W) (by dsimp [B]; omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) (by dsimp [B]; omega)
  change _ ≤ x.stagedCharge reader.gates
  apply ht.trans
  dsimp only [ReaderSizes.stagedCharge,B]
  change _ ≤ _ + 128*(x.publicBits+x.guessBits+reader.gates+W+1)^2
  omega

/-- All returning true lead-reader traces fit this chart's advertised reader charge. For a
nonlead team only the guard runs. On the lead team the circuit and every query word are read
from the delivered packet, pin and serialized exponent addresses. -/
theorem ChosenReader.leadTicks_le (reader : ChosenReader chart teams r multBits tally W pin)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (base start dense row col totals : ℕ) (extension : Fin 81 → Word W)
    (fit : mem (pub 0).val = 0 →
      DiagonalResidueRAM.Layout base start dense (sourceAddress row col totals ∘ (Fintype.equivFin query).symm)
        (Fintype.card (guess reader)) reader.gates W ∧
      (pub 0).val+30 < 2^W ∧ packFrame pub mem dense start (6+3*reader.gates+Fintype.card query) ∧
      DiagonalTallyBits.WordsAt mem dense ((reader.nativePacket base start row col totals extension).entry.map wordBits) ∧
      ∃ x : Fin (Fintype.card query) → Bool, ∀ i,
        mem (sourceAddress row col totals ((Fintype.equivFin query).symm i)) = wordBit W (x i))
    (z : Returns leadEntry pub mac bank mem) : traceCost z.val.1 ≤ 7+reader.charge := by
  by_cases team : mem (pub 0).val = 0
  · obtain ⟨layout,room,frame,payload,x,values⟩ := fit team
    let circuit := typedCircuit query (guess reader) reader.circuit
    obtain ⟨_,_,_,cost,_⟩ := lead_zero_ticks pub mac bank mem base start dense
      (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) circuit x layout room frame payload values team z.property
    rw [cost]
    have ht := reader.stagedTicks_le
    omega
  · have ht := (lead_other_ticks team z.property).1
    omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowStages
section
/-! # Original site numbers in the actual old-row and seed-row rectangles

The stable serializer numbers children in disjoint rectangles, appends the
paid seed template, and retains the same site rows on a dense cable save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing CellEntries PublicParallel StaticRows
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Numeric site rows follow the physical renumbering on save. -/
def carry {N M : Network D P bits} (s : Storage N M) {n : ℕ} (row : N.Site ↪ Fin n) :
    M.Site ↪ Fin n := s.site.symm.toEmbedding.trans row

/-- The saved address of any external port is its actual prior site row. -/
theorem carry_attach {N M : Network D P bits} (s : Storage N M) {n : ℕ} (row : N.Site ↪ Fin n) (p : P) :
    carry s row (M.attach p) = row (N.attach p) := by
  change row (s.site.symm (M.attach p)) = _
  rw [s.attach,s.site.symm_apply_apply]

variable {m k b : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m)

/-- Public site-row capacities at every inner step of one physical epoch. -/
noncomputable def capacities (k base : ℕ) (seeds : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | n+1 => siteCapacity e (k*capacities k base seeds n) (seeds n)

variable {I : Type} [Fintype I] {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (base : ℕ) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin b, ((I → Deck (depth (i.val+1)+1)) × B i) ↪ Fin (seeds i.val))

/-- Replay the actual ordinary combining step's site directory at every
physical histogram, starting from its true child row embeddings. -/
noncomputable def placed (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) :
    Step F.system (fun n a => (view n a).pack.layout) (capacities e k base seeds)
      (fun n j => j.val * capacities e k base seeds n) where
  emit n hn c ids q :=
    carry (save ⟨n,hn⟩ c q) (siteRows e (parallelPacks fun j => (view n (c j)).pack)
      (parallelName ids) (seed ⟨n,hn⟩))
  atPort n hn c ids q j p := by
    refine (congrArg Fin.val (carry_attach (save ⟨n,hn⟩ c q) _ (j,p))).trans ?_
    change (ids j ((view n (c j)).pack.layout.attach p)).val + capacities e k base seeds n*j.val =
      j.val*capacities e k base seeds n + (ids j ((view n (c j)).pack.layout.attach p)).val
    ac_rfl

/-- Replay the public stable row operations of a normalized stage, using
the true dense input before appending the fixed seed site rectangle. -/
noncomputable def normalized (F : PackedHistoryCircuit.Normalized.Program (B := B) e view)
    (save : DenseReplay.Saved F) :
    Step F.system (fun n a => (view n a).pack.layout) (capacities e k base seeds)
      (fun n j => j.val * capacities e k base seeds n) where
  emit n hn c ids q :=
    carry (save ⟨n,hn⟩ c q) (siteRows e (F.stage ⟨n,hn⟩ c).input
      (parallelName ids) (seed ⟨n,hn⟩))
  atPort n hn c ids q j p := by
    refine (congrArg Fin.val (carry_attach (save ⟨n,hn⟩ c q) _ (j,p))).trans ?_
    change (ids j ((view n (c j)).pack.layout.attach p)).val + capacities e k base seeds n*j.val =
      j.val*capacities e k base seeds n + (ids j ((view n (c j)).pack.layout.attach p)).val
    ac_rfl

section Directory

open PackedHistoryCircuit.Normalized

variable {d d' s ne : ℕ} {Bin : Type} [Fintype Bin] {child : Fin k → PlacedPack D P bits K (Epoch.Cube D) d}
    (stage : Stage m Bin d' child) (ids : ∀ j, (child j).pack.layout.Site ↪ Fin s)
    (seedID : ((Epoch.Cube D → Deck (d'+1)) × Bin) ↪ Fin ne)
    (dummy : Fin (edgeCapacity e stage.rowCount ne) → SiteShape e stage.input ((Epoch.Cube D → Deck (d'+1)) × Bin))

/-- These are definitionally the site IDs produced by the public sparse
directory and preserved by its next dense save. -/
theorem directory_rows (q : stage.Index e) :
    (stage.directory e (parallelName ids) seedID dummy q).dense.sites =
      siteRows e stage.input (parallelName ids) seedID := rfl

end Directory

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowExecution
section
/-! # Sparse row transport through a real site epoch

The initial equality subdivision, every selected shortening histogram and
the final flattening carry the exact rows of the padded public serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ} {s : Shape}

/-- Change only the recorded presentation of an identical layout. -/
def sameRows {N M : Network D P bits} (h : N = M) (old : Rows s N) : Rows s M := h ▸ old

/-- The row of every external attachment agrees across this identity. -/
theorem sameRows_attach {N M : Network D P bits} (h : N = M) (old : Rows s N) (p : P) :
    (sameRows h old).site (M.attach p) = old.site (N.attach p) := by subst M; rfl

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

/-- Install the actual sparse rows at the machine's starting states after
reserving the full equality-subdivision stripe for each original cable. -/
noncomputable def installedRows (i : Fin (k^rounds)) (old : Rows s (input i).layout) :
    Rows (s.subdivide ⌈L/h⌉₊) (run.flat i).val.pack.layout := by
  let a := run.initialSites i
  let original := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let subdivided := original.siteRoutes a.routes h
  exact sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) subdivided

/-- Even an original tile with many attached port bits keeps its same public
site number through the true equality subdivision. -/
theorem installedRows_attach (i : Fin (k^rounds)) (old : Rows s (input i).layout) (p : P) :
    ((installedRows run i old).site ((run.flat i).val.pack.layout.attach p)).val =
      (old.site ((input i).layout.attach p)).val := by
  let a := run.initialSites i
  let original := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let sub := original.siteRoutes a.routes h
  refine (congrArg Fin.val (sameRows_attach (congrArg (fun p => p.pack.layout) a.realizes.symm) sub p)).trans ?_
  exact congrArg Fin.val (sameRows_attach (congrArg Pack.layout (run.originalPack i).symm) old p)

section ProgramRows

variable {b : ℕ} {I : Type} [Fintype I] {State : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, State n → PlacedPack D (Port k P n) (width bits k n) E I (depth n)}
    (F : Adaptive.Program (B := B) e view)
    (stored : ∀ i c q, (view (i.val+1) (F.advance i c q)).pack.layout = ((F.step i c).result e q).pack.layout)
    (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin b, ((I → Deck (depth (i.val+1)+1)) × B i) ↪ Fin (seeds i.val))

/-- Generate both row arrays by the real parallel and sewn operations at
each attained histogram. These include the old-band, hook and bank edge IDs. -/
noncomputable def executedRows :
    (n : ℕ) → (hn : n ≤ b) → (flat : Fin (k^n) → State 0) →
    (∀ i, Rows base (view 0 (flat i)).pack.layout) →
    (q : (F.system.histories n hn (leavesEquiv k (State 0) n flat)).Index) →
    Rows (combineRows e k seeds base n) (view n (state F.system n hn (leavesEquiv k (State 0) n flat) q)).pack.layout
  | 0, _, _, bottom, _ => bottom 0
  | n+1, hn, flat, bottom, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let f := fun j : Fin k => fun x => flat (copyIndex k n (j,x))
    let c := fun j : Fin k => state F.system n hl.le (leavesEquiv k (State 0) n (f j)) (q.1 j)
    let old := Rows.parallel (p := fun j => (view n (c j)).pack)
      (fun j => executedRows n hl.le (f j) (fun x => bottom (copyIndex k n (j,x))) (q.1 j))
    let node := F.step i c
    let out := Rows.sew e _ node.bin node.perm node.positive q.2 (0,false) old (seed i)
    exact sameRows (stored i c q.2).symm out

omit [Fintype P] in
/-- The original port's row in these specific directories is a function only
of its fixed bottom row, the flat leaf ordinal and the public capacities. -/
theorem executedRows_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → State 0)
    (bottom : ∀ i, Rows base (view 0 (flat i)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k (State 0) n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    ((executedRows F stored base seeds seed n hn flat bottom q).site
      ((view n (state F.system n hn (leavesEquiv k (State 0) n flat) q)).pack.layout.attach p)).val =
      flatOffset (fun level j => j.val*(combineRows e k seeds base level).sites) n z.1 +
        ((bottom z.1).site ((view 0 (flat z.1)).pack.layout.attach z.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨j,p⟩
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let f := fun u : Fin k => fun x => flat (copyIndex k n (u,x))
    let c := fun u : Fin k => state F.system n hl.le (leavesEquiv k (State 0) n (f u)) (q.1 u)
    let child := fun u : Fin k => executedRows F stored base seeds seed n hl.le (f u)
      (fun x => bottom (copyIndex k n (u,x))) (q.1 u)
    let old := Rows.parallel (p := fun u => (view n (c u)).pack) child
    let node := F.step i c
    let out := Rows.sew e _ node.bin node.perm node.positive q.2 (0,false) old (seed i)
    refine (congrArg Fin.val (sameRows_attach (stored i c q.2).symm out (j,p))).trans ?_
    let rows := (combineRows e k seeds base n).sites
    change ((child j).site ((view n (c j)).pack.layout.attach p)).val + rows*j.val = _
    rw [portEquiv_succ,flatOffset_succ]
    have hc := ih hl.le (f j) (fun x => bottom (copyIndex k n (j,x))) (q.1 j) p
    change ((child j).site ((view n (c j)).pack.layout.attach p)).val = _ at hc
    rw [hc]
    ac_rfl

end ProgramRows
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedReportFrame
section
/-! # Installing and consuming the concrete report and lookup pointer fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

open VPVNP.BurstRAM RoutingISA DiagonalTallyCellReports

/-- The genuine owned-cell scanner layout for the two scratch partitions. -/
def reportLayout (pre : BeforeTasks) (post : AfterTasks) (frame control h H body zeroAddr : ℕ) : ReportLayout :=
  ⟨frame,control,pre.six,pre.bundleTable,h,post.bound.gadgets,post.bound.countWidth,H,body,zeroAddr,
    pre.tailWidths,pre.supplement,pre.bound.supplementStride,pre.counters⟩

/-- The initial scan always writes to the first free words of the three reserved report banks. -/
def AfterTasks.reportCursor (a : AfterTasks) : ReportCursor := ⟨a.packed,a.descriptors,a.refs,0⟩

/-- The report program reads exactly the concrete control values installed from length-only
parameters and the genuine owned count emitted by the independent header scan. -/
theorem report_seed (pre : BeforeTasks) (post : AfterTasks) (frame control h H body zeroAddr owned : ℕ)
    (m previous : ℕ → ℕ)
    (p92 : m (frame+92)=control) (p90 : m (frame+90)=owned) (p95 : m (frame+95)=h)
    (p81 : m (frame+81)=zeroAddr) (p44 : m (frame+44)=post.frameFields previous 44)
    (ctl : ∀ i < 28, m (control+i)=post.controls H body (pre.controls previous) i) :
    (reportLayout pre post frame control h H body zeroAddr).seed post.reportCursor owned m :=
  ⟨p92,p90,p95,p81,p44,ctl 17 (by decide),ctl 19 (by decide),ctl 22 (by decide),
    ctl 23 (by decide),ctl 24 (by decide),ctl 25 (by decide),ctl 26 (by decide),ctl 27 (by decide)⟩

/-- Reconstruct the concrete lookup frame from the initialized dynamic pointers and the
earlier producer's true owned count and triples base. The static finite tables and literal
words have the same addresses across all processor inputs. -/
theorem AfterTasks.packet_resident (a : AfterTasks) (pub : Arg → ℕ) (m previous : ℕ → ℕ)
    (count triples recipes zeroAddr oneAddr vertices : ℕ)
    (p46 : m (pub 0+46)=count) (p78 : m (pub 0+78)=triples) (p79 : m (pub 0+79)=recipes)
    (p80 : m (pub 0+80)=a.frameFields previous 80) (p45 : m (pub 0+45)=a.frameFields previous 45)
    (p81 : m (pub 0+81)=zeroAddr) (p82 : m (pub 0+82)=oneAddr)
    (p83 : m (pub 0+83)=a.bound.cubeWidth) (p84 : m (pub 0+84)=vertices) :
    (a.packetFrame count triples recipes zeroAddr oneAddr vertices).resident pub m :=
  ⟨p46,p78,p79,p80,p45,p81,p82,p83,p84⟩

/-- The right-aligned subtotal start installed in frame 34 is the exact endpoint needed by the
count-dependent native aligner, including counts strictly below the length ceiling. -/
theorem AfterTasks.aligned_seed {w : ℕ} (a : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width count : ℕ) (hc : count ≤ a.bound.operands)
    (p33 : (m ((pub 0).val+33)).val=dim) (p34 : (m ((pub 0).val+34)).val=a.localBase)
    (p35 : (m ((pub 0).val+35)).val=count) (p36 : (m ((pub 0).val+36)).val=raw)
    (p38 : (m ((pub 0).val+38)).val=teams) (p39 : (m ((pub 0).val+39)).val=team)
    (p40 : (m ((pub 0).val+40)).val=width) (p44 : (m ((pub 0).val+44)).val=a.descriptors)
    (p101 : (m ((pub 0).val+101)).val=w) :
    (a.arenaFor count raw dim teams team width).alignedSeed pub m a.descriptors := by
  have bound : 2*count ≤ a.localBase := by unfold localBase; omega
  refine ⟨p33,?_,p35,p36,p38,p39,p40,p44,p101⟩
  change (m ((pub 0).val+34)).val=a.localBase-2*count+2*count
  rwa [Nat.sub_add_cancel bound]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportOwnedAllocation
section
/-! # Realizing the report reservation bounds from the stable global bundle directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA Packing.BundleDirectory

variable {l : ReportLayout} {N C : ℕ} {Team : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t})
    (source : Fin N → ReportBundle)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)

include cells grouped in
/-- The total number of visited bundles is the cardinality of the team's genuine
source rows. Each global source ordinal contributes at most one row. -/
theorem ownedBundleCount_le : (cs.map fun c => c.bundles.length).sum ≤ N := by
  let e := ownedBundleEquiv cs owner team t cells source grouped
  have cap := Fintype.card_le_of_injective (fun u : OwnedBundle cs => (e u).val)
    (Subtype.val_injective.comp e.injective)
  rw [← Fin.sum_univ_fun_getElem]
  simpa only [OwnedBundle,Fintype.card_sigma,Fintype.card_fin,Fin.getElem_fin] using cap

include cells grouped in
/-- Physical weighted-copy count across the owned rows is at most the total over
genuine global sources. This allows unequal clone multiplicities. -/
theorem teamWeighted_le_sources : teamWeighted cs ≤ ∑ r, (source r).useCount := by
  classical
  let e := ownedBundleEquiv cs owner team t cells source grouped
  have read (u : OwnedBundle cs) :
      cs[u.1].bundles[u.2].useCount=(source (e u).val).useCount :=
    congrArg ReportBundle.useCount (ownedBundleEquiv_read cs owner team t cells source grouped u)
  have eq : teamWeighted cs = ∑ u : OwnedBundle cs, (source (e u).val).useCount := by
    simp_rw [← read]
    rw [show (∑ u : OwnedBundle cs, cs[u.1].bundles[u.2].useCount) =
      ∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount from Fintype.sum_sigma _]
    simp_rw [show ∀ i : Fin cs.length, (∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) =
      weightedCopies cs[i].bundles from fun i => Fin.sum_univ_fun_getElem ..]
    exact (Fin.sum_univ_fun_getElem cs (fun c => weightedCopies c.bundles)).symm
  rw [eq,e.sum_comp (fun u => (source u.val).useCount)]
  let selected := Finset.univ.filter (fun r => team (owner r)=t)
  calc
    _ = ∑ r ∈ selected, (source r).useCount := (Finset.sum_subtype selected
      (p := fun r => team (owner r)=t) (by simp [selected]) (fun r => (source r).useCount)).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- For the real source slots and a common clone multiplicity the global bound
is exactly the number of copies times the size of the one-copy marked-slot set. -/
theorem source_uses_eq_copies {Slots : Type*} [Fintype Slots] (row : Slots → Fin N) (copies : ℕ)
    (clone : ∀ r, (source r).header.copies=copies)
    (marks : ∀ r, Fin (source r).positions.length ≃ {v : Slots // row v=r}) :
    (∑ r, (source r).useCount)=copies*Fintype.card Slots := by
  classical
  have pos (r : Fin N) : (source r).positions.length=Fintype.card {v : Slots // row v=r} := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (marks r)
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv row)
  rw [Fintype.card_sigma] at total
  simp_rw [ReportBundle.useCount,clone,pos]
  rw [← Finset.sum_mul,total,Nat.mul_comm]

/-- A length-only stride can reserve one six-word zero row and nine words per
marked position for each original bundle of the individual global cell. -/
theorem supplementWords_le (bs : List ReportBundle) (W : ℕ) (marks : ∀ b∈bs,b.positions.length ≤ W) :
    supplementWords bs ≤ bs.length*(9*W+6) := by
  induction bs with
  | nil => simp [supplementWords]
  | cons b bs ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp marks
    have rest := ih tail
    unfold supplementWords at rest ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul bs.length]
    omega

/-- Instantiate every report output reservation from the native owned-cell
numbering, stable original bundle rows and their true global volume bounds. -/
theorem ReportAllocation.of_sourceRows_le (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (frame control h H body zeroAddr : ℕ) (cs : List (ReportCell (reportLayout pre post frame control h H body zeroAddr)))
    {N C : ℕ} (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t}) (source : Fin N → ReportBundle)
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)
    (physical : C ≤ banks.cells) (bankCells : banks.cells ≤ pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride)
    (supp : ∀ v : Fin C, supplementWords ((sourceRows owner v.val).map source) ≤ pre.bound.supplementStride)
    (bundles : N ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    ReportAllocation pre post banks (reportLayout pre post frame control h H body zeroAddr) cs post.reportCursor := by
  obtain ⟨ix,num⟩ := ownedIndex_of_equiv team t cells numbers
  let cast : Fin C ↪ Fin banks.cells := ⟨Fin.castLE physical,Fin.castLE_injective physical⟩
  refine ⟨bankCells,postCells,frameBefore,bankBefore,preBefore,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨ix.trans cast,num⟩,receive,?_,
    (ownedBundleCount_le cs owner team t cells source grouped).trans bundles,?_,
    (teamWeighted_le_sources cs owner team t cells source grouped).trans copies⟩
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (grouped ⟨i,hi⟩) ▸ supp (cells ⟨i,hi⟩).val
  · intro c hc b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    change b∈cs[(⟨i,hi⟩ : Fin cs.length)].bundles at hb
    rw [grouped,List.mem_map] at hb
    obtain ⟨r,_,rfl⟩ := hb
    exact marks r

/-- Specialization where the physical and padded cell counts coincide. -/
theorem ReportAllocation.of_sourceRows (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (frame control h H body zeroAddr : ℕ) (cs : List (ReportCell (reportLayout pre post frame control h H body zeroAddr)))
    {N C : ℕ} (cellLimit : C ≤ pre.bound.cells) (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c=t}) (source : Fin N → ReportBundle)
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(sourceRows owner (cells i).val.val).map source)
    (bankCells : banks.cells=pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride)
    (supp : ∀ v : Fin C, supplementWords ((sourceRows owner v.val).map source) ≤ pre.bound.supplementStride)
    (bundles : N ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    ReportAllocation pre post banks (reportLayout pre post frame control h H body zeroAddr) cs post.reportCursor :=
  ReportAllocation.of_sourceRows_le pre post banks frame control h H body zeroAddr cs owner team t cells source
    numbers grouped (bankCells ▸ cellLimit) bankCells.le postCells frameBefore bankBefore preBefore
    receive supp bundles marks copies

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportDirectoryAllocation
section
/-! # Allocating the true compact owner rows of the native report directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open DiagonalTallyAllocation RoutingISA TypedTaskBuilder Packing.BundleDirectory

/-- The address column produced by the receiving-bank installer is indexed by the
same global cell number used by the compact owner scan. -/
theorem writtenBankAddresses (banks : CellBanks.Layout) (rows : CellControlRows.Layout) (raw : ℕ → ℕ)
    (C : ℕ) (base : rows.banks=banks.dest) (cells : C ≤ banks.cells) (c : Fin C) :
    banks.written raw banks.cells (rows.banks+2*c.val+1)=banks.bank c.val := by
  rw [base]
  exact (banks.written_at raw (c.isLt.trans_le cells)).2

/-- The actual six-word owner directory, including its original supplied-width
column and stable bottom rows, meets all persistent report allocation bounds. -/
theorem allocation_le (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (frame control h H body zeroAddr : ℕ)
    (bind : Bindings pre d rows (reportLayout pre post frame control h H body zeroAddr))
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin post.bound.gadgets → Fin post.bound.countWidth → Bool)
    (physical : d.cells ≤ banks.cells) (bankCells : banks.cells ≤ pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start) (bankTable : rows.banks+2*d.cells ≤ pre.start)
    (offsetTable : rows.offsets+2*rows.cables+d.cells ≤ pre.start)
    (bankWords : ∀ c : Fin d.cells, raw (rows.banks+2*c.val+1)=banks.bank c.val)
    (receiveRoom : ∀ c : Fin d.cells, raw (rows.offsets+2*rows.cables+c.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner c.val).map source)) ≤ banks.stride)
    (supp : ∀ c : Fin d.cells, supplementWords ((sourceRows owner c.val).map source) ≤ pre.bound.supplementStride)
    (bundleLimit : d.bundles ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    let l := reportLayout pre post frame control h H body zeroAddr
    let mem := grouped d owner source raw
    ReportAllocation pre post banks l (directoryCells d rows l owner source mem counts) post.reportCursor := by
  intro l mem
  let cs := directoryCells d rows l owner source mem counts
  let team (i : Fin d.cells) := rows.owner mem i.val
  have len : cs.length=rows.before mem rows.cells := List.length_ofFn
  let e := (finCongr len).trans ((ownedOrder rows.toLayout mem).symm.trans
    (Equiv.subtypeEquiv (p := fun c : Fin rows.cells => rows.owner mem c.val=rows.team)
      (q := fun c : Fin d.cells => team c=rows.team) (finCongr bind.cells) (fun _ => Iff.rfl)))
  have cell (i : Fin cs.length) :
      cs[i]=directoryCell d rows l owner source mem counts (e i).val.val := by
    have hi : i.val < rows.before mem rows.cells := len ▸ i.isLt
    change (directoryCells d rows l owner source mem counts)[i.val] = _
    simp only [directoryCells,List.getElem_ofFn,globalCell,dite_eq_left hi]
    rfl
  have low (a : ℕ) (ha : a<pre.start) : mem a=raw a := by
    have rl : pre.start ≤ pre.ranges := by
      simp only [BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,
        BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
      omega
    have ol : pre.ranges ≤ pre.bundleTable := Nat.le_add_right ..
    exact d.image_outside _ _ _ _ (Or.inl (ha.trans_le (rl.trans bind.ranges.ge)))
      (Or.inl (ha.trans_le (rl.trans (ol.trans bind.output.ge))))
  apply ReportAllocation.of_sourceRows_le pre post banks frame control h H body zeroAddr cs owner team
    rows.team e source (fun i => congrArg ReportCell.number (cell i))
    (fun i => congrArg ReportCell.bundles (cell i)) physical bankCells postCells frameBefore bankBefore preBefore
    _ supp bundleLimit marks copies
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  let i : Fin cs.length := ⟨j,hj⟩
  change cs[i].external=banks.bank cs[i].number ∧ cs[i].supplied+cs[i].tailWidth ≤ banks.stride
  rw [cell i]
  let n := (e i).val
  have hn := n.isLt
  have bank := low (rows.banks+2*n.val+1) (by omega)
  have offset := low (rows.offsets+2*rows.cables+n.val) (by omega)
  exact ⟨bank.trans (bankWords n),by
    change mem (rows.offsets+2*rows.cables+n.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner n.val).map source)) ≤ banks.stride
    rw [offset]
    exact receiveRoom n⟩

/-- The equal-capacity report directory is a specialization of the physical allocation. -/
theorem allocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (frame control h H body zeroAddr : ℕ)
    (bind : Bindings pre d rows (reportLayout pre post frame control h H body zeroAddr))
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin post.bound.gadgets → Fin post.bound.countWidth → Bool)
    (bankCells : banks.cells=pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start) (bankTable : rows.banks+2*d.cells ≤ pre.start)
    (offsetTable : rows.offsets+2*rows.cables+d.cells ≤ pre.start)
    (bankWords : ∀ c : Fin d.cells, raw (rows.banks+2*c.val+1)=banks.bank c.val)
    (receiveRoom : ∀ c : Fin d.cells, raw (rows.offsets+2*rows.cables+c.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner c.val).map source)) ≤ banks.stride)
    (supp : ∀ c : Fin d.cells, supplementWords ((sourceRows owner c.val).map source) ≤ pre.bound.supplementStride)
    (bundleLimit : d.bundles ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    let l := reportLayout pre post frame control h H body zeroAddr
    let mem := grouped d owner source raw
    ReportAllocation pre post banks l (directoryCells d rows l owner source mem counts) post.reportCursor :=
  allocation_le pre post banks d rows frame control h H body zeroAddr bind owner source raw counts
    (bankCells ▸ bind.cellLimit) bankCells.le postCells frameBefore bankBefore preBefore bankTable offsetTable
    bankWords receiveRoom supp bundleLimit marks copies

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCubeOperands
section
/-! # Materializer inputs after the selected cube ID suffix is appended -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyRAM DiagonalTallyCellReports
open private supplied_unchanged from OAI.Fused.B0282x1b

/-- Actual source words reached by a prepared list lie below its declared exclusive bound. -/
theorem reads_below {w : ℕ} (m : Memory w) (limit p : ℕ) (os : List Operand)
    (valid : supplied m limit p os) (j : ℕ) (read : operandReads p os j) : j<limit := by
  induction os generalizing p with
  | nil => exact False.elim read
  | cons o os ih =>
    obtain ⟨hp,ho,_,_,ht⟩ := valid
    obtain ⟨off,place,digits,refs⟩ := ho
    rcases read with h | h | h | h | ⟨r,hr,eq⟩ | h
    · omega
    · simpa [h] using off
    · simpa [h] using place
    · omega
    · exact eq ▸ refs r hr
    · exact ih (p+5) ht h

/-- Concatenation of consecutive, physically validated descriptor arrays. -/
theorem supplied_append {w : ℕ} (m : Memory w) (limit p : ℕ) (xs ys : List Operand)
    (hx : supplied m limit p xs) (hy : supplied m limit (p+5*xs.length) ys) :
    supplied m limit p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using hy
  | cons x xs ih =>
    obtain ⟨a,b,c,d,t⟩ := hx
    refine ⟨a,b,c,d,ih (p+5) t ?_⟩
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hy

/-- The one-unit operands for the actual sequence of selected table IDs. -/
def Frame.packetOperands (f : Frame) (dir trueAddr : ℕ) (ids : Fin f.count → ℕ) :=
  List.ofFn fun i => packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)

/-- The genuine suffix write updates the total count and supplies all the cell and cube operands
together. The earlier cell descriptors and their named source words remain readable. -/
theorem Frame.supplied_after_append {w : ℕ} (f : Frame) (m mt : Memory w)
    (dir limit trueAddr : ℕ) (cells : List Operand) (ids : Fin f.count → ℕ)
    (image : readings mt=f.image dir (readings m)) (length : cells.length=f.prior)
    (old : supplied m f.start f.descriptors cells)
    (noCountRead : ∀ a, operandReads f.descriptors cells a → a≠dir+35)
    (dirRoom : dir+95<f.start) (idStart : dir+35<f.ids) (idRoom : f.ids+f.count ≤ f.start)
    (zeroRoom : f.zeroAddr<f.start) (trueRoom : trueAddr<f.start)
    (zeroFrame : f.zeroAddr≠dir+35) (trueFrame : trueAddr≠dir+35)
    (literalPtr : (m (dir+82)).val=trueAddr) (zeroValue : (m f.zeroAddr).val=0) (trueValue : (m trueAddr).val=1)
    (selected : ∀ i : Fin f.count,(m (f.ids+i.val)).val=ids i)
    (rowRoom : f.start+5*f.count ≤ limit) (coordFit : ∀ i, f.parameters+ids i<2^w)
    (wpos : 0<w) :
    supplied mt limit f.descriptors (cells++f.packetOperands dir trueAddr ids) ∧
      (mt (dir+35)).val=cells.length+(f.packetOperands dir trueAddr ids).length := by
  have old' := supplied_unchanged m mt f.descriptors f.start cells old (by
    intro j hj
    apply Fin.ext
    change readings mt j=readings m j
    rw [image,f.image_before _ _ (reads_below m f.start f.descriptors cells old j hj) (noCountRead j hj)])
  have each (i : Fin f.count) :
      (packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)).resident mt
        (f.start+5*i.val) := by
    rw [← selected i]
    exact f.packetOperand_resident dir m mt image i.val i.isLt dirRoom idRoom zeroRoom trueAddr
      trueRoom (by omega) zeroFrame trueFrame literalPtr zeroValue trueValue
  have res := residents_ofFn mt f.start _ each
  have lim : f.start ≤ limit := by omega
  have new : supplied mt limit f.start (f.packetOperands dir trueAddr ids) := by
    apply supplied_of_residents mt f.start limit _ res (by simpa [packetOperands] using rowRoom)
    intro o ho
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
    constructor
    · simp only [Operand.before,packetOperand,List.length_cons,List.length_nil,Nat.zero_add,
        List.mem_singleton,forall_eq]
      have hi := i.isLt
      omega
    · rw [Operand.fits,packetOperand_pair]
      refine ⟨coordFit i,wpos,?_⟩
      change 1<2^w
      exact Nat.one_lt_two_pow wpos.ne'
  refine ⟨supplied_append mt limit f.descriptors cells _ (supplied_mono mt lim _ _ old') ?_,?_⟩
  · simpa only [length,Frame.start] using new
  · change readings mt (dir+35)=_
    rw [image]
    simp [Frame.image,length,packetOperands]

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedCellSource
section
/-! # Reading the native sparse input stream from its actual physical allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyAllocation

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The first address following the genuine compact cell descriptor stream. -/
def cellEnd {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) := q.descriptors+5*(cellOperands cs q).length

theorem cellEnd_fold {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).descriptors=cellEnd cs q := by
  induction cs generalizing q with
  | nil => simp [cellEnd,cellOperands]
  | cons c cs ih =>
    simp [cellEnd,cellOperands,List.foldl_cons,ih,c.after_descriptors,Nat.mul_add,Nat.add_assoc]

/-- The literal and the finite cube tables between the host receiving banks and the
pre-task scratch are untouched by every actual report store. -/
theorem ReportAllocation.fixedWord (h : ReportAllocation pre post banks l cs q)
    (z : ℕ) (lower : banks.bankStart+banks.cells*banks.stride ≤ z) (to_ : z<pre.start) :
    ∀ s∈prepareWrites cs q,z<s.address ∨ s.address+s.data.length ≤ z := by
  intro s hs
  rw [prepareWrites,List.mem_append] at hs
  rcases hs with hw|last
  · rcases cellWrites_range cs q s hw with stream|⟨c,hc,cell⟩
    · have pp : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
      have rr : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
      have dd : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
      have ss : post.start ≤ post.packed := by
        simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
      have e := h.preBefore
      simp only [cursorRange,ReportWrite.within,h.initial] at stream
      omega
    · obtain ⟨base,room⟩ := h.receiving c hc
      have num : c.number<banks.cells := h.bankNumber c hc
      have bound := Nat.mul_le_mul_right banks.stride num
      rw [Nat.succ_mul] at bound
      have s₁ : pre.start ≤ pre.supplement := Nat.le_add_right ..
      have s₂ : pre.supplement ≤ pre.counters := Nat.le_add_right ..
      simp only [cellRange,ReportWrite.within,base,CellBanks.Layout.bank,h.widths,BeforeTasks.tailWidths,
        h.supplement,h.counters] at cell
      omega
  · obtain rfl := List.mem_singleton.mp last
    right
    have earlier := h.frameBefore
    simp
    omega

/-- Any actual cell operand word is past the frame, outside the typed-task windows and
cube-ID outputs, and strictly below the first word of the subsequently appended cube suffix. -/
theorem ReportAllocation.read_extent (h : ReportAllocation pre post banks l cs q)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    {a : ℕ} (read : operandReads q.descriptors (cellOperands cs q) a) :
    banks.bankStart ≤ a ∧ (a<pre.merged ∨ post.packed ≤ a) ∧ a<cellEnd cs q := by
  have p₁ : pre.start ≤ pre.merged := by
    simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  have p₂ : pre.merged ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have p₃ : post.start ≤ post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,
      AfterTasks.lookupRows]; omega
  have p₄ : post.descriptors ≤ cellEnd cs q := by simp [cellEnd,h.initial]
  have between := h.preBefore
  rcases cell_reads_covered cs q a read with ⟨s,hs,lo,hi⟩|rfl
  · have before := h.aboveBankStart s hs
    have middle := h.outsideMiddle s hs
    have end_ := h.write_zone s hs
    rw [cellEnd_fold] at end_
    omega
  · omega

/-- Immediately after real report preparation, the entire consecutive input is valid up
to its own first unused descriptor address. Only the actual immutable field and place
bounds enter the calculation of shifted increments. -/
theorem ReportAllocation.supplied (h : ReportAllocation pre post banks l cs q)
    {w : ℕ} (m mt : Memory w)
    (image : readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (zero : (m l.zeroAddr).val=0) (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs,∀ b∈c.bundles,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    DiagonalTallyMaterialize.supplied mt (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  obtain ⟨_,refs,_⟩ := h.ends
  have desc : post.descriptors ≤ cellEnd cs q := by simp [cellEnd,h.initial]
  have before := before_of_read_extent cs q (cellEnd cs q) (fun _ r => (h.read_extent zeroLo zeroHi r).2.2)
    (refs.le.trans desc)
  exact supplied_after_prepare cs q m mt _ image h.prepareWrites_pairwise zero (h.fixedWord l.zeroAddr zeroLo zeroHi)
    le_rfl (fun o mem => ⟨before o mem,cell_fits cs q w wpos dim width source o mem⟩)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPrivateCallSource
section
/-! # Actual report operands survive the typed cell program and selected cube lookups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyRAM DiagonalTallyMaterialize
open private supplied_unchanged from OAI.Fused.B0282x1b

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The actual task-builder, four-word patch prepass, packet initializer and signed private
cell calls preserve the whole indirect input stream. The arithmetic checks use the physical
public descriptor tail, the merged-count allocation and the true per-cell task arena strides. -/
theorem ReportAllocation.supplied_after_calls {w : ℕ} {Site : Type}
    (h : ReportAllocation pre post banks l cs q) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (m m₁ : Memory w) (task : TypedTaskBuilder.Layout) (owned : ℕ → CellPacket.Supplement.Batch.Owned Site)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (published : readings m₁=task.published (readings m))
    (ar : task.Arenas (readings m) w fun i => (owned i).typed)
    (calls : pre.merged ≤ task.calls) (table : pre.merged ≤ task.tasks)
    (end_ : task.bursts+task.burstStride*task.cells ≤ post.start)
    (taskFrame : task.frame=l.frame)
    (supp : ∀ i < task.before (readings m) task.cells,
      pre.merged ≤ (owned i).layout.merged ∧ (owned i).layout.merged<post.start ∧ (owned i).layout.tail+12 ≤ banks.bankStart) :
    let count := task.before (readings m) task.cells
    let patched := CellPacket.Supplement.Batch.written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    (pub 0).val+15<2^w → (CellDispatch.Frame.ofMemory pub mt).base+3*(CellDispatch.Frame.ofMemory pub mt).count ≤ 2^w →
    ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf →
      DiagonalTallyMaterialize.supplied mf (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  intro count patched mt fp room s es t mf run
  apply supplied_unchanged _ _ _ _ _ old
  intro a read
  obtain ⟨lo,middle,_⟩ := h.read_extent zeroLo zeroHi read
  have fpast := h.frameBefore
  have beforePacked : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have rc := ar.calls
  have rt := ar.table
  have rs := ar.scratch
  have clear : ¬task.outputAt a := by
    rintro (tasks|⟨c,hc,e⟩|e)
    · omega
    · change a=task.calls+3*c at e
      omega
    · rw [taskFrame] at e
      omega
  apply CellPacket.Supplement.Batch.preserved_after_calls task m m₁ owned published a clear _ fp room run
  intro i hi
  obtain ⟨mergedLo,mergedHi,tail⟩ := supp i hi
  have v := (TypedTaskBuilder.global_spec task (readings m) hi).1
  obtain ⟨c,sr,br⟩ := ar.starts i hi
  obtain ⟨ps,bs⟩ := ar.widths i hi
  have scratch := Nat.mul_le_mul_left task.scratchStride v
  have burst := Nat.mul_le_mul_left task.burstStride v
  rw [Nat.mul_succ] at scratch burst
  refine ⟨⟨by change a≠(owned i).layout.merged; omega,.inr (tail.trans lo)⟩,?_⟩
  simp only [TypedBatch.Task.Outside,sr,br,c,TypedTaskBuilder.Layout.call]
  omega

/-- The actual two-window preservation returned by the native selected-ID lookup keeps
all cell operands in place, even though they lie on both sides of its write region. -/
theorem ReportAllocation.supplied_after_lookup {w : ℕ}
    (h : ReportAllocation pre post banks l cs q) (m mt : Memory w) (count : ℕ)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (vertices : count ≤ post.bound.vertices)
    (preserved : ∀ a, a<post.lookupRows ∨ post.ids+count ≤ a → mt a=m a) :
    DiagonalTallyMaterialize.supplied mt (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  apply supplied_unchanged _ _ _ _ _ old
  intro a read
  obtain ⟨_,middle,_⟩ := h.read_extent zeroLo zeroHi read
  have limit : pre.merged ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have gap := h.preBefore
  have ids := (post.lookup_separated vertices).2.2.1
  apply preserved
  change a<post.start ∨ post.ids+count ≤ a
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
