-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0008
import OAI.Fused.B0356
import OAI.Fused.B0381x1
import OAI.Fused.B0367x2
import OAI.Fused.B0233x2
import OAI.Fused.B0390x1
import OAI.Fused.W0003a
import OAI.Fused.W0004
import OAI.Fused.W0002
import OAI.Computability.BorderVNP.ShortenPublicDenseOperands
import OAI.Fused.B0365
import OAI.Fused.W0010
import OAI.Fused.B0378x0
import OAI.Fused.B0293x2
import OAI.Fused.B0301x2

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPublicPhase
section
/-! # Shared geometry and scalar packet preparation of the finite-field evaluator

The positive branch resolves the original pins and public adaptive profile,
chooses the packet grouping, and performs real two-hop transmission. Each
team then installs the finite scalar words, checks its own selected packet
and singleton rows, and scatters the delivered ends into the owned host cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally
open private header_returns from OAI.Fused.W0008

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- Resolve the checked profile and pins, schedule the selected groups, and
perform actual shared, padded, and relayed bit transfers. -/
def publicPhase (n K h : ℕ) : Code := .block [
  preparePins, Evaluator.epochPlacement, Packing.Directory.ISA.program,
  Evaluator.scheduleGroups n (selectorWidth n K h), Evaluator.route]

/-- Real instructions from the completed transfers to the physical task
directory, with one fixed scalar lookup word per cube table position. -/
noncomputable def openCells (table : TableEntry n b h K s → F) : Code := .block [
  CubeConstants.install (fun e => CubeWord.encode (table e)), TeamRows.ownedGroups n b h K s,
  Padding.verify, HostScatter.program, Packing.BundleDirectory.program, CellControlRows.program]

/-- The public stages return to the next instruction in the enclosing finite evaluator. -/
theorem publicPhase_returns (n K h : ℕ) : (publicPhase n K h).withoutAccept = true := by
  simp only [publicPhase,Evaluator.epochPlacement,Evaluator.scheduleGroups,Evaluator.route,Code.block,Code.withoutAccept,
    header_returns,
    show preparePins.withoutAccept=true by decide,show GeometryAdvice.reconstruct.withoutAccept=true by decide,
    show PrivatePlacement.program.withoutAccept=true by decide,show Packing.Directory.ISA.program.withoutAccept=true by decide,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,show NativeIntervals.prepare.withoutAccept=true by decide,
    show CubePowers.install.withoutAccept=true by decide,show HeaderDecode.program.withoutAccept=true by decide,
    show CubeLengths.minimum.withoutAccept=true by decide,show GroupWeights.checkedSchedule.withoutAccept=true by decide,
    show CellBanks.install.withoutAccept=true by decide,show PairDirectory.directory.withoutAccept=true by decide,
    show Transmission.DataWriter.program.withoutAccept=true by decide,show SharedRows.program.withoutAccept=true by decide,
    show scheduleTable.withoutAccept=true by decide,show checkPadding.withoutAccept=true by decide,
    show checkRelays.withoutAccept=true by decide,show transmitRanges.withoutAccept=true by decide,Bool.and_self]

/-- The cell-input producer reaches its continuation even for a zero-valued
scalar at an otherwise valid cube table position. -/
theorem openCells_returns (table : TableEntry n b h K s → F) : (openCells table).withoutAccept = true := by
  simp only [openCells,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned _).2,TeamRows.ownedGroups_returns,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,show CellControlRows.program.withoutAccept=true by decide,
    Bool.and_self]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeJointChoices
section
/-! # Unique physical assignment recovered from actual owned-group returns

With the shared selector and crossing streams fixed, all teams' genuine
chronological private words determine one assignment. Re-executing that
assignment gives precisely the observed histories, final register banks and
memories, hence the physical lookup inputs for its private demand and supply
bits. A team owning both ends of a cut still executes both directed rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowSources
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM
open private owned_native from OAI.Fused.W0008
open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

/-- Changing private words keeps the returned public setup valid, including all
routed crossing suffixes and both incident views, provided the common rows agree. -/
theorem setup_assignment {l : TeamRowPrepare.Layout} {select : Packet n l.d blocks → Selector n K h}
    {owner : Fin l.d → Team} {f₀ f : Assignment.Choices b s select axis owner} (code : Team ↪ ℕ)
    (packet single power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (initial : Memory w)
    (P : PhysicalSetup (l := l) (Assignment.bankData f₀ packet single) (code ∘ owner) power base stop actual claimed rows pub initial)
    (shared : ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) f₀).1) :
    PhysicalSetup (l := l) (Assignment.bankData f packet single) (code ∘ owner) power base stop actual claimed rows pub initial := by
  let A := Assignment.bankData f packet single
  have cross (a : Assignment.Choices b s select axis owner) (p : Symbols l.d) :
      (((nativeWordsEquiv b s select axis owner) a).1 p).val =
        commonCrossings b axis p select (Assignment.supplies a) (fun z => (Assignment.bankData a packet single).value z.1.val z.2) := by
    rw [nativeWordsEquiv_shared a p]
    exact congrArg (commonCrossings b axis p select (Assignment.supplies a))
      (funext (fun z => (SingleRowData.extendSlots_apply (fun k => Assignment.lookup a (.inl k)) z).symm))
  have seed : Seed A l power pub initial := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have alloc : Allocation A l power base stop w := ⟨P.allocation.packets,P.allocation.singles,P.allocation.orderPackets,
    P.allocation.orderSingles,P.allocation.endFit,P.allocation.frame,P.allocation.header,P.allocation.declaration,
    P.allocation.owners,P.allocation.powers,P.allocation.views⟩
  refine ⟨seed,alloc,P.fits,P.fields,P.directory,P.owners,P.capacity,P.image,P.authentic,P.checker,P.labelsFit,
    P.packetFit,P.capFit,P.afterScratch,P.checkSafe,P.selectorWords,?_⟩
  intro p high own
  have equal := (cross f p).symm.trans ((congrArg (fun words : StrictCrossWords b s select axis => (words p).val) shared).trans (cross f₀ p))
  exact equal.symm ▸ P.crossingWords p high own

/-- Use all other public layout fields supplied by the team while fixing the
two shared dimensions required by its ownership enumeration. -/
def teamLayout (layout : Team → TeamRowPrepare.Layout) (code : Team ↪ ℕ) (d : ℕ) (t : Team) :=
  {layout t with d := d, teamID := code t}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (events : Team → List (TeamRAM.Event w)) (lastRegs : Team → Bank w) (lastMem : Team → Memory w)

/-- For fixed observed shared words, every tuple of actual returning owned-group
histories realizes exactly one distributed private assignment. All of its lookup
operands and private endpoint words occur in the actually returned memories. -/
theorem unique_assignment (observed : Assignment.Choices b s select axis owner)
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t))
    (runs : ∀ t, Runs (pub t) (mac t) (ownedGroups n b h K s) (initialRegs t) (initial t) (events t) (lastRegs t) (lastMem t)) :
    ∃! f : Assignment.Choices b s select axis owner,
      ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) observed).1 ∧
        ∀ t, ((((nativeWordsEquiv b s select axis owner) f).2 t).val = (events t).flatMap TeamRAM.Event.choices) ∧
          Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t))
            (code ∘ owner) (power t) (base t) (stop t) (initial t) (lastMem t) := by
  let e := nativeWordsEquiv b s select axis owner
  let script (t : Team) := (events t).flatMap TeamRAM.Event.choices
  let length (t : Team) := (teamPrivateKeys b s select axis owner t).length
  let choices : TeamPrivateWords b s select axis owner := fun t =>
    ⟨ChoiceTape.segment (ChoiceTape.extend (script t)) 0 (length t),by simp [ChoiceTape.segment,length]⟩
  let f := e.symm ((e observed).1,choices)
  have ef : e f=((e observed).1,choices) := e.apply_symm_apply _
  have common := congrArg Prod.fst ef
  have each (t : Team) : ((e f).2 t).val=script t ∧
      Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t)) (code ∘ owner)
        (power t) (base t) (stop t) (initial t) (lastMem t) := by
    let L := teamLayout layout code d t
    let A := Assignment.bankData f (packet t) (single t)
    have geometry := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t) (claimed t)
      rows (pub t) (initial t) (setup t) common
    obtain ⟨xs,u,mu,canon,bits,_,read⟩ := native_run geometry (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f t L rfl rfl (packet t) (single t)
    have hit := congrArg (fun z : StrictCrossWords b s select axis × TeamPrivateWords b s select axis owner => (z.2 t).val) ef
    have spelled : xs.flatMap TeamRAM.Event.choices = (choices t).val := bits.2.1.trans (tape.symm.trans hit)
    obtain ⟨rest,extra,agree⟩ := ChoiceTape.compatible (script t) (length t)
    have same := (congrArg (· ++ rest) spelled).trans agree
    obtain ⟨equal,_,terminal⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (owned_native ..)) canon (runs t) same
    exact ⟨tape.trans (bits.2.1.symm.trans (congrArg (List.flatMap TeamRAM.Event.choices) equal)),terminal ▸ read⟩
  refine ⟨f,⟨common,each⟩,?_⟩
  intro other yes
  exact e.injective (Prod.ext (yes.1.trans common.symm) (funext fun t => Subtype.ext ((yes.2 t).1.trans (each t).1.symm)))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeJointDictionary
section
/-! # Equivalence between complete owned-group return tuples and private assignments

The shared row words are fixed first. The actual choices of every physical
team then determine exactly one routed assignment, and each assignment is
executed by precisely one tuple of returning native histories within the real
per-team tick bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM
open private owned_native from OAI.Fused.W0008
open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (observed : Assignment.Choices b s select axis owner)

local notation "encoding" => nativeWordsEquiv b s select axis owner

/-- Assignment fiber for the observed common crossing suffixes. -/
abbrev Fiber := {f : Assignment.Choices b s select axis owner // (encoding f).1=(encoding observed).1}

/-- A complete tuple of actual native returns, retaining each team's
chronology, final bank and final memory. -/
abbrev Histories (n b h K s : ℕ) := (t : Team) →
  Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t)

/-- The authenticated length-only setup and the actual common rows give the
full field-diagonal branch dictionary at the owned-group stage. Each private
assignment has its exact native tape, final lookup data and measured clock. -/
theorem assignment_dictionary
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : Fiber observed ≃ Histories pub mac initialRegs initial n b h K s, ∀ f t,
      let L := teamLayout layout code d t
      let a := Assignment.bankData f.val (packet t) (single t)
      let out := E f t
      TraceOK out.val.1 (((encoding f.val).2 t).val) out.val.1.length ∧
        traceCost out.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
        Readback (l := L) a (code ∘ owner) (power t) (base t) (stop t) (initial t) out.val.2.2 := by
  let Y := Histories pub mac initialRegs initial n b h K s
  have one (f : Fiber observed) (t : Team) :
      ∃ y : Evaluator.Returns (ownedGroups n b h K s) (pub t) (mac t) (initialRegs t) (initial t),
        let L := teamLayout layout code d t
        TraceOK y.val.1 (((encoding f.val).2 t).val) y.val.1.length ∧
          traceCost y.val.1 ≤ 4+(ticks L (wordOwner (code ∘ owner)) (physicalCostAt L blocks b h K s axis)+11) ∧
          Readback (l := L) (Assignment.bankData f.val (packet t) (single t)) (code ∘ owner) (power t) (base t) (stop t) (initial t) y.val.2.2 := by
    let L := teamLayout layout code d t
    have P := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t)
      (claimed t) rows (pub t) (initial t) (setup t) f.property
    obtain ⟨es,u,mu,run,ok,cost,read⟩ := native_run P (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f.val t L rfl rfl (packet t) (single t)
    exact ⟨⟨(es,u,mu),run⟩,tape.symm ▸ ok,cost,read⟩
  choose send property using one
  have inj : Function.Injective send := by
    intro f g e
    apply Subtype.ext
    apply (encoding).injective
    apply Prod.ext (f.property.trans g.property.symm)
    funext t
    apply Subtype.ext
    have same := congrArg (fun z : Y => (z t).val.1.flatMap TeamRAM.Event.choices) e
    exact (property f t).1.2.1.symm.trans (same.trans (property g t).1.2.1)
  have onto : Function.Surjective send := by
    intro y
    obtain ⟨f,⟨common,scripts⟩,_⟩ := unique_assignment code layout packet single power base stop actual claimed rows pub mac
      initialRegs initial (fun t => (y t).val.1) (fun t => (y t).val.2.1) (fun t => (y t).val.2.2) observed setup (fun t => (y t).property)
    let a : Fiber observed := ⟨f,common⟩
    refine ⟨a,funext fun t => ?_⟩
    have word := (property a t).1.2.1.trans (scripts t).1
    obtain ⟨es,reg,mem⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (owned_native ..))
      (send a t).property (y t).property (congrArg (· ++ []) word)
    exact Subtype.ext (Prod.ext es (Prod.ext reg mem))
  exact ⟨Equiv.ofBijective send ⟨inj,onto⟩,property⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeRawDictionary
section
/-! # Routed finite-field cube terms and complete native return tuples

The flat cell work, selectors and common crossing suffixes are fixed. Varying
the private packet/singleton assignment runs through exactly the true team
histories. Their addressed cube entries multiply to the factor in the opened
field path, including for zero-valued entries and empty local directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open Padding.Banks FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

/-- Replace the distributed private fiber in the concrete raw path while
retaining the original selected tuple, observed common words and flat cell work. -/
def withPrivate (f : CubeTriple.Fiber raw.1.2) : V.Raw R := (⟨raw.1.1,f.val⟩,raw.2)

variable (layout : Fin (R+1) → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Fin (R+1) → ℕ)
variable (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
variable (mac : Fin (R+1) → TeamOpcode.Macros w 8) (initialRegs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "teamOwner" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ teamOwner
local notation "scan" => CubeTriple.teamLayout layout (Fin.valEmbedding : Fin (R+1) ↪ ℕ) L.alphabet
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis teamOwner

/-- On the actual observed public setup the field path's private payload fiber
is in bijection with all returning owned-group histories, retaining each
physical address, incident bank word, selected cube factor, and measured bound. -/
theorem native_owned_dictionary
    (setup : ∀ t, TeamRows.PhysicalSetup (l := scan t) (V.bankData R raw (packet t) (single t)) number
      (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t)) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ CubeTriple.Histories pub mac initialRegs initial L.dimension L.bitWidth L.copies L.alternatives L.supply,
      ∀ f, let next := V.withPrivate R raw f
        ((∀ t, let out := E f t
          let A := V.bankData R next (packet t) (single t)
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
          traceCost out.val.1 ≤ 4+(TeamRows.ticks (scan t) (TeamRows.wordOwner number)
            (TeamRows.physicalCostAt (scan t) L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11) ∧
          CubeTriple.Readback (l := scan t) A number (power t) (base t) (stop t) (initial t) out.val.2.2 ∧
          ∀ j : Fin (V.teamPairs R next t).length, let z := V.teamVisit R next (packet t) t j
            z.tripleAt (readings out.val.2.2) (base t+3*j.val) ∧ VertexAt out.val.2.2 z.base z.selector z.vertex z.ends z.supply) ∧
          ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R next t).length, V.teamEntry R next (packet t) t j =
            cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) := by
  obtain ⟨E,works⟩ := CubeTriple.assignment_dictionary ⟨Fin.val,Fin.val_injective⟩ layout packet single power base stop actual claimed
    rows pub mac initialRegs initial raw.1.2 setup
  refine ⟨E,fun f => ?_⟩
  let next := V.withPrivate R raw f
  refine ⟨fun t => ?_,V.team_entries R next packet⟩
  obtain ⟨trace,cost,read⟩ := works f t
  refine ⟨trace,cost,read,fun j => ?_⟩
  have tri := V.team_triples R next t (packet t) (single t) (base t) _ read.triples
  have views (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) (own : V.owners R next.1.1 (x.row axis).1=t) :
      (V.bankData R next (packet t) (single t)).Holds (E f t).val.2.2 x := by
    apply read.views x
    exact congrArg Fin.val own
  exact ⟨tri j,V.team_banks R next (packet t) (single t) _ t views j⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSelectedOperands
section
/-! # Physical old-cable operands of the same selected geometric successor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork ParseBatchSort
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

/-- The common stage is chosen using only the physical child tables. It
works for every word tuple on those same tables. -/
def OperandNodeReads {lev d copies V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ}
    (O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w)
    (level : lev+1=d+2*src.word) (hk : 0<copies)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
    (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool)
    (f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
      (Result src.bins e d src.word copies V E seeds w)) : Prop :=
  let old := parallelName site
  let slot := parallelName row
  let physSeed := (seedLevel level).trans seed
  let hole := nextDummy e (raw child) slot (parallelDummy dummy) physSeed
  ∃ (L : Labels src.bins (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) src.word)
    (g : src.bins.DensePlacement child L ω slot m),
    let s := src.bins.densePlacedStep child L ω slot g
    src.bins.SampleDeviation child L ω hk src.motion ∧
    Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) ∧
    O.OnStage e s old slot physSeed x ∧
    ∀ z : Words (Seed src.bins lev) e.count w → Bool,
      let y := f.eval (Sum.elim x z)
      (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
        (s.directory e old physSeed.toEmbedding hole hist).dense.Reads (src.bins.successorSites src.word e)
          (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) (y ∘ Sum.inl)

omit [NeZero D] [Field K] in
private theorem parallel_width {copies prior W : ℕ} {P : Type} {bits : P → ℕ}
    (child : Fin copies → PlacedPack D P bits K (Cube D) prior) (cap : ∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) :
    (∑ c, (raw child).layout.width c) ≤ copies*W := by
  change (∑ c : Σ i, (child i).pack.layout.Edge, (child c.1).pack.layout.width c.2) ≤ _
  rw [Fintype.sum_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)

set_option maxHeartbeats 2100000 in
/-- Compile a complete measured combining node. All constants precede its
level, fan-in, name capacities, port type and count width. The same selected
dense receipt covers every accepted profile from this input. -/
theorem selectedOperands_frames (hm : 0 < m) :
    ∃ P₀ cut : ℕ, ∃ front : FrontCosts, ∃ C p F s : ℕ, 0<P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d copies : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1=d+2*src.word) (hk : 0<copies) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        let q := Fintype.card (Cube D)
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ copies W ≤ w →
        copies*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (copies*V) seeds ≤ 2^w → edgeCapacity e (copies*E) seeds ≤ 2^w →
        Nat.clog 2 (widthMultiplier e*(copies*W)+1) ≤ w →
        ∃ O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w,
        ∃ f : Frame ((Fin copies × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word copies V E seeds w),
          O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
          (∀ T l, copies*E ≤ T → w ≤ Nat.clog 2 (T+1) → d+1 ≤ l →
            Nat.clog 2 (seeds+copies*E)+(Nat.clog 2 (Fintype.card src.bins.Bin)+keyWidth q (d+2*src.word))+w+1 ≤ l →
            w+Nat.clog 2 (e.count+1)+1 ≤ l →
            f.size ≤ front.bound copies V E w (Fintype.card Data) (Fintype.card src.bins.types) q
              (lev+1) src.word vol T +
              ((1+copies*E*(C*(d+1)^p)+copies*E*Nat.clog 2 (Fintype.card src.bins.Bin)*(2*Fintype.card src.bins.Bin+1)+1) +
                seeds*((sitePattern (n := src.word) src.bins).bins+90*q*(d+2*src.word+1)) +
                (copies*V+copies*E+seeds+1)*F*l^s)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin copies × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            OperandNodeReads src O level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,cost,hP,select⟩ := selectedFront_frames src.bins src.compiled
  obtain ⟨C,p,F,s,build⟩ := backend_table_frames src.bins e hm src.word
  refine ⟨P₀,cut,cost,C,p,F,s,hP,?_⟩
  intro P bits lev d copies hd hr level hk hc Data instData V E seeds W w field seed vol q den fit run fitV hn hs he wfits
  obtain ⟨front,fs,fr⟩ := select lev d copies (src.floor_pos.trans_le hd) hr level hk hc V E W w field den fit run fitV
  obtain ⟨pf,back,pfs,exposes,bs,br⟩ := build (P := P) (bits := bits) d lev copies V E seeds w hr level Data field seed hn hs he
  let O : Operands (Fin copies × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (copies*E) w :=
    ⟨NumericTable src.bins Data d src.word copies V E w,inferInstance,numericWidth src.bins d src.word,
      pf.subst front,numericPins src.bins d src.word copies V E w level field,numericColumns src.bins Data d src.word copies V E w,
      numericCode src.bins level,CanonicalPlacement.perm (fun t : src.bins.types => t.val.radius) src.bins.chart⟩
  let node := (back.subst (withWords front)).select Sum.inr
  refine ⟨O,node,?_,?_,?_,?_⟩
  · change numericWidth src.bins d src.word = operandBits D src.bins.Bin lev
    unfold numericWidth operandBits
    rw [level]
  · change (pf.subst front).size ≤ node.size
    simpa only [node,Frame.select_size,Frame.subst_size,withWords_size] using Nat.add_le_add_left pfs front.size
  · intro T l hE hW hD hL hG
    rw [show node.size=front.size+back.size by simp [node,withWords_size]]
    exact Nat.add_le_add (fs T hE hW) (bs l hD hL hG)
  intro child site row dummy x good present ready cap
  obtain ⟨occ,old,cls,L,ω,occTrue,saved,labels,dev,sampled⟩ :=
    fr child site row dummy x present ready (fun i => (good i).short) (fun i => (good i).midpoint) cap
  obtain ⟨stage,⟨receipt⟩⟩ := src.run_selected lev hd hk child good L ω (parallelName row) dev
  let trace := receipt.trace
  have certified (z : Words (Seed src.bins lev) e.count w → Bool) := br child site row dummy occ old cls L ω occTrue saved labels (copies*W) (parallel_width child cap)
    wfits trace.geometry trace.moved trace.chart trace.project z
  refine ⟨L,ω,trace.geometry,dev,⟨trace.realizes ▸ receipt⟩,⟨rfl,nextDummy e (raw child) (parallelName row) (parallelDummy dummy) ((seedLevel level).trans seed),?_⟩,?_⟩
  · have z0 := fun _ : Words (Seed src.bins lev) e.count w => false
    have old := (certified z0).1
    rw [exposes] at old
    change Ready e _ _ _ _ _ _ _ _ _ _ ((pf.subst front).eval x)
    have join : (pf.subst front).eval x = pf.eval (front.eval x) := funext fun j => Frame.subst_eval pf front x j
    rw [join,sampled]
    exact old
  · intro z
    have hx : node.eval (Sum.elim x z) = back.eval (Sum.elim (front.eval x) z) ∘ Sum.inr := by
      funext j
      simp only [node,Frame.select_eval,Frame.subst_eval,withWords_eval,Function.comp_apply]
    rw [hx,sampled]
    exact (certified z).2

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorProgram
section
/-! # The closed word-RAM evaluator for the finite-field diagonal

The positive branch reconstructs the packed field network and checks the
physical cube declaration, routed bits and host work. Its owned-cell calls
return the signed validator factors and finite-field count products. Each
owned cube vertex contributes the scalar encoded by its selected entry.
The unit branch and the finite 81-word initialization use the same program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The real task builder and supplemental typed-geometry writer follow
the finite bit-major report guesser. Empty supplement rows carry the
original stored field-ID count operands. -/
def prepareTasks : Code := .block [
  prepareReports, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry]

/-- The chronological private field output phase at the supplied prepared memory. -/
def privateReturns : Code := .seq Cells.code CubePacket.code

/-- The continuation at the end of the decoded profile and private-site placement. -/
noncomputable def afterPlacement (table : TableEntry n b h K s → F) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq prepareTasks privateReturns))

/-- The positive field branch with its real pin, epoch, route, owned table
and cube calls. The true cube table is the only input to this fixed code. -/
noncomputable def positive (table : TableEntry n b h K s → F) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacement table))

/-- Install the finite literal and extended frame, check the copied
physical broadcast, then dispatch to the actual unit or field evaluator. -/
noncomputable def program (table : TableEntry n b h K s → F) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positive table)

/-- The wide-startup profile correspondence applies at the true assembled
positive branch, with exactly its physical suffix. -/
theorem positive_eq_placed (table : TableEntry n b h K s → F) :
    positive table = FiniteDiagonal.placedBody PrivatePlacement.program (afterPlacement table) := rfl

private theorem routing_returns (n K h : ℕ) :
    (Code.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route]).withoutAccept = true := by
  have ok := publicPhase_returns n K h
  simpa only [publicPhase,Code.block,Code.withoutAccept,show preparePins.withoutAccept=true by decide,
    show Evaluator.epochPlacement.withoutAccept=true by decide,Bool.true_and] using ok

/-- All positive instructions fall through to the unique final accept. -/
theorem positive_returns (table : TableEntry n b h K s → F) : (positive table).withoutAccept = true := by
  have rt := routing_returns n K h
  simp only [positive,afterPlacement,Code.withoutAccept,rt,openCells_returns,
    show preparePins.withoutAccept=true by decide,show Evaluator.epochPlacement.withoutAccept=true by decide,
    show prepareTasks.withoutAccept=true by decide,show privateReturns.withoutAccept=true by decide,Bool.and_self]

/-- At the fetched native table, acceptance is exactly a genuine execution
of the complete concrete evaluator with its precise consumed choice tape. -/
theorem program_execute_iff (table : TableEntry n b h K s → F) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((program table).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (program table) bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept = true) (positive_returns table))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskCubeRun
section
/-! # Native task preparation retains the owned cube lookup

The finite report choices write their real bit banks. The ordinary task builder
reads that output, and the supplemental prepass uses the resulting descriptors.
Their joined trace consumes precisely the report choices and retains the field
cube data needed by the final private-return phase.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
variable (count controls : ℕ)

/-- Real pointers, typed descriptor words and patch separations at the last
stage of task preparation. -/
structure Launch (pub : Arg → Word w) (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell)
    (count controls : ℕ) (m : Memory w) : Prop where
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  len : readings m ((pub 0).val+90)=count
  base : readings m ((pub 0).val+89)=tasks.tasks
  control : readings m (readings m ((pub 0).val+92)+11)=controls
  taskRoom : tasks.tasks+7*count ≤ 2^w
  controlRoom : controls+4*count ≤ 2^w
  stored : ∀ i<count, Batch.Stored (supp i) tasks.tasks controls i m ∧ Batch.Room (supp i) w
  apart : ∀ j<count, ∀ k<j, ∀ a ∈ (supp j).sources tasks.tasks controls j, (supp k).Outside a

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. Its actual splice
input contains the published tasks on the original report image. The final RAM retains
the full cube operands at the original addresses. -/
theorem run_image {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      (∃ two : Memory w, readings two=tasks.published (Reports.image reports rows (readings m)) ∧
        mt=Batch.written two supp count) ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨as,z,one,first,trace,cost₁,writes⟩ := Reports.prepare_run pub mac bank m reports rows ptr seed frame control headers inputs
  obtain ⟨bs,v,two,second,published,cost₂,clean₂,_⟩ := TypedTaskBuilder.native_program pub mac z one tasks placed.frame.symm
    (writes ▸ fields) (writes ▸ room)
  obtain ⟨hp,hn,hb,hc,ht,hr,stored,apart⟩ := launch two (published.trans (congrArg tasks.published writes))
  obtain ⟨cs,t,third,cost₃,clean₃,_⟩ := Batch.entry_run (pub := pub) (mac := mac) v two supp (ptr ▸ frame)
    hp hn hb hc ht hr stored apart
  have native : Runs pub mac prepareTasks bank m (as++(bs++cs)) t (Batch.written two supp count) := first.seq (second.seq third)
  have choices : (as++(bs++cs)).flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits := by
    rw [List.flatMap_append,List.flatMap_append,trace.2.1,
      List.flatMap_eq_nil_iff.mpr (fun e h => (clean₂ e h).1),List.flatMap_eq_nil_iff.mpr (fun e h => (clean₃ e h).1)]
    simp
  refine ⟨_,_,_,native,choices,?_,prepared pub Y placed original writes published,⟨two,published.trans (congrArg tasks.published writes),rfl⟩,?_⟩
  · rw [show traceCost (as++(bs++cs))=traceCost as+traceCost (bs++cs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (bs++cs)=traceCost bs+traceCost cs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro fs u mu other same
    exact unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) other native (tail:=[]) (tail':=[]) (by simpa using same.trans choices.symm)

/-- Starting with actual report headers and true sorted task operands, the three
stages have a unique run for the supplied guess string. The final RAM retains
the full cube operands at the original addresses. -/
theorem run {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
    (bank : Bank w) (m : Memory w) (original : CubePacket.Prepared Y pub m)
    (ptr : (pub 0).val=reports.frame) (seed : reports.Seed rows.length (readings m))
    (frame : reports.frame+92 < 2^w) (control : reports.control+27 < 2^w) (headers : reports.headers+6*rows.length < 2^w)
    (inputs : Reports.Inputs reports w rows reports.headers (readings m))
    (fields : tasks.Fields (Reports.image reports rows (readings m)))
    (room : tasks.Room (Reports.image reports rows (readings m)) w)
    (launch : ∀ mt : Memory w, readings mt=tasks.published (Reports.image reports rows (readings m)) →
      Launch pub tasks supp count controls mt) :
    ∃ es t mt, Runs pub mac prepareTasks bank m es t mt ∧
      es.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits ∧
      traceCost es ≤ Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
        tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count ∧
      CubePacket.Prepared Y pub mt ∧
      ∀ fs u mu, Runs pub mac prepareTasks bank m fs u mu → fs.flatMap TeamRAM.Event.choices=rows.flatMap Reports.Row.bits →
        fs=es ∧ u=t ∧ mu=mt := by
  obtain ⟨es,t,mt,run,choices,cost,held,_,unique⟩ := run_image pub mac Y reports rows tasks supp count controls
    placed bank m original ptr seed frame control headers inputs fields room launch
  exact ⟨es,t,mt,run,choices,cost,held,unique⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorProgramNative
section
/-! # Bounded native paths of the closed positive field evaluator

The preparatory paths run the actual pin, profile, layout, transmission, host
and report code. After each of those paths, the signed validator, scalar
readback and cube calls use the resulting shared memory and remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical

variable {dim b h K d w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry dim b h K d → F)

/-- Source stages before the final typed task builder in the actual positive table. -/
noncomputable def preparationStages : List Code :=
  [preparePins, Evaluator.epochPlacement,
    .block [Packing.Directory.ISA.program,Evaluator.scheduleGroups dim (selectorWidth dim K h),Evaluator.route], openCells table]

/-- The exact preparatory source instructions up to the first cell call. -/
noncomputable def preparation : Code := (preparationStages table).foldr Code.seq prepareTasks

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

/-- Each genuine bounded path of the closed positive-tag program corresponds to
one original preparation path and one original return of its field routines.
The emitted path retains the exact chronological tape and the product of the
two real field weights, including signed and field zero. -/
theorem program_positiveEquiv :
    ∃ E : (Σ x : Prefix, Evaluator.BoundedReturns privateReturns pub mac x.val.val.2.1 x.val.val.2.2
        (remaining-traceCost x.val.val.1) burst clock) ≃ NativePath M ticks burst clock, ∀ p,
      (E p).val = Evaluator.dispatchPrefix f mb pre hs ++ (p.1.val.val.1++p.2.val.val.1) ∧
      weight pub clib cret cfuel (program table) bank (E p).val =
        weight pub clib cret cfuel (preparation table) startBank p.1.val.val.1 *
          weight pub clib cret cfuel privateReturns p.1.val.val.2.1 p.2.val.val.1 := by
  obtain ⟨whole,hw⟩ := positive_weightedBodyEquiv pub clib cret cfuel (positive table) fields f bank
    startup header stable high (positive_returns table) ticks burst clock fit
  let join := chargedSeqEquiv pub (preparation table) privateReturns startBank mb remaining burst clock mac
  let bracket := reassociateEquiv pub mac (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock
  let internal := join.trans bracket.symm
  refine ⟨internal.trans whole,?_⟩
  rintro ⟨x,y⟩
  let path := internal ⟨x,y⟩
  have both := hw path
  refine ⟨both.1,both.2.trans ?_⟩
  exact (reassociate_weight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns path.val.property).trans
    (weight_seq pub clib cret cfuel x.val.property y.val.property)

/-- The actual closed program on its positive physical tag. For every original
preparation path the cube operands reside in protected ranges at its exit,
and the evaluator preserves them across the sparse validator and report calls.
The final factor uses the very same cube table embedded in the code. -/
theorem program_positive_prepared (wide : 2*Fintype.card F<w) (privateFit : 2*Fintype.card F<cfuel)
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
          weight pub clib cret cfuel (preparation table) startBank x.val.val.1 *
            (((((localFrame.ownedRows mem 0 localFrame.count).map (fun i => ((X x).cells i).weight)).prod : ℤ) : F) *
              (X x).outputs.prod * ∏ i, table (((Y x).visits i).entry (Y x).demand)) := by
  intro X Y prepared
  apply (positive_native_sum pub clib cret cfuel (positive table) fields f bank startup header stable high
    (positive_returns table) ticks burst clock fit).trans
  apply (reassociate_boundedWeight pub clib cret cfuel (preparationStages table) prepareTasks privateReturns startBank mb remaining burst clock).trans
  apply (boundedWeight_seq pub clib (preparation table) privateReturns startBank mb remaining burst clock cret cfuel).trans
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨cells,cube,ranges,deck,time⟩ := prepared x
  have afterCalls := CubePacket.Prepared.post (X x) cells (Y x) cube ranges
  have suffix := CellsCube.bounded_prepared (X x) (Y x) pub x.val.val.2.1 x.val.val.2.2 N _ _ _ cells afterCalls
    wide privateFit oneWord time words choices
  apply congrArg (weight pub clib cret cfuel (preparation table) startBank x.val.val.1 * ·)
  simpa only [privateReturns,CellsCube.code,CubePacket.Inputs.scalar,deck] using suffix

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskCubeChoices
section
/-! # Exact report tapes of the complete physical task preparation

Every report bit string of the public length yields one complete preparatory
history. Every actual returning history yields its own unique bit string and
the same protected cube operands, including at an empty report directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement DiagonalResidueRAM
open private shape rebit_inputs bits_rebit shape_ticks from OAI.Fused.B0378x0

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (Y : CubePacket.Inputs n b h K s F) (reports : Reports.Layout) (rows : List Reports.Row)
variable (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ)

/-- The complete true guess stream for one native owned-report directory. -/
abbrev ReportTape (rows : List Reports.Row) := {bs : List Bool // bs.length=Reports.capacity rows}

omit [Fintype F] in
/-- Replacing report values by any stream of the genuine public length preserves
the addresses, stored lengths, and all patch separations. -/
theorem Placement.rebit {packet cell deck stop : ℕ}
    (placed : Placement pub Y reports rows tasks supp count packet cell deck stop) (t : ReportTape rows) :
    Placement pub Y reports (Reports.rebit rows t.val) tasks supp count packet cell deck stop := by
  refine ⟨placed.frame,placed.ordered,placed.operands,placed.reportCounts,?_,placed.outputs,placed.patch⟩
  intro r hr
  obtain ⟨j,eq⟩ := List.get_of_mem hr
  let k : Fin rows.length := Fin.cast (Reports.rebit_length rows t.val) j
  obtain ⟨_,base,can,len⟩ := shape rows t.val t.property.symm.le k
  have old := placed.reportBits (rows.get k) (List.get_mem rows k)
  rw [← eq]
  change cell ≤ (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical ∧
    (Reports.rebit rows t.val)[k.val].base+(Reports.rebit rows t.val)[k.val].canonical+(Reports.rebit rows t.val)[k.val].bits.length ≤ deck
  simpa only [← base,← can,← len,Reports.Row.start,List.get_eq_getElem,Fin.getElem_fin] using old

variable (bank : Bank w) (m : Memory w)

/-- Source headers, arithmetic bounds and true supplemental sources before
executing any particular report choices. -/
structure Setup (pub : Arg → Word w) (m : Memory w) (reports : Reports.Layout) (rows : List Reports.Row)
    (tasks : TypedTaskBuilder.Layout) (supp : ℕ → Batch.Cell) (count controls : ℕ) : Prop where
  ptr : (pub 0).val=reports.frame
  seed : reports.Seed rows.length (readings m)
  frame : reports.frame+92 < 2^w
  control : reports.control+27 < 2^w
  endHeaders : reports.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (reports.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits reports w (reports.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside reports (reports.headers+6*j.val+k.val)
  typed : ∀ t : ReportTape rows, let first := Reports.image reports (Reports.rebit rows t.val) (readings m)
    tasks.Fields first ∧ tasks.Room first w ∧ ∀ mt : Memory w, readings mt=tasks.published first → Launch pub tasks supp count controls mt

variable (start : Setup pub m reports rows tasks supp count controls)
local notation "Hist" => Evaluator.Returns prepareTasks pub mac bank m

include start in
/-- Every returning task program has the declared number of guesses, regardless
of their values or the recorded register and memory endpoint. -/
theorem choices_length (x : Hist) : (x.val.1.flatMap TeamRAM.Event.choices).length=Reports.capacity rows := by
  obtain ⟨u,mu,as,bs,eq,first,tail⟩ := Runs.seq_iff.mp x.property
  have read := Reports.prepare_cover pub mac bank m reports rows start.ptr start.seed start.frame start.control start.endHeaders
    start.headers start.rooms start.apart first
  have clean := tail.unsigned_events (by decide : (Code.seq TypedTaskBuilder.program Batch.entry).unsigned=true)
  rw [eq,List.flatMap_append,List.flatMap_eq_nil_iff.mpr (fun e he => (clean e he).1),List.append_nil]
  exact read.1

variable {packet cell deck stop : ℕ} (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)
variable (original : CubePacket.Prepared Y pub m)

local notation "ticks" => Reports.setup.slots+Reports.ticks rows+TypedTaskBuilder.setup.slots+
  tasks.cells*(TypedTaskBuilder.body.slots+1)+19+62*count

include start placed original in
/-- The observed flattened report tape is a bijection, and every actual
preparation endpoint satisfies the cube lookup and the native clock. -/
theorem return_equiv :
    ∃ E : Hist ≃ ReportTape rows, ∀ x : Hist, (E x).val=x.val.1.flatMap TeamRAM.Event.choices ∧
      CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
  let read (x : Hist) : ReportTape rows := ⟨_,choices_length pub mac reports rows tasks supp count controls bank m start x⟩
  have inject : Function.Injective read := by
    intro x y eq
    have tapes : x.val.1.flatMap TeamRAM.Event.choices=y.val.1.flatMap TeamRAM.Event.choices := congrArg Subtype.val eq
    obtain ⟨h1,h2,h3⟩ := unique_returns (c:=prepareTasks) (prepareTasks.program_tag_native (by decide)) x.property y.property
      (tail:=[]) (tail':=[]) (by simpa using tapes)
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
  have existsRun (t : ReportTape rows) : ∃ x : Hist, read x=t ∧ CubePacket.Prepared Y pub x.val.2.2 ∧ traceCost x.val.1 ≤ ticks := by
    obtain ⟨fields,room,launch⟩ := start.typed t
    have data := rebit_inputs reports reports.headers rows (readings m) t.val t.property.symm.le start.headers start.rooms start.apart
    obtain ⟨es,z,mz,r,bs,hc,cube,_⟩ := run pub mac Y reports (Reports.rebit rows t.val) tasks supp count controls
      (placed.rebit pub Y reports rows tasks supp count t) bank m original start.ptr
      ((Reports.rebit_length rows t.val) ▸ start.seed) start.frame start.control
      ((Reports.rebit_length rows t.val) ▸ start.endHeaders) data fields room launch
    refine ⟨⟨⟨es,z,mz⟩,r⟩,Subtype.ext ?_,cube,?_⟩
    · change es.flatMap TeamRAM.Event.choices=t.val
      rw [bs,bits_rebit,List.take_of_length_le t.property.le]
    · simpa only [shape_ticks t.property.symm.le] using hc
  refine ⟨Equiv.ofBijective read ⟨inject,fun t => (existsRun t).imp (fun _ h => h.1)⟩,fun x => ⟨rfl,?_⟩⟩
  obtain ⟨y,same,done⟩ := existsRun (read x)
  exact inject same ▸ done

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskMatrices
section
/-! # Real preparatory report tapes indexed by finite scalar matrices

Every owned cell supplies all field-label digits in the bit-major order
read by the actual scalar routine. Splitting at the stored cell lengths
identifies this family of matrices with the full native report tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open FiniteScalarRounds
open private shape bits_rebit capacity_cons from OAI.Fused.B0378x0

variable (F : Type*) [Fintype F] (d : ℕ)

/-- A bit for every owned row, field label and binary place. -/
abbrev Matrices (rows : List Reports.Row) := Fin rows.length → Index F → Fin d → Bool

private def encodeRows (rows : List Reports.Row) (c : Matrices F d rows) : List Bool :=
  (List.ofFn fun i => stream F (c i)).flatten

private theorem fields_read (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : ∀ i : Fin rows.length,
      ((Reports.rebit rows (encodeRows F d rows c))[i.val]'(by simp)).bits = stream F (c i) := by
  induction rows with
  | nil => exact fun i => Fin.elim0 i
  | cons r rs ih =>
    let rest : Matrices F d rs := fun j => c j.succ
    have head : r.bits.length=(stream F (c 0)).length := (sized 0).trans (stream_length F (c 0)).symm
    have code : encodeRows F d (r::rs) c=stream F (c 0) ++ encodeRows F d rs rest := by
      unfold encodeRows
      rw [List.ofFn_succ,List.flatten_cons]
    have tail := ih (fun i => sized i.succ) rest
    intro i
    rw [code]
    simp only [Reports.rebit,head,List.take_left,List.drop_left]
    exact Fin.cases rfl (fun j => tail j) i

private theorem encode_length (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : (encodeRows F d rows c).length=Reports.capacity rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have head := sized 0
    have rest := ih (fun i => sized i.succ) (fun j => c j.succ)
    change r.bits.length = d*Fintype.card F at head
    rw [capacity_cons]
    unfold encodeRows
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,stream_length,head]
    exact congrArg (d*Fintype.card F+·) rest

/-- Every tuple of field report matrices has one chronological tape and every
legal tape comes from exactly one such tuple. -/
noncomputable def matrixEquiv (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) :
    Matrices F d rows ≃ ReportTape rows := by
  let pack (c : Matrices F d rows) : ReportTape rows := ⟨encodeRows F d rows c,encode_length F d rows sized c⟩
  apply Equiv.ofBijective pack
  constructor
  · intro a b same
    have bits : encodeRows F d rows a=encodeRows F d rows b := congrArg Subtype.val same
    funext i
    have w := fields_read F d rows sized a i
    rw [bits,fields_read F d rows sized b i] at w
    obtain ⟨c,_,unique⟩ := Reports.decode_unique F d (stream F (a i)) (stream_length ..)
    exact (unique _ rfl).trans (unique _ w).symm
  · intro bs
    let source := Reports.rebit rows bs.val
    have len : source.length=rows.length := Reports.rebit_length ..
    let values (i : Fin rows.length) := (source[i.val]'(by rw [len]; exact i.isLt)).bits
    have right (i : Fin rows.length) : (values i).length=d*Fintype.card F :=
      (shape rows bs.val bs.property.symm.le i).2.2.2.symm.trans (sized i)
    let c : Matrices F d rows := fun i => (Reports.decode_unique F d (values i) (right i)).exists.choose
    have live (i : Fin rows.length) : stream F (c i)=values i := (Reports.decode_unique F d (values i) (right i)).exists.choose_spec
    refine ⟨c,Subtype.ext ?_⟩
    change (List.ofFn fun i => stream F (c i)).flatten=bs.val
    have maps : (List.ofFn values)=source.map Reports.Row.bits := by
      apply List.ext_getElem (by simp [len])
      intro j hj hk
      simp only [List.getElem_ofFn,List.getElem_map,values]
    simp_rw [live]
    rw [maps,← List.flatMap_def,show source=Reports.rebit rows bs.val from rfl,bits_rebit,List.take_of_length_le bs.property.le]

/-- Reading the corresponding row in the physical tape recovers the supplied
matrix in the exact order seen by the scalar routine. -/
theorem matrixEquiv_read (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) (c : Matrices F d rows) (i : Fin rows.length) :
    ((Reports.rebit rows (matrixEquiv F d rows sized c).val)[i.val]'(by simp)).bits=stream F (c i) :=
  fields_read F d rows sized c i

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorTaskOutput
section
/-! # The exact intermediate RAM of every returned finite report history

Each actual task return came from a published seven-word task table on its
own observed scalar-report bits. The supplemental splice writes the final
RAM from that specific table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical
open private rebit_inputs bits_rebit from OAI.Fused.B0378x0

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
  (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (Y : CubePacket.Inputs n b h K s F)
  (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
  (supp : ℕ → Batch.Cell) (count controls : ℕ) (bank : Bank w) (mem : Memory w)
  (start : Setup pub mem report rows tasks supp count controls)
  {packet cell deck stop : ℕ} (placed : Placement pub Y report rows tasks supp count packet cell deck stop)
  (original : CubePacket.Prepared Y pub mem)

include start placed original in
/-- Reconstruction from any native return of the report, task writer and splice.
The recovered prefix and its published data are at the real cutoff immediately
before that splice. -/
theorem return_image (x : Evaluator.Returns prepareTasks pub mac bank mem) :
    let stream := x.val.1.flatMap TeamRAM.Event.choices
    ∃ middle : Memory w, readings middle=tasks.published (Reports.image report (Reports.rebit rows stream) (readings mem)) ∧
      x.val.2.2=Batch.written middle supp count := by
  let tape : ReportTape rows := ⟨_,choices_length pub mac report rows tasks supp count controls bank mem start x⟩
  obtain ⟨fields,room,launch⟩ := start.typed tape
  have inputs := rebit_inputs report report.headers rows (readings mem) tape.val tape.property.symm.le start.headers start.rooms start.apart
  obtain ⟨_,_,_,_,_,_,_,⟨middle,image,writes⟩,unique⟩ := run_image pub mac Y report (Reports.rebit rows tape.val)
    tasks supp count controls (placed.rebit pub Y report rows tasks supp count tape) bank mem original start.ptr
    ((Reports.rebit_length rows tape.val) ▸ start.seed) start.frame start.control
    ((Reports.rebit_length rows tape.val) ▸ start.endHeaders) inputs fields room launch
  have same : x.val.1.flatMap TeamRAM.Event.choices=(Reports.rebit rows tape.val).flatMap Reports.Row.bits := by
    rw [bits_rebit,List.take_of_length_le tape.property.le]
  exact ⟨middle,image,(unique _ _ _ x.property same).2.2.trans writes⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI
end
