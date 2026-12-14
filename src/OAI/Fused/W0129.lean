-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0111
import OAI.Fused.W0056
import OAI.Fused.W0112
import OAI.Fused.W0086
import OAI.Fused.W0102
import OAI.Fused.W0034b
import OAI.Computability.BorderVNP.PackedFrozenScheduledRange
import OAI.Fused.W0085
import OAI.Fused.W0108
import OAI.Fused.W0067a
import OAI.Fused.W0122
import OAI.Fused.W0113
import OAI.Fused.W0007
import OAI.Fused.W0040

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedEmit
section
/-! # The complete native record kernel for an inner shortening node

All pins, clipping and count circuits, shared endpoint fields, old record
rekeying and fresh row writers are fixed by the schedule and node before
the selected children or histogram are known.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "ports" => (header.nested k V i.val).parallel k (V i.val)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- Projection of the true old child geometry, before any histogram. -/
def geoPin (z : Fin k × geo i.val) : input := .inl (z.1,.inl (.inl z.2))

/-- The complete shared prepared context used by the record emitters. -/
noncomputable def sourceWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input ctx :=
  Shared.source (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next

/-- The merged old site rectangle is a literal initial interval of the current physical sites. -/
theorem rawFit {D m old seeds output w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (rect : output = siteCapacity e old seeds) (fit : output ≤ 2^w) : old ≤ 2^w :=
  (Nat.le_add_right old (seeds*Fintype.card (TemplateSite e))).trans (rect.symm.le.trans fit)

/-- The true old work width or complete staged extent at the flattened child row. -/
noncomputable def oldWord (extent : Bool) : Fin (k*V i.val) → Fin w → ctx :=
  fun row j =>
    let a := finProdFinEquiv.symm row
    Shared.input (.inl (a.1,.inl (.inr (a.2,extent,j))))

/-- The exposed selected populations and the checked histogram digits drive the one fixed pass. -/
noncomputable def operands := selectedPass e (O) (Shared.selected (X := input) (Z := ww (i.val+1)) (rows := k*E i.val) (w := w))
  (fun a u j => Shared.input (.inr (a,u,j))) hm

/-- Every old local record is routed from its genuine child tape and old physical owner key. -/
noncomputable def carry : Frame ctx (FrozenTape.Pins (Fin k × S.Rows) (Fin k × S.Payload) w) :=
  let fit := rawFit e (rect i) (fits i)
  carryFrame ((Nat.le_mul_of_pos_left _ hk).trans fit) fit (fun z => Shared.input (.inl (z.1,.inr z.2)))

/-- The old widths are masked by measured occupancy and the fixed ports use their true grouped headers. -/
noncomputable def oldFields : Fields (k*V i.val) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx := OldFields.fields
  (mapColumns (Shared.operand (X := input) (Z := ww (i.val+1))) (O).col)
  (rawFit e (rect i) (fits i)) (ports).host (ports).width

/-- Select the actually returned geometry or the shared constant bit. -/
def resultPin : ((geo (i.val+1)) ⊕ Bool) → ctx := Sum.elim (Shared.widths ∘ Sum.inl) Shared.literal

/-- Successor incidence fields in the exact fixed site/cable rectangles. -/
noncomputable def newFields : Fields (siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (edgeCapacity e (k*E i.val) (Fintype.card (A i))) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx :=
  let pin := fun z : Shortening.PublicEndpoints.Inputs
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : geo (i.val+1))
  @Ports.sharedResultFields (Parallel.nestedCapacity k np (i.val+1)) (V (i.val+1)) (E (i.val+1))
    (siteCapacity e (k*V i.val) (Fintype.card (A i))) (edgeCapacity e (k*E i.val) (Fintype.card (A i))) w
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (geo (i.val+1)) ctx ports (fits i) pin (rect i) (edgeRect i) (resultPin r i S)

/-- Actual output-present wire for each slot of the static sewn cable rectangle. -/
noncomputable def newOccupied (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) : ctx :=
  let row : Fin (E (i.val+1)) := Fin.cast (edgeRect i).symm a
  let pin : geo (i.val+1) := Sum.inl row
  let get : ((geo (i.val+1)) ⊕ Bool) → ctx := resultPin r i S
  get (Sum.inl pin)

/-- Static membership of a grouped exterior port in the occupied physical directory. -/
noncomputable def portUsed (u : Fin (Parallel.nestedCapacity k np (i.val+1))) :=
  decide (u ∈ Set.range (Parallel.nestedPorts k leaf (i.val+1)))

/-- Select the scheduled output coordinates using the native frame's existing finite enumeration. -/
noncomputable def keepPins {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old) : @Frame I New fi fn := @Frame.select I Old New fi fo fn f wire

/-- The four actual chronological record writers operating on one prepared assignment. -/
noncomputable def emit : Frame ctx (FrozenTape.Pins
    (ProgramSchemas.innerRound path last high k E np w i S).Rows (ProgramSchemas.innerRound path last high k E np w i S).Payload w) :=
  let raw := FrozenTape.Node.frame (D := D) (m := m) (s := k*V i.val) (old := k*E i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) (C := 1) (C' := siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (d := w) (d' := w) (k := 0) (k' := w) (w := w) («A» := A i) (σ := ctx)
    (R := Fin k × S.Rows) (B := Fin k × S.Payload) e (0,false) hm (r.directorySeed i).toEmbedding (carry r i S rect fits)
    (oldFields r i S header rect fits) (Views.literalFields (newFields r i S header rect edgeRect fits) Shared.literal)
    (operands r i S hm).cut (operands r i S hm).counts (oldWord r i S false) (oldWord r i S true)
    (Shared.selected ∘ (O).col.occupied) (portUsed (k := k) i leaf) (newOccupied r i S edgeRect)
  keepPins raw (fun z => z)


/-- Full checked inner step, including every saved public geometry/work bit, all frozen
record bits and the very same bank acceptance flag. -/
noncomputable def nodeWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  Shared.install (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next (emit r i S header leaf rect edgeRect fits hm)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedEmitReadback
section
/-! # Gate count and bit values under reindexing of the frozen node's output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open VPVNP.VerifierNetwork

variable {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old)

/-- Selecting the chronological format's output wires preserves the gate count. -/
@[simp] theorem keepPins_size : @Frame.size I New fi fn (keepPins f wire) = @Frame.size I Old fi fo f :=
  @Frame.select_size I Old New fi fo fn f wire

/-- The selected wire is the computed bit of the actual emitter, using its source enumeration. -/
theorem keepPins_eval (x : I → Bool) :
    @Frame.eval I New fi fn (keepPins f wire) x = (@Frame.eval I Old fi fo f x) ∘ wire :=
  funext (@Frame.select_eval I Old New fi fo fn f wire x)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedReady
section
/-! # The actual selected population rows at the common static seed and old-slot types -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.StaticRows DirectoryCircuit

variable {D m rows V seeds n' b w : ℕ} {K : Type*} [Field K] {P A σ : Type} {bits : P → ℕ}
    (e : PaidIdentity K D m) (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)
    (code : A ↪ Fin (2^b)) (seed : A ≃ Fin seeds) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (orient : p.layout.Edge → Bool)
    (sites : p.layout.Site ↪ Fin V) (slot : p.layout.Edge ↪ Fin rows) (x : σ → Bool)

/-- Changing only the type-level seed count keeps all actual measured fields,
including the pointer to the chosen dummy site at every vacant candidate. -/
theorem ready_reseed (h : seeds = n')
    (source : ∃ dummy, Ready e pop col code seed p bin orient sites slot dummy x) :
    ∃ dummy, Ready e pop col code (seed.trans (finCongr h)) p bin orient sites slot dummy x := by
  cases h
  exact source

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows Shortening.PublicDenseReceipt
open Epoch Epoch.Round Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m b k last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    {σ : Type} (select : (r.operands i).Pin → σ) (x : σ → Bool)

local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "source" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2)

set_option backward.isDefEq.respectTransparency false in
/-- The retained selected rows are ready for the literal shared source, using
the same stage-wide seed ordering as the public work and tape circuits. -/
theorem frozen_ready (read : x ∘ select = (O).frame.eval words) :
    (st).perm = (O).perm ∧ ∃ dummy,
      Ready e (mapPins select (O).pop) (mapColumns select (O).col) (O).code (r.directorySeed i)
        source (st).bin (st).positive site slot dummy x := by
  have stage := r.operand_read i c
  refine ⟨stage.1,?_⟩
  have sizes : r.seedCount i = Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
      (path.asPath.depth last high (i.val+1))) := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (r.seedCode i)).symm
  have sr := ready_reseed e (O).pop (O).col (O).code (r.seedCode i) source (st).bin (st).positive
    site (parallelName fun j => (c j).val.names.cables) ((O).frame.eval words) sizes stage.2
  have ids : parallelName (fun j => (c j).val.names.cables) = slot :=
    DFunLike.ext _ _ fun z => Fin.ext ((r.installed i c).slots z).symm
  rw [ids,← read] at sr
  obtain ⟨dummy,ready⟩ := sr
  exact ⟨dummy,ready_map e select (O).pop (O).col (O).code (r.directorySeed i) source (st).bin (st).positive
    site slot dummy x ready⟩

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenFixedInstall
section
/-! # The fixed schedule's cable rectangle installs the attained private program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (port : P ↪ Fin np)
    (names : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)) → ℕ)
    (position : e.Entry → ℕ) (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    {R B : Type*} (S : Schema R B) {d : ℕ} (out : FrozenTape.Pins R B d → Bool)

local notation3 (prettyPrint := false) "A" => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout (st).slot
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "port₁" => Parallel.nestedPorts k port (i.val+1)
local notation3 (prettyPrint := false) "edge" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q oldID (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "physical" => r.resultCableRows i c q

set_option backward.isDefEq.respectTransparency false in
/-- The one physical kernel may use the fixed edge capacity throughout. Its site
and cable numbers still install the true saved private programs. -/
theorem fixed_installed_tape (sv : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card A))
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card A))
    (img : S.Image out ((site).trans Fin.valEmbedding)
      (roundSites e (st).input (st).label (st).perm (st).orient (0,false) q (names i) position site physical port₁
        (fun z => (old z.1 z.2).program)
        (fun v => Layer.orderedCuts (st).input oldID port₁ v e (st).label (st).perm (names i) (st).orient (0,false) q physical))) :
    S.Image out ((r.program.advance i c q).val.names.sites.trans Fin.valEmbedding)
      (fun v => (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows port names) position i c q old v).program) := by
  apply r.installed_tape i c q port names position old S out sv se
  exact round_image_cast e (st).input (st).label (st).perm (st).orient (0,false) q site site physical edge
    oldID port₁ (names i) position (fun z => (old z.1 z.2).program) S out rfl
    (congrArg (fun z => edgeCapacity e z (Fintype.card A)) (r.installed i c).capacity.symm)
    (fun _ => rfl) (fun _ => rfl) img

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNodeSchedule
section
/-! # Immutable record writers on the selected physical history

Each writer is the same carry, clipped-band, histogram, birth and hook frame
used by the public history semantics. Its inputs are aliases for the selected
source operands, the histogram digits, the saved cable directory and the
child's immutable records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Local gate bound for the immutable writer at a particular scheduled node.
The carry uses its physical child and joined site addresses. The compiled
operand passes are shared by all counts, saved programs and valuations. -/
def NodeWork (hm : 0 < m) (start t : ℕ) (i : Fin S.rounds) (base L C p : ℕ) : Prop :=
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let w := 60*L
  ∀ (I A σ : Type) [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
    O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
    ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
    let pass := selectedPass e O selectPin guess hm
    ∀ (R B : Type) [Fintype R] [Fintype B], Fintype.card R ≤ priorSlots S start base t i →
      ∀ (oldRoom : shape.sites ≤ 2^w) (joinRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins R B w → σ) (seed : A ≃ Fin nSeeds)
        {cells cells' cellWidth cellWidth' : ℕ} (oldF : Fields old.sites old.edges np cells w cellWidth w σ)
        (newF : Fields (siteCapacity e old.sites nSeeds) (edgeCapacity e old.edges nSeeds) np cells' w cellWidth' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ)
        (ports : Fin np → Bool) (successor : Fin (edgeCapacity e old.edges nSeeds) → σ),
        (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
          oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤ rowWork C V L p old

/-- All immutable record writers satisfy the same rectangle estimate. The
constant and degree precede every input length, processor count and chosen
stage. Earlier row slots include both subdivision and all inner rounds. -/
theorem eventually_frozen_node_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ i : Fin S.rounds, NodeWork S hm start t i base (logWidth r n) C p := by
  let G := passCoefficient e hm
  let p := passDegree e hm
  obtain ⟨H,carry⟩ := eventually_carry_cost S s C₀
  let z := writerWidth S
  let bank := Node.nodeCoefficient e (0,false)
  let factor := sewFactor e (bins S)
  let C := H+2*((bins S+2)*G*z^p)+bank*factor*(z+1)^3
  let exp := max 4 p
  refine ⟨C,exp,?_⟩
  filter_upwards [carry,eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n bound ranges hn
  intro r hr start base hb t ht i
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let L := logWidth r n
  let w := 60*L
  intro I A σ _ _ _ O key selectPin guess pass R B _ _ cardR oldRoom joinRoom childPin seed cells cells' cw cw' oldF newF work extent occupied ports successor
  have rdy := (ranges r hr).2 t ht i
  obtain ⟨hZ,word,sort,terms,after⟩ := writer_ranges S rdy hn hr
  have seedCard : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
  have source : pass.cut.size+pass.counts.size ≤ (old.edges+nSeeds+1)*G*(z*L)^p := by
    rw [←seedCard]
    exact selectedPass_size e O selectPin guess hm hZ (by rw [key,seedCard]; exact sort) terms
  have carryCost := (carryFrame_size oldRoom joinRoom childPin).trans (bound r hr base hb t ht i _ cardR)
  have portsFit : np ≤ old.sites := by
    change S.fanIn^(i.val+1)*_ ≤ S.fanIn*shape.sites
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t i)
  let next := old.sew e nSeeds
  have after' : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ z*L := by
    rw [before_next] at after
    exact after
  have raw := Node.frame_cubic e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
    oldF newF pass.cut pass.counts work extent occupied ports successor portsFit ⟨word,word,word,after'⟩
  have hL : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have seedSize := (ranges r hr).1 t i
  change nSeeds ≤ V*bins S at seedSize
  have rows : old.edges+nSeeds+1 ≤ (bins S+2)*old.volume V := by
    unfold Shape.volume
    nlinarith only [seedSize,Nat.zero_le ((bins S)*(old.sites+old.edges+1))]
  have sewn : next.sites+next.edges+1 ≤ factor*old.volume V :=
    (show next.sites+next.edges+1 ≤ next.volume V by unfold Shape.volume; omega).trans (Shape.sew_volume e old _ _ _ seedSize)
  have wl : z*L+1 ≤ (z+1)*L := by nlinarith only [hL]
  have scale (j : ℕ) (hj : j ≤ exp) := Nat.pow_le_pow_right hL hj
  have cuts := source.trans (Nat.mul_le_mul_right ((z*L)^p) (Nat.mul_le_mul_right G rows))
  have twice : 2*pass.cut.size+2*pass.counts.size ≤ 2*((bins S+2)*old.volume V*G*(z*L)^p) := by omega
  apply raw.trans
  change _ ≤ C*old.volume V*L^exp
  calc
    _ ≤ H*old.volume V*L^4 + 2*((bins S+2)*old.volume V*G*(z*L)^p) + bank*(factor*old.volume V)*((z+1)*L)^3 := by
      rw [Nat.add_assoc (carryFrame oldRoom joinRoom childPin).size]
      exact Nat.add_le_add (Nat.add_le_add carryCost twice) (Nat.mul_le_mul (Nat.mul_le_mul_left bank sewn) (Nat.pow_le_pow_left wl _))
    _ = H*old.volume V*L^4 + 2*((bins S+2)*G*z^p)*old.volume V*L^p + bank*factor*(z+1)^3*old.volume V*L^3 := by rw [mul_pow]; ring
    _ ≤ H*old.volume V*L^exp + 2*((bins S+2)*G*z^p)*old.volume V*L^exp + bank*factor*(z+1)^3*old.volume V*L^exp := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (scale 4 (le_max_left ..))) (Nat.mul_le_mul_left _ (scale p (le_max_right ..)))) (Nat.mul_le_mul_left _ (scale 3 (by dsimp only [exp]; omega)))
    _ = _ := by dsimp only [C]; ring

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTreeWork
section
/-! # Gate budget for the complete tree of immutable command writers

The old-source mask and the selected tape writer run beside the real
width-augmented successor. All previous records use the actual selected
format's row count. The total estimate charges every occurrence of these
frames in the rooted tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

omit [NeZero D] in
/-- The old presence mask, two literals, and the immutable writer fit one public
rectangle bound. Geometry and its width extension are charged separately by
the sizes of the two source frames appearing in this very circuit. -/
theorem Shared.install_rowWork {M V L C p : ℕ} (shape : Shape) (rows : M ≤ shape.edges) (hL : 1≤L)
    {Input MeasuredInput A Widths Tape : Type} [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] [Fintype Tape]
    (O : Operands MeasuredInput A D M (60*L)) (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))
    (emit : Frame (Shared.Context Input O.Pin Widths M (60*L)) Tape) (bound : emit.size ≤ rowWork C V L p shape) :
    (Shared.install O fromGeo next emit).size ≤ O.frame.size+next.size+rowWork (C+186) V L (max 1 p) shape := by
  let v := shape.volume V
  have v₁ : 1 ≤ v := by unfold v Shape.volume; omega
  have e' : M ≤ v := rows.trans (by unfold v Shape.volume; omega)
  have unit : 1 ≤ v*L := Nat.mul_pos v₁ hL
  have mask : (M*(60*L)+2)*3 ≤ 186*v*L := by nlinarith only [unit,Nat.mul_le_mul_right L e']
  have h₁ : L ≤ L^(max 1 p) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (le_max_left 1 p)
  have hp := Nat.pow_le_pow_right hL (le_max_right 1 p)
  have both : (M*(60*L)+2)*3 + emit.size ≤ rowWork (C+186) V L (max 1 p) shape :=
    (Nat.add_le_add mask bound).trans ((Nat.add_le_add (Nat.mul_le_mul_left (186*v) h₁)
      (Nat.mul_le_mul_left (C*v) hp)).trans_eq (by unfold rowWork; dsimp only [v]; ring))
  have total := Shared.install_size O fromGeo next emit
  omega

/-- Price the selected writer on any prior format that fits the scheduled
row slots, with the actual seed and port types carried through their
cardinality equalities. -/
theorem NodeWork.on_rows {hm : 0 < m} {start baseRows t L C p : ℕ} {i : Fin S.rounds}
    (prior : Format) (rows : Fintype.card prior.Rows ≤ priorSlots S start baseRows t i)
    (bound : NodeWork S hm start t i baseRows L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  intro old w lev I A σ _ _ _ O key selectPin guess pass s np seedSize numPorts
  subst s; subst np
  intro seed oldRoom newRoom childPin cells cells' cw cw' oldF newF work extent occupied ports successor
  exact bound I A σ O key selectPin guess prior.Rows prior.Payload
    rows
    oldRoom newRoom childPin seed oldF newF work extent occupied ports successor

/-- Apply the budget to the actual carried schema and true scheduled seed and
port cardinalities, allowing the address types to use their physical names. -/
theorem NodeWork.on_format {hm : 0 < m} {start t T L C p : ℕ} {i : Fin S.rounds}
    (base : Format) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (bound : NodeWork S hm start t i (Fintype.card base.Rows) L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let prior := ProgramSchemas.stage S start w base t i
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  exact NodeWork.on_rows S (ProgramSchemas.stage S start (60*L) base t i)
    (ProgramSchemas.stage_slots S start (60*L) base deep ht i i.isLt.le).le bound

/-- The sum of the actual per-node ceilings, including the old presence mask,
is strictly below the paper's public-work exponent. The same fixed constants
bound the physical node circuits for every reached level and base format. -/
theorem eventually_frozen_tree_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs s.τ n
      let V := CoverScale.sites (Cube D) start
      let L := logWidth r n
      (∀ base ≤ C₀*physicalRows (bottom (D := D) start), ∀ t < T, ∀ i : Fin S.rounds, NodeWork S hm start t i base L C p) ∧
      (treeWork S.fanIn S.rounds T (fun t i => rowWork (C+186) V L (max 1 p) ((before S start t i).parallel S.fanIn)):ℝ)
        < r*(n:ℝ)^(915/1000:ℝ) := by
  obtain ⟨C,p,localWork⟩ := eventually_frozen_node_work S hm s C₀
  obtain ⟨ω,hω,tree⟩ := eventually_treeWork S s (C+186) (max 1 p)
  refine ⟨C,p,ω,hω,?_⟩
  filter_upwards [localWork,tree,eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n local' total ranges
  intro r hr hrmax start T V L
  exact ⟨local' r hr,total r hr hrmax (ranges r hr).1 _ (fun _ _ => le_rfl)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedCarry
section
/-! # Uniform cost of the literal carried-tape circuit of a selected round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- At every selected subround the actual finite schema's row count pays
for the literal fixed carry circuit used by the named saved-directory proof.
The one coefficient is chosen before the input, parallelism and base format. -/
theorem eventually_stage_carry {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D := D) start) →
      S.floor+1+S.drop*(epochs s.τ n) ≤ start →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        let fmt := stage S start w base t j
        ∀ {σ : Type*} [Fintype σ] (oldRoom : shape.sites ≤ 2^w) (newRoom : S.fanIn*shape.sites ≤ 2^w)
          (childPin : Fin S.fanIn × Pins fmt.Rows fmt.Payload w → σ),
          (carryFrame oldRoom newRoom childPin).size ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S s C₀
  refine ⟨C,?_⟩
  filter_upwards [hC] with n budget
  intro r hr start V w base small deep t ht j shape fmt σ inst oldRoom newRoom childPin
  apply (carryFrame_size oldRoom newRoom childPin).trans
  apply budget r hr (Fintype.card base.Rows) small t ht j
  exact (stage_slots S start w base deep ht j j.isLt.le).le

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepCarryBudget
section
/-! # Rekeying every inherited record at the real subdivision boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover BorderVNP.Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Reserving additional physical sites only increases the cost of this concrete padded sort. -/
theorem lookupCost_mono_slots {a b : ℕ} (h : a≤b) (queries d w : ℕ) :
    lookupCost a queries d w ≤ lookupCost b queries d w := by
  let x := Nat.clog 2 (a+queries)
  let y := Nat.clog 2 (b+queries)
  have hxy : x≤y := Nat.clog_mono_right 2 (Nat.add_le_add_right h queries)
  unfold lookupCost
  change 2^x * _ ≤ 2^y * _
  gcongr

/-- For the actual old format at any outer level, all owner queries in the
input subdivision fit a fixed quartic logarithm per reserved source row.
The entire outer fan is included, even when the intermediate format has
accumulated many retired record slots. -/
theorem eventually_subdivision_carry {a x : ℕ} (scale : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      S.floor+1+S.drop*(epochs scale.τ n) ≤ start →
      ∀ t < epochs scale.τ n,
        let shape := boundaryShape S start t
        let fmt := epoch S start w base t
        EnrichedOuter.fan S * lookupCost shape.sites (Fintype.card fmt.Rows) w w ≤ rowWork C V (logWidth r n) 4 shape := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S scale C₀
  let F := S.fanIn * (2*interiors S+1)
  refine ⟨EnrichedOuter.fan S*C*F,?_⟩
  filter_upwards [hC] with n bound
  intro r hr start V w base small deep t ht shape fmt
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let sub := shape.subdivide (interiors S)
  let request := Fintype.card fmt.Rows
  have req : request ≤ priorSlots S start (Fintype.card base.Rows) t first.val := by
    change Fintype.card (epoch S start w base t).Rows ≤
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t+subdividedSlots S start t
    rw [epoch_slots S start w base deep ht.le]
    exact Nat.le_add_right _ _
  have join := bound r hr (Fintype.card base.Rows) small t ht first request req
  change 1+S.fanIn*lookupCost sub.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) at join
  have monotone := lookupCost_mono_slots (Nat.le_add_right shape.sites (interiors S * shape.edges)) request w w
  have one : lookupCost shape.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) :=
    monotone.trans ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((Nat.le_add_left _ 1).trans join))
  have subvol : (sub.parallel S.fanIn).volume V ≤ F*shape.volume V :=
    ((sub.parallel_volume S.positiveFanIn V).trans (Nat.mul_le_mul_left _ (shape.subdivide_volume _ _))).trans_eq
      (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ EnrichedOuter.fan S*(C*((sub.parallel S.fanIn).volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ one
    _ ≤ EnrichedOuter.fan S*(C*(F*shape.volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ subvol))
    _ = _ := by unfold rowWork; ring

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativePreRead
section
/-! # The complete prepared history on the machine's original grouped port numbering

The outer port capacity is recursively flattened in the named run and written
as a power in the frozen schema. The resulting equality of capacities changes
the type of the public header while preserving its numerical coordinates and
the genuine private site programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)

variable (p : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "nextFmt" => ProgramSchemas.stage S start w base t 0

private theorem installed_port_cast {n n' : ℕ} (port : Port (fan S) P t ↪ Fin n) (hn : n=n') (i : Fin (fan S)) :
    (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows (port.trans (finCongr hn).toEmbedding) (seeds t)) c old i =
      (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows port (seeds t)) c old i := by
  subst n'
  have same : (port.trans (finCongr (rfl : n=n)).toEmbedding) = port := DFunLike.ext _ _ fun _ => rfl
  rw [same]

/-- The complete prepared tape, on exactly the `Compiled.privateSiteRows` consumed by the
native history replay. All address guards follow from the actual child capacity and word fit. -/
theorem tapePre_native_image (i : Fin (fan S))
    (read : ∀ j, Boundary.WidthReads (c j).val (old j) (fun z => x (j,.inl z)))
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : (p.outer S start t).Reads (c i).val.pack.layout (c i).val.rows.site (privatePorts S leaf t))
    (portWidth : (PortTable.mk _ leaf p).Widths bits w)
    {B : ℕ} (childCap : ∀ j, SiteCap (c j).val.route (Subdivision.publicProgramData (old j)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) :
    (nextFmt).schema.Image (fun z => (tapePre C base t ht (prepHeader (S := S) t p) fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms (C.privateSiteRows leaf seeds t ht) c old i v).program) := by
  let eqn := input_port_count (S := S) (start := start) t
  let port := privatePorts S leaf t
  let header := prepHeader (S := S) t p
  have portRead := castHeader_reads (c i).val.pack.layout (c i).val.rows.site port eqn (p.outer S start t) portOK
  have width := p.outer_widths leaf S start portWidth t
  have headFit (j) : header.width j < 2^w := width.fit (Fin.cast eqn.symm j)
  have cells := (comp).prep_room (C.privateSiteRows leaf seeds t ht) c old childCap leafFit i
  have both (v b) : value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work := by
    simpa only [assignedColumn,Frame.initial_eval] using ((read i).covers b).live v
  have image := tapePre_image C base t ht header fit c old x (port.trans (finCongr eqn).toEmbedding) (seeds t)
    i (fun j => (read j).geometry) both previous portRead headFit one cells.1 cells.2.1 cells.2.2
  rw [installed_port_cast C t ht seeds c old port eqn i] at image
  exact image

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedParseTapes
section
/-! # Actual padded original tapes on any batch meeting the parse volume

The private description bound follows directly from the given one-copy
verifier volume and the rounded initial cover. Thus it applies on a joint
schedule whose processor count has already been selected.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open private seedTape_le from OAI.Fused.B0369x1
open private box_bounds from OAI.Fused.W0007
open private log_cube_le from OAI.Fused.W0113

/-- Pay both the routed channel and its complete fixed-width private tape
on the real cover at every batch with the stated verifier-volume bound. -/
theorem eventually_seed_stored_of_parse {τ : ℝ} (ht : 0 < τ) (hs : τ < 1/100)
    (q degree head : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ (r d : ℕ), 1 ≤ r →
      (GridHosts.tileCount q d:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) →
      (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q d →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d degree
      let dB := seedDescriptionWidth n r q d (head*logWidth r n) (BottomGridBank.bodyBudget cap)
      cap ≤ n ∧ (1+H+dB:ℝ) ≤ (n:ℝ)^(1/10+τ/5) := by
  let A : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := max head (4*(1+19*(11+2*degree)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have capRoom := eventually_rpow_gap (by linarith : 1/10+τ/10 < 1) ((11+2*degree:ℝ)*A)
  have pay := eventually_rpow_gap (by linarith : 1/10+τ/10+τ/20 < 1/10+τ/5) ((1+9*B:ℝ)*(A+1))
  filter_upwards [capRoom,pay,eventually_ge_atTop 8] with n hc hp hn
  intro r d hr small large parse H cap dB
  have hn1 : 1 ≤ n := by omega
  have realn : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have pos := zero_lt_one.trans_le realn
  let L := logWidth r n
  have hlog : (L:ℝ)^3 ≤ (n:ℝ)^(τ/20) := log_cube_le hn1 hr parse
  have hL : (L:ℝ) ≤ (n:ℝ)^(τ/20) := by
    have one : 1 ≤ L := by
      dsimp only [L]; rw [Shortening.PublicCapacity.public_logWidth]
      exact (show 1=Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
    have cmp : (L:ℝ) ≤ (L:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast one : 1 ≤ (L:ℝ)) (by decide : 1 ≤ 3)
    exact cmp.trans hlog
  have hH : (H:ℝ) ≤ A*(n:ℝ)^(1/10+τ/10) := by
    have g := seedChannelWidth_le (q := q) hn1 hr ht.le small large parse
    calc
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(L:ℝ)^3 := g
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(τ/20) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add pos]; congr 2; ring
  have capN : cap ≤ n := by
    have capH : (cap:ℝ) ≤ (11+2*degree:ℝ)*H := by exact_mod_cast seedBoxCapacity_le n r q d degree
    have h := capH.trans (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [Real.rpow_one] at hc
    have bound : (cap:ℝ) ≤ n := h.trans (by simpa only [mul_assoc] using hc)
    exact_mod_cast bound
  have body : BottomGridBank.bodyBudget cap ≤ B*(H+1)*L^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capN).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have hhead : head*L ≤ B*L^1 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (le_max_left ..)
  have tape : (dB:ℝ) ≤ 9*B*(H+1)*(L:ℝ) := by
    have h := seedTape_le n r q d (head*L) (BottomGridBank.bodyBudget cap) B L 1 hhead body
    rw [pow_one] at h
    exact_mod_cast h
  have h1 := Real.one_le_rpow realn (show 0 ≤ 1/10+τ/10 by linarith)
  have L1 := Real.one_le_rpow realn (show 0 ≤ τ/20 by linarith)
  have hplus : (H:ℝ)+1 ≤ (A+1)*(n:ℝ)^(1/10+τ/10) := by linarith only [hH,h1]
  have exactSum : 1+H+dB ≤ (1+9*B:ℝ)*((A+1)*(n:ℝ)^(1/10+τ/10))*(n:ℝ)^(τ/20) := by
    have t := tape.trans (mul_le_mul (mul_le_mul_of_nonneg_left hplus (by positivity)) hL (by positivity) (by positivity))
    have u := hplus.trans (le_mul_of_one_le_right (by positivity) L1)
    linarith only [t,u]
  refine ⟨capN,exactSum.trans ?_⟩
  calc
    _ = ((1+9*B:ℝ)*(A+1))*(n:ℝ)^(1/10+τ/10+τ/20) := by rw [Real.rpow_add pos (1/10+τ/10) (τ/20)]; ring
    _ ≤ _ := hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedParseCaps
section
/-! # Sewn cell thresholds and original-tape capacity at the prescribed batch length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

set_option maxHeartbeats 1500000 in
/-- All original metadata and every chosen terminal charge fit at the same
batch as the prewired verifier, using its true cover bounds and input volume. -/
theorem eventually_seed_actual_caps_of_parse {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧ 7*M ≤ TeamScales.width n (1/5) ∧
        dB ≤ literal α n/2 ∧ ∀ fan, fan^T*V*dB ≤ teams α τ fan n*r*(literal α n/2) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have pub := eventually_le_rounded_width (show α+2*α < 1/100 by linarith) (by norm_num)
    (by norm_num : (0:ℝ)<1) (5*seedPublicBase degree:ℝ)
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) (7*A:ℝ)
  have lit : 0<1-α/3 := by linarith
  have single := eventually_le_rounded_width (show β<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/2) 1
  have copies := eventually_le_rounded_width (show α/2<α by linarith) ha (by norm_num : (0:ℝ)<1) 1
  have half := eventually_le_rounded_width (show 9/10+β-α/2<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/4) 1
  have two := eventually_le_rounded_width (show 0<1-α/3 by linarith) lit (by norm_num : (0:ℝ)<1) 2
  filter_upwards [sizes,pub,mass,single,copies,half,two,eventually_ge_atTop 1] with n nsize np nm ns nb nh nt hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have tape : (dB:ℝ)≤(n:ℝ)^β := by linarith only [store,Nat.cast_nonneg (α:=ℝ) H]
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have htwoR : (2:ℝ)≤literal α n := by simpa only [literal,Real.rpow_zero,mul_one,one_mul] using nt
  have htwo : 2≤literal α n := by exact_mod_cast htwoR
  have hhalf : (literal α n:ℝ)/4 ≤ ((literal α n/2:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show literal α n ≤ literal α n/2*4 by omega)
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ 5*(n:ℝ)^α*((n:ℝ)^(2*α)*seedPublicBase degree) := by gcongr
      _ = (5*seedPublicBase degree:ℝ)*(n:ℝ)^(α+2*α) := by rw [Real.rpow_add hn0]; ring
      _ ≤ _ := by simpa only [one_mul] using np
  · apply (Nat.cast_le (α:=ℝ)).mp
    dsimp only [M]
    push_cast
    calc
      _ ≤ 7*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
      _ = (7*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
      _ ≤ _ := by simpa only [one_mul] using nm
  · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have fit : (n:ℝ)^β ≤ (1/2:ℝ)*literal α n := by simpa only [literal,one_mul] using ns
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith only [tape,fit])
  · intro fan
    have ncopy : (n:ℝ)^(α/2) ≤ b := by simpa only [one_mul] using nb
    have ntail : (n:ℝ)^(9/10+β-α/2) ≤ ((literal α n/2:ℕ):ℝ) :=
      (show (n:ℝ)^(9/10+β-α/2) ≤ (literal α n:ℝ)/4 by unfold literal; linarith only [nh]).trans hhalf
    have bound : V*dB ≤ r*(b*(literal α n/2)) := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      calc
        _ ≤ ((r:ℝ)*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^β := by gcongr
        _ = (r:ℝ)*((n:ℝ)^(α/2)*(n:ℝ)^(9/10+β-α/2)) := by
          rw [←Real.rpow_add hn0 (α/2) (9/10+β-α/2),show α/2+(9/10+β-α/2)=9/10+β by ring,Real.rpow_add hn0 (9/10) β]; ring
        _ ≤ _ := by gcongr
    simpa only [teams,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_left (fan^T) bound

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end
