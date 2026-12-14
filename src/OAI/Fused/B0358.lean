-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0342x0
import OAI.Fused.B0268x1
import OAI.Fused.B0338
import OAI.Fused.B0342x1
import OAI.Fused.B0324
import OAI.Fused.B0281x1
import OAI.Fused.B0325
import OAI.Computability.BorderVNP.TeamProcessorLiteralScale
import OAI.Fused.B0326
import OAI.Fused.B0339
import OAI.Fused.B0250
import OAI.Fused.B0343
import OAI.Fused.B0341
import OAI.Fused.B0268x0
import OAI.Fused.B0296
import Mathlib.Data.Nat.Choose.Bounds

-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomSubstitution
section
/-! # Named, physically grouped bottom bundles of the substituted row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The true private assignments and local tables of the named fine
verifier installed in the public zero-literal directory. -/
noncomputable def seed (z : W.Hidden position) : Tracked Unit
    (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredGrid G q depth order position) :=
  Tracked.castLayout (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩

/-- The field-polynomial value of these transported public tables. -/
theorem seed_read {E : Type*} [CommRing E] (values : Gadget → E)
    (x : Fin r × Fin (publicWidth G) → Bool) :
    (∑ z : W.Hidden position, ((W.seed position z).valued values).tensor (fun p _ => x p)) =
      MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) x int (j,l))) := by
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun z _ => ?_).trans (W.seed_value position values x)
  exact Tracked.castLayout_tensor (W.seedGrid_eq position) ⟨W.seedTags position z,W.seedWords position z⟩ values _

/-- The actual table in a repeated, grouped public tile. The named original
seed, route and private choices are kept as data. -/
noncomputable def bundle (copies : ℕ) (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget
      (Nat.clog 2 (r*(2*d.val+1)+1))
      ((wiredGrid G q depth order position).groupedRepeat
        (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))
        order copies) :=
  Tracked.groupedCopies _ (wiredLane G _ Fintype.card_pos) order (wired_aligned G q depth order position)
    (W.seed position) z

/-- The fields of all original processors, read back from the actual grouped
addresses. Private fine assignments vary independently across copies. -/
theorem bundle_read {E : Type*} [CommRing E] (values : Gadget → E) (copies : ℕ)
    (x : Ports (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      copies*blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))))
    (fields : Fin copies → Fin r × Fin (publicWidth G) → Bool)
    (reads : ∀ i p, let a := Network.repeatLane (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) =>
      blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) (wiredLane G _ Fintype.card_pos) copies (i,p)
      x a.1 a.2 = fields i p) :
    (∑ z : Fin copies → W.Hidden position, ((W.bundle position copies z).valued values).tensor x) =
      ∏ i, MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
        ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) (fields i) int (j,l))) := by
  refine (Tracked.sum_groupedCopies _ (wiredLane G _ Fintype.card_pos) order
    (wired_aligned G q depth order position) (W.seed position) values x).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  refine Eq.trans ?_ (W.seed_read position values (fields i))
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg ((W.seed position z).valued values).tensor
  funext p _
  exact reads i p

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTapeBottom
section
/-! # Grouped bottom substitution on the actual programmed tape and team wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts PhysicalEpochs VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link k D q depth a regs w e width s copies groups : ℕ}
    (count : groups*copies = R+1)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w e width ≤ k+1)
    {order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

private theorem product_teams {teams packs copies : ℕ} {E : Type*} [CommMonoid E]
    (e : Fin packs × Fin copies ≃ Fin teams) (v : Fin teams → E) :
    (∏ i, v i) = ∏ j, ∏ c, v (e (j,c)) := by
  have h := e.prod_comp v
  rw [Fintype.prod_prod_type] at h
  exact h.symm

/-- On all later literal tails, the true initial bundles' polynomial tensor
sum equals the substituted row of the physical input layout. The exterior
wire choices are shared across teams and the interior wires have already
been summed separately inside each routed verifier. -/
theorem tape_groups {Gadget E : Type} [Field E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (pin : Fin pins → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width))
      pins link (k+1) fit
    substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ i : Fin (groups), ∑ z : Fin copies → W.Hidden position,
        ((W.bundle position copies z).valued values).tensor (fun b =>
          FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)) := by
  intro G
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  let d := Fin.last k
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  let team := (teamBlocks (groups) copies count).symm
  let value := fun u => MvPolynomial.map (Int.castRingHom E)
    (∑ int : Wires.Edge r regs w e width → Bool, ∏ j : Fin r, labelQuery d state (G.word pin ext int u j))
  refine Eq.trans ?_ ((product_teams team value).trans ?_)
  · apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro u _
    apply congrArg (MvPolynomial.map (Int.castRingHom E))
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  apply Finset.prod_congr rfl
  intro i _
  let y := fun b => FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)
  let fields := fun c => publicBits G (team (i,c)) pin ext
  refine Eq.trans ?_ (W.bundle_read position values copies y fields
    (fun c v => grouped_publicBits G Fintype.card_pos (groups) copies count pin ext i c v)).symm
  apply Finset.prod_congr rfl
  intro c _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine Eq.trans ?_ ((wired_queries_actual G d state (team (i,c)) pin ext).symm.trans ?_)
  · exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

/-- Apply the grouped-input identity to the row-major leaves of an actual
public site factory, with the same program and literal field on both sides. -/
theorem tape_bottom {K : Type} [Field K] (F : Factory D K) {T : ℕ} (count : F.fan^T*copies = R+1)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w e width ≤ k+1)
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget E : Type} [Field E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (pin : Fin pins → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width))
      pins link (k+1) fit
    substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ i : Fin (F.fan^T), ∑ z : Fin copies → W.Hidden position,
        ((W.bundle position copies z).valued values).tensor (fun b =>
          factoryInputs F G q depth count pin ext (i,b)) :=
  W.tape_groups count p fit position values free pin

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeChosenEntry
section
/-! # The actual checked tally continuation gives the chosen Fourier matrix entry

The selected reader, the literal board program, the two independent pin arrays and
the serialized exponent arrays all refer to one concrete machine state. Invalid
binary pin encodings give zero under the same physical reader.
-/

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

/-- On the lead team, a genuine completed occurrence and tally run contributes the
entry of the chosen reader at its substituted row, original live column and exact
parameter and gadget exponents. The board program is the one in the native literal. -/
theorem ChosenReader.tallyValue_entry (reader : ChosenReader chart teams r multBits tally W pin)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (occurrences : Code) (det : occurrences.deterministic = true) (unsgn : occurrences.unsigned = true)
    {es post out} (run : Runs pub mac (finishExpansion occurrences) bank mem es post out)
    (lead : out (pub 0).val = 0) (base entry dense row col totals : ℕ) (extension : Fin 81 → Word W)
    (layout : DiagonalResidueRAM.Layout base entry dense
      (sourceAddress row col totals ∘ (Fintype.equivFin query).symm) (Fintype.card (guess reader)) reader.gates W)
    (room : (pub 0).val+30 < 2^W)
    (control : packFrame pub out dense entry (6+3*reader.gates+Fintype.card query))
    (literal : DiagonalTallyBits.WordsAt out dense
      ((reader.nativePacket base entry row col totals extension).entry.map wordBits))
    (rowBits colBits : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : G.Entry ⊕ ι → ℕ)
    (rowImage : ∀ j, out (row+j.val) = wordBit W (rowBits j)) (colImage : ∀ j, out (col+j.val) = wordBit W (colBits j))
    (powers : ∀ (i : Fin h) (j : Fin tally), out (totals+i.val*tally+j.val) = wordBit W ((μ i).testBit j.val))
    (gadgets : ∀ (i : G.Entry ⊕ ι) (j : Fin tally), out (totals+(h+(Fintype.equivFin (G.Entry ⊕ ι) i).val)*tally+j.val) =
      wordBit W ((δ i).testBit j.val))
    (range : ResidueIndex.Fits (chart.pinRadius teams r) (parameterShift μ))
    (widthP : ∀ i, μ i < 2^tally) (multiplicity : ∀ i, δ i < 2^multBits) (widthG : ∀ i, δ i < 2^tally) :
    let codec := boxPinCodec h reader.rankFits reader.boxFits
    (tallyValue pub mac bank mem occurrences det : ZMod R.p) =
      (codec.decode rowBits).elim 0 fun i => (codec.decode colBits).elim 0 fun j =>
        entryWeight R.p (Module.finBasis (ZMod R.p) chart.E) (chart.pinRadius teams r) (R.p^reader.power)
          (pow_pos R.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice) μ i j
          (∏ l, chart.gadgets l ^ δ l) := by
  intro codec
  rw [tallyValue_of_return pub mac bank mem occurrences det unsgn run,leadMultiplicity,ite_eq_left lead]
  push_cast
  exact reader.counts W pub mac (leadBank pub post out) out base entry dense row col totals layout room control
    literal rowBits colBits μ δ rowImage colImage powers gadgets range widthP multiplicity widthG

/-- The same completed tally on every other team supplies the Boolean unit factor. -/
theorem tallyValue_otherTeam {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (occurrences : Code) (det : occurrences.deterministic = true) (unsgn : occurrences.unsigned = true)
    {es post out} (run : Runs pub mac (finishExpansion occurrences) bank mem es post out) (other : out (pub 0).val ≠ 0) :
    tallyValue pub mac bank mem occurrences det = 1 := by
  rw [tallyValue_of_return pub mac bank mem occurrences det unsgn run,leadMultiplicity,ite_eq_right other]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFiber
section
/-! # Summing the true positive-mode exterior fibers and the independent pin guess -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open TeamContraction Routing
open scoped BigOperators Classical

variable {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}

/-- The actual assigned-path type can depend on all raw guessed pin bits.
Rejected binary pins have zero residue contribution, while every encoded
index keeps precisely its own assigned paths. -/
theorem PinCodec.sum_decode_paths (codec : PinCodec I d) (Path : (Fin d → Bool) → Type*)
    [∀ b, Fintype (Path b)] (value : ∀ b, Path b → I → A) :
    (∑ b, ∑ a : Path b, (codec.decode b).elim 0 (value b a)) =
      ∑ i, ∑ a : Path (codec.encode i), value (codec.encode i) a i := by
  let f := fun i => ∑ a : Path (codec.encode i), value (codec.encode i) a i
  refine Eq.trans ?_ (codec.sum_decode f)
  apply Finset.sum_congr rfl
  intro b _
  cases h : codec.decode b with
  | none => simp
  | some i =>
    have eq := (codec.decode_eq_some b i).mp h
    subst b
    rfl

namespace PositiveFiber

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (live : Fin d → Bool) (codec : PinCodec I d)
    (Path : (Fin d → Bool) → Type*) [∀ b, Fintype (Path b)]
    (layout : ∀ b, Path b → WireLayout (R+1) r link)
    (banks : ∀ b a ext, WireSnapshots G live ext (layout b a) w)
    (fixed : ∀ b, Path b → Block (R+1))
    (header : ∀ b a, Fin (layout b a).header → Bool)
    (high payload : ∀ b, Path b → Fin (R+1) → Fin (R+1) → ℕ → Bool)

/-- The actual passing predicate for a completely assigned term, in the
prefix, source, relay and padding snapshots of each processor. -/
abbrev Passes (ext : Exterior R r link → Bool) (b : Fin d → Bool) (a : Path b) :=
  (banks b a ext).Passes (fixed b a) (header b a) (high b a) (payload b a)

/-- Even though every assignment chooses its own wire layout, program
snapshots and reader source memory, it contributes once, at its checked
shared exterior. Reduction modulo the prime may reject padded pin codes
after the native count is taken. -/
theorem sum {A : Type*} [AddCommMonoid A] (hw : 0 < w)
    (v : (Exterior R r link → Bool) → ∀ b, Path b → A) (amount : ∀ b, Path b → I → A)
    (read : ∀ ext b a, Passes G live Path layout banks fixed header high payload ext b a →
      v ext b a = (codec.decode b).elim 0 (amount b a)) :
    (∑ ext : Exterior R r link → Bool, ∑ b : Fin d → Bool, ∑ a : Path b,
      if Passes G live Path layout banks fixed header high payload ext b a then v ext b a else 0) =
    ∑ i, ∑ a : Path (codec.encode i), amount (codec.encode i) a i := by
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (codec.sum_decode_paths Path amount)
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  refine Eq.trans ?_ (sum_physical_snapshots hw (banks b a) (fixed b a) (header b a) (high b a)
    (payload b a) ((codec.decode b).elim 0 (amount b a)))
  apply Finset.sum_congr rfl
  intro ext _
  split <;> first | rfl | exact read ext b a ‹_›

end PositiveFiber
end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChosenArena
section
/-! # Allocating the complete chosen-reader startup from the physical team dimensions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (fit : Fits P lib r W a teams link n e)

/-- The number of physical processors carrying a non-padding packet bit is determined
before allocating any base address or choosing the contents of the extended frame. -/
noncomputable def ChosenReader.packetBitCount : ℕ :=
  W*(6+3*reader.gates+Fintype.card (Board.Physical h pinWidth tally (paid.Entry ⊕ ι))+81)+indexWidth

/-- Serializing a chosen reader at arbitrary addresses always has the same exact length. -/
theorem ChosenReader.packetAt_length (loc : ReaderPlacement W) :
    (reader.packetAt loc).bits.length = reader.packetBitCount := by
  unfold ChosenReader.packetAt ChosenReader.nativePacket ChosenReader.packetBitCount
  exact ReferencePacket.certificate_charge _ _ _ _ _ _

/-- The literal size includes the program prefix, all initialization parameters,
the distributed advice bit and the entire free region. -/
noncomputable def ChosenReader.startupArena (free peers header : ℕ) : StartupArena :=
  ⟨teams+1,r,entryLiteral (TeamSite.Processor.machine P lib) (W+1) n (prefixCapacity r 32 reg W n+1+free),
    peers,header,reader.packetBitCount⟩

/-- Reader base addresses within the team arena. Valuations, decoded entry and summed
totals can be allocated beyond the startup arena by the subsequent pipeline. -/
def ReaderPlacement.inArena (A : StartupArena) (valuation entry totals : ℕ) (extension : Fin 81 → Word W) :
    ReaderPlacement W :=
  ⟨valuation,entry,A.ibase,A.hbase,totals,A.frame,A.dense,A.broadcastBase,extension⟩

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

local notation "arena" => reader.startupArena (n := n) P lib a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffset P lib r W n
local notation "operands" => reader.siteOperands P lib S place fit L.header

/-- The allocator's tuple is the ordinary operand bank actually encoded on each processor. -/
theorem ChosenReader.siteOperands_arena (u : Fin (teams+1)) :
    operands u = (arena).operands u off (reader.packetAt (place u)) := by
  let A := arena
  let G := wiring P lib S indexWidth link n e fit
  let p := reader.packetAt (place u)
  change operandsAtSite G u A.ibase A.hbase (A.dense+p.offset) A.frame L.header A.broadcastBase
    ⟨off,p.bits.length,A.dense⟩ p = A.operands u off p
  rw [show p.bits.length = A.copied from reader.packetAt_length (place u)]
  rfl

/-- The nonempty broadcast fits into an actual unordered block and the chosen packet
fits on its physical processors. The single allocation ceiling now bounds all addresses
used by the broadcast, advice decoder, pin substitution, and identity checker. -/
theorem ChosenReader.arena_fits (u : Fin (teams+1)) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let B := operands u
    let p := reader.packetAt (place u)
    B.Fits W ∧ B.broadcast.Fits W B.frameBase ∧ B.advice.Fits B.broadcast W B.frameBase ∧
      ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length ∧
      LoopFits W B.layout ∧ IdentityFits B.layout W ∧ B.layout.width ≤ B.layout.count := by
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ link*r := by
    have load := L.fits edge
    rw [Nat.mul_comm]; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_left (hdr.trans_le block)
  have peers : 0 < link := Nat.pos_of_mul_pos_right (hdr.trans_le block)
  have slot : off < (arena).literal := by
    change _ < entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a)
    unfold adviceOffset entryLiteral
    omega
  intro B p
  have all := (arena).fits u off p three procs (Nat.zero_le _ |>.trans_lt slot) peers hdr block slot
    (reader.packetAt_length (place u)).le copies ceiling
  dsimp only [B]
  rw [reader.siteOperands_arena P lib S fit valuation entry totals extension L u]
  exact all

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStart P lib r W n
local notation "sites" => reader.startupSites P lib S place fit D boot geom bootBits geomBits strings L.header

set_option maxRecDepth 3500 in
/-- The real signed processor executes the jointly allocated chosen-reader and broadcast
startup on every team. All machine fit and copy disjointness obligations follow from the
physical packet count, a nonempty broadcast and the contiguous arena ceiling. -/
theorem ChosenReader.arena_header_startup (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiring P lib T indexWidth link n e fit
    let ext := JointHeader.exterior L bits length payload
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  have bounds := reader.arena_fits P lib S fit valuation entry totals extension L u hdr copies ceiling
  apply reader.joint_header_startup P lib S place fit D boot geom bootBits geomBits strings
    L bits length payload u pin mac bank regions bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1
  · exact Nat.le_add_right _ _
  · left
    change (arena).dense + (reader.packetAt (place u)).bits.length ≤ (arena).dense + reader.packetBitCount
    rw [reader.packetAt_length]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChosenArenaRate
section
/-! # A uniform physical startup allocation for the selected stretch reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP VPVNP.BurstRAM Filter
open TeamContraction.ProcessorSlots

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K dim labels} {aux : ι → K} {q : ℕ}
variable {pc reg routines m g : ℕ} {Q Γ : Type} [Fintype Q]

set_option maxRecDepth 3500 in
/-- For each charged chart family one length threshold works for every later chart,
selected program, actual exterior routing and team. The chosen packet fits on the
literal advice slots, and the complete startup arena leaves a full batch of n-word
processor regions free below the physical word ceiling. -/
theorem StretchSchedule.eventually_chosenArena (sched : StretchSchedule) (f : ℕ → ℕ)
    (poly : PolynomiallyBounded f) (A C : ℕ) {α ξ : ℝ} (hx : 0 < ξ) (hxa : ξ ≤ α)
    (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch sched.ρ n
      let T := f (adviceScale sched.σ sched.ρ n)
      let teams := sched.teamsPred n
      let W := sched.word n
      let link := TeamScales.link ξ (teams+1) n
      let free := siteFree P lib α r W n
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (teams+1) r (sched.multBits n) (sched.tally n) W (T+6)),
        reader.charge ≤ A*(T+1)^C →
        ∀ (L : Routing.WireLayout (teams+1) r link) (e : ℕ), 0 < L.header →
        SiteGeometry P lib α ξ r n teams W e → TeamScales.logWidth r n ≤ W →
        let arena := reader.startupArena (n := n) P lib free link L.header
        reader.packetBitCount ≤ r ∧ arena.next < r*n ∧ arena.next+r*n < 2^W := by
  filter_upwards [sched.eventually_nativePackets (G := G) (aux := aux) (q := q) f poly A C 1,
    StartupArena.eventually_fits hx hxa] with n packets space
  intro r T teams W link free k s ord R chart _ _ reader charge L e hdr geometry wide arena
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have cost := packets chart reader charge 0 0 0 0 0 loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at cost
  rw [one_mul,reader.packetAt_length] at cost
  have copied : reader.packetBitCount ≤ r := by omega
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have header : L.header ≤ r*link := by have := L.fits edge; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_right (hdr.trans_le header)
  have peers : 0 < link := Nat.pos_of_mul_pos_left (hdr.trans_le header)
  have positive : 0 < TeamScales.block ξ n := by
    have row := geometry.localInput
    have used := Nat.mul_pos (by omega : 0 < teams) peers
    change 2*TeamScales.literal α n + teams*link ≤ 3*TeamScales.block ξ n at row
    omega
  have bounds := space r (teams+1) L.header reader.packetBitCount W procs three header
    (copied.trans (Nat.le_mul_of_pos_right r positive)) wide
  have size : arena.literal = TeamScales.literal α n := geometry.literalSize
  have eq : arena = (⟨teams+1,r,TeamScales.literal α n,link,L.header,reader.packetBitCount⟩ : StartupArena) := by
    change (⟨teams+1,r,arena.literal,link,L.header,reader.packetBitCount⟩ : StartupArena) = _
    rw [size]
  exact ⟨copied,eq.symm ▸ bounds⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionChosenPhysical
section
/-! # The chosen reader starts on the actual physical program table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a)

section Operands
variable (places : Fin (teams+1) → ReaderPlacement W) (fit : fitsWith physical reg 32 r W a teams link n e)

/-- Concrete ordinary operand bank which points to precisely the chosen reader's packet,
actual pin arrays and the real layout of its processor tapes. -/
noncomputable def ChosenReader.siteOperandsWith (header : ℕ) (u : Fin (teams+1)) : PacketOperands :=
  let p := reader.packetAt (places u)
  let G := wiringWith physical P S indexWidth link n e fit
  let A : AdviceLayout := ⟨adviceOffsetWith physical r 32 reg W n,p.bits.length,(places u).dense⟩
  operandsAtSite G u (places u).row (places u).column (A.dst+p.offset)
    (places u).frame header (places u).broadcast A p

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n
local notation "packs" => fun v : Fin (teams+1) => reader.packetAt (places v)
local notation "operands" => reader.siteOperandsWith physical P S places fit

/-- Install all ordinary operands, the chosen reader packet, the two wider advice stripes
and the actual original private descriptions in a single signed wiring. -/
noncomputable def ChosenReader.startupSitesWith (header : ℕ) : SiteData teams r reg 32 W a :=
  (S.withOperands (operands header)).joint D start packs boot geom bootBits geomBits strings

variable {Q Γ : Type} [Fintype Q] {m g : ℕ} (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- The first free bit in the ordinary interpreter is the actual physical offset
of that interpreter's complete fixed prefix. -/
theorem freeStartWith_ordinary : freeStartWith (TeamSite.Processor.machine P lib) r 32 reg W n =
    freeStart P lib r W n := (freeStart_eq P lib n).symm

/-- The original signed site data is recovered on the original interpreter. -/
theorem ChosenReader.startupSitesWith_ordinary (fit₀ : Fits P lib r W a teams link n e) (header : ℕ) :
    reader.startupSitesWith (TeamSite.Processor.machine P lib) P S places fit₀ D boot geom bootBits geomBits strings header =
      reader.startupSites P lib S places fit₀ D boot geom bootBits geomBits strings header := by
  unfold ChosenReader.startupSitesWith ChosenReader.startupSites
  rw [freeStartWith_ordinary P lib]
  rfl

end Operands

variable (fit : fitsWith physical reg 32 r W a teams link n e)

/-- The literal size includes the program prefix, all initialization parameters,
the distributed advice bit and the entire free region. -/
noncomputable def ChosenReader.startupArenaWith (free peers header : ℕ) : StartupArena :=
  ⟨teams+1,r,entryLiteral physical (W+1) n (prefixCapacity r 32 reg W n+1+free),
    peers,header,reader.packetBitCount⟩

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffsetWith physical r 32 reg W n
local notation "operands" => reader.siteOperandsWith physical P S place fit L.header

/-- The allocator's tuple is the ordinary operand bank actually encoded on each processor. -/
theorem ChosenReader.siteOperands_arenaWith (u : Fin (teams+1)) :
    operands u = (arena).operands u off (reader.packetAt (place u)) := by
  let A := arena
  let G := wiringWith physical P S indexWidth link n e fit
  let p := reader.packetAt (place u)
  change operandsAtSite G u A.ibase A.hbase (A.dense+p.offset) A.frame L.header A.broadcastBase
    ⟨off,p.bits.length,A.dense⟩ p = A.operands u off p
  rw [show p.bits.length = A.copied from reader.packetAt_length (place u)]
  rfl

/-- The nonempty broadcast fits into an actual unordered block and the chosen packet
fits on its physical processors. The single allocation ceiling now bounds all addresses
used by the broadcast, advice decoder, pin substitution, and identity checker. -/
theorem ChosenReader.arena_fitsWith (u : Fin (teams+1)) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let B := operands u
    let p := reader.packetAt (place u)
    B.Fits W ∧ B.broadcast.Fits W B.frameBase ∧ B.advice.Fits B.broadcast W B.frameBase ∧
      ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length ∧
      LoopFits W B.layout ∧ IdentityFits B.layout W ∧ B.layout.width ≤ B.layout.count := by
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ link*r := by
    have load := L.fits edge
    rw [Nat.mul_comm]; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_left (hdr.trans_le block)
  have peers : 0 < link := Nat.pos_of_mul_pos_right (hdr.trans_le block)
  have slot : off < (arena).literal := by
    change _ < entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a)
    unfold adviceOffsetWith entryLiteral
    omega
  intro B p
  have all := (arena).fits u off p three procs (Nat.zero_le _ |>.trans_lt slot) peers hdr block slot
    (reader.packetAt_length (place u)).le copies ceiling
  dsimp only [B]
  rw [reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u]
  exact all

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header

set_option maxRecDepth 3500 in
/-- On the actual signed site, arbitrary nonheader wires are allowed during the initial packet and header copy. -/
theorem ChosenReader.arena_header_startupCommonWith (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits bits length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let ext := wire
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  have bounds := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  intro T B p pub G ext F f initial
  have scalar := B.packetFrame (S.publicWords u) bounds.1
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds.1
  obtain ⟨es,z,mz,run,cost,events,post⟩ := JointHeader.packet_header_runCommonWith physical P T
    (fun v => reader.packetAt (place v)) link n e fit u pin L bits length wire common
    B.layout.ibase B.layout.hbase B.layout.starbase B.broadcastBase pub mac bank B.advice
    scalar (base.symm ▸ bounds.2.1) (base.symm ▸ bounds.2.2.1) (base.symm ▸ bounds.2.2.2.1)
    rfl le_rfl rfl (base.symm ▸ Nat.le_add_right _ _) (Or.inl (by
      change (arena).dense+(reader.packetAt (place u)).bits.length ≤ (arena).dense+reader.packetBitCount
      rw [reader.packetAt_length]))
  exact ⟨es,z,mz,run,cost,events,post,joint_image_with physical P (S.withOperands operands)
    D (fun v => reader.packetAt (place v)) boot geom bootBits geomBits strings fit
    u pin ext B.layout.ibase B.layout.hbase B.layout.starbase regions⟩

/-- The real signed processor executes the jointly allocated chosen-reader and broadcast
startup on every team. All machine fit and copy disjointness obligations follow from the
physical packet count, a nonempty broadcast and the contiguous arena ceiling. -/
theorem ChosenReader.arena_header_startupWith (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let ext := JointHeader.exterior L bits length payload
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  exact reader.arena_header_startupCommonWith physical P S fit valuation entry totals extension L D boot geom
    bootBits geomBits strings bits length (JointHeader.exterior L bits length payload)
    (JointHeader.exterior_header L bits length payload) u pin mac bank regions hdr copies ceiling

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLeadPacketPinBounds
section
/-! # The chosen reference packet and both real pin arrays on any substituted tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex DiagonalResidueRAM VPVNP VPVNP.BurstRAM
open TeamContraction ProcessorSlots RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin pc reg routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pin)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
    (S : SiteData R r reg 32 w a) (fit : fitsWith physical reg 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Board.Physical (pairedTableParameters (k+1) s) pin tally (e.Entry ⊕ ι)

/-- On the actual shared-header wiring the reader's physical stride, complete input
rectangle, two disjoint pin copies, and dense payload all fit the same startup
reservation. This holds after substituting arbitrary site literals and reader addresses. -/
theorem ChosenReader.chosen_packet_pin_bounds (u : Fin (R+1)) (header : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) :
    let A := reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
    let place := fun v : Fin (R+1) => ReaderPlacement.inArena A (valuation v) (entry v) (totals v) (extension v)
    let packet := reader.packetAt (place u)
    let G := wiringWith physical P S bits link n ec fit
    let pins := G.pinLayout u A.ibase A.hbase (A.dense+packet.offset)
    A.next < 2^w → pins.stride < 2^w ∧ pins.count < 2^w ∧ bits ≤ pins.count ∧
      LoopFits w pins ∧ Separated pins ∧ bits ≤ A.count ∧ (6+3*reader.gates+Fintype.card query)*w ≤ A.copied := by
  intro A place packet G pins room
  have ok := reader.arena_fitsWith physical P S fit valuation entry totals extension L u header copies room
  have op := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [op] at ok
  have loop : LoopFits w pins := ok.2.2.2.2.1
  have index : bits ≤ pins.count := ok.2.2.2.2.2.2
  have teamFit := L.three
  let pair : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ r*link := by have load := L.fits pair; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_right (header.trans_le block)
  have stride : pins.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal=2*A.literal+(A.teams-1)*A.link
    omega
  have occupied : pins.processors*pins.stride=A.frame := by rw [stride]; rfl
  have before : A.frame ≤ A.ibase := by unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  have count : pins.count=A.count := rfl
  have tail : A.hbase=A.ibase+A.count := rfl
  have nextAddr : A.next=A.hbase+A.count := rfl
  have strFits : pins.stride ≤ A.frame := occupied ▸ Nat.le_mul_of_pos_left _ procs
  have diff := Separated.of_intervals pins
    (show pins.processors*pins.stride ≤ A.ibase from occupied ▸ before)
    (show pins.processors*pins.stride ≤ A.hbase from occupied ▸ before.trans (Nat.le_add_right _ _))
    (Or.inl (show A.ibase+pins.count ≤ A.hbase from count ▸ le_rfl))
  have len : packet.entry.length=6+3*reader.gates+Fintype.card query := payload_length ..
  have copy : packet.entry.length*w ≤ packet.bits.length := by
    calc
      packet.entry.length*w ≤ (packet.entry.length+81)*w := Nat.mul_le_mul_right w (Nat.le_add_right ..)
      _ = packet.offset := Nat.mul_comm ..
      _ ≤ packet.offset+bits := Nat.le_add_right ..
      _ = packet.bits.length := packet.bits_length.symm
  rw [reader.packetAt_length] at copy
  exact ⟨by omega,by omega,index,loop,diff,count ▸ index,len ▸ copy⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryChosenTableGeometry
section
/-! # The chosen timed processor starts its explicitly supplied geometry table

The selected finite-ring reference packet carries the addresses of the history circuit.
The actual team literal installs its gate list, and the real boot prefix copies the trial
profile from the common exterior header. Every returning path of the pin and history
prefix is accounted for, including its private substituted bits, clock and emitted rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {reserve o b gap : ℕ} (table : Table (Fin reserve ⊕ Fin 0) o b)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The real profile interpreter accepts exactly the checked words on any common-header exterior, before route verification. -/
theorem ChosenReader.profile_startupTableCommonWith (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve (table).size o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks (table).size reserve o b W))
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords table word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have hdrLen : 1+reserve ≤ L.header := by
    rw [← length]; simp only [JointHeader.padded,List.length_append,JointHeader.evaluation_length,
      List.length_ofFn,List.length_replicate]; omega
  have positive : 0 < L.header := by omega
  have ceiling : (arena).next < 2^W := by
    apply lt_of_le_of_lt _ endFits
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp; omega
  have fitsAll := reader.arena_fitsWith physical P S fit valuation entry totals extWords L u positive copies ceiling
  obtain ⟨tr,z,mz,run,tc,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit valuation entry totals extWords
    L D boot st bootBits geometryBits strings hdr length wire common u pin mac bank regions positive copies ceiling
  have frame : (pub 0).val = (arena).frame := B.frameBase_word (S.publicWords u) fitsAll.1
  have original : B = (arena).operands u (adviceOffsetWith physical r 32 reg W n) p :=
    reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  have clear := arena_pin_clear arena u (adviceOffsetWith physical r 32 reg W n) p
  rw [← original] at clear
  have cinput : PinClear B.layout 0 F.header.length := F.header_length ▸ clear.1
  have cframe : PinClear B.layout (pub 0).val 112 := frame ▸ clear.2.1
  have chdr : PinClear B.layout f.dst (hdr).length := length ▸ clear.2.2
  have before : f.dst+1+reserve ≤ (arena).next := by
    change (arena).broadcastBase+1+reserve ≤ (arena).next
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    change _ ≤ (arena).broadcastBase+L.header+(arena).count+(arena).count; omega
  have literal : (arena).literal = D.literal := by
    rw [← regions.literal]
    change entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a) = entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1)+a
    simp only [entryLiteral,Nat.add_assoc]
  have hw : 0 < W := by
    have one : 1 < 2^W := (by omega : 1 ≤ B.frameBase+112).trans_lt fitsAll.2.2.2.1.frameBound
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero] at one; omega
  have alloc : ProfileAllocation F f p pub D start a u.val boot (bootBits u) strings table
      fresh off ell (old u) := by
    refine ⟨image,rfl,?_,?_,before.trans (Nat.le_add_right _ _),width,?_,?_,?_,endFits⟩
    · rw [frame]; exact fitsAll.2.1
    · rw [frame]; exact Nat.le_add_right _ _
    · exact lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..)
    · have bounded := regions.geomEnd.trans (Nat.sub_le ..)
      exact bounded.trans_eq literal.symm
    · exact GeometryAdviceRate.stripe_capacity _ fitsAll.2.1.procs
  have mode : (mz f.dst).val ≠ 0 := by
    have core : JointHeader.FlatAt mz f.dst
        (JointHeader.spelling (List.ofFn word++decl) (DiagonalTallyRAM.broadcast countBits claims)) := post.header.left
    have zero := core ⟨0,by simp [JointHeader.spelling]⟩
    have one : mz f.dst = DiagonalResidueRAM.word W 1 := by simpa [JointHeader.spelling] using zero
    rw [one,DiagonalResidueRAM.word_val _ _ (Nat.one_lt_two_pow hw.ne')]; decide
  have inside := profile_paths_table table F f B.advice p pub mac (Function.update z 10 (mz f.dst)) mz
    word decl countBits extra claims (ProfileOperands.from_boot post) D start a u.val boot (bootBits u) strings
    fresh off ell (old u) alloc cinput cframe chdr fitsAll.2.2.2.2.2.2 fitsAll.2.2.2.2.1
  exact ((inside.with_startup f run post.registers mode).mono
    (Nat.add_le_add_right (Nat.add_le_add_right tc _) _)).map_memory (fun _ _ mem =>
      ⟨tr,z,mz,run,post,fun i hi => mem i (hi.trans_le (Nat.le_add_right _ _))⟩)

/-- The complete startup, evaluation-mode dispatch, fresh substituted-index guess and guarded
history reader on the true joint signed site. The geometry is placed above the reserved
`gap` words, which accommodate the seven-word demand records. The statement starts with that site's genuine
RAM input image and accounts for every returning path of this evaluation prefix. -/
theorem ChosenReader.profile_startupTableWith (length : (hdr).length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve (table).size o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := JointHeader.exterior L hdr length payload
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks (table).size reserve o b W))
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords table word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  exact reader.profile_startupTableCommonWith physical P S fit valuation entry totals old L table
    D boot bootBits strings word decl countBits extra claims length (JointHeader.exterior L hdr length payload)
    (JointHeader.exterior_header L hdr length payload) u pin mac bank regions copies width endFits

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryChosenReservedGeometry
section
/-! # The chosen timed processor starts the gate-padded geometry circuit

The selected finite-ring reference packet carries the addresses of the history circuit.
The actual team literal installs its gate list, and the real boot prefix copies the trial
profile from the common exterior header. Every returning path of the pin and history
prefix is accounted for, including its private substituted bits, clock and emitted rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b gap : ℕ}
variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (gateCeiling : ℕ) (gateFit : (geometryTable history order fits emit x).size ≤ gateCeiling)
local notation "arena" => reader.startupArenaWith (n := n) (reg := reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + gap
local notation "table" => reservedGeometryTable history order fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (D : Packing.Directory.Layout) (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {claimsDim : ℕ} (word : Fin reserve → Bool) (decl : List Bool) (countBits extra : ℕ)
variable (claims : Fin (teams+1) → Fin claimsDim → ℕ)
local notation "hdr" => JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) countBits claims) extra

private theorem profilePaths_eq {w count size : ℕ} {body : Code} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}
    {resident : (Fin count → Bool) → Memory w → Prop} {p q : Prop} {t t' d d' : ℕ} {f g : Fin size → ℕ}
    (run : ProfilePaths body count pub mac bank mem p t d f resident)
    (guard : p ↔ q) (clock : t=t') (base : d=d') (words : f=g) :
    ProfilePaths body count pub mac bank mem q t' d' g resident := by
  rw [← propext guard,← clock,← base,← words]
  exact run

include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- On any exterior carrying this common broadcast, the native pin and geometry
reader returns exactly at the accepted padded words. The other wires are arbitrary. -/
theorem ChosenReader.profile_startupReservedCommonWith (length : (hdr).length = L.header)
    (wire : Exterior teams r link → Bool)
    (common : ∀ b, (L.exteriorEquiv wire).broadcast b = JointHeader.headerBits hdr length) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  intro T B p pub G exterior F f initial ok
  have size : (table).size=gateCeiling := (geometryTable history order fits emit x).reserve_size gateCeiling gateFit
  have endFits' : Allocation.stop fresh reserve (table).size o b W < 2^W := by rw [size]; exact endFits
  have run := reader.profile_startupTableCommonWith physical P S fit valuation entry totals old L table
    D boot bootBits strings word decl countBits extra claims length wire common u pin mac bank regions copies width endFits'
  obtain ⟨guard,rows⟩ := reserved_semantics history order fits emit x gateCeiling word
  change (GeometryOutput.validBit table (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  exact profilePaths_eq run guard
    (congrArg (fun k => jointBudget p.bits.length W+f.readTicks+2+
      ((pinSetup.slots+17*B.layout.count+1)+GeometryAdviceRate.ticks k reserve o b W)) size)
    (congrArg (fun k => Allocation.dest fresh reserve k o b) size) rows

include gateFit in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
/-- The complete startup, evaluation-mode dispatch, fresh substituted-index guess and guarded
history reader on the true joint signed site. The geometry is placed above the reserved
`gap` words, which accommodate the seven-word demand records. The statement starts with that site's genuine
RAM input image and accounts for every returning path of this evaluation prefix. -/
theorem ChosenReader.profile_startupReservedWith (length : (hdr).length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copies : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := JointHeader.exterior L hdr length payload
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let ok := validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial ok
      (jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
        GeometryAdviceRate.ticks gateCeiling reserve o b W))
      (Allocation.dest fresh reserve gateCeiling o b) (emittedWords history order fits emit x word)
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, after i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) := by
  exact reader.profile_startupReservedCommonWith physical P S fit valuation entry totals old L history
    order fits emit x gateCeiling gateFit D boot bootBits strings word decl countBits extra claims length
    (JointHeader.exterior L hdr length payload) (JointHeader.exterior_header L hdr length payload)
    u pin mac bank regions copies width endFits

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrefixBudget
section
/-! # Clock for the selected stretch reader's physical history prefix

The packet decoder, repeated broadcast reads, local pin guess, and guarded history
circuit share one team clock. The header length is bounded by the actual unordered
link allocation. The width of each guessed pin field is the complete literal size of
the wired program. The stretch exponent is fixed before the chart and the public frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP BurstRAM VerifierNetwork Filter
open TeamContraction TeamContraction.ProcessorSlots TeamScales RoutingISA RoutingISA.Pins
open GeometryAdvice PackedHistoryCircuit

private theorem rounded_exterior_clock {ξ : ℝ} (hx : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2000 * exterior ξ r n ≤ TeamScales.ticks ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1-ξ < 1-ξ/2 by linarith) 2000] with n gap
  intro r
  apply Nat.le_floor
  have floor := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)) (1-ξ))
  change ((width n (1-ξ)):ℝ) ≤ _ at floor
  simp only [exterior,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ = (r:ℝ) * (2000 * (width n (1-ξ):ℝ)) := by ring
    _ ≤ (r:ℝ) * (2000 * (n:ℝ)^(1-ξ)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

private theorem width_positive {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have two : 2 ≤ 2*(n:ℝ)*r := by nlinarith
  have log : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr two
  exact_mod_cast (show (1:ℝ) ≤ logWidth r n from log.trans (Nat.le_ceil _))

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {G : PaidIdentity K dim labels} {aux : ι → K} {q : ℕ}
variable {pc reg routines m g : ℕ} {Q Γ : Type} [Fintype Q]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5500000 in
/-- On the polylogarithmic word schedule, every sufficiently large stretch input fits
the genuine processor geometry and every charged terminal profile uses strictly less
than a quarter of the rounded team clock. All private chart and frame choices are made
after the common input-length threshold. -/
theorem eventually_chosen_profile_clock (D E : ℕ) {α ξ : ℝ} (hα : (95/100:ℝ)<1-α/3)
    (hx : 0<ξ) (order : ξ<α/3) :
    ∃ ω : ℝ, 0<ω ∧ ∀ (sched : StretchSchedule), sched.ρ ≤ ω →
      ∀ (f : ℕ → ℕ), PolynomiallyBounded f → ∀ (A C : ℕ) (H : ℝ), 0 ≤ H →
      ∀ (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g),
      ∀ᶠ n : ℕ in atTop, let r := stretch sched.ρ n
      let T := f (adviceScale sched.σ sched.ρ n)
      let teams := sched.teamsPred n
      let W := sched.word n
      let link := TeamScales.link ξ (teams+1) n
      let free := siteFree P lib α r W n
      let e := Wires.sortExponent (block ξ n)
      W = logWidth r n ^ (E+1) →
      ∃ geom : SiteGeometry P lib α ξ r n teams W e,
      ∀ {k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
        {R : CommonField G aux q k s ord} (chart : AdvisedBranch R) [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
        (reader : ChosenReader chart (teams+1) r (sched.multBits n) (sched.tally n) W (T+6)),
        reader.charge ≤ A*(T+1)^C →
        ∀ (L : Routing.WireLayout (teams+1) r link), 0 < L.header →
        ∀ {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V], ∀ {active reserve o b : ℕ} (history : Frame (X ⊕ Y) (V ⊕ Unit))
          (profile : Y ≃ Fin active) (fit : active ≤ reserve)
          (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool),
        1 ≤ b → b ≤ W →
        ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
          H*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
        let arena := reader.startupArena (n := n) P lib free link L.header
        let table := geometryTable history profile fit emit x
        reader.packetBitCount ≤ r ∧ Allocation.stop arena.next reserve table.size o b W < 2^W ∧
        ∀ (S : SiteData teams r reg 32 W free) (valuation entry totals : Fin (teams+1) → ℕ)
          (ext : Fin (teams+1) → Fin 81 → Word W) (u : Fin (teams+1)),
        let places := fun v => ReaderPlacement.inArena arena (valuation v) (entry v) (totals v) (ext v)
        let B := reader.siteOperands P lib S places geom.fits L.header u
        let packet := reader.packetAt (places u)
        4*(jointBudget packet.bits.length W+B.broadcast.readTicks+2+
          (pinSetup.slots+17*B.layout.count+1+GeometryAdviceRate.ticks table.size reserve o b W)) <
          TeamScales.ticks ξ r n := by
  obtain ⟨wg,hg,geometry⟩ := eventually_profile_geometry D (E+1) hα
  have xa : ξ ≤ α := by linarith
  obtain ⟨ws,hs,sites⟩ := eventually_siteGeometry E (show α<3 by linarith)
    hx (show ξ<3/2 by linarith) xa
  refine ⟨min wg ws,lt_min hg hs,?_⟩
  intro sched rho f poly A C H hH P lib
  filter_upwards [sites P lib,geometry H 1 hH (by norm_num) (TeamSite.Processor.machine P lib) 32 reg,
    sched.eventually_nativePackets (G := G) (aux := aux) (q := q) f poly A C 1,
    sched.eventually_chosenArena (G := G) (aux := aux) (q := q) f poly A C hx xa P lib,
    eventually_literals_le order 17,rounded_exterior_clock hx,eventually_ge_atTop 1] with
    n site pay packets space literals clock hn
  intro r T teams W link free e word
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have floor := Nat.floor_le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((n:ℝ)^sched.ρ))
  change (r:ℝ) ≤ 2^((n:ℝ)^sched.ρ) at floor
  have small (a : ℝ) (ha : sched.ρ ≤ a) : (r:ℝ) ≤ 2^((n:ℝ)^a) :=
    floor.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le nn ha))
  have hr : 1 ≤ r := Nat.le_floor (by
    norm_cast
    exact Real.one_le_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _))
  have geom : SiteGeometry P lib α ξ r n teams W e := word ▸ site r hr (small ws (rho.trans (min_le_right _ _))) teams
  refine ⟨geom,?_⟩
  intro k s ord R chart _ _ reader charge L hdr X Y V _ _ _ active reserve o b history profile fit emit x hb _ size arena table
  have wide : logWidth r n ≤ W := by rw [word,pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos (width_positive hn hr) _)
  have hw : 1 ≤ W := (width_positive hn hr).trans wide
  have space' := space chart reader charge L e hdr geom wide
  have arenaRoom : arena.next+r*n < 2^W := space'.2.2
  have ceiling : arena.next < 2^W := (Nat.le_add_right _ _).trans_lt arenaRoom
  have pub := pay r W arena.next history profile fit emit x hr (small wg (rho.trans (min_le_left _ _))) hb hw
    size (by rw [word,Nat.cast_pow,one_mul])
  have stop : Allocation.stop arena.next reserve table.size o b W ≤ arena.next+r*n := pub.2.1
  refine ⟨space'.1,stop.trans_lt arenaRoom,?_⟩
  intro S valuation entry totals ext u places B packet
  have runs := reader.arena_fits P lib S geom.fits valuation entry totals ext L u hdr space'.1 ceiling
  have reads := B.broadcast.readTicks_le_exterior runs.2.1 ξ n rfl
  change B.broadcast.readTicks ≤ 90*(exterior ξ r n+(teams+1)+1) at reads
  let loc := places u
  have jp := packets chart reader charge loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*(packet.bits.length+jointBudget packet.bits.length W+_+1+_) < r at jp
  have pin : B.layout.count = r * literal α n := by
    change (reader.siteOperands P lib S places geom.fits L.header u).layout.count = _
    rw [reader.siteOperands_arena P lib S geom.fits valuation entry totals ext L u]
    change r * arena.literal = _
    rw [show arena.literal = literal α n from geom.literalSize]
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by have := L.three; omega⟩,⟨1,by have := L.three; omega⟩),Nat.zero_lt_one⟩
  have blockFit : L.header ≤ r*link := by have := L.fits edge; omega
  have peers : 0 < link := Nat.pos_of_mul_pos_left (hdr.trans_le blockFit)
  have count : teams+1 ≤ width n (1-ξ) := (Nat.div_pos_iff.mp peers).2
  have xr : r ≤ exterior ξ r n := Nat.le_mul_of_pos_right _ (by omega)
  have xt : teams+1 ≤ exterior ξ r n := count.trans (Nat.le_mul_of_pos_left _ hr)
  have once : 17*B.layout.count ≤ exterior ξ r n := by rw [pin,← Nat.mul_assoc]; exact literals r
  have hg' : width n (95/100:ℝ) ≤ width n (1-ξ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le nn (by linarith))
  have gc : GeometryAdviceRate.ticks table.size reserve o b W ≤ exterior ξ r n :=
    (Nat.le_add_right _ _).trans (pub.1.trans (Nat.mul_le_mul_left r hg'))
  have fixed : pinSetup.slots ≤ 100 := by decide
  have target := clock r
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileGeometry
section
/-! # The finite-field wide startup reads the actual adaptive pack profile

The finite prefix carries the branch bit, profile and ordinary public declaration. Its
secondary frame is striped across all processors, including a single-processor batch.
The same true pin and geometry program is then run on the populated memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM VerifierNetwork TeamContraction ProcessorSlots Routing RoutingISA RoutingISA.Pins
open RoutingISA.Evaluator JointHeader GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit

/-- All finite-mode declarations are carried in the auxiliary bit bank. The profile is
immediately after the mode bit, and the unused suffix of the full header is zero. -/
def profileHeader {reserve : ℕ} (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ) :=
  padded (true :: (List.ofFn profile ++ decl)) extra

private theorem profileHeader_eval {reserve teams : ℕ} (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ) :
    profileHeader profile decl extra =
      padded (evaluation (List.ofFn profile++decl) 0 (fun (_ : Fin teams) (i : Fin 0) => i.elim0)) extra := by
  simp [profileHeader,evaluation,spelling,DiagonalTallyRAM.broadcast]

/-- The verified wide boot and branch copy at the exact state on which profile validation
runs. Resident low words include the actual pin assignment for that very path. -/
def CheckedProfileBoot {R r t d link inner n W o : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (ib hb sb header dst : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (count : ℕ) (extension : Fin 81 → Word W) (bits : List Bool) (ok : Prop) (clock fresh dest : ℕ) (words : Fin o → ℕ) : Prop :=
  let f := G.transferFrame u header dst
  let loc := G.pinLayout u ib hb sb
  ∃ (snap : BootSnapshot G u pin ext ib hb sb header dst wideStartup pub mac bank)
    (events : List (TeamRAM.Event W)) (ready : Bank W) (saved : Memory W),
    traceCost snap.events ≤ wideStartupBudget W count ∧ Runs pub mac readBroadcast snap.registers snap.mem events ready saved ∧
    traceCost events ≤ f.readTicks ∧ f.Stable (readings ready) ∧ (saved dst).val = 1 ∧
    (∀ i : Fin 31, saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, saved ((pub 0).val+31+i.val) = extension i) ∧ JointHeader.FlatAt saved dst bits ∧
    ProfilePaths pinGeometry loc.guessWidth pub mac (Function.update ready 10 (saved dst)) saved ok clock dest words
      (fun guess after => ∀ i < fresh, after i = preparedMemory loc (extendGuess guess) saved loc.count i)

section

variable {reserve o b W : ℕ}
variable {R r literal d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r literal d link inner n Edge) (L : WireLayout (R+1) r link)
variable (t : Table (Fin reserve ⊕ Fin 0) o b)
variable (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ)
local notation "bits" => profileHeader profile decl extra
local notation "table" => t
variable (extBits : Exterior R r link → Bool)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ib hb sb dst : ℕ)
local notation "loc" => G.pinLayout u ib hb sb
local notation "f" => G.transferFrame u L.header dst
local notation "F" => G.processorFields u pin extBits ib hb sb
variable (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (A : AdviceLayout)
variable (pre : List (Word W)) (old : Fin 81 → Word W) (fresh off ell : ℕ)
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extension" => Allocation.fields old fresh reserve (Table.size table) o b off ell
local notation "boot" => FiniteBoot.bootStripe A f (pre.length+81)
local notation "codeBits" => serialized (packet (w := W) fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (profileSources f))
variable (D : Packing.Directory.Layout) (head free : ℕ) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
/-- Run the wide boot and common broadcast, then check the actual serialized
geometry table. The result retains all native register, header and low-memory
readbacks, for every returning private pin trace. -/
theorem wide_table_boot (length : (bits).length = L.header)
    (common : ∀ j, (L.exteriorEquiv extBits).broadcast j = headerBits bits length)
    (scalar : PacketFrame loc f A pre.length W (fun _ => 0) (operand pub)) (fit : (f).Fits W (pub 0).val)
    (count : A.count = (pre.length+81)*W) (bootRoom : A.offset+FiniteBoot.width A.count (f).processors ≤ (f).literal)
    (space : ExtendedFrame.Fits W (pub 0).val A.dst pre.length)
    (image : JointImage D head free boot st (serialized (pre++List.ofFn extension)) codeBits strings u.val F)
    (frameEnd : (pub 0).val+112 ≤ dst) (profileEnd : dst+1+reserve ≤ fresh)
    (width : b ≤ W) (positive : 0 < ell) (literalRoom : off+ell ≤ (f).literal)
    (capacity : GeometryOutput.packetCount reserve (table).size o b*W ≤ (f).processors*ell)
    (stop : Allocation.stop fresh reserve (table).size o b W < 2^W)
    (inputClear : PinClear loc 0 (F).header.length) (frameClear : PinClear loc (pub 0).val 112)
    (headerClear : PinClear loc dst (bits).length) (pinWidth : (loc).width ≤ (loc).count) (loopFit : LoopFits W loc) :
    let ok := GeometryOutput.validBit t (Sum.elim profile Fin.elim0)=true
    CheckedProfileBoot G u pin extBits ib hb sb L.header dst pub mac bank A.count extension bits ok
      ((pinSetup.slots+17*(loc).count+1)+GeometryAdviceRate.ticks (table).size reserve o b W) fresh
      (Allocation.dest fresh reserve (table).size o b) (nativeTableWords t profile) := by
  intro ok
  obtain ⟨snap,frame,extAt,coreAt,paid⟩ := wideBootSnapshot_fields G u pin extBits ib hb sb L.header dst pub mac bank A pre extension
    D head free st codeBits strings scalar fit count bootRoom space image
  have hw : 0 < W := by
    have bound : 1 < 2^W := (by omega : 1 ≤ (pub 0).val+112).trans_lt space.frameBound
    by_contra! bad; rw [Nat.eq_zero_of_le_zero bad] at bound; omega
  obtain ⟨events,ready,saved,read,time,stable,copied,values⟩ :=
    JointHeader.native_copy L G u pin extBits bits length common
      ib hb sb dst pub mac snap.registers snap.mem hw snap.input frame.broadcast fit
  have flat := flatAt_of_values hw saved dst bits values
  have mode := values ⟨0,by simp [profileHeader,padded]⟩
  have modeOne : (saved dst).val = 1 := by simpa [profileHeader,padded,NatState.ofWords,readings] using mode
  have keep (i : ℕ) (hi : i < dst) : saved i = snap.mem i := by
    apply Fin.ext
    exact (congrFun copied i).trans ((f).copied_before _ _ _ hi)
  have frameKeep (i : ℕ) (hi : i < 112) : saved ((pub 0).val+i) = snap.mem ((pub 0).val+i) := keep _ (by omega)
  have core (i : Fin 31) : saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) :=
    (frameKeep _ (by have := i.isLt; omega)).trans (coreAt i)
  have ext (i : Fin 81) : saved ((pub 0).val+31+i.val) = extension i :=
    (keep _ (by have := i.isLt; omega)).trans (extAt i)
  have seen : (F).ContainsInput saved := by
    have before : (F).header.length ≤ (pub 0).val := by rw [Pins.ProcessorFields.header_length,scalar.input_extent]; exact fit.input
    exact fun a ha => (keep _ (by omega)).trans (snap.input a ha)
  let rp : ReferencePacket W d := ⟨pre,extension,pin⟩
  let claims : Fin (R+1) → Fin 0 → ℕ := fun _ i => i.elim0
  have hp : ProfileOperands F f A rp pub (padded (evaluation (List.ofFn profile++decl) 0 claims) extra) saved := by
    refine ⟨seen,frame.congr (fun i hi => congrArg Fin.val (frameKeep i (by omega))),ext,?_⟩
    exact (profileHeader_eval (teams := R+1) profile decl extra) ▸ flat
  have alloc : ProfileAllocation F f rp pub D head free u.val boot (serialized (pre++List.ofFn extension)) strings table fresh off ell old :=
    ⟨image,rfl,fit,frameEnd,profileEnd,width,positive,literalRoom,capacity,stop⟩
  have headerClear' : PinClear loc dst (padded (evaluation (List.ofFn profile++decl) 0 claims) extra).length :=
    (profileHeader_eval (teams := R+1) profile decl extra) ▸ headerClear
  exact ⟨snap,events,ready,saved,paid,read,time,stable,modeOne,core,ext,flat,
    profile_paths_table t F f A rp pub mac (Function.update ready 10 (saved dst)) saved
      profile decl 0 extra claims hp D head free u.val boot (serialized (pre++List.ofFn extension)) strings
      fresh off ell old alloc inputClear frameClear headerClear' pinWidth loopFit⟩

end

variable {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V] {active reserve o b W : ℕ}
variable {R r literal d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r literal d link inner n Edge) (L : WireLayout (R+1) r link)
variable (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fits : active ≤ reserve)
variable (emit : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool)
variable (profile : Fin reserve → Bool) (decl : List Bool) (extra : ℕ)
local notation "bits" => profileHeader profile decl extra
local notation "table" => geometryTable history order fits emit x
variable (extBits : Exterior R r link → Bool)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ib hb sb dst : ℕ)
local notation "loc" => G.pinLayout u ib hb sb
local notation "f" => G.transferFrame u L.header dst
local notation "F" => G.processorFields u pin extBits ib hb sb
variable (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (A : AdviceLayout)
variable (pre : List (Word W)) (old : Fin 81 → Word W) (fresh off ell : ℕ)
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extension" => Allocation.fields old fresh reserve (Table.size table) o b off ell
local notation "boot" => FiniteBoot.bootStripe A f (pre.length+81)
local notation "codeBits" => serialized (packet (w := W) fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (profileSources f))
variable (D : Packing.Directory.Layout) (head free : ℕ) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 3500 in
/-- The real wide boot and broadcast expose the canonical public profile at its physical
address and the exact geometry source words, retaining the original processor input. Every
return of the following actual pin and geometry code is characterized on that state. -/
theorem wide_profile_boot (length : (bits).length = L.header)
    (common : ∀ j, (L.exteriorEquiv extBits).broadcast j = headerBits bits length)
    (scalar : PacketFrame loc f A pre.length W (fun _ => 0) (operand pub)) (fit : (f).Fits W (pub 0).val)
    (count : A.count = (pre.length+81)*W) (bootRoom : A.offset+FiniteBoot.width A.count (f).processors ≤ (f).literal)
    (space : ExtendedFrame.Fits W (pub 0).val A.dst pre.length)
    (image : JointImage D head free boot st (serialized (pre++List.ofFn extension)) codeBits strings u.val F)
    (frameEnd : (pub 0).val+112 ≤ dst) (profileEnd : dst+1+reserve ≤ fresh)
    (width : b ≤ W) (positive : 0 < ell) (literalRoom : off+ell ≤ (f).literal)
    (capacity : GeometryOutput.packetCount reserve (table).size o b*W ≤ (f).processors*ell)
    (stop : Allocation.stop fresh reserve (table).size o b W < 2^W)
    (inputClear : PinClear loc 0 (F).header.length) (frameClear : PinClear loc (pub 0).val 112)
    (headerClear : PinClear loc dst (bits).length) (pinWidth : (loc).width ≤ (loc).count) (loopFit : LoopFits W loc) :
    let ok := validProfile order fits (fun q => history.eval (Sum.elim x q) (.inr ()) = true) profile
    CheckedProfileBoot G u pin extBits ib hb sb L.header dst pub mac bank A.count extension bits ok
      ((pinSetup.slots+17*(loc).count+1)+GeometryAdviceRate.ticks (table).size reserve o b W) fresh
      (Allocation.dest fresh reserve (table).size o b) (emittedWords history order fits emit x profile) := by
  intro ok
  obtain ⟨guard,words⟩ := geometry_semantics history order fits emit x profile
  simpa only [guard,words] using wide_table_boot G L table profile decl extra extBits u pin ib hb sb dst pub mac bank A
    pre old fresh off ell D head free strings length common scalar fit count bootRoom space image frameEnd profileEnd
    width positive literalRoom capacity stop inputClear frameClear headerClear pinWidth loopFit

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallGeometry
section
/-! # Installing the cube header after the actual public geometry program

Geometry preserves the primary scalar fields and ends before the secondary
header reservation. The native initializer writes the actual thirteen words
and supplies the exact frame read by the dynamic declaration decoder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM PackedHistoryCircuit TeamContraction.ProcessorSlots

/-- Decoder layout read from the static cube header and the copied common broadcast. -/
def Inputs.decoder (l : Inputs) (broadcast : ℕ) : HeaderDecode.Layout :=
  ⟨l.header,broadcast+1+l.profile,l.d,l.a,Nat.clog 2 l.a,Nat.clog 2 (l.cap+1),l.cap,
    l.header+13+l.entries,l.header+13+2*l.entries⟩

/-- All addressed frame words for dynamic decoding after static installation.
The grouping coordinate still occupies the initial zero field. -/
theorem Inputs.decoder_at (l : Inputs) (n bits broadcast : ℕ) (p : Arg → ℕ) (mem : ℕ → ℕ)
    (load : l.Loaded p mem) (start : frameField p mem 25 = broadcast)
    (separate : p 0 + 112 ≤ l.header) :
    HeaderDecode.AtFrame (l.decoder broadcast) p (l.image n bits mem) := by
  have frame (k : ℕ) (hk : k < 112) :
      frameField p (l.image n bits mem) k = frameField p mem k := by
    simp [frameField,Inputs.image,show ¬(l.header ≤ p 0+k ∧ p 0+k < l.header+13) by omega]
  have cell (k : ℕ) (hk : k < 13) :
      l.image n bits mem (l.header+k) = l.value n bits k := by
    simp [Inputs.image,hk]
  exact ⟨(frame 63 (by decide)).trans load.header,(frame 59 (by decide)).trans load.d,
    by change frameField p (l.image n bits mem) 25 + 1 + l.image n bits mem (l.header+9) = broadcast+1+l.profile
       rw [frame 25 (by decide),start,cell 9 (by decide)]; rfl,
    cell 1 (by decide),cell 2 (by decide),cell 3 (by decide),cell 4 (by decide),
    cell 10 (by decide),cell 11 (by decide),cell 12 (by decide)⟩

/-- The static initializer follows any real accepted geometry execution. Its
inputs come from the original pinned extension, which the execution preserves.
The resulting memory is the exact header image and satisfies the native
decoder's addressed input contract. -/
theorem install_after_geometry {w D o : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {rp : ReferencePacket w D}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool}
    {original result : Memory w} {r after : Bank w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (inputs : ProfileOperands P f A rp pub bits original)
    (geometry : GeometryReturn pub mac r original fresh dest clock out trace after result)
    (old : Fin 81 → Word w) (profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : rp.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    (frameRoom : (pub 0).val+112 ≤ fresh) (profileFit : profile < 2^w) (blockFit : h*b < 2^w)
    (selectorBits : ℕ) :
    let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
    l.Fits w n selectorBits (pub 0).val →
      BoundedRun pub mac (install n selectorBits) after result (l.cost n selectorBits) (fun z =>
        z.mem = l.image n selectorBits (readings result) ∧
        HeaderDecode.AtFrame (l.decoder f.dst) (readings pub) z.mem) := by
  intro l fit
  have installed (j : Fin 81) : result ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j :=
    (geometry.preserved _ (by have := j.isLt; omega)).trans ((inputs.extension j).trans (congrFun pins j))
  obtain ⟨loaded,_⟩ := resident_inputs pub result old fresh profile gates outputs width off ell d n blocks b h s
    installed fit profileFit blockFit
  have start : frameField (readings pub) (readings result) 25 = f.dst :=
    (congrArg Fin.val (geometry.preserved ((pub 0).val+25) (by omega))).trans inputs.frame.broadcast.2.2.2.2.2.2
  have apart : (pub 0).val+112 ≤ l.header := by
    dsimp [l,geometryInputs,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  apply (install_run pub mac after result l loaded fit).mono le_rfl
  intro z hz
  exact ⟨hz,hz ▸ l.decoder_at n selectorBits f.dst (readings pub) (readings result) loaded start apart⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderGeometryRun
section
/-! # Building the physical cube declaration after geometry reconstruction

The preceding geometry return preserves the copied physical prefix and the
reference-packet extension. Static installation writes the secondary cube
header. Dynamic decoding reads the actual transmitted coordinate and compact
row words, writing the dense table and its column sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.DeclarationBits PackedHistoryCircuit
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- The two consecutive native stages that materialize the public declaration
before any group loads or team assignments are computed. -/
def prepare (n selectorWidth : ℕ) : RoutingISA.Code := .seq (install n selectorWidth) HeaderDecode.program

/-- Starting from a true geometry return, the actual saved common-header bits
and pinned length metadata supply both phases of the declaration preparation. -/
theorem prepare_after_geometry {w D o : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {rp : ReferencePacket w D}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original result : Memory w}
    {r after : Bank w} {fresh dest clock : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (geometry : GeometryReturn pub mac r original fresh dest clock out trace after result)
    (old : Fin 81 → Word w) (gates outputs width off ell d n blocks B h s selectorWidth : ℕ)
    (G : List Bool) (fields : List (List Bool)) (pad : ℕ)
    (decl : Broadcast n d (declarationCap n d blocks B h s)) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) fields) pad
    let stat := geometryInputs fresh G.length gates outputs width w d n blocks B h s
    let dyn := stat.decoder f.dst
    ProfileOperands P f A rp pub raw original →
      rp.extension = jointFields old fresh G.length gates outputs width off ell d n blocks B h s →
      (pub 0).val+112 ≤ fresh → f.dst+raw.length ≤ fresh → G.length < 2^w → h*B < 2^w →
      stat.Fits w n selectorWidth (pub 0).val → HeaderDecode.Fits dyn w → d*d*stat.cap < 2^w →
      TestRun pub mac (prepare n selectorWidth) after result
        (stat.cost n selectorWidth+(HeaderDecode.cost dyn + HeaderTotals.cost (n+1) (d*d)))
        (readCode (n+1) decl.1 < n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = dyn.finalImage (stat.image n selectorWidth (readings result)) ∧
          z.mem (stat.header+5) = readCode (n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn data pins prim before prof bit fit room sumRoom
  have hin := install_after_geometry data geometry old G.length gates outputs width off ell d n blocks B h s
    pins prim prof bit selectorWidth fit
  have low : fresh ≤ stat.header := by
    dsimp [stat,geometryInputs,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,
      GeometryAdvice.Allocation.dense,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]
    omega
  have hHead : stat.header+12 < 2^w := by
    have hf := fit.bank
    change stat.header+13+2*stat.entries+stat.a < 2^w at hf
    omega
  have roomTotals : dyn.totals+dyn.a ≤ 2^w := fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  apply ((hin.asTest (install_deterministic ..)).seq (fun u mu hi => ?_)).mono le_rfl
    (by simp only [true_and]; exact Iff.rfl) (fun _ hh => hh)
  have hmem : readings mu = stat.image n selectorWidth (readings result) := hi.1
  have hf : FlatAt mu f.dst raw := by
    intro j
    apply Fin.ext
    change readings mu (f.dst+j.val) = _
    rw [hmem]
    have below : f.dst+j.val < fresh := by have := j.isLt; omega
    have same : stat.image n selectorWidth (readings result) (f.dst+j.val) = readings result (f.dst+j.val) := by
      simp [Inputs.image,show ¬(stat.header ≤ f.dst+j.val ∧ f.dst+j.val < stat.header+13) by omega]
    rw [same]
    exact congrArg Fin.val ((geometry.preserved _ below).trans (data.header j))
  have hw : 0 < w := by by_contra! hz; have hsmall := room.small; simp [Nat.eq_zero_of_le_zero hz] at hsmall
  have hd := program_from_copy decl G fields pad stat.header f.dst dyn.dense dyn.totals pub mac u mu hf hw room
    hi.2 (by omega) hHead roomTotals (.inl disjoint) (.inl dhead) sumRoom
  apply hd.mono le_rfl Iff.rfl
  intro z hz
  exact ⟨hz.1.trans (congrArg dyn.finalImage hmem), hz.2⟩

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowDecoderRoom
section
/-! # Word and address bounds of the native declaration decoder

The last compact cursor is determined by the length of the declaration in the
copied common spelling. The two dense tables begin after the whole copy. The
reservation for all ordered pair views bounds even the sum of arbitrary legal
claims, prior to the comparison with physical row lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall TeamContraction.JointHeader

/-- The decoder stops after the coordinate and the genuine upper-triangle
fields, exactly at the end of the declaration portion of the common header. -/
theorem decoderEnd_eq (stat : Inputs) (n saved : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) :
    (stat.decoder saved).start (stat.decoder saved).entries =
      saved+1+stat.profile+(DeclarationBits.spelling decl).length := by
  simp [HeaderDecode.Layout.start,HeaderDecode.Layout.entries,Inputs.decoder,
    DeclarationBits.fieldStart,axes,DeclarationBits.fieldsBefore_last,DeclarationBits.spelling_length,
    DeclarationBits.length,Nat.add_assoc]

/-- Static installation and the addressed extent of the common copy supply
every decoder width, counter, and disjointness condition. -/
theorem decoderFits_of_copy (stat : Inputs) (w n bits frame saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast n stat.d stat.cap)
    (axes : stat.a = n+1) (profile : stat.profile = geometry.length)
    (extent : saved+(padded (TeamContraction.JointHeader.spelling
      (geometry++DeclarationBits.spelling decl) claims) pad).length ≤ stat.header)
    (fit : stat.Fits w n bits frame) : HeaderDecode.Fits (stat.decoder saved) w := by
  have finish : (stat.decoder saved).start (stat.decoder saved).entries ≤ stat.header := by
    rw [decoderEnd_eq stat n saved decl axes,profile]
    simp [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling] at extent
    omega
  have bank := fit.bank
  change stat.header+13+2*stat.entries+stat.a < 2^w at bank
  refine ⟨by omega,fit.cap,Nat.clog_le_of_le_pow (by change stat.a ≤ 2^w; omega),
    Nat.clog_le_of_le_pow fit.cap.le,by change 0 < stat.a; omega,?_,?_,?_,?_,?_,?_,?_⟩
  · change stat.entries < 2^w
    omega
  · change stat.header+13+stat.entries+stat.entries ≤ 2^w
    omega
  · change stat.header+5 < 2^w
    omega
  · omega
  · left
    change stat.header+5 < stat.header+13+stat.entries
    omega
  · left
    change _ ≤ stat.header+13+stat.entries
    omega
  · right
    change _ ≤ stat.header+5
    omega

/-- An arbitrary column of legal claims fits before the native checker knows
whether those claims agree with the selectors. Each ordered pair view reserves
at least the declaration cap in the actual arena. -/
theorem columnSum_room (a : CubeArena.Layout) (w : ℕ) (high : a.stop < 2^w) :
    a.header.d*a.header.d*a.header.cap < 2^w := by
  have width : a.header.cap ≤ a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have h := Nat.mul_le_mul_left (a.header.d^2) width
  have ⟨_,_,_,_,eq,le⟩ := a.separated
  rw [pow_two] at h eq
  omega

/-- The packet bank covers all partial packet counts, even when a genuine
two-symbol choice is impossible. Ordered pair reservations cover the complete
selector prefix and exclusive declaration bound. -/
theorem staticFits_of_arena (a : CubeArena.Layout) (w frame : ℕ)
    (primary : frame+112 ≤ a.header.header) (alphabet : 0 < a.header.d)
    (stride : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s) (high : a.stop < 2^w) :
    a.header.Fits w a.n (Cube.Tally.selectorWidth a.n a.K a.h) frame := by
  let sq := a.header.d*a.header.d
  have sqpos : 0 < sq := Nat.mul_pos alphabet alphabet
  have ⟨_,_,_,_,views,cell⟩ := a.separated
  rw [pow_two] at views
  have viewsFit : sq*a.pairStride < 2^w := by dsimp [sq]; omega
  have pairPos : 0 < a.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have pairFit : a.pairStride < 2^w :=
    (Nat.le_mul_of_pos_left a.pairStride sqpos).trans_lt viewsFit
  have ⟨bank,space,powers⟩ := arenaExtents a
  have stopFit : a.packetEnd < 2^w := by
    change a.packetEnd+8+a.h ≤ a.powerBase at space
    omega
  have bankFit := bank.trans_lt stopFit
  refine ⟨?_,bankFit,(Nat.le_mul_of_pos_right sq pairPos).trans_lt viewsFit,?_,?_,?_⟩
  · unfold Inputs.packetBase at bankFit
    omega
  · have ch : a.header.d.choose 2 ≤ sq := by
      simpa only [sq,pow_two] using Nat.choose_le_pow a.header.d 2
    have power := (Nat.pow_le_pow_left ch a.n).trans (Nat.pow_le_pow_right sqpos (Nat.le_succ a.n))
    have cap : max 1 ((a.header.d.choose 2)^a.n) ≤ sq^(a.n+1) :=
      max_le (pow_pos sqpos _) power
    have room := (Nat.mul_le_mul_left (2*a.header.blocks) cap).trans
      (Nat.le_mul_of_pos_right _ stride)
    have endEq : a.packetEnd = a.header.packetBase+
        (2*a.header.blocks*sq^(a.n+1))*Cube.Tally.bankWidth a.n a.b a.h a.K a.s := by
      unfold CubeArena.Layout.packetEnd bankStop
      dsimp only [sq]
      ring
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega
  · unfold CubeArena.Layout.pairStride at pairFit
    omega

/-- The singleton bank bounds the physical block width and the public mean
array reserves one entry per product label. Thus both scalar operands of the
power/header boot fit whenever the actual arena fits. -/
theorem bootScalars_of_arena (a : CubeArena.Layout) (w : ℕ)
    (alphabet : 0 < a.header.d) (blocks : 0 < a.header.blocks) (high : a.stop < 2^w) :
    a.h*a.b < 2^w ∧ a.header.d^(a.n+1) < 2^w := by
  have labels : 0 < a.alphabet := pow_pos alphabet _
  have payload := (Nat.le_mul_of_pos_left (a.h*a.b) blocks).trans
    (Nat.le_mul_of_pos_left _ (pow_pos labels 2))
  have ⟨_,_,vertex,publicLe,views,cells⟩ := a.separated
  have single : a.alphabet^2*(a.header.blocks*(a.h*a.b)) ≤ a.vertexBase :=
    Nat.le_add_left _ _
  have counts := (arenaExtents a).2.2
  have table : a.alphabet ≤ a.powerBase := by
    unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  change _ ∧ a.alphabet < 2^w
  omega

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end
