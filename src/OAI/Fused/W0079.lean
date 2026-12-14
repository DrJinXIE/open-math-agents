-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0020
import OAI.Fused.W0066
import OAI.Fused.B0342x1
import OAI.Fused.B0299x1
import OAI.Fused.W0068
import OAI.Fused.B0298x1
import OAI.Computability.BorderVNP.DiagonalCheckedCellNative
import OAI.Fused.B0374x0
import Mathlib.Data.List.Forall2
import OAI.Fused.B0376x0

-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedTape
section
/-! # The wired polynomial row on the histories of the physical bit-frame machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance batchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

/-- Original routed box table on the actual initial state, chosen before
the input program's private literal values are installed. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.val.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The physical sewn layout on this particular public computation history.
It retains the actual cable-row ordering and saved frame data. -/
noncomputable abbrev network (q : (packHistory bottom M.epoch T).Index) :=
  enrichedSewnLayout (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed q

/-- All true private parameters, unary uses and gadget positions read on
the public state's actual sewn network. -/
noncomputable def tags (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    Tracked (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network p fit position free count M bottom installed q) :=
  enrichedSewnTerm (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos (base p fit W position bottom installed) hg q z

/-- The full sum over the compiler's enriched histories, including every
field assignment and both copies of the original private cable coordinates. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) pin z) :
    substituted E k s (SewnTape.wiring p fit free pins).slot pin = ∑ q : (packHistory bottom M.epoch T).Index,
      ∑ z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position,
        ((tags p fit W position free count M bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_groups count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_enriched_sewn (SewnTape.wiring p fit free pins)
    axes gridDepth order position count M bottom installed y hy pos (base p fit W position bottom installed)
    values lookup hg pin bank delivered))
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro ext _
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedEnrichedTape
section
/-! # Numbered formal row on the actual public bit-frame execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance numberedBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The public rows retain their actual per-branch sparse names and saved bits. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (SewnTape.teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (SewnTape.wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (SewnTape.teamNumber _ T copies R count) (SewnTape.wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq p fit W position free count M bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedSiteWiring
section
/-! # The true processor literal used by the enriched parse network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP

variable {pc reg operands routines R r w a : ℕ}

/-- The original literal field after the two compact cut lengths. It contains
the startup row's actual address, sorter block size, program-specific registers,
public operands, packet advice and all remaining literal bits. -/
def SiteData.enrichedFree (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (n ec link : ℕ) :
    Fin (R+1) → Fin r → Fin (setupWidth (w+1) n+(prefixCapacity r operands reg w n+1+a)) → Bool :=
  fun u j => entryTail (w+1) n
    (j.val*entryStride physical (w+1) n (prefixCapacity r operands reg w n+1+a) R link)
    (2^ec) (data.siteBits P n ec u j)

/-- The native RAM's sorter and the enriched private verifier use identical
wiring with these tails, for every packet placement and every later pin. -/
theorem wiringWith_enriched (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (k pins link ec : ℕ)
    (fit : fitsWith physical reg operands r w a R link (k+1) ec) :
    wiringWith physical P data pins link (k+1) ec fit =
      Diagonal.CellEntries.SewnTape.wiring (regs := reg) (w := w) (ec := ec) (width := w+1)
        physical fit (data.enrichedFree physical P (k+1) ec link) pins := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedPacketGeometry
section
/-! # The sewn packet geometry precedes the literal tails of its actual wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 6000 in
/-- The packet placement and all retained row coordinates depend only on the
fixed tape dimensions. Every later literal array uses that same sewn network. -/
theorem network_prewired (q : (packHistory bottom M.epoch T).Index) :
    network (pins:=pins) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width)
      (axes:=axes) (gridDepth:=gridDepth) p fit position free count M bottom installed q =
      enrichedSewnLayout (tapeTemplate (R:=R) (r:=r) (regs:=regs) (w:=rw) (e:=ec) (width:=width)
        (k:=k) (a:=a) (link:=link) p fit pins) axes gridDepth order position count M bottom installed q := rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedNativeRows
section
/-! # True native subtotal columns of each fully assigned enriched history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativeRowBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))


open BorderVNP.Cube.Physical ParseTable
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

variable {U : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U) (i : Pin)
    (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)

/-- Subtotals emitted by the current owner of each packed site and packet
vertex, with the grammar and dense scalar IDs used by the actual reader. -/
noncomputable def nativeRow :=
  Assigned.nativeRow (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Original batch-indexed term, with its scalar columns numbered by the
same dense table directory the packet lookup uses. -/
noncomputable abbrev nativeTally :=
  (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).numberScalars scalar

/-- Exact identity on the original use bits and true lookup multiplicities. -/
theorem nativePathTally_eq :
    Assigned.nativePathTally (network p fit position free count M bottom installed) packet
      (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
      (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v =
    nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v :=
  Assigned.nativeTally_eq (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Summing all current physical owners recovers the numbered columns of
the true fully assigned term (11.2). -/
theorem sum_nativeRow (j : Fin (Branch.pairedTableParameters (k+1) s + U)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v) t j :=
  Assigned.nativeRow_sum (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v j

/-- The present physical owners' contributions to an original grammar
parameter sum to that parameter's true formal exponent. -/
theorem sum_native_parameter (j : Fin (Branch.pairedTableParameters (k+1) s)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.castAdd U j)) =
    (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents j :=
  (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v
    (Fin.castAdd U j)).trans (DiagonalTallyRAM.tallyRow_parameter _ j)

/-- The scalar's total count includes every genuine use in a cell or a cube
packet, in the dense native position of the original scalar. -/
theorem sum_native_scalar (g : Gadget) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.natAdd (Branch.pairedTableParameters (k+1) s) (scalar g))) =
    ∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).counts t g := by
  refine (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v _).trans
    ((DiagonalTallyRAM.tallyRow_gadget _ (scalar g)).trans ?_)
  simp only [nativeTally,Tally.numberScalars,Equiv.symm_apply_apply]

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedAssignedBounds
section
/-! # Real parameter and scalar counts on the public program's own assigned paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance payloadBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- On the original wired parse network every hidden fine assignment has zero
scalar occurrences. Subdivision, the selected sorted stages, their saved
public records and exterior sewing preserve the true expanded payload bound. -/
theorem tags_payload (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    PayloadBound (tags p fit W position free count M bottom installed y hy pos hg q z).tags
      (M.historyFields bottom fields T q).payload := by
  let seed := base (Gadget := Gadget) p fit W position bottom installed
  have leaf : ∀ z, PayloadBound (seed z).tags fields.payload := by
    intro leaf v zz x g
    have hz := Tracked.cast_no_gadgets (W.bundle (Gadget := Gadget) position copies leaf) installed.symm
      (W.bundle_no_gadgets (Gadget := Gadget) position leaf) v zz x
    change (counters (((W.bundle (Gadget := Gadget) position copies leaf).castLayout installed.symm).tags v zz x)).2 g ≤ _
    rw [hz]
    exact Nat.zero_le _
  exact enrichedSewn_payloadBound (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom
    installed y hy pos seed hg q z (M.historyFields bottom fields T q).payload
    (EnrichedOuterReplay.terminal_payloadBound M y hy pos bottom seed fields leaf q z)

/-- Exact numerical certificate for the scalar coordinates of a numbered
path in (11.2), on the evaluator's own physical profile and packed cube. -/
theorem assigned_counts_bound (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (g : Gadget) :
    (∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u).counts t g) ≤
      (∑ v, (M.historyFields bottom fields T u.1).payload v) +
        Fintype.card (Packet cn cd (packet u.1).blocks × Vertex (cn+1)) :=
  Assigned.numbered_counts_le (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) (fun q => (M.historyFields bottom fields T q).payload)
    (tags_payload p fit W position free count M bottom installed y hy pos hg fields) i u g

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportBatchFiber
section
/-! # The ordered batch of checked reports and genuine private auxiliary tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

/-- Data fixed before an owned cell guesses its counts and source uses. -/
structure AssignedCell (l : ReportLayout) where
  /-- The per-cell report whose tape is filled with the guessed bits. -/
  report : ReportCell l
  /-- The directory before the bundle-use records are appended. -/
  initial : Directory
  /-- Number of private Boolean wires assigned by this cell. -/
  privateWires : ℕ
  /-- The values on those private wires. -/
  assignment : Fin privateWires → Bool
  /-- Boundary bits following the private assignment. -/
  boundary : List Bool
  /-- The ordered bundles whose uses are recorded in the report. -/
  bundles : List Bundle
  /-- Observed guard outcomes and their optional indices, in order. -/
  observations : List (Bool × Option ℕ)

variable {l : ReportLayout}

/-- Concatenate the private assignment and the boundary bits. -/
def AssignedCell.pre (s : AssignedCell l) := List.ofFn s.assignment ++ s.boundary

/-- Append bundle-use records after the private, boundary and count fields. -/
def AssignedCell.augmented (s : AssignedCell l) := appendRows s.initial
  (supplements (s.privateWires+s.boundary.length+l.gadgets*l.countWidth) s.bundles)

/-- The canonical report tail determined by the observations and bundle uses. -/
noncomputable def AssignedCell.spelling (s : AssignedCell l) :=
  canonicalTail s.observations l.gadgets l.countWidth s.pre s.bundles

/-- Local data of a genuine passing assignment, stated entirely in terms
of the stored source, true count range, and the actual typed clock. -/
structure AssignedCell.Passing (s : AssignedCell l) (w order : ℕ) : Prop where
  positiveWord : 0 < w
  unsigned : s.initial.SignFree
  layout : s.initial.reportedCounts=countFields (s.privateWires+s.boundary.length) l.gadgets l.countWidth
  seen : ∀ t, s.initial.guardedObservations (lookup (s.pre++t))=some s.observations
  core : ∀ b ∈ s.bundles, b.CorePass s.pre
  uses : (s.report.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  range : ∀ i ∈ s.observations.filterMap Prod.snd, i < l.gadgets
  fit : ∀ i : Fin l.gadgets, (s.observations.filterMap Prod.snd).count i.val < 2^l.countWidth
  widths : s.initial.ProfileWidths
  clock : ∀ x : Fin s.report.tailWidth → Bool,
    Copied.FitsClock s.augmented w order s.privateWires (s.boundary++List.ofFn x)

theorem AssignedCell.spelling_length {s : AssignedCell l} {w order : ℕ} (h : s.Passing w order) :
    s.spelling.length=s.report.tailWidth := by
  simp only [spelling,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,h.uses]

/-- The copied evaluator accepts this report on the augmented directory with the specified return. -/
def AssignedCell.Returns (s : AssignedCell l) (w order : ℕ) (r : ReportCell l) (ret : List Bool × Bool) : Prop :=
  Copied.Accepted s.augmented w order s.assignment (s.boundary++r.bits) ret.1 ret.2

/-- Classification at the arbitrary physical cursor of this cell in its
team's raw report choice stream. -/
theorem AssignedCell.native (s : AssignedCell l) (w order : ℕ) (h : s.Passing w order) :
    ∃ u : List Bool, ∀ (a : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool),
      s.Returns w order (s.report.withTape a p) ret ↔
      (s.report.withTape a p).bits=s.spelling ∧ ret=(u,false) := by
  obtain ⟨u,hu⟩ := fixed_native_cell s.report s.initial s.assignment s.boundary s.bundles s.observations
    h.unsigned h.layout h.seen h.core h.uses h.range h.fit h.positiveWord h.widths h.clock
  refine ⟨u,fun a p ret => ?_⟩
  rw [Returns,ReportCell.withTape_bits]
  rcases ret with ⟨t,sg⟩
  exact (hu (fun i => a (p+i.val)) t sg).trans (by simp only [Prod.mk.injEq]; rfl)

/-- Per-cell native tape and sign in exactly the order of the report batch. -/
def BatchReturns (w order : ℕ) : List (AssignedCell l) → List (ReportCell l) → List (List Bool × Bool) → Prop
  | [],[],[] => True
  | s::ss,r::rs,t::ts => s.Returns w order r t ∧ BatchReturns w order ss rs ts
  | _,_,_ => False

/-- All successful native cells in a team force exactly one raw report byte
string and exactly one residual tape per cell. Conversely these prescribed
choices return, with positive sign at every cell. -/
theorem batch_native (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    ∃ aux : List (List Bool), ∀ (a : ℕ → Bool) (p : ℕ) (returns : List (List Bool × Bool)),
      let rows := tapeCells a p (ss.map AssignedCell.report)
      BatchReturns w order ss rows returns ↔
        reportBits rows = ss.flatMap AssignedCell.spelling ∧ returns=aux.map (fun u => (u,false)) := by
  induction ss with
  | nil =>
    refine ⟨[],fun a p returns => ?_⟩
    cases returns <;> simp [tapeCells,BatchReturns,reportBits]
  | cons s ss ih =>
    obtain ⟨u,hu⟩ := s.native w order (ok s List.mem_cons_self)
    obtain ⟨us,hus⟩ := ih (fun s h => ok s (.tail _ h))
    refine ⟨u::us,fun a p returns => ?_⟩
    cases returns with
    | nil => simp [tapeCells,BatchReturns]
    | cons t ts =>
      simp only [List.map_cons,tapeCells,BatchReturns,hu,hus,reportBits,List.flatMap_cons,List.cons.injEq]
      have len : (s.report.withTape a p).bits.length = s.spelling.length := by
        rw [ReportCell.bits_length,ReportCell.withTape_tailWidth,s.spelling_length (ok s List.mem_cons_self)]
      constructor
      · rintro ⟨⟨hr,ht⟩,hs,hts⟩
        exact ⟨congrArg₂ List.append hr hs,ht,hts⟩
      · rintro ⟨eqn,ht,hts⟩
        obtain ⟨hr,hs⟩ := List.append_inj eqn len
        exact ⟨⟨hr,ht⟩,hs,hts⟩

/-- The canonical batch word always has the exact length of the report
arena. This lets a real native choice tape realize it, including an empty
batch, empty gadget fields and zero-use sites. -/
theorem batch_spelling_length (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    (ss.flatMap AssignedCell.spelling).length=(reportBits (ss.map AssignedCell.report)).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_cons,reportBits,List.length_append,ReportCell.bits_length]
    exact congrArg₂ Nat.add (s.spelling_length (ok s List.mem_cons_self)) (ih (fun v hv => ok v (.tail _ hv)))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReportFiber
section
/-! # The genuine all-team report preparation fiber for fixed passing cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM CellSparse
open scoped Classical

/-- The actual returning report prefix and the residual native cell choices.
The full native memory and registers are included in the uniqueness claim. -/
structure PreparedReturn (w : ℕ) where
  /-- Chronological events of the native report-preparation run. -/
  events : List (TeamRAM.Event w)
  /-- Register bank when report preparation returns. -/
  registers : Bank w
  /-- Memory when report preparation returns. -/
  memory : Memory w
  /-- Residual choice tape and sign bit of each private cell call, in report order. -/
  cells : List (List Bool × Bool)

/-- Inputs and source arena bounds at the report-guessing instruction. -/
structure ReportSetup {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (m : Memory w) (q : ReportCursor)
    (description : ℕ) (ss : List (AssignedCell l)) : Prop where
  framePointer : (pub 0).val=l.frame
  priorZero : q.prior=0
  seeded : l.seed q ss.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headersRoom : l.headers+6*ss.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  arena : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 (ss.map AssignedCell.report)) q l.headers (readings m)

/-- Successful native report producer and successful fixed-payload cell
returns, using the original event choice stream at the actual site cursor. -/
def PreparedReturn.Passing {l : ReportLayout} {w : ℕ} (p : PreparedReturn w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (order : ℕ) (ss : List (AssignedCell l)) : Prop :=
  Runs pub mac prepareCellReports s m p.events p.registers p.memory ∧
    BatchReturns w order ss (tapeCells (lookup (p.events.flatMap TeamRAM.Event.choices)) 0
      (ss.map AssignedCell.report)) p.cells

private theorem slice_read (xs : List Bool) {n : ℕ} (hn : xs.length=n) : reportSlice (lookup xs) 0 n=xs := by
  subst n
  apply List.ext_getElem
  · simp [reportSlice]
  · intro i hi hi'
    simp [reportSlice,lookup,List.head?_drop]

/-- A fixed passing set of private/core assignments has one report preparation
history, one resulting memory, and one positive native auxiliary tape at each
cell. Every native return is covered by the actual decoder before applying
the private acceptance conditions. -/
theorem prepare_checked_image {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (let rows := tapeCells (lookup (ss.flatMap AssignedCell.spelling)) 0 (ss.map AssignedCell.report)
       traceCost p.events ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
       readings p.memory = Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  let cs := ss.map AssignedCell.report
  let expected := ss.flatMap AssignedCell.spelling
  let a := lookup expected
  let rows := tapeCells a 0 cs
  have n := batch_spelling_length w order ss ok
  have eb : reportBits rows=expected := (tapeCells_bits a 0 cs).trans (slice_read expected n)
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let choices := aux.map fun u => (u,false)
  obtain ⟨ev,t,mt,run,trace,cost,img⟩ := prepareCellReports_runs pub mac s m l rows q description setup.framePointer setup.priorZero
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.headersRoom) setup.rawRoom (setup.arena a)
  have stream := trace.2.1.trans eb
  let p : PreparedReturn w := ⟨ev,t,mt,choices⟩
  have checkedTrace := trace
  rw [eb] at checkedTrace
  refine ⟨p,⟨run,?_⟩,checkedTrace,?_,⟨cost,img⟩,?_⟩
  · change BatchReturns w order ss (tapeCells (lookup (ev.flatMap TeamRAM.Event.choices)) 0 cs) choices
    rw [stream]
    exact (haux a 0 choices).mpr ⟨eb,rfl⟩
  · intro ret hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · rintro ⟨ev',t',mt',choices'⟩ ⟨run',pass'⟩
    obtain ⟨b,covered,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description setup.framePointer setup.priorZero
      (by simpa only [cs,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
      (by simpa only [cs,List.length_map] using setup.headersRoom) setup.rawRoom setup.arena run'
    let bs := ev'.flatMap TeamRAM.Event.choices
    have bl : bs.length=(reportBits cs).length := by
      have e := covered.2.1.trans (tapeCells_bits b 0 cs)
      simp only [bs,e,reportSlice,List.length_ofFn]
    have actual := (haux (lookup bs) 0 choices').mp pass'
    have be : bs=expected := (slice_read bs bl).symm.trans
      ((tapeCells_bits (lookup bs) 0 cs).symm.trans actual.1)
    obtain ⟨rfl,rfl,rfl⟩ := prepareCellReports_unique run' run (be.trans stream.symm)
    have er : choices'=choices := actual.2
    subst choices'
    rfl

/-- The true producer and every private call determine a unique path over this
fixed passing team assignment. -/
theorem prepare_checked_unique {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  obtain ⟨p,run,trace,sign,_,unique⟩ := prepare_checked_image pub mac s m q description order ss setup ok
  exact ⟨p,run,trace,sign,unique⟩

/-- The whole team product, at a fixed physical routing/payload assignment.
There is exactly one family of returning native report histories and private
residual tapes, with the canonical bits and positive event signs at each team. -/
theorem all_team_checked_reports {Team : Type*} {w : ℕ} (l : Team → ReportLayout)
    (pub : Team → Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Team → Bank w) (memory : Team → Memory w) (q : Team → ReportCursor)
    (description : Team → ℕ) (order : ℕ) (ss : ∀ t, List (AssignedCell (l t)))
    (setup : ∀ t, ReportSetup (pub t) (memory t) (q t) (description t) (ss t))
    (ok : ∀ t v, v ∈ ss t → v.Passing w order) :
    ∃! paths : Team → PreparedReturn w, ∀ t, (paths t).Passing (pub t) mac (regs t) (memory t) order (ss t) := by
  choose p hp using fun t => prepare_checked_unique (pub t) mac (regs t) (memory t) (q t) (description t) order
    (ss t) (setup t) (ok t)
  exact ⟨p,fun t => (hp t).1,fun paths passing => funext fun t => (hp t).2.2.2 _ (passing t)⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveReportChoices
section
/-! # Canonical physically received report fields and residual native choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse DiagonalResidueRAM
open scoped Classical

variable {w order : ℕ} {l : ReportLayout} (ss : List (AssignedCell l))
    (ok : ∀ v ∈ ss, v.Passing w order)

/-- All received counts and use flags and all residual private choices at the
fixed original assignments. The erased geometry is the received geometry. -/
abbrev ReportChoice (w order : ℕ) (ss : List (AssignedCell l)) :=
  {v : ReportAssignments (ss.map AssignedCell.report) × List (List Bool × Bool) //
    BatchReturns w order ss v.1.val v.2}

include ok in
/-- There is exactly one passing physically addressed assignment, including
the residual choice tapes of all its cells. Its native report stream consists
of the canonical count and use spellings, with positive signs throughout. -/
theorem reportChoice_unique : ∃ z : ReportChoice w order ss,
    reportBits z.val.1.val=ss.flatMap AssignedCell.spelling ∧
      (∀ t∈z.val.2, t.2=false) ∧ ∀ y : ReportChoice w order ss,y=z := by
  let cs := ss.map AssignedCell.report
  let spell := ss.flatMap AssignedCell.spelling
  have len := batch_spelling_length w order ss ok
  let tape : ReportTape cs := fun i => spell[i.val]'(i.isLt.trans_eq len.symm)
  have spelling : List.ofFn tape=spell := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans len.symm
    · intro j hj _; simp [tape]
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let rows := reportAssignmentEquiv cs tape
  let ret := aux.map fun u => (u,false)
  have actual (a : ReportTape cs) (r : List (List Bool × Bool)) :
      BatchReturns w order ss (cellsOfTape cs a) r ↔
      reportBits (cellsOfTape cs a)=spell ∧ r=ret :=
    haux (fun i => if h : i < (reportBits cs).length then a ⟨i,h⟩ else false) 0 r
  have image : reportBits rows.val=spell := (cellsOfTape_bits cs tape).trans spelling
  let z : ReportChoice w order ss := ⟨(rows,ret),(actual tape ret).mpr ⟨image,rfl⟩⟩
  refine ⟨z,image,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    rfl
  · intro y
    let b := (reportAssignmentEquiv cs).symm y.val.1
    have rowEq : reportAssignmentEquiv cs b = y.val.1 := Equiv.apply_symm_apply ..
    have rowVal : cellsOfTape cs b = y.val.1.val := congrArg Subtype.val rowEq
    have witnessed := (actual b y.val.2).mp (rowVal ▸ y.property)
    have same : b=tape := List.ofFn_injective ((cellsOfTape_bits cs b).symm.trans (witnessed.1.trans spelling.symm))
    exact Subtype.ext (Prod.ext (rowEq.symm.trans (congrArg (reportAssignmentEquiv cs) same)) witnessed.2)

include ok in
/-- Transport the sole checked report assignment into the actual report-stage
return. The chronological choices and every resulting memory word are retained. -/
theorem reportChoice_native {pub : Arg → Word w} {m : Memory w} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m (ss.map AssignedCell.report) q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (y : ReportChoice w order ss) :
    let a := assignedReportReturnEquiv seed mac s y.val.1
    TraceOK a.val.1 (ss.flatMap AssignedCell.spelling) a.val.1.length ∧
      readings a.val.2.2=Function.update (cellImages y.val.1.val q (readings m))
        (l.frame+35) (cellOperands y.val.1.val q).length ∧ ∀ t∈y.val.2,t.2=false := by
  obtain ⟨z,bits,sign,unique⟩ := reportChoice_unique ss ok
  rw [unique y]
  obtain ⟨trace,image⟩ := assignedReportReturnEquiv_spec seed mac s z.val.1
  exact ⟨bits ▸ trace,image,sign⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveReportWeights
section
/-! # Recovering the accepted report choices from unscreened physical cell weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout} {w order : ℕ}

/-- Integer weight of the actual guessed private bank and the delivered report
on its original cell. -/
noncomputable def AssignedCell.reportWeight (s : AssignedCell l) (r : ReportCell l) : ℤ :=
  s.augmented.weight (lookup (s.pre++r.bits))

/-- The true sign-free checker is nonzero on an arbitrary stream exactly when
there is a genuine native residual choice for that stream. -/
theorem AssignedCell.nonzero_iff_returns (s : AssignedCell l) (h : s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    s.reportWeight (s.report.withTape a p) ≠ 0 ↔ ∃ t,s.Returns w order (s.report.withTape a p) t := by
  let r := s.report.withTape a p
  obtain ⟨u,result⟩ := s.native w order h
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  have weight := checked_report_weight r s.initial s.pre s.bundles s.observations h.unsigned (len ▸ h.layout)
    (h.seen r.bits) h.core (by simpa only [r,ReportCell.withTape,tapeBundles_useCount] using h.uses) h.range h.fit
  dsimp only at weight
  rw [len] at weight
  change s.augmented.weight (lookup (s.pre++r.bits)) ≠ 0 ↔ _
  change s.augmented.weight (lookup (s.pre++r.bits)) = (if r.bits=s.spelling then 1 else 0) at weight
  rw [weight]
  by_cases same : r.bits=s.spelling
  · refine ⟨fun _ => ⟨(u,false),(result a p _).mpr ⟨same,rfl⟩⟩,fun _ => ?_⟩
    rw [ite_eq_left same]
    decide
  · constructor
    · intro nonzero
      exact (nonzero (ite_eq_right same)).elim
    · rintro ⟨t,ret⟩
      exact (same ((result a p t).mp ret).1).elim

private theorem tapeRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    let rows := tapeCells a p (ss.map AssignedCell.report)
    List.Forall₂ (fun s r => s.reportWeight r ≠ 0) ss rows ↔ ∃ ts, BatchReturns w order ss rows ts := by
  induction ss generalizing p with
  | nil => exact ⟨fun _ => ⟨[],trivial⟩,fun _ => .nil⟩
  | cons s ss ih =>
    let r := s.report.withTape a p
    let tail := tapeCells a (p+s.report.tailWidth) (ss.map AssignedCell.report)
    have check := s.nonzero_iff_returns (ok s List.mem_cons_self) a p
    have rest := ih (fun v hv => ok v (.tail s hv)) (p+s.report.tailWidth)
    change List.Forall₂ _ (s::ss) (r::tail) ↔ ∃ ts, BatchReturns w order (s::ss) (r::tail) ts
    constructor
    · intro pair
      obtain ⟨hv,ht⟩ := List.forall₂_cons.mp pair
      obtain ⟨t,rt⟩ := check.mp hv
      obtain ⟨ts,rs⟩ := rest.mp ht
      exact ⟨t::ts,rt,rs⟩
    · rintro ⟨_ | ⟨t,ts⟩,h⟩
      · exact h.elim
      · exact .cons (check.mpr ⟨t,h.1⟩) (rest.mpr ⟨ts,h.2⟩)

/-- An arbitrary physical report assignment has the frozen number of rows. -/
theorem assignedRows_length {ss : List (AssignedCell l)} (r : ReportAssignments (ss.map AssignedCell.report)) :
    r.val.length=ss.length := by
  have same := congrArg List.length r.property
  simpa only [eraseReportBits,tapeCells_length,List.length_map] using same

/-- Unscreened received report fields pass on their owned cell weights if
and only if actual native choices exist for every cell. -/
theorem assignedRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (r : ReportAssignments (ss.map AssignedCell.report)) :
    (∀ i : Fin ss.length, (ss.get i).reportWeight (r.val.get (Fin.cast (assignedRows_length r).symm i)) ≠ 0) ↔
      ∃ ts, BatchReturns w order ss r.val ts := by
  let tape := (reportAssignmentEquiv (ss.map AssignedCell.report)).symm r
  have rows : cellsOfTape (ss.map AssignedCell.report) tape = r.val :=
    congrArg Subtype.val ((reportAssignmentEquiv (ss.map AssignedCell.report)).apply_symm_apply r)
  have same := tapeRows_iff ss ok (fun i => if h : i<(reportBits (ss.map AssignedCell.report)).length then tape ⟨i,h⟩ else false) 0
  change List.Forall₂ _ ss (cellsOfTape _ tape) ↔ ∃ ts,BatchReturns w order ss (cellsOfTape _ tape) ts at same
  rw [rows,List.forall₂_iff_get] at same
  constructor
  · intro h
    exact same.mp ⟨(assignedRows_length r).symm,fun i hi _ => h ⟨i,hi⟩⟩
  · intro h i
    exact (same.mpr h).2 i.val i.isLt (i.isLt.trans_eq (assignedRows_length r).symm)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReportBundles
section
/-! # Exact chronological source bundles of a returned physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports CellSparse
open scoped Classical

/-- Each source's restored selected-wire reads, in its original occurrence and
copy order, are exactly the bits prescribed by its private input prefix. -/
theorem physicalBundle_choiceList (b : Bundle) (body : List Factor) (pre : List Bool) :
    List.ofFn (physicalBundle b.header body b.factors (lookup pre)).uses = List.ofFn (b.useChoice pre) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
    exact (List.length_ofFn (f := b.useChoice pre)).symm
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    rfl

private theorem tapeBundles_choices {I : Type} (bs : I → Bundle) (body : I → List Factor)
    (old : I → ℕ → Bool) (pre : List Bool) (tape : ℕ → Bool) (rows : List I) (p : ℕ)
    (correct : (tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors
        (old j))).flatMap (fun b => List.ofFn b.uses) = useTape pre (rows.map bs)) :
    tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j)) =
      rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup pre) := by
  induction rows generalizing p with
  | nil => rfl
  | cons j tail ih =>
    let make := physicalBundle (bs j).header (body j) (bs j).factors
    let first := (make (old j)).withTape tape p
    have parts := List.append_inj
      (show List.ofFn first.uses ++ _ = List.ofFn ((bs j).useChoice pre) ++ _ from correct)
      (by
        simp only [first,make,ReportBundle.withTape,List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
        exact (List.length_ofFn (f := (bs j).useChoice pre)).symm)
    have bits := List.ofFn_injective (parts.1.trans (physicalBundle_choiceList (bs j) (body j) pre).symm)
    have head : first=make (lookup pre) := congrArg
      (ReportBundle.mk (bs j).header (body j) (positions (bs j).header.orig (bs j).factors)) bits
    exact congrArg₂ List.cons head (ih _ parts.2)

/-- An actual passing native return makes every source bundle of this cell
equal to its physical bundle on the retained private bits: immutable header,
one-copy body, marked positions, and every guessed use bit. -/
theorem AssignedCell.returned_bundles {l : ReportLayout} (s : AssignedCell l) {w n : ℕ} (pass : s.Passing w n)
    {I : Type} (rows : List I) (bs : I → Bundle) (body : I → List Factor) (old : I → ℕ → Bool)
    (inventory : s.bundles = rows.map bs)
    (stored : s.report.bundles=rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j))
    (tape : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool)
    (returns : s.Returns w n (s.report.withTape tape p) ret) :
    (s.report.withTape tape p).bundles =
      rows.map (fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup s.pre)) := by
  obtain ⟨_,classify⟩ := s.native w n pass
  let row := s.report.withTape tape p
  have spell := ((classify tape p ret).mp returns).1
  have split := List.append_inj (show countPart row.counts ++ row.bundles.flatMap (fun b => List.ofFn b.uses) =
      countPart (observationCounts s.observations l.gadgets l.countWidth) ++ useTape s.pre s.bundles from spell)
    (by simp only [countPart_length])
  have chosen := split.2
  rw [inventory] at chosen
  change tapeBundles tape (p+l.gadgets*l.countWidth) s.report.bundles=_
  rw [stored]
  apply tapeBundles_choices bs body old s.pre tape rows _
  simpa only [row,ReportCell.withTape,stored] using chosen

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
