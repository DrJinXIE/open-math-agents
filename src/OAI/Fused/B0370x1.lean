-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0370x0
import OAI.Fused.B0357

-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRoutingControls
section
/-! # The profile evaluator publishes the real routing image and secondary controls

The emitter uses the sewn state pins and the two shared constant wires. The cable, slot
and owned-cell arrays precede the 28 control words. Neither their literal values nor
addresses derived from the final gate count alter the length of the native program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin
open private spliceCore from OAI.Fused.B0264
open private compile_gates subst_gates prepend_gates from OAI.Fused.B0370x0

variable {X Y V S Z : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype S] [Fintype Z]
variable {s m n c d k w W j a o active reserve : ℕ}
variable (F : CellAddressCircuit.Fields s m n c d k w (S ⊕ Bool)) (hk : k ≤ w)
variable (old : Fin j → Fin s) (ports : Fin a → Fin n) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o w))

/-- Complete terminal word array over the real selected history pins. -/
noncomputable def controlEmitter (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) :=
  (routingEmitter F hk old ports (withPrivateViews F old (withControls controls rest))).subst (withSewnFields source)

/-- The actual profile decoder's output words supply all the sparse rows and the same
addressed secondary control vector, including the local report buffer capacity at slot 8. -/
theorem profile_controls (source : VerifierNetwork.Frame Z S) (controls : Fin 28 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W)
    (out : ∀ i, readings mem (origin+i.val) = value (fun b => (controlEmitter F hk old ports rest source controls).eval input (i,b))) :
    let y := (withSewnFields source).eval input
    Image F old ports y origin (readings mem) ∧
    (∀ i : Fin ((c+(j+c))+(28+o)), mem (origin+m*3+RoutingOutputs.count m c j a+i.val) =
      DiagonalResidueRAM.word W (value fun b => (withPrivateViews F old (withControls controls rest)).eval y (.inl (i,b)))) ∧
    ∀ i : Fin 28, readings mem (controlsBase origin m c j a+i.val) = (controls i).val := by
  intro y
  have raw (i : Fin (m*3+(RoutingOutputs.count m c j a+((c+(j+c))+(28+o))))) : mem (origin+i.val) =
      DiagonalResidueRAM.word W (value fun b => (full F hk old ports (withPrivateViews F old (withControls controls rest))).eval y (.inl (i,b))) := by
    apply Fin.ext
    rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width))]
    simpa only [controlEmitter,routingEmitter,Frame.subst_eval,Frame.select_eval,y,readings] using out i
  obtain ⟨image,fields⟩ := of_packed_words F hk width old ports _ y origin mem raw
  exact ⟨image,fields,controls_at F source input old controls rest origin mem width fields⟩

/-- Choosing the actual secondary control addresses after computing the program size on
a dummy vector is exact, even after the zero-padding test and original history guard. -/
theorem geometryTable_size_controls (history : VerifierNetwork.Frame (X ⊕ Y) (V ⊕ Unit))
    (order : Y ≃ Fin active) (fit : active ≤ reserve) (source : VerifierNetwork.Frame ((X ⊕ Fin reserve) ⊕ V) S)
    (x : X → Bool) (left right : Fin 28 → Fin (2^w)) :
    (geometryTable history order fit (controlEmitter F hk old ports rest source left) x).size =
      (geometryTable history order fit (controlEmitter F hk old ports rest source right) x).size := by
  have same : (controlEmitter F hk old ports rest source left).core.fragment.gates =
      (controlEmitter F hk old ports rest source right).core.fragment.gates := by
    apply subst_gates
    change (full F hk old ports (withPrivateViews F old (withControls left rest))).core.fragment.gates =
      (full F hk old ports (withPrivateViews F old (withControls right rest))).core.fragment.gates
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalRetainedEmitter
section
/-! # Terminal routing and packet output with the separately retained chronological tape

The canonical routing outputs depend on the terminal field bus. The complete cell
packet also reads the saved public history. Both buses are evaluated on the same
native input before the routing fields and packet programs are joined.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Z H Γ A : Type*} [Fintype Z] [Fintype H] [Fintype Γ] [Fintype A]
variable {s m n C d k w J P o u v : ℕ}

/-- Lift a field computation by wiring all its primary inputs to the first
part of the common terminal bus. This adds no gates. -/
noncomputable def lift (f : Frame Z A) : Frame (Z ⊕ H) A := f.subst (Frame.initial Sum.inl)

@[simp] theorem lift_size (f : Frame Z A) : (lift (H := H) f).size = f.size := by simp [lift]

@[simp] theorem lift_eval (f : Frame Z A) (z : Z → Bool) (h : H → Bool) (i : A) :
    (lift f).eval (Sum.elim z h) i = f.eval z i := by
  have eqn : (Frame.initial (Sum.inl : Z → Z ⊕ H)).eval (Sum.elim z h) = z := by funext j; simp
  simp only [lift,Frame.subst_eval,eqn]

/-- Hold only the additional pins fixed in the evaluation lemma. The emitted
program itself always reads them from its actual separately retained tape. -/
noncomputable def atExtra (f : Frame (Z ⊕ H) A) (h : H → Bool) : Frame Z A :=
  f.subst ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h)))

@[simp] theorem atExtra_eval (f : Frame (Z ⊕ H) A) (h : H → Bool) (z : Z → Bool) (i : A) :
    (atExtra f h).eval z i = f.eval (Sum.elim z h) i := by
  have eqn : ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h))).eval z = Sum.elim z h := by
    funext p; cases p <;> simp [StatementCircuit.Expr.eval]
  simp only [atExtra,Frame.subst_eval,eqn]

private theorem prepended {l : ℕ} (f : Frame Z (Fin l × Fin w)) (rest : Frame (Z ⊕ H) (Outputs o w))
    (r : Frame Z (Outputs o w)) (z : Z → Bool) (h : H → Bool)
    (same : ∀ j, rest.eval (Sum.elim z h) j = r.eval z j) (i : Outputs (l+o) w) :
    (GeometryOutput.prepend (lift f) rest).eval (Sum.elim z h) i = (GeometryOutput.prepend f r).eval z i := by
  rcases i with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [same]
  · exact (GeometryOutput.prepend_valid ..).trans ((same _).trans (GeometryOutput.prepend_valid ..).symm)

/-- Insert control words as aliases of the two shared constant input wires.
The packet's gate table does not depend on any chosen control address. -/
noncomputable def joinedControls (controls : Fin v → Fin (2^w))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) : Frame ((Z ⊕ Bool) ⊕ H) (Outputs (v+o) w) :=
  packet.withInput.select (Sum.elim (fun p => Fin.addCases
    (fun i => Sum.inl (.inl (.inr ((ParseBatchCounts.numberWords w).symm (controls i) p.2))))
    (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem joinedControls_first (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Fin v) (j : Fin w) :
    (joinedControls controls packet).eval (Sum.elim z h) (.inl (i.castAdd o,j)) = (controlWords controls).eval z (i,j) := by
  simp [joinedControls,controlWords]

@[simp] theorem joinedControls_rest (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) (i : Fin o) (j : Fin w) :
    (joinedControls controls packet).eval x (.inl (Fin.natAdd v i,j)) = packet.eval x (.inl (i,j)) := by simp [joinedControls]

@[simp] theorem joinedControls_valid (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) :
    (joinedControls controls packet).eval x (.inr ()) = packet.eval x (.inr ()) := by simp [joinedControls]

/-- Public addresses and the length-only control words precede the joined
private packet. The packet can read both current fields and retained rows. -/
noncomputable def privateControls (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    Frame ((Z ⊕ Bool) ⊕ H) (Outputs ((C+(J+C))+(v+o)) w) :=
  GeometryOutput.prepend (lift (privateViews F old)) (joinedControls controls packet)

theorem privateControls_size (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    (privateControls F old controls packet).size = (privateViews F old).size+packet.size := by
  simp [privateControls,joinedControls]

theorem privateControls_eval (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Outputs ((C+(J+C))+(v+o)) w) :
    (privateControls F old controls packet).eval (Sum.elim z h) i =
      (withPrivateViews F old (withControls controls (atExtra packet h))).eval z i := by
  apply prepended
  intro col
  rcases col with ⟨i,j⟩ | ⟨⟩
  · refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp
  · exact (joinedControls_valid ..).trans ((atExtra_eval ..).symm.trans (withControls_valid ..).symm)

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame Γ Z) (keep : Frame Γ H)

/-- One fixed native emitter on the original branch. The retained program is
compiled once alongside the terminal fields, before all numeric outputs are selected. -/
noncomputable def emitter : Frame Γ (Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :=
  let f := GeometryOutput.prepend (lift (CableTriples.frame F hk le_rfl))
    (GeometryOutput.prepend (lift (tail F hk old ports)) rest)
  (f.select Sum.inl).subst (parallelFrame src keep)

theorem emitter_size : (emitter F hk old ports rest src keep).size =
    src.size+keep.size+(CableTriples.frame F hk le_rfl).size+(tail F hk old ports).size+rest.size := by
  simp [emitter]
  omega

/-- The native retained emitter has the ordinary routing prefix and exactly
the new packet suffix evaluated on the same branch's real historical outputs. -/
theorem emitter_eval (y : Γ → Bool) (i : Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :
    (emitter F hk old ports rest src keep).eval y i =
      (full F hk old ports (atExtra rest (keep.eval y))).eval (src.eval y) (.inl i) := by
  have joined : (parallelFrame src keep).eval y = Sum.elim (src.eval y) (keep.eval y) := by
    funext z; cases z <;> simp
  simp only [emitter,Frame.subst_eval,Frame.select_eval,joined,full]
  apply prepended
  intro c
  apply prepended
  intro j
  exact (atExtra_eval ..).symm

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalRetainedReturn
section
/-! # Actual retained-terminal execution, original routing fields, and the compact packet address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM ParseBatchSort

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z) (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)

/-- Relabeling the additional inputs gives a comparison circuit with the
same number of gates as the actual rest program. -/
noncomputable def wiresOnly (extra : H → Z) : Frame Z (Outputs o w) := rest.subst (Frame.initial (Sum.elim id extra))

theorem emitter_size_relative (extra : H → Z) :
    (emitter F hk old ports rest src keep).size =
      keep.size+(terminalEmitter F hk old ports (wiresOnly rest extra) src).size := by
  rw [emitter_size]
  simp [terminalEmitter,full,wiresOnly]
  omega

/-- The fixed profile interpretation on the real public input and its checked
terminal output pins. -/
noncomputable def branch (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (x : X → Bool) (word : Fin reserve → Bool) : ((X ⊕ Fin reserve) ⊕ V) → Bool :=
  Sum.elim (Sum.elim x word) (fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j))

variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool)
local notation3 "y₀" => branch history order fit x word

/-- For proofs about the ordinary routing arrays the concrete, retained
execution can use the established exporter with the very same numerical outputs. -/
theorem emitted_eq :
    emittedWords history order fit (emitter F hk old ports rest src keep) x word =
      emittedWords history order fit (terminalEmitter F hk old ports (atExtra rest (keep.eval y₀)) src) x word := by
  funext i
  apply congrArg value
  funext j
  exact (emitter_eval F hk old ports rest src keep y₀ (i,j)).trans (by simp [terminalEmitter,branch])

variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
variable {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}

/-- The same native execution returns its routing image and every true joined
packet value. The output addresses are those used by the existing row producers. -/
theorem routing_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit (emitter F hk old ports rest src keep) x word) es after result) :
    Image F old ports (src.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, result (dest+m*3+RoutingOutputs.count m C J P+i.val) =
        DiagonalResidueRAM.word W (value fun j => rest.eval (Sum.elim (src.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  rw [emitted_eq] at run
  obtain ⟨_,_,image,other,_⟩ :=
    GeometryReturn.routing_image history order fit F hk width old ports (atExtra rest (keep.eval y₀)) src x word run
  exact ⟨image,fun i => (other i).trans (by simp [branch])⟩

/-- First RAM word of the actual packet output, following the fixed routing,
private-view and control words. -/
def packetBase (origin m C J P v : ℕ) := controlsBase origin m C J P+v

variable (B : Fields s m n C d k w (Z ⊕ Bool)) (controls : Fin v → Fin (2^w))
variable (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))

/-- The native placement stage returns the real packet words at the exact
following contiguous segment. Both current geometry and the old tape are
read on the same reserved profile branch. -/
theorem packet_return (width : w≤W)
    (run : GeometryReturn pub mac bank mem fresh dest clock
      (emittedWords history order fit
        (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    Image B old ports (sewn.eval y₀) dest (readings result) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J P v+i.val) =
        value (fun j => packet.eval (Sum.elim (sewn.eval y₀) (keep.eval y₀)) (.inl (i,j))) := by
  obtain ⟨img,other⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    history order fit x word width run
  refine ⟨img,fun i => ?_⟩
  have raw := other (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at raw
  have addr : packetBase dest m C J P v+i.val =
      dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+(v+i.val)) := by
    dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) width)))

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingDemandHeader
section
/-! # The raw demand bank and its actual scalar layout in the startup header

Ordinary operand nine supplies frame word eight. The four processor dimensions come
from the existing packet operands, while the five private/site dimensions come from
the installed extension. These words are enough to decode the actual directory reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction.ProcessorSlots Packing Packing.RoutingOutputs DiagonalResidueRAM
open private read_claim from OAI.Fused.B0325

/-- Install the first free workspace address as the demand-table base in ordinary operand nine. -/
def withDemandBase {W : ℕ} (other : Arg → Word W) (base : ℕ) : Arg → Word W :=
  Function.update other 9 (word W base)

/-- The actual ordinary and extended startup frame decodes the intended directory layout.
The native program writes its seven-word rows at the beginning of the reserved workspace. -/
theorem decoded_demand_header {W : ℕ} (D : Directory.Layout) (B : PacketOperands)
    (other : Arg → Word W) (base origin edges cells : ℕ) (mem : Memory W)
    (dims : D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link)
    (fit : B.Fits W) (baseFit : base < 2^W) (fields : 0 < D.fields) :
    let args := core (withDemandBase other base) origin edges cells
    let pub := B.bank args
    (∀ i : Fin 31, mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    DirectoryHeader D (pub 0).val mem →
    Directory.ISA.frameLayout (readings pub) (readings mem) = D ∧
      frameField (readings pub) (readings mem) 8 = base := by
  intro args pub stored ext
  have first (i : Fin 31) : frameField (readings pub) (readings mem) i.val =
      readings pub (Fin.ofNat 32 (i.val+1)) := congrArg Fin.val (stored i)
  have r1 : frameField (readings pub) (readings mem) 1 = D.teams :=
    (first 1).trans ((read_claim B args 2 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.1.symm)
  have r2 : frameField (readings pub) (readings mem) 2 = D.processors :=
    (first 2).trans ((read_claim B args 3 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.1.symm)
  have r3 : frameField (readings pub) (readings mem) 3 = D.literal :=
    (first 3).trans ((read_claim B args 4 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.1.symm)
  have r4 : frameField (readings pub) (readings mem) 4 = D.link :=
    (first 4).trans ((read_claim B args 5 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.2.symm)
  refine ⟨?_,?_⟩
  · dsimp only [Directory.ISA.frameLayout]
    rw [r1,r2,r3,r4]
    have high : frameField (readings pub) (readings mem) 70+1 = D.fields :=
      (congrArg (·+1) ext.fields).trans (Nat.sub_add_cancel fields)
    change ⟨D.teams,D.processors,D.literal,D.link,_,_,_,_,_⟩ = D
    rw [high]
    change ⟨D.teams,D.processors,D.literal,D.link,readings mem ((pub 0).val+67),
      readings mem ((pub 0).val+68),readings mem ((pub 0).val+69),readings mem ((pub 0).val+66),D.fields⟩ = D
    rw [ext.sites,ext.block,ext.description,ext.entries]
  · refine (first 8).trans ?_
    change (B.bank args 9).val = base
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase other base 9).val = base
    rw [withDemandBase, Function.update_self,word_val _ _ baseFit]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivatePlacement
section
/-! # The next native placement pass on each actual profile return

Use the physical return of the guarded history, its copied header and its 28 emitted
control words to run the private-placement instructions. The input consists of the real
cable triples, cell counts, private slots and live pairs from that return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {K s m n C d k b W a o guesses time origin : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 3500 in
/-- Every actual accepted history prefix runs the following native private-slot pass with
its certified linear charge. The indirect gap is read from the geometry output's eighth
control and the other dimensions from the actual retained public frame. -/
theorem profile_private_placement (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin a → P)
    (controls : Fin 28 → Fin (2^b)) (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b))
    (body : Code) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    (prior : (Fin guesses → Bool) → Memory W → Prop) :
    let head := (pub 0).val
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun guess after => prior guess after ∧ Header head origin m C D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D head after
    let gap := (controls 8).val
    let l := privateLayout head origin m C D.entries D.description gap
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    head+92 < 2^W → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+gap+D.entries*D.description < 2^W) →
    ∀ v : Returns body pub mac bank mem,
      BoundedRun pub mac PrivatePlacement.program v.val.2.1 v.val.2.2
        (PrivatePlacement.setup.slots+(D.entries*15+1)) (fun z => l.Image (readings v.val.2.2) D.entries z.mem) := by
  intro head words resident gap l paths frameRoom controlRoom bankRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨_,header,ptr,fields⟩ := paths.memory h g (effects g).1
  obtain ⟨img,_,controlWords⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have address : (bases origin m C D.entries).livePairs < 2^W := by dsimp only [controlsBase] at controlRoom; omega
  have fits : readings h.val.2.2 (head+92)+8 < 2^W := ptr ▸ controlRoom
  have readGap : readings h.val.2.2 (readings h.val.2.2 (head+92)+8) = gap := ptr ▸ controlWords 8
  exact img.private_run N cell aux siteID edgeID portID F rep ids wireFit original live pub mac h.val.2.1 h.val.2.2
    origin D.description gap header fields.entries fields.description readGap frameRoom fits address bankRoom

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedControlReturn
section
/-! # Physical length-only controls of the retained packet emitter

The actual geometry decoder returns all control words at their numbered
positions before the packet. Changing the values of these controls leaves
the size of the serialized gate table fixed even when an additional public
history is required for the private packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport
open BinPackingGames.Foundations.Complexity.CookLevin
open private spliceCore from OAI.Fused.B0264
open private compile_gates subst_gates prepend_gates from OAI.Fused.B0370x0

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}
variable (B : Fields s m n C d k w (Z ⊕ Bool)) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z)
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)
    (hist : Frame (X ⊕ Y) (V ⊕ Unit)) (ord : Y ≃ Fin active) (fit : active≤reserve) (x : X → Bool)

local notation3 "emit" ctrl => emitter B hk old ports (privateControls B old ctrl packet) (withSewnFields src) keep

/-- Arbitrary shared terminal staging can forward the two constant wires.
The stored word uses those actual wire values at the caller's branch. -/
theorem controls_return_of_pins (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    (constants : ∀ b, sewn.eval (branch hist ord fit x word) (.inr b) = b)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock (emittedWords hist ord fit
      (emitter B hk old ports (privateControls B old controls packet) sewn keep) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) sewn keep
    hist ord fit x word hw run
  intro i
  have atWord := raw (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,Frame.initial_eval,
    constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at atWord
  have addr : controlsBase dest m C J P+i.val = dest+m*3+RoutingOutputs.count m C J P+(C+(J+C)+i.val) := by
    dsimp only [controlsBase,bases,RoutingOutputs.count]; omega
  rw [addr]
  exact (congrArg Fin.val atWord).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) hw)))

/-- All controls read by the task, sparse fragment, and report stages come
from the same retained public execution as the packet and cable arrays. -/
theorem controls_return (controls : Fin v → Fin (2^w)) (word : Fin reserve → Bool) (hw : w≤W)
    {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {start after : Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
    (run : GeometryReturn pub mac start mem fresh dest clock
      (emittedWords hist ord fit (emit controls) x word) es after result) :
    ∀ i : Fin v, readings result (controlsBase dest m C J P+i.val) = (controls i).val := by
  let y := branch hist ord fit x word
  obtain ⟨_,raw⟩ := routing_return B hk old ports (privateControls B old controls packet) (withSewnFields src) keep
    hist ord fit x word hw run
  apply controls_at B src y old controls (atExtra packet (keep.eval y)) dest result hw
  intro i
  simpa only [privateControls_eval] using raw i

/-- Absolute task addresses may be computed using an all-zero provisional
control vector and then embedded at the actual values. The compiled native
gate count, hence the geometry allocation, agrees exactly. -/
theorem geometryTable_size_controlWords (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool)) (a b : Fin v → Fin (2^w)) :
    let rows := fun ctrl => emitter B hk old ports (privateControls B old ctrl packet) sewn keep
    (geometryTable hist ord fit (rows a) x).size=(geometryTable hist ord fit (rows b) x).size := by
  intro rows
  have same : (rows a).core.fragment.gates=(rows b).core.fragment.gates := by
    apply subst_gates
    change (GeometryOutput.prepend (lift (CableTriples.frame B hk le_rfl))
      (GeometryOutput.prepend (lift (tail B hk old ports)) (privateControls B old a packet))).core.fragment.gates = _
    apply prepend_gates
    apply prepend_gates
    apply prepend_gates
    rfl
  apply compile_gates
  apply subst_gates
  simp only [Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,Frame.subst,
    spliceCore,CircuitBatch.Fragment.append,Frame.initial,CircuitBatch.Frame.initial,CircuitBatch.Fragment.empty,
    List.map_nil,List.append_nil,same]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSparseArgumentControls
section
/-! # The sparse external-argument directory in the geometry output

The 28 existing control words are followed by nine physical controls for grouping
the live external fragments and preparing the compact cell arguments. The remaining
packet words begin at offset 37. All constant controls share the same two Boolean wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z]
variable {s m n C d k w W J A o : ℕ}

/-- Read the original controls and the nine sparse-argument words from the same
successful native geometry return. No fresh runtime initialization of the extensions
is required. -/
theorem sparse_argument_controls (F : CellAddressCircuit.Fields s m n C d k w (S ⊕ Bool)) (hk : k ≤ w)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : Frame (S ⊕ Bool) (Outputs o w))
    (source : Frame Z S) (controls : Fin 28 → Fin (2^w)) (extra : Fin 9 → Fin (2^w)) (input : Z → Bool)
    (origin : ℕ) (mem : Memory W) (width : w ≤ W) :
    let emit := controlEmitter F hk old ports (withControls extra rest) source controls
    (∀ i, readings mem (origin+i.val) = value (fun j => emit.eval input (i,j))) →
      (∀ i : Fin 28, readings mem (controlsBase origin m C J A+i.val) = (controls i).val) ∧
      (∀ i : Fin 9, readings mem (controlsBase origin m C J A+28+i.val) = (extra i).val) ∧
      ∀ i : Fin o, readings mem (controlsBase origin m C J A+37+i.val) =
        value (fun j => rest.eval ((withSewnFields source).eval input) (.inl (i,j))) := by
  intro emit out
  obtain ⟨_,raw,base⟩ := profile_controls F hk old ports (withControls extra rest) source controls input origin mem width out
  refine ⟨base,?_,?_⟩
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (i.castAdd o)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,withControls_first,
      Fin.val_natAdd,Fin.val_castAdd,control_value] at part
    have addr : controlsBase origin m C J A+28+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+i.val)) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((extra i).isLt.trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) width)))
  · intro i
    have part := raw (Fin.natAdd (C+(J+C)) (Fin.natAdd 28 (Fin.natAdd 9 i)))
    simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_rest,Fin.val_natAdd] at part
    have addr : controlsBase origin m C J A+37+i.val =
        origin+m*3+count m C J A+(C+(J+C)+(28+(9+i.val))) := by dsimp [controlsBase,bases,count]; omega
    rw [addr]
    exact (congrArg Fin.val part).trans (word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedProfileImage
section
/-! # Routing and packet arrays at a complete signed or field profile return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open Packing Packing.CellAddressCircuit Packing.RoutingOutputs ParseBatchSort

variable {Γ Z H : Type*} [Fintype Γ] [Fintype Z] [Fintype H] {s m n C d k b J A v o W : ℕ}

/-- Recover every section of the actual returned packet emitter from the
physical words at the end of startup and pin preparation. This also applies
when the caller has kept the complete prefix return instead of its inner
geometry-only trace. -/
theorem packet_image_of_words (B : Fields s m n C d k b (Z ⊕ Bool)) (keys : k≤b) (width : b≤W)
    (old : Fin J → Fin s) (ports : Fin A → Fin n) (controls : Fin v → Fin (2^b))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o b)) (src : Frame Γ (Z ⊕ Bool)) (keep : Frame Γ H)
    (y : Γ → Bool) (constants : ∀ bit, src.eval y (.inr bit) = bit)
    (dest : ℕ) (result : Memory W)
    (returned : ∀ i, readings result (dest+i.val) = value (fun j =>
      (emitter B keys old ports (privateControls B old controls packet) src keep).eval y (i,j))) :
    Image B old ports (src.eval y) dest (readings result) ∧
      (∀ i : Fin (C+(J+C)), readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateViews B old).eval (src.eval y) (i,j))) ∧
      (∀ i : Fin v, readings result (controlsBase dest m C J A+i.val) = (controls i).val) ∧
      ∀ i : Fin o, readings result (packetBase dest m C J A v+i.val) =
        value (fun j => packet.eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
  let rest := atExtra (privateControls B old controls packet) (keep.eval y)
  have low (f : Fin b → Bool) : (word W (value f)).val=value f :=
    word_val W _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width))
  have raw (i : Fin (m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))))) :
      result (dest+i.val) = word W (value (fun j => (full B keys old ports rest).eval (src.eval y) (.inl (i,j)))) := by
    apply Fin.ext
    rw [low]
    simpa only [emitter_eval,readings,rest] using returned i
  obtain ⟨image,extra⟩ := of_packed_words B keys width old ports rest (src.eval y) dest result raw
  have data (i : Fin ((C+(J+C))+(v+o))) :
      readings result (dest+m*3+RoutingOutputs.count m C J A+i.val) =
        value (fun j => (privateControls B old controls packet).eval (Sum.elim (src.eval y) (keep.eval y)) (.inl (i,j))) := by
    simpa only [rest,atExtra_eval,readings] using (congrArg Fin.val (extra i)).trans (low _)
  refine ⟨image,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simpa only [privateControls,GeometryOutput.prepend_first,lift_eval,Fin.val_castAdd] using data (i.castAdd (v+o))
  · have val := data (Fin.natAdd (C+(J+C)) (i.castAdd o))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_first,controlWords,
      Frame.initial_eval,constants,Fin.val_natAdd,Fin.val_castAdd,ParseBatchCounts.value_encode] at val
    have addr : controlsBase dest m C J A+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val
  · have val := data (Fin.natAdd (C+(J+C)) (Fin.natAdd v i))
    simp only [privateControls,GeometryOutput.prepend_rest,joinedControls_rest,Fin.val_natAdd] at val
    have addr : packetBase dest m C J A v+i.val =
      dest+m*3+RoutingOutputs.count m C J A+(C+(J+C)+(v+i.val)) := by
      dsimp [packetBase,controlsBase,bases,RoutingOutputs.count]; omega
    exact addr ▸ val

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end
