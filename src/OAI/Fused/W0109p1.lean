-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedInheritedWorkBottom
import OAI.Fused.W0109p0
import OAI.Fused.W0027a
import OAI.Fused.B0349x1
import OAI.Fused.B0360
import OAI.Fused.W0058
import OAI.Computability.BorderVNP.PackedTerminalEndpointFields
import OAI.Fused.W0085
import OAI.Fused.W0095
import OAI.Fused.W0053
import OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrep
section
/-! # Initial work and extent from the grouped seed's emitted endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Crossing CellAddressCircuit CellAddressViews BottomRepeat BottomReports
open Shortening.PublicEndpoints PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

private abbrev fields := TerminalCells.endpointFields fits read ports.host ports.width
private noncomputable abbrev work := (exists_extent (fields read ports fits)
  (bottomPad occupied w (copies*(fine+report)))).choose
private noncomputable abbrev widths := (exists_directory (fields read ports fits)
  (work read ports fits occupied copies fine report)).choose

/-- Run the shared geometric seed once, compute the private work slab, and add the current
incidences to obtain the full extent. The original geometric pins are retained in the output. -/
noncomputable def frame : Frame σ (WithWidths Geo V w) :=
  (((widths read ports fits occupied copies fine report).subst (constants Geo)).withInput).subst geom

/-- Cost of both incidence passes and word additions, in addition to the shared seed initializer. -/
theorem frame_size : (frame geom read ports fits occupied copies fine report).size ≤
    geom.size + 2*Prep.charge V E n w := by
  have hs := (exists_directory (fields read ports fits) (work read ports fits occupied copies fine report)).choose_spec.1
  have hw := (exists_extent (fields read ports fits) (bottomPad occupied w (copies*(fine+report)))).choose_spec.1
  have hp := bottomPad_size (σ := Geo ⊕ Bool) (w := w) occupied (copies*(fine+report))
  have he := Views.frame_size (fields read ports fits)
  have hc := constants_size Geo
  change (widths read ports fits occupied copies fine report).size ≤ _ at hs
  change (work read ports fits occupied copies fine report).size ≤ _ at hw
  simp only [frame,Frame.subst_size,Frame.withInput_size,Prep.charge]
  omega

/-- All unaugmented words come from the same original seed initializer. -/
theorem frame_geometry (x : σ → Bool) :
    (frame geom read ports fits occupied copies fine report).eval x ∘ Sum.inl = geom.eval x := by
  funext j
  simp [frame]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (port : P ↪ Fin n)
    (boxes : N.Site → List CellSparse.Factor)
local notation3 "birth" v => bornWith N edge port v copies fine (bottomStride (fine+incoming N v) report) (boxes v)

/-- At each occupied row the two actual gate words are the size fields of the executable
repeated box with its own private factors. Both columns evaluate to zero in every hole. -/
theorem frame_covers (x : σ → Bool)
    (ready : Represents (wide N copies) site edge dummy (geom.eval x ∘ read))
    (header : ports.Reads (wide N copies) site port) (width : ∀ j, ports.width j < 2^w)
    (mask : ∀ j, occupied j = true ↔ j ∈ Set.range site)
    (room : ∀ v, (birth v).size < 2^w) (b : Bool) :
    Covers site (fun v => if b then (birth v).size else (birth v).work) (assignedColumn b)
      ((frame geom read ports fits occupied copies fine report).eval x) := by
  let x₀ := geom.eval x
  let y := (constants Geo).eval x₀
  let fld := fields read ports fits
  let wrk := work read ports fits occupied copies fine report
  let both := widths read ports fits occupied copies fine report
  have rep := TerminalCells.named_endpoints fits read ports.host ports.width (wide N copies) site edge dummy port x₀
    ready header.attach header.size width header.hole
  have wr := bottom_covers N occupied fld site edge port copies fine report y rep mask boxes
    (fun v => (Nat.le_add_right _ _).trans_lt (room v))
  have ⟨_,hw,he⟩ := (exists_directory fld wrk).choose_spec
  have h := directory_covers fld wrk (wide N copies) site edge port rep (fun v => birth v)
    (fun _ => rfl) wr room both (hw y) (he y)
  have ev (c : Bool) (i : Fin V) (j : Fin w) :
      (assignedColumn c).eval ((frame geom read ports fits occupied copies fine report).eval x) (i,j) =
        (column both c).eval y (i,j) := by
    simp [assignedColumn,frame,column,both,y,x₀]
  cases b
  · exact h.1.of_bits (ev false)
  · exact h.2.of_bits (ev true)

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSewnStage
section
/-! # Recomputing the site extent after sewing and grouping the external ports

The previous terminal site's complete extent becomes the new private prefix.
The grouped layout supplies the new incident cable and port area. The gates
below share the previous assignment and scan the updated sparse endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 900000

variable {s m n C d k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C d k w σ) (source : Frame τ σ)

private noncomputable abbrev oldExtent := Frame.initial fun z : Fin s × Fin w => F.auxWidth z.1 z.2

/-- The stored old extent and the live singleton incidence sum of the newly
sewn network feed a binary adder at each sparse site row. -/
noncomputable def sewnExtent : Frame τ (Fin s × Fin w) :=
  (exists_extent F (oldExtent F)).choose.subst source

/-- One pass through the source plus the actual sparse scan and the word additions. -/
theorem sewnExtent_size : (sewnExtent F source).size ≤
    source.size+(Views.frame F).size+1+s*3*(100*(w+1)^2) := by
  let ext := (exists_extent F (oldExtent F)).choose
  have bound : ext.size ≤ (oldExtent F).size+(Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    (exists_extent F (oldExtent F)).choose_spec.1
  have small : ext.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    bound.trans_eq (by rw [show (oldExtent F).size=0 from rfl,Nat.zero_add])
  exact (Frame.subst_size ext source).le.trans ((Nat.add_le_add_left small source.size).trans_eq (by ac_rfl))

/-- At the processor's common word width this extra pass is sparse-linear
with a cubic word-arithmetic overhead. -/
theorem sewnExtent_cubic (F : Fields s m n C w k w σ) {R W : ℕ} (rows : 1+count s m n s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (sewnExtent F source).size ≤ source.size+4000*R*(W+1)^3 := by
  have size := sewnExtent_size F source
  have view := Views.frame_size F
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  omega

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (cell : N.Site → Fin C) (state : N.Site → Site)
variable (runs : N.Site → List SewnField.Interval) (x : τ → Bool)

/-- The original saved word at each site and the true post-sewing pointers
suffice for the extent of the adapted site program. Vacant rows stay zero. -/
theorem sewnExtent_covers (rep : Represents N cell (fun v => (state v).size) siteID edgeID portID F (source.eval x))
    (room : ∀ v, (state v).size + incoming N v < 2^w) :
    Covers siteID (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size) (sewnExtent F source) x := by
  let adapt := fun v => SewnField.stage (state v) (incoming N v) (runs v)
  have previous : Covers siteID (fun v => (adapt v).work) (oldExtent F) (source.eval x) := by
    constructor
    · intro v
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def,SewnField.stage,adapt] using rep.stage v
    · intro i hi
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def] using rep.stageHole i hi
  have read := extent_covers N F siteID edgeID portID (oldExtent F) (Views.EndpointData.of_rep N F siteID edgeID portID rep)
    adapt (fun _ => rfl) previous room (exists_extent F (oldExtent F)).choose ((exists_extent F (oldExtent F)).choose_spec.2 _)
  constructor
  · intro v; simpa only [sewnExtent,Frame.subst_eval] using read.live v
  · intro i hi; simpa only [sewnExtent,Frame.subst_eval] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalStagedFields
section
/-! # The physical private-program staging widths on the sewn network

The exterior sewing stage replaces every surviving site's incident ports.
Its private prefix is the retained program's complete former extent. The
new extent adds the true current cable and external-port lanes. The joined
source evaluates the old geometry once and forwards the newly scanned sizes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.CellAddressCircuit Packing.CellAddressPhysical
open Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ Γ : Type} [Fintype σ] [Fintype Γ] {s m n C d k w : ℕ}
    (F : Fields s m n C d k w (σ ⊕ Bool)) (src : Frame Γ (σ ⊕ Bool))

/-- Current public fields, the final private staging extent per site, and the
original shared Boolean constants of the terminal geometry. -/
abbrev StagedWires (σ : Type) (s w : ℕ) := (σ ⊕ (Fin s × Fin w)) ⊕ Bool

private def oldWire : σ ⊕ Bool → StagedWires σ s w := Sum.map Sum.inl id

/-- One evaluation of the sewn routing source followed by the shared
per-site incidence scan. The constant wires remain available for controls. -/
noncomputable def stagedSource : Frame Γ (StagedWires σ s w) :=
  (((sewnExtent F (Frame.initial (id : σ ⊕ Bool → _))).withInput).select
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr))).subst src

private theorem staged_old (x : Γ → Bool) (z : σ ⊕ Bool) :
    (stagedSource F src).eval x (oldWire z) = src.eval x z := by
  cases z <;> simp [oldWire,stagedSource]

/-- The staged field bus forwards both original constant inputs verbatim. -/
theorem staged_constant (x : Γ → Bool) (b : Bool) :
    (stagedSource F src).eval x (.inr b) = src.eval x (.inr b) := staged_old F src x (.inr b)

/-- The scanned extent word is the one read from the original native
branch's shared source assignment. -/
theorem staged_word (x : Γ → Bool) (i : Fin s) (j : Fin w) :
    (stagedSource F src).eval x (.inl (.inr (i,j))) = (sewnExtent F src).eval x (i,j) := by
  have eq : (Frame.initial (id : σ ⊕ Bool → _)).eval (src.eval x) = src.eval x := funext fun _ => Frame.initial_eval ..
  simp [stagedSource,sewnExtent,Frame.subst_eval,eq]

/-- Only the staging column is changed. All remaining columns refer to the
real previous fields, including the updated exterior edges and attachments. -/
def stagedFields : Fields s m n C d k w (StagedWires σ s w) where
  sites := F.sites
  cells := F.cells
  owner i := oldWire ∘ F.owner i
  ptr e := oldWire ∘ F.ptr e
  edgeWidth i := oldWire ∘ F.edgeWidth i
  auxWidth i j := .inl (.inr (i,j))
  portWidth i := oldWire ∘ F.portWidth i

/-- The real scanned source costs one use of the terminal source plus one
near-linear pass on the current sparse sewn rows. -/
theorem staged_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n s ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+4000*R*(W+1)^3 := by
  have charge := sewnExtent_cubic (source := Frame.initial (id : σ ⊕ Bool → _)) F rows width depth
  simpa only [Frame.initial_size,zero_add,stagedSource,Frame.subst_size,Frame.select_size,Frame.withInput_size] using
    (Nat.add_le_add_left charge src.size)

/-- The complete signed/field packet estimator can charge this scan to
the same fixed routing-row count, even if there are more sites than cells. -/
theorem staged_routing_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n C ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+432000*R*(W+1)^3 := by
  have range : 1+count s m n s ≤ 4*R := by unfold count at *; omega
  have bound : R ≤ 2^W := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) depth)
  have enlarged : 4*R ≤ 2^(W+2) := by rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm (2^W) 4]; exact Nat.mul_le_mul_left 4 bound
  have log := (Nat.clog_mono_right 2 enlarged).trans (by rw [Nat.clog_pow _ _ (by decide : 1<2)])
  have work := staged_cost (src:=src) F range (width.trans (Nat.le_add_right W 2)) log
  have p : ((W+2)+1)^3 ≤ (3*(W+1))^3 := Nat.pow_le_pow_left (by omega) 3
  apply work.trans (Nat.add_le_add_left _ _)
  calc
    4000*(4*R)*((W+2)+1)^3 ≤ 4000*(4*R)*(3*(W+1))^3 := Nat.mul_le_mul_left _ p
    _ = 432000*R*(W+1)^3 := by ring

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    (cell : N.Site → Fin C) (state : N.Site → Site) (runs : N.Site → List SewnField.Interval) (x : Γ → Bool)

/-- Every final slot, occupied or vacant, represents the actual adapted
private program on this sewn physical network. -/
theorem staged_represents (rep : CellAddressPhysical.Represents N cell (fun v => (state v).size) site edge port F (src.eval x))
    (room : ∀ v, (state v).size+incoming N v < 2^w) :
    CellAddressPhysical.Represents N cell (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size)
      site edge port (stagedFields F) ((stagedSource F src).eval x) := by
  have extent := sewnExtent_covers F src N site edge port cell state runs x rep room
  constructor
  all_goals simp only [stagedFields,Function.comp_def,staged_old,staged_word]
  exacts [rep.owner,rep.src,rep.dst,rep.attach,rep.edge,extent.live,rep.port,rep.edgeHole,extent.hole,rep.portHole]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepBatch
section
/-! # One shared physical subdivision pass for an entire tuple of saved tapes

The batched width frame publishes the real new endpoint columns. Each
child reads its old widths and tape directly from its own source rectangle
and appends the records compiled from these returned hop fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
local notation3 "newS" => (s.subdivide extra).sites
local notation3 "newE" => (s.subdivide extra).edges
local notation3 "X" => Fin k × T.Output Old s.sites w w
local notation3 "Y" => WithWidths (SavedPins B newS newE w) newS w
local notation3 "J" => (Fin k × T.Output Old s.sites w w) ⊕ (Fin k × WithWidths (SavedPins B newS newE w) newS w)
variable (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)

private def oldRead (i : Fin k) (a : Inputs A s.sites s.edges w w) : J := .inl (i,.inl (.inl (prior a)))
private def newRead (i : Fin k) (a : Inputs B newS newE w w) : J := .inr (i,.inl (.inr (.inr a)))

/-- Old site/cable endpoints in this child's own physical source. -/
def oldFields (i : Fin k) : CellAddressCircuit.Fields s.sites s.edges np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields ((Nat.le_add_right s.sites _).trans fit)
  (oldRead (extra := extra) (B := B) T prior i) ports.host ports.width

/-- The new hop and port directory read from this child's width-bearing geometry result. -/
def newFields (i : Fin k) : CellAddressCircuit.Fields newS newE np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields fit
  (newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i) ports.host ports.width

/-- Both old per-site numerical fields, before updating the work and complete extent. -/
def siteWord (i : Fin k) (b : Bool) (r : Fin s.sites) (j : Fin w) : J ⊕ Bool :=
  .inl (.inl (i,.inl (.inr (r,b,j))))

/-- An actual successor hop's occupancy in the computed child directory. -/
def hopPresent (i : Fin k) (r : Fin newE) : J ⊕ Bool := .inl (.inr (i,.inl (.inl r)))

/-- The previous chronology at one physical child, forwarded directly from its source slots. -/
noncomputable def earlier (i : Fin k) : Frame (J ⊕ Bool) (Pins T.Rows T.Payload w) :=
  Frame.initial fun r => .inl (.inl (i,.inr r))

local notation3 "F0" => oldFields (B := B) T prior ports fit
local notation3 "F1" => newFields (B := B) (Old := Old) T ports fit
local notation3 "words" => siteWord (B := B) (Old := Old) (extra := extra) T
local notation3 "present" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 "initial" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 "Out" => T.append (Format.subdivision s.edges np extra w)

/-- All frozen records at one child in their actual chronological order. -/
noncomputable def leaf (i : Fin k) : Frame (J ⊕ Bool) (Pins (Out).Rows (Out).Payload w) :=
  Gates.completeTape (F0 i) (F1 i) (words i false) (words i true) (present i) (initial i)

/-- Raw budget of this genuine copy's whole record tape, including all earlier owner queries. -/
noncomputable def leafCharge (i : Fin k) : ℕ :=
  lookupCost s.sites (Fintype.card T.Rows) w w +
    ((Gates.inputs (F0 i) (F1 i) (words i false) (words i true) (present i)).size+1+
      Fintype.card (Gates.Row s.edges np extra)*(4500*(w+1)^2))

theorem leaf_size (i : Fin k) : (leaf (B := B) T prior ports fit i).size ≤ leafCharge (B := B) T prior ports fit i := by
  have h := Gates.completeTape_size (s := s) (extra := extra) (F0 i) (F1 i)
    (words i false) (words i true) (present i) (initial i)
  simp only [earlier,Frame.initial_size,Nat.zero_add] at h
  exact h.trans_le (Nat.add_le_add (rekey_size ..) (Gates.frozen_size ..))

variable (pre : Frame (Fin k × WithWidths Old s.sites w) (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))

/-- Shared raw pins and computed endpoint fields, with one pair of constants for all children. -/
noncomputable def joint : Frame X (J ⊕ Bool) :=
  (constants J).subst ((pre.subst (Frame.initial fun z : Fin k × WithWidths Old s.sites w => ((z.1,Sum.inl z.2) : X))).withInput)

private noncomputable def copies := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose

/-- One width-bearing geometry pass followed by all real children, with the calculated new
geometry and complete tape joined by output wiring. -/
noncomputable def batch : Frame X (Fin k × (Y ⊕ Pins (Out).Rows (Out).Payload w)) :=
  let f := copies (k := k) (B := B) T prior ports fit
  (f.withInput.select (fun z => match z.2 with
    | .inl g => .inl (.inl (.inr (z.1,g)))
    | .inr r => .inr ⟨z.1,r⟩)).subst (joint T pre)

/-- The gate list charges the shared width-bearing pass once, and each original child once. -/
theorem batch_size : (batch T prior ports fit pre).size ≤ pre.size + 3 +
    ∑ i : Fin k, leafCharge (B := B) T prior ports fit i := by
  have hj : (joint T pre).size ≤ pre.size + 2 := by
    simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.initial_size,Nat.zero_add]
    exact Nat.add_le_add_left (constants_size _) _
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => leaf_size (B := B) T prior ports fit i)
  have hf := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.1
  simp only [batch,Frame.subst_size,Frame.select_size,Frame.withInput_size,copies]
  omega

variable (x : Fin k × T.Output Old s.sites w w → Bool)

/-- The shared prepared geometry and widths are exactly those computed by the original pre-frame. -/
theorem batch_geo (i : Fin k) (j : Y) :
    (batch T prior ports fit pre).eval x (i,.inl j) = pre.eval (fun z => x (z.1,.inl z.2)) (i,j) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x =
      fun z => x (z.1,.inl z.2) := funext (Frame.initial_eval _ _)
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inl,joint,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inr,sel]

/-- Each frozen record bit is read from this very child's previous tape and new endpoint computation. -/
theorem batch_tape (i : Fin k) (j : Pins (Out).Rows (Out).Payload w) :
    (batch T prior ports fit pre).eval x (i,.inr j) =
      (leaf (B := B) T prior ports fit i).eval ((joint T pre).eval x) j := by
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inr,copies]
  exact (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.2 _ i j

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepFreshCost
section
/-! # Gate count for freshly frozen subdivision records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints PackedHistoryCircuit WorkWords
open CellAddressCircuit Subdivision VPVNP.VerifierNetwork ParseBatchSort
open private view_cubic prefix_size from OAI.Fused.W0085

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np)
    (fit : (s.subdivide extra).sites ≤ 2^w)

private theorem dimensions (s m np extra : ℕ) :
    let R := 8*(extra+1)*(s+m+np+1)
    1+CellAddressCircuit.count s m np s ≤ R ∧
      1+CellAddressCircuit.count (s+extra*m) ((extra+1)*m) np (s+extra*m) ≤ R ∧
      s+(m+m+np)+1 ≤ R ∧ Fintype.card (Gates.Row m np extra) ≤ R := by
  simp only [Gates.Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,CellAddressCircuit.count]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor <;> nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]

set_option maxHeartbeats 1500000 in
/-- The two site-address scans, both prefix lookups and every newly frozen
record cost a cubic word factor per allocated site, cable or port. The old
owner-key queries retain their separate charge. -/
theorem leafCharge_cubic (i : Fin k) (W : ℕ) (hw : w ≤ W)
    (hlog : Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ W) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*(W+1)^3 := by
  let R := 8*(extra+1)*(s.sites+s.edges+np+1)
  let unit := R*(W+1)^3
  let old := oldFields (B := B) T prior ports fit i
  let new := newFields (B := B) (Old := Old) T ports fit i
  let col := siteWord (s := s) (w := w) (B := B) (Old := Old) (extra := extra) T i
  let present := hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
  obtain ⟨rows₀,rows₁,prefixRows,rows⟩ := dimensions s.sites s.edges np extra
  have oldSize : (Views.frame old).size ≤ 3200*unit := (view_cubic old rows₀ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have newSize : (Views.frame new).size ≤ 3200*unit := (view_cubic new rows₁ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have prefixes (b : Bool) : (Layer.prefixFrame old (col b)).size ≤ 1000*unit := by
    have log := (Nat.clog_mono_right 2 ((Nat.le_succ _).trans prefixRows)).trans hlog
    exact (prefix_size old (col b)).trans ((lookupCost_cubic s.sites (s.edges+s.edges+np) w w W log hw hw).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 prefixRows)).trans_eq (by ring)))
  let Q := Fintype.card (Gates.Row s.edges np extra)
  have command : Q*(1+w+6*w)*(30*(w+w)+18) ≤ 500*unit := by
    rw [Nat.mul_assoc]
    have factor : (1+w+6*w)*(30*(w+w)+18) ≤ 500*(W+1)^3 := by
      calc _ ≤ (1+W+6*W)*(30*(W+W)+18) := by gcongr
           _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact (Nat.mul_le_mul rows factor).trans_eq (by ring)
  have emission : Q*(4500*(w+1)^2) ≤ 4500*unit := by
    have factor : (w+1)^2 ≤ (W+1)^3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
    exact (Nat.mul_le_mul rows (Nat.mul_le_mul_left 4500 factor)).trans_eq (by ring)
  have scan := Gates.inputs_size old new (col false) (col true) present
  change (Gates.inputs old new (col false) (col true) present).size ≤
    (Views.frame old).size + ((Views.frame new).size +
      ((Layer.prefixFrame old (col false)).size + (Layer.prefixFrame old (col true)).size)) +
    Q*(1+w+6*w)*(30*(w+w)+18) at scan
  have p₀ := prefixes false
  have p₁ := prefixes true
  have pos : 0 < unit := by dsimp [unit,R]; positivity
  unfold leafCharge
  apply Nat.add_le_add_left
  change (Gates.inputs old new (col false) (col true) present).size + 1 + Q*(4500*(w+1)^2) ≤ 15000*R*(W+1)^3
  rw [Nat.mul_assoc 15000 R]
  change _ ≤ 15000*unit
  have sum := Nat.add_le_add (Nat.add_le_add oldSize (Nat.add_le_add newSize (Nat.add_le_add p₀ p₁))) command
  refine (Nat.add_le_add (Nat.add_le_add_right (scan.trans sum) 1) emission).trans ?_
  omega

/-- Closed near-linear bound at the true subdivision widths. Its sorting
depth depends logarithmically on the incoming rectangle and the hop count. -/
theorem leafCharge_polynomial (i : Fin k) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*
        (w + Nat.clog 2 (s.sites+2*s.edges+np+2) + Nat.clog 2 (8*(extra+1)) + 1)^3 := by
  apply leafCharge_cubic T prior ports fit i _ (by omega)
  have base : s.sites+s.edges+np+1 ≤ s.sites+2*s.edges+np+2 := by omega
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_add]
  have a := Nat.le_pow_clog (by decide : 1<2) (8*(extra+1))
  have b := base.trans (Nat.le_pow_clog (by decide : 1<2) (s.sites+2*s.edges+np+2))
  exact (Nat.mul_le_mul a b).trans (by
    rw [Nat.mul_comm (2^Nat.clog 2 (8*(extra+1))) _]
    gcongr
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) w))

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSchedule
section
/-! # The work kernel on the scheduled successor rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
variable (e : PaidIdentity K D m) {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
variable (seed : A ↪ Fin n) (p : Ports np) (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Compile the literal selected stage on its prescribed source-path
rectangle, retaining both site-width words in its output. -/
noncomputable def jointAt : Frame (WidthInput Old A k V e.count w) (WithWidths (SavedPins B V' E w) V' w ⊕ Unit) := by
  subst V'
  exact jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (p.parallel k V).host (p.parallel k V).width fit geom

variable {d lev : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (s : Stage m Bin lev child) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V) (pdir : Directory (s.result e q) V' E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (code : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables (Parallel.portRows k port) binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (kernel : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointAt (k := k) (V := V) (V' := V') (w := w) (E := E) (B := B) (Old := Old) e code p eq fit kernel

/-- The actual branch in the scheduler's rectangle has the evaluated
geometry and exact numeric fields of its complete installed programs. -/
theorem jointAt_image (site : pdir.sites.trans (finCongr eq).toEmbedding = siteRows e s.input (parallelName names) code)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z => kernel.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z => (f).eval x (.inl (.inl z))) = kernel.eval prior ∘ Sum.inl) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  subst V'
  exact joint_image e s q old names pdir code p port binName position fit kernel y room site input ready ports width holes
    data hT cert cap charge word

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNodeCost
section
/-! # Gate charge of one work-augmented crossing node in its actual sparse rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork
open private physical from OAI.Fused.W0053
open scoped Classical

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)
local notation "N" => siteCapacity e (k*V) n

/-- A sparse incidence scan plus one fixed arithmetic template per physical seed. -/
theorem node_cubic {R W : ℕ} (rows : 1+count N E np N ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (node e seed a).size ≤ (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  let term := 2*e.count+1+birthNodes e
  let unit := R*(W+1)^3
  have hr : 0<R := by omega
  have pos : 0<unit := Nat.mul_pos hr (by positivity)
  have sq : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have birth : Fintype.card A*term*(100*(w+1)^2) ≤ 100*term*unit :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right term seeds) (Nat.mul_le_mul_left 100 sq)).trans_eq
      (by dsimp only [unit]; ring)
  have shape := Views.frame_size (physical e a)
  have hs := node_size e seed a
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  change _ ≤ 4000*R*(W+1)^3 at cost
  change (node e seed a).size ≤ 7+Fintype.card A*term*(100*(w+1)^2)+_+_ at hs
  change (node e seed a).size ≤ (4100+100*term)*R*(W+1)^3
  rw [show (4100+100*term)*R*(W+1)^3 = 4100*unit+100*term*unit by dsimp only [unit]; ring]
  rw [show 4000*R*(W+1)^3 = 4000*unit by dsimp only [unit]; ring] at cost
  omega

variable {Old : Type} [Fintype Old] [Fintype B] (p : Ports np) (rect : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Cost of the common geometry and width frame on the scheduled successor rectangle. -/
theorem jointAt_cubic {R W : ℕ} (rows : 1+count V' E (k*np) V' ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (jointAt (k := k) (V := V) (E := E) (w := w) (Old := Old) (B := B) e seed p rect fit geom).size ≤ geom.size + (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  subst V'
  rw [jointAt,jointNode_size]
  exact Nat.add_le_add_left (node_cubic e seed _ rows seeds width depth) _

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSave
section
/-! # Private bank budget and static port headers at the second dense save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E np : ℕ} {P K : Type} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) lev)
variable (dir : Directory p V E) (names : Directory saved V E) (eq : saved = p.dense dir.cables)

include eq in
/-- Each represented static exterior port still has the same numeric row
and width on the actual saved named state. -/
theorem Ports.Reads.stored (ports : Ports np) (port : P ↪ Fin np) (hn : HEq names dir.dense)
    (h : ports.Reads p.pack.layout dir.sites port) : ports.Reads saved.pack.layout names.sites port := by
  subst saved
  cases eq_of_heq hn
  exact ⟨h.attach,h.size,h.hole⟩

/-- The same tile cap covers the transported true private programs. It
uses the public descriptors and separately charged private work in the
precise finite-port instance of the saved state. -/
theorem bankWithin_stored {fin fin' : Fintype P}
    (programs : @Site.Programs D P fin bits p.pack.layout) (ex : Bool) (bound : ℕ)
    (h : @RecordsWithin D lev P (Cube D) fin _ bits K p (@Site.Programs.bankFields D P fin bits _ programs) ex bound) :
    let installed := carryPrivatePrograms p saved dir.cables eq (fin' := fin') programs
    @RecordsWithin D lev P (Cube D) fin' _ bits K saved (@Site.Programs.bankFields D P fin' bits _ installed) ex bound := by
  cases Subsingleton.elim fin fin'
  subst saved
  intro installed t
  have sorted := @Names.localRecords_denseLayout D E P bits p.pack.layout dir.cables fin ex
    programs.bankFields.prior programs.bankFields.payload (fun v => productAddress lev (p.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSewnCapacity
section
/-! # Address cost when final sewing carries the whole preceding extent -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening InheritedBank CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (prior payload amount : N.Site → ℕ)

/-- Sum a site's private charge over an arbitrary region using the exact singleton
decomposition of the physical records. -/
theorem region_amount_le (each : ∀ v, amount v ≤ localRecords N true prior payload (fun u => u=v))
    (test : N.Site → Prop) : testedWidth amount test ≤ localRecords N true prior payload test := by
  let sites := univ.filter test
  have eq : (fun v : N.Site => id v ∈ sites) = test := by
    funext v; apply propext; simp [sites]
  have raw := localRecords_near N true prior payload id sites
  rw [eq] at raw
  simp only [id_eq] at raw
  rw [raw,testedWidth,← sum_filter]
  exact sum_le_sum fun v _ => each v

variable (programs : Site.Programs N)

/-- The complete previous site extents at a cell fit its expanded budget. The private
payload and incident bits are disjoint charges in each singleton count. -/
theorem program_sizes_le (test : N.Site → Prop) :
    testedWidth (fun v => (programs v).program.size) test ≤
      localRecords N true programs.bankFields.prior programs.bankFields.payload test := by
  apply region_amount_le N _ _ _ _ test
  intro v
  have h := payload_incoming_le N programs.bankFields.prior programs.bankFields.payload v (fun u => u=v) rfl
  exact (Nat.add_le_add (Nat.le_add_right _ _) (programs v).size.le).trans h

variable {C : Type} (cell : N.Site → C) (c : C)

/-- The previous extent is staged before the newly sewn incidence area. Canonical
cables and external ports consume at most a second copy of the new region's wire budget. -/
theorem staged_sewn_le (old : N.Site → ℕ) :
    guessedSize N cell c + siteSize N cell c (fun v => old v+incoming N v) + suppliedSize N cell c ≤
      testedWidth old (fun v => cell v=c) + 2*localRecords N true prior payload (fun v => cell v=c) := by
  let test := fun v => cell v=c
  have h := region_amount_le N prior payload (incoming N) (fun v => wireCapacity_le N id v prior payload) test
  have canon := wireCapacity_le N cell c prior payload
  have add : siteSize N cell c (fun v => old v+incoming N v) =
      testedWidth old test + testedWidth (incoming N) test := by
    rw [siteSize_eq]
    unfold testedWidth
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases eq : cell v=c <;> simp [test,eq]
  rw [add]
  change guessedSize N cell c + (testedWidth old test + testedWidth (incoming N) test) + suppliedSize N cell c ≤
    testedWidth old test + 2*localRecords N true prior payload test
  change guessedSize N cell c + suppliedSize N cell c ≤ localRecords N true prior payload test at canon
  omega

/-- A live site's staging extent is contained in its owning cell's complete allocation. -/
theorem size_le_owner (amount : N.Site → ℕ) (v : N.Site) :
    amount v ≤ guessedSize N cell (cell v)+siteSize N cell (cell v) amount+suppliedSize N cell (cell v) := by
  have h : amount v ≤ siteSize N cell (cell v) amount :=
    Finset.single_le_sum (f := fun z : {u : N.Site // cell u = cell v} => amount z.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨v,rfl⟩)
  omega

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end
