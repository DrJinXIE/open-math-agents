-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0102
import OAI.Fused.W0024
import OAI.Computability.BorderVNP.PackedBoxRosterSupport
import OAI.Fused.W0099
import OAI.Fused.W0089b
import OAI.Fused.B0331
import OAI.Fused.W0086
import OAI.Fused.B0390x1
import OAI.Fused.B0347
import OAI.Fused.W0100
import OAI.Fused.B0378x0
import OAI.Computability.BorderVNP.PackedTerminalRoutingCapacity
import OAI.Fused.W0023
import OAI.Fused.W0085
import OAI.Fused.B0364
import OAI.Fused.W0108
import OAI.Fused.W0078
import OAI.Fused.W0098
import OAI.Fused.W0059
import OAI.Fused.W0050

-- SOURCE OAI.Computability.BorderVNP.PackedTerminalNativeWidth
section
/-! # Reading terminal program widths from the native profile broadcast

The terminal address exporter accepts the raw reserved broadcast and the
geometry columns. The work and extent projections read the same active
broadcast positions as the geometry guard. The projection introduces no gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {V w active reserve : ℕ}
    (hist : Frame (X ⊕ G) (WithWidths Geo V w ⊕ Unit)) (ord : G ≃ Fin active) (fit : active ≤ reserve)
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Geo

/-- Project the chosen terminal width column and attach the reserved native
broadcast wires of each active chronological profile slot. -/
noncomputable def broadcastColumn (extent : Bool) : Frame Γ (Fin V × Fin w) :=
  (hist.select (fun j => .inl (.inr (j.1,extent,j.2)))).subst
    (Frame.initial (fun z => .inl (z.elim Sum.inl fun g => .inr ((ord g).castLE fit))))

@[simp] theorem broadcastColumn_size (extent : Bool) : (broadcastColumn hist ord fit extent).size = hist.size := by
  simp [broadcastColumn]

/-- The auxiliary input's numerical words are exactly the selected true
history values, regardless of the separate route outputs. -/
theorem broadcastColumn_read (extent : Bool) (x : X → Bool) (word : Fin reserve → Bool) (route : Geo → Bool) :
    (broadcastColumn hist ord fit extent).eval (Sum.elim (Sum.elim x word) route) =
      (assignedColumn extent).eval (fun j => hist.eval (Sum.elim x (readProfile ord fit word)) (.inl j)) := by
  have plug : (Frame.initial (fun z : X ⊕ G => (Sum.inl (z.elim Sum.inl fun g => .inr ((ord g).castLE fit)) : Γ))).eval
      (Sum.elim (Sum.elim x word) route) = Sum.elim x (readProfile ord fit word) := by
    funext z; cases z <;> simp [readProfile]
  funext j
  simp only [broadcastColumn,Frame.subst_eval,plug,Frame.select_eval,assignedColumn,Frame.initial_eval]

/-- Both occupied rows and vacant slots are preserved on the actual decoded
chronological histogram. -/
theorem broadcastColumn_covers {U : Type*} (id : U ↪ Fin V) (size : U → ℕ) (extent : Bool)
    (x : X → Bool) (word : Fin reserve → Bool) (route : Geo → Bool) {g : G → Bool}
    (native : readProfile ord fit word = g)
    (read : Covers id size (assignedColumn extent) (fun j => hist.eval (Sum.elim x g) (.inl j))) :
    Covers id size (broadcastColumn hist ord fit extent) (Sum.elim (Sum.elim x word) route) := by
  constructor
  · intro u
    simpa only [broadcastColumn_read,native] using read.live u
  · intro i hi
    simpa only [broadcastColumn_read,native] using read.hole i hi

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBoxErasure
section
/-! # Exact support of original-factor erasure in the selected physical history

The public roster starts with empty bodies at the bottom. Its differences from
the full mathematical roster can only occur at the terminal retained row of a
genuine original transmission entry. New paid templates and subdivision holes
are independent of this erasure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace Shortening.StaticRows
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m) (S : SiteSchedule e) (start : ℕ)
variable (number : e.Entry → ℕ)

/-- Any changed terminal row has one specific bottom slot and row-major copy
index. Their chronological displacement is the public compiled port offset. -/
theorem historyRoster_difference
    (full erased : Fin (boundaryShape S start 0).sites → List (List Factor))
    (t : ℕ) (r : Fin (boundaryShape S start t).sites)
    (change : historyRoster S start number full t r ≠ historyRoster S start number erased t r) :
    ∃ (child : Fin ((fan S)^t)) (bottom : Fin (boundaryShape S start 0).sites),
      r.val=flatOffset (compiledOffset S start) t child + bottom.val ∧ full bottom≠erased bottom := by
  induction t with
  | zero => exact ⟨0,r,by simp [flatOffset],change⟩
  | succ t ih =>
    let V := fun j => (before S start t j).sites
    let seeds := fun i : Fin S.rounds => seedCount S start t i.val
    let rect := fun i : Fin S.rounds => (rfl : V (i.val+1) = siteCapacity e (S.fanIn*V i.val) (seeds i))
    let fa := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number full t)
    let fb := BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
      (historyRoster S start number erased t)
    have diff : BoxRoster.steps e number seeds rect fa S.rounds r ≠ BoxRoster.steps e number seeds rect fb S.rounds r := change
    obtain ⟨inner,subrow,atInner,changed⟩ :=
      BoxRoster.steps_difference e number seeds rect fa fb S.rounds le_rfl r diff
    obtain ⟨prev,subval,hdiff⟩ := BoxRoster.subdivided_difference (interiors S)
      (historyRoster S start number full t) (historyRoster S start number erased t) subrow changed
    obtain ⟨old,first,atOld,baseChange⟩ := ih prev hdiff
    refine ⟨copyIndex (fan S) t (inner,old),first,?_,baseChange⟩
    rw [flatOffset_succ,atInner,subval,atOld,Nat.add_assoc]
    rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.EnrichedOuter RowTrace
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
variable (compiled : SelectedSchedule.Compiled pw deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
  (w:=w) (bits:=pw) budget) 0)
variable (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
variable (initial : ∀ i, bottom.val.pack.layout.attach i=order i)
variable (named : ∀ i, (bottom.val.rows.site (order i)).val=i.val)
variable (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation3 "rootState" => ((packHistory bottom compiled.machine.epoch T).term q).val
local notation3 "entry₀" => (originalDescriptionRows compiled.machine bottom q dir count order).trans (rootState).rows.site

include initial named in
/-- The branch-independent roster with all bottom factor bodies erased agrees
with the full roster at every site outside the authentic original-entry injection. -/
theorem erasedRoster_outside (number : e.Entry → ℕ)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (bodies : bottom.val.pack.layout.Site → List (List Factor))
    (base : BoxRoster.Realizes bottom.val.rows.site bodies initialRoster)
    (r : Fin (SelectedSchedule.boundaryShape S start T).sites) (notOriginal : r ∉ Set.range (entry₀)) :
    SelectedSchedule.historyRoster S start number (fun _ => []) T r =
      SelectedSchedule.historyRoster S start number initialRoster T r := by
  by_contra neq
  obtain ⟨bundle,bottomRow,located,changed⟩ := SelectedSchedule.historyRoster_difference e S start number
    initialRoster (fun _ => []) T r (Ne.symm neq)
  have live : bottomRow ∈ Set.range bottom.val.rows.site := by
    by_contra absent
    exact changed (base.hole bottomRow absent)
  obtain ⟨v,atV⟩ := live
  let tile := order.symm v
  let j := (finCongr count).symm (finProdFinEquiv (bundle,tile))
  have tileVal : bottomRow.val=tile.val := by
    rw [←atV]
    simpa only [tile,Equiv.apply_symm_apply] using named tile
  have address : flatOffset (compiledOffset S start) T bundle+tile.val = r.val := by rw [tileVal] at located; exact located.symm
  have pos : 0<(SelectedSchedule.boundaryShape S start T).sites := Nat.zero_lt_of_lt r.isLt
  have eqn := PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
    initial named q pos j
  have read := PackedHistoryCircuit.TerminalCells.originalPin_value pos (flatOffset (compiledOffset S start) T)
    (bundle,tile) r address
  refine notOriginal ⟨j,?_⟩
  change (rootState).rows.site (originalDescriptionRows compiled.machine bottom q dir count order j) = r
  rw [←eqn]
  simpa only [j,Equiv.apply_symm_apply] using read

/-- Public box directory selected before any private input, histogram, or final
network placement. Each bottom tile gets an opaque delivery key at its static
compiled site number. Every other row carries only its known paid-template bodies. -/
noncomputable def scheduledBoxes (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) : List (CellSparse.Packet.Source.Box (Fin dir.entries)) :=
  let fixedRow := fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
    (flatOffset (compiledOffset S start) T) ((finCongr count) j)
  let known := SelectedSchedule.historyRoster S start number (fun _ => []) T
  (Function.partialInv fixedRow i).elim ((known i).map Sum.inl) fun j => [.inr j]

include initial named in
/-- For every selected branch the static opaque box directory is exactly the
typed schedule identified by its authentic retained-original embedding. -/
theorem scheduledBoxes_eq (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites) :
    scheduledBoxes dir count number pos = CellPacketGeometry.History.originalBoxes (entry₀)
      (SelectedSchedule.historyRoster S start number (fun _ => []) T) := by
  have key : (fun j : Fin dir.entries => PackedHistoryCircuit.TerminalCells.originalPins pos
      (flatOffset (compiledOffset S start) T) ((finCongr count) j)) = (entry₀) := by
    funext j
    exact PackedHistoryCircuit.TerminalCells.originalDescription_selector dir compiled bottom count order
      initial named q pos j
  funext i
  unfold scheduledBoxes CellPacketGeometry.History.originalBoxes
  rw [key]

include initial named in
/-- Resolution of every original input key and public paid table of the actual
terminal machine, using its bottom realization and single original factor table.
The resulting schedule is fixed before its branch index and private factor values. -/
theorem scheduledBoxes_resolved (rows : ∀ t ht, (compiled.machine t ht).F.SiteRows)
    (number : e.Entry → ℕ) (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)
    (base : Site.Programs bottom.val.pack.layout)
    (initialRoster : Fin (SelectedSchedule.boundaryShape S start 0).sites → List (List Factor))
    (real : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) initialRoster)
    (fs : Fin dir.entries → List Factor)
    (single : ∀ j, (base ((descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j).2)).program.boxes = [fs j])
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    (scheduledBoxes dir count number pos i).map (CellSparse.Packet.Source.factors fs) =
      FinalCell.slots (rootState).rows.site
        (fun v => (compiled.machine.terminalPrivatePrograms rows number bottom base q v).program.boxes) i := by
  rw [scheduledBoxes_eq dir compiled bottom count order initial named q number pos]
  apply originalDescription_resolved compiled.machine rows number bottom base q dir count order _
    (SelectedSchedule.historyRoster S start number initialRoster T) fs _ _ single i
  · exact compiled.historyBoxRoster rows number bottom base initialRoster real T le_rfl q
  · exact erasedRoster_outside dir compiled bottom count order initial named q number initialRoster
      (fun v => (base v).program.boxes) real

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPaidBoxShape
section
/-! # At most one known paid template per static history row

An empty initial roster passes unchanged through subdivisions and parallel
copies. Each newly installed seed site has either an empty roster or the one
public table of its designated paid site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- Exact two possible shapes of an erased public slot. -/
def Known (tables : List (List Factor)) : Prop :=
  tables=[] ∨ ∃ (a : Fin e.count) (v : (e.net a).Site), tables=[[PaidBox.tableFactor e number a v]]

private theorem template_known (t : TemplateSite e) : Known e number (template e number t) := by
  rcases t with _ | u | ⟨a,v⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨a,v,rfl⟩

private theorem sewn_known {s n : ℕ} (base : Fin s → List (List Factor)) (h : ∀ i, Known e number (base i))
    (i : Fin (siteCapacity e s n)) : Known e number (sewn e number base i) := by
  unfold sewn
  split
  · exact h _
  · exact template_known e number _

/-- A fixed inner sequence preserves the zero-or-one-paid-table classification. -/
theorem steps_known {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) (h : ∀ i, Known e number (base i)) (j : ℕ) (r : Fin (V j)) :
    Known e number (steps e number seeds rect base j r) := by
  induction j with
  | zero => exact h r
  | succ j ih =>
    rw [steps]
    split
    · exact sewn_known e number _ (fun _ => ih _) _
    · exact Or.inl rfl

end Packing.Inherited.BoxRoster

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse EnrichedOuter Diagonal.ExternalSew
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    (start : ℕ) (number : e.Entry → ℕ)

/-- Every slot of the canonical erased outer history is either empty or the
genuine one-copy body of a specific paid template of the fixed identity. -/
theorem historyRoster_known (t : ℕ) (i : Fin (boundaryShape S start t).sites) :
    BoxRoster.Known e number (historyRoster S start number (fun _ => []) t i) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [historyRoster]
    apply BoxRoster.steps_known
    intro j
    unfold BoxRoster.subdivided
    split
    · exact ih _
    · exact Or.inl rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

/-- The actual immutable box list is empty, one paid table, or one opaque
original delivery key. It never contains a copy-expanded payload. -/
theorem scheduledBoxes_cases (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    let bs := scheduledBoxes dir count number pos i
    bs=[] ∨ (∃ a v, bs=[.inl [PaidBox.tableFactor e number a v]]) ∨ ∃ j, bs=[.inr j] := by
  intro bs
  dsimp only [bs,scheduledBoxes]
  cases Function.partialInv _ i with
  | some j => exact Or.inr (Or.inr ⟨j,rfl⟩)
  | none =>
    rcases SelectedSchedule.historyRoster_known S start number T i with hx | ⟨a,v,hx⟩
    · exact Or.inl (by rw [hx]; rfl)
    · exact Or.inr (Or.inl ⟨a,v,by rw [hx]; rfl⟩)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBoxVolume
section
/-! # Public volume of the actual selected terminal box directory

Known paid tables use a number of words bounded by the fixed paid identity.
An opaque original description occupies one descriptor and no public factor
words. Consequently the full static table is linear in padded site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited FrozenTape CellSparse PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {start T : ℕ} (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

local notation "sites" => (SelectedSchedule.boundaryShape S start T)
local notation "boxes" => scheduledBoxes dir count number pos

/-- A padded original/public site carries at most one box descriptor. -/
theorem scheduledBoxes_count : (∑ i, (boxes i).length) ≤ (sites).sites := by
  have bound (i : Fin (sites).sites) : (boxes i).length ≤ 1 := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨_,_,h⟩ | ⟨_,h⟩ <;> simp [h]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

/-- The emitted public table words are bounded without charging any byte of
the separately received original factor descriptions. -/
theorem scheduledBoxes_words : (∑ i, (boxWords (boxes i)).length) ≤ BoxRoster.paidWordLimit e*(sites).sites := by
  have bound (i : Fin (sites).sites) : (boxWords (boxes i)).length ≤ BoxRoster.paidWordLimit e := by
    rcases scheduledBoxes_cases dir count number pos i with h | ⟨a,v,h⟩ | ⟨j,h⟩
    · rw [h]; exact Nat.zero_le _
    · rw [h]; exact BoxRoster.paidBoxWords_le e number a v
    · rw [h]; exact Nat.zero_le _
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)

variable {C g digits : ℕ} {R B U V : Type} (old : Schema R B) (last : Schema U V)

/-- Complete sparse source charge for the true frozen and final record tapes,
the opaque-pointer column and the signed report layout, including the spare. -/
theorem scheduledBoxes_sourceVolume :
    sourceVolume old last boxes (FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin dir.entries)) ≤
      (3+BoxRoster.paidWordLimit e)*(1+(sites).sites+C*(1+g*(1+digits))+
        old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries) := by
  rw [FinalReports.Spare.sourceVolume_eq,Fintype.card_fin]
  let mass := 1+(sites).sites+C*(1+g*(1+digits))+old.rows.length+tagWords old+last.rows.length+tagWords last+dir.entries
  have descriptors := scheduledBoxes_count dir count number pos
  have words := scheduledBoxes_words dir count number pos
  have layout : C*(1+g*(1+digits)) = C+C*g+C*g*digits := by ring
  have smaller : (sites).sites ≤ mass := by dsimp [mass]; omega
  have large := Nat.mul_le_mul_left (BoxRoster.paidWordLimit e) smaller
  change _ ≤ (3+BoxRoster.paidWordLimit e)*mass
  rw [Nat.add_mul]
  dsimp only [mass] at large ⊢
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalBoxWordFits
section
/-! # Numerical literals of the signed processor's public terminal boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover BorderVNP.Epoch Shortening Packing Packing.Inherited CellSparse
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellPacketGeometry CellPacketGeometry.SiteWords
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {start T : ℕ}
    (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ)
    (pos : 0<(SelectedSchedule.boundaryShape S start T).sites)

/-- All publicly emitted scalar words fit. The only field-dependent entries
are the actual numerical identifiers of paid factors. Opaque original boxes
contribute no public data. -/
theorem scheduledBoxes_literal_words {w : ℕ} (known : BoxRoster.paidWordLimit e < 2^w)
    (three : 3 < 2^w) (ids : ∀ t, number t < 2^w)
    (i : Fin (SelectedSchedule.boundaryShape S start T).sites) :
    ∀ n ∈ boxWords (scheduledBoxes dir count number pos i), n < 2^w := by
  apply known_words_fit _ (bound := 2^w-1) (by omega) three
  intro fs member
  rcases scheduledBoxes_cases dir count number pos i with hx | ⟨a,v,hx⟩ | ⟨j,hx⟩
  · simp [hx] at member
  · rw [hx,List.mem_singleton,Sum.inl.injEq] at member
    subst fs
    refine ⟨by simp; omega,?_⟩
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    have h := (Finset.le_sup (s := Finset.univ)
      (f := fun z : (e.net a).Site => (3+PaidBox.arity e a z+2^PaidBox.arity e a z)+1)
      (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ) (f := fun b : Fin e.count =>
        Finset.univ.sup fun z : (e.net b).Site => (3+PaidBox.arity e b z+2^PaidBox.arity e b z)+1)
        (Finset.mem_univ a))
    change 3+PaidBox.arity e a v+2^PaidBox.arity e a v+1 ≤ BoxRoster.paidWordLimit e at h
    let arity := PaidBox.arity e a v
    have hdim : arity ≤ 3+arity+2^arity+1 :=
      ((Nat.le_add_left arity 3).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    have hsize : 2^arity ≤ 3+arity+2^arity+1 := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    have limit : BoxRoster.paidWordLimit e ≤ 2^w-1 := by omega
    exact BankCharges.paid_factorFields e number a v _ ((hdim.trans h).trans limit) ((hsize.trans h).trans limit)
      (fun t => by have := ids t; omega)
  · simp [hx] at member

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSchemaBounds
section
/-! # Complete rosters and field-size bounds on the true selected tape formats

Every source row type enumerates its complete fixed rectangle. The template's
nine-field bindings and finite main packets keep a uniform scalar-count cap,
and every stored field retains its producing stage's bit width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening

/-- Physical roster completeness and the two bounds required by the final packet compiler. -/
structure Format.Bounded (S : Format) (cap W : ℕ) : Prop where
  /-- The physical roster contains as many entries as there are reserved row slots. -/
  roster : S.schema.rows.length = Fintype.card S.Rows
  /-- Each row's scalar tag vector fits the fixed relocation and packet-row capacity. -/
  fields : ∀ r, (S.schema.tags r).length ≤ cap
  /-- Its original scalar operands can be widened to the final word width. -/
  width : ∀ r, S.schema.width r ≤ W

variable {cap W : ℕ}

/-- Concatenating two real sources preserves completeness, field sizes, and widths. -/
theorem Format.Bounded.append {S T : Format} (hS : S.Bounded cap W) (hT : T.Bounded cap W) :
    (S.append T).Bounded cap W := by
  constructor
  · exact (S.schema.append_length T.schema).trans ((congrArg₂ (·+·) hS.roster hT.roster).trans
      (Measure.slots.append S T).symm)
  · rintro (r|t)
    · exact hS.fields r
    · exact hT.fields t
  · rintro (r|t)
    · exact hS.width r
    · exact hT.width t

/-- Parallel copies duplicate the whole roster while keeping each row's own word widths. -/
theorem Format.Bounded.parallel {S : Format} (hS : S.Bounded cap W) (k : ℕ) :
    (S.parallel k).Bounded cap W := by
  exact ⟨(S.schema.parallel_length k).trans ((congrArg (k*·) hS.roster).trans (Measure.slots.parallel S k).symm),
    fun r => hS.fields r.2,fun r => hS.width r.2⟩

/-- Every occupied bottom record or reserved hole has exactly its original scalar layout. -/
theorem Format.bounded_bottom {V : Type} [Fintype V] (rs : V → List CellSparse.Record) (holes w : ℕ)
    (tags : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) (width : w ≤ W) :
    (Format.bottom rs holes w).Bounded cap W :=
  ⟨bottom_length rs holes w,bottom_tags rs holes w cap tags,fun _ => width⟩

/-- Every new original endpoint or interior relay of the physical subdivision has nine scalar fields. -/
theorem Format.bounded_subdivision (m np extra w : ℕ) (nine : 9 ≤ cap) (hw : w ≤ W) :
    (Format.subdivision m np extra w).Bounded cap W := by
  refine ⟨subdivision_length w m np extra,fun r => ?_,fun _ => hw⟩
  change (List.ofFn Layer.kind).length ≤ _
  simpa only [List.length_ofFn] using nine

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The entire three-block update fits the stated cap even on malformed or rejected branch pins. -/
theorem bounded_fresh (A : Type) [Fintype A] (old np w : ℕ) (nine : 9 ≤ cap)
    (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) : (freshFormat e A old np w).Bounded cap W := by
  let l := Format.ofSchema (LayerRows.schema old D np w)
  let b := Format.ofSchema (Birth.schema e (0,false) A w)
  let h := Format.ofSchema (HookTape.schema old D w)
  have hl : l.Bounded cap W := by
    refine ⟨layer_length w old D np,fun _ => ?_,fun _ => hw⟩
    change (List.ofFn Layer.kind).length ≤ _
    simpa only [List.length_ofFn] using nine
  have hb : b.Bounded cap W := ⟨birth_length w e (0,false) A,
    fun r => (birth_tags w e (0,false) A r).trans main,fun _ => hw⟩
  have hh : h.Bounded cap W := ⟨hook_length w old D,fun _ => nine,fun _ => hw⟩
  exact hl.append (hb.append hh)

/-- Completeness of the original child tape and the fixed template caps suffice at the next round. -/
theorem Format.Bounded.round {S : Format} (h : S.Bounded cap W) (A : Type) [Fintype A] (k old np w : ℕ)
    (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W) :
    (Format.round e A k old np w S).Bounded cap W :=
  (h.parallel k).append (bounded_fresh e A old np w nine main hw)

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)
variable {cap W : ℕ} (nine : 9 ≤ cap) (main : birthTagBound e (0,false) ≤ cap) (hw : w ≤ W)

include nine main hw

/-- Preservation of exact rosters, tag cap and source width throughout one attained inner path. -/
theorem stage_from_epoch_bounded (base : Format) (t : ℕ) (prior : (epoch S start w base t).Bounded cap W)
    (j : ℕ) (hj : j ≤ S.rounds) : (stage S start w base t j).Bounded cap W := by
  induction j with
  | zero =>
    rw [stage_zero]
    exact prior.append (Format.bounded_subdivision _ _ _ w nine hw)
  | succ j ih =>
    rw [stage_next S start w base t ⟨j,hj⟩,innerRound]
    let A := Seeds S.source S.last (S.high (EnrichedOuter.offset S start t)) ⟨j,hj⟩
    let m := S.fanIn*(before S start t j).edges
    let n := Parallel.nestedCapacity S.fanIn (portSlots S start t 0) (j+1)
    have h := (ih (Nat.le_of_succ_le hj)).round e A S.fanIn m n w nine main hw
    apply Eq.mp _ h
    apply congrArg (fun T : Format => T.Bounded cap W)
    exact congrArg (fun fin => @Format.round _ _ _ _ _ e A fin S.fanIn m n w (stage S start w base t j))
      (Subsingleton.elim _ _)

/-- Roster length and per-row physical field bounds on every boundary and every inner stage. -/
theorem all_bounded (base : Format) (initial : base.Bounded cap W) :
    (∀ t, (epoch S start w base t).Bounded cap W) ∧
      ∀ t j, j ≤ S.rounds → (stage S start w base t j).Bounded cap W := by
  have outer (t : ℕ) : (epoch S start w base t).Bounded cap W := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      rw [epoch_next]
      exact stage_from_epoch_bounded S start w nine main hw base t ih S.rounds le_rfl
  exact ⟨outer,fun t j hj => stage_from_epoch_bounded S start w nine main hw base t (outer t) j hj⟩

/-- The list traversed by the actual public geometry compiler has the exact cardinality charged
in the carry-cost proof, for every attained inner step of every complete epoch. -/
theorem stage_roster (base : Format) (initial : base.Bounded cap W) {T t : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (j : ℕ) (hj : j ≤ S.rounds) :
    (stage S start w base t j).schema.rows.length = priorSlots S start (Fintype.card base.Rows) t j :=
  ((all_bounded S start w nine main hw base initial).2 t j hj).roster.trans
    (stage_slots S start w base deep ht j hj)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordMeasures
section
/-! # Physical row and immutable field counts of the exterior sewing tape

Every candidate fragment reserves its clamp and equality record slots. The
six clamp tags and nine equality tags are charged separately in the roster,
while both records read the same nine-word scalar bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open CellPacketGeometry.History Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open private tags count count_le from OAI.Fused.B0378x0

/-- The chronological roster has two opcode slots at every possible fragment. -/
theorem schema_length (n w : ℕ) : (schema n w).rows.length = 2*n := by
  simp [schema,List.length_flatMap,Nat.mul_comm]

/-- The reserved row pin type has exactly the roster length. -/
theorem row_card (n : ℕ) : Fintype.card (Row n) = 2*n := by simp [Row,Nat.mul_comm]

/-- All immutable scalar bits use the one shared nine-word bank per fragment. -/
theorem payload_card (n w : ℕ) : Fintype.card (Payload n w) = 9*n*w := by simp [Payload]; ring

/-- The roster includes six clamp tags followed by nine equality tags for each candidate. -/
theorem schema_tagWords (n w : ℕ) : tagWords (schema n w) = 15*n := by
  have h (xs : List (Fin n)) : ((xs.flatMap (fun i => [(i,false),(i,true)])).map
      (fun r => (tags r.2).length)).sum = 15*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        tags,List.length_ofFn,count,Bool.false_eq_true,ite_false,ite_true,List.sum_cons,List.sum_nil,
        List.length_cons] at ih ⊢
      omega
  exact (h (List.finRange n)).trans (congrArg (15*·) (@List.length_finRange n))

/-- The appended exterior section fits the same nine-field and word-width limits as final bindings. -/
theorem schema_bounded (n w : ℕ) {cap W : ℕ} (nine : 9≤cap) (width : w≤W) :
    (Format.ofSchema (schema n w)).Bounded cap W := by
  refine ⟨(schema_length n w).trans (row_card n).symm,fun r => ?_,fun _ => width⟩
  change (tags r.2).length ≤ cap
  simpa only [tags,List.length_ofFn] using (count_le r.2).trans nine

/-- Exact increment of each frozen format measure when sewing is appended to the true predecessor history. -/
theorem append_count (S : Format) (n w : ℕ) (M : Measure) :
    M.count (S.append (Format.ofSchema (schema n w))) = M.count S +
      match M with
      | .slots | .rows => 2*n
      | .words => 15*n
      | .payload => 9*n*w := by
  rw [M.append]
  congr 1
  cases M
  · exact row_card n
  · exact schema_length n w
  · exact schema_tagWords n w
  · exact payload_card n w

/-- The actual old site lookup rows, both directions of each old cable, and all six
reserved original team/tile fragments fit the selected terminal routing rectangle. -/
theorem fragment_slots_le (s : Shape) (cells original replicas tiles : ℕ) :
    s.sites + (2*s.edges + 6*(replicas+1)*tiles) + 1 ≤ routingRows s cells original ((replicas+1)*tiles) := by
  unfold routingRows CellAddressCircuit.count
  rw [Nat.mul_assoc 6]
  omega

/-- Additional source volume of the actual sewn format in the history template. -/
theorem schema_volume (s : Shape) (cells original replicas tiles w : ℕ) :
    let n := 2*s.edges+6*(replicas+1)*tiles
    (schema n w).rows.length + tagWords (schema n w) ≤ 17*routingRows s cells original ((replicas+1)*tiles) ∧
      Fintype.card (Payload n w) ≤ 9*routingRows s cells original ((replicas+1)*tiles)*w := by
  intro n
  have total := fragment_slots_le s cells original replicas tiles
  have h : n ≤ routingRows s cells original ((replicas+1)*tiles) := by dsimp [n]; omega
  rw [schema_length,schema_tagWords,payload_card]
  exact ⟨(by omega),Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)⟩

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordCost
section
/-! # Gate budget of the complete authentic exterior sewing record compiler

The compiler charges the given physical raw-fragment frame once. The remaining
terms account for sorting and merging the raw rectangle, two actual site
lookups, and writing both candidate opcodes on their shared scalar bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {s n w R W : ℕ} {σ : Type*} [Fintype σ] (code : Fin s ↪ Fin (2^w))
    (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

/-- Cost of the actual frame, uniformly bounded in the public word width and the
logarithm of the physical site-plus-fragment rectangle. -/
theorem tape_cubic (room : s+n+1 ≤ R) (logs : Nat.clog 2 R ≤ W) (bits : w ≤ W) :
    (tape code raw col).size ≤ raw.size + 27000*R*(W+1)^3 := by
  have hl := (Nat.clog_mono_right 2 (show s+n ≤ R by omega)).trans logs
  have small := (Nat.clog_mono_right 2 (show n ≤ R by omega)).trans logs
  have lookup := lookupCost_cubic s n w w W hl bits bits
  let unit := R*(W+1)^3
  have sort : 3000*(n+1)*(w+Nat.clog 2 n+1)^3 ≤ 24000*unit := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3000 (show n+1 ≤ R by omega))
      (Nat.pow_le_pow_left (show w+Nat.clog 2 n+1 ≤ 2*(W+1) by omega) 3)).trans_eq (by dsimp [unit]; ring)
  have locations : 2*lookupCost s n w w ≤ 2000*unit :=
    (Nat.mul_le_mul_left 2 (lookup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)))).trans_eq
      (by dsimp [unit]; ring)
  have fields : 2*n*(1+w)+9*n*w ≤ 11*R*(W+1) := by
    have h := (show n ≤ R by omega)
    apply (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (show 1+w ≤ W+1 by omega))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h) (show w ≤ W+1 by omega))).trans_eq
    ring
  have emit : (2*n*(1+w)+9*n*w)*(16*w+22) ≤ 242*unit := by
    have two : (W+1)^2 ≤ (W+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    exact (Nat.mul_le_mul fields (show 16*w+22 ≤ 22*(W+1) by omega)).trans
      ((by ring : 11*R*(W+1)*(22*(W+1))=242*(R*(W+1)^2)).trans_le
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left R two)))
  apply (tape_size code raw col).trans
  rw [Nat.mul_assoc 27000]
  change _ ≤ raw.size+27000*unit
  omega

/-- Charge the two concrete fragment input rectangles and the complete sewing
compiler at the terminal schedule's actual lookup capacity. -/
theorem joined_tape_cubic {τ : Type} [Fintype τ] (shape : Shape) (cells original replicas tiles : ℕ)
    (sites : Fin shape.sites ↪ Fin (2^w))
    (wires : Frame τ (Fragment.Pin (2*shape.edges) w))
    (ports : Frame τ (Fragment.Pin (6*(replicas+1)*tiles) w)) (fields : Amounts shape.sites w → τ)
    (logs : Nat.clog 2 (routingRows shape cells original ((replicas+1)*tiles)) ≤ W) (bits : w≤W) :
    (tape sites (Fragment.joinFrame wires ports) fields).size ≤
      wires.size + ports.size + 27000*routingRows shape cells original ((replicas+1)*tiles)*(W+1)^3 := by
  simpa only [Fragment.joinFrame_size] using tape_cubic sites (Fragment.joinFrame wires ports) fields
    (fragment_slots_le shape cells original replicas tiles) logs bits

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnPhysicalHistoryCost
section
/-! # Charged chronological source of the signed terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField VPVNP.VerifierNetwork
open private rawFrame oldAmount earlier from OAI.Fused.W0078

/-- The saved chronological rows and the previous per-site widths are projections
of the installed terminal state. Only the raw fragments and the new sewing rows
add gates when these two banks are joined. -/
theorem terminalHistory_cubic {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w rows W : ℕ}
    (previous : Format) (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))
    (fit : s+n+1 ≤ rows) (indexWidth : Nat.clog 2 rows ≤ W) (wordWidth : w ≤ W) :
    (terminalHistory (Geo:=Geo) previous code raw).size ≤ raw.size+27000*rows*(W+1)^3 := by
  simpa only [terminalHistory,complete_size,earlier,Frame.initial_size,Nat.zero_add,rawFrame,
    Frame.subst_size] using tape_cubic code (rawFrame (Geo:=Geo) previous raw) (oldAmount previous) fit indexWidth wordWidth

end Packing.Inherited.FrozenTape.Sewn

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- Cost in the actual routing rectangle of the old-cable pass, the six
team/tile fragment slots, their stable merge and the appended chronological
records consumed by the signed terminal packet. -/
theorem terminal_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    (Sewn.terminalHistory (Geo:=Geo) previous F.sites raw).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  intro raw
  let rows := routingRows shape C original ((R+1)*V)
  have mult : 0 < copies := by
    by_contra! no
    rw [show copies = 0 by omega,Nat.mul_zero] at count
    omega
  have ports : groups*V ≤ (R+1)*V := Nat.mul_le_mul_right V
    ((Nat.le_mul_of_pos_right groups mult).trans_eq count)
  have before : 1+CellAddressCircuit.count shape.sites shape.edges (groups*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    omega
  have after : 1+CellAddressCircuit.count shape.sites (shape.edges+4*(R+1)*V) ((R+1)*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    rw [Nat.mul_assoc 4]
    omega
  have addr : Nat.clog 2 (4*rows) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    have bound := (Nat.le_pow_clog (by decide : 1<2) rows).trans (Nat.pow_le_pow_right (by decide) logs)
    simpa only [pow_add,pow_two,Nat.reduceMul,Nat.mul_comm 4] using Nat.mul_le_mul_left 4 bound
  have fragment := physicalOperands_cubic G hV count hg small F name present before after (by omega : w ≤ W+2) addr
  have compare : (W+2+1)^3 ≤ 27*(W+1)^3 :=
    (Nat.pow_le_pow_left (by omega : W+2+1≤3*(W+1)) 3).trans_eq (by ring)
  have frag : raw.size ≤ 1436400*rows*(W+1)^3 :=
    fragment.trans ((Nat.mul_le_mul_left (13300*(4*rows)) compare).trans_eq (by ring))
  have tape := Sewn.terminalHistory_cubic (Geo:=Geo) previous F.sites raw
    (Sewn.fragment_slots_le shape C original R V) logs hw
  exact tape.trans ((Nat.add_le_add_right frag _).trans_eq (by change _ = 1463400*rows*(W+1)^3; ring))

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignedSeedDecay
section
/-! # Decay of the actual signed verifier grid at the selected batch length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing PhysicalEpochs DeckGrid GridPlacement
open Diagonal.ExternalSew TeamContraction PreparedBins TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n d : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order pos copies

/-- The signed seed's active directions are precisely the channels between distinct cells. -/
theorem seed_exactCrossings (table : (N).Tables K) : (seedRoutes S G d order pos copies table).ExactCrossings := by
  intro c
  rw [seed_origin,seed_origin]
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  constructor
  · intro h eq
    exact (of_decide_eq_true h) (coord.injective eq)
  · intro h
    exact decide_eq_true fun eq => h (congrArg coord eq)

/-- Initial potential per verifier copy, computed on the signed seed's own stored route. -/
theorem seed_initialPotential {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hc : 0 < copies) (hτ : 0 ≤ τ)
    (site : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ))
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) (table : (N).Tables K) :
    (seedRoutes S G d order pos copies table).potential S.weight / copies ≤
      ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ) *
        volume τ r n*(logWidth r n:ℝ)^3 := by
  let V := CoverScale.sites (Cube D) (d+1)
  let H := seedChannelWidth n r axes d
  let J := Fintype.card (Direction axes)
  have h := (seedGeometry G d order pos copies).potential_le_of_reduction (factorEnum D).symm table
    (seedRoutes S G d order pos copies table) (seed_origin S G d order pos copies table) S.weight_pos.le
    (W := copies*H) (fun _ => le_rfl)
  have vq : CoverScale.sites (Fin axes) (d+1) = V := by
    simp only [V,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have site' : (CoverScale.sites (Fin axes) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [vq]; exact site
  have raw := grid_width_budget (q := axes) (Fin axes) hn hr hτ site' parse
  have width : (V:ℝ)*H ≤ (96*(4*axes+1)+1:ℝ)*volume τ r n*(logWidth r n:ℝ)^3 := by
    rw [← vq]
    simpa only [H,seedChannelWidth,GridHosts.tileCount,CoverScale.sites,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using raw
  apply (div_le_iff₀ (by exact_mod_cast hc : 0 < (copies:ℝ))).mpr
  apply h.trans
  rw [Nat.cast_mul]
  have hw : 0 ≤ 1+2*S.weight := by linarith [S.weight_pos]
  have total := mul_le_mul_of_nonneg_left width (mul_nonneg (mul_nonneg hw (Nat.cast_nonneg J)) (Nat.cast_nonneg copies))
  change (1+2*S.weight)*V*J*(copies*H) ≤ ((1+2*S.weight)*J*_) * _ * _ * copies
  linarith only [total]

private theorem log_cube_le {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) : (logWidth r n:ℝ)^3 ≤ (n:ℝ)^(τ/20) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (mul_pos rpos npos)
  calc
    (r:ℝ)*n*(logWidth r n:ℝ)^3 ≤ (batchVolume n r:ℝ) := by
      have budget : r*n*logWidth r n^3 ≤ batchVolume n r := by
        rw [PublicCapacity.public_logWidth]
        unfold batchVolume
        rw [Nat.mul_comm r n]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      exact_mod_cast budget
    _ ≤ (r:ℝ)*n*(n:ℝ)^(τ/20) := by simpa only [volume,Real.rpow_add npos,Real.rpow_one,mul_assoc] using parse

/-- The original parse-volume fit already controls the cubic logarithm from the grid routing.
Thus every batch with that fit shares the signed width threshold, including a previously chosen
stretched sequence of batches. -/
theorem eventually_seed_decay {τ : ℝ} (hτ : 0 < τ) (small : τ < 1/2) (A B δ : ℝ)
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (batchVolume n r:ℝ) ≤ volume τ r n →
      A*volume τ r n*(logWidth r n:ℝ)^3 / 2^epochs τ n + 2*B*r*(n:ℝ)^(9/10:ℝ) ≤
        δ*exterior (τ/5) r n := by
  have hex : 0 < 1-τ/5 := by linarith
  have part := eventually_le_rounded_width (show (1+τ/20+τ/20)+(-τ) < 1-τ/5 by linarith)
    hex (show 0 < δ/2 by positivity) (2*A)
  have sites := eventually_le_rounded_width (show 9/10 < 1-τ/5 by linarith)
    hex (show 0 < δ/2 by positivity) (2*B)
  filter_upwards [part,sites,eventually_ge_atTop 1] with n first second hn
  intro r hr parse
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have charged : A*volume τ r n*(logWidth r n:ℝ)^3 / 2^epochs τ n ≤ (r:ℝ)*(δ/2*width n (1-τ/5)) := by
    calc
      _ = (A*volume τ r n*(logWidth r n:ℝ)^3)*(1/2^epochs τ n) := by ring
      _ ≤ (A*((r:ℝ)*(n:ℝ)^(1+τ/20))*(n:ℝ)^(τ/20))*(2*(n:ℝ)^(-τ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (log_cube_le hn hr parse) (by unfold volume; positivity))
          (VPVNP.Compression.inv_two_pow_blockCount τ hn) (by positivity) (by positivity)
      _ = (r:ℝ)*((2*A)*(n:ℝ)^((1+τ/20+τ/20)+(-τ))) := by
        rw [Real.rpow_add npos (1+τ/20+τ/20) (-τ),Real.rpow_add npos (1+τ/20) (τ/20)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left first (Nat.cast_nonneg _)
  have rest := mul_le_mul_of_nonneg_left second (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
  simp only [exterior,Nat.cast_mul]
  linarith only [charged,rest]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSewnWidth
section
/-! # The signed shortening processor fits the cube's full crossing budget

Each paired interval is one cable. Counting its two incidences gives twice its width,
so the complete exterior adds at most half the total per-team exterior allowance.
The reduced-cell crossings of the internal network are exactly the active terminal
width measured along the same compiled history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Shortening Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R ell : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "seedBits" => fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
local notation "admit" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))

namespace SeedPlan

variable (plan : SeedPlan S n r d T copies headerFactor Q)

/-- Widths of both the actual flattened and the sewn terminal at the exact signed seed state.
The public words, factor tables, admissibility witness and selected history may all vary. -/
def SewnWidths (count : (fan S)^T*copies = R+1) (ell X : ℕ) (δ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} (G : Wiring R r t pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index,
    let state := ((packHistory bottom M.epoch T).term q).val
    let cell (v : state.pack.layout.Site) := reduceMove (depth S (d+1) T) (state.route.origin v)
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    (intercellWidth (flattenPack T state.pack).layout cell : ℝ) ≤ δ*(R+1:ℕ)*X ∧
      (intercellWidth sewn cell : ℝ) ≤ (δ+1/2)*(R+1:ℕ)*X ∧
      (δ ≤ 1/2 → intercellWidth sewn cell ≤ (R+1)*X)

/-- The total prewiring bound, the true initial cover and the scalar decay estimate pay
for all crossing widths on every history of this signed plan. -/
theorem sewnWidths_of_decay {τ δ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hc : 0 < copies) (hτ : 0 ≤ τ)
    (count : (fan S)^T*copies = R+1) (X : ℕ) (linkFit : r*R*ell ≤ X)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n)
    (site : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*(n:ℝ)^(9/10:ℝ))
    (decay : let A := ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ)
      A*volume τ r n*(logWidth r n:ℝ)^3/2^T + 2*S.error*r*(n:ℝ)^(9/10:ℝ) ≤ δ*X) :
    plan.SewnWidths count ell X δ := by
  intro t pins inner Edge G order pos table words ready bottom M q state cell sewn
  let L := (flattenPack T state.pack).layout
  have seed := Boundary.seed_exactCrossings S G order pos copies table
  have raw := plan.compiled.history_intercellWidth bottom seed T q
  have start := Boundary.seed_initialPotential S G order pos copies hn hr hc hτ site parse table
  have cap := M.normalizedPotential bottom hc T q
  have measured : state.route.nonlocalWidth ≤ state.route.potential S.weight :=
    le_add_of_nonneg_right (mul_nonneg S.weight_pos.le state.route.nonneg_width_concentration.2)
  have inside : state.route.nonlocalWidth / ((copies:ℝ)*(fan S:ℝ)^T) ≤ δ*X := by
    apply (div_le_div_of_nonneg_right measured (by positivity)).trans (cap.trans _)
    apply le_trans _ decay
    refine add_le_add (div_le_div_of_nonneg_right start (by positivity)) ?_
    have h := mul_le_mul_of_nonneg_left site (show 0 ≤ 2*S.error by linarith [S.error_pos])
    simpa only [mul_assoc] using h
  have denom : (copies:ℝ)*(fan S:ℝ)^T = (R+1:ℕ) := by exact_mod_cast (Nat.mul_comm copies ((fan S)^T)).trans count
  rw [denom] at inside
  have before : (intercellWidth L cell : ℝ) ≤ δ*(R+1:ℕ)*X := by
    calc
      _ = state.route.nonlocalWidth := raw
      _ ≤ δ*X*(R+1:ℕ) := (div_le_iff₀ (by positivity)).mp inside
      _ = _ := by ring
  let hosts := enrichedBlockHosts G axes d order pos count M bottom rfl q
  let w := G.program.length+t
  let g := GridHosts.inputBlockWidth r n axes d
  have total : 2*(∑ c : Cables R r w ell g, cableWidth c) = (R+1)*(r*R*ell) :=
    twice_physical_width (R := R) (r := r) w (2*w+R*ell) ell g
  have twice : 2*intercellWidth sewn cell ≤ 2*intercellWidth L cell+(R+1)*X := by
    have physical : intercellWidth sewn cell ≤ intercellWidth L cell+∑ c : Cables R r w ell g, cableWidth c :=
      hosts.bundle.intercell_le cell
    have ext := Nat.mul_le_mul_left (R+1) linkFit
    omega
  have final : (intercellWidth sewn cell:ℝ) ≤ (δ+1/2)*(R+1:ℕ)*X := by
    have cap' := (Nat.cast_le (α := ℝ)).mpr twice
    push_cast at cap' before ⊢
    linarith only [cap',before]
  refine ⟨before,final,fun hd => ?_⟩
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact final.trans (by
    calc
      _ ≤ (1:ℝ)*(R+1:ℕ)*X := by gcongr; linarith
      _ = _ := by rw [one_mul])

end SeedPlan
end PackedHistoryCircuit.Normalized.SelectedSchedule

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {scales : EpochScales S a extra}

/-- Every signed processor plan at the joint schedule's already chosen length has the full
cube crossing budget. The threshold precedes the private verifier, its table, and the native
histogram. Taking δ at most one half gives the integral allowance without an additional factor. -/
theorem JointSchedule.eventually_signedSewnWidths (b : JointSchedule.{u} scales E deg Q A B j) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs scales.τ n
    let copies := TeamScales.width n scales.α
    let R := b.physical.teamsPred n
    ∀ header work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies = R+1,
        plan.SewnWidths count (b.physical.link n) (exterior ((scales.τ:ℝ)/5) r n) δ := by
  have tau : 0 < (scales.τ:ℝ) := by exact_mod_cast scales.tau_pos
  let axes := Fintype.card (Cube D)
  let C := ((1+2*S.weight)*Fintype.card (Direction axes)*(96*(4*axes+1)+1):ℝ)
  have hC : 0 ≤ C := by
    have hw : 0 ≤ 1+2*S.weight := by linarith [S.weight_pos]
    dsimp only [C]
    positivity
  have ht : (scales.τ:ℝ) < 1/2 := by linarith [scales.alpha_small,scales.tau_small]
  filter_upwards [b.eventually_lengths 0,Boundary.eventually_seed_decay tau ht C S.error δ hC hδ,
    eventually_ge_atTop 1] with n length decay hn
  intro r d T copies R header work plan
  have hr : 1 ≤ r := stretch_one ..
  have count : (fan S)^T*copies = R+1 := (Nat.mul_comm ..).trans (b.sizes hn).1.symm
  have linkFit : r*R*b.physical.link n ≤ exterior ((scales.τ:ℝ)/5) r n := by
    rw [(b.sizes hn).2.1,← (b.sizes hn).1]
    exact physical_exterior_le _ R r n
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have pos : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]
    omega
  have copies_pos : 0 < copies := by
    by_contra! hc
    simp [Nat.eq_zero_of_le_zero hc] at count
  refine ⟨count,plan.sewnWidths_of_decay hn hr copies_pos tau.le count _ linkFit length.parse ?_
    (decay r hr length.parse)⟩
  rw [hd]
  exact length.cover.2.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI
end
