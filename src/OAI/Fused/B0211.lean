-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0194x2
import OAI.Computability.BorderVNP.TeamContractionLayout
import OAI.Fused.B0135
import OAI.Fused.B0197x1
import OAI.Fused.B0032
import OAI.Fused.B0179
import OAI.Fused.B0199

-- SOURCE OAI.Computability.BorderVNP.FiniteTeamContraction
section
/-! # Field-valued processor teams with the physical diagonal wiring

The live contraction uses the manuscript's literal prefix, private and shared
link positions, and its zero-clamped slots. The same physical assignment can
be read as the ports of the repeated batch network. On each accepting native
trace, field weights also survive the unique extension to the checked team
history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Diagonal Crossing Packing Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]
variable {R r t d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge)

/-- The value of the physical field processors in one team at fixed exterior data. -/
noncomputable def fieldValue [Fintype Edge] (F : Type*) [Field F] [Fintype F]
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)) : F :=
  ∑ int : Edge → Bool, ∏ j : Fin r, FPath.U F (G.word pin ext int team j)

/-- The actual physical contraction over all shared and interior bits. -/
noncomputable def fieldContraction [Fintype Edge] (F : Type*) [Field F] [Fintype F] (pin : Fin d → Bool) : F :=
  ∑ links : Layout.Wire R r link Edge → Bool, ∏ proc : Fin (R+1) × Fin r,
    FPath.U F (fun i => (G.slot proc i).read pin links)

/-- Reindex the physical assignments by shared bits and independent teams. -/
theorem fieldContraction_eq [Fintype Edge] (pin : Fin d → Bool) :
    fieldContraction G F pin = ∑ ext, ∏ team, fieldValue G F pin ext team := by
  let E := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let total := fun links : Layout.Wire R r link Edge → Bool =>
    ∏ proc, FPath.U F (fun j => (G.slot proc j).read pin links)
  rw [show fieldContraction G F pin = ∑ p, total (E p) from (E.sum_comp total).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ext _
  rw [show (∏ u, fieldValue G F pin ext u) = ∑ ints : Fin (R+1) → Edge → Bool,
      ∏ u, ∏ j, FPath.U F (G.word pin ext (ints u) u j) from Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro ints _
  dsimp only [total]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => congrArg (FPath.U F) (G.read_eq pin ext ints u j)

/-- Insert each physical processor word into the corresponding nested pack ports. -/
def packInputs {P : Type} {bits : P → ℕ} (b K : ℕ) : (h : ℕ) →
    (PackPorts Unit b K h → Ports bits) → Ports (packWidth bits b K h)
  | 0, word, p => word (p.1,()) p.2
  | h+1, word, p => packInputs b K h (fun i => word (p.1,i)) p.2

/-- Each original processor reads its own word after the nesting of parallel copies. -/
theorem copyPorts_packInputs {P : Type} {bits : P → ℕ} (b K h : ℕ)
    (words : PackPorts Unit b K h → Ports bits) (i : PackPorts Unit b K h) :
    FiniteDiagonal.copyPorts b K h (packInputs b K h words) i = words i := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih (fun j => words (i.1,j)) i.2

/-- Reindex the actual live wiring into precisely the team copies of the packed
network. Subsequent substitution can now use its original terminal order. -/
theorem fieldContraction_eq_live [Fintype Edge] (b K h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (pin : Fin d → Bool) :
    fieldContraction G F pin = FiniteDiagonal.live (F := F) (n := n) (r := r) (b := b) (K := K) h
      (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  unfold fieldContraction FiniteDiagonal.live
  apply Finset.sum_congr (by ext z; simp)
  intro links _
  rw [Fintype.prod_prod_type]
  simp only [copyPorts_packInputs,FiniteDiagonal.tensorPower]
  exact (e.prod_comp (fun team => ∏ j, FPath.U F (fun i => (G.slot (team,j) i).read pin links))).symm

variable {K Q : Type} [Fintype K] [DecidableEq K] [Fintype Q]

/-- A fixed finite-field validator evaluated on each literal processor word. The
common threshold is independent of the team count, shared wires, and all bit values. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (weight : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C weight start) →
      ∀ pin ext int team j, FPath.U F (G.word pin ext int team j) =
        FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [FieldStack.eventually_prefix_value input u hu clock C weight start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have hl : List.ofFn word = raw := G.read_bits pin ext (fun _ => int) team j
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw := hl.trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg,← hraw] at hc
  change FPath.U F word = FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input raw)
  rw [← hl]
  simpa only [FPath.U_eq_paths,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using hc

variable {w : ℕ} {S : Type*}

/-- The native field sum records a factor for each chronological processor event. -/
noncomputable def nativeValue (M : MachineInput w S) (b : Bounds r M.inputSize) (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (NativePath M b.ticks b.burst b.privateClock)
  ∑ p : NativePath M b.ticks b.burst b.privateClock, (p.val.map weight).prod

/-- Field sum over the independently checked histories, with the actual block boundaries. -/
noncomputable def historyValue (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (CheckedHistory M b place)
  ∑ t : CheckedHistory M b place, t.val.weight weight

omit [Fintype F] in
/-- Each path has exactly one checked history and preserves its field product. -/
theorem historyValue_eq_native (M : MachineInput w S) (b : Bounds r M.inputSize)
    (place : Placement b w) (weight : TeamRAM.Event w → F) :
    historyValue M b place weight = nativeValue M b weight := by
  unfold historyValue nativeValue
  apply Finset.sum_equiv (pathEquivHistory M b place).symm (by simp)
  intro t _
  exact t.property.1.weight_eq weight

end FieldTeam

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLayoutFieldContraction
section
/-! # Finite-field evaluation of the full physical layout

A finite field accumulator on a fixed processor table multiplies the actual
local factors of each path. At every sufficiently large processor length the
sum over shared links can therefore be computed from the product-weighted
paths on the complete physical words. Substitution into a packed network uses
those same words at the original batch ports and expands into its actual cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP RAMTape UniversalMachine Filter Crossing Packing TeamContraction FieldTeam
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The one compiled literal realizes the finite-field product-weighted validator on
the complete wiring. Its threshold is independent of the assignments, geometry and
number of teams, and the factors may be arbitrary elements of the finite field. -/
theorem eventually_field_product_contraction {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
    (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    let P := FieldStack.clockedMachine input u (FieldStack.productCode C factor)
      (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix P → ∀ pin,
      fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
        ∑ int : Edge → Bool, ∏ j : Fin r,
          FieldStack.productPaths C factor terminal (n^u) start
            (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  intro P
  filter_upwards [FieldTeam.eventually_site_value input u hu clock (FieldStack.productCode C factor)
    (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)] with n atLength
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro team _
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  apply Finset.prod_congr rfl
  intro j _
  simpa only [FieldStack.productCode_value,one_mul] using
    atLength _ _ _ _ _ _ _ G hG pin ext int team j

/-- The field value of a real layout, with the original team order, equals the
sum over the independently assigned cell interiors of the adaptively packed network. -/
theorem field_contraction_eq_cells {R r t d link inner n D b K : ℕ}
    {Edge Cell : Type} [Fintype Edge] [Fintype Cell] [DecidableEq Cell]
    (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (B : ValuedPack F D (fun _ : Fin r × Fin n => 1))
    (computes : ∀ x, B.tensor x = FiniteDiagonal.tensorPower F n r x)
    (h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (fun _ : Fin r × Fin n => 1) b K l)),
      Shortening.History (parallelPacks child)) :
    let H := packHistory (unshortened B b K 0) (fun l child => replacementProfiles (select l child)) h
    ∀ (cells : (i : H.Index) → (H.term i).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
      fieldContraction G F pin = ∑ links : Layout.Wire R r link Edge → Bool, ∑ i : H.Index,
        let p := H.term i
        (p.1.cellNetwork (cells i) pos).value (p.1.cellTables (cells i) pos p.2)
          (packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  intro H cells pos
  rw [fieldContraction_eq_live G b K h e pin]
  have expansion := FiniteDiagonal.live_eq_cell_expansion (Wire := Layout.Wire R r link Edge)
    B computes h select
    (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links))
    cells pos
  exact expansion.trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

/-- Replacing checked histories by actual native RAM traces preserves the full
field-valued contraction, including factors outside the prime subfield. -/
theorem field_contraction_eq_native_values {R r t d link inner n w : ℕ}
    {Edge : Type} [Fintype Edge] {S : Type*} (G : Wiring R r t d link inner n Edge)
    (pin : Fin d → Bool)
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (b : ∀ ext team, Bounds r (M ext team).inputSize)
    (place : ∀ ext team, Placement (b ext team) w)
    (weight : (Exterior R r link → Bool) → Fin (R+1) → TeamRAM.Event w → F)
    (localHistories : ∀ ext team, fieldValue G F pin ext team =
      FieldTeam.historyValue (M ext team) (b ext team) (place ext team) (weight ext team)) :
    fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
      FieldTeam.nativeValue (M ext team) (b ext team) (weight ext team) := by
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    (localHistories ext team).trans (FieldTeam.historyValue_eq_native ..)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedRead
section
/-! # Exact prior site reads after a public combining step

Every bit of an old incident cable belongs to one ordered band. An unselected
band uses the retained cable. A selected band uses the hook at the old site's
end, with the source chosen at a self-loop as in the cut tensor. The original
external port words are read at their old sites. These reassembled words are
the complete inputs to the inherited field and tagged tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev out := output e p bin perm positive first q
private noncomputable abbrev cut := (partition p.layout bin perm m).selected
private noncomputable abbrev bands := layout p.layout bin perm m

/-- An incident cable of the old site; loops carry a single local argument. -/
abbrev Incident {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {z : N.Edge // N.src z = v ∨ N.dst z = v}

/-- The live successor cable carrying one band at the old site. On a cut
self-loop the old table selects its source hook. -/
noncomputable def oldBandWire (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    Incident (out e p bin perm positive first q).layout (.inl v) :=
  if h : (z.val,b) ∈ cut (m := m) p bin perm then
    if hs : p.layout.src z.val = v then
      ⟨.inl (.inl ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl hs)⟩
    else
      ⟨.inl (.inr ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl (z.property.resolve_left hs))⟩
  else ⟨.inr (.inl ⟨(z.val,b),h⟩),z.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩

/-- All three physical cable kinds have exactly the width of the old band. -/
theorem oldBandWire_width (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    (out e p bin perm positive first q).layout.width (oldBandWire e p bin perm positive first q v z b).val =
      (bands (m := m) p bin perm).width (z.val,b) := by
  unfold oldBandWire
  split
  · split <;> rfl
  · rfl

/-- Physical bit word of one band as read by the old site in the true cut table. -/
noncomputable def oldBandWord (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) : Bool :=
  if h : (z.val,b) ∈ cut (m := m) p bin perm then
    if _hs : p.layout.src z.val = v then y (.inl (.inl ⟨(z.val,b),h⟩)) k
    else y (.inl (.inr ⟨(z.val,b),h⟩)) k
  else y (.inr (.inl ⟨(z.val,b),h⟩)) k

set_option backward.isDefEq.respectTransparency false in
/-- A public incident-cable read at the ordered band ordinal gives its correct bit. -/
theorem oldBandWord_read (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) :
    oldBandWord e p bin perm positive first q y v z b k =
      y (oldBandWire e p bin perm positive first q v z b).val
        (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k) := by
  let G := (out e p bin perm positive first q).layout
  let c := oldBandWire e p bin perm positive first q v z b
  have same {edge : G.Edge} (he : c.val = edge) (l : Fin (G.width edge)) (hl : l.val = k.val) :
      y edge l = y c.val (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k) := by
    subst edge
    exact congrArg (y c.val) (Fin.ext hl)
  unfold oldBandWord
  split
  · rename_i h
    split
    · rename_i hs
      exact same (edge := .inl (.inl ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_left h,dite_eq_left hs]) k rfl
    · rename_i hs
      exact same (edge := .inl (.inr ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_left h,dite_eq_right hs]) k rfl
  · rename_i h
    exact same (edge := .inr (.inl ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_right h]) k rfl

/-- Reassembled word of an old incident cable, at the original local bit indices. -/
noncomputable def oldWireWords (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (k : Fin (p.layout.width z.val)) : Bool :=
  let b := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
  oldBandWord e p bin perm positive first q y v z b.1 b.2

/-- Original local exterior port words, with their unchanged physical lane order. -/
def oldPortWords (x : Ports bits) (v : p.layout.Site) (z : {u : P // p.layout.attach u = v}) :
    Fin (bits z.val) → Bool := x z.val

/-- Staging the band at its old ordinal recovers the whole word expected by the
prior table. This includes all retained pieces, selected hooks and zero-width rows. -/
theorem oldWireWords_at (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) :
    oldWireWords e p bin perm positive first q y v z ((p.layout.bandOrder (label p.layout bin perm m) z.val b) k).val =
      oldBandWord e p bin perm positive first q y v z b k := by
  let g := fun t : Σ i, Fin ((bands (m := m) p bin perm).width (z.val,i)) =>
    oldBandWord e p bin perm positive first q y v z t.1 t.2
  exact congrArg g ((p.layout.bandIndex (label p.layout bin perm m) z.val).symm_apply_apply ⟨b,k⟩)

private noncomputable abbrev inserted :=
  (partition p.layout bin perm m).parallel (seedNetwork e (blocks p.layout bin perm m)
    (p := pieces (m := m) p bin perm) (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q)

set_option backward.isDefEq.respectTransparency false in
/-- At an inherited site, the old local row is reconstructed identically for any
type of table entries and any tables installed inside the selected cut. -/
theorem sewn_table_read {R : Type*} (table : p.layout.Tables R)
    (inner : (inserted e p bin perm positive q).Tables R) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let B := bands (m := m) p bin perm
    let S := cut (m := m) p bin perm
    (out e p bin perm positive first q).layout.read ((B.cut S).sewTables (inserted e p bin perm positive q)
      (B.cutTables S (p.layout.bandTables (label p.layout bin perm m) table)) inner) y x (.inl v) =
        table v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) := by
  apply congrArg (fun f => table v f (oldPortWords p x v))
  funext z k
  dsimp only [oldWireWords, oldBandWord, Network.bandTables, Network.cutTables, Network.sewTables, Network.read, cut, bands]
  have hsrc (b : Band D) : (layout p.layout bin perm m).src (z.val,b) = p.layout.src z.val := rfl
  simp only [dite_apply,hsrc]
  congr!

/-- Exact factor at any inherited physical site of the field-valued sewn output. -/
theorem old_table_read (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    (out e p bin perm positive first q).layout.read (out e p bin perm positive first q).table y x (.inl v) =
      p.table v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) :=
  sewn_table_read e p bin perm positive first q p.table _ y x v

open Diagonal.CellEntries

/-- The genuine tagged round uses the old table, preserving the complete gadget and
parameter record at each inherited site on every assignment of the successor wires. -/
theorem old_tagged_read {Param Gadget : Type*} (tags : p.layout.Tables (Entry Param Gadget))
    (position : e.Entry → Gadget) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let src : Pack D P bits (Entry Param Gadget) := ⟨p.layout,tags⟩
    let next := roundTags src bin perm e position positive first q
    next.layout.read next.table y x (.inl v) =
      tags v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) :=
  sewn_table_read e p bin perm positive first q tags _ y x v

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedWidths
section
/-! # Cable and external port widths at an inherited site

Each band of an incident input cable has its own physical wire in the combining
output. For a selected loop the old table reads the source hook, so the second
hook can increase the total physical width. Every external port keeps its width
and its inherited attachment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width of the distinct cables incident at a site, counting a loop once. -/
noncomputable def incidentWidth (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ c : Incident N v, N.width c.val

/-- Total width of the external ports attached to a site. -/
noncomputable def portWidth [Fintype P] (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ t : {t : P // N.attach t = v}, bits t.val

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm) (v : p.layout.Site)

/-- A retained wire or a chosen hook remembers both the original cable and its band. -/
theorem oldBandWire_injective :
    Function.Injective (fun s : Incident p.layout v × Band D =>
      oldBandWire e p bin perm positive first q v s.1 s.2) := by
  let G := (output e p bin perm positive first q).layout
  let recover : G.Edge → Option (p.layout.Edge × Band D) :=
    Sum.elim (Sum.elim (fun z => some z.val) (fun z => some z.val))
      (Sum.elim (fun z => some z.val) (fun _ => none))
  have decodes (c : Incident p.layout v) (b : Band D) :
      recover (oldBandWire e p bin perm positive first q v c b).val = some (c.val,b) := by
    unfold oldBandWire
    split
    · split <;> rfl
    · rfl
  rintro ⟨c,b⟩ ⟨c',b'⟩ h
  have hpair := Option.some.inj ((decodes c b).symm.trans
    ((congrArg (fun z : Incident G (.inl v) => recover z.val) h).trans (decodes c' b')))
  have hb : b = b' := congrArg Prod.snd hpair
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) hb

/-- The physical cables at the inherited site contain all incident input bits. -/
theorem output_incidentWidth_le : incidentWidth p.layout v ≤
    incidentWidth (output e p bin perm positive first q).layout (.inl v) := by
  let bandWidth (s : Incident p.layout v × Band D) :=
    (layout p.layout bin perm m).width (s.1.val,s.2)
  have sumWidth : (∑ s, bandWidth s) = incidentWidth p.layout v := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => p.layout.sum_bands_width (label p.layout bin perm m) c.val
  rw [← sumWidth]
  exact Finset.sum_le_sum_of_injOn _ (oldBandWire_injective e p bin perm positive first q v).injOn
    (Finset.subset_univ _) (fun s _ => (oldBandWire_width e p bin perm positive first q v s.1 s.2).symm.le)
    (fun _ _ _ => Nat.zero_le _)

/-- The output has precisely the original external port width at each inherited site. -/
theorem output_portWidth [Fintype P] :
    portWidth (output e p bin perm positive first q).layout (.inl v) = portWidth p.layout v := by
  let G := (output e p bin perm positive first q).layout
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  exact Fintype.sum_equiv ports _ _ fun _ => rfl

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedAddresses
section
/-! # Stable order of the incidence words staged at a retained site

Regard each site as a virtual cell with zero staging. Its one shared word
for every loop comes first. All nonloop endpoints and attached ports follow
in the existing public endpoint order. The word starts are therefore
exactly the canonical outputs of the cell address pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The total length of the virtual site's canonical incoming array. -/
noncomputable def incoming := guessedSize N id v + suppliedSize N id v

/-- An exterior port word attached to the specified fine site. -/
abbrev Attached := {u : P // N.attach u = v}

/-- Start of a cable in the virtual site's incoming array, counting each self-loop once. -/
noncomputable def wireStart (z : Incident N v) : ℕ := wireBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ z

/-- Start of an attached exterior port in the same virtual array. -/
noncomputable def portStart (u : Attached N v) : ℕ := portBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ u

/-- Each physical input lane of a fine site's own tensor table. -/
abbrev InputLane := (Σ z : Incident N v, Fin (N.width z.val)) ⊕ (Σ u : Attached N v, Fin (bits u.val))

private abbrev GroupLane := (Σ z : N.InsideEdge id v, Fin (N.width z.val)) ⊕
  (Σ u : Supplied N id v, Fin (suppliedWidth N id v u))

private noncomputable def group : InputLane N v ≃ GroupLane N v where
  toFun
    | .inr ⟨u,k⟩ => .inr ⟨.inr u,k⟩
    | .inl ⟨z,k⟩ =>
      if h : N.src z.val = N.dst z.val then
        .inl ⟨⟨z.val,by rcases z.property with h'|h' <;> simp_all⟩,k⟩
      else .inr ⟨.inl ⟨⟨z.val,h⟩,z.property⟩,k⟩
  invFun
    | .inl ⟨z,k⟩ => .inl ⟨⟨z.val,.inl z.property.1⟩,k⟩
    | .inr ⟨.inl u,k⟩ => .inl ⟨⟨u.val.val,u.property⟩,k⟩
    | .inr ⟨.inr u,k⟩ => .inr ⟨u,k⟩
  left_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      by_cases h : N.src z.val = N.dst z.val <;> simp only [h,dite_true,dite_false]
    · rfl
  right_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      have h : N.src z.val = N.dst z.val := z.property.1.trans z.property.2.symm
      simp only [h,dite_true]
    · rcases u with u | u
      · dsimp only
        have h : N.src u.val.val ≠ N.dst u.val.val := u.val.property
        simp only [h,dite_false]
      · rfl

/-- Address bijection in the canonical physical order, including zero-width rows. -/
noncomputable def sourceOrder : InputLane N v ≃ Fin (incoming N v) :=
  (group N v).trans ((Equiv.sumCongr
    (CellSlabs.ordinal (guessedRow N id v edgeID) (fun z => N.width z.val))
    (CellSlabs.ordinal (suppliedRow N id v edgeID portID) (suppliedWidth N id v))).trans finSumFinEquiv)

omit [Fintype P] in
private theorem external_zero : externalBase N id v (fun _ => 0) = guessedSize N id v := by
  simp [externalBase,siteSize]

/-- The cable address computed by the virtual-cell view is the stable ordered lane. -/
theorem wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    (sourceOrder N edgeID portID v (.inl ⟨z,k⟩)).val = wireStart N edgeID portID v z+k.val := by
  by_cases h : N.src z.val = N.dst z.val
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply]
    rfl
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
    rfl

/-- An attached port's ordinal follows the same external base used by the public lookup. -/
theorem portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)).val = portStart N edgeID portID v u+k.val := by
  simp [sourceOrder,group,portStart,portBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
  rfl

/-- End of every cable row, also when no lane is present to witness its fit. -/
theorem wireEnd_le (z : Incident N v) : wireStart N edgeID portID v z+N.width z.val ≤ incoming N v := by
  unfold wireStart wireBase
  split
  · exact (CellSlabs.end_le_capacity _ _ _).trans (Nat.le_add_right _ _)
  · rw [external_zero,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- End of every attached port row, including zero-width ports. -/
theorem portEnd_le (u : Attached N v) : portStart N edgeID portID v u+bits u.val ≤ incoming N v := by
  rw [portStart,portBase,external_zero,Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedRelabel
section
/-! # Incidence addresses in an injectively named singleton cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open private endRow from OAI.Fused.B0061x1
open scoped Classical

variable {D s m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (v : N.Site)

private def loops : N.InsideEdge siteID (siteID v) ≃ N.InsideEdge id v :=
  Equiv.subtypeEquivRight fun e => by simp

private def boundary : Boundary N siteID (siteID v) ≃ Boundary N id v where
  toFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  invFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N siteID (siteID v) ≃ Supplied N id v :=
  Equiv.sumCongr (boundary N siteID v) (Equiv.subtypeEquivRight fun p => by simp)

private theorem supplied_width (u : Supplied N siteID (siteID v)) :
    suppliedWidth N id v (supplied N siteID v u) = suppliedWidth N siteID (siteID v) u := by
  cases u <;> rfl

private theorem supplied_row (u : Supplied N siteID (siteID v)) :
    suppliedRow N id v edgeID portID (supplied N siteID v u) =
    suppliedRow N siteID (siteID v) edgeID portID u := by
  rcases u with e | p
  · by_cases hs : N.src e.val.val = v <;> simp [supplied,suppliedRow,endRow,boundary,hs]
  · rfl

private theorem sum_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (f : A → ℕ) (g : B → ℕ) (h : ∀ x, f x = g (π x)) :
    ∑ x ∈ @Finset.univ A a, f x = ∑ y ∈ @Finset.univ B b, g y :=
  @Fintype.sum_equiv _ _ ℕ a b _ π f g h

/-- Relabeling a singleton cell by its public site slot preserves its total loop width. -/
theorem guessed_relabel : guessedSize N siteID (siteID v) = guessedSize N id v := by
  unfold guessedSize
  exact sum_equiv (loops N siteID v) (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl)

/-- Relabeling the site preserves the total of all nonloop incident and attached words. -/
theorem supplied_relabel [Fintype P] : suppliedSize N siteID (siteID v) = suppliedSize N id v := by
  unfold suppliedSize
  exact sum_equiv (supplied N siteID v) (suppliedWidth N siteID (siteID v)) (suppliedWidth N id v)
    fun u => (supplied_width N siteID v u).symm

private theorem start_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (r : A ↪ ℕ) (t : B ↪ ℕ) (f : A → ℕ) (g : B → ℕ)
    (hr : ∀ x, t (π x) = r x) (hw : ∀ x, g (π x) = f x) (x : A) :
    @CellSlabs.start _ a r f x = @CellSlabs.start _ b t g (π x) := by
  apply @Fintype.sum_equiv _ _ ℕ a b _ π
  intro y
  simp only [hr,hw]

/-- Cable bases computed with static site-row names agree with the intrinsic site's address. -/
theorem wire_relabel [Fintype P] (z : Incident N v) :
    wireBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ z =
    wireStart N edgeID portID v z := by
  by_cases h : N.src z.val = N.dst z.val
  · simp only [wireBase,wireStart,h,id_eq,dite_true]
    exact start_equiv (loops N siteID v) (guessedRow N siteID (siteID v) edgeID) (guessedRow N id v edgeID)
      (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) (fun _ => rfl) _
  · simp only [wireBase,wireStart,Function.Embedding.apply_eq_iff_eq,h,id_eq,dite_false,externalBase,
      siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
    congr 1
    apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

/-- Exterior port bases computed using static site rows agree with the intrinsic addresses. -/
theorem port_relabel [Fintype P] (p : Attached N v) :
    portBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ p =
    portStart N edgeID portID v p := by
  simp only [portStart,portBase,externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
  congr 1
  apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingletons
section
/-! # Enumerating the singleton slots in a declaration row

At a fixed grouping coordinate and a fixed orientation of the row, a
candidate supplies independent source and destination labels on the other
coordinates. It is a singleton exactly when the reconstructed labels share
a coordinate. Every accepted pair has a consecutive interval of bit offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks width : ℕ}

/-- Number of source and destination candidates for one orientation of a row. -/
def singlePairTrials (n d : ℕ) : ℕ := d^n * d^n

/-- The counter first splits into independent numeric labels, each then read
in little-endian base `d`. -/
def singleOtherLabels (n d : ℕ) : Fin (singlePairTrials n d) ≃ Label n d × Label n d :=
  finProdFinEquiv.symm.trans (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm)

/-- Source is the quotient by the label count and destination is its remainder. -/
theorem singleOtherLabels_values (t : Fin (singlePairTrials n d)) (j : Fin n) :
    ((singleOtherLabels n d t).1 j).val = t.val / d^n / d^j.val % d ∧
    ((singleOtherLabels n d t).2 j).val = t.val % d^n / d^j.val % d :=
  ⟨rfl, rfl⟩

private def fixedLabel (i : Fin (n+1)) (a : Fin d) :
    Label n d ≃ {x : Label (n+1) d // x i = a} where
  toFun u := ⟨i.insertNth (α := fun _ => Fin d) a u, Fin.insertNth_apply_same (α := fun _ => Fin d) i a u⟩
  invFun x := i.removeNth x.val
  left_inv u := Fin.removeNth_insertNth (α := fun _ => Fin d) i a u
  right_inv x := Subtype.ext ((Fin.insertNth_eq_iff (α := fun _ => Fin d)).mpr ⟨x.property.symm,rfl⟩)

/-- Reconstruct the two whole labels by inserting the specified source and
destination symbols at the grouping coordinate. -/
def singleOrderedPairs (i : Fin (n+1)) (a b : Fin d) : Fin (singlePairTrials n d) ≃
    {x : Label (n+1) d × Label (n+1) d // x.1 i = a ∧ x.2 i = b} :=
  (singleOtherLabels n d).trans (((fixedLabel i a).prodCongr (fixedLabel i b)).trans
    Equiv.subtypeProdEquivProd.symm)

/-- Keep the reconstructed labels if they agree in some coordinate. -/
def singleTrialValid (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) : Prop :=
  ¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠ (singleOrderedPairs i a b t).val.2 j

instance (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    Decidable (singleTrialValid i a b t) :=
  inferInstanceAs (Decidable (¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠
    (singleOrderedPairs i a b t).val.2 j))

/-- At distinct grouping symbols the shared symbol must be found among the
other coordinates. On a diagonal row every candidate passes this test. -/
theorem singleTrialValid_iff (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    singleTrialValid i a b t ↔ a = b ∨
      ∃ j, (singleOtherLabels n d t).1 j = (singleOtherLabels n d t).2 j := by
  change (¬∀ j, i.insertNth (α := fun _ => Fin d) a (singleOtherLabels n d t).1 j ≠
    i.insertNth (α := fun _ => Fin d) b (singleOtherLabels n d t).2 j) ↔ _
  rw [Fin.forall_iff_succAbove i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, not_and_or, not_not,
    not_forall]

/-- The candidates that pass the pair test, each repeated over the available
physical bit offsets in that pair. -/
abbrev SingleScan (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :=
  {t : Fin (singlePairTrials n d) // singleTrialValid i a b t} × Fin (blocks*width)

/-- Exact enumeration of the singleton slots belonging to one orientation
of the row. The bit index is carried unchanged. -/
def singleOrderedEquiv (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    SingleScan blocks width i a b ≃
      {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} where
  toFun u :=
    let p := singleOrderedPairs i a b u.1.val
    ⟨(⟨p.val,u.1.property⟩,u.2),p.property⟩
  invFun z :=
    let p := (⟨z.val.1.val,z.property⟩ : {x : Label (n+1) d × Label (n+1) d //
      x.1 i = a ∧ x.2 i = b})
    (⟨(singleOrderedPairs i a b).symm p, by
      unfold singleTrialValid
      rw [Equiv.apply_symm_apply]
      exact z.val.1.property⟩, z.val.2)
  left_inv u := Prod.ext (Subtype.ext ((singleOrderedPairs i a b).symm_apply_apply u.1.val)) rfl
  right_inv z := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

/-- The executable ordered scan emits the accepted singleton at its given offset. -/
def singleTrial (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) : Option (SingleSlot n d blocks width) :=
  if h : singleTrialValid i a b t then some (singleOrderedEquiv blocks width i a b (⟨t,h⟩,bit)).val
  else none

/-- Reading a candidate yields the specified physical bit exactly when both
whole labels and the unchanged bit offset match. -/
theorem singleTrial_some_iff (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) (z : SingleSlot n d blocks width) :
    singleTrial i a b t bit = some z ↔ (singleOrderedPairs i a b t).val = z.1.val ∧ bit = z.2 := by
  unfold singleTrial
  split
  · rw [Option.some.injEq]
    change (⟨_,_⟩,bit) = z ↔ _
    rw [Prod.ext_iff, Subtype.ext_iff]
  · rename_i h
    constructor
    · intro he
      contradiction
    · rintro ⟨he,_⟩
      exact (h (by unfold singleTrialValid; rw [he]; exact z.1.property)).elim

private theorem singleRow_iff (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b ↔
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∨ (z.1.val.1 i = b ∧ z.1.val.2 i = a) :=
  Sym2.eq_iff

/-- An off-diagonal unordered row receives exactly two disjoint ordered
enumerations. The inverse selects the orientation from the source symbol. -/
def singleStrictRowEquiv (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    SingleScan blocks width i a b ⊕ SingleScan blocks width i b a ≃
      {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b} :=
  (Equiv.sumCongr (singleOrderedEquiv blocks width i a b) (singleOrderedEquiv blocks width i b a)).trans
    { toFun := fun
        | .inl z => ⟨z.val,(singleRow_iff i a b z.val).mpr (.inl z.property)⟩
        | .inr z => ⟨z.val,(singleRow_iff i a b z.val).mpr (.inr z.property)⟩
      invFun := fun z => if h : z.val.1.val.1 i = a then
        .inl ⟨z.val, ((singleRow_iff i a b z.val).mp z.property).resolve_right
          (fun h' => hab (h.symm.trans h'.1))⟩
        else .inr ⟨z.val, ((singleRow_iff i a b z.val).mp z.property).resolve_left
          (fun h' => h h'.1)⟩
      left_inv := by
        rintro (z | z)
        · simp only [dite_eq_left z.property.1]
        · have h : z.val.1.val.1 i ≠ a := fun h => hab (h.symm.trans z.property.1)
          simp only [dite_eq_right h]
      right_inv := by
        intro z
        by_cases h : z.val.1.val.1 i = a
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h] }

/-- On a diagonal row a single ordered scan enumerates each physical singleton
exactly once, with no duplication from swapping two identical symbols. -/
def singleDiagRowEquiv (blocks width : ℕ) (i : Fin (n+1)) (a : Fin d) :
    SingleScan blocks width i a a ≃
      {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = Sym2.mk a a} :=
  (singleOrderedEquiv blocks width i a a).trans (Equiv.subtypeEquivRight fun z => by
    rw [singleRow_iff, or_self])

private theorem singleScan_card_le (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    Fintype.card (SingleScan blocks width i a b) ≤ singlePairTrials n d * (blocks*width) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (singleTrialValid i a b)

/-- For a strict unordered row, two ordered scans suffice, even if every
candidate pair passes. -/
theorem singleStrictRow_card_le (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    Fintype.card {z : SingleSlot n d blocks width //
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b} ≤
        2 * (singlePairTrials n d * (blocks*width)) := by
  rw [← Fintype.card_congr (singleStrictRowEquiv blocks width i a b hab), Fintype.card_sum, two_mul]
  exact Nat.add_le_add (singleScan_card_le blocks width i a b) (singleScan_card_le blocks width i b a)

/-- The diagonal row requires only one ordered scan. -/
theorem singleDiagRow_card_le (blocks width : ℕ) (i : Fin (n+1)) (a : Fin d) :
    Fintype.card {z : SingleSlot n d blocks width //
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a a} ≤ singlePairTrials n d * (blocks*width) := by
  rw [← Fintype.card_congr (singleDiagRowEquiv blocks width i a)]
  exact singleScan_card_le blocks width i a a

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPackets
section
/-! # Enumerating the packets assigned to a single unordered row

Fixing the two symbols at the grouping coordinate leaves one pair of symbols
at each other coordinate, an orientation, and a block. A numeric counter scans
those fields in mixed radix. Its only rejected counters have an equal or
decreasing symbol pair. Thus the scan cost uses just the remaining coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Number of counter positions scanned for one strict symbol row. -/
def packetTrials (n d blocks : ℕ) : ℕ := (d*d)^n * 2 * blocks

variable {n d blocks : ℕ}

/-- The explicit mixed-radix fields. The block is least significant, followed
by the orientation bit and the pairs at the other coordinates in order. -/
def packetDigits (n d blocks : ℕ) : Fin (packetTrials n d blocks) ≃
    ((Fin n → Fin d × Fin d) × Bool) × Fin blocks :=
  let pairs : Fin ((d*d)^n) ≃ (Fin n → Fin d × Fin d) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv.symm)
  finProdFinEquiv.symm.trans
    ((finProdFinEquiv.symm.trans (pairs.prodCongr finTwoEquiv)).prodCongr (Equiv.refl _))

/-- Validity is checked on just the remaining coordinates. -/
def packetTrialValid (t : Fin (packetTrials n d blocks)) : Prop :=
  ∀ j, ((packetDigits n d blocks t).1.1 j).1 < ((packetDigits n d blocks t).1.1 j).2

instance (t : Fin (packetTrials n d blocks)) : Decidable (packetTrialValid t) :=
  inferInstanceAs (Decidable (∀ j, ((packetDigits n d blocks t).1.1 j).1 <
    ((packetDigits n d blocks t).1.1 j).2))

/-- The arithmetic readout for every field of the counter. -/
theorem packetDigits_values (t : Fin (packetTrials n d blocks)) :
    let x := packetDigits n d blocks t
    x.2.val = t.val % blocks ∧
    x.1.2 = decide (t.val / blocks % 2 = 1) ∧
    ∀ j : Fin n, let v := t.val / blocks / 2 / (d*d)^j.val % (d*d)
                 (x.1.1 j).1.val = v / d ∧ (x.1.1 j).2.val = v % d := by
  refine ⟨rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  change ((_ : Fin 2) == 1) = _
  rw [Bool.eq_iff_iff]
  simp [Fin.ext_iff, Fin.modNat, Fin.divNat]

/-- Valid counter positions correspond bijectively to packets whose grouping
coordinate is the designated strict pair. The inverse removes that coordinate
and encodes the remaining digits. -/
def packetRowEquiv (i : Fin (n+1)) (s : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃
      {p : Packet n d blocks // p.1.1 i = s} where
  toFun t :=
    let x := packetDigits n d blocks t.val
    ⟨((i.insertNth (α := fun _ => Symbols d) s (fun j => ⟨x.1.1 j, t.property j⟩), x.1.2), x.2),
      by simp only [Fin.insertNth_apply_same]⟩
  invFun p :=
    let x := (((fun j => (p.val.1.1 (i.succAbove j)).val), p.val.1.2), p.val.2)
    ⟨(packetDigits n d blocks).symm x, by
      intro j
      simp only [Equiv.apply_symm_apply]
      exact (p.val.1.1 (i.succAbove j)).property⟩
  left_inv t := by
    apply Subtype.ext
    apply (packetDigits n d blocks).injective
    simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove]
  right_inv p := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change i.insertNth (α := fun _ => Symbols d) s (i.removeNth p.val.1.1) = p.val.1.1
    exact (Fin.insertNth_eq_iff (α := fun _ => Symbols d)).mpr ⟨p.property.symm, rfl⟩

/-- The executable owned-row scan skips precisely the invalid digits. -/
def packetTrial (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    Option (Packet n d blocks) :=
  if h : packetTrialValid t then some (packetRowEquiv i s ⟨t,h⟩).val else none

/-- An unordered row test on a packet is the same as comparing its increasing
coordinate pair with the row's increasing representative. -/
theorem packet_itemRow_eq_iff {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 ↔ p.1.1 i = s := by
  change Sym2.mk _ _ = Sym2.mk _ _ ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h₁,h₂⟩)
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have h := (p.1.1 i).property
      rw [h₁, h₂] at h
      exact (s.property.not_gt h).elim
  · intro h
    exact Or.inl ⟨congrArg (fun v : Symbols d => v.val.1) h,
      congrArg (fun v : Symbols d => v.val.2) h⟩

/-- The scan returns each physical packet assigned to this row exactly once
and emits no packet from a different row. -/
theorem packetTrial_exactly_once {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    (∃! t, packetTrial i s t = some p) ↔
      itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 := by
  rw [packet_itemRow_eq_iff]
  constructor
  · rintro ⟨t,ht,_⟩
    unfold packetTrial at ht
    split at ht
    · exact (Option.some.inj ht) ▸ (packetRowEquiv i s ⟨t,‹_›⟩).property
    · contradiction
  · intro hp
    let u := (packetRowEquiv (blocks := blocks) i s).symm ⟨p,hp⟩
    have hu : packetRowEquiv i s u = ⟨p,hp⟩ := Equiv.apply_symm_apply ..
    refine ⟨u.val, ?_, ?_⟩
    · simp only [packetTrial, dite_eq_left u.property, hu]
    · intro t ht
      unfold packetTrial at ht
      split at ht
      · rename_i hv
        have he : packetRowEquiv i s ⟨t,hv⟩ = packetRowEquiv i s u :=
          hu ▸ Subtype.ext (Option.some.inj ht)
        exact congrArg Subtype.val ((packetRowEquiv i s).injective he)
      · contradiction

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketRank
section
/-! # Stable packet ordinals in the global bank

The address is independent of which symbol row or team discovers a packet.
Each coordinate contributes its increasing pair in base `d²`; orientation
and block number are the two final fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Global packet index in the row-major cube, orientation and block bank. -/
def packetIndex (p : Packet n d blocks) : ℕ :=
  ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    p.1.2.toNat) * blocks + p.2.val

private theorem rank_tail (t : Fin (packetTrials n d blocks)) :
    (finFunctionFinEquiv (fun j => finProdFinEquiv ((packetDigits n d blocks t).1.1 j))).val =
      t.val / blocks / 2 := by
  let code := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
  have he (j : Fin n) : finProdFinEquiv ((packetDigits n d blocks t).1.1 j) =
      finFunctionFinEquiv.symm code j := Equiv.apply_symm_apply ..
  rw [funext he, Equiv.apply_symm_apply]
  rfl

/-- Arithmetic address computed on a packet trial. -/
def trialPacketIndex (d place blocks lo hi trial : ℕ) : ℕ :=
  (insertDigit (d*d) place (lo*d+hi) (trial / blocks / 2) * 2 +
    trial / blocks % 2) * blocks + trial % blocks

/-- Reading the index on a valid local trial produces the same global index
as directly reading the resulting physical packet. -/
theorem trialPacketIndex_eq (i : Fin (n+1)) (s : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val.val =
      packetIndex (packetRowEquiv i s t).val := by
  let x := packetDigits n d blocks t.val
  let p := (packetRowEquiv i s t).val
  have codes : (fun j => finProdFinEquiv (p.1.1 j).val) =
      i.insertNth (α := fun _ => Fin (d*d)) (finProdFinEquiv s.val)
        (fun j => finProdFinEquiv (x.1.1 j)) := by
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨by simp [p, packetRowEquiv], by ext j; simp [p, packetRowEquiv, Fin.removeNth, x]⟩
  have orientation : x.1.2.toNat = t.val.val / blocks % 2 := by
    rw [(packetDigits_values t.val).2.1]
    have hr := Nat.mod_lt (t.val.val / blocks) (by decide : 0 < 2)
    by_cases h : t.val.val / blocks % 2 = 1
    · simp [h]
    · simp [h]; omega
  change _ = ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    x.1.2.toNat) * blocks + x.2.val
  rw [codes, rank_insertNth, rank_tail, orientation, (packetDigits_values t.val).1]
  simp [trialPacketIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Different packets always have distinct canonical indices, including when
the traversals see the same packet from two incident symbols. -/
theorem packetIndex_injective : Function.Injective (@packetIndex n d blocks) := by
  let encode (p : Packet n d blocks) : Fin ((d*d)^(n+1)*2*blocks) :=
    finProdFinEquiv (finProdFinEquiv (finFunctionFinEquiv
      (fun j => finProdFinEquiv (p.1.1 j).val), finTwoEquiv.symm p.1.2), p.2)
  have val (p : Packet n d blocks) : (encode p).val = packetIndex p := by
    have h (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
    simp only [encode, finProdFinEquiv, Equiv.coe_fn_mk, h, packetIndex]
    ring
  intro p q eqn
  have he : encode p = encode q := Fin.ext ((val p).trans (eqn.trans (val q).symm))
  have parts := finProdFinEquiv.injective he
  have fields := finProdFinEquiv.injective (congrArg Prod.fst parts)
  have hblock : p.2 = q.2 := congrArg (fun x : Fin ((d*d)^(n+1)*2) × Fin blocks => x.2) parts
  have horient : p.1.2 = q.1.2 := finTwoEquiv.symm.injective (congrArg (fun x : Fin ((d*d)^(n+1)) × Fin 2 => x.2) fields)
  refine Prod.ext (Prod.ext (funext fun j => Subtype.ext ?_) horient) hblock
  exact finProdFinEquiv.injective (congrFun (finFunctionFinEquiv.injective (congrArg Prod.fst fields)) j)

/-- Every candidate address, including a rejected one, fits in the padded
global packet bank. Thus a single interval allocation covers the entire scan. -/
theorem trialPacketIndex_lt (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val <
      (d*d)^(n+1)*2*blocks := by
  let low := finProdFinEquiv.symm t
  let upper := finProdFinEquiv.symm low.1
  let full : Fin ((d*d)^(n+1)) := finFunctionFinEquiv (i.insertNth (α := fun _ => Fin (d*d))
    (finProdFinEquiv s.val) (finFunctionFinEquiv.symm upper.1))
  let addr := finProdFinEquiv (finProdFinEquiv (full, upper.2), low.2)
  have hf : full.val = insertDigit (d*d) ((d*d)^i.val) (s.val.1.val*d+s.val.2.val)
      (t.val/blocks/2) := by
    dsimp only [full]
    rw [rank_insertNth, Equiv.apply_symm_apply]
    change insertDigit _ _ (s.val.2.val + d*s.val.1.val) _ = _
    rw [show s.val.2.val + d*s.val.1.val = s.val.1.val*d+s.val.2.val by ring]
    rfl
  have eqn : addr.val = trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val := by
    change t.val%blocks + blocks*(t.val/blocks%2 + 2*full.val) = _
    rw [hf]
    unfold trialPacketIndex
    ring
  exact eqn ▸ addr.isLt

/-- A bounded packet-bank interval supplies the word bound for address
preparation on every local counter, independently of the grouping row. -/
theorem trialPacketBase_lt {w stride base : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (t : Fin (packetTrials n d blocks)) (hs : 0 < stride)
    (allocation : base + (d*d)^(n+1)*2*blocks*stride ≤ 2^w) :
    base + trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val * stride < 2^w :=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (trialPacketIndex_lt i s t) hs) _).trans_le allocation

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketCount
section
/-! # The closed selector length of a symbol row

Fixing the increasing symbol pair removes precisely one cube coordinate.
Every remaining coordinate contributes one of the two-element symbol sets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Number of increasing coordinate pairs of alphabet symbols. -/
theorem card_symbols (d : ℕ) : Fintype.card (Symbols d) = d.choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin]
    using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin d)))

private def fixedPackets (i : Fin (n+1)) (s : Symbols d) :
    (((Fin n → Symbols d) × Bool) × Fin blocks) ≃ {p : Packet n d blocks // p.1.1 i = s} where
  toFun x := ⟨((i.insertNth (α := fun _ => Symbols d) s x.1.1, x.1.2),x.2), by simp⟩
  invFun p := ((i.removeNth p.val.1.1,p.val.1.2),p.val.2)
  left_inv x := by simp only [Fin.removeNth_insertNth]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact Fin.insertNth_eq_iff.mpr ⟨p.property.symm,rfl⟩

/-- The strict row contains exactly one packet for each combination of other
coordinate pairs, orientation and block. -/
theorem card_packets_row (i : Fin (n+1)) (s : Symbols d) :
    Fintype.card {p : Packet n d blocks // p.1.1 i = s} = 2*blocks*(d.choose 2)^n := by
  rw [← Fintype.card_congr (fixedPackets i s)]
  simp [card_symbols, Nat.mul_comm, Nat.mul_assoc]

/-- The exact selector prefix in each off-diagonal row; its length is independent
of the selected packet summands and the grouping coordinate. -/
theorem strict_rowSelectorBits (K h : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    rowSelectorBits n d blocks K h i (Sym2.mk s.val.1 s.val.2) =
      2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  simp_rw [packet_itemRow_eq_iff i s]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_packets_row]
  rfl

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScanBudget
section
/-! # Charging the owned-row scanner to its physical packets and singleton bits

Every counter position costs its address preparation and branch overhead. The
callback is charged only at accepted positions. For packets the padded scan is
within a dimension-dependent factor of the physical row. For singletons the
outer scan has at most the squared label count of candidates and the inner bit
loop costs a constant per actual bit in the oriented row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

open Finset

variable {n d blocks : ℕ}

private theorem pairSquare (k : ℕ) : (k+2)*(k+2) ≤ 4*((k+2).choose 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (k+2+1)*(k+2+1) ≤ 4*((k+2+1).choose 2)
    rw [Nat.choose_succ_succ' (k+2) 1, Nat.choose_one_right]
    nlinarith

/-- At most four padded trials per strict symbol choice are needed in each
free coordinate. The orientation and block fields are already exact. -/
theorem packetTrials_le_four_pow_card (i : Fin (n+1)) (pair : Symbols d) :
    packetTrials n d blocks ≤ 4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} := by
  have hd : 2 ≤ d := by
    have h := pair.property
    have hb := pair.val.2.isLt
    change pair.val.1.val < pair.val.2.val at h
    omega
  have hpair := pairSquare (d-2)
  rw [Nat.sub_add_cancel hd] at hpair
  rw [packetTrials, card_packets_row]
  calc
    _ ≤ (4*d.choose 2)^n * 2 * blocks :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpair _))
    _ = _ := by rw [mul_pow]; ring

/-- Two independent tail labels range over at most the square of the full
product-label count. -/
theorem singlePairTrials_le_labels_sq (n d : ℕ) (hd : 0 < d) :
    singlePairTrials n d ≤ (d^(n+1))^2 := by
  have h : d^n ≤ d^(n+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hd
  simpa only [singlePairTrials, pow_two] using Nat.mul_le_mul h h

/-- Split the variable-cost sum in the native `rowLoop_run` allowance into
one charge per counter and the callback sum over exactly the emitted counters. -/
theorem rowLoop_sum_le (N prep : ℕ) (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (valid : Fin N → Prop) [DecidablePred valid] (he : ∀ t : Fin N, emit t.val = true ↔ valid t) :
    (∑ t ∈ range N, (prep+3 + if emit t then cost t else 1)) ≤
      N*(prep+4) + ∑ t : {t : Fin N // valid t}, cost t.val.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ t : Fin N, (prep+4 + if valid t then cost t.val else 0) := by
      apply sum_le_sum
      intro t _
      by_cases h : valid t
      · simp only [(he t).mpr h, ite_true, h]
        omega
      · have hf : emit t.val = false := Bool.eq_false_iff.mpr ((he t).not.mpr h)
        simp [h,hf]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_subtype_eq_sum_filter]
      simp

/-- The complete packet row loop, including its final guard, pays for the
actual callback at each uniquely represented packet. -/
theorem packet_rowLoop_budget (i : Fin (n+1)) (pair : Symbols d) (prep : ℕ)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (packetTrials n d blocks), emit t.val = true ↔ packetTrialValid t) :
    (∑ t ∈ range (packetTrials n d blocks), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} * (prep+4) +
        (∑ p : {p : Packet n d blocks // p.1.1 i = pair}, cost ((packetRowEquiv i pair).symm p).val.val) + 1 := by
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost packetTrialValid he).trans ?_
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (packetTrials_le_four_pow_card i pair)
  · exact ((packetRowEquiv i pair).symm.sum_comp (fun t => cost t.val.val)).symm.le

/-- The inner bit loops at accepted pairs contribute exactly one copy of the
per-bit allowance for each singleton slot in the oriented physical row. -/
theorem singleScan_bit_sum (blocks width perBit : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (∑ _t : {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}, blocks*width*perBit) =
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * perBit := by
  rw [← Fintype.card_congr (singleOrderedEquiv blocks width i a b), Fintype.card_prod, Fintype.card_fin]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]

/-- For a singleton pair the bit loop uses two initial/final ticks and at
most `callback+2` per bit. Failed pairs incur only the outer scan overhead.
The last tick is the final row guard. -/
theorem single_rowLoop_budget (blocks width prep callback : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (singlePairTrials n d), emit t.val = true ↔ singleTrialValid i a b t)
    (hc : ∀ t : Fin (singlePairTrials n d), singleTrialValid i a b t →
      cost t.val ≤ 2 + blocks*width*(callback+2)) :
    (∑ t ∈ range (singlePairTrials n d), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      (d^(n+1))^2 * (prep+6) +
        Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} *
          (callback+2) + 1 := by
  let T := {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}
  have hT : Fintype.card T ≤ singlePairTrials n d := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (singleTrialValid i a b)
  have charge : (∑ t : T, cost t.val.val) ≤
      singlePairTrials n d * 2 +
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * (callback+2) := by
    calc
      _ ≤ ∑ _t : T, (2 + blocks*width*(callback+2)) := sum_le_sum fun t _ => hc _ t.property
      _ = _ + _ := sum_add_distrib
      _ ≤ _ := Nat.add_le_add (by simpa using Nat.mul_le_mul_right 2 hT)
        (singleScan_bit_sum blocks width (callback+2) i a b).le
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost (singleTrialValid i a b) he).trans ?_
  calc
    _ ≤ singlePairTrials n d * (prep+4) + _ := Nat.add_le_add_left charge _
    _ = singlePairTrials n d * (prep+6) + _ := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _
      (singlePairTrials_le_labels_sq n d (Nat.zero_lt_of_lt a.isLt))) _

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclarationBudget
section
/-! # The physical communication budget for the declared cut

The singleton bits are enumerated once for each ordered label pair and each
padded offset. Packet contributions come from the widths of the edges of the
selected ordinary summand. Identifying the two finite sums with the loads of
Section 8.2 applies (8.1) to the concrete least minimizing coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical BigOperators

/-- Counting the individual retained bit slots that change the coordinate
is exactly the singleton load defined by counting destinations per source. -/
theorem singleSlot_cross_sum (n d blocks width : ℕ) (j : Fin (n+1)) :
    (∑ z : SingleSlot n d blocks width, (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) =
      singletonLoad n d blocks width j := by
  let single (p : Label (n+1) d × Label (n+1) d) := ¬∀ i, p.1 i ≠ p.2 i
  let cost (p : Label (n+1) d × Label (n+1) d) := (blocks*width) * (decide (p.1 j ≠ p.2 j)).toNat
  change (∑ z : {p // single p} × Fin (blocks*width), (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) = _
  rw [Fintype.sum_prod_type]
  change (∑ p : {p // single p}, ∑ _ : Fin (blocks*width), (decide (p.val.1 j ≠ p.val.2 j)).toNat) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ z : {p // single p}, cost z.val) = _
  rw [← Finset.sum_subtype (p := single) (Finset.univ.filter single) (fun _ => by simp) cost,
    Finset.sum_filter, Fintype.sum_prod_type]
  unfold singletonLoad
  apply Finset.sum_congr rfl
  intro u _
  have hc : ((singletons u).filter fun v => u j ≠ v j).card =
      ∑ v ∈ singletons u, if u j ≠ v j then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun v : Label (n+1) d => u j ≠ v j) (singletons u)).symm
  rw [hc, Finset.mul_sum, singletons, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  change (if single (u,v) then cost (u,v) else 0) =
    (if ∃ i, v i = u i then blocks*width*(if u j ≠ v j then 1 else 0) else 0)
  have hs : single (u,v) ↔ ∃ i, v i = u i := by simp [single, eq_comm]
  by_cases ha : single (u,v)
  · rw [ite_eq_left ha, ite_eq_left (hs.mp ha)]
    by_cases he : u j = v j <;> simp [cost, he]
  · rw [ite_eq_right ha, ite_eq_right (mt hs.mpr ha)]

variable {n d blocks K h : ℕ}

/-- The width computed by the physical declaration is the sum of the actual
selected edge load and the retained singleton load. -/
theorem cutWidth_eq_load (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    (cutWidth b s select j : ℝ) =
      edgeLoad (fun p e => (payload (onEdge s) (select p).2 e : ℝ)) j + singletonLoad n d blocks (h*b) j := by
  unfold cutWidth
  rw [Fintype.sum_sum_type]
  simp only [crossCount, singleSlot_cross_sum, edgeLoad, Nat.cast_add, Nat.cast_sum]

/-- Equation (8.1) for the grouping coordinate in the unique passing physical
declaration, including one fixed selector encoding per packet. -/
theorem chosen_coordinate_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ)) :
    (cutWidth b s select (chosen b s select) : ℝ) +
        ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := coordinate_budget n d blocks (h*b) hd hη
    (fun p e => (payload (onEdge s) (select p).2 e : ℝ))
    (fun _ => (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ))
    (fun p => hwidth (select p).2) (fun _ => hsel)
  rw [← cutWidth_eq_load b s select i] at hi
  have hm : cutWidth b s select (chosen b s select) ≤ cutWidth b s select i := firstMinimum_le _ i
  exact (add_le_add_left (Nat.cast_le.mpr hm) _).trans hi

/-- Every field admits arbitrarily large block widths and ordinary antipodal
packet identities whose true selectors satisfy the physical declaration budget
for every positive alphabet size and every block count. -/
theorem exists_identity_with_chosen_budget (F : Type*) [Field F] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h ∧
      ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
        (cutWidth b s select (chosen b s select) : ℝ) +
          ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
        padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hident, hsel, hw⟩ := antipodal_wire_identity F n B η hη
  exact ⟨b, h, K, s, hB, hb, hK, hident,
    fun _ _ hd select => chosen_coordinate_budget b s select hd hη.le hw hsel⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalScheduleBudget
section
/-! # Bound on the lengths actually read from the broadcast

Each pair reserves its selector prefix followed by its crossing words.
For a passing raw broadcast their sum is bounded by equation (8.1).
The bound concerns the decoded fields used for the physical schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- The sum of reserved row lengths agrees exactly with the selected cut
and the single selector word used by each packet. -/
theorem reserved_sum (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ r, (D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r)) =
      cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp hp
  simp only [Finset.sum_add_distrib, sum_pair_lengths, sum_rowSelectorBits]

/-- At the advertised grouping coordinate, the total number of bits reserved
by the passing broadcast obeys the paper's communication bound. -/
theorem broadcast_schedule_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw) :
    ∃ i : Fin (n+1), readCode _ raw.1 = i.val ∧
      ((∑ r, (readCode _ (raw.2 r i) + rowSelectorBits n d blocks K h i r) : ℕ) : ℝ) ≤
        padded n d blocks (h*b)*(2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i,hi,hD⟩ := hp
  refine ⟨i,hi,?_⟩
  rw [reserved_sum _ _ _ (i,fun r j => readCode _ (raw.2 r j)) hD]
  simpa only [Nat.cast_add,Nat.cast_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    chosen_coordinate_budget b s select hd hη hwidth hsel

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupRawExact
section
/-! # Exact raw-wire charge of a symbol group

Every ordered label pair has the same padded width. A wire with both ends in a
group contributes once. This gives the inclusion-exclusion count used by the
public group-weight program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Count the padded ordered wires with at least one endpoint in the group. -/
theorem groupRaw_eq {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s = S * d^n * (2*d^(n+1) - d^n) := by
  let inside := fun u : Label (n+1) d => u i = s
  let A := univ.filter inside
  let B := univ.filter fun u => ¬inside u
  have ha : A.card = d^n := card_fixed_symbol i s
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have hab : d^n + B.card = d^(n+1) := by
    simpa only [← ha, A, B, card_univ, hc] using card_filter_add_card_filter_not (s := univ) inside
  let ends := fun u : Label (n+1) d => ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0
  have hA : (∑ u ∈ A, ends u) = A.card * (d^(n+1)*S) := by
    have h u (hu : u ∈ A) : ends u = d^(n+1)*S := by
      have hi : u i = s := (mem_filter.mp hu).2
      simp [ends,hi,hc]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  have hB : (∑ u ∈ B, ends u) = B.card * (d^n*S) := by
    have h u (hu : u ∈ B) : ends u = d^n*S := by
      have hi : u i ≠ s := (mem_filter.mp hu).2
      simp only [ends,hi,false_or]
      rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_fixed_symbol]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  change ∑ u, ends u = _
  rw [← sum_filter_add_sum_filter_not univ inside ends, hA, hB, ha,
    show 2*d^(n+1)-d^n = d^(n+1)+B.card by omega]
  ring

namespace Physical

variable {n d blocks width : ℕ}

private abbrev Pieces (n d blocks width : ℕ) :=
  (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width

private def pieceRow (i : Fin (n+1)) : Pieces n d blocks width → Sym2 (Fin d)
  | .inl (p, _, _) => itemRow i (.inl p : Item n d blocks width)
  | .inr z => itemRow i (.inr z)

private theorem slot_meets (i : Fin (n+1)) (s : Fin d) (a : Pieces n d blocks width) :
    let z := (splitSlot n d blocks width).symm a
    (z.1.1 i = s ∨ z.1.2 i = s) ↔ s ∈ pieceRow i a := by
  rcases a with ⟨p,v,j⟩ | z
  · change _ ↔ s ∈ Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
    rw [Sym2.mem_iff]
    let corner := Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k))
    change ((if corner i then (p.1.1 i).val.2 else (p.1.1 i).val.1) = s ∨
      (if corner i then (p.1.1 i).val.1 else (p.1.1 i).val.2) = s) ↔ _
    cases corner i <;> simp [eq_comm,or_comm]
  · change (z.1.val.1 i = s ∨ z.1.val.2 i = s) ↔ s ∈ Sym2.mk (z.1.val.1 i) (z.1.val.2 i)
    simp [Sym2.mem_iff,eq_comm]

/-- The charge in the actual packet and singleton inventory equals the incidence
count of the original padded slots. Each incident packet contributes all its
antipodal words and each incident singleton contributes one bit. -/
theorem item_raw_eq_groupRaw (i : Fin (n+1)) (s : Fin d) :
    (∑ p : Packet n d blocks, if s ∈ itemRow i (.inl p : Item n d blocks width)
        then 2^n*width else 0) +
      (∑ z : SingleSlot n d blocks width, if s ∈ itemRow i (.inr z) then 1 else 0) =
    groupRaw (blocks*width) i s := by
  let w := fun z : Slot n d blocks width => if z.1.1 i = s ∨ z.1.2 i = s then 1 else 0
  let f := fun a : Pieces n d blocks width => if s ∈ pieceRow i a then 1 else 0
  have eq : ∑ a, f a = ∑ z, w z :=
    Fintype.sum_equiv (splitSlot n d blocks width).symm f w fun a => by
      simp only [f,w,slot_meets]
  have hf : ∑ a, f a = _ := Fintype.sum_sum_type f
  rw [hf, Fintype.sum_prod_type (fun a : Packet n d blocks × (Vertex n × Fin width) => f (.inl a))] at eq
  have hw (uv : Label (n+1) d × Label (n+1) d) :
      (∑ j : Fin (blocks*width), w (uv,j)) = if uv.1 i = s ∨ uv.2 i = s then blocks*width else 0 := by
    by_cases h : uv.1 i = s ∨ uv.2 i = s <;> simp [w,h]
  have hp (p : Packet n d blocks) :
      (∑ v : Vertex n × Fin width, f (.inl (p,v))) =
        if s ∈ itemRow i (.inl p : Item n d blocks width) then 2^n*width else 0 := by
    by_cases h : s ∈ itemRow i (.inl p : Item n d blocks width) <;>
      simp [f,pieceRow,h,Vertex]
  rw [Fintype.sum_prod_type w] at eq
  simp_rw [hp,hw] at eq
  rw [Fintype.sum_prod_type (fun uv : Label (n+1) d × Label (n+1) d =>
    if uv.1 i = s ∨ uv.2 i = s then blocks*width else 0)] at eq
  exact eq

end Physical

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexModel
section
/-! # Numbering exactly the packet vertices incident at one group

For one packet and one of its two grouping symbols, the selected cube bit
is fixed. Insert this bit into the little-endian rank of the remaining
coordinates. Division and remainder recover the local rank and all physical
vertex numbers in that group occur exactly once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Little-endian index of the binary cube vertex. -/
def number {a : ℕ} : Vertex a ≃ Fin (2^a) := finFunctionFinEquiv

/-- Bit read from a product-alphabet label's little-endian word. -/
theorem digit_number {a b : ℕ} (u : Label a b) (i : Fin a) :
    (finFunctionFinEquiv u).val / b^i.val % b = (u i).val :=
  congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) i)

/-- Insert one digit at the binary place `scale`, preserving the other digits. -/
def insertBit (scale bit k : ℕ) := scale*(2*(k/scale)+bit) + k%scale

/-- Delete the binary digit at the given place. -/
def removeBit (scale k : ℕ) := scale*(k/scale/2) + k%scale

/-- The upper or lower alphabet symbol at the chosen grouping coordinate. -/
def groupSymbol (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) : Fin d :=
  if high then (p.1.1 i).val.2 else (p.1.1 i).val.1

/-- Reversing a packet flips just the first coordinate's grouping bit. -/
def ownerBit (i : Fin (n+1)) (orientation high : Bool) : Bool :=
  if i = 0 then xor high orientation else high

private theorem vertex_iff (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    vertexLabel p v i = groupSymbol p i high ↔ finTwoEquiv (v i) = ownerBit i p.1.2 high := by
  have h := (p.1.1 i).property.ne
  by_cases hi : i = 0
  · subst i
    cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v 0) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hor, hv, h, h.symm]
  · cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v i) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hi, hv, h, h.symm]

private theorem bool_injective : Function.Injective Bool.toNat := by decide

private theorem bit_toNat (v : Fin 2) : (finTwoEquiv v).toNat = v.val := by fin_cases v <;> rfl

private theorem mixed_lt {scale high low top : ℕ} (hl : low < scale) (hh : high < top) :
    scale*high + low < scale*top := by
  calc
    _ < scale*high+scale := Nat.add_lt_add_left hl _
    _ = scale*(high+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private theorem high_count (i : Fin (n+1)) : 2^i.val * 2^(n-i.val) = 2^n := by
  rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]

/-- Inserting one bit preserves the full-vertex index bound. -/
theorem insert_lt (i : Fin (n+1)) (bit : Bool) (k : Fin (2^n)) :
    insertBit (2^i.val) bit.toNat k.val < 2^(n+1) := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hk : k.val / 2^i.val < 2^(n-i.val) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    simpa only [mul_comm (2^(n-i.val)), high_count i] using k.isLt)
  have hh : 2*(k.val/2^i.val)+bit.toNat < 2*(2^(n-i.val)) := by have := bit.toNat_le; omega
  calc
    _ < 2^i.val * (2 * (2^(n-i.val))) := mixed_lt (Nat.mod_lt _ hs) hh
    _ = _ := by rw [mul_left_comm, high_count, pow_succ']

private theorem remove_lt (i : Fin (n+1)) (v : Fin (2^(n+1))) : removeBit (2^i.val) v.val < 2^n := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hh : v.val / 2^i.val < 2*(2^(n-i.val)) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    rw [mul_assoc, mul_comm (2^(n-i.val)), high_count, ← pow_succ']; exact v.isLt)
  exact (mixed_lt (Nat.mod_lt v.val hs) (show v.val / 2^i.val / 2 < 2^(n-i.val) by omega)).trans_eq
    (high_count i)

private theorem insert_digit {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    insertBit s b.toNat k / s % 2 = b.toNat := by
  simp only [insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := b.toNat_le; omega)

private theorem remove_insert {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    removeBit s (insertBit s b.toNat k) = k := by
  simp only [removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero,
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (show b.toNat < 2 by have := b.toNat_le; omega),
    Nat.mul_add_mod, Nat.mod_mod, Nat.div_add_mod]

private theorem insert_remove {s v : ℕ} (hs : 0 < s) {b : ℕ} (h : v/s % 2 = b) :
    insertBit s b (removeBit s v) = v := by
  simp only [← h, removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs),
    add_zero, Nat.div_add_mod, Nat.mul_add_mod, Nat.mod_mod]

/-- The native integer loop index enumerates precisely the vertices of the
packet incident at one specified symbol of the grouping coordinate. -/
def owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) :
    Fin (2^n) ≃ {v : Vertex (n+1) // vertexLabel p v i = groupSymbol p i high} where
  toFun k :=
    let b := ownerBit i p.1.2 high
    let x : Fin (2^(n+1)) := ⟨insertBit (2^i.val) b.toNat k.val, insert_lt i b k⟩
    ⟨number.symm x, (vertex_iff p _ i high).mpr (by
      apply bool_injective
      rw [bit_toNat (number.symm x i), ← digit_number (b := 2) (number.symm x) i, show finFunctionFinEquiv (number.symm x) = x from number.apply_symm_apply x]
      exact insert_digit (pow_pos (by decide) _) _ _)⟩
  invFun v := ⟨removeBit (2^i.val) (number v.val).val, remove_lt i _⟩
  left_inv k := Fin.ext (by
    dsimp only
    rw [number.apply_symm_apply]
    exact remove_insert (pow_pos (by decide) _) _ _)
  right_inv v := by
    apply Subtype.ext
    apply number.injective
    simp only [number.apply_symm_apply]
    apply Fin.ext
    apply insert_remove (pow_pos (by decide) _)
    rw [show number v.val = finFunctionFinEquiv v.val from rfl, digit_number (b := 2) v.val i, ← bit_toNat (v.val i),
      (vertex_iff ..).mp v.property]

/-- The inserted index is the actual table ordinal of the owned vertex. -/
theorem number_owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (k : Fin (2^n)) :
    (number ((owned p i high k).val)).val = insertBit (2^i.val) (ownerBit i p.1.2 high).toNat k.val :=
  congrArg Fin.val (number.apply_symm_apply _)

end Cube.Physical.VertexIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPadding
section
/-! # Embedding a profile's actual crossing cables into the padded packet layout

For a fixed pack at the end of an epoch path the local grid absorbs all
within-cell edges. The remaining oriented cables are taken in their public
order. The balancing inequality supplies enough slots in every pair of product
labels, and their occupied intervals recover exactly the public bit assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing
open scoped Classical

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Source cell of a surviving, oriented crossing cable. -/
abbrev crossSrc (e : N.CrossingEdge cell) : Cell := cell (N.src e.val)

/-- Destination cell of a surviving, oriented crossing cable. -/
abbrev crossDst (e : N.CrossingEdge cell) : Cell := cell (N.dst e.val)

/-- Public bit width of the surviving cable. -/
abbrev crossWidth (e : N.CrossingEdge cell) : ℕ := N.width e.val

/-- Number the crossing cables without changing any within-cable bit ordinal. -/
def numberedBits (ord : N.CrossingEdge cell ≃ Fin m) :
    LiveBit N cell ≃ ((i : Fin m) × Fin (crossWidth N cell (ord.symm i))) :=
  Equiv.sigmaCongr ord fun e => finCongr (by rw [ord.symm_apply_apply])

/-- Embed each actual crossing bit in its interval. The interval's bin is the
ordered pair of the two cells' public product labels. -/
def packedSlotEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*bc) :
    LiveBit N cell ↪ Slot n d blocks bc :=
  (numberedBits N cell ord).toEmbedding.trans (slotEmbedding _ _ blocks bc cap)

/-- The endpoint labels and exact interval offset of every real bit on the
chosen profile path. Distinct bits remain distinct even if their labels agree. -/
theorem packedSlot_address (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    s.1 = (label (crossSrc N cell e),label (crossDst N cell e)) ∧
      s.2.val = intervalStart u (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let y := numberedBits N cell ord ⟨e,j⟩
  have he := slotEmbedding_address u (crossWidth N cell ∘ ord.symm) blocks bc cap y.1 y.2
  have hf : u y.1 = (label (crossSrc N cell e),label (crossDst N cell e)) := by
    change (label (crossSrc N cell (ord.symm (ord e))),label (crossDst N cell (ord.symm (ord e)))) = _
    rw [ord.symm_apply_apply]
  exact ⟨he.1.trans hf, he.2⟩

/-- The unused physical slots of each label pair are precisely the tail
beginning at its total live width. -/
theorem mem_range_packedSlot_iff (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (u : Label (n+1) d × Label (n+1) d) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (packedSlotEmbedding N cell ord label blocks bc cap) ↔
      j.val < load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) u := by
  let E := numberedBits N cell ord
  let s := slotEmbedding _ _ blocks bc cap
  have h : Set.range (s ∘ E) = Set.range s := E.surjective.range_comp s
  change (u,j) ∈ Set.range (s ∘ E) ↔ _
  rw [h]
  exact mem_range_slotEmbedding_iff ..

variable [Fintype Cell] [DecidableEq Cell]

/-- The capacity follows from the actual bit-load inequalities at the chosen
cells, and uses the same block-rounded width as the paper. -/
noncomputable def balancedPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ} (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
      u v) label ≤ 4*W/(Z : ℝ)^2) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc Z) bc :=
  packedSlotEmbedding N cell ord label _ _ (load_le_blocks ord (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) label (fun e => e.property) hW hb hZ balanced)

omit [Fintype Cell] [DecidableEq Cell] in
/-- A physical packet assignment reconstructs a single bit on each crossing
wire. Conversely, each crossing assignment has exactly one padded completion
satisfying the pins. -/
theorem existsUnique_padded {blocks bc : ℕ} (e : LiveBit N cell ↪ Slot n d blocks bc)
    (w : N.CrossingAssignment cell) :
    ∃! a : Slot n d blocks bc → Bool, (∀ s ∉ Set.range e, a s = false) ∧ ∀ b, a (e b) = w b.1 b.2 := by
  let v (b : LiveBit N cell) := w b.1 b.2
  refine ⟨zeroExtend e v, ⟨fun s hs => zeroExtend_unused e v hs, fun b => zeroExtend_image e v b⟩, ?_⟩
  intro a ha
  have h : a ∘ e = v := funext ha.2
  simpa only [← h] using (zeroExtend_of_pinned e a ha.1).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
