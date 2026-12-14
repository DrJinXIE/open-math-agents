-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0330x0
import OAI.Computability.BorderVNP.PackedCellAddressCost
import OAI.Fused.B0285x1
import OAI.Fused.B0211

-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressStarts
section
/-! # Public prefix words are the compact absolute bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddresses CellAddressCircuit ParseBatchSort Function
open private row_key_width from OAI.Fused.B0330x0
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) (c : Fin C)

omit [Fintype P] in
private theorem guessOrd (e : N.InsideEdge cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inl e)))).val = (edgeID e.val).val := rfl

omit [Fintype P] in
private theorem siteOrd (v : {v : N.Site // cell v = c}) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inr v)))).val =
      (m+C)+(siteID v.val).val := rfl

omit [Fintype P] in
private theorem suppliedOrd (u : Supplied N cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inr u))).val =
      ((m+C)+(s+C)) + suppliedRow N cell c edgeID portID u := by cases u <;> rfl

/-- Canonical address of a private wire, site staging slab, or supplied word. -/
noncomputable def absolute : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (CellSlabs.start (guessedRow N cell c edgeID) (fun e => N.width e.val))
    (siteBase N cell c siteID aux))
    (fun u => externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u)

private theorem prefix_eq (r : Row s m n C) :
    (∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
      then localWidth N cell aux c u else 0) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fin.lt_def,guessOrd,siteOrd,suppliedOrd,localWidth,Sum.elim_inl,Sum.elim_inr]

private theorem prior (r : Row s m n C) {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) :=
  (physical_prefix N cell aux siteID edgeID portID F c h fit r hr).trans (prefix_eq N cell aux siteID edgeID portID c r)

omit [Fintype P] in
private theorem supplyBound (u : Supplied N cell c) : suppliedRow N cell c edgeID portID u < (m+m)+n := by
  unfold suppliedRow
  exact Fin.isLt _

variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit in
/-- Every live physical wire, site and port receives its exact absolute bank start. -/
theorem frame_absolute (u : Local N cell c) :
    value (fun j => (frame F).eval x (localRow N cell siteID edgeID portID c u,j)) =
      absolute N cell aux siteID edgeID portID c u := by
  rw [prior N cell aux siteID edgeID portID F c _ h fit (row_key_width N cell aux siteID edgeID portID F c h u).1]
  rcases u with (e|v)|p
  · rw [guessOrd]
    have noSite (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    simp only [noSite,noSup,ite_false,Finset.sum_const_zero,add_zero]
    rfl
  · rw [siteOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < (m+C)+(siteID v.val).val := by have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (m+C)+(siteID v.val).val := by
      have := (siteID v.val).isLt; omega
    simp only [old,ite_true,noSup,ite_false,Finset.sum_const_zero,add_zero,Nat.add_lt_add_iff_left]
    change _ = guessedSize N cell c + _
    congr 1
    · exact congrArg (fun t => Finset.sum t _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    · unfold CellSlabs.start
      apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro t _
      rfl
  · rw [suppliedOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (siteID v.val).isLt; omega
    simp only [old,vs,ite_true,Nat.add_lt_add_iff_left,absolute,Sum.elim_inr,externalBase,CellSlabs.start,siteSize,guessedSize]
    congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- Marker rows after the internal wires, after the private staging words, and after the supplied ports. -/
def marker : Fin 3 → Fin C → Row s m n C
  | 0, c => .inl (.inl (.inr c))
  | 1, c => .inl (.inr (.inr c))
  | 2, c => .inr (.inr c)

include h fit in
/-- The three returned region ends count actual live bits with no unused padding in the cell. -/
theorem frame_marker (j : Fin 3) :
    value (fun b => (frame F).eval x (marker j c,b)) =
      guessedSize N cell c + (if j = 0 then 0 else siteSize N cell c aux) +
        (if j = 2 then suppliedSize N cell c else 0) := by
  have hm : (data F x).address (fun v => (F.cells v).val) (marker (s := s) (m := m) (n := n) j c) = (F.cells c).val := by
    fin_cases j <;> rfl
  rw [prior N cell aux siteID edgeID portID F c _ h fit hm]
  fin_cases j
  · change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < m+c.val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < m+c.val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < m+c.val := by have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < m+c.val := by have := c.isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val := by have := c.isLt; omega
    simp [old,vs,us,guessedSize]
    congr 6; exact Subsingleton.elim _ _
  · let lim := (m+C)+(s+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by dsimp [lim]; have := c.isLt; omega
    simp [old,vs,us,guessedSize,siteSize]
    congr 6 <;> exact Subsingleton.elim _ _
  · let lim := ((m+C)+(s+C))+(((m+m)+n)+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by
      dsimp [lim]; have := supplyBound N cell edgeID portID c u; omega
    simp [old,vs,us,guessedSize,siteSize,suppliedSize]
    congr 6 <;> exact Subsingleton.elim _ _

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressViews
section
/-! # Compiled site, port and wire views of the cell assignment bank

A private wire has a single start shared by both endpoints. A crossing wire
has one supplied start at each endpoint. The circuit chooses between these
cases from the resolved site cells, and exports the start in physical wire order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Fused.B0289

/-- Wire and port starts, then staging slab starts and the three per-cell region ends. -/
abbrev View (s m n C : ℕ) := End m n ⊕ (Fin s ⊕ (Fin 3 × Fin C))

private abbrev Join (s m n C k w : ℕ) := (Row s m n C × Fin w) ⊕ (End m n × Fin k)

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private noncomputable def joined : Frame σ (Join s m n C k w) :=
  parallelFrame (CellAddressCircuit.frame F) (labels F)

private def equalCells (e : Fin m) : Expr (Join s m n C k w) :=
  eqWord (fun j => .input (.inr (.inl (.inl e),j))) (fun j => .input (.inr (.inl (.inr e),j)))

private def read (r : Row s m n C) (b : Fin w) : Expr (Join s m n C k w) := .input (.inl (r,b))

private def endpoint (e : Fin m) (side : Fin m ⊕ Fin m) (b : Fin w) : Expr (Join s m n C k w) :=
  mux (equalCells e) (read (.inl (.inl (.inl e))) b) (read (.inr (.inl (.inl side))) b)

private def select : View s m n C × Fin w → Expr (Join s m n C k w)
  | (.inl (.inl (.inl e)),b) => endpoint e (.inl e) b
  | (.inl (.inl (.inr e)),b) => endpoint e (.inr e) b
  | (.inl (.inr p),b) => read (.inr (.inl (.inr p))) b
  | (.inr (.inl v),b) => read (.inl (.inr (.inl v))) b
  | (.inr (.inr (region,c)),b) => read (marker region c) b

/-- The public output frame used to relocate the site-local sparse row records. -/
noncomputable def frame : Frame σ (View s m n C × Fin w) := (joined F).step select

/-- Actual scan row selected by the resolved endpoint labels. -/
def row (a : Data s m n) : View s m n C → Row s m n C
  | .inl (.inl (.inl e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inl e)))
  | .inl (.inl (.inr e)) =>
    if a.loc (.inl (.inl e)) = a.loc (.inl (.inr e)) then .inl (.inl (.inl e)) else .inr (.inl (.inl (.inr e)))
  | .inl (.inr p) => .inr (.inl (.inr p))
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr (region,c)) => marker region c

/-- Every view returns the corresponding physical prefix, sharing internal addresses at both ends. -/
theorem frame_eval (x : σ → Bool) (v : View s m n C) (b : Fin w) :
    (frame F).eval x (v,b) = (CellAddressCircuit.frame F).eval x (row (data F x) v,b) := by
  have he (e : Fin m) :
      (equalCells e).eval ((joined F).eval x) = true ↔
        (data F x).loc (.inl (.inl e)) = (data F x).loc (.inl (.inr e)) := by
    rw [equalCells,eqWord_eval]
    simp only [wordValue,StatementCircuit.Expr.eval,joined,parallelFrame_eval_inr,data]
  rcases v with ((e|e)|p)|(v|⟨r,c⟩)
  all_goals try (simp [frame,select,read,joined,row,StatementCircuit.Expr.eval]; done)
  all_goals
    simp only [frame,Frame.step_eval,select,endpoint,mux_eval,he,row]
    split <;> simp [*,read,joined,StatementCircuit.Expr.eval]

/-- Both joint frames, and one local word comparator and multiplexer per returned bit. -/
theorem frame_size :
    (frame F).size ≤ gateBound s m n C d k w + labelBound s m n d k +
      Fintype.card (View s m n C)*w*(60*k+16) := by
  have he (e : Fin m) : (equalCells (s := s) (n := n) (C := C) (k := k) (w := w) e).size ≤ 30*k+3 :=
    eqWord_size _ _ (fun _ => le_rfl) (fun _ => le_rfl)
  have bound (ij : View s m n C × Fin w) : (select (k := k) ij).size ≤ 60*k+16 := by
    rcases ij with ⟨((e|e)|p)|(v|⟨r,c⟩),b⟩
    all_goals simp only [select,endpoint,mux,read,StatementCircuit.Expr.size]
    all_goals first | omega | exact (by have := he e; omega)
  have h := Frame.step_size_le (joined F) select _ bound
  simp only [joined,parallelFrame_size,Fintype.card_prod,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add (CellAddressCircuit.frame_size F) (labels_size F)) _)

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressOutputs
section
/-! # Checked canonical outputs of the sparse cell allocation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressPhysical ParseBatchSort CellAddressCircuit
open private srcKey dstKey sourceRow destRow from OAI.Fused.B0330x0
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The site-view column gives the beginning of the private staging slab in its current cell. -/
theorem site_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inl (siteID v)),j)) =
      siteBase N cell (cell v) siteID aux ⟨v,rfl⟩ := by
  simp only [frame_eval,row]
  exact frame_absolute N cell aux siteID edgeID portID F (cell v) h fit (.inl (.inr ⟨v,rfl⟩))

/-- The port-view column gives the absolute position of its attached supplied word. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      portBase N cell (cell (N.attach p)) edgeID portID aux ⟨N.attach p,rfl⟩ ⟨p,rfl⟩ := by
  simp only [frame_eval,row]
  apply (frame_absolute N cell aux siteID edgeID portID F (cell (N.attach p)) h fit (.inr (.inr ⟨p,rfl⟩))).trans
  simp only [absolute,Sum.elim_inr,portBase,CellSlabs.start]
  congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The source sees the unique private cable word or its own crossing endpoint. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
      wireBase N cell (cell (N.src e)) edgeID portID aux ⟨N.src e,rfl⟩ ⟨e,.inl rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,rfl,hs.symm⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.src e)) := ⟨⟨e,hs⟩,.inl rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [sourceRow N cell siteID edgeID portID _ u rfl] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The destination sees precisely the same compact private word in the internal case. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
      wireBase N cell (cell (N.dst e)) edgeID portID aux ⟨N.dst e,rfl⟩ ⟨e,.inr rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,hs,rfl⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.dst e)) := ⟨⟨e,hs⟩,.inr rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [destRow N cell siteID edgeID portID _ u hs] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- A returned marker is the exact compact end of its region. -/
theorem marker_value (c : Fin C) (i : Fin 3) :
    value (fun j => (frame F).eval x (.inr (.inr (i,c)),j)) =
      guessedSize N cell c + (if i = 0 then 0 else siteSize N cell c aux) +
        (if i = 2 then suppliedSize N cell c else 0) := by
  simp only [frame_eval,row]
  exact frame_marker N cell aux siteID edgeID portID F c h fit i

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressScatter
section
/-! # Supplied input buffer addresses of crossing and argument bits

The local macro prepends its guessed words to the supplied input buffer.
Subtracting the private end from a compiled absolute address gives the live
slot in the external buffer, including at width-one and zero-width boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Every bit of the supplied buffer belongs to exactly one crossing incidence or argument port. -/
theorem supplied_unique (i : Fin (suppliedSize N cell c)) :
    ∃! q : Σ u : Supplied N cell c, Fin (suppliedWidth N cell c u),
      suppliedOrdinal N cell c edgeID portID q.1 q.2 = i := by
  let f := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
  exact ⟨f.symm i, f.apply_symm_apply i, fun q h => f.injective (h.trans (f.apply_symm_apply i).symm)⟩

end Packing.CellAddresses

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

/-- Compiled external input address after stripping the private prefix of its cell. -/
noncomputable def suppliedSlot (x : σ → Bool) (c : Fin C) (view : View s m n C) (lane : ℕ) : ℕ :=
  value (fun j => (frame F).eval x (view,j)) + lane -
    value (fun j => (frame F).eval x (.inr (.inr (1,c)),j))

include h fit

/-- Scattering a crossing word to its source cell fills exactly that incidence's external bits. -/
theorem source_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    suppliedSlot F x c (.inl (.inl (.inl (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,source_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- The destination has its own supplied slot, even when a source and a destination number coincide across cells. -/
theorem dest_slot (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    suppliedSlot F x c (.inl (.inl (.inr (edgeID e.val)))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,dest_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [wireBase,e.property,dite_false,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

/-- Every bit delivered to an external port lands at its exact typed position in the supplied buffer. -/
theorem port_slot (p : P) (i : Fin (bits p)) :
    let c := cell (N.attach p)
    suppliedSlot F x c (.inl (.inr (portID p))) i.val =
      (suppliedOrdinal N cell c edgeID portID (.inr ⟨p,rfl⟩) i).val := by
  intro c
  rw [suppliedSlot,port_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp only [portBase,externalBase,show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide,ite_false,add_zero,c]
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]
  rfl

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedAddress
section
/-! # Executable site-local incidence address columns

Run the cell address circuit with the public site row as its own cell and with
zero staging widths. This reuses the actual endpoint pointers and width
registers and assigns only two additional constant gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open CellAddressCircuit CellAddressPhysical CellAddressViews
open private zero_value from OAI.Fused.B0330x0
open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private noncomputable def literals : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial id).step fun b : Bool => .const b).withInput

/-- Reuse the true physical width and pointer fields, setting each virtual cell to its public site. -/
noncomputable def fields : Fields s m n s d d w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.sites
  owner r j := .inr ((numberWords d).symm (F.sites r) j)
  ptr e j := .inl (F.ptr e j)
  edgeWidth e j := .inl (F.edgeWidth e j)
  auxWidth _ _ := .inr false
  portWidth p j := .inl (F.portWidth p j)

/-- Fixed circuit returning both wire ends, all ports and incoming totals in site-local coordinates. -/
noncomputable def frame : Frame σ (View s m n s × Fin w) :=
  (CellAddressViews.frame (fields F)).subst literals

/-- Two shared constant wires suffice in addition to the one-site-per-cell address pass. -/
theorem frame_size : (frame F).size ≤ 2 + gateBound s m n s d d w + labelBound s m n d d +
    Fintype.card (View s m n s)*w*(60*d+16) := by
  have hl := Frame.step_size_le (Frame.initial (id : σ → σ)) (fun b : Bool => .const b) 1 (fun _ => le_rfl)
  simp only [Frame.initial_size,Fintype.card_bool,zero_add,mul_one] at hl
  have hs := CellAddressViews.frame_size (fields F)
  simp only [frame,Frame.subst_size,literals,Frame.withInput_size]
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ v, incoming N v < 2^w)

private theorem eval_literals (x : σ → Bool) (i : σ ⊕ Bool) :
    literals.eval x i = i.elim x id := by
  rcases i with a | b <;> simp [literals,StatementCircuit.Expr.eval]

include h in
omit [Fintype P] in
private theorem represents :
    Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro v; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

include fit in
private theorem capacity (c : Fin s) :
    guessedSize N siteID c + siteSize N siteID c (fun _ => 0) + suppliedSize N siteID c < 2^w := by
  simp only [siteSize,Finset.sum_const_zero,Nat.add_zero]
  by_cases hc : c ∈ Set.range siteID
  · rcases hc with ⟨v,rfl⟩
    rw [guessed_relabel,supplied_relabel]
    exact fit v
  · have hsite (v : N.Site) : siteID v ≠ c := fun h => hc ⟨v,h⟩
    let : IsEmpty (N.InsideEdge siteID c) := ⟨fun e => hsite _ e.property.1⟩
    let : IsEmpty (Supplied N siteID c) := ⟨fun u => by
      rcases u with e | p
      · exact e.property.elim (hsite _) (hsite _)
      · exact hsite _ p.property⟩
    simp [guessedSize,suppliedSize]

include h fit

/-- A source column reads the actual beginning of its incident word in the site's own slab. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
    wireStart N edgeID portID (N.src e) ⟨e,.inl rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- A destination column uses the same slot as the source on a self-loop. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
    wireStart N edgeID portID (N.dst e) ⟨e,.inr rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) e).trans
    (wire_relabel N siteID edgeID portID _ _)

/-- Each exterior port has the stable start in its site's one-copy incidence array. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
    portStart N edgeID portID (N.attach p) ⟨p,rfl⟩ := by
  simp only [frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) p).trans
    (port_relabel N siteID edgeID portID _ _)

/-- Region two is the exact incident storage for a real site, including its attached ports. -/
theorem incoming_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (represents F N cell aux siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI
end
