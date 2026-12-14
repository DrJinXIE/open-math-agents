-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0345
import OAI.Fused.B0284x2
import OAI.Fused.B0022
import OAI.Fused.B0316
import OAI.Fused.B0340x0
import Mathlib.Data.List.NodupEquivFin
import OAI.Computability.BorderVNP.CellTeamBitDelivery
import OAI.Computability.BorderVNP.CubeGroupDirectoryWords
import OAI.Fused.B0346
import OAI.Fused.B0349x2
import OAI.Fused.B0349x1
import OAI.Fused.B0285x1

-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportFields
section
/-! # Numeric and static bounds on the original-weight report supplement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

set_option maxRecDepth 12000

/-- Supplemental rows are exactly wiring tests, with no new table traversal. -/
def Wiring : Record → Prop
  | .zero .. | .equal .. => True
  | _ => False

private theorem links_wiring (base stride copies cursor : ℕ) (ps : List (Port × ℕ)) :
    ∀ r ∈ links base stride copies cursor ps, Wiring r := by
  induction ps generalizing cursor with
  | nil => simp [links]
  | cons a ps ih =>
    rcases a with ⟨p,rel⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · trivial
    · exact ih _ r hr

/-- Only equality and zero rows appear in the final appended list. -/
theorem supplements_wiring (start : ℕ) (bs : List Bundle) : ∀ r ∈ supplements start bs, Wiring r := by
  induction bs generalizing start with
  | nil => simp [supplements]
  | cons x bs ih =>
    intro r hr
    rcases List.mem_append.mp hr with hx | ht
    · rcases List.mem_append.mp hx with hl | hz
      · exact links_wiring _ _ _ _ _ r hl
      · rw [List.mem_singleton] at hz
        subst r
        trivial
    · exact ih _ r ht

/-- Each extra test contributes a fixed public record cost, regardless of its
copy count, local stride or original gadget position. -/
theorem wiring_nodes (rs : List Record) (h : ∀ r ∈ rs, Wiring r) :
    Directory.recordNodes rs = 1025*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hm : r.guardMassBound = 1024 := by
      have hw := h r List.mem_cons_self
      cases r <;> first | rfl | cases hw
    have t := ih (fun x hx => h x (.tail _ hx))
    simp only [Directory.recordNodes,List.length_cons,List.map_cons,List.sum_cons,hm] at t ⊢
    omega

/-- The largest supplemental record has nine scalar fields. -/
theorem wiring_words {r : Record} (h : Wiring r) : (Packet.record r).length ≤ 9 := by
  cases r with
  | zero => exact (by decide : 6 ≤ 9)
  | equal => exact le_refl 9
  | _ => cases h

theorem wiring_profile {r : Record} (h : Wiring r) : r.ProfileWidthOK := by
  cases r <;> trivial

private theorem links_fields (base stride copies cursor V : ℕ) (ps : List (Port × ℕ)) (h₁ : 1 ≤ V)
    (hstride : stride ≤ V) (hcopies : copies ≤ V) (hcursor : cursor+ps.length*copies ≤ V)
    (hrel : ∀ p ∈ ps, base+p.2 ≤ V) : ∀ r ∈ links base stride copies cursor ps, Packet.RecordFields r V := by
  induction ps generalizing cursor with
  | nil => simp [links]
  | cons p ps ih =>
    rcases p with ⟨p,rel⟩
    rw [List.length_cons,Nat.succ_mul] at hcursor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨⟨hcopies,h₁,⟨hrel _ List.mem_cons_self,hstride,h₁⟩,⟨show cursor ≤ V by omega,h₁,h₁⟩⟩,trivial⟩
    · exact ih (cursor+copies) (by omega) (fun p hp => hrel p (.tail _ hp)) _ hr

private theorem report_fields (x : Bundle) (start V : ℕ) (one : 1 ≤ V) (end_ : start+x.useBits ≤ V)
    (hc : count x.factors ≤ x.header.cap) (hcopies : x.header.copies ≤ V)
    (hbox : x.header.boxBase+x.header.orig+x.header.cap ≤ V) :
    ∀ r ∈ reportRows x.header.boxBase x.header.orig x.header.cap x.header.copies start x.factors,
      Packet.RecordFields r V := by
  intro r hr
  rcases List.mem_append.mp hr with hl | hz
  · apply links_fields _ _ _ _ _ _ one (by dsimp only [bottomStride]; omega) hcopies _ _ r hl
    · rw [sidecar_length]; exact end_
    · intro a ha
      have hmem : a.2 ∈ List.range' x.header.orig (count x.factors) := by
        rw [← sidecar_ranks]
        exact List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hmem
      simp only [Nat.one_mul] at he
      omega
  · rw [List.mem_singleton] at hz
    subst r
    exact ⟨⟨hcopies,by omega,⟨by dsimp only [stagedPort,padding]; omega,
      by dsimp only [stagedPort,padding,bottomStride]; omega,one⟩⟩,trivial⟩

/-- Every actual native supplemental scalar, including the unused suffix
address at a zero-width or zero-copy box, satisfies the local numeric bound.
The hypotheses separately bound the one-copy allocation and the true compact
external-use cursor. -/
theorem supplements_recordFields (start : ℕ) (bs : List Bundle) (V : ℕ) (one : 1 ≤ V)
    (end_ : nextCursor start bs ≤ V)
    (h : ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ V ∧
      x.header.boxBase+x.header.orig+x.header.cap ≤ V) :
    ∀ r ∈ supplements start bs, Packet.RecordFields r V := by
  induction bs generalizing start with
  | nil => simp [supplements]
  | cons x bs ih =>
    obtain ⟨hc,hcopy,hbox⟩ := h x List.mem_cons_self
    rw [nextCursor_cons] at end_
    have hstart : start+x.useBits ≤ V := (Nat.le_add_right _ _).trans end_
    intro r hr
    rcases List.mem_append.mp hr with hrow|ht
    · exact report_fields x start V one hstart hc hcopy hbox _ hrow
    · exact ih _ end_ (fun y hy => h y (.tail _ hy)) _ ht

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSupplementResources
section
/-! # Transport of complete cell resources through the weighted-source append -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The typed payload reconstructed by the supplemental writer. -/
def appendRows (D : Directory) (extra : List Record) : Directory :=
  {D with records := D.records ++ extra}

private theorem append_blocks (D : Directory) (extra : List Record) (h : ∀ r ∈ extra, Wiring r) :
    (appendRows D extra).blocks = D.blocks := by
  unfold Directory.blocks appendRows
  rw [List.filterMap_append]
  have he : extra.filterMap (fun r => match r with
    | Record.box id base copies stride => some (⟨base,copies,stride,D.boxes.getD id []⟩ : BoxBlock)
    | _ => none) = [] := List.filterMap_eq_nil_iff.mpr (fun r hr => by
      have hw := h r hr
      cases r <;> first | rfl | cases hw)
  exact (congrArg (_ ++ ·) he).trans (List.append_nil _)

/-- Appending genuine wiring costs only its static record mass and leaves
every table traversal, subtotal width and original private factor unchanged. -/
theorem append_static {D : Directory} {M : ℕ} (hD : D.StaticBounds 1026 M)
    (extra : List Record) (h : ∀ r ∈ extra, Wiring r) (hlen : extra.length ≤ 2*(M+1)) :
    (appendRows D extra).StaticBounds 3076 M := by
  have sq : M+1 ≤ (M+1)^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos _)
  have grow : (appendRows D extra).recordMass = D.recordMass+Directory.recordNodes extra := by
    simp only [appendRows,Directory.recordMass,Directory.recordNodes,List.length_append,List.map_append,List.sum_append]
    omega
  refine ⟨?_,?_,hD.3.trans (Nat.mul_le_mul_right _ (by decide)),hD.4.trans (Nat.mul_le_mul_right _ (by decide))⟩
  · rw [grow,wiring_nodes extra h]
    have he := Nat.mul_le_mul_left 1025 (hlen.trans (Nat.mul_le_mul_left _ sq))
    have hd := hD.1
    omega
  · change sweepMass _ (appendRows D extra).blocks ≤ _
    rw [append_blocks D extra h]
    exact hD.2.trans (Nat.mul_le_mul_right _ (by decide))

/-- Local generator fields and original packet fields obey their respective
limits for the post-supplement payload. -/
theorem append_fields {D : Directory} {p V U : ℕ} (hc : D.CompactFields p V) (hr : Packet.RawFields D p U)
    (hVU : V ≤ U) (extra : List Record) (h : ∀ r ∈ extra, Wiring r)
    (he : ∀ r ∈ extra, Packet.RecordFields r V) (hrows : D.records.length+extra.length ≤ U) :
    (appendRows D extra).CompactFields p V ∧ Packet.RawFields (appendRows D extra) p U := by
  have b := append_blocks D extra h
  refine ⟨⟨hc.privateWires,?_,?_,?_,hc.reports⟩,
    ⟨hr.privateWires,⟨hr.lengths.1,by simpa only [appendRows,List.length_append] using hrows,hr.lengths.2.2⟩,
      hr.boxes,?_,hr.reports⟩⟩
  · change ((appendRows D extra).blocks.map _).sum ≤ _
    rw [b]
    exact hc.visits
  · intro r hm
    rcases List.mem_append.mp hm with hd|hx
    · exact hc.records r hd
    · exact (he r hx).1
  · intro x hx
    rw [b] at hx
    exact hc.boxes x hx
  · intro r hm
    rcases List.mem_append.mp hm with hd|hx
    · exact hr.records r hd
    · exact (he r hx).mono hVU

theorem append_profile {D : Directory} (hd : D.ProfileWidths) (extra : List Record)
    (he : ∀ r ∈ extra, Wiring r) : (appendRows D extra).ProfileWidths := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact hd r ha
  · exact wiring_profile (he r hb)

theorem append_format {D : Directory} {H : ℕ} (hH : 9 ≤ H)
    (hd : ∀ r ∈ D.records, (Packet.record r).length ≤ H) (extra : List Record)
    (he : ∀ r ∈ extra, Wiring r) : ∀ r ∈ (appendRows D extra).records, (Packet.record r).length ≤ H := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact hd r ha
  · exact (wiring_words (he r hb)).trans hH

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomNamedReads
section
/-! # Physical compact report bits and the original verifier's named uses

The sparse scanner orders reports by the private weighted list. Resolving that
list at a copy recovers the named use of the corresponding fine rule. A passing
rewired unary vertex therefore supplies exactly its original power-word bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing GridBoxes CellSparse
open scoped Classical

/-- A fine factor reads relative wires from its box. Unary source names are
resolved through the use-bit stream at this copy. -/
def namedRead (bank : ℕ → Bool) (off copy : ℕ) (use : Port → Bool) : Factor → Option (Bool × Option ℕ)
  | .unary wire tag => if bank (off+wire) = use tag then some (false,none) else none
  | f => f.observe bank off copy

/-- The kth source of the sidecar resolves to its own use bit in this copy. -/
def NamedAt (bank : ℕ → Bool) (use : Port → Bool) (copies copy : ℕ) :
    ℕ → List (Port × ℕ) → Prop
  | _, [] => True
  | cursor, (tag,_) :: ps => bank (cursor+copy) = use tag ∧ NamedAt bank use copies copy (cursor+copies) ps

/-- The list of expanded private reads at this copy is the genuine named source
calculation whenever the scanner's per-row use bits are the indicated values. -/
theorem compactReads_named (bank : ℕ → Bool) (use : Port → Bool) (off copies copy next cursor : ℕ)
    (fs : List Factor) (h : NamedAt bank use copies copy cursor (sidecar next fs)) :
    compactReads bank off copy copies cursor fs = fs.map (namedRead bank off copy use) := by
  induction fs generalizing next cursor with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp [compactReads,namedRead,ih next cursor (by simpa [sidecar] using h)]
    | unary wire tag =>
      simp only [sidecar,NamedAt] at h
      simp [compactReads,namedRead,h.1,ih _ _ h.2]

/-- At an actual original vertex this comparison is exactly the verifier's specified
local rule on its named incidence lanes. -/
theorem rule_read {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (order : CellBox.Lane N v.val ≃ Fin (Fintype.card (CellBox.Lane N v.val)))
    (r : Rule N v.val) (bank : ℕ → Bool) (off copy : ℕ) (use : Port → Bool) :
    namedRead bank off copy use (ruleFactor N cell c edgeID portID v order r) =
      if r.passes (fun l => bank (off+(lane N cell c edgeID portID v l).val)) use
      then some (false,none) else none := by
  cases r with
  | truth f =>
    change (ruleFactor N cell c edgeID portID v order (.truth f)).observe bank off copy = _
    rw [observe_rule,accepts_passes]
    rfl
  | unary l t => simp [namedRead,ruleFactor,Rule.passes]

/-- On the physical staged directory all fine vertices of the named cell read
exactly their original guard, including the chosen unary input. -/
theorem staged_grid_reads {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → C) (c : C) {m n s : ℕ} (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Port → Bool) (base stride copies copy next cursor : ℕ)
    (hi : copy < copies) :
    let fs := factors N cell c siteID edgeID portID rules
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) →
    NamedAt bank use copies copy cursor (sidecar next fs) →
    (stage next fs).map (fun f => f.observe bank (base+copy*stride) copy) =
      (siteList N cell c siteID).map (fun v =>
        if (rules v).passes (fun l => bank ((base+copy*stride)+(lane N cell c edgeID portID v l).val)) use
        then some (false,none) else none) := by
  intro fs hl hn
  rw [stage_observe bank boxes base stride copies copy hi next cursor fs hl,
    compactReads_named bank use (base+copy*stride) copies copy next cursor fs hn]
  simp only [fs,factors,List.map_map,Function.comp_def,rule_read]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleSort
section
/-! # Stable sorting of the six public fields of each bottom-bundle header

Start and stop markers bracket each cell's section. Within the section all six words
of each original bundle appear together, in the same order as the original site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open VPVNP.VerifierNetwork CellPacketGeometry PackedHistogram ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private keyPin valuePin keyPin_value valuePin_value from OAI.Fused.B0340x0

/-- Site-major, field-minor word ordinals before grouping by final cell. -/
def coords (N : ℕ) : List (Fin N × Fin 6) :=
  (List.finRange N).flatMap fun i => [(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)]

/-- The source contributes six scalar lanes per bundle. -/
theorem coords_length (N : ℕ) : (coords N).length = 6*N := by
  unfold coords
  have h (xs : List (Fin N)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)] : List (Fin N × Fin 6))).length =
        6*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simpa using h (List.finRange N)

/-- Coordinates of one live scalar lane in the padded rectangle. -/
def coord {N : ℕ} (i : Fin (6*N)) : Fin N × Fin 6 :=
  (coords N)[i.val]'(by rw [coords_length]; exact i.isLt)

/-- Numerical field in the exact order consumed by the native writer. -/
def scalar (h : BundleHeader) (f : Fin 6) : ℕ := h.words[f.val]'(by simp [BundleHeader.words])

/-- The compact cell section, in original site order. -/
def selected {C N : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) : List ℕ :=
  ((List.finRange N).filter (fun i => decide (owner i=c))).flatMap (fun i => (header i).words)

/-- The number of scalar words in a cell is six times its number of assigned bundles. -/
theorem selected_length {C N : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    (selected owner header c).length = 6*((List.finRange N).filter (fun i => decide (owner i=c))).length := by
  unfold selected
  generalize (List.finRange N).filter _ = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [BundleHeader.words]; omega

private theorem coords_words {N C : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    ((coords N).filter (fun r => decide (owner r.1=c))).map (fun r => scalar (header r.1) r.2) =
      selected owner header c := by
  unfold coords selected
  generalize List.finRange N = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : owner a = c <;> simp [h,scalar,BundleHeader.words] <;> exact ih

private theorem filter_get {α β : Type*} (xs : List α) (n : ℕ) (hlen : xs.length = n)
    (keep : α → Bool) (v : α → β) :
    (((List.finRange n).filter (fun i => keep (xs[i.val]'(hlen.symm ▸ i.isLt)))).map
      (fun i => v (xs[i.val]'(hlen.symm ▸ i.isLt)))) = (xs.filter keep).map v := by
  subst n
  have h := congrArg (fun ys => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

/-- The marker theorem for scalar rows produces whole headers for the indicated cell. -/
theorem inside_words {C N b : ℕ} (fit : C+6*N+C ≤ 2^b) (owner : Fin N → Fin C)
    (header : Fin N → BundleHeader) (c : Fin C) :
    let owners := fun i : Fin (6*N) => owner (coord i).1
    let words := fun i : Fin (6*N) => scalar (header (coord i).1) (coord i).2
    (inside (fun i => Markers.key owners (Markers.row C (6*N) i.val)) (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word words (Markers.row C (6*N) i.val)) = selected owner header c := by
  intro owners words
  rw [Markers.inside_words]
  exact (filter_get (coords N) (6*N) (coords_length N) (fun r => decide (owner r.1=c))
    (fun r => scalar (header r.1) r.2)).trans (coords_words owner header c)

/-- Dynamic key bits, six words at each original site row, and the geometry validity bit. -/
abbrev Pins (N k w : ℕ) := (Fin N × (Fin k ⊕ Fin 6 × Fin w)) ⊕ Unit

variable {σ : Type*} [Fintype σ] {C N b k w : ℕ}

private noncomputable def field (C N b k w : ℕ) : Stable.Input b k w ⊕ Unit → Expr (Pins N k w)
  | .inl (i,.inl j) => keyPin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inl q))
      (Markers.row C (6*N) i.val) j
  | .inl (i,.inr j) => valuePin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inr ((coord a).2,q)))
      (Markers.row C (6*N) i.val) j
  | .inr _ => .input (.inr ())

/-- Insert the markers and padding before executing the public stable sort. -/
noncomputable def source (C b : ℕ) (up : Frame σ (Pins N k w)) : Frame σ (Stable.Input b k w ⊕ Unit) :=
  up.step (field C N b k w)

/-- Emitting the raw sort input uses at most one gate per bit. -/
theorem source_size (C b : ℕ) (up : Frame σ (Pins N k w)) :
    (source C b up).size ≤ up.size + 2^b*(k+w) + 1 := by
  have h (i : Stable.Input b k w ⊕ Unit) : (field C N b k w i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | u
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,keyPin,hr,StatementCircuit.Expr.size]
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,valuePin,hr,StatementCircuit.Expr.size]
    · rfl
  simpa only [source,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.add_assoc] using Frame.step_size_le up (field C N b k w) 1 h

/-- Semantics of the concrete physical pins for every padded input lane. -/
theorem source_values (up : Frame σ (Pins N k w)) (x : σ → Bool) (owner : Fin N → Fin C)
    (header : Fin N → BundleHeader) (fit : C < 2^k)
    (keys : ∀ i, value (fun j => up.eval x (.inl (i,.inl j))) = (owner i).val)
    (values : ∀ i f, value (fun j => up.eval x (.inl (i,.inr (f,j)))) = scalar (header i) f) :
    let raw := fun i => (source C b up).eval x (.inl i)
    Stable.key raw = (fun i => Markers.key (fun z => owner (coord z).1) (Markers.row C (6*N) i.val)) ∧
    Stable.weight raw = (fun i => Markers.word (fun z => scalar (header (coord z).1) (coord z).2)
        (Markers.row C (6*N) i.val)) ∧ (source C b up).eval x (.inr ()) = up.eval x (.inr ()) := by
  intro raw
  refine ⟨funext fun i => ?_, funext fun i => ?_,?_⟩
  · simpa only [Stable.key,raw,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inl q)) (up.eval x)
        (fun z => owner (coord z).1) (fun z => keys _) (Markers.row C (6*N) i.val) fit
  · let wire := fun (a : Fin (6*N)) (q : Fin w) => (Sum.inl ((coord a).1,Sum.inr ((coord a).2,q)) : Pins N k w)
    have h (a) : value (up.eval x ∘ wire a) = scalar (header (coord a).1) (coord a).2 := values _ _
    simpa only [Stable.weight,raw,source,Frame.step_eval,field,wordValue,funext h,wire] using
      valuePin_value wire (up.eval x) (Markers.row C (6*N) i.val)
  · simp [source,field,StatementCircuit.Expr.eval]

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleSortPhysical
section
/-! # Reading whole bottom-bundle headers from the geometry evaluator's return

The two marker ranks come from the RAM written by the physical geometry program.
Each cell's section contains exactly the six fields of its assigned source rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellPacketGeometry PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket
open private geometry_word from OAI.Fused.B0340x0

variable {σ : Type*} [Fintype σ] {C N b k w u : ℕ}

/-- The true output section bounds and words, read from physical returned memory. -/
structure SectionSpec (fit : C+6*N+C ≤ 2^b) (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (mem : ℕ → ℕ) (dest : ℕ) : Prop where
  /-- All inverse rank words are legal addresses inside the returned payload bank. -/
  rankBound : ∀ i : Fin (2^b), mem (dest+(2^b+i.val)) < 2^b
  /-- The two rank words are strictly ordered even when the cell owns no bundles. -/
  markerOrder : ∀ c, mem (dest+(2^b+(Markers.start fit c).val)) < mem (dest+(2^b+(Markers.stop fit c).val))
  /-- Both bounds and all stored words agree with the stable cell subsequence. -/
  cell : ∀ c, let range := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    range.2 = (selected owner header c).length ∧ WordsAt mem range.1 (selected owner header c)

/-- Gate count of the full shared frame, including both forward sorting and restoring
marker addresses to source order. -/
theorem geometry_size_le (C b : ℕ) (up : Frame σ (Pins N k w)) :
    (geometry (source C b up)).size ≤ up.size + 2^b*(k+w) + 1 +
      (1 + 2^b * (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + (w+b) + b^2*(24*(w+b)+1))) :=
  (geometry_size _).le.trans (Nat.add_le_add (source_size C b up) (sortedFrame_size b k w))

/-- Read the same complete sections when the stable sort is one output block of a
larger joint geometry run. The hypothesis concerns only the physical scalar outputs. -/
theorem SectionSpec.of_words (up : Frame σ (Pins N k w)) (x : σ → Bool)
    (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (rect : C+6*N+C ≤ 2^b) (keysFit : C < 2^k) (positionsFit : 2^b ≤ 2^w)
    (keys : ∀ i, value (fun j => up.eval x (.inl (i,.inl j))) = (owner i).val)
    (payload : ∀ i f, value (fun j => up.eval x (.inl (i,.inr (f,j)))) = scalar (header i) f)
    (mem : ℕ → ℕ) (dest : ℕ)
    (result : ∀ i : Fin (2^b+2^b), mem (dest+i.val) =
      value (fun j => (geometry (source C b up)).eval x (.inl (i,j)))) :
    SectionSpec rect owner header mem dest := by
  let raw := fun i => (source C b up).eval x (.inl i)
  obtain ⟨pk,pv,_⟩ := source_values (b := b) up x owner header keysFit keys payload
  obtain ⟨π,rank,values,positions⟩ := sortedFrame_values raw positionsFit
  have read (p : CellPacketGeometry.Bank b) : mem (dest+(finSumFinEquiv p).val) =
      value (fun j => (sortedFrame b k w).eval raw (p,j)) := by
    rw [result]
    simp only [geometry_word,raw]
  have loc (i : Fin (2^b)) : mem (dest+(2^b+i.val)) = (π.symm i).val :=
    (read (.inr i)).trans (positions i)
  have markerOrder (c : Fin C) : mem (dest+(2^b+(Markers.start rect c).val)) <
      mem (dest+(2^b+(Markers.stop rect c).val)) := by
    rw [loc,loc]
    apply Markers.start_lt_stop rect (fun z => owner (coord z).1) c π
    change Stable.key raw = _ at pk
    simpa only [pk] using rank
  refine ⟨fun i => (loc i).trans_lt (π.symm i).isLt,markerOrder,fun c => ?_⟩
  have same : Stable.key raw (Markers.start rect c) = Stable.key raw (Markers.stop rect c) := by
    change Stable.key raw = _ at pk
    rw [pk]; simp [Markers.key]
  obtain ⟨size,stored⟩ := range_read (Stable.key raw) (Stable.weight raw) mem dest π rank
    (fun i => (read (.inl i)).trans (values i)) loc (Markers.start rect c) (Markers.stop rect c) same
  let range := sectionRange mem dest (Markers.start rect c) (Markers.stop rect c)
  change range.2 = (inside (Stable.key raw) _ _).length at size
  change WordsAt mem range.1 ((inside (Stable.key raw) _ _).map (Stable.weight raw)) at stored
  change Stable.key raw = _ at pk
  change Stable.weight raw = _ at pv
  rw [pk,pv,inside_words rect owner header] at stored
  rw [pk] at size
  have len := congrArg List.length (inside_words rect owner header c)
  simp only [List.length_map] at len
  exact ⟨size.trans len,stored⟩

set_option maxRecDepth 4000 in
/-- The common geometry evaluator writes all stable bottom-bundle header sections and
their true marker addresses, with the usual unique accepted path and tick bound. -/
theorem execute_sections (up : Frame σ (Pins N k w)) (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    (rect : C+6*N+C ≤ 2^b) (keysFit : C < 2^k)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (positionsFit : 2^b ≤ 2^w) :
    let t := compile (geometry (source C b up)) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up.eval input (.inr ()) = true →
    (∀ i, value (fun j => up.eval input (.inl (i,.inl j))) = (owner i).val) →
    (∀ i f, value (fun j => up.eval input (.inl (i,.inr (f,j)))) = scalar (header i) f) →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (2^b+2^b) w w ∧
      SectionSpec rect owner header (readings mz) l.dest ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input layout physical accepted keys values
  have hv := (source_values (b := b) up input owner header keysFit keys values).2.2
  let g := geometry (source C b up)
  have accept : g.eval input (.inr ()) = true := (geometry_valid ..).trans (hv.trans accepted)
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accept
  refine ⟨es,z,mz,run,ticks,SectionSpec.of_words up input owner header rect keysFit positionsFit keys values
    (readings mz) l.dest (fun i => ?_),unique⟩
  rw [readings,output]
  exact Nat.mod_eq_of_lt (value_lt _)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleGroups
section
/-! # Stable per-cell directory of bottom-bundle headers

The source row index identifies a retained bundle even when several bundles
have identical six-word headers. The prefix counts identify each cell's
half-open interval in the compacted directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports

variable {N C : ℕ}

/-- Source ordinals in their original order, filtered by final cell. -/
def sourceRows (owner : Fin N → Fin C) (c : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun i => decide ((owner i).val = c)

/-- Typed bundle rows in the same order as the physical stable section. -/
def groups (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : ℕ) : List BundleHeader :=
  (sourceRows owner c).map header

/-- The start ordinal for cell `c`, measured in bundles. -/
def «prefix» (g : ℕ → List BundleHeader) : ℕ → ℕ
  | 0 => 0
  | c+1 => «prefix» g c + (g c).length

@[simp] theorem prefix_zero (g : ℕ → List BundleHeader) : «prefix» g 0 = 0 := rfl

theorem prefix_succ (g : ℕ → List BundleHeader) (c : ℕ) :
    «prefix» g (c+1) = «prefix» g c + (g c).length := rfl

theorem prefix_mono (g : ℕ → List BundleHeader) : Monotone («prefix» g) :=
  monotone_nat_of_le_succ fun c => Nat.le_add_right («prefix» g c) _

@[simp] theorem mem_sourceRows {owner : Fin N → Fin C} {c : ℕ} {j : Fin N} :
    j ∈ sourceRows owner c ↔ (owner j).val = c := by simp [sourceRows]

theorem groups_of_ge (owner : Fin N → Fin C) (header : Fin N → BundleHeader)
    {c : ℕ} (hc : C ≤ c) : groups owner header c = [] := by
  have empty : sourceRows owner c = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi =>
    ((mem_sourceRows.mp hi) ▸ (owner i).isLt).not_ge hc
  simp [groups,empty]

/-- Flattening the stable groups covers every source ordinal exactly once. -/
theorem grouped_perm (owner : Fin N → Fin C) :
    ((List.range C).flatMap (sourceRows owner)).Perm (List.finRange N) := by
  have nd : ((List.range C).flatMap (sourceRows owner)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun c _ => (List.nodup_finRange N).filter _, List.nodup_range.imp ?_⟩
    intro c d hne
    exact List.disjoint_left.mpr fun j hc hd => hne ((mem_sourceRows.mp hc).symm.trans (mem_sourceRows.mp hd))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange N)).mpr
  intro j
  simp only [List.mem_finRange, iff_true, List.mem_flatMap, List.mem_range, mem_sourceRows]
  exact ⟨(owner j).val,(owner j).isLt,rfl⟩

private theorem prefix_length (g : ℕ → List BundleHeader) (c : ℕ) :
    «prefix» g c = ((List.range c).flatMap g).length := by
  induction c with
  | zero => rfl
  | succ c ih => simp [prefix_succ, List.range_succ, ih]

/-- The past ordinal of the last group is the original number of bundles. -/
theorem prefix_groups (owner : Fin N → Fin C) (header : Fin N → BundleHeader) :
    «prefix» (groups owner header) C = N := by
  rw [prefix_length]
  change ((List.range C).flatMap fun c => (sourceRows owner c).map header).length = N
  rw [← List.map_flatMap, List.length_map, (grouped_perm owner).length_eq, List.length_finRange]

/-- Local row lookup in a cell and its inverse on source ordinals. -/
def sourceEquiv (owner : Fin N → Fin C) :
    (Σ c : Fin C, Fin (sourceRows owner c.val).length) ≃ Fin N :=
  (Equiv.sigmaCongrRight fun c =>
    ((List.nodup_finRange N).filter _).getEquiv (sourceRows owner c.val) |>.trans
      (Equiv.subtypeEquivRight fun _ => mem_sourceRows.trans Fin.ext_iff.symm)).trans
    (Equiv.sigmaFiberEquiv owner)

/-- Looking up a local ordinal in the compacted directory reads its original header. -/
theorem groups_get (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C)
    (i : Fin (sourceRows owner c.val).length) :
    (groups owner header c.val)[i.val]'(by simp [groups]) =
      header (sourceEquiv owner ⟨c,i⟩) := List.getElem_map header

/-- Within a cell, the local ordinals strictly preserve source order. -/
theorem source_order (owner : Fin N → Fin C) (c : Fin C) :
    StrictMono (fun i => sourceEquiv owner ⟨c,i⟩) := by
  change StrictMono (sourceRows owner c.val).get
  have h : (List.finRange N).SortedLT := by
    apply StrictMono.sortedLT
    intro i j hij
    simpa using hij
  exact (List.sortedLT_iff_pairwise.mpr (h.pairwise.filter _)).strictMono_get

/-- The six-word scalar payload used by the sort is the serialization of the typed group. -/
theorem selected_fields (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    BundleSort.selected owner header c = (groups owner header c.val).flatMap BundleHeader.words := by
  simp only [BundleSort.selected, groups, sourceRows, List.flatMap_map, Fin.ext_iff]

/-- Six scalar words per compacted bundle, including when the section is empty. -/
theorem fields_length (rows : List BundleHeader) :
    (rows.flatMap BundleHeader.words).length = 6 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp [BundleHeader.words, Nat.mul_succ, ih]

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleDirectoryImage
section
/-! # The marker-free six-word bundle table and the two-word cell ranges -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open BottomReports
open BottomReports.Writer (write write_read write_outside)
open RoutingISA.CellPacket

/-- Six consecutive words per site header in the source order of this cell. -/
def cellWords (g : ℕ → List BundleHeader) (c : ℕ) := (g c).flatMap BundleHeader.words

/-- The true sequence of physical writes up to but excluding cell i. -/
def Layout.image (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 =>
    let j := «prefix» g i
    let d := write (l.image g m i) (l.output+6*j) (cellWords g i)
    write d (l.ranges+2*i) [j,«prefix» g (i+1)]

/-- No address outside the two completed output prefixes was changed. -/
theorem Layout.image_outside (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ)
    (n j : ℕ) (hr : j < l.ranges ∨ l.ranges+2*n ≤ j)
    (hd : j < l.output ∨ l.output+6*«prefix» g n ≤ j) : l.image g m n j = m j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl : (cellWords g n).length = 6*(g n).length := fields_length _
    simp only [prefix_succ,Nat.mul_add] at hd
    rw [image,write_outside _ _ _ _ (by simp; omega),write_outside _ _ _ _ (by rw [hl]; omega)]
    exact ih (by omega) (by omega)

/-- Address separation for a single word of an entire protected allocation. -/
theorem apart_word {a len b size j : ℕ} (ha : apart a len b size)
    (hb : b ≤ j) (hj : j < b+size) : j < a ∨ a+len ≤ j := by
  rcases ha with h | h <;> omega

/-- Both ranges and every six-word record are contiguous and stable in the actual image. -/
theorem Layout.image_cell (l : Layout) (g : ℕ → List BundleHeader) (m : ℕ → ℕ)
    (total : «prefix» g l.cells = l.bundles)
    (sep : apart l.ranges (2*l.cells) l.output (6*l.bundles)) (n : ℕ) (hn : n ≤ l.cells)
    (c : ℕ) (hc : c < n) :
    WordsAt (l.image g m n) (l.ranges+2*c) [«prefix» g c,«prefix» g (c+1)] ∧
    WordsAt (l.image g m n) (l.output+6*«prefix» g c) (cellWords g c) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have endBound := prefix_mono g hn
    rw [total] at endBound
    have width (i : ℕ) : (cellWords g i).length = 6*(g i).length := fields_length _
    have keepRange (j : ℕ) (hj : j<l.ranges+2*n) (hj' : l.ranges ≤ j) :
        l.image g m (n+1) j = l.image g m n j := by
      rw [image,write_outside _ _ _ _ (.inl hj),write_outside]
      rw [width]
      rcases sep with h | h <;> simp only [prefix_succ] at endBound <;> omega
    have keepData (j : ℕ) (hj : l.output ≤ j) (hj' : j < l.output+6*«prefix» g n) :
        l.image g m (n+1) j = l.image g m n j := by
      rw [image,write_outside _ _ _ _ ?_,write_outside _ _ _ _ (.inl hj')]
      simp only [List.length_cons,List.length_nil]
      rcases sep with h | h <;> simp only [prefix_succ] at endBound <;> omega
    by_cases eqn : c=n
    · subst c
      constructor
      · intro j
        exact write_read _ _ _ j
      · intro j
        rw [image,write_outside]
        · exact write_read _ _ _ j
        · have hj : j.val < 6*(g n).length := j.isLt.trans_eq (width n)
          simp only [List.length_cons,List.length_nil,prefix_succ] at *
          rcases sep with h | h <;> omega
    · have hc' : c < n := by omega
      obtain ⟨hr,hd⟩ := ih (by omega) hc'
      constructor
      · intro j
        have hj : j.val < 2 := j.isLt
        rw [keepRange _ (by omega) (by omega)]
        exact hr j
      · intro j
        have hj : j.val < 6*(g c).length := j.isLt.trans_eq (width c)
        have hb := prefix_mono g (show c+1 ≤ n by omega)
        rw [prefix_succ] at hb
        rw [keepData _ (by omega) (by omega)]
        exact hd j

/-- True sorted interval endpoints, rank bounds, and stable words for each cell. -/
structure Layout.Sections (l : Layout) (g : ℕ → List BundleHeader) (width : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Both marker ranks refer to positions inside the sorted array. -/
  rankBound : ∀ c < l.cells, m (l.rank+c) < width ∧ m (l.stopRank+c) < width
  /-- The open interval contains exactly six scalar words per site in this cell. -/
  extent : ∀ c < l.cells, l.start m c+(cellWords g c).length = l.stop m c
  /-- All scalar words in that interval come from the original assigned sites. -/
  words : ∀ c < l.cells, WordsAt m (l.start m c) (cellWords g c)

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalOwnedReportSlots
section
/-! # Inverting the actual stable owner directory of unary reports

An owned cell's bundle rows are the stable filter of original source ordinals
by the final cell. Within a source the native ordinal is the original sidecar
position followed by the copy index. Inverting both tables gives exactly the
routed original slots owned by the chosen team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BundleDirectory
open scoped Classical

variable {l : ReportLayout} {N C copies : ℕ} {Team Slots : Type*} (cs : List (ReportCell l))
    (owner : Fin N → Fin C) (team : Fin C → Team) (t : Team)
    (cells : Fin cs.length ≃ {c : Fin C // team c = t})
    (bundle : Fin N → ReportBundle)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (sourceRows owner (cells i).val.val).map bundle)

/-- Physical cell row and local original bundle row. -/
abbrev OwnedBundle {l : ReportLayout} (cs : List (ReportCell l)) :=
  (i : Fin cs.length) × Fin cs[i].bundles.length

/-- The exact stable source-filter lookup, including repeated header or sidecar payloads. -/
noncomputable def ownedBundleEquiv : OwnedBundle cs ≃ {r : Fin N // team (owner r) = t} := by
  let localOrd (i : Fin cs.length) : Fin cs[i].bundles.length ≃ {r : Fin N // owner r = (cells i).val} :=
    (finCongr (by rw [grouped i,List.length_map])).trans
      (((List.nodup_finRange N).filter _).getEquiv (sourceRows owner (cells i).val.val) |>.trans
        (Equiv.subtypeEquivRight fun r => mem_sourceRows.trans Fin.ext_iff.symm))
  exact (Equiv.sigmaCongrRight localOrd).trans
    ((Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // team c = t} => {r : Fin N // owner r = c.val}) cells).trans
      (Equiv.sigmaSubtypeFiberEquivSubtype owner (fun _ => Iff.rfl)))

/-- The typed report data at a stable bundle row are the original source data of
that precise ordinal, even when different origins have identical headers. -/
theorem ownedBundleEquiv_read (r : OwnedBundle cs) :
    cs[r.1].bundles[r.2] = bundle ((ownedBundleEquiv cs owner team t cells bundle grouped r).val) := by
  let i := r.1
  let j := r.2
  let src := sourceRows owner (cells i).val.val
  have len : cs[i].bundles.length = src.length := (congrArg List.length (grouped i)).trans (List.length_map ..)
  have fit : j.val < src.length := j.isLt.trans_le len.le
  change cs[i].bundles[j.val] = bundle (src[j.val]'fit)
  have eq := congrArg (fun xs : List ReportBundle => xs[j.val]?) (grouped i)
  change cs[i].bundles[j.val]? = (src.map bundle)[j.val]? at eq
  have hl : cs[i].bundles[j.val]? = some cs[i].bundles[j.val] := List.getElem?_eq_getElem j.isLt
  have hr : src[j.val]? = some src[j.val] := List.getElem?_eq_getElem fit
  rw [hl,List.getElem?_map,hr] at eq
  exact Option.some.inj eq


variable (slotRow : Slots → Fin N)

private def slotsBySource :
    (Σ r : {r : Fin N // team (owner r) = t}, Fin copies × {v : Slots // slotRow v = r.val}) ≃
      (Fin copies × {v : Slots // team (owner (slotRow v)) = t}) where
  toFun u := ⟨u.2.1,⟨u.2.2.val,(congrArg (team ∘ owner) u.2.2.property).trans u.1.property⟩⟩
  invFun u := ⟨⟨slotRow u.2.val,u.2.property⟩,u.1,⟨u.2.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨r,hr⟩,c,⟨v,hv⟩⟩
    change slotRow v = r at hv
    subst r
    rfl
  right_inv := fun _ => rfl

/-- Invert the actual stable per-team cell rows, the original one-copy sidecar
and the row-major copy offset. The two small hypotheses concern only the original
bundle header and one-copy source list. -/
noncomputable def ownedUseEquiv
    (clone : ∀ r, (bundle r).header.copies = copies)
    (mark : ∀ r, Fin (bundle r).positions.length ≃ {v : Slots // slotRow v = r}) :
    UseOccurrence cs ≃ (Fin copies × {v : Slots // team (owner (slotRow v)) = t}) := by
  let row := ownedBundleEquiv cs owner team t cells bundle grouped
  let pos (r : OwnedBundle cs) : Fin cs[r.1].bundles[r.2].useCount ≃
      Fin copies × {v : Slots // slotRow v = (row r).val} := by
    let b := cs[r.1].bundles[r.2]
    have matchRow : b = bundle (row r).val := ownedBundleEquiv_read cs owner team t cells bundle grouped r
    have c : b.header.copies = copies := (congrArg (fun z : ReportBundle => z.header.copies) matchRow).trans (clone _)
    let p := (finCongr (congrArg (fun z : ReportBundle => z.positions.length) matchRow)).trans (mark _)
    exact finProdFinEquiv.symm.trans ((p.prodCongr (finCongr c)).trans (Equiv.prodComm _ _))
  exact ((Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrRight pos)).trans
    ((Equiv.sigmaCongrLeft (β := fun r : {r : Fin N // team (owner r) = t} =>
      Fin copies × {v : Slots // slotRow v = r.val}) row).trans (slotsBySource owner team t slotRow))

include cells grouped in
/-- The native writer's actual sparse-copy charge is bounded by all original power
slots over all copies, and equals precisely this team's owned subset. -/
theorem ownedUseCount [Fintype Slots] (clone : ∀ r, (bundle r).header.copies = copies)
    (mark : ∀ r, Fin (bundle r).positions.length ≃ {v : Slots // slotRow v = r}) :
    (∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) =
      copies * Fintype.card {v : Slots // team (owner (slotRow v)) = t} := by
  rw [← occurrence_card cs,Fintype.card_congr (ownedUseEquiv cs owner team t cells bundle grouped slotRow clone mark),
    Fintype.card_prod,Fintype.card_fin]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamLiveDelivery
section
/-! # Physical split live-field and private-source charges on installed delivery words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM Cube.TeamRowClock RoutingISA Cube.LabelIndex

/-- The native compact directory writer gives the real row count and the two
columns used by the subsequent label and group-weight reads. -/
def RowLocations.ofPublish {w : ℕ} (rows : List Row) (dir : Cube.LabelIndex.Layout) (g : Cube.GroupWeights.Layout)
    (cells : g.cells=dir.cells) (m : Memory w) (head : ℕ) (count : dir.deliveryCount=rows.length)
    (clear : head+9 < dir.deliveries) (fits : ∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^w)
    (ep : Cube.LabelIndex.Endpoints dir (readings (ISA.publish m head dir.deliveries rows))) :
    let mem := readings (ISA.publish m head dir.deliveries rows)
    RowLocations rows (fun c : Fin g.cells => c.val) (Cube.GroupWeights.directoryRecv cells ep)
      (fun j => (deliveryAt dir mem j.val).2) := by
  intro mem
  exact ⟨(finCongr count.symm).toEmbedding,
    fun i => congrArg Prod.fst (CableTriples.deliveryAt_publish m head dir rows clear i (fits i)),
    fun i => congrArg Prod.snd (CableTriples.deliveryAt_publish m head dir rows clear i (fits i))⟩

/-- One original live literal or substituted pin bit, in true processor order. -/
abbrev Layout.LiveSource (d : Layout) := Fin d.teams × Fin d.processors × Fin d.fields × Fin d.literal

/-- Receiver of an original live source bit after the input has been split into
its initial site blocks and those blocks have acquired final host positions. -/
def Layout.liveReceiver (d : Layout) (lp : ℕ → ℕ × ℕ) (x : d.LiveSource) :=
  let pos := x.2.1.val*d.stride+x.2.2.1.val*(d.literal+(d.teams-1)*d.link)+x.2.2.2.val
  (lp (x.1.val*d.sites+pos/d.block)).1

private theorem live_source (d : Layout) (pp lp : ℕ → ℕ × ℕ) (block : 0<d.block) (x : d.LiveSource) :
    ∃ y : d.RowBit pp lp, let r := (d.directory pp lp).get y.1
      r.cell = d.liveReceiver lp x ∧ (r.team,r.processor,r.field,r.offset+y.2.val) =
        (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val) := by
  obtain ⟨row,hr,j,hj,team,proc,field,offset,cell,_⟩ := d.live_delivered pp lp x.1 x.2.1 x.2.2.1 block x.2.2.2
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hr
  subst row
  exact ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,cell,by simp only [List.get_eq_getElem,team,proc,field,offset]⟩

/-- Port bits assigned to distinct original live input positions inject into
the native seven-word directory's row offsets, including partially filled
boundary pieces. The original `team/processor/field/offset` tuple is recovered
from the actual row, so the same charge cannot be used twice. -/
noncomputable def Layout.liveBitDelivery {P A C : Type*} (d : Layout) (pp lp : ℕ → ℕ × ℕ) (block : 0<d.block)
    (bits : P → ℕ) (cell : P → C) (key : FieldBit bits ↪ d.LiveSource) (encode : C ↪ ℕ) (recv : A → C) (width : A → ℕ)
    (rows : RowLocations (d.directory pp lp) encode recv width)
    (routed : ∀ x, d.liveReceiver lp (key x) = encode (cell x.1)) :
    BitDelivery cell bits recv width := by
  let get (x : FieldBit bits) := (live_source d pp lp block (key x)).choose
  let row (x : FieldBit bits) := (d.directory pp lp).get (get x).1
  let send (x : FieldBit bits) : FieldBit width :=
    ⟨rows.ordinal (get x).1,Fin.cast (rows.span (get x).1).symm (get x).2⟩
  let coords (x : d.LiveSource) := (x.1.val,x.2.1.val,x.2.2.1.val,x.2.2.2.val)
  have source (x : FieldBit bits) :
      (row x).cell=d.liveReceiver lp (key x) ∧
      ((row x).team,(row x).processor,(row x).field,(row x).offset+(get x).2.val) = coords (key x) :=
    (live_source d pp lp block (key x)).choose_spec
  refine ⟨⟨send,?_⟩,fun x => encode.injective ((rows.cell _).trans ((source x).1.trans (routed x)))⟩
  intro x y eq
  have index : (get x).1=(get y).1 := rows.ordinal.injective (congrArg Sigma.fst eq)
  have pos : (get x).2.val=(get y).2.val := congrArg (fun z : FieldBit width => z.2.val) eq
  have hx := (source x).2
  rw [show row x=row y from congrArg (d.directory pp lp).get index,pos,(source y).2] at hx
  exact key.injective (Prod.ext (Fin.ext (congrArg Prod.fst hx).symm)
    (Prod.ext (Fin.ext (congrArg (fun z => z.2.1) hx).symm)
      (Prod.ext (Fin.ext (congrArg (fun z => z.2.2.1) hx).symm) (Fin.ext (congrArg (fun z => z.2.2.2) hx).symm))))

/-- Real retained-bundle ordinals in stable final cell order charge their
original source-site rows, even if two adjacent processor literals share them. -/
noncomputable def Layout.bundleBitDelivery {C N : ℕ} {A Bundle : Type} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (cell : Fin N → Fin C) (bundle : Fin N → Bundle) (bs : Fin C → List Bundle)
    (grouped : ∀ c, bs c = (BundleDirectory.sourceRows cell c.val).map bundle)
    (entry : Fin N ↪ Fin d.entries) (placed : ∀ i, (pp (entry i)).1=(cell i).val)
    (recv : A → Fin C) (width : A → ℕ) (rows : RowLocations (d.directory pp lp) Fin.val recv width)
    (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery (fun j : (c : Fin C) × Fin (bs c).length => j.1) (fun _ => d.description) recv width := by
  let changeRow (c : Fin C) : Fin (bs c).length ≃ Fin (BundleDirectory.sourceRows cell c.val).length :=
    finCongr ((congrArg List.length (grouped c)).trans (List.length_map ..))
  let ungroup := (Equiv.sigmaCongrRight changeRow).trans (BundleDirectory.sourceEquiv cell)
  apply d.privateBitDelivery pp lp _ (ungroup.toEmbedding.trans entry) ⟨Fin.val,Fin.val_injective⟩ recv width rows _ tail short
  intro j
  change (pp (entry (ungroup j))).1=j.1.val
  rw [placed]
  exact BundleDirectory.mem_sourceRows.mp (List.get_mem (BundleDirectory.sourceRows cell j.1.val) (changeRow j.1 j.2))

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleDirectoryStep
section
/-! # Native execution of one complete cell in the stable bundle directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA RoutingISA.CellPacket
open BottomReports
open BottomReports.Writer (write)
open private controlField from OAI.Fused.B0345

/-- All loop controls, current compact ordinals, and the exact accumulated writes. -/
structure Scan (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  cells : z.reg 31 = l.cells
  payload : z.reg 32 = l.payload
  left : z.reg 33 = l.rank
  right : z.reg 34 = l.stopRank
  ranges : z.reg 35 = l.ranges+2*i
  dest : z.reg 36 = l.output
  six : z.reg 37 = 6
  cell : z.reg 38 = i
  first : z.reg 39 = «prefix» g i
  cursor : z.reg 52 = l.output+6*«prefix» g i
  one : z.reg 63 = 1
  mem : z.mem = l.image g m₀ i

set_option maxRecDepth 4000 in
/-- Setup reads the real published frame and the four pointed-to controls. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) {width : ℕ}
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w width) :
    BoundedRun pub mac setup s m setup.slots (Scan l g (readings m) 0) := by
  obtain ⟨hf,hc,hn,hb,hr,ho,hp,hi⟩ := loaded
  have hframe := fit.frameEnd
  have hcontrol := fit.controlEnd
  have hmarkers := fit.markers
  have hbound := fit.rankEnd
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  let z := NatState.ofWords s m
  have zmem : z.mem = readings m := rfl
  have zero : readings pub 0 = l.frame := hf
  have safe : setup.fixedSafe w (readings pub) z := by
    simp [setup,controlField,readFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOp,addressOpFits,Function.update,zero,zmem,hc,hn,hb,hi,hw]
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change Scan l g (readings m) 0 (setup.fixedEval (readings pub) z)
  constructor <;>
    simp [setup,controlField,readFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      Function.update,zero,zmem,hc,hn,hb,hr,ho,hp,hi,Layout.image,Layout.stopRank,Nat.add_assoc]

/-- Execute the live marker reads, the exact scalar copy, and both ordinal stores. -/
theorem cell_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ)
    {width i : ℕ} (fit : l.Fits w width) (secs : l.Sections g width m₀)
    (total : «prefix» g l.cells = l.bundles) (hi : i < l.cells) (h : Scan l g m₀ i (.ofWords s m)) :
    BoundedRun pub mac cellStep s m (15+5*(cellWords g i).length) (Scan l g m₀ (i+1)) := by
  let lo := l.start m₀ i
  let last := l.stop m₀ i
  let d := l.output+6*«prefix» g i
  let xs := cellWords g i
  let z := NatState.ofWords s m
  have hwidth : xs.length = 6*(g i).length := fields_length _
  have hend : lo+xs.length = last := secs.extent i hi
  have bounds := secs.rankBound i hi
  have hmax := prefix_mono g (show i+1 ≤ l.cells from hi)
  rw [total,prefix_succ] at hmax
  have hmark := fit.markers
  have hrend := fit.rankEnd
  have hpend := fit.payloadEnd
  have hout := fit.outputEnd
  have hrange := fit.rangesEnd
  have rankRead (a : ℕ) (ha : l.rank ≤ a) (hb : a < l.rank+width) : z.mem a = m₀ a := by
    have hr := apart_word fit.rangesRank ha hb
    have hd := apart_word fit.outputRank ha hb
    rw [show z.mem = _ from h.mem]
    exact l.image_outside g m₀ i a (by omega) (by omega)
  have ra : z.mem (l.rank+i) = m₀ (l.rank+i) := rankRead _ (by omega) (by omega)
  have rb : z.mem (l.stopRank+i) = m₀ (l.stopRank+i) := rankRead _ (by unfold Layout.stopRank; omega)
    (by unfold Layout.stopRank; omega)
  have hlast : last < 2^w := by dsimp [last,Layout.stop]; omega
  have hd : d+xs.length < 2^w := by dsimp [d]; omega
  have hleft : z.reg 33 = l.rank := h.left
  have hright : z.reg 34 = l.stopRank := h.right
  have hpay : z.reg 32 = l.payload := h.payload
  have hcell : z.reg 38 = i := h.cell
  have hone : z.reg 63 = 1 := h.one
  have hsafe : openSection.fixedSafe w (readings pub) z := by
    simp [openSection,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,
      addressOpFits,Function.update,hleft,hright,hpay,hcell,hone,ra,rb]
    unfold Layout.stopRank at *; omega
  obtain ⟨a,t,mt,step,ca,he⟩ := openSection.runFixed pub mac s m hsafe
  change NatState.ofWords t mt = openSection.fixedEval (readings pub) z at he
  have tm : readings mt = z.mem := congrArg NatState.mem he
  have regs (j : Reg) (j40 : j ≠ 40) (j41 : j ≠ 41) (j50 : j ≠ 50) (j51 : j ≠ 51) :
      readings t j = z.reg j := by
    exact congrArg Fin.val (step.keepsReg (by simp [openSection,Code.block,Code.keeps,j40,j41,j50,j51]))
  have ts : readings t 50 = lo := by
    change (NatState.ofWords t mt).reg 50 = lo
    simpa [openSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      lo,Layout.start,hleft,hcell,hpay,hone,ra] using congrFun (congrArg NatState.reg he) 50
  have te : readings t 51 = last := by
    change (NatState.ofWords t mt).reg 51 = last
    simpa [openSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      last,Layout.stop,hright,hcell,hpay,rb] using congrFun (congrArg NatState.reg he) 51
  have td : readings t 52 = d := (regs 52 (by decide) (by decide) (by decide) (by decide)).trans h.cursor
  have tu : readings t 63 = 1 := (regs 63 (by decide) (by decide) (by decide) (by decide)).trans h.one
  have stored : WordsAt (readings mt) lo xs := by
    intro j
    have ha : l.payload ≤ lo+j.val := by dsimp [lo,Layout.start]; omega
    have hb : lo+j.val < l.payload+width := by have := j.isLt; dsimp [last,Layout.stop] at hend; omega
    have hr := apart_word fit.rangesPayload ha hb
    have hd' := apart_word fit.outputPayload ha hb
    rw [tm,show z.mem = _ from h.mem,l.image_outside _ _ _ _ (by omega) (by omega)]
    exact secs.words i hi j
  have sep : lo+xs.length ≤ d ∨ d+xs.length ≤ lo := by
    have hsep := fit.outputPayload
    dsimp [apart] at hsep
    dsimp [lo,Layout.start,d]
    dsimp [last,lo,Layout.start,Layout.stop] at hend
    omega
  obtain ⟨b,u,mu,copy,cb,_,ud,um⟩ := copy_runs pub mac t mt lo d xs ts (te.trans hend.symm) td tu stored sep hd
  let y := NatState.ofWords u mu
  have ur (r : Reg) (h40 : r ≠ 40) (h41 : r ≠ 41) (h50 : r ≠ 50) (h51 : r ≠ 51)
      (h52 : r ≠ 52) (h53 : r ≠ 53) : y.reg r = z.reg r :=
    (congrArg Fin.val (copy_keeps copy r h50 h52 h53)).trans (regs r h40 h41 h50 h51)
  have u35 : y.reg 35 = l.ranges+2*i := (ur 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ranges
  have u36 : y.reg 36 = l.output := (ur 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.dest
  have u37 : y.reg 37 = 6 := (ur 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.six
  have u38 : y.reg 38 = i := (ur 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.cell
  have u39 : y.reg 39 = «prefix» g i := (ur 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.first
  have u63 : y.reg 63 = 1 := (ur 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one
  have u52 : y.reg 52 = l.output+6*«prefix» g (i+1) := by
    change (NatState.ofWords u mu).reg 52 = _
    rw [ud,hwidth,prefix_succ,Nat.mul_add]; dsimp [d]; omega
  have mem : y.mem = write (l.image g m₀ i) d xs := um.trans (by rw [tm,show z.mem = _ from h.mem])
  have closeSafe : closeSection.fixedSafe w (readings pub) y := by
    simp [closeSection,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      addressOp,addressOpFits,Function.update,u35,u36,u37,u38,u52,u63]
    omega
  obtain ⟨c,v,mv,close,cc,ve⟩ := closeSection.runFixed pub mac u mu closeSafe
  refine ⟨_,v,mv,step.seq (copy.seq close),?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    change traceCost a ≤ 7 at ca
    change traceCost c ≤ 7 at cc
    change traceCost b ≤ 5*(cellWords g i).length+1 at cb
    omega
  · rw [ve]
    change Scan l g m₀ (i+1) (closeSection.fixedEval (readings pub) y)
    have regKeep (r : Reg) (hr : r.val ≤ 34) : y.reg r = z.reg r :=
      ur r (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    have regs31 := (regKeep 31 (by decide)).trans h.cells
    have regs32 := (regKeep 32 (by decide)).trans h.payload
    have regs33 := (regKeep 33 (by decide)).trans h.left
    have regs34 := (regKeep 34 (by decide)).trans h.right
    constructor <;>
      simp [closeSection,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
        regs31,regs32,regs33,regs34,u35,u36,u37,u38,u39,u63,u52,Nat.mul_succ,Nat.add_assoc,
        Layout.image,write,mem,d,xs]

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleDirectoryRun
section
/-! # Complete stable six-word bundle publication from the live marker ranks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports CellPacketGeometry

private theorem loop_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (g : ℕ → List BundleHeader) (m₀ : ℕ → ℕ) {width : ℕ}
    (fit : l.Fits w width) (secs : l.Sections g width m₀) (total : «prefix» g l.cells = l.bundles)
    (i : ℕ) (hi : i ≤ l.cells) (s : RoutingISA.Bank w) (m : Memory w) (h : Scan l g m₀ i (.ofWords s m)) :
    BoundedRun pub mac (.whileLt 38 31 cellStep) s m
      (16*(l.cells-i)+30*(l.bundles-«prefix» g i)+1) (Scan l g m₀ l.cells) := by
  by_cases eqn : i = l.cells
  · subst i
    simp only [total,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
    exact ⟨_,s,m,.whileDone (show ¬(s 38).val < (s 31).val by
      change ¬ (NatState.ofWords s m).reg 38 < (NatState.ofWords s m).reg 31
      rw [h.cell,h.cells]; omega),le_rfl,h⟩
  · have lt : i < l.cells := by omega
    obtain ⟨a,t,mt,first,ca,ht⟩ := cell_run pub mac s m l g m₀ fit secs total lt h
    obtain ⟨b,u,mu,tail,cb,hu⟩ := loop_run pub mac l g m₀ fit secs total (i+1) lt t mt ht
    refine ⟨_,u,mu,.whileStep (show (s 38).val < (s 31).val by
      change (NatState.ofWords s m).reg 38 < (NatState.ofWords s m).reg 31
      rwa [h.cell,h.cells]) first tail,?_,hu⟩
    change 1+traceCost (a++b) ≤ _
    rw [show traceCost (a++b) = traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]
    have hmax := prefix_mono g (show i+1 ≤ l.cells from lt)
    rw [total,prefix_succ] at hmax
    rw [prefix_succ] at cb
    have widthWords : (cellWords g i).length = 6*(g i).length := fields_length _
    rw [widthWords] at ca
    omega
termination_by l.cells-i

/-- Running the native producer writes the entire compact table and every cell's
first/past pair in linear time in the actual number of cells and bundles. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : RoutingISA.Bank w) (m : Memory w) (l : Layout) (g : ℕ → List BundleHeader) {width : ℕ}
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w width)
    (secs : l.Sections g width (readings m)) (total : «prefix» g l.cells = l.bundles) :
    BoundedRun pub mac program s m (setup.slots+16*l.cells+30*l.bundles+1)
      (fun z => z.mem = l.image g (readings m) l.cells) := by
  have run := (setup_run pub mac s m l g loaded fit).seq (fun t mt ht =>
    loop_run pub mac l g (readings m) fit secs total 0 (Nat.zero_le _) t mt ht)
  exact run.mono (by simp [Nat.add_assoc]) (fun _ h => h.mem)

/-- A marker certificate from the geometry circuit supplies every input to the
compact writer, including strictly ordered marker addresses for empty groups. -/
theorem Layout.sections_of_sort (l : Layout) {b : ℕ} (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (rect : l.cells+6*l.bundles+l.cells ≤ 2^b)
    (m : ℕ → ℕ) (banks : l.rank = l.payload+2^b)
    (actual : BundleSort.SectionSpec rect owner header m l.payload) :
    l.Sections (groups owner header) (2^b) m := by
  have left (c : Fin l.cells) :
      l.payload+(2^b+(Markers.start rect c).val) = l.rank+c.val := by simp [Markers.start,banks,Nat.add_assoc]
  have right (c : Fin l.cells) :
      l.payload+(2^b+(Markers.stop rect c).val) = l.stopRank+c.val := by
    simp [Layout.stopRank,Markers.stop,banks,Nat.add_assoc]
  have select (c : Fin l.cells) : BundleSort.selected owner header c = cellWords (groups owner header) c.val :=
    selected_fields owner header c
  constructor
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    exact ⟨left c ▸ actual.rankBound (Markers.start rect c),right c ▸ actual.rankBound (Markers.stop rect c)⟩
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    have order := actual.markerOrder c
    rw [left,right] at order
    have e := (actual.cell c).1
    simp only [sectionRange,left,right,select] at e
    change l.payload+m (l.rank+c.val)+1+(cellWords (groups owner header) c.val).length =
      l.payload+m (l.stopRank+c.val)
    omega
  · intro i hi
    let c : Fin l.cells := ⟨i,hi⟩
    simpa only [sectionRange,left,select,Layout.start] using (actual.cell c).2

/-- Actual per-cell table with ordinals into the global compact row array, and the
exact original header order inside each cell, for one execution of the native code. -/
theorem publish_sort {w b : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : RoutingISA.Bank w) (m : Memory w) (l : Layout) (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (rect : l.cells+6*l.bundles+l.cells ≤ 2^b)
    (loaded : l.loaded (pub 0).val (readings m)) (fit : l.Fits w (2^b))
    (banks : l.rank = l.payload+2^b) (sort : BundleSort.SectionSpec rect owner header (readings m) l.payload) :
    let g := groups owner header
    BoundedRun pub mac program s m (setup.slots+16*l.cells+30*l.bundles+1) (fun z =>
      z.mem = l.image g (readings m) l.cells ∧ ∀ c : Fin l.cells,
        WordsAt z.mem (l.ranges+2*c.val) [«prefix» g c.val,«prefix» g (c.val+1)] ∧
        WordsAt z.mem (l.output+6*«prefix» g c.val) (BundleSort.selected owner header c)) := by
  intro g
  have total := prefix_groups owner header
  apply (program_runs pub mac s m l g loaded fit (l.sections_of_sort owner header rect _ banks sort) total).mono le_rfl
  intro z he
  refine ⟨he,fun c => ?_⟩
  rw [he,selected_fields]
  exact l.image_cell g (readings m) total fit.rangesOutput _ le_rfl c.val c.isLt

private theorem header_words_at (m : ℕ → ℕ) (base : ℕ) (hs : List BundleHeader)
    (h : WordsAt m base (hs.flatMap BundleHeader.words)) (i : Fin hs.length) :
    WordsAt m (base+6*i.val) hs[i.val].words := by
  have e : hs.take i.val ++ hs[i.val] :: hs.drop (i.val+1) = hs := by
    rw [←List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  have he := congrArg (List.flatMap BundleHeader.words) e
  simp only [List.flatMap_append,List.flatMap_cons] at he
  have a : WordsAt m base ((hs.take i.val).flatMap BundleHeader.words ++
      (hs[i.val].words ++ (hs.drop (i.val+1)).flatMap BundleHeader.words)) := he ▸ h
  have result := a.right.left
  rw [fields_length,List.length_take,Nat.min_eq_left i.isLt.le] at result
  exact result

/-- Dereferencing any reached local ordinal recovers the six scalar operands of
its unique original source. The same source equivalence enumerates every retained
bundle across all cells, including when two bundle headers have identical values. -/
theorem Layout.image_header (l : Layout) (owner : Fin l.bundles → Fin l.cells)
    (header : Fin l.bundles → BundleHeader) (m : ℕ → ℕ)
    (sep : apart l.ranges (2*l.cells) l.output (6*l.bundles))
    (c : Fin l.cells) (j : Fin (sourceRows owner c.val).length) :
    let g := groups owner header
    WordsAt (l.image g m l.cells) (l.output+6*(«prefix» g c.val+j.val))
      (header (sourceEquiv owner ⟨c,j⟩)).words := by
  intro g
  have hg := (l.image_cell g m (prefix_groups owner header) sep l.cells le_rfl c.val c.isLt).2
  let i : Fin (g c.val).length := ⟨j.val,by simp [g,groups]⟩
  have row := header_words_at _ _ (g c.val) hg i
  have value : (g c.val)[i.val] = header (sourceEquiv owner ⟨c,j⟩) := groups_get owner header c j
  simpa [value,i,Nat.mul_add,Nat.add_assoc] using row

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentNormalize
section
/-! # Coalescing compatible fragments in one physical site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical

/-- Site-local action of one sparse predecessor record on the already compacted suffix. -/
def prependRun (p : Interval) : List Interval → List Interval
  | [] => [p]
  | q::qs => if p.oldStart+p.width = q.oldStart ∧ p.source.map (·+p.width) = q.source then
      ⟨p.oldStart,p.width+q.width,p.source⟩ :: qs else p::q::qs

/-- Chronological interval list obtained by merging only adjacent continuing words. -/
def localRuns (xs : List Interval) := xs.foldr prependRun []

variable {old next : ℕ} (read : Fin old → Option (Fin next))

/-- Joining two continuing descriptors retains their entire partial lane map. -/
private theorem join_good {p q : Interval} (pg : Good read p) (qg : Good read q)
    (atNext : p.oldStart+p.width = q.oldStart) (src : p.source.map (·+p.width) = q.source) :
    Good read ⟨p.oldStart,p.width+q.width,p.source⟩ := by
  intro i hi k hval
  change i < p.width+q.width at hi
  change k.val = p.oldStart+i at hval
  by_cases pre : i < p.width
  · exact pg i pre k hval
  · have h := qg (i-p.width) (by omega) k (by omega)
    change (read k).map Fin.val = p.source.map (·+i)
    rw [←src] at h
    cases a : p.source <;> simp only [a,Option.map_none,Option.map_some] at h ⊢
    · exact h
    · exact h.trans (congrArg some (by omega))

private structure Maximal (k : ℕ) (runs : List Interval) : Prop where
  tiles : Partition old k runs
  positive : ∀ p ∈ runs, 0 < p.width
  good : ∀ p ∈ runs, Good read p
  separate : runs.IsChain (fun p q => label p ≠ label q)

private theorem prepend_maximal (p : Interval) (tail : List Interval)
    (room : p.oldStart+p.width ≤ old) (positive : 0 < p.width) (pg : Good read p)
    (h : Maximal read (p.oldStart+p.width) tail) :
    Maximal read p.oldStart (prependRun p tail) := by
  cases tail with
  | nil =>
    exact ⟨⟨rfl,room,h.tiles⟩,by simpa [prependRun] using positive,by simpa [prependRun] using pg,List.isChain_singleton _⟩
  | cons q qs =>
    obtain ⟨loc,qroom,tiled⟩ := h.tiles
    have qw := h.positive q List.mem_cons_self
    have qg := h.good q List.mem_cons_self
    by_cases comp : p.oldStart+p.width=q.oldStart ∧ p.source.map (·+p.width)=q.source
    · rw [prependRun,ite_eq_left comp]
      let r := (⟨p.oldStart,p.width+q.width,p.source⟩ : Interval)
      have endEq : r.oldStart+r.width = q.oldStart+q.width := by dsimp [r]; omega
      have rg := join_good read pg qg comp.1 comp.2
      have labelEq : label r = label q := (label_eq_iff p q loc).2 comp.2
      refine ⟨⟨rfl,endEq ▸ qroom,endEq ▸ tiled⟩,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · change 0 < p.width+q.width; omega
        · exact h.positive z (List.mem_cons_of_mem q hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact rg
        · exact h.good z (List.mem_cons_of_mem q hz)
      · cases qs with
        | nil => exact List.isChain_singleton _
        | cons a rest =>
          have chain := List.isChain_cons_cons.mp h.separate
          exact List.isChain_cons_cons.mpr ⟨labelEq ▸ chain.1,chain.2⟩
    · rw [prependRun,ite_eq_right comp]
      refine ⟨⟨rfl,room,h.tiles⟩,?_,?_,List.isChain_cons_cons.mpr ⟨?_,h.separate⟩⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact positive
        · exact h.positive z hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact pg
        · exact h.good z hz
      · exact fun eqn => comp ⟨loc.symm,(label_eq_iff p q loc).mp eqn⟩

private theorem normalize_maximal (xs : List Interval) (k : ℕ) (tiles : Partition old k xs)
    (positive : ∀ p ∈ xs, 0<p.width) (good : ∀ p ∈ xs, Good read p) :
    Maximal read k (localRuns xs) := by
  induction xs generalizing k with
  | nil => exact ⟨tiles,by simp [localRuns],by simp [localRuns],List.isChain_nil⟩
  | cons p ps ih =>
    obtain ⟨loc,room,rest⟩ := tiles
    subst k
    exact prepend_maximal read p (localRuns ps) room (positive p List.mem_cons_self) (good p List.mem_cons_self)
      (ih _ rest (fun q hq => positive q (List.mem_cons_of_mem p hq)) (fun q hq => good q (List.mem_cons_of_mem p hq)))

/-- The site-local sparse merge returns exactly the canonical ordered zero and equality intervals. -/
theorem localRuns_eq (xs : List Interval) (tiles : Partition old 0 xs)
    (positive : ∀ p ∈ xs, 0 < p.width) (good : ∀ p ∈ xs, Good read p) :
    localRuns xs = intervals read := by
  have h := normalize_maximal read xs 0 tiles positive good
  exact canonical_of_partition read _ h.tiles h.positive h.good h.separate

/-- Dropping width-zero reservations preserves the exact starting positions and coverage.
This includes a zero-size predecessor and any number of consecutive empty slots. -/
theorem Partition.filter_positive (xs : List Interval) (k : ℕ) (h : Partition old k xs) :
    Partition old k (xs.filter fun p => decide (0<p.width)) := by
  induction xs generalizing k with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨loc,room,rest⟩ := h
    by_cases pos : 0<p.width
    · simp only [List.filter_cons,decide_eq_true pos,ite_true]
      exact ⟨loc,room,ih _ rest⟩
    · have eqn : p.oldStart+p.width=k := by omega
      simp only [List.filter_cons,decide_eq_false pos,Bool.false_eq_true,ite_false]
      exact eqn ▸ ih _ rest

/-- For an unfiltered physical directory, first remove the empty slots. The positive
fragments then merge to the canonical rows even if two continuations surrounded empty slots. -/
theorem filter_localRuns_eq (xs : List Interval) (tiles : Partition old 0 xs)
    (good : ∀ p ∈ xs, Good read p) : localRuns (xs.filter (fun p => decide (0<p.width))) = intervals read :=
  localRuns_eq read _ (Partition.filter_positive _ _ tiles)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (fun p h => good p (List.mem_filter.mp h).1)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentProjection
section
/-! # Site projections of the sorted exterior sewing stream

The chronological merge never crosses an owner boundary. For a stream sorted
by site, retaining one site's merged intervals gives exactly the local merge
of its input intervals, including the case of an absent owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

/-- The intervals belonging to one owner, in their original order. -/
def siteRuns (v : ℕ) (L : List Parsed) : List Interval :=
  L.filterMap (fun x => if x.site = v then some x.run else none)

private theorem siteRuns_cons (v : ℕ) (a : Parsed) (L : List Parsed) :
    siteRuns v (a::L) = if a.site = v then a.run :: siteRuns v L else siteRuns v L := by
  by_cases h : a.site = v <;> simp [siteRuns,h]

private theorem siteRuns_empty (v : ℕ) (L : List Parsed) (absent : ∀ a ∈ L, a.site ≠ v) :
    siteRuns v L = [] := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [siteRuns_cons,ite_eq_right (absent a List.mem_cons_self)]
    exact ih fun b hb => absent b (List.mem_cons_of_mem a hb)

private theorem prepend_sites (a : Parsed) (L : List Parsed) :
    List.Sublist ((prepend a L).map Parsed.site) (a.site :: L.map Parsed.site) := by
  cases L with
  | nil => simp [prepend]
  | cons b L =>
    by_cases h : a.compatible b
    · simp only [prepend,ite_eq_left h,List.map_cons,Parsed.join]
      exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
    · simp [prepend,h]

private theorem coalesce_sites (L : List Parsed) :
    List.Sublist ((coalesce L).map Parsed.site) (L.map Parsed.site) := by
  induction L with
  | nil => exact List.Sublist.refl _
  | cons a L ih => exact (prepend_sites a (coalesce L)).trans (ih.cons_cons a.site)

private theorem project_prepend (v : ℕ) (a : Parsed) (L : List Parsed)
    (sorted : (a::L).Pairwise (fun x y => x.site ≤ y.site)) :
    siteRuns v (prepend a L) =
      if a.site = v then prependRun a.run (siteRuns v L) else siteRuns v L := by
  cases L with
  | nil =>
    by_cases ha : a.site = v <;> simp [siteRuns,prepend,prependRun,ha]
  | cons b L =>
    by_cases ha : a.site = v
    · by_cases hb : b.site = v
      · by_cases h : a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source
        · have hc : a.compatible b := ⟨ha.trans hb.symm,h⟩
          simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb,prependRun,h]
        · have hc : ¬ a.compatible b := fun hab => h hab.2
          simp [prepend,hc,siteRuns_cons,ha,hb,prependRun,h]
      · have ab : a.site ≠ b.site := fun eq => hb (eq.symm.trans ha)
        have hc : ¬ a.compatible b := fun h => ab h.1
        have lt : v < b.site := lt_of_le_of_ne (ha ▸ (List.pairwise_cons.mp sorted).1 b List.mem_cons_self) (Ne.symm hb)
        have absent : siteRuns v (b::L) = [] := by
          apply siteRuns_empty
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact (lt.trans_le ((List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 x hx)).ne'
        rw [prepend,ite_eq_right hc,siteRuns_cons,ite_eq_left ha,absent,ite_eq_left ha,prependRun]
    · by_cases hc : a.compatible b
      · have hb : b.site ≠ v := fun eq => ha (hc.1.trans eq)
        simp [prepend,hc,siteRuns_cons,Parsed.join,ha,hb]
      · simp [prepend,hc,siteRuns_cons,ha]

/-- Projecting the coalesced owner-sorted stream gives the independently
coalesced interval list of each owner. -/
theorem project_coalesce (v : ℕ) (L : List Parsed)
    (sorted : L.Pairwise (fun a b => a.site ≤ b.site)) :
    siteRuns v (coalesce L) = localRuns (siteRuns v L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hs : (a :: coalesce L).Pairwise (fun x y => x.site ≤ y.site) := by
      apply (List.pairwise_map (R := (· ≤ ·))).mp
      exact (List.pairwise_map.mpr sorted).sublist ((coalesce_sites L).cons_cons a.site)
    change siteRuns v (prepend a (coalesce L)) = _
    rw [project_prepend v a _ hs,ih (List.pairwise_cons.mp sorted).2,siteRuns_cons]
    by_cases ha : a.site = v <;> simp [ha,localRuns]

/-- Restricting the physical sparse merge to one site returns the exact canonical
zero and equality rows for its actual partial lane map, in increasing endpoint order. -/
theorem coalesce_intervals {old next : ℕ} (v : ℕ) (L : List Parsed) (read : Fin old → Option (Fin next))
    (sorted : L.Pairwise (fun a b => a.site ≤ b.site)) (tiles : Partition old 0 (siteRuns v L))
    (positive : ∀ p ∈ siteRuns v L, 0 < p.width) (good : ∀ p ∈ siteRuns v L, Good read p) :
    siteRuns v (coalesce L) = intervals read :=
  (project_coalesce v L sorted).trans (localRuns_eq read _ tiles positive good)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentSortPartition
section
/-! # Recovering each site's chronological interval partition after the sparse sort

Input slots may be interleaved arbitrarily across or within sites, and may include
zero-width reservations. If their descriptors form the site's genuine partition up to a
permutation, the ordered positive output is exactly that partition with empty rows removed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

variable {n w old next k : ℕ}

private theorem starts_from (runs : List Interval) (tiles : Partition old k runs) :
    ∀ p ∈ runs, k ≤ p.oldStart := by
  induction runs generalizing k with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨atStart,_,tail⟩ := tiles
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact atStart.ge
    · exact atStart.ge.trans ((Nat.le_add_right ..).trans (ih tail _ hp))

private theorem partition_order (runs : List Interval) (tiles : Partition old k runs)
    (positive : ∀ p ∈ runs, 0 < p.width) : runs.Pairwise (fun a b => a.oldStart < b.oldStart) := by
  induction runs generalizing k with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    have tail := tiles.2.2
    apply List.pairwise_cons.mpr
    refine ⟨fun b hb => ?_, ih tail (fun p hp => positive p (List.mem_cons_of_mem a hp))⟩
    exact (Nat.lt_add_of_pos_right (positive a List.mem_cons_self)).trans_le (starts_from rest tail b hb)

private theorem positive_projection (v : ℕ) (xs : List Parsed) :
    siteRuns v (xs.filter (fun p => decide (0 < p.run.width))) =
      (siteRuns v xs).filter (fun r => decide (0 < r.width)) := by
  unfold siteRuns
  rw [List.filterMap_filter,List.filter_filterMap]
  apply congrArg (fun f => xs.filterMap f)
  funext p
  by_cases hs : p.site = v <;> by_cases hp : 0 < p.run.width <;> simp [hs,hp,Option.filter]

/-- Sorted input fragments are ordered by owner and by predecessor offset within each owner. -/
theorem Sorted.siteOrder {x y : Pin n w → Bool} (h : Sorted x y) :
    (list y).Pairwise (fun a b => a.site ≤ b.site) :=
  h.ordered.imp (by intro a b hab; unfold Parsed.before at hab; omega)

private theorem projected_order {xs : List Parsed} (h : xs.Pairwise Parsed.before) (v : ℕ) :
    (siteRuns v xs).Pairwise (fun a b => a.oldStart ≤ b.oldStart) := by
  apply List.pairwise_filterMap.mpr
  apply h.imp
  intro a b hab r hr s hs
  by_cases ha : a.site = v
  · by_cases hb : b.site = v
    · simp only [ha,hb,ite_true,Option.some.injEq] at hr hs
      subst r; subst s
      unfold Parsed.before at hab
      omega
    · simp [hb] at hs
  · simp [ha] at hr

/-- The site's sorted records reproduce its exact ordered, positive-width partition.
The supplied physical roster can contain empty descriptors anywhere. -/
theorem Sorted.siteRuns_eq {x y : Pin n w → Bool} (h : Sorted x y) (v : ℕ) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old k roster) :
    siteRuns v (list y) = roster.filter (fun r => decide (0 < r.width)) := by
  let keep := fun r : Interval => decide (0 < r.width)
  let out := roster.filter keep
  have perm : (siteRuns v (list y)).Perm out := by
    have mapped := h.perm.filterMap (fun p => if p.site = v then some p.run else none)
    change (siteRuns v (list y)).Perm (siteRuns v _) at mapped
    rw [positive_projection] at mapped
    exact mapped.trans (rows.filter keep)
  have strict : out.Pairwise (fun a b => a.oldStart < b.oldStart) :=
    partition_order out (Partition.filter_positive roster k tiles)
      (fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2)
  have inject := List.inj_on_of_nodup_map (f := Interval.oldStart)
    (List.pairwise_map.mpr (strict.imp (fun a => a.ne)))
  apply perm.eq_of_pairwise _ (projected_order h.ordered v) (strict.imp (fun a => a.le))
  intro a b ha hb hab hba
  exact inject (perm.subset ha) hb (le_antisymm hab hba)

/-- The coalesced physical sort returns precisely the canonical exterior intervals of
the actual lane map. It suffices to specify each owner's sparse raw roster up to permutation. -/
theorem Sorted.coalesced_siteRuns {x y : Pin n w → Bool} (h : Sorted x y)
    (v : ℕ) (read : Fin old → Option (Fin next)) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old 0 roster)
    (good : ∀ p ∈ roster, Good read p) : siteRuns v (coalesce (list y)) = intervals read := by
  rw [project_coalesce _ _ h.siteOrder,h.siteRuns_eq v roster rows tiles]
  exact filter_localRuns_eq read roster tiles good

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentJoin
section
/-! # Joining the physical retained-wire and exterior-port fragment lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing VPVNP.VerifierNetwork

variable {σ : Type} [Fintype σ] {n m w : ℕ}
variable (left : Frame σ (Pin n w)) (right : Frame σ (Pin m w))

private def selectJoined (p : Pin (n+m) w) : Pin n w ⊕ Pin m w :=
  Fin.addCases (fun i => Sum.inl (i,p.2)) (fun j => Sum.inr (j,p.2)) p.1

/-- The complete physical operand list has the wire rectangle followed by the retained
port rectangle, with a common input valuation and exactly the sum of their gate counts. -/
noncomputable def joinFrame : Frame σ (Pin (n+m) w) := (parallelFrame left right).select selectJoined

theorem joinFrame_size : (joinFrame left right).size = left.size + right.size := by simp [joinFrame]

private def row {a : ℕ} (x : Pin a w → Bool) (i : Fin a) := if active x i then some (parse x i) else none

/-- The raw parser visits both real arrays without adding or dropping any enabled rows. -/
theorem joinFrame_list (x : σ → Bool) :
    list ((joinFrame left right).eval x) = list (left.eval x) ++ list (right.eval x) := by
  let z := (joinFrame left right).eval x
  have l (i : Fin n) (c : Column w) : z (Fin.castAdd m i,c) = left.eval x (i,c) := by
    simp [z,joinFrame,selectJoined]
  have r (i : Fin m) (c : Column w) : z (Fin.natAdd n i,c) = right.eval x (i,c) := by
    simp [z,joinFrame,selectJoined]
  have leftRow (i : Fin n) : row z (Fin.castAdd m i) = row (left.eval x) i := by
    unfold row active parse
    simp only [l]
  have rightRow (i : Fin m) : row z (Fin.natAdd n i) = row (right.eval x) i := by
    unfold row active parse
    simp only [r]
  change (List.finRange (n+m)).filterMap (row z) = (List.finRange n).filterMap (row (left.eval x)) ++
    (List.finRange m).filterMap (row (right.eval x))
  have indices : List.finRange (n+m) = (List.finRange n).map (Fin.castAdd m) ++ (List.finRange m).map (Fin.natAdd n) := by
    rw [← List.ofFn_id,List.ofFn_add,List.ofFn_eq_map,List.ofFn_eq_map]
    rfl
  rw [indices,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  exact congrArg₂ (·++·) (congrArg (List.filterMap · (List.finRange n)) (funext leftRow))
    (congrArg (List.filterMap · (List.finRange m)) (funext rightRow))

/-- Filtering the common gate list to a real host commutes with the two physical passes. -/
theorem joinFrame_siteRuns (x : σ → Bool) (v : ℕ) :
    siteRuns v (list ((joinFrame left right).eval x)) =
      siteRuns v (list (left.eval x)) ++ siteRuns v (list (right.eval x)) := by
  simp only [joinFrame_list,siteRuns,List.filterMap_append]

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentPairSpec
section
/-! # Two-fragment boundary of the sparse coalescing circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

/-- Decode a candidate slot when it is enabled. -/
def read {w : ℕ} (x : Column w → Bool) : Option Parsed := if x (.inl false) then some (parseRow x) else none

/-- The two exclusive ends of a true descriptor fit the public address width. -/
def Parsed.Fits (w : ℕ) (a : Parsed) : Prop :=
  a.run.oldStart+a.run.width < 2^w ∧ ∀ j, a.run.source = some j → j+a.run.width < 2^w

/-- The endpoints of a joined descriptor are those of its last fragment. -/
theorem Parsed.join_fits {a b : Parsed} (same : a.compatible b) {w : ℕ} (hb : b.Fits w) : (a.join b).Fits w := by
  obtain ⟨_,old,source⟩ := same
  constructor
  · change a.run.oldStart + (a.run.width+b.run.width) < _
    rw [←Nat.add_assoc,old]
    exact hb.1
  · intro j h
    change a.run.source = some j at h
    rw [h,Option.map_some] at source
    exact (Nat.add_assoc j a.run.width b.run.width).symm ▸ hb.2 _ source.symm

/-- The pair update moves a coalesced right-hand run to its true leftmost slot. -/
def absorb (a b : Option Parsed) : Option Parsed × Option Parsed :=
  match a,b with
  | some p,some q => if p.compatible q then (some (p.join q),none) else (a,b)
  | _,_ => (a,b)

/-- Correct observable rows of one pair frame, on every physical in-bounds input. -/
def PairSpec {w : ℕ} (p : Frame (Bool × Column w) (Bool × Column w)) : Prop :=
  ∀ x, (∀ b : Bool, ∀ a ∈ read (fun j => x (b,j)), a.Fits w) →
    let l := read (fun j => x (false,j))
    let r := read (fun j => x (true,j))
    (read (fun j => p.eval x (false,j)),read (fun j => p.eval x (true,j))) = absorb l r

/-- Every maximal run produced by the sparse fold fits when its original fragments fit. -/
theorem coalesce_fits {xs : List Parsed} {w : ℕ} (h : ∀ r ∈ xs, r.Fits w) : ∀ r ∈ coalesce xs, r.Fits w := by
  induction xs with
  | nil => simp [coalesce]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    change ∀ r ∈ prepend a (coalesce xs), r.Fits w
    generalize eqn : coalesce xs = bs at ht ⊢
    cases bs with
    | nil => simpa only [prepend,List.mem_singleton,forall_eq] using ha
    | cons b bs =>
      by_cases e : a.compatible b
      · simp only [prepend,ite_eq_left e,List.mem_cons,forall_eq_or_imp]
        exact ⟨Parsed.join_fits e (ht b (List.mem_cons_self ..)),fun r hr => ht r (List.mem_cons_of_mem _ hr)⟩
      · simpa only [prepend,ite_eq_right e,List.mem_cons,forall_eq_or_imp] using And.intro ha ht

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end
