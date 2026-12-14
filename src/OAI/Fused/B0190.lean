-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0172
import OAI.Fused.B0142
import Mathlib.GroupTheory.Perm.Fin
import OAI.Fused.B0140
import OAI.Fused.B0167
import OAI.Fused.B0079x0
import OAI.Fused.B0183

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecordExtract
section
/-! # Reading the canonical old record from an induced patch

The vertex slots are the patch in increasing order of its certified names.
The actual wire determines its two numbered ports, and both are paired in
the record precisely when both endpoint vertices are in the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)

/-- The original oriented dart, read from the vertex slot and port number. -/
def actual (p : PatchDart (fun i => M.typeAt (old i))) : E × Bool :=
  ((M.num _).symm p.2).val

theorem actual_owner (p : PatchDart (fun i => M.typeAt (old i))) :
    M.graph.vertex (actual M old p).1 (actual M old p).2 = old p.1 :=
  ((M.num _).symm p.2).property

theorem actual_injective : Function.Injective (actual M old) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hij := old.injective (((actual_owner M old ⟨i,u⟩).symm.trans
    (congrArg (fun p : E × Bool => M.graph.vertex p.1 p.2) h)).trans (actual_owner M old ⟨j,v⟩))
  change i = j at hij
  subst j
  exact congrArg (Sigma.mk i) ((M.num _).symm.injective (Subtype.ext h))

/-- The dart at an endpoint in the patch has one and only one valid slot. -/
theorem actual_range (p : E × Bool) :
    (∃ q, actual M old q = p) ↔ ∃ i, old i = M.graph.vertex p.1 p.2 := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨q.1, (actual_owner M old q).symm⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i, M.num _ ⟨p,hi.symm⟩⟩, congrArg Subtype.val ((M.num _).symm_apply_apply _)⟩

/-- Retain the actual other port if it belongs to the patch. Otherwise this
port is a boundary stub, represented by a fixed point. -/
def partner (p : PatchDart (fun i => M.typeAt (old i))) : PatchDart (fun i => M.typeAt (old i)) :=
  if h : ∃ q, actual M old q = cross (actual M old p) then h.choose else p

theorem partner_of_internal {p q : PatchDart (fun i => M.typeAt (old i))}
    (h : actual M old q = cross (actual M old p)) : partner M old p = q := by
  have he : ∃ q, actual M old q = cross (actual M old p) := ⟨q,h⟩
  exact (dite_eq_left he).trans (actual_injective M old (he.choose_spec.trans h.symm))

omit [Fintype E] in
private theorem cross_twice (p : E × Bool) : cross (cross p) = p := by
  rcases p with ⟨e,(_|_)⟩ <;> rfl

omit [Fintype E] in
private theorem cross_ne (p : E × Bool) : cross p ≠ p := by
  rcases p with ⟨e,(_|_)⟩ <;> exact fun h => Bool.noConfusion (congrArg Prod.snd h)

theorem partner_fixed_iff (p : PatchDart (fun i => M.typeAt (old i))) :
    partner M old p = p ↔ ¬ ∃ q, actual M old q = cross (actual M old p) := by
  constructor
  · rintro hf ⟨q,hq⟩
    have he := hf.symm.trans (partner_of_internal M old hq)
    exact cross_ne _ (hq.symm.trans (congrArg _ he.symm))
  · exact fun h => dite_eq_right h

theorem actual_partner {p : PatchDart (fun i => M.typeAt (old i))} (hp : partner M old p ≠ p) :
    actual M old (partner M old p) = cross (actual M old p) := by
  obtain ⟨q,hq⟩ := not_not.mp (mt (partner_fixed_iff M old p).mpr hp)
  rw [partner_of_internal M old hq, hq]

theorem partner_involutive : Function.Involutive (partner M old) := by
  intro p
  by_cases hf : partner M old p = p
  · rw [hf,hf]
  · exact partner_of_internal M old (by rw [actual_partner M old hf, cross_twice])

/-- Restriction to the indicated injection of vertex slots. -/
def ofSlots (label : V → A) (hn : 0 < n) (hk : n ≤ K) : PatchRecord K A where
  shape := {
    size := ⟨n,Nat.lt_succ_of_le hk⟩
    positive := hn
    typeAt i := M.typeAt (old i)
    opposite := (partner_involutive M old).toPerm _
    involutive := partner_involutive M old
    direction := by
      intro p hp
      exact congrArg Prod.snd (actual_partner M old hp) }
  label i := label (old i)

/-- List a patch in increasing order of its distinct old vertex names. -/
def slotOrder (P : Finset V) (name : V ↪ ℕ) : Fin P.card ≃ ↥P :=
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).toEquiv

omit [Fintype V] [DecidableEq V] in
theorem slotOrder_strict (P : Finset V) (name : V ↪ ℕ) :
    StrictMono (fun i => name ((slotOrder P name i).val)) := by
  let : LinearOrder ↥P := LinearOrder.lift' (fun v : P => name v) (name.injective.comp Subtype.val_injective)
  exact (Fintype.orderIsoFinOfCardEq ↥P (Fintype.card_coe _)).strictMono

/-- The canonical injection of old vertices indexed by their record slots. -/
def slots (P : Finset V) (name : V ↪ ℕ) : Fin P.card ↪ V :=
  (slotOrder P name).toEmbedding.trans (Function.Embedding.subtype _)

omit [Fintype V] [DecidableEq V] in
theorem mem_slots_iff (P : Finset V) (name : V ↪ ℕ) (x : V) :
    (∃ i, slots P name i = x) ↔ x ∈ P := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (slotOrder P name i).property
  · intro h
    exact ⟨(slotOrder P name).symm ⟨x,h⟩, congrArg Subtype.val ((slotOrder P name).apply_symm_apply _)⟩

/-- Extracting a record retains the complete labels on the sorted slots. -/
def extract (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    PatchRecord K A :=
  ofSlots M (slots P name) label (Finset.card_pos.mpr hn) hk

/-- Opposite ports are paired inside the record exactly on internal wires. -/
theorem extract_stub_iff (label : V → A) (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty)
    (hk : P.card ≤ K) (p : (extract M label P name hn hk).shape.Dart) :
    (extract M label P name hn hk).shape.opposite p = p ↔
      M.graph.vertex (actual M (slots P name) p).1 (!(actual M (slots P name) p).2) ∉ P := by
  exact (partner_fixed_iff M (slots P name) p).trans (not_congr
    ((actual_range M (slots P name) _).trans (mem_slots_iff P name _)))

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementContour
section
/-! # The spanning-tree contour of a single numbered record

The vertex rotation reads the recorded slot numbers cyclically. Kruskal considers
internal wires in lexicographic order of their tail darts. On a connected record,
crossing just the retained wires and then turning gives one orbit on all darts.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The internal connectivity test of a record, on its numbered vertices. -/
abbrev InternallyConnected :=
  (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Connected

/-- Advance by one numbered port, wrapping around that vertex. -/
def contourTurn : Perm R.Dart := Equiv.sigmaCongrRight fun v => finRotate (R.typeAt v).degree.val

private theorem rotate_sameCycle {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    cases n with
    | zero => exact (show a = b by apply Fin.ext; omega).sameCycle _
    | succ n => exact isCycle_finRotate.sameCycle (by simp) (by simp)

theorem contourTurn_sameCycle (x y : R.Dart) : R.contourTurn.SameCycle x y ↔ x.1 = y.1 := by
  constructor
  · exact fun h => sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm R.Vertex))
      (j := Sigma.fst) (fun _ => rfl) h)
  · rcases x with ⟨v, a⟩
    rintro rfl
    exact semiconj_perm_sameCycle (j := Sigma.mk _) (fun _ => rfl) (rotate_sameCycle a _)

/-- The vertex index precedes the slot index when comparing numbered darts. -/
abbrev dartOrder : LinearOrder R.Dart := inferInstanceAs (LinearOrder (Lex R.Dart))

/-- Each internal wire occurs once, represented by its outgoing dart. -/
def contourPairs : List (R.Dart × R.Dart) :=
  let darts := (Finset.univ : Finset (Lex R.Dart)).filter fun x =>
    R.opposite (ofLex x) ≠ ofLex x ∧ (ofLex x).side = false
  (darts.sort (· ≤ ·)).map fun x => (ofLex x, R.opposite (ofLex x))

@[simp] theorem mem_contourPairs {x y : R.Dart} : (x,y) ∈ R.contourPairs ↔
    R.opposite x ≠ x ∧ x.side = false ∧ R.opposite x = y := by
  unfold contourPairs
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨e, ⟨hne, hside⟩, rfl, rfl⟩
    exact ⟨hne, hside, rfl⟩
  · rintro ⟨h, hd, rfl⟩
    exact ⟨toLex x, ⟨h, hd⟩, rfl, rfl⟩

/-- The retained internal wires, in deterministic record order. -/
def contourForest : List (R.Dart × R.Dart) :=
  forestEdges (SameCycle.setoid R.contourTurn) R.contourPairs

/-- The positive boundary walk crosses a retained wire and then turns at the vertex. -/
def contourPerm : Perm R.Dart := R.contourTurn * swaps R.contourForest

private theorem joins_wire {D : Type*} (s : Setoid D) (l : List (D × D)) {x y : D}
    (h : (x, y) ∈ l) : joins s l x y := by
  induction l generalizing s with
  | nil => simp at h
  | cons ab l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_joins (glue s x y) l (glue_pair s x y)
    · exact ih _ h

/-- Each component of the graph of all internal wires is a single orbit
for the contour of the retained forest, before imposing connectivity. -/
theorem contourPerm_orbits : SameCycle.setoid R.contourPerm =
    joins (SameCycle.setoid R.contourTurn) R.contourPairs := by
  let s := SameCycle.setoid R.contourTurn
  let l := R.contourPairs
  apply setoid_eq_of_card_eq
  · rw [← forestEdges_joins s l]
    exact sameCycle_joins le_rfl _
  · have hCycle := forestEdges_cycles R.contourTurn s le_rfl l
    have hCard := forestEdges_card s l
    rw [cycles_eq_card_classes, cycles_eq_card_classes] at hCycle
    change (Nat.card (Quotient (joins s l)) : ℤ) + (forestEdges s l).length =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) at hCard
    change (Nat.card (Quotient (SameCycle.setoid R.contourPerm)) : ℤ) =
      Nat.card (Quotient (SameCycle.setoid R.contourTurn)) - (forestEdges s l).length at hCycle
    change Nat.card (Quotient (SameCycle.setoid R.contourPerm)) = Nat.card (Quotient (joins s l))
    omega

/-- The entire numbered dart set of a connected record is covered by one orbit. -/
theorem contourPerm_sameCycle (hc : R.InternallyConnected) (x y : R.Dart) :
    R.contourPerm.SameCycle x y := by
  let s := joins (SameCycle.setoid R.contourTurn) R.contourPairs
  have vertex {x y : R.Dart} (h : x.1 = y.1) : s x y :=
    le_joins _ _ ((R.contourTurn_sameCycle x y).2 h)
  have wire (e : R.Wire) : s e.val (R.opposite e.val) :=
    joins_wire _ _ ((mem_contourPairs R).2 ⟨e.property.1, e.property.2, rfl⟩)
  have adj {v w : R.Vertex} (h : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Adj v w) :
      ∃ a b : R.Dart, a.1 = v ∧ b.1 = w ∧ s a b := by
    obtain ⟨_, e, h | h⟩ := h
    · exact ⟨e.val, R.opposite e.val, h.1, h.2, wire e⟩
    · exact ⟨R.opposite e.val, e.val, h.2, h.1, s.symm (wire e)⟩
  have walk {v w : R.Vertex} (p : (PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head).Walk v w) :
      ∀ a b : R.Dart, a.1 = v → b.1 = w → s a b := by
    induction p with
    | nil => exact fun a b h h' => vertex (h.trans h'.symm)
    | cons h p ih =>
      intro a b ha hb
      obtain ⟨u,u',hu,hu',hwire⟩ := adj h
      exact s.trans (vertex (ha.trans hu.symm)) (s.trans hwire (ih u' b hu' hb))
  change SameCycle.setoid R.contourPerm x y
  rw [contourPerm_orbits]
  exact walk (hc.preconnected x.1 y.1).some x y rfl rfl

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementContourWord
section
/-! # Boundary words of numbered patch records

The positive boundary word starts at the lexicographically first stub. A closed
patch starts at its first dart, and a patch with no darts has the empty word.
Reading the fixed darts in traversal order numbers the stubs for replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

/-- The positive orbit based at a dart, including singleton orbits. -/
def contourFrom (x : R.Dart) : List R.Dart :=
  if R.contourPerm x = x then [x] else R.contourPerm.toList x

theorem contourFrom_isBoundary (x : R.Dart) : IsBoundary R.contourPerm (R.contourFrom x) := by
  unfold contourFrom
  split_ifs with hx
  · refine ⟨by simp, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    simpa using hx
  · refine ⟨nodup_toList _ _, ?_⟩
    intro y hy
    rw [formPerm_toList, cycleOf_apply, ite_eq_left (mem_toList_iff.mp hy).1]

@[simp] theorem contourFrom_head (x : R.Dart) : (R.contourFrom x).head? = some x := by
  unfold contourFrom
  split_ifs with h
  · rfl
  · have hx := mem_support.mpr h
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (length_toList_pos_of_mem_support _ _ hx),
      toList_getElem_zero _ _ hx]

theorem mem_contourFrom (hc : R.InternallyConnected) (x y : R.Dart) : y ∈ R.contourFrom x :=
  (R.contourFrom_isBoundary x).mem_of_sameCycle
    (List.mem_of_mem_head? (by simp)) (R.contourPerm_sameCycle hc x y)

/-- The least stub in the recorded order of vertex and slot numbers. -/
def contourAnchor (h : Nonempty R.Stub) : R.Stub :=
  letI := R.dartOrder
  Finset.univ.min' (@Finset.univ_nonempty R.Stub _ h)

theorem contourAnchor_le (h : Nonempty R.Stub) (s : R.Stub) :
    R.dartOrder.le (R.contourAnchor h).val s.val := by
  let := R.dartOrder
  exact Finset.min'_le (Finset.univ : Finset R.Stub) s (Finset.mem_univ s)

/-- Start at the least stub, or at the least dart if every dart is paired. -/
def contourWord : List R.Dart :=
  letI := R.dartOrder
  if hs : Nonempty R.Stub then R.contourFrom (R.contourAnchor hs).val
  else if hd : Nonempty R.Dart then R.contourFrom (Finset.univ.min' (@Finset.univ_nonempty _ _ hd))
  else []

theorem contourWord_isBoundary : IsBoundary R.contourPerm R.contourWord := by
  unfold contourWord
  split_ifs
  · exact R.contourFrom_isBoundary _
  · exact R.contourFrom_isBoundary _
  · exact ⟨by simp, by simp⟩

theorem mem_contourWord (hc : R.InternallyConnected) (x : R.Dart) : x ∈ R.contourWord := by
  unfold contourWord
  split_ifs with hs hd
  · exact R.mem_contourFrom hc _ _
  · exact R.mem_contourFrom hc _ _
  · exact (hd ⟨x⟩).elim

theorem contourWord_head_of_stub (h : Nonempty R.Stub) :
    R.contourWord.head? = some (R.contourAnchor h).val := by
  simpa only [contourWord, dite_eq_left h] using R.contourFrom_head (R.contourAnchor h).val

/-- Retain exactly the stubs, in the order they occur in the boundary word. -/
def contourStubWord : List R.Stub :=
  (R.contourWord.filter fun x => decide (R.opposite x = x)).attachWith _
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)

theorem contourStubWord_values : R.contourStubWord.map Subtype.val =
    R.contourWord.filter (fun x => decide (R.opposite x = x)) := by
  simp [contourStubWord]

theorem contourStubWord_nodup : R.contourStubWord.Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [R.contourStubWord_values]
  exact R.contourWord_isBoundary.nodup.filter _

theorem mem_contourStubWord (hc : R.InternallyConnected) (s : R.Stub) : s ∈ R.contourStubWord := by
  rw [contourStubWord, List.mem_attachWith, List.mem_filter]
  exact ⟨R.mem_contourWord hc _, decide_eq_true s.property⟩

private def contourWordEquiv (hc : R.InternallyConnected) : Fin R.contourStubWord.length ≃ R.Stub :=
  List.Nodup.getEquivOfForallMemList _ R.contourStubWord_nodup (R.mem_contourStubWord hc)

theorem length_contourStubWord (hc : R.InternallyConnected) :
    R.contourStubWord.length = Fintype.card R.Stub := by
  simpa using Fintype.card_congr (R.contourWordEquiv hc)

/-- Number the stubs of a connected record in positive boundary order. -/
def contourStubEquiv (hc : R.InternallyConnected) : Fin (Fintype.card R.Stub) ≃ R.Stub :=
  (finCongr (R.length_contourStubWord hc).symm).trans (R.contourWordEquiv hc)

theorem contourStubWord_eq_ofFn (hc : R.InternallyConnected) :
    R.contourStubWord = List.ofFn (R.contourStubEquiv hc) :=
  (List.ofFn_get _).symm.trans (List.ofFn_congr (R.length_contourStubWord hc) _)

theorem contourWord_filter_eq_ofFn (hc : R.InternallyConnected) :
    R.contourWord.filter (fun x => decide (R.opposite x = x)) =
      List.ofFn (fun i => (R.contourStubEquiv hc i).val) := by
  rw [← R.contourStubWord_values, R.contourStubWord_eq_ofFn hc, List.map_ofFn]
  rfl

theorem contourStubEquiv_first (hc : R.InternallyConnected) (h : Nonempty R.Stub) :
    R.contourStubEquiv hc ⟨0, Fintype.card_pos_iff.mpr h⟩ = R.contourAnchor h := by
  obtain ⟨rest, he⟩ := List.head?_eq_some_iff.mp (R.contourWord_head_of_stub h)
  have hh := congrArg List.head? (R.contourWord_filter_eq_ofFn hc)
  simp only [he, List.filter_cons, (R.contourAnchor h).property, decide_true,
    ite_true, List.head?_cons] at hh
  change some _ = _ at hh
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using Fintype.card_pos_iff.mpr h),
    List.getElem_ofFn] at hh
  exact Subtype.ext (Option.some.inj hh.symm)

/-- When the last stub is designated as the output, its predecessors are the
polygon sites, in boundary order. -/
theorem contourStubWord_eq_prefix_append_last (hc : R.InternallyConnected) {n : ℕ}
    (hcard : Fintype.card R.Stub = n + 1) :
    R.contourStubWord =
      List.ofFn (fun i : Fin n => R.contourStubEquiv hc (i.castSucc.cast hcard.symm)) ++
        [R.contourStubEquiv hc ((Fin.last n).cast hcard.symm)] := by
  rw [R.contourStubWord_eq_ofFn hc, List.ofFn_congr hcard, List.ofFn_succ', List.concat_eq_append]

/-- Removing the output stub leaves the ordered list of polygon sites. -/
theorem contourStubWord_filter_ne_last (hc : R.InternallyConnected) {n : ℕ}
    (hcard : Fintype.card R.Stub = n + 1) :
    R.contourStubWord.filter (fun s => decide (s ≠ R.contourStubEquiv hc ((Fin.last n).cast hcard.symm))) =
      List.ofFn (fun i : Fin n => R.contourStubEquiv hc (i.castSucc.cast hcard.symm)) := by
  rw [R.contourStubWord_eq_prefix_append_last hc hcard, List.filter_append]
  simp

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementContourForest
section
/-! # The forest involution of a numbered patch record

Each retained band pairs two numbered ports of an actual internal wire.
Its two ports contribute one to the drop in the number of vertex cycles.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.PatchShape

variable {K : ℕ} (R : PatchShape K)

private theorem opposite_sq : R.opposite * R.opposite = 1 :=
  Equiv.ext R.involutive

private theorem paired_of_mem_contourForest (ab : R.Dart × R.Dart) (h : ab ∈ R.contourForest) :
    R.opposite ab.1 = ab.2 :=
  ((R.mem_contourPairs).mp ((forestEdges_sublist _ _).subset h)).2.2

/-- The forest crosses a recorded internal wire or fixes the dart. -/
theorem contourForest_sub (x : R.Dart) :
    swaps R.contourForest x = x ∨ swaps R.contourForest x = R.opposite x :=
  PlanarSurgery.swaps_paired_sub R.opposite R.opposite_sq _ R.paired_of_mem_contourForest x

/-- The boundary port names are fixed by the forest involution. -/
@[simp] theorem contourForest_stub (x : R.Stub) : swaps R.contourForest x.val = x.val :=
  (R.contourForest_sub x.val).elim id (fun h => h.trans x.property)

/-- Crossing a retained band twice returns to the original numbered port. -/
theorem contourForest_sq : swaps R.contourForest * swaps R.contourForest = 1 :=
  PlanarSurgery.swaps_paired_sq R.opposite R.opposite_sq _ R.paired_of_mem_contourForest

/-- Every merger of two vertex cycles accounts for both ports of one retained band. -/
theorem contourForest_cycle_cost :
    2 * (cycles R.contourTurn - cycles R.contourPerm) = ((swaps R.contourForest).support.card : ℤ) := by
  have hs := PlanarSurgery.forest_support_card_of_sq R.contourTurn R.contourPairs R.contourForest_sq
  have hc := forestEdges_cycles R.contourTurn (SameCycle.setoid R.contourTurn) le_rfl R.contourPairs
  change (swaps R.contourForest).support.card = 2 * R.contourForest.length at hs
  change cycles R.contourPerm = cycles R.contourTurn - R.contourForest.length at hc
  omega

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarSurgery.PlanarReturnWord
section
/-! # The boundary word of a first-return permutation

Filter the oriented contour word to its named stubs. At every surviving
letter the next surviving letter is the first marked port reached after
a positive step. Rotating the word treats its closing gap in the same way.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarSurgery
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

variable {D S : Type*} [DecidableEq D] [Fintype D]
    (p : Perm D) (j : S ↪ D) (hc : Covers p j)
    (read : D → Option S) (hr : Function.IsPartialInv j read)

include hr in
omit [DecidableEq D] [Fintype D] in
private theorem filter_nodup {w : List D} (hw : w.Nodup) : (w.filterMap read).Nodup :=
  hw.filterMap fun x y s hx hy => ((hr s x).mp hx).symm.trans ((hr s y).mp hy)

include hr in
/-- Along an arc ending at a marked dart, the scan stops at the first
surviving letter. The unscanned suffix closes the cyclic word. -/
private theorem firstStub_arc (s : S) (xs tail : List D)
    (h : IsBoundary p (xs ++ j s :: tail)) :
    firstStub p j hc (xs.headD (j s)) = (xs.filterMap read).headD s := by
  induction xs generalizing tail with
  | nil => simp
  | cons x xs ih =>
    rw [List.headD_cons]
    cases hx : read x with
    | some t =>
      obtain rfl := (hr t x).mp hx
      simp [hx]
    | none =>
      have hnot : x ∉ Set.range j := by
        rintro ⟨t,rfl⟩
        rw [hr.eq] at hx
        contradiction
      have step : p x = xs.headD (j s) := by
        cases xs with
        | nil => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
        | cons y ys => exact (h.turn x List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
      have hturn : IsBoundary p (xs ++ j s :: (tail ++ [x])) := by
        simpa only [List.append_assoc, List.cons_append] using
          IsBoundary.rotate_append (l := [x]) (r := xs ++ j s :: tail) h
      rw [← firstStub_advance p j hc hnot, step, ih _ hturn]
      simp [hx]

variable [Fintype S] [DecidableEq S]

include hr in
omit [DecidableEq S] in
private theorem firstStub_after_head (s : S) (xs : List D) (h : IsBoundary p (j s :: xs)) :
    onStubs p j hc s = (xs.filterMap read).headD s := by
  rw [onStubs_apply]
  cases xs with
  | nil =>
    have hfix : p (j s) = j s := by simpa using h.turn (j s) List.mem_cons_self
    simp [hfix]
  | cons x xs =>
    have step := (h.turn (j s) List.mem_cons_self).trans (List.formPerm_apply_head _ _ _ h.nodup)
    rw [step]
    exact firstStub_arc p j hc read hr s (x::xs) []
      (IsBoundary.rotate_append (l := [j s]) (r := x::xs) h)

include hr in
/-- Reading just the named stubs gives a boundary of the first-return
permutation in the original orientation, including empty and singleton words. -/
theorem onStubs_boundary_of_read {w : List D} (h : IsBoundary p w) :
    IsBoundary (onStubs p j hc) (w.filterMap read) := by
  have hn := filter_nodup j read hr h.nodup
  refine ⟨hn, ?_⟩
  intro s hs
  obtain ⟨x,hx,hread⟩ := List.mem_filterMap.mp hs
  obtain rfl := (hr s x).mp hread
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
  let tail := r ++ l
  have hb : IsBoundary p (j s :: tail) :=
    IsBoundary.rotate_append (l := l) (r := j s :: r) h
  have rot : (List.filterMap read (l ++ j s :: r)) ~r (s :: tail.filterMap read) := by
    simp only [List.filterMap_append,List.filterMap_cons,hr.eq,tail]
    exact List.isRotated_append
  rw [List.formPerm_eq_of_isRotated hn rot, firstStub_after_head p j hc read hr s tail hb]
  have hnod := rot.nodup_iff.mp hn
  cases he : tail.filterMap read with
  | nil => simp
  | cons a as =>
    rw [he] at hnod
    exact (List.formPerm_apply_head _ _ _ hnod).symm

/-- Restricting an enumerated boundary along an embedding needs only its
partial inverse to read the surviving letters. -/
theorem onStubs_boundary {w : List D} (h : IsBoundary p w) :
    IsBoundary (onStubs p j hc) (w.filterMap (Function.partialInv (j : S → D))) :=
  onStubs_boundary_of_read p j hc _ j.injective.isPartialInv h

end PlanarSurgery

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CompleteMapLabelsPartition
section
/-! # Reading the canonical partition from the vertex labels

Taking the fiber of a reported patch name recovers the entire selected patch.
In particular each crossing edge is counted exactly as in the partition
inequality, including when different wires have the same pair of endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch
open Finset

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (key : V ↪ ℕ) (tail head : E → V) (K : ℕ) (ε : ℝ)

/-- Membership in the union of the families of the first `N` rounds. -/
theorem mem_canonicalBlocks {R P : Finset V} {N : ℕ} :
    P ∈ canonicalBlocks key tail head K ε R N ↔ ∃ t < N,
      P ∈ roundSelected key (candidatesOn tail head K ε)
        (residual key (candidatesOn tail head K ε) R t) := by
  let C := candidatesOn tail head K ε
  have mem_union (L : List (Finset (Finset V))) :
      P ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, P ∈ B := by
    induction L with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [canonicalBlocks, mem_union]
  constructor
  · rintro ⟨B,hB,hP⟩
    obtain ⟨t,ht,rfl⟩ := (mem_patchRounds key C).mp hB
    exact ⟨t,ht,hP⟩
  · rintro ⟨t,ht,hP⟩
    exact ⟨_,(mem_patchRounds key C).mpr ⟨t,ht,rfl⟩,hP⟩

/-- On each block every recorded patch name is its least vertex name. -/
theorem patchName_eq_of_mem {R P : Finset V} {N : ℕ} {record : V → ℕ × ℕ}
    (h : RecordsValid key (candidatesOn tail head K ε) R N record)
    (hP : P ∈ canonicalBlocks key tail head K ε R N) {x : V} (hx : x ∈ P) :
    (record x).2 = leastName key P := by
  obtain ⟨t,_,ht⟩ := (mem_canonicalBlocks ..).mp hP
  exact congrArg Prod.snd (record_eq_of_valid key _ (fun _ _ h => ⟨(mem_candidatesOn.mp h).1,
    (mem_candidatesOn.mp h).2.1⟩) h ht hx)

omit [DecidableEq V] [Fintype E] in
private theorem exists_name_eq_leastName {P : Finset V} (hp : P.Nonempty) :
    ∃ v ∈ P, key v = leastName key P := by
  simpa [leastName, hp] using (Finset.mem_map.mp (Finset.min'_mem (P.map key) (hp.map)))

/-- Two blocks with the same reported minimum meet at that named vertex. -/
theorem eq_of_eq_leastName {blocks : Finset (Finset V)} (hd : (↑blocks : Set (Finset V)).PairwiseDisjoint id)
    {P Q : Finset V} (hP : P ∈ blocks) (hQ : Q ∈ blocks) (hp : P.Nonempty) (hq : Q.Nonempty)
    (he : leastName key P = leastName key Q) : P = Q := by
  obtain ⟨x,hx,hxn⟩ := exists_name_eq_leastName key hp
  obtain ⟨y,hy,hyn⟩ := exists_name_eq_leastName key hq
  obtain rfl : x = y := key.injective ((hxn.trans he).trans hyn.symm)
  by_contra hn
  exact Finset.disjoint_left.mp (hd hP hQ hn) hx hy

end PlanarPatch

namespace PortGraph.RootedMap

open PlanarPatch Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ} {c : Certificate V E}

/-- The partition specified by the label's minimum-name coordinate. -/
def patchFiber (id : V → ℕ) (v : V) : Finset V :=
  univ.filter (fun x => id x = id v)

/-- A patch-name fiber is one of the canonically selected blocks. -/
theorem CertificateChecks.patchFiber_mem (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) (v : V) :
    patchFiber (fun x => (c.patch x).2) v ∈ canonicalBlocks ⟨c.name,h.tree.name_injective⟩
      M.graph.tail M.graph.head K ε univ N := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨hcov,hd,hb,-⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have cover (v : V) : ∃ P ∈ B, v ∈ P :=
    Finset.mem_biUnion.mp (hcov ▸ mem_univ v : v ∈ B.biUnion id)
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have fiber {v : V} {P : Finset V} (hP : P ∈ B) (hv : v ∈ P) :
      patchFiber (fun x => (c.patch x).2) v = P := by
    ext x
    simp only [patchFiber, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨Q,hQ,hxQ⟩ := cover x
      have he := (name hQ hxQ).symm.trans (hx.trans (name hP hv))
      exact eq_of_eq_leastName key hd hQ hP (hb Q hQ).1 (hb P hP).1 he ▸ hxQ
    · intro hx
      exact (name hP hx).trans (name hP hv).symm
  obtain ⟨P,hP,hv⟩ := cover v
  rwa [fiber hP hv]

/-- The actual name fibers are connected, have at most `K` vertices, and cut
at most `ε|V|` edge identifiers. -/
theorem CertificateChecks.partition (h : M.CertificateChecks N K ε c) (hc : M.HasCandidates K ε) :
    (∀ v, Connected M.graph.tail M.graph.head (patchFiber (fun x => (c.patch x).2) v) ∧
      (patchFiber (fun x => (c.patch x).2) v).card ≤ K) ∧
      ((univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2)).card : ℝ) ≤
        ε * Fintype.card V := by
  classical
  let key : V ↪ ℕ := ⟨c.name,h.tree.name_injective⟩
  let B := canonicalBlocks key M.graph.tail M.graph.head K ε univ N
  have hcard : Fintype.card V ≤ N := h.tree.size_root ▸ h.cap
  obtain ⟨_,_,hb,hcut⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε univ
    (fun R _ => hc R) (by simpa using hcard)).partition
  have name {P : Finset V} (hP : P ∈ B) {v : V} (hv : v ∈ P) : (c.patch v).2 = leastName key P :=
    patchName_eq_of_mem key M.graph.tail M.graph.head K ε h.patches hP hv
  have hfib := h.patchFiber_mem M hc
  refine ⟨fun v => (hb _ (hfib v)).2, ?_⟩
  have he : univ.filter (fun e : E => (c.patch (M.graph.tail e)).2 ≠ (c.patch (M.graph.head e)).2) =
        crossing M.graph.tail M.graph.head univ B := by
      ext e
      simp only [crossing, mem_filter, mem_univ, true_and]
      constructor
      · rintro hn ⟨P,hP,ht,hh⟩
        exact hn ((name hP ht).trans (name hP hh).symm)
      · intro hsep hsame
        exact hsep ⟨_,hfib (M.graph.tail e),mem_filter.mpr ⟨mem_univ _,rfl⟩,
          mem_filter.mpr ⟨mem_univ _,hsame.symm⟩⟩
  rw [he]
  simpa using hcut

end PortGraph.RootedMap

end

end SpectralBooks
end LinearAlgebra
end OAI
end
