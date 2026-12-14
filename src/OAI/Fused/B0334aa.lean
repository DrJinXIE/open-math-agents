-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0172
import OAI.Fused.B0147
import OAI.Fused.B0114x5
import OAI.Fused.B0318
import OAI.Fused.B0190
import OAI.Fused.B0090
import OAI.Fused.B0082x2

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementOrder
section
/-! # Numbered old patch inputs and the stub names in polygon order -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape

open UniformDecorations

variable {K : ℕ} (R : PatchShape K)

abbrev LocalPorts (v : R.Vertex) := R.toPiece.graph.Port v ⊕ {s : R.Stub // R.toPiece.attach s = v}

/-- Each numbered old port is either an internal paired port or its named boundary stub. -/
def slotEquiv (v : R.Vertex) : R.LocalPorts v ≃ Fin (R.typeAt v).degree.val := by
  let owner (u : (R.Wire × Bool) ⊕ R.Stub) := u.elim (fun p => R.toPiece.graph.vertex p.1 p.2) R.toPiece.attach
  let f : R.LocalPorts v ≃ {u // owner u = v} := (Equiv.subtypeSum (p:=fun u => owner u = v)).symm
  let g : {u // owner u = v} ≃ {p : R.Dart // p.1 = v} := R.endEquiv.subtypeEquiv (by
    rintro (⟨e,b⟩ | s)
    · cases b <;> rfl
    · rfl)
  exact (f.trans g).trans
    { toFun := fun ⟨⟨u,i⟩,h⟩ => Fin.cast (congrArg (fun j => (R.typeAt j).degree.val) h) i
      invFun := fun i => ⟨⟨v,i⟩,rfl⟩
      left_inv := by rintro ⟨⟨u,i⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }

theorem total_degree (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} =
      (R.typeAt v).degree.val := by
  simpa only [LocalPorts, Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr (R.slotEquiv v)

theorem total_degree_le (v : R.Vertex) :
    Fintype.card (R.toPiece.graph.Port v) + Fintype.card {s // R.toPiece.attach s = v} ≤ 4 :=
  (R.total_degree v).le.trans (Nat.le_of_lt_succ (R.typeAt v).degree.isLt)

/-- Read a literal address in the old shared tables from the two parts of a
local state. Repeated occurrences of the same address use the same variable. -/
def oldAddress {w : ℕ} (v : R.Vertex) (x : R.toPiece.graph.Port v → Bits w)
    (y : {s // R.toPiece.attach s = v} → Bits w) : Address w :=
  ⟨R.typeAt v, Sum.elim x y ∘ (R.slotEquiv v).symm⟩

@[simp] theorem slotEquiv_internal_val {v : R.Vertex} (p : R.toPiece.graph.Port v) :
    (R.slotEquiv v (.inl p)).val = (R.read (.inl p.val)).2.val := by rfl

@[simp] theorem slotEquiv_stub_val {v : R.Vertex} (p : {s // R.toPiece.attach s = v}) :
    (R.slotEquiv v (.inr p)).val = p.val.val.2.val := by rfl

/-- Restrict shared old tables to the ports and boundary stubs saved in this record. -/
def oldTable {A : Type*} {w : ℕ} (U : Tables A w) :
    R.toPiece.graph.StubTable R.toPiece.attach (Bits w) A :=
  fun v a s => let j := R.oldAddress v a s; U j.1 j.2

def oldValue {A : Type*} [CommSemiring A] {w : ℕ} (U : Tables A w) (x : R.Stub → Bits w) : A :=
  R.toPiece.graph.openValue R.toPiece.attach (R.oldTable U) x

/-- The distinguished output is the last stub. Reading the remaining polygon
sites in order omits the ordinary vertices. -/
theorem labels_cons_root {V B : Type*} [Fintype B] {n : ℕ}
    (order : V ⊕ B ≃ Fin (n+1)) (out : B) (hroot : order (.inr out) = Fin.last n)
    {l : List B} (hl : l = (List.finRange n).filterMap (fun i => stubLabel order i.castSucc)) :
    (out :: l).Nodup ∧ ∀ s, s ∈ out :: l := by
  have full := stubOrder_complete order
  have last : stubLabel order (Fin.last n) = some out := by simp [← hroot, stubLabel]
  dsimp only at full
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map] at full
  have h : (l ++ [out]).Nodup ∧ ∀ s, s ∈ l ++ [out] := by
    simpa only [hl, Function.comp_def, List.filterMap_cons, last, List.filterMap_nil] using
      And.intro full.1 full.2.1
  exact ⟨List.perm_append_comm.nodup_iff.mp h.1,
    fun s => by simpa only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or, or_comm] using h.2 s⟩

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementTerm
section
/-! # Direct and trivalent terms in a patch record's tree list

The nonroot input labels and the distinguished output are read from the
record's actual spanning-tree contour. The coefficients use the shared old
table variables at the original width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators
namespace PortGraph.PatchShape

open PlanarPatch UniformDecorations

variable {K : ℕ} (R : PatchShape K) (hc : R.InternallyConnected)

def contourSlots {b : ℕ} (h : Fintype.card R.Stub = b+1) : R.Stub ≃ Fin (b+1) :=
  (R.contourStubEquiv hc).symm.trans (finCongr h)

def entryExponent (K : ℕ) := max (5*K+5) (20*(2*(5*K)+1)+7)

/-- One genuine term selected by patch replacement. The direct term has one
role. The large term carries the actual pruned ordered tensor tree. -/
inductive RecordTerm (w : ℕ) (F : Type) [Field F]
  | direct (small : Fintype.card R.Stub ≤ 3)
  | pruned {b : ℕ} (total : Fintype.card R.Stub = b+1) (large : 3 ≤ b)
      (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
      (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))
      (bound : t.Bounded (2^(8*w)))
      (count : t.vertices + 2 = Fintype.card R.Stub)
      (cost : t.FormulaBound (2^(entryExponent K*(w+1))))

variable {R hc} {w : ℕ} {F : Type} [Field F]

/-- Read the direct or tree contraction on a legal tuple of original-width stubs. -/
def RecordTerm.value (u : R.RecordTerm hc w F) (x : R.Stub → Bits w) : MvPolynomial (Address w) F :=
  match u with
  | .direct _ => R.oldValue (fun θ y => MvPolynomial.X ⟨θ,y⟩) x
  | .pruned total _ t _ _ _ _ => t.eval x (x ((R.contourSlots hc total).symm (Fin.last _)))

end PortGraph.PatchShape

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldWeight
section
/-! # Factoring the old contraction into its canonical record tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace PortGraph.PatchRecord.Partition

open UniformDecorations
variable {V E A J B : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype J] {K : ℕ}
variable (P : Partition V J K) (M : RootedMap V E) (z : V → A) (name : V ↪ ℕ)
variable {w : ℕ} (U : Tables B w)

private theorem dart_eq {n : ℕ} {θ : Fin n → MapType} {d t : PatchDart θ}
    (h : d.1 = t.1) (k : d.2.val = t.2.val) : d = t := by
  rcases d with ⟨v,b⟩
  rcases t with ⟨u,c⟩
  obtain rfl : v = u := h
  exact congrArg (Sigma.mk v) (Fin.ext k)

omit [Fintype J] in
private theorem internal_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : (P.record M z name j).toPiece.graph.Port i) :
    let R := (P.record M z name j).shape
    R.read (.inl d.val) = ⟨i,R.slotEquiv i (.inl d)⟩ := by
  let R := (P.record M z name j).shape
  have hi : (R.read (.inl d.val)).1 = i := (R.read_internal_owner _ _).trans d.property
  exact dart_eq hi (R.slotEquiv_internal_val d).symm

omit [Fintype J] in
private theorem stub_read (j : J) (i : (P.record M z name j).shape.Vertex)
    (d : {t // (P.record M z name j).toPiece.attach t = i}) :
    let R := (P.record M z name j).shape
    d.val.val = ⟨i,R.slotEquiv i (.inr d)⟩ := by
  let R := (P.record M z name j).shape
  exact dart_eq d.property (R.slotEquiv_stub_val d).symm

omit [Fintype J] in
/-- On an actual edge assignment the old shared table reads the same word at
each slot as its copy in the canonical record. -/
theorem entry_oldTable (a : E → Bits w) (j : J) (i : (P.record M z name j).shape.Vertex) :
    (view M).localize U (P.vertexAt name j i) (M.graph.atVertex a _) =
      (P.record M z name j).shape.oldTable U i
        ((P.record M z name j).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name j e).val) i)
        (fun t => a ((P.cutDarts M z name ⟨j,t.val⟩).1.val)) := by
  let R := (P.record M z name j).shape
  apply congrArg (U (M.typeAt (P.vertexAt name j i)))
  funext k
  obtain ⟨(p | s),rfl⟩ := (R.slotEquiv i).surjective k
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inl p)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inl p)))
    rw [Equiv.symm_apply_apply]
    have hp := congrArg (fun d : E × Bool => a d.1) (wire_darts M (P.vertexAt name j) z (Finset.card_pos.mpr (P.nonempty j)) (P.bounded j) p.val.1 p.val.2)
    exact (congrArg f (P.internal_read M z name j i p).symm).trans hp
  · let f (t : R.Dart) := a (actual M (P.vertexAt name j) t).1
    change f ⟨i,R.slotEquiv i (.inr s)⟩ =
      Sum.elim _ _ ((R.slotEquiv i).symm (R.slotEquiv i (.inr s)))
    rw [Equiv.symm_apply_apply]
    exact congrArg f (P.stub_read M z name j i s).symm

/-- Split a global assignment into one exterior choice per paired wire and
one separate assignment of internal wires per record. -/
def splitState :
    (E → Bits w) ≃ ((M.graph.CrossEdge P.part → Bits w) ×
      ((j : J) → (P.record M z name j).shape.toPiece.Edge → Bits w)) :=
  (((P.oldEdge M z name).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.sumPiEquivProdPi (fun _ => Bits w))).trans
      ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => Bits w)))

set_option maxHeartbeats 500000 in
/-- The old map contraction is the state sum of the original record
coefficients contracted along the actual paired stubs. -/
theorem eval_eq_sum_records [CommSemiring B] :
    eval M U = ∑ x : M.graph.CrossEdge P.part → Bits w,
      ∏ j, (P.record M z name j).shape.oldValue U
        (fun s => x ((P.cutDarts M z name ⟨j,s⟩).1)) := by
  unfold eval contraction PatchShape.oldValue openValue
  simp_rw [Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  let left (a : E → Bits w) := ∏ v, (view M).localize U v (M.graph.atVertex a v)
  let right (x : (M.graph.CrossEdge P.part → Bits w) ×
        ((i : J) → (P.record M z name i).shape.toPiece.Edge → Bits w)) :=
    ∏ i, ∏ v, (P.record M z name i).shape.oldTable U v
      ((P.record M z name i).toPiece.graph.atVertex (x.2 i) v)
      (fun t => x.1 ((P.cutDarts M z name ⟨i,t.val⟩).1))
  change (∑ a : E → Bits w, left a) = ∑ x, right x
  refine @Fintype.sum_equiv _ _ B ?_ ?_ inferInstance (P.splitState (w := w) M z name) left right ?_
  intro a
  let term (v : vertices (P.record M z name)) :=
    (P.record M z name v.1).shape.oldTable U v.2
      ((P.record M z name v.1).toPiece.graph.atVertex (fun e => a (P.wireEquiv M z name v.1 e).val) v.2)
      (fun t => a ((P.cutDarts M z name ⟨v.1,t.val⟩).1.val))
  refine Eq.trans ?_ (Fintype.prod_sigma term)
  refine Fintype.prod_equiv (P.oldVertex M z name).symm _ term ?_
  intro v
  obtain ⟨⟨j,i⟩,rfl⟩ := (P.oldVertex M z name).surjective v
  rw [Equiv.symm_apply_apply]
  exact P.entry_oldTable M z name U a j i

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementTemplate
section
/-! # Numbered replacement templates for the terms of a patch record

Every term has the same old stub type and polarities. The direct term has
one role with the stubs numbered in boundary order. In a pruned term the
old stub names identify its output and input leaves, and the output, left,
and right positions of each branch determine its three port numbers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchShape.RecordTerm

open PlanarPatch UniformDecorations ReplacementTemplate

variable {K w : ℕ} {F : Type} [Field F] {R : PatchShape K} {hc : R.InternallyConnected}

section Pruned

variable {b : ℕ} (total : Fintype.card R.Stub = b+1)
  (large : 3 ≤ b)
  (t : TrivalentTree (MvPolynomial (Address w) F) (fun _ : R.Stub => 2^w) (2^w))
  (labels : t.labels = (List.finRange b).map (fun i => (R.contourSlots hc total).symm i.castSucc))

include labels large in
/-- A large term has at least two input leaves, hence its top is a branch. -/
theorem rootMem : [] ∈ t.branchAddresses := by
  apply t.root_mem_of_two_labels
  rw [labels, List.length_map, List.length_finRange]
  omega

include labels in
/-- Moving the final contour position to the front gives exactly the tree's
output followed by its ordered input labels. -/
theorem stubNames_complete :
    let out := (R.contourSlots hc total).symm (Fin.last b)
    (out :: t.labels).Nodup ∧ ∀ s, s ∈ out :: t.labels := by
  let e := R.contourSlots hc total
  change (e.symm (Fin.last b) :: t.labels).Nodup ∧ ∀ s, s ∈ e.symm (Fin.last b) :: t.labels
  rw [labels]
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, (List.nodup_finRange b).map (e.symm.injective.comp (Fin.castSucc_injective b))⟩
    rintro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact Fin.castSucc_ne_last i (e.symm.injective hi)
  · intro s
    obtain ⟨i,rfl⟩ := e.symm.surjective s
    induction i using Fin.lastCases with
    | last => exact .head _
    | cast i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

/-- Read the tree stub bearing the given old stub name. -/
def stubEquiv : R.Stub ≃ t.Stub :=
  (t.stubNames ((R.contourSlots hc total).symm (Fin.last b))
    (stubNames_complete total t labels).1 (stubNames_complete total t labels).2).symm

@[simp] theorem stubEquiv_symm_output :
    (stubEquiv total t labels).symm none = (R.contourSlots hc total).symm (Fin.last b) := rfl

@[simp] theorem stubEquiv_symm_input (p : t.Leaf) :
    (stubEquiv total t labels).symm (some p) = t.leafName p := rfl

include labels in
/-- The move from last output to first output is a cyclic rotation of the
stub word, hence preserves its successor permutation. -/
theorem formPerm_labels :
    ((R.contourSlots hc total).symm (Fin.last b) :: t.labels).formPerm =
      R.contourStubWord.formPerm := by
  let out := (R.contourSlots hc total).symm (Fin.last b)
  have hw : R.contourStubWord = t.labels ++ [out] := by
    rw [labels, ← List.ofFn_eq_map]
    exact R.contourStubWord_eq_prefix_append_last hc total
  rw [hw]
  simpa [List.rotate_cons_succ] using
    (List.formPerm_rotate_one (out :: t.labels) (stubNames_complete total t labels).1).symm

end Pruned

variable (u : R.RecordTerm hc w F)

/-- The actual internal graph and the attachment of each old stub. -/
def piece : OpenPiece R.Stub :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).piece
  | .pruned total large t labels _ _ _ =>
    { Vertex := t.Role, Edge := t.InternalWire, graph := t.internalGraph,
      attach := t.attach (rootMem total large t labels) ∘ stubEquiv total t labels }

/-- The root role of the replacement tree. -/
def rootRole : u.piece.Vertex :=
  match u with
  | .direct _ => ()
  | .pruned total large t labels _ _ _ => ⟨[],rootMem total large t labels⟩

/-- Rooted internal wiring selected by the term. -/
def tree : RootedTreeData u.piece.graph u.rootRole :=
  match u with
  | .direct _ => (singleRole (fun s : R.Stub => s.val.side)).tree
  | .pruned total large t labels _ _ _ => t.rootedTreeData (rootMem total large t labels)

/-- The catalogue template retains the exact same old stub type and directions
on both branches of patch replacement. -/
def template : ReplacementTemplate.{0,0,0} where
  Role := u.piece.Vertex
  Wire := u.piece.Edge
  Stub := R.Stub
  graph := u.piece.graph
  root := u.rootRole
  tree := u.tree
  attach := u.piece.attach
  direction s := s.val.side

instance : Fintype u.template.Role := u.piece.vertexFintype
instance : Fintype u.template.Wire := u.piece.edgeFintype
instance : Fintype u.template.Stub := inferInstanceAs (Fintype R.Stub)

@[simp] theorem template_direction (s : R.Stub) : u.template.direction s = s.val.side := rfl

/-- The common degree of the roles of this term. -/
def arity : ℕ :=
  match u with
  | .direct _ => Fintype.card R.Stub
  | .pruned .. => 3

theorem arity_le_three : u.arity ≤ 3 := by
  cases u with
  | direct h => exact h
  | pruned => exact le_rfl

/-- Old contour order at a direct role, and output, left, right at a tree role. -/
def slotEquiv : (v : u.template.Role) → LocalPort u.template v ≃ Fin u.arity :=
  match u with
  | .direct _ => singleNumbering (fun s : R.Stub => s.val.side) (R.contourStubEquiv hc).symm
  | .pruned total large t labels _ _ _ =>
    t.namedSlotEquiv (rootMem total large t labels) (stubEquiv total t labels)

/-- The same numbering with the cardinality convention used to assemble a map. -/
def numbering (v : u.piece.Vertex) :
    LocalPort u.template v ≃ Fin (Fintype.card (LocalPort u.template v)) :=
  (u.slotEquiv v).trans (finCongr ((Fintype.card_congr (u.slotEquiv v)).trans (Fintype.card_fin _)).symm)

/-- The consecutive numbers at a role as slots in the four-position catalogue. -/
def slot (v : u.template.Role) : LocalPort u.template v ↪ Fin 4 :=
  (u.slotEquiv v).toEmbedding.trans (Fin.castLEEmb (u.arity_le_three.trans (by decide)))

/-- A replacement term with `b` stubs has exactly `max 1 (b-2)` vertices. -/
theorem roles_eq : Fintype.card u.template.Role = max 1 (Fintype.card R.Stub - 2) := by
  cases u with
  | direct h => exact single_role_count (fun s : R.Stub => s.val.side) h
  | pruned total large t labels bound count cost =>
    change Fintype.card t.Role = _
    rw [t.card_role]
    omega

/-- A patch with no boundary stub has one role and no internal wire. -/
theorem wires_zero_of_no_stubs (h : Fintype.card R.Stub = 0) :
    Fintype.card u.piece.Edge = 0 := by
  cases u with
  | direct small => exact Fintype.card_empty
  | pruned total => omega

theorem roles_le : Fintype.card u.template.Role ≤ max 1 (Fintype.card R.Stub) := by
  rw [u.roles_eq]
  omega

end PortGraph.PatchShape.RecordTerm

end

end SpectralBooks
end LinearAlgebra
end OAI
end
