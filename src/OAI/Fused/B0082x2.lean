-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0036
import OAI.Fused.B0040
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.Fused.B0045
import OAI.Fused.B0048
import OAI.LinearAlgebra.SpectralBooks.SliceRestriction

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementNewWeightPadding
section
/-! # Removing the padded exterior indices after tree replacement

An exterior assignment outside the original alphabet has an illegal label at
the tail stub of some wire. The open value of its patch is zero, so the entire
product vanishes. On the remaining assignments restriction of the alphabet is
a bijection, including when there are no exterior wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical BigOperators

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J]
variable (C : StubPairing S) {R : Type*} [CommSemiring R] {q D : ℕ}

/-- Restrict the exterior state sum to the embedded original alphabet. -/
theorem sum_boundary_castLE (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, U j (fun s => (x (C.ends.symm ⟨j,s⟩).1).castLE hq) := by
  symm
  let emb (x : C.Wire → Fin q) (e : C.Wire) := (x e).castLE hq
  apply Fintype.sum_of_injective emb
  · intro x y h
    funext e
    exact Fin.castLE_injective hq (congrFun h e)
  · intro y hy
    have hex : ∃ e, q ≤ (y e).val := by
      by_contra! h
      exact hy ⟨fun e => ⟨(y e).val,h e⟩,rfl⟩
    obtain ⟨e,he⟩ := hex
    let p := C.ends (e,false)
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    apply hzero p.1 _ p.2
    simpa [p] using he
  · intro x
    rfl

/-- Replace the open evaluations by their original-alphabet values when they
agree on embedded tuples and vanish on every out-of-range tuple. -/
theorem sum_boundary_eq_original (hq : q ≤ D) (U : (j : J) → (S j → Fin D) → R)
    (V : (j : J) → (S j → Fin q) → R)
    (hzero : ∀ j y s, q ≤ (y s).val → U j y = 0)
    (hlegal : ∀ j x, U j (fun s => (x s).castLE hq) = V j x) :
    (∑ x : C.Wire → Fin D, ∏ j, U j (fun s => x (C.ends.symm ⟨j,s⟩).1)) =
      ∑ x : C.Wire → Fin q, ∏ j, V j (fun s => x (C.ends.symm ⟨j,s⟩).1) := by
  rw [C.sum_boundary_castLE hq U hzero]
  exact Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun j _ =>
    hlegal j (fun s => x (C.ends.symm ⟨j,s⟩).1)))

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementDecoder
section
/-! # Decoding a locally labelled tree replacement

The template index contains both the old patch record and its chosen list index.
A vertex of the new graph gives only its template index and its role. The port
numbers at that role determine which actual ports are internal and which are old
stubs. The two ends of each wire then check the internal pairing or the old
edge predicate. We allow the same template to occur in several components.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph

/-- Combinatorial data fixed for a record and list index. The root here orients
the parent paths in the *tree*; a marked root of the whole map may be tracked
by the vertex type test. -/
structure ReplacementTemplate where
  Role : Type*
  Wire : Type*
  Stub : Type*
  graph : PortGraph Role Wire
  root : Role
  tree : RootedTreeData graph root
  attach : Stub → Role
  direction : Stub → Bool

namespace ReplacementTemplate

variable {J : Type*} (T : J → ReplacementTemplate)

/-- A named end of an internal wire or an old stub of a replacement. -/
abbrev End := ((Σ j, (T j).Wire) × Bool) ⊕ (Σ j, (T j).Stub)

/-- Each end belongs to a specified role of a specified template. -/
def owner : End T → Σ j, (T j).Role
  | .inl (⟨j, d⟩, b) => ⟨j, (T j).graph.vertex d b⟩
  | .inr ⟨j, s⟩ => ⟨j, (T j).attach s⟩

/-- Actual directions must agree with internal directions and with the saved
directions on old stubs. -/
def side : End T → Bool
  | .inl (_, b) => b
  | .inr ⟨j, s⟩ => (T j).direction s

abbrev RolePort (a : Σ j, (T j).Role) := {u : End T // owner T u = a}

/-- The fixed port order at a tree role. -/
abbrev Numbering := (a : Σ j, (T j).Role) → RolePort T a ↪ Fin 4

variable {V E : Type*} {H : PortGraph V E} (num : H.FourPortNumbering)
  (slot : Numbering T) (z : V → Σ j, (T j).Role)

/-- At each role the occupied numbered slots and their directions agree.
The mark and the other vertex tests on a record can be checked separately. -/
def VertexTest (v : V) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ p : H.Port v, num v p = i ∧ p.val.2 = b) ↔
      ∃ u : RolePort T (z v), slot _ u = i ∧ side T u.val = b

variable {T num slot z} (hv : ∀ v, VertexTest T num slot z v)

/-- The role and the actual port number recover the named end at a dart. -/
def readPort {v : V} (p : H.Port v) : RolePort T (z v) :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose

theorem readPort_spec {v : V} (p : H.Port v) :
    slot _ (readPort hv p) = num v p ∧ side T (readPort hv p).val = p.val.2 :=
  ((hv v _ _).mp ⟨p, rfl, rfl⟩).choose_spec

/-- Every prescribed port occurs once at its role in the actual graph. -/
theorem readPort_bijective (v : V) :
    Function.Bijective (fun p : H.Port v => readPort hv p) := by
  constructor
  · intro p q he
    exact (num v).injective (((readPort_spec hv p).1.symm.trans
      (congrArg (slot _) he)).trans (readPort_spec hv q).1)
  · intro u
    obtain ⟨p, hp, _⟩ := (hv v _ _).mpr ⟨u, rfl, rfl⟩
    exact ⟨p, (slot _).injective ((readPort_spec hv p).1.trans hp)⟩

/-- The actual wire and side suffice to read an endpoint. -/
def readEnd (e : E) (b : Bool) : End T :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).val

theorem owner_readEnd (e : E) (b : Bool) :
    owner T (readEnd hv e b) = z (H.vertex e b) :=
  (readPort hv (⟨(e, b), rfl⟩ : H.Port (H.vertex e b))).property

private theorem readEnd_at {v : V} (p : H.Port v) :
    readEnd hv p.val.1 p.val.2 = (readPort hv p).val := by
  obtain ⟨⟨e, b⟩, rfl⟩ := p
  rfl

/-- The external predicate reads the two old stubs in tail-to-head order.
The separate patch identifier discards the list index. -/
def PairTest {I : Type*} (patchId : J → I) (oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
    (u w : End T) : Prop :=
  match u, w with
  | .inl (d, b), .inl (d', b') => d = d' ∧ b = false ∧ b' = true
  | .inr s, .inr t => patchId s.1 ≠ patchId t.1 ∧ oldEdge s t
  | _, _ => False

variable {I : Type*} {patchId : J → I} {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

include he in
/-- Internal labels at the two ends of a wire determine each other. -/
theorem internal_iff (e : E) (d : Σ j, (T j).Wire) (b : Bool) :
    readEnd hv e false = .inl (d, false) ↔ readEnd hv e b = .inl (d, b) := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false with
    | inl t =>
      obtain ⟨a, c⟩ := t
      cases hh : readEnd hv e true with
      | inl q =>
        obtain ⟨a', c'⟩ := q
        simp only [ht, hh, PairTest] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      | inr q => simp [ht, hh, PairTest] at h
    | inr t =>
      cases hh : readEnd hv e true <;> simp_all [PairTest]

/-- The vertices advertising a given record/list index, grouped by role. -/
abbrev TaggedVertex (j : J) := (w : (T j).Role) × {v : V // z v = ⟨j, w⟩}

/-- The actual internal wires advertising the prescribed index, grouped by
internal wire name. -/
abbrev TaggedWire (j : J) := (d : (T j).Wire) ×
  {e : E // readEnd hv e false = .inl (⟨j, d⟩, false)}

include he in
private theorem tagged_incidence {j : J} (a : TaggedWire hv j) (b : Bool) :
    z (H.vertex a.2.val b) = ⟨j, (T j).graph.vertex a.1 b⟩ := by
  rw [← owner_readEnd hv, (internal_iff hv he _ _ b).mp a.2.property]
  rfl

/-- The graph on all vertices advertising the same record and list index,
retaining precisely wires recognized as internal. -/
def internalGraph (j : J) : PortGraph (TaggedVertex (T := T) (z := z) j) (TaggedWire hv j) where
  tail a := ⟨_, H.tail a.2.val, tagged_incidence hv he a false⟩
  head a := ⟨_, H.head a.2.val, tagged_incidence hv he a true⟩

private theorem tagged_vertex {j : J} (a : TaggedWire hv j) (b : Bool) :
    (internalGraph hv he j).vertex a b =
      ⟨(T j).graph.vertex a.1 b, H.vertex a.2.val b, tagged_incidence hv he a b⟩ := by
  cases b <;> rfl

private theorem taggedVertex_ext {j : J} {x y : TaggedVertex (T := T) (z := z) j}
    (h : x.2.val = y.2.val) : x = y := by
  obtain ⟨a, v, ha⟩ := x
  obtain ⟨b, w, hb⟩ := y
  obtain rfl : v = w := h
  obtain rfl : a = b := Sigma.mk.inj_iff.mp (ha.symm.trans hb) |>.2 |> eq_of_heq
  rfl

/-- The vertex slot test supplies all the lifts required by the local tree
cover. No assumption on the global components of the decorated graph enters. -/
def covering (j : J) : Covering (internalGraph hv he j) (T j).graph where
  vertexName x := x.1
  edgeName a := a.1
  incidence a b := by rw [tagged_vertex]
  lift d b x hx := by
    obtain ⟨w, v, hz⟩ := x
    change w = _ at hx
    subst w
    let target : RolePort T (z v) := ⟨.inl (⟨j,d⟩, b), hz.symm⟩
    obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 target
    change readPort hv p = target at hp
    have hb : p.val.2 = b := by
      rw [← (readPort_spec hv p).2, hp]
      rfl
    have hc : readEnd hv p.val.1 b = .inl (⟨j,d⟩, b) := by
      exact (congrArg (readEnd hv p.val.1) hb.symm).trans ((readEnd_at hv p).trans
        (congrArg Subtype.val hp))
    let a : TaggedWire hv j := ⟨d, p.val.1, (internal_iff hv he _ _ b).mpr hc⟩
    refine ⟨a, ⟨taggedVertex_ext ?_, rfl⟩, ?_⟩
    · rw [tagged_vertex]
      exact hb ▸ p.property
    · rintro ⟨d', e, ht⟩ ⟨h₁, h₂⟩
      change d' = d at h₂
      subst d'
      rw [tagged_vertex] at h₁
      have hve : H.vertex e b = v := congrArg (fun x => x.2.val) h₁
      let q : H.Port v := ⟨(e,b), hve⟩
      have hq : readPort hv q = target := Subtype.ext
        ((readEnd_at hv q).symm.trans ((internal_iff hv he e _ b).mp ht))
      have eqp := (readPort_bijective hv v).1 (hq.trans hp.symm)
      have eqe : e = p.val.1 := congrArg (fun k : H.Port v => k.val.1) eqp
      subst e
      rfl

/-- Every internal component contains exactly one copy of every role and
internal wire in its selected tree. -/
theorem component_bijections {j : J} (v : TaggedVertex (T := T) (z := z) j) :
    Function.Bijective (fun x : (internalGraph hv he j).ComponentVertex v => x.val.1) ∧
    Function.Bijective (fun a : (internalGraph hv he j).ComponentEdge v => a.val.1) :=
  (covering hv he j).bijective_component_names_of_tree (T j).tree v

/-- A copy of a template is indexed by the actual vertex carrying its root
role. This distinguishes disconnected uses of the very same record and index. -/
abbrev Copies (z : V → Σ j, (T j).Role) := (j : J) × {v : V // z v = ⟨j, (T j).root⟩}

private theorem walk_symm {A B : Type*} {G : PortGraph A B} {x y : A}
    (h : Relation.ReflTransGen G.Adj x y) : Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih =>
    obtain ⟨e, b, ha, hb⟩ := hadj
    exact (Relation.ReflTransGen.single ⟨e, !b, hb, by simpa using ha⟩).trans ih

private abbrev Root (j : J) := {v : V // z v = ⟨j, (T j).root⟩}

private abbrev atRoot {j : J} (r : Root (z := z) j) : TaggedVertex (z := z) j :=
  ⟨(T j).root, r⟩

private theorem uniqueRoot {j : J} (v : TaggedVertex (z := z) j) :
    ∃! r : Root (z := z) j, Relation.ReflTransGen (internalGraph hv he j).Adj v (atRoot r) := by
  let G := internalGraph hv he j
  have h := (component_bijections hv he v).1
  obtain ⟨⟨⟨w, x, hx⟩, hr⟩, hw⟩ := h.2 (T j).root
  change w = (T j).root at hw
  subst w
  refine ⟨⟨x,hx⟩, hr, fun r' hr' => ?_⟩
  have eqv := h.1 (a₁ := (⟨atRoot r', hr'⟩ : G.ComponentVertex v))
    (a₂ := ⟨atRoot ⟨x,hx⟩, hr⟩) rfl
  exact Subtype.ext (congrArg (fun u => u.val.2.val) eqv)

private def rootOf {j : J} (x : TaggedVertex (z := z) j) : Root (z := z) j :=
  (uniqueRoot hv he x).choose

private theorem rootOf_iff {j : J} (x : TaggedVertex (z := z) j) (r : Root (z := z) j) :
    rootOf hv he x = r ↔ Relation.ReflTransGen (internalGraph hv he j).Adj (atRoot r) x := by
  constructor
  · rintro rfl
    exact walk_symm (uniqueRoot hv he x).choose_spec.1
  · intro h
    exact ((uniqueRoot hv he x).choose_spec.2 r (walk_symm h)).symm

private theorem rootOf_eq_of_walk {j : J} {x y : TaggedVertex (z := z) j}
    (h : Relation.ReflTransGen (internalGraph hv he j).Adj x y) : rootOf hv he y = rootOf hv he x :=
  (rootOf_iff hv he _ _).mpr (((rootOf_iff hv he x _).mp rfl).trans h)

/-- Within one tag, the root copy together with a role is a complete coordinate
for an actual vertex. -/
private def tagVertexEquiv (j : J) :
    TaggedVertex (z := z) j ≃ Root (z := z) j × (T j).Role :=
  Equiv.ofBijective (fun x => (rootOf hv he x, x.1)) <| by
    constructor
    · intro x y h
      let r := rootOf hv he x
      have hx := (rootOf_iff hv he x r).mp rfl
      have hy := (rootOf_iff hv he y r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).1.1
        (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨v, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).1.2 w
      exact ⟨v, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

private def tagWireEquiv (j : J) :
    TaggedWire hv j ≃ Root (z := z) j × (T j).Wire :=
  let G := internalGraph hv he j
  Equiv.ofBijective (fun e => (rootOf hv he (G.tail e), e.1)) <| by
    constructor
    · intro e f h
      let r := rootOf hv he (G.tail e)
      have hx := (rootOf_iff hv he (G.tail e) r).mp rfl
      have hy := (rootOf_iff hv he (G.tail f) r).mp (congrArg Prod.fst h).symm
      have hi := (component_bijections hv he (atRoot r)).2.1
        (a₁ := ⟨e, hx⟩) (a₂ := ⟨f, hy⟩) (congrArg Prod.snd h)
      exact congrArg Subtype.val hi
    · rintro ⟨r,w⟩
      obtain ⟨⟨a, hr⟩, hw⟩ := (component_bijections hv he (atRoot r)).2.2 w
      exact ⟨a, Prod.ext ((rootOf_iff hv he _ _).mpr hr) hw⟩

private def groupCopies {F : J → Type*} :
    ((j : J) × (Root (z := z) j × F j)) ≃ ((c : Copies (T := T) z) × F c.1) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def allTaggedVertices : ((j : J) × TaggedVertex (z := z) j) ≃ V :=
  Equiv.ofBijective (fun x => x.2.2.val) <| by
    constructor
    · rintro ⟨j,w,v,hv'⟩ ⟨k,t,u,hu⟩ h
      change v = u at h
      subst u
      cases hv'.symm.trans hu
      rfl
    · intro v
      exact ⟨⟨(z v).1, (z v).2, v, rfl⟩, rfl⟩

/-- Vertex coordinates in disjoint copies of the selected replacement trees. -/
def vertexEquiv : V ≃ ((c : Copies (T := T) z) × (T c.1).Role) :=
  allTaggedVertices.symm.trans ((Equiv.sigmaCongrRight (tagVertexEquiv hv he)).trans groupCopies)

private theorem vertexEquiv_tagged {j : J} (x : TaggedVertex (z := z) j) :
    vertexEquiv hv he x.2.val = ⟨⟨j, rootOf hv he x⟩, x.1⟩ := by
  change vertexEquiv hv he (allTaggedVertices (z := z) ⟨j,x⟩) = _
  simp only [vertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The patch tag and role read from the decoded vertex are exactly the advertised ones. -/
theorem vertexEquiv_role (v : V) :
    (⟨(vertexEquiv hv he v).1.1, (vertexEquiv hv he v).2⟩ : Σ j, (T j).Role) = z v := by
  rw [vertexEquiv_tagged hv he (⟨(z v).2,v,rfl⟩ : TaggedVertex (z := z) (z v).1)]

abbrev InsideEdge := {e : E // ∃ d, readEnd hv e false = .inl (d, false)}

abbrev OutsideEdge := {e : E // ∃ s, readEnd hv e false = .inr s}

private def allTaggedWires : ((j : J) × TaggedWire hv j) ≃ InsideEdge hv :=
  Equiv.ofBijective (fun x => ⟨x.2.2.val, ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩) <| by
    constructor
    · rintro ⟨j,d,e,ha⟩ ⟨k,f,u,hb⟩ h
      have eqe : e = u := congrArg Subtype.val h
      subst u
      have eqd := congrArg Prod.fst (Sum.inl.inj (ha.symm.trans hb))
      cases eqd
      rfl
    · rintro ⟨e, ⟨⟨j,d⟩, hd⟩⟩
      exact ⟨⟨j, d, e, hd⟩, rfl⟩

/-- Wire coordinates in the same disjoint family of copies. -/
def wireEquiv : InsideEdge hv ≃ ((c : Copies (T := T) z) × (T c.1).Wire) :=
  (allTaggedWires hv).symm.trans ((Equiv.sigmaCongrRight (tagWireEquiv hv he)).trans groupCopies)

private theorem wireEquiv_tagged {j : J} (a : TaggedWire hv j) :
    wireEquiv hv he (allTaggedWires hv ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he ((internalGraph hv he j).tail a)⟩,a.1⟩ := by
  simp only [wireEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Forgetting the copy of an internal wire gives the wire name and side
prescribed by the actual vertex role. -/
theorem readEnd_wire (e : InsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inl (⟨(wireEquiv hv he e).1.1, (wireEquiv hv he e).2⟩, b) := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  rw [wireEquiv_tagged]
  exact (internal_iff hv he _ _ b).mp a.2.property

/-- Internal vertex and wire coordinates preserve both endpoint incidences. -/
theorem wire_incidence (e : InsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(wireEquiv hv he e).1, (T _).graph.vertex (wireEquiv hv he e).2 b⟩ := by
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedWires hv).surjective e
  let G := internalGraph hv he j
  have hw : rootOf hv he (G.vertex a b) = rootOf hv he (G.tail a) := by
    apply rootOf_eq_of_walk
    cases b with
    | false => exact .refl
    | true => exact .single ⟨a, false, rfl, rfl⟩
  have hv' := vertexEquiv_tagged hv he (G.vertex a b)
  rw [hw] at hv'
  rw [show G.vertex a b = _ from tagged_vertex hv he a b] at hv'
  rw [wireEquiv_tagged]
  exact hv'


/-- Delete the stub-to-stub wires, keeping all actual vertices. -/
def internalSubgraph : PortGraph V (InsideEdge hv) where
  tail e := H.tail e.val
  head e := H.head e.val

private theorem internalSubgraph_vertex (e : InsideEdge hv) (b : Bool) :
    (internalSubgraph hv).vertex e b = H.vertex e.val b := by cases b <;> rfl

/-- Two actual vertices receive the same copy index precisely when they
belong to the same component after deleting the external wires. -/
theorem same_copy_iff (v w : V) :
    (vertexEquiv hv he v).1 = (vertexEquiv hv he w).1 ↔
      Relation.ReflTransGen (internalSubgraph hv).Adj v w := by
  constructor
  · intro h
    obtain ⟨⟨j,x⟩,rfl⟩ := (allTaggedVertices (z := z)).surjective v
    obtain ⟨⟨k,y⟩,rfl⟩ := (allTaggedVertices (z := z)).surjective w
    change (vertexEquiv hv he x.2.val).1 = (vertexEquiv hv he y.2.val).1 at h
    rw [vertexEquiv_tagged, vertexEquiv_tagged] at h
    obtain rfl : j = k := congrArg Sigma.fst h
    have hr : rootOf hv he x = rootOf hv he y := (Sigma.mk.inj_iff.mp h).2.eq
    have hxy := (walk_symm ((rootOf_iff hv he x _).mp hr)).trans ((rootOf_iff hv he y _).mp rfl)
    apply Relation.ReflTransGen.lift (fun v : TaggedVertex (z := z) j => v.2.val) _ _ _ hxy
    rintro u v ⟨e,b,h₁,h₂⟩
    refine ⟨allTaggedWires hv ⟨j,e⟩, b, ?_, ?_⟩
    · rw [internalSubgraph_vertex]
      rw [tagged_vertex] at h₁
      exact congrArg (fun v => v.2.val) h₁
    · rw [internalSubgraph_vertex]
      rw [tagged_vertex] at h₂
      exact congrArg (fun v => v.2.val) h₂
  · intro h
    induction h with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨e,b,rfl,rfl⟩ := hs
      apply ih.trans
      rw [internalSubgraph_vertex, internalSubgraph_vertex, wire_incidence, wire_incidence]

/-- Every actual wire is classified exactly once by its tail role. -/
def edgePartition : OutsideEdge hv ⊕ InsideEdge hv ≃ E :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) <| by
    have disj {e : E} (ha : ∃ s, readEnd hv e false = .inr s)
        (hb : ∃ d, readEnd hv e false = .inl (d,false)) : False := by
      obtain ⟨s,hs⟩ := ha
      obtain ⟨d,hd⟩ := hb
      simp [hs] at hd
    constructor
    · rintro (⟨e,ha⟩ | ⟨e,ha⟩) (⟨u,hb⟩ | ⟨u,hb⟩) h <;>
        change e = u at h <;> subst u
      · rfl
      · exact (disj ha hb).elim
      · exact (disj hb ha).elim
      · rfl
    · intro e
      cases h : readEnd hv e false with
      | inl p =>
        obtain ⟨d,b⟩ := p
        have hd := (readPort_spec hv (⟨(e,false),rfl⟩ : H.Port (H.tail e))).2
        change side T (readEnd hv e false) = false at hd
        rw [h] at hd
        change b = false at hd
        subst b
        exact ⟨.inr ⟨e, d, h⟩, rfl⟩
      | inr s => exact ⟨.inl ⟨e, s, h⟩, rfl⟩

include he in
private theorem external_iff (e : E) (b : Bool) :
    (∃ s, readEnd hv e false = .inr s) ↔ ∃ s, readEnd hv e b = .inr s := by
  cases b with
  | false => rfl
  | true =>
    have h := he e
    cases ht : readEnd hv e false <;> cases hh : readEnd hv e true <;> simp_all [PairTest]

private abbrev TaggedStub (j : J) := (s : (T j).Stub) ×
  {p : E × Bool // readEnd hv p.1 p.2 = .inr ⟨j,s⟩}

private def taggedStubVertex {j : J} (a : TaggedStub hv j) : TaggedVertex (z := z) j :=
  ⟨(T j).attach a.1, H.vertex a.2.val.1 a.2.val.2, by
    rw [← owner_readEnd hv, a.2.property]
    rfl⟩

private theorem dart_injective_at {p q : E × Bool}
    (h : H.vertex p.1 p.2 = H.vertex q.1 q.2) (hc : readEnd hv p.1 p.2 = readEnd hv q.1 q.2) :
    p = q := by
  let u : H.Port (H.vertex q.1 q.2) := ⟨p, h⟩
  let w : H.Port (H.vertex q.1 q.2) := ⟨q, rfl⟩
  have heq : readPort hv u = readPort hv w := Subtype.ext
    (((readEnd_at hv u).symm.trans hc).trans (readEnd_at hv w))
  exact congrArg Subtype.val ((readPort_bijective hv _).1 heq)

private def tagStubEquiv (j : J) :
    TaggedStub hv j ≃ Root (z := z) j × (T j).Stub :=
  Equiv.ofBijective (fun a => (rootOf hv he (taggedStubVertex hv a), a.1)) <| by
    constructor
    · rintro ⟨s,p,hp⟩ ⟨t,q,hq⟩ h
      have hst : s = t := congrArg Prod.snd h
      subst t
      let x : TaggedStub hv j := ⟨s,p,hp⟩
      let y : TaggedStub hv j := ⟨s,q,hq⟩
      have hroots : rootOf hv he (taggedStubVertex hv x) = rootOf hv he (taggedStubVertex hv y) :=
        congrArg Prod.fst h
      have hxy : taggedStubVertex hv x = taggedStubVertex hv y :=
        (tagVertexEquiv hv he j).injective (Prod.ext hroots rfl)
      have eqp := dart_injective_at hv (congrArg (fun a => a.2.val) hxy) (hp.trans hq.symm)
      subst q
      rfl
    · rintro ⟨r,s⟩
      obtain ⟨⟨w,v,hz⟩, h⟩ := (tagVertexEquiv hv he j).surjective (r,(T j).attach s)
      have hw : w = (T j).attach s := congrArg Prod.snd h
      subst w
      let u : RolePort T (z v) := ⟨.inr ⟨j,s⟩, hz.symm⟩
      obtain ⟨p, hp⟩ := (readPort_bijective hv v).2 u
      have hc := (readEnd_at hv p).trans (congrArg Subtype.val hp)
      let a : TaggedStub hv j := ⟨s,p.val,hc⟩
      have ha : taggedStubVertex hv a = ⟨(T j).attach s, v, hz⟩ := taggedVertex_ext p.property
      exact ⟨a, Prod.ext ((congrArg (rootOf hv he) ha).trans (congrArg Prod.fst h)) rfl⟩

private def allTaggedStubs : ((j : J) × TaggedStub hv j) ≃ (OutsideEdge hv × Bool) :=
  Equiv.ofBijective
    (fun x => (⟨x.2.2.val.1, (external_iff hv he _ _).mpr ⟨⟨x.1,x.2.1⟩, x.2.2.property⟩⟩,
      x.2.2.val.2)) <| by
    constructor
    · rintro ⟨j,s,⟨e,b⟩,ha⟩ ⟨k,t,⟨f,c⟩,hb⟩ h
      have hef : e = f := congrArg (fun p => p.1.val) h
      have hbc : b = c := congrArg Prod.snd h
      subst f
      subst c
      cases Sum.inr.inj (ha.symm.trans hb)
      rfl
    · rintro ⟨⟨e,h⟩,b⟩
      obtain ⟨⟨j,s⟩, hs⟩ := (external_iff hv he e b).mp h
      exact ⟨⟨j,s,(e,b),hs⟩, rfl⟩

/-- The two ends of all exterior wires are exactly the old stubs, one of
each in each reconstructed copy. -/
def endsEquiv : OutsideEdge hv × Bool ≃ ((c : Copies (T := T) z) × (T c.1).Stub) :=
  (allTaggedStubs hv he).symm.trans ((Equiv.sigmaCongrRight (tagStubEquiv hv he)).trans groupCopies)

private theorem endsEquiv_tagged {j : J} (a : TaggedStub hv j) :
    endsEquiv hv he (allTaggedStubs hv he ⟨j,a⟩) =
      ⟨⟨j, rootOf hv he (taggedStubVertex hv a)⟩, a.1⟩ := by
  simp only [endsEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The incidence of an actual exterior wire is the attachment of its old
stub in the decoded copy. -/
theorem stub_incidence (e : OutsideEdge hv) (b : Bool) :
    vertexEquiv hv he (H.vertex e.val b) =
      ⟨(endsEquiv hv he (e,b)).1, (T _).attach (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change vertexEquiv hv he (H.vertex (e,b).1.val (e,b).2) = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact vertexEquiv_tagged hv he (taggedStubVertex hv a)

/-- Erasing the copy coordinate recovers the actual advertised stub. -/
theorem readEnd_stub (e : OutsideEdge hv) (b : Bool) :
    readEnd hv e.val b = .inr ⟨(endsEquiv hv he (e,b)).1.1, (endsEquiv hv he (e,b)).2⟩ := by
  generalize h : (e,b) = p
  change readEnd hv (e,b).1.val (e,b).2 = _
  rw [h]
  obtain ⟨⟨j,a⟩, rfl⟩ := (allTaggedStubs hv he).surjective p
  rw [endsEquiv_tagged]
  exact a.2.property

/-- Each recovered stub has the saved direction of the old port. -/
theorem stub_direction (e : OutsideEdge hv) (b : Bool) :
    (T (endsEquiv hv he (e,b)).1.1).direction (endsEquiv hv he (e,b)).2 = b := by
  have hd := (readPort_spec hv (⟨(e.val,b),rfl⟩ : H.Port (H.vertex e.val b))).2
  change side T (readEnd hv e.val b) = b at hd
  rwa [readEnd_stub hv he] at hd

/-- The actual edge tests certify distinct patch identifiers and the old
edge predicate on the paired stubs. -/
theorem stub_tests (e : OutsideEdge hv) :
    patchId (endsEquiv hv he (e,false)).1.1 ≠ patchId (endsEquiv hv he (e,true)).1.1 ∧
    oldEdge ⟨(endsEquiv hv he (e,false)).1.1,(endsEquiv hv he (e,false)).2⟩
      ⟨(endsEquiv hv he (e,true)).1.1,(endsEquiv hv he (e,true)).2⟩ := by
  have h := he e.val
  rw [readEnd_stub hv he e false, readEnd_stub hv he e true] at h
  exact h

/-- The fixed port number of a prescribed template end. -/
def endNumber (slot : Numbering T) (u : End T) : Fin 4 := slot _ ⟨u, rfl⟩

private theorem number_rolePort {a : Σ j, (T j).Role} (u : RolePort T a) :
    endNumber slot u.val = slot a u := by
  obtain ⟨u,rfl⟩ := u
  rfl

theorem number_readEnd (e : E) (b : Bool) :
    endNumber slot (readEnd hv e b) =
      num (H.vertex e b) ⟨(e,b),rfl⟩ :=
  (number_rolePort (readPort hv (⟨(e,b),rfl⟩ : H.Port (H.vertex e b)))).trans
    (readPort_spec hv _).1

/-- Internal incidence preserves each numbered slot, including its side. -/
theorem wire_number (e : InsideEdge hv) (b : Bool) :
    endNumber slot (.inl (⟨(wireEquiv hv he e).1.1, (wireEquiv hv he e).2⟩, b)) =
      num (H.vertex e.val b) ⟨(e.val,b),rfl⟩ := by
  rw [← readEnd_wire hv he e b]
  exact number_readEnd hv e.val b

/-- The decoded stub occupies the original numbered slot at this actual dart. -/
theorem stub_number (e : OutsideEdge hv) (b : Bool) :
    endNumber slot (.inr ⟨(endsEquiv hv he (e,b)).1.1, (endsEquiv hv he (e,b)).2⟩) =
      num (H.vertex e.val b) ⟨(e.val,b),rfl⟩ := by
  rw [← readEnd_stub hv he e b]
  exact number_readEnd hv e.val b

/-- A local root flag test recognizes the distinguished vertex in the assembled
replacement, even when many different trees have a chosen internal root role. -/
theorem root_flag {r : V} (marked : (Σ j, (T j).Role) → Prop)
    (check : ∀ v, marked (z v) ↔ v = r) (v : V) :
    marked ⟨(vertexEquiv hv he v).1.1, (vertexEquiv hv he v).2⟩ ↔ v = r := by
  rw [vertexEquiv_role]
  exact check v

end ReplacementTemplate
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementEncoder
section
/-! # Labelling a forward tree replacement

Each occurrence chooses its record and list index. The occurrence identifier
is recoverable from this tag since distinct old patches have distinct patch
identifiers. Ports inherit their numbers from the chosen trees and each paired
stub retains its saved direction. These data give the local decoder tests on
the assembled graph and recover the original occurrences and boundary pairing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

universe u
variable {O J : Type u} {T : J → ReplacementTemplate.{u,u,u}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]

/-- The open combinatorial piece associated to a tree template. -/
def piece (t : ReplacementTemplate.{u,u,u}) [Fintype t.Role] [Fintype t.Wire] : OpenPiece t.Stub where
  Vertex := t.Role
  Edge := t.Wire
  graph := t.graph
  attach := t.attach

namespace Forward

variable (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))

abbrev pieces (i : O) := piece (T (tag i))

abbrev graph := C.assemble (pieces (T := T) tag)

/-- The forward decoration retains the list index inside the tag, while
erasing the separate occurrence coordinate. -/
def label (v : StubPairing.Vertex (pieces (T := T) tag)) : Σ j, (T j).Role :=
  ⟨tag v.1,v.2⟩

/-- Retain the template tag on an occurrence-indexed name. -/
def liftTag (F : J → Type u) : (Σ i, F (tag i)) ↪ (Σ j, F j) :=
  tag.sigmaMap (fun _ => Function.Embedding.refl _)

/-- The tree dart or old stub named by an assembled dart. -/
def namedEnd : C.Edge (pieces (T := T) tag) × Bool → End T
  | (.inl e,b) => .inr (liftTag tag _ (C.ends (e,b)))
  | (.inr q,b) => .inl (liftTag tag _ q,b)

private theorem namedEnd_inj : Function.Injective (namedEnd tag C) := by
  rintro ⟨(e | d), b⟩ ⟨(f | a), c⟩ h
  · have h' := C.ends.injective ((liftTag tag _).injective (Sum.inr.inj h))
    cases h'
    rfl
  · simp [namedEnd] at h
  · simp [namedEnd] at h
  · have hd : d = a := (liftTag tag _).injective (congrArg Prod.fst (Sum.inl.inj h))
    have hb : b = c := congrArg Prod.snd (Sum.inl.inj h)
    cases hd
    cases hb
    rfl

theorem namedEnd_owner (q : C.Edge (pieces (T := T) tag) × Bool) :
    owner T (namedEnd tag C q) = label tag ((graph tag C).vertex q.1 q.2) := by
  rcases q with ⟨(e | ⟨i,d⟩), b⟩ <;> cases b <;> rfl

/-- The map to template ends from the ports at an assembled vertex. -/
def portRole (v : StubPairing.Vertex (pieces (T := T) tag)) :
    (graph tag C).Port v ↪ RolePort T (label tag v) where
  toFun p := ⟨namedEnd tag C p.val,
    (namedEnd_owner tag C p.val).trans (congrArg (label tag) p.property)⟩
  inj' _ _ h := Subtype.ext (namedEnd_inj tag C (congrArg Subtype.val h))

private theorem portRole_surj (v : StubPairing.Vertex (pieces (T := T) tag)) :
    Function.Surjective (portRole tag C v) := by
  obtain ⟨i,w⟩ := v
  rintro ⟨(⟨⟨j,d⟩,b⟩ | ⟨j,s⟩), h⟩
  · change (⟨j, (T j).graph.vertex d b⟩ : Σ j, (T j).Role) = ⟨tag i,w⟩ at h
    obtain rfl : j = tag i := congrArg Sigma.fst h
    have hw : (T (tag i)).graph.vertex d b = w := (Sigma.mk.inj_iff.mp h).2.eq
    exact ⟨⟨(.inr ⟨i,d⟩,b), (C.vertex_internal (pieces (T := T) tag) i d b).trans (congrArg (Sigma.mk i) hw)⟩, rfl⟩
  · change (⟨j, (T j).attach s⟩ : Σ j, (T j).Role) = ⟨tag i,w⟩ at h
    obtain rfl : j = tag i := congrArg Sigma.fst h
    have hw : (T (tag i)).attach s = w := (Sigma.mk.inj_iff.mp h).2.eq
    let q := C.ends.symm ⟨i,s⟩
    have hq : C.ends (q.1,q.2) = ⟨i,s⟩ := C.ends.apply_symm_apply _
    have hport : (graph tag C).vertex (.inl q.1) q.2 = ⟨i,w⟩ := by
      rw [StubPairing.vertex_exterior]
      unfold StubPairing.outside
      rw [hq]
      exact congrArg (Sigma.mk i) hw
    refine ⟨⟨(.inl q.1,q.2),hport⟩, Subtype.ext ?_⟩
    change Sum.inr (liftTag tag (fun j => (T j).Stub) (C.ends (q.1,q.2))) = _
    rw [hq]
    rfl

variable (slot : Numbering T)

/-- The numbered slots on the assembled vertices read the slots of the
underlying numbered tree role. -/
def numbering : (graph tag C).FourPortNumbering :=
  fun v => (portRole tag C v).trans (slot _)

variable (orient : ∀ (e : C.Wire) (b : Bool),
  (T (tag (C.ends (e,b)).1)).direction (C.ends (e,b)).2 = b)

include orient in
private theorem namedEnd_side (q : C.Edge (pieces (T := T) tag) × Bool) :
    side T (namedEnd tag C q) = q.2 := by
  rcases q with ⟨(e | ⟨i,d⟩), b⟩
  · exact orient e b
  · rfl

include orient in
/-- Every actual slot with its direction, and every prescribed slot, pass
the fixed-tree vertex test. -/
theorem vertexTests (v) : VertexTest T (numbering tag C slot) slot (label tag) v := by
  intro i b
  constructor
  · rintro ⟨p,ha,hb⟩
    exact ⟨portRole tag C v p, ha, (namedEnd_side tag C orient p.val).trans hb⟩
  · rintro ⟨s,ha,hb⟩
    obtain ⟨p,rfl⟩ := portRole_surj tag C v s
    exact ⟨p, ha, (namedEnd_side tag C orient p.val).symm.trans hb⟩

/-- Reading the forward decoration as the decoder does recovers the named
end actually used to define the wiring. -/
theorem readEnd_eq (q : C.Edge (pieces (T := T) tag) × Bool) :
    readEnd (vertexTests tag C slot orient) q.1 q.2 = namedEnd tag C q := by
  let p : (graph tag C).Port ((graph tag C).vertex q.1 q.2) := ⟨q,rfl⟩
  exact congrArg Subtype.val ((slot _).injective
    (readPort_spec (vertexTests tag C slot orient) p).1)

variable {I : Type*} (patchId : J → I) (old : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop)
  (distinct : Function.Injective (patchId ∘ tag))
  (old_pass : ∀ e : C.Wire, old (liftTag tag _ (C.ends (e,false))) (liftTag tag _ (C.ends (e,true))))

include distinct old_pass in
/-- On an internal wire both endpoints read the same record, index and wire.
On an exterior wire the saved old pair passes the boundary tests. -/
theorem edgeTests (e : C.Edge (pieces (T := T) tag)) :
    PairTest patchId old (readEnd (vertexTests tag C slot orient) e false)
      (readEnd (vertexTests tag C slot orient) e true) := by
  rw [readEnd_eq tag C slot orient (e,false), readEnd_eq tag C slot orient (e,true)]
  cases e with
  | inl e => exact ⟨fun h => C.cross e (distinct h), old_pass e⟩
  | inr a => exact ⟨rfl,rfl,rfl⟩

/-- The decoder indices recover the occurrences by taking the actual vertex
carrying the designated root role of that tree. -/
def occurrences : O ≃ Copies (label (T := T) tag) where
  toFun i := ⟨tag i, ⟨i, (T (tag i)).root⟩, rfl⟩
  invFun c := c.2.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,⟨i,w⟩,h⟩
    change (⟨tag i,w⟩ : Σ j, (T j).Role) = ⟨j,(T j).root⟩ at h
    obtain rfl : j = tag i := (congrArg Sigma.fst h).symm
    obtain rfl : w = (T (tag i)).root := (Sigma.mk.inj_iff.mp h).2.eq
    rfl

private def copyTags : Copies (label (T := T) tag) ↪ J :=
  ⟨Sigma.fst, by
    intro c d h
    obtain ⟨i,rfl⟩ := (occurrences (T := T) tag).surjective c
    obtain ⟨k,rfl⟩ := (occurrences (T := T) tag).surjective d
    exact congrArg (occurrences (T := T) tag) (tag.injective h)⟩

local notation "validV" => vertexTests tag C slot orient
local notation "validE" => edgeTests tag C slot orient patchId old distinct old_pass

/-- The decoded vertex coordinate is its original occurrence and its original
role, including for a one-vertex tree. -/
theorem vertex_roundTrip (v : StubPairing.Vertex (pieces (T := T) tag)) :
    vertexEquiv validV validE v = ⟨occurrences tag v.1, v.2⟩ :=
  (liftTag (copyTags tag) (fun j => (T j).Role)).injective (vertexEquiv_role validV validE v)

/-- The classified outside wires are the very wires of the given pairing. -/
def exterior : C.Wire ≃ OutsideEdge validV :=
  Equiv.ofBijective (fun e => ⟨.inl e, _, readEnd_eq tag C slot orient (.inl e,false)⟩) <| by
    constructor
    · intro e f h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨(e | a),hs⟩
      · exact ⟨e,rfl⟩
      · obtain ⟨s,h⟩ := hs
        rw [readEnd_eq tag C slot orient (.inr a,false)] at h
        contradiction

/-- The classified internal wires recover the original occurrence and its
internal wire. -/
def interior : ((i : O) × (T (tag i)).Wire) ≃ InsideEdge validV :=
  Equiv.ofBijective (fun d => ⟨.inr d, _, readEnd_eq tag C slot orient (.inr d,false)⟩) <| by
    constructor
    · intro a d h
      exact Sum.inr.inj (congrArg Subtype.val h)
    · rintro ⟨(e | a),hs⟩
      · obtain ⟨d,h⟩ := hs
        rw [readEnd_eq tag C slot orient (.inl e,false)] at h
        contradiction
      · exact ⟨a,rfl⟩

/-- Decoding a paired endpoint preserves its original old stub, occurrence,
patch record and chosen list index. Thus the boundary pairings agree under
the explicit occurrence and exterior-wire equivalences. -/
theorem ends_roundTrip (e : C.Wire) (b : Bool) :
    endsEquiv validV validE (exterior tag C slot orient e,b) =
      ⟨occurrences tag (C.ends (e,b)).1, (C.ends (e,b)).2⟩ := by
  apply (liftTag (copyTags tag) (fun j => (T j).Stub)).injective
  apply Sum.inr.inj (α := (Σ j, (T j).Wire) × Bool)
  exact (readEnd_stub validV validE (exterior tag C slot orient e) b).symm.trans
    (readEnd_eq tag C slot orient (.inl e,b))

/-- Decoding an internal wire retains its identity within the occurrence. -/
theorem wire_roundTrip (a : (i : O) × (T (tag i)).Wire) :
    wireEquiv validV validE (interior tag C slot orient a) = ⟨occurrences tag a.1,a.2⟩ := by
  apply (liftTag (copyTags tag) (fun j => (T j).Wire)).injective
  have h := (readEnd_wire validV validE (interior tag C slot orient a) false).symm.trans
    (readEnd_eq tag C slot orient (.inr a,false))
  exact congrArg Prod.fst (Sum.inl.inj h)

end Forward
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.RecordReplacementSmallShape
section
/-! # Numbered replacement ports and the single-role template

The tag in a catalogue port determines one replacement. Within that
replacement the port is exactly one of the internal incidences or one of
the attached old stubs. For a one-vertex replacement only the stubs occur.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

/-- Internal ports and attached stubs, with the catalogue tag omitted. -/
abbrev LocalPort (t : ReplacementTemplate) (v : t.Role) :=
  t.graph.Port v ⊕ {s : t.Stub // t.attach s = v}

variable {J : Type*} (T : J → ReplacementTemplate)

/-- Reinserting the catalogue tag in a port of one replacement. -/
def tagPort (j : J) (v : (T j).Role) : LocalPort (T j) v → RolePort T ⟨j,v⟩
  | .inl p => ⟨.inl (⟨j,p.val.1⟩,p.val.2), congrArg (Sigma.mk j) p.property⟩
  | .inr s => ⟨.inr ⟨j,s.val⟩, congrArg (Sigma.mk j) s.property⟩

private theorem tagPort_bijective (j : J) (v : (T j).Role) : Function.Bijective (tagPort T j v) := by
  constructor
  · rintro (p|s) (q|t) h
    · have e := Sum.inl.inj (congrArg Subtype.val h)
      have hw := (Sigma.mk.inj_iff.mp (congrArg Prod.fst e)).2.eq
      have hb := congrArg (fun z : (Σ j, (T j).Wire) × Bool => z.2) e
      exact congrArg Sum.inl (Subtype.ext (Prod.ext hw hb))
    · have hh := congrArg Subtype.val h
      contradiction
    · have hh := congrArg Subtype.val h
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2.eq)
  · rintro ⟨(⟨⟨k,e⟩,b⟩ | ⟨k,s⟩), h⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inl ⟨(e,b),(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩
    · obtain rfl : k = j := congrArg Sigma.fst h
      exact ⟨.inr ⟨s,(Sigma.mk.inj_iff.mp h).2.eq⟩,rfl⟩

/-- The interface between a catalogue coefficient and a table on one template. -/
def localPortEquiv (a : Σ j, (T j).Role) : RolePort T a ≃ LocalPort (T a.1) a.2 :=
  (Equiv.ofBijective (tagPort T a.1 a.2) (tagPort_bijective T a.1 a.2)).symm

@[simp] theorem localPortEquiv_symm_apply (j : J) (v : (T j).Role) (p : LocalPort (T j) v) :
    (localPortEquiv T ⟨j,v⟩).symm p = tagPort T j v p := rfl

/-- Direction of a local incidence, including the saved old polarity on stubs. -/
def localSide (t : ReplacementTemplate) {v : t.Role} : LocalPort t v → Bool :=
  Sum.elim (fun p => p.val.2) (fun s => t.direction s.val)

@[simp] theorem localPortEquiv_side (a : Σ j, (T j).Role) (p : RolePort T a) :
    localSide (T a.1) (localPortEquiv T a p) = side T p.val := by
  obtain ⟨p,rfl⟩ := (localPortEquiv T a).symm.surjective p
  rw [Equiv.apply_symm_apply]
  cases p <;> rfl

/-- Combine the fixed local numberings of a mixed catalogue into the
port-number lookup used by the replacement decoder. -/
def catalogueNumbering (slot : (a : Σ j, (T j).Role) → LocalPort (T a.1) a.2 ↪ Fin 4) :
    Numbering T := fun a => (localPortEquiv T a).toEmbedding.trans (slot a)

variable {B : Type} (direction : B → Bool)

private def singleGraph : PortGraph Unit Empty := ⟨Empty.elim, Empty.elim⟩

private def singleTree : RootedTreeData singleGraph () where
  edge := {
    toFun v := (v.property (Subsingleton.elim _ _)).elim
    invFun := Empty.elim
    left_inv v := (v.property (Subsingleton.elim _ _)).elim
    right_inv e := nomatch e }
  side _ := false
  at_child v := (v.property (Subsingleton.elim _ _)).elim
  depth _ := 0
  toward_root v := (v.property (Subsingleton.elim _ _)).elim

/-- The direct term of a patch with at most three stubs. Its only role
holds the entire open tensor and every stub retains its old polarity. -/
def singleRole : ReplacementTemplate.{0,0,0} where
  Role := Unit
  Wire := Empty
  Stub := B
  graph := singleGraph
  root := ()
  tree := singleTree
  attach _ := ()
  direction := direction

instance : Fintype (singleRole direction).Role := inferInstanceAs (Fintype Unit)
instance : Fintype (singleRole direction).Wire := inferInstanceAs (Fintype Empty)
instance [Fintype B] : Fintype (singleRole direction).Stub := inferInstanceAs (Fintype B)

@[simp] theorem single_direction (s : B) : (singleRole direction).direction s = direction s := rfl

theorem single_role_count {b : ℕ} (hb : b ≤ 3) :
    Fintype.card (singleRole direction).Role = max 1 (b-2) := by
  change Fintype.card Unit = _
  rw [Fintype.card_unit]
  omega

/-- Every incident port of the single role is one specified exterior stub. -/
def singlePortEquiv (v : Unit) : LocalPort (singleRole direction) v ≃ B where
  toFun
    | .inl p => nomatch p.val.1
    | .inr s => s.val
  invFun s := .inr ⟨s,show () = v from Subsingleton.elim _ _⟩
  left_inv
    | .inl p => nomatch p.val.1
    | .inr _ => rfl
  right_inv _ := rfl

/-- Number the stub ports in their prescribed linear order. -/
def singleNumbering {b : ℕ} (order : B ≃ Fin b) (v : Unit) :
    LocalPort (singleRole direction) v ≃ Fin b := (singlePortEquiv direction v).trans order

@[simp] theorem singleNumbering_stub {b : ℕ} (order : B ≃ Fin b) (v : Unit)
    (s : {s : B // (singleRole direction).attach s = v}) :
    singleNumbering direction order v (.inr s) = order s.val := rfl

/-- This vertex owns the mark exactly when the old patch contained the root. -/
def singleRoleType {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool) : MapType where
  degree := ⟨b, by omega⟩
  root := marked
  direction i := direction (order.symm i)

@[simp] theorem singleRoleType_root {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool) :
    (singleRoleType direction order hb marked).root = marked := rfl

@[simp] theorem singleRoleType_direction {b : ℕ} (order : B ≃ Fin b) (hb : b ≤ 3) (marked : Bool)
    (s : B) : (singleRoleType direction order hb marked).direction (order s) = direction s := by
  exact congrArg direction (order.symm_apply_apply s)

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteSliceRestriction
section
/-!
# Private slice restrictions with individual sites

The common site receives the pair of basis labels. Every matrix at a private
site is an identity, including when its basis indices are multidimensional.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

variable {K S R U I J : Type*} [Field K] [Fintype S] [Fintype R]
  {X : S → Type*} {Y : R → Type*}
  [∀ s, Fintype (X s)] [∀ r, Fintype (Y r)] [Fintype I] [Fintype J]

/-- A matrix at the common site is an ordinary restriction at the full site set. -/
theorem siteRestriction_central_map {V : Type*} [Fintype V]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r))
    (P : Tensor K V (∀ s, X s) (∀ r, Y r)) (A : U → V → K)
    (hA : ∀ u x y, ∑ v, A u v * P v x y = T u x y) : SiteRestriction T P := by
  classical
  refine ⟨A, fun _ x' x => if x = x' then 1 else 0,
    fun _ y' y => if y = y' then 1 else 0, ?_⟩
  funext u x y
  simp only [Tensor.restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]
  simpa [mul_ite, ite_mul] using (hA u x y).symm

/-- The private slice product restricts to the original tensor by maps at the
individual sites of `S` and `R` and one arbitrary matrix at their common site. -/
theorem siteRestriction_private_slice_product
    (T : Tensor K U (∀ s, X s) (∀ r, Y r))
    (left : Module.Basis I K (leftSliceSpace T))
    (right : Module.Basis J K (rightSliceSpace T)) :
    SiteRestriction T
      (fun (p : I × J) x y => (left p.1).val x * (right p.2).val y) := by
  obtain ⟨A, hA⟩ := sliceProduct_coefficients T left right
  apply siteRestriction_central_map _ _ A
  simpa only [Fintype.sum_prod_type] using hA

/-- Every tensor is a local restriction of the product of two copies: one
with all `R` indices at the common site, the other with all `S` indices there.
This uses the literal coordinate slices as the two private tensors. -/
theorem siteRestriction_grouped_product [Fintype U]
    (T : Tensor K U (∀ s, X s) (∀ r, Y r)) :
    SiteRestriction T
      (fun (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) x y =>
        T p.1.1 x p.1.2 * T p.2.1 p.2.2 y) := by
  classical
  let L : (U × (∀ r, Y r)) → (∀ s, X s) → K := fun p x => T p.1 x p.2
  let Rw : (U × (∀ s, X s)) → (∀ r, Y r) → K := fun p => T p.1 p.2
  let left := Module.finBasis K (leftSliceSpace T)
  let right := Module.finBasis K (rightSliceSpace T)
  obtain ⟨core, hcore⟩ := sliceProduct_coefficients T left right
  obtain ⟨P, hP⟩ := (groupedSliceBasis_mutualRestriction L left).2
  obtain ⟨Q, hQ⟩ := (groupedSliceBasis_mutualRestriction Rw right).2
  let A (u : U) (p : (U × (∀ r, Y r)) × (U × (∀ s, X s))) :=
    ∑ ij, core u ij * (P ij.1 p.1 * Q ij.2 p.2)
  apply siteRestriction_central_map _ _ A
  intro u x y
  change ∑ p, A u p * (L p.1 x * Rw p.2 y) = T u x y
  calc
    _ = ∑ ij, ∑ p : (U × (∀ r, Y r)) × (U × (∀ s, X s)),
        (core u ij * (P ij.1 p.1 * Q ij.2 p.2)) * (L p.1 x * Rw p.2 y) := by
      simp only [A, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ ij, core u ij * ((∑ s, P ij.1 s * L s x) * ∑ r, Q ij.2 r * Rw r y) := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = T u x y := by
      simp_rw [hP, hQ]
      rw [Fintype.sum_prod_type]
      apply hcore

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroupedProduct
section
/-!
# Collapsing two private sets in opposite directions

Each grouped placement is regarded as a private tensor on the original set of
sites, by inserting one-dimensional legs. The original tensor is a restriction
of the literal product of these two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Group all `C` indices at the common site and leave one coordinate there
for each original coordinate on `B`. -/
def groupRight (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ c, Y c)) (∀ b, X b) (C → Unit) := fun p x _ => T p.1 x p.2

/-- Group all `B` indices at the common site and retain the `C` coordinates. -/
def groupLeft (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    Tensor K (U × (∀ b, X b)) (B → Unit) (∀ c, Y c) := fun p _ y => T p.1 p.2 y

/-- Doubling, equation `doubling-slices`, at the level of restriction. The
tensor on the right is the sitewise product of the two collapsed placements. -/
theorem restricts_product_collapsed_placements (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).Restricts ((bookRaw (groupRight T)).mul (bookRaw (groupLeft T))) := by
  let P : Tensor K ((U × (∀ c, Y c)) × (U × (∀ b, X b))) (∀ b, X b) (∀ c, Y c) :=
    fun p x y => T p.1.1 x p.1.2 * T p.2.1 p.2.2 y
  have h := (siteRestriction_iff_isRestriction T P).mp (siteRestriction_grouped_product T)
  apply SiteTensor.restrict_trans h
  let e : ∀ i, bookLeg ((U × (∀ c, Y c)) × (U × (∀ b, X b))) X Y i ≃
      bookLeg (U × (∀ c, Y c)) X (fun _ : C => Unit) i ×
        bookLeg (U × (∀ b, X b)) (fun _ : B => Unit) Y i
    | .inl _ => Equiv.refl _
    | .inr (.inl b) => (Equiv.prodUnique (X b) Unit).symm
    | .inr (.inr c) => (Equiv.uniqueProd (Y c) Unit).symm
  exact SiteTensor.restrict_of_equiv e (fun _ => rfl)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SlicePrice
section
/-! # The sum of prices at the two collapsed placements

The product restriction gives an upper bound by the sum of prices of two
private tensors. In each collapsed placement the corresponding private tensor
is obtained by relabeling the coordinates at the common site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation PermutationStretch
open scoped Classical

variable {K : Type*} [Field K] {B C U : Type} [Fintype B] [Fintype C] [Fintype U]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Moving the `C` coordinates to the common site costs nothing for a
placement allowing grouped operations on `C`. -/
theorem SitePriceEval.MonoGroupedC.groupRight_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedC) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupRight T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ c, Y c)) × (C → Unit) → U × (∀ c, Y c)))

/-- Moving the `B` coordinates to the common site in the second placement. -/
theorem SitePriceEval.MonoGroupedB.groupLeft_le {p : SitePriceEval K B C}
    (hp : p.MonoGroupedB) (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    p.value (groupLeft T) ≤ p.value T :=
  hp T (LinearMap.funLeft K K (Prod.fst : (U × (∀ b, X b)) × (B → Unit) → U × (∀ b, X b)))

/-- The collapsed-placement inequality `doubling-slices`. Private agreement
is only needed at the two private tensors obtained from `T`. -/
theorem collapsed_slice_price_le (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.MonoGroupedC) (hc : c.MonoGroupedB)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : T ≠ 0)
    (hagB : a.value (groupRight T) = b.value (groupRight T))
    (hagC : a.value (groupLeft T) = c.value (groupLeft T)) :
    a.value T ≤ b.value T + c.value T := by
  let P (p : U × (∀ c, Y c)) (x : ∀ b, X b) := T p.1 x p.2
  let Q (p : U × (∀ b, X b)) (y : ∀ c, Y c) := T p.1 p.2 y
  have hP : P ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, y)) x)
  have hQ : Q ≠ 0 := fun h => hT (funext fun u => funext fun x => funext fun y =>
    congrFun (congrFun h (u, x)) y)
  calc
    a.value T ≤ a.value (joinedPrivate P Q) := a.mono (siteRestriction_grouped_product T)
    _ = a.value (groupRight T) + a.value (groupLeft T) := value_joinedPrivate a ha P Q hP hQ
    _ = b.value (groupRight T) + c.value (groupLeft T) := by rw [hagB, hagC]
    _ ≤ b.value T + c.value T := add_le_add (hb.groupRight_le T) (hc.groupLeft_le T)

end SpectralBooks
end LinearAlgebra
end OAI
end
