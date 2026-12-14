-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0190
import OAI.Fused.B0189
import OAI.Fused.B0172
import OAI.Fused.B0164
import OAI.Fused.B0112
import OAI.Fused.B0167
import OAI.Fused.B0079x1
import OAI.Fused.B0036

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarPatchRecordChecks
section
/-! # Verification of the extracted patch records -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {n K : ℕ} (M : RootedMap V E) (old : Fin n ↪ V)
  (z : V → A) (hn : 0 < n) (hk : n ≤ K)

/-- The wire denoted by a nonfixed outgoing dart in the old record. -/
def originalEdge (e : (ofSlots M old z hn hk).shape.Wire) : E := (actual M old e.val).1

theorem wire_darts (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    actual M old ((ofSlots M old z hn hk).shape.read (.inl (e,b))) =
      (originalEdge M old z hn hk e,b) := by
  have ht : actual M old e.val = (originalEdge M old z hn hk e,false) := Prod.ext rfl e.property.2
  cases b with
  | false => exact ht
  | true => exact (actual_partner M old e.property.1).trans (congrArg cross ht)

theorem wire_incidence (e : (ofSlots M old z hn hk).shape.Wire) (b : Bool) :
    M.graph.vertex (originalEdge M old z hn hk e) b =
      old ((ofSlots M old z hn hk).toPiece.graph.vertex e b) := by
  let s := (ofSlots M old z hn hk).shape
  exact ((congrArg (fun d : E × Bool => M.graph.vertex d.1 d.2)
    (wire_darts M old z hn hk e b)).symm.trans (actual_owner M old _)).trans
    (congrArg old (s.read_internal_owner e b))

/-- Every internal wire has one record endpoint pair. This includes parallel
wires and the two differently numbered ends of a loop. -/
theorem existsUnique_wire (e : E) (ht : ∃ i, old i = M.graph.tail e)
    (hh : ∃ i, old i = M.graph.head e) :
    ∃! w, originalEdge M old z hn hk w = e := by
  obtain ⟨p,hp⟩ := (actual_range M old (e,false)).mpr ht
  obtain ⟨q,hq⟩ := (actual_range M old (e,true)).mpr hh
  have hc : actual M old q = cross (actual M old p) := by rw [hp,hq]; rfl
  have he : partner M old p ≠ p := fun h => (partner_fixed_iff M old p).1 h ⟨q,hc⟩
  refine ⟨⟨p,he,congrArg Prod.snd hp⟩,congrArg Prod.fst hp,?_⟩
  intro w hw
  exact Subtype.ext (actual_injective M old ((wire_darts M old z hn hk w false).trans
    ((congrArg (fun t => (t,false)) hw).trans hp.symm)))

/-- Read-back from the internal pair table has exactly the original oriented
edge incidences. -/
theorem exists_wire_iff (i j : Fin n) :
    (∃ w, (ofSlots M old z hn hk).toPiece.graph.tail w = i ∧
      (ofSlots M old z hn hk).toPiece.graph.head w = j) ↔
    ∃ e, M.graph.tail e = old i ∧ M.graph.head e = old j := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨_, wire_incidence M old z hn hk w false, wire_incidence M old z hn hk w true⟩
  · rintro ⟨e,ht,hh⟩
    obtain ⟨w,hw,_⟩ := existsUnique_wire M old z hn hk e ⟨i,ht.symm⟩ ⟨j,hh.symm⟩
    refine ⟨w,old.injective ?_,old.injective ?_⟩
    · exact (wire_incidence M old z hn hk w false).symm.trans (hw ▸ ht)
    · exact (wire_incidence M old z hn hk w true).symm.trans (hw ▸ hh)

/-- The internal graph of the record is the induced graph of the patch,
with its vertices in certified name order. -/
def inducedIso (P : Finset V) (name : V ↪ ℕ) (hn : P.Nonempty) (hk : P.card ≤ K) :
    let R := extract M z P name hn hk
    PlanarPatch.underlying R.toPiece.graph.tail R.toPiece.graph.head ≃g
      (PlanarPatch.underlying M.graph.tail M.graph.head).induce (P : Set V) where
  toEquiv := slotOrder P name
  map_rel_iff' := by
    intro i j
    let f := slots P name
    let R := extract M z P name hn hk
    change (f i ≠ f j ∧ ∃ e, (M.graph.tail e = f i ∧ M.graph.head e = f j) ∨
      (M.graph.tail e = f j ∧ M.graph.head e = f i)) ↔
      i ≠ j ∧ ∃ w, (R.toPiece.graph.tail w = i ∧ R.toPiece.graph.head w = j) ∨
        (R.toPiece.graph.tail w = j ∧ R.toPiece.graph.head w = i)
    have hij := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk i j
    have hji := exists_wire_iff M f z (Finset.card_pos.mpr hn) hk j i
    simp only [ne_eq, exists_or]
    exact Iff.and (not_congr f.injective.eq_iff) (hij.symm.or hji.symm)

theorem actual_slot (p : PatchDart (fun i => M.typeAt (old i))) :
    (M.slots _ ⟨actual M old p,rfl⟩).val = p.2.val := by
  let q := (M.num _).symm p.2
  have hslot {v w : V} (p : M.graph.Port v) (q : M.graph.Port w) (h : p.val = q.val) :
      (M.slots v p).val = (M.slots w q).val := by
    rcases p with ⟨p,rfl⟩
    rcases q with ⟨q,rfl⟩
    change p = q at h
    subst q
    rfl
  refine (hslot (⟨actual M old p,rfl⟩ : M.graph.Port _) q rfl).trans ?_
  change ((M.num _) ((M.num _).symm p.2)).val = p.2.val
  exact congrArg Fin.val ((M.num (old p.1)).apply_symm_apply p.2)

/-- An actual connected patch of a passing map, sorted by its certified
names and with one common identifier, passes every test inside its record. -/
theorem extract_valid {I : Type*} (T : MapLabelTests A) (pass : T.Pass M z)
    (P : Finset V) (hconn : PlanarPatch.Connected M.graph.tail M.graph.head P)
    (hn : P.Nonempty) (hk : P.card ≤ K) (readName : A → ℕ) (name : V ↪ ℕ)
    (hnames : ∀ v, readName (z v) = name v) (patch : A → I)
    (hpatch : ∀ v ∈ P, ∀ w ∈ P, patch (z v) = patch (z w)) :
    (extract M z P name hn hk).Valid readName patch T.vertex T.edge := by
  let f := slots P name
  let R := extract M z P name hn hk
  refine ⟨?_,?_,(inducedIso M z P name hn hk).connected_iff.mpr hconn,?_,?_,?_⟩
  · change StrictMono (fun i => readName (z (f i)))
    intro i j hij
    change readName (z (f i)) < readName (z (f j))
    rw [hnames (f i), hnames (f j)]
    exact slotOrder_strict P name hij
  · exact fun i j => hpatch _ (slotOrder P name i).property _ (slotOrder P name j).property
  · intro i j hi hj
    apply f.injective
    exact (of_decide_eq_true hi).trans (of_decide_eq_true hj).symm
  · exact fun i => pass.1 _
  · intro w
    let e := originalEdge M f z (Finset.card_pos.mpr hn) hk w
    have hd (b : Bool) := wire_darts M f z (Finset.card_pos.mpr hn) hk w b
    have hv (b : Bool) := wire_incidence M f z (Finset.card_pos.mpr hn) hk w b
    have hs (b : Bool) : (M.slots _ ⟨(e,b),rfl⟩).val = (R.shape.read (.inl (w,b))).2.val :=
      (congrArg (fun d : E × Bool => (M.slots _ ⟨d,rfl⟩).val) (hd b).symm).trans (actual_slot M f _)
    have h := pass.2 e
    change T.edge _ _ (z (f (R.toPiece.graph.tail w))) (z (f (R.toPiece.graph.head w)))
    convert h using 1
    · exact Fin.ext (hs false).symm
    · exact Fin.ext (hs true).symm
    · exact congrArg z (hv false).symm
    · exact congrArg z (hv true).symm

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblyIncidence
section
/-! # Darts of a glued ribbon graph

In occurrence coordinates each vertex rotation is computed in its own piece.
Internal wires switch their two sides in the piece. Exterior wires switch two
named stubs according to the common boundary pairing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm

namespace PortGraph

private theorem finCongr_rotate {m n : ℕ} (h : m = n) (x : Fin m) :
    finCongr h (finRotate m x) = finRotate n (finCongr h x) := by subst n; rfl

namespace StubPairing

universe u
variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))

abbrev PieceDart (j : J) := ((P j).Edge × Bool) ⊕ S j

/-- The exterior partner of a named stub, including its destination occurrence. -/
def stubMate : Perm (Σ j, S j) := C.ends.permCongr PortGraph.cross

/-- Internal darts switch in place, exterior darts follow the boundary pairing. -/
def pairedDart : (Σ j, PieceDart P j) → Σ j, PieceDart P j
  | ⟨j,.inl q⟩ => ⟨j,.inl (PortGraph.cross q)⟩
  | ⟨j,.inr s⟩ => let t := C.stubMate ⟨j,s⟩; ⟨t.1, .inr t.2⟩

theorem dartEquiv_cross (p : C.Edge P × Bool) :
    C.dartEquiv P (PortGraph.cross p) = C.pairedDart P (C.dartEquiv P p) := by
  rcases p with ⟨e | ⟨j,e⟩, b⟩
  · let inj : (Σ j, S j) → Σ j, PieceDart P j := fun t => ⟨t.1,.inr t.2⟩
    exact congrArg inj (by simp [stubMate] :
      C.ends (PortGraph.cross (e,b)) = C.stubMate (C.ends (e,b)))
  · rfl

/-- Embed the two sides of each cut wire in the assembled set of darts. -/
def exteriorMark : C.Wire × Bool ↪ C.Edge P × Bool where
  toFun q := (.inl q.1,q.2)
  inj' := by rintro ⟨e,b⟩ ⟨e',b'⟩ h; simpa using h

/-- Embed a stub by recovering its cut wire and side through the pairing. -/
def stubMark : (Σ j, S j) ↪ C.Edge P × Bool :=
  C.ends.symm.toEmbedding.trans (C.exteriorMark P)

theorem dartEquiv_stubMark (s : Σ j, S j) :
    C.dartEquiv P (C.stubMark P s) = ⟨s.1, Sum.inr s.2⟩ := by
  obtain ⟨⟨e,b⟩,rfl⟩ := C.ends.surjective s
  change C.dartEquiv P (C.exteriorMark P (C.ends.symm (C.ends (e,b)))) = _
  rw [C.ends.symm_apply_apply]
  rfl

/-- Cross just the cut wires, fixing both sides of every internal wire. -/
def outsidePairing : Perm (C.Edge P × Bool) :=
  Function.Involutive.toPerm (fun q => match q with
    | (.inl e,b) => (.inl e,!b)
    | (.inr e,b) => (.inr e,b)) (by rintro ⟨e|e,b⟩ <;> cases b <;> rfl)

theorem outsidePairing_mark (q : C.Wire × Bool) :
    C.outsidePairing P (C.exteriorMark P q) = C.exteriorMark P (PortGraph.cross q) := rfl

theorem outsidePairing_off_mark (x : C.Edge P × Bool) (h : x ∉ Set.range (C.exteriorMark P)) :
    C.outsidePairing P x = x := by
  rcases x with ⟨e|e,b⟩
  · exact False.elim (h ⟨(e,b),rfl⟩)
  · rfl

theorem outsidePairing_apply (x : C.Edge P × Bool) :
    C.outsidePairing P x = if (C.dartEquiv P x).1 = (C.dartEquiv P (PortGraph.cross x)).1
      then x else PortGraph.cross x := by
  rcases x with ⟨e|⟨j,e⟩,b⟩
  · cases b
    · exact (ite_eq_right (C.cross e)).symm
    · exact (ite_eq_right (C.cross e).symm).symm
  · exact (ite_eq_left rfl).symm

theorem outsidePairing_support_card [Fintype J] :
    (C.outsidePairing P).support.card = Fintype.card (C.Wire × Bool) := by
  let a : C.Wire × Bool ≃ ↥(C.outsidePairing P).support :=
    { toFun := fun q => ⟨C.exteriorMark P q, mem_support.mpr (by
        rw [C.outsidePairing_mark]
        exact (C.exteriorMark P).injective.ne (by cases q with | mk e b => cases b <;> intro h; all_goals cases h))⟩
      invFun := by
        rintro ⟨⟨e|e,b⟩,h⟩
        · exact (e,b)
        · exact False.elim ((mem_support.mp h) rfl)
      left_inv := by rintro ⟨e,b⟩; rfl
      right_inv := by rintro ⟨⟨e|e,b⟩,h⟩; exact rfl; exact False.elim ((mem_support.mp h) rfl) }
  simpa only [Fintype.card_coe] using (Fintype.card_congr a).symm

/-- Apply independent permutations of the piece darts in global edge coordinates. -/
def liftPiecePerm (f : ∀ j, Perm (PieceDart P j)) : Perm (C.Edge P × Bool) :=
  (C.dartEquiv P).symm.permCongr (Equiv.sigmaCongrRight f)

theorem dartEquiv_liftPiecePerm (f : ∀ j, Perm (PieceDart P j)) (x : C.Edge P × Bool) :
    C.dartEquiv P (C.liftPiecePerm P f x) = Equiv.sigmaCongrRight f (C.dartEquiv P x) :=
  (C.dartEquiv P).apply_symm_apply _

/-- Cross the internal wires of this occurrence and fix its boundary stubs. -/
def insideMate (j : J) : Perm (PieceDart P j) := Equiv.sumCongr PortGraph.cross (Equiv.refl _)

theorem liftPiecePerm_subpairing (f : ∀ j, Perm (PieceDart P j))
    (hf : ∀ j d, f j d = d ∨ f j d = insideMate P j d) (x : C.Edge P × Bool) :
    C.liftPiecePerm P f x = x ∨ C.liftPiecePerm P f x = PortGraph.cross x := by
  let e := C.dartEquiv P
  rcases hf (e x).1 (e x).2 with h | h
  · left
    apply e.injective
    exact (C.dartEquiv_liftPiecePerm P f x).trans (congrArg (Sigma.mk _) h)
  · rcases x with ⟨a | ⟨j,a⟩,b⟩
    · exact Or.inl (e.injective ((C.dartEquiv_liftPiecePerm P f _).trans (congrArg (Sigma.mk _) h)))
    · exact Or.inr (e.injective ((C.dartEquiv_liftPiecePerm P f _).trans (congrArg (Sigma.mk _) h)))

theorem inside_disjoint_outside : (C.liftPiecePerm P (insideMate P)).Disjoint (C.outsidePairing P) := by
  rintro ⟨e|⟨j,e⟩, b⟩
  · left
    apply (C.dartEquiv P).injective
    exact C.dartEquiv_liftPiecePerm P _ _
  · exact Or.inr rfl

/-- Crossing all internal wires followed by the boundary matching gives the full edge pairing. -/
theorem inside_mul_outsidePairing :
    C.liftPiecePerm P (insideMate P) * C.outsidePairing P = PortGraph.cross := by
  apply Equiv.ext
  rintro ⟨e|⟨j,e⟩, b⟩
  all_goals
    apply (C.dartEquiv P).injective
    rw [mul_apply, dartEquiv_liftPiecePerm]
    rfl

/-- Collect the ports of a single piece at their vertices. -/
def piecePorts (j : J) : (Σ v, LocalPort P j v) ≃ PieceDart P j :=
  (Equiv.sigmaCongrRight fun v => (Equiv.subtypeSum
    (p := fun q => owner P j q = v)).symm).trans (Equiv.sigmaFiberEquiv (owner P j))

theorem dartEquiv_port (j : J) (v : (P j).Vertex) (p : (C.assemble P).Port ⟨j,v⟩) :
    C.dartEquiv P p.val = ⟨j, piecePorts P j ⟨v,C.portEquiv P j v p⟩⟩ := by
  obtain ⟨t,rfl⟩ := (C.portEquiv P j v).symm.surjective p
  rw [Equiv.apply_symm_apply]
  rcases t with x | x
  · exact (C.dartEquiv P).apply_symm_apply ⟨j,.inl x.val⟩
  · exact (C.dartEquiv P).apply_symm_apply ⟨j,.inr x.val⟩

variable [∀ j, Fintype (S j)]

abbrev PieceNumbering := ∀ j v, LocalPort P j v ≃ Fin (Fintype.card (LocalPort P j v))

/-- The permutation on a piece obtained by turning in its given port order. -/
def pieceTurn (num : PieceNumbering P) (j : J) : Perm (PieceDart P j) :=
  (piecePorts P j).permCongr (Equiv.sigmaCongrRight fun v =>
    (num j v).symm.permCongr (finRotate _))

theorem pieceTurn_port (num : PieceNumbering P) (j : J) (v : (P j).Vertex) (p : LocalPort P j v) :
    pieceTurn P num j (piecePorts P j ⟨v,p⟩) =
      piecePorts P j ⟨v, (num j v).symm (finRotate _ (num j v p))⟩ := by
  simp [pieceTurn]

variable [Fintype J]

private theorem portEquiv_successor (num : PieceNumbering P) (j : J) (v : (P j).Vertex)
    (p : (C.assemble P).Port ⟨j,v⟩) :
    C.portEquiv P j v ((C.assembleNumbering P num).successor ⟨j,v⟩ p) =
      (num j v).symm (finRotate _ (num j v (C.portEquiv P j v p))) := by
  let e := C.portEquiv P j v
  let n := num j v
  let a := finCongr (C.card_assemble_port P j v).symm
  change e (e.symm (n.symm (a.symm (finRotate _ (a (n (e p))))))) = n.symm _
  rw [e.apply_symm_apply, ← finCongr_rotate, Equiv.symm_apply_apply]

theorem dartEquiv_assemble_turn (num : PieceNumbering P) (p : C.Edge P × Bool) :
    C.dartEquiv P ((C.assembleNumbering P num).turn p) =
      Equiv.sigmaCongrRight (pieceTurn P num) (C.dartEquiv P p) := by
  suffices h : ∀ (v : Vertex P) (q : (C.assemble P).Port v),
      C.dartEquiv P ((C.assembleNumbering P num).turn q.val) =
        Equiv.sigmaCongrRight (pieceTurn P num) (C.dartEquiv P q.val) from h _ ⟨p,rfl⟩
  rintro ⟨j,v⟩ q
  rw [Numbering.turn_port, C.dartEquiv_port P j v q, C.dartEquiv_port, C.portEquiv_successor]
  exact congrArg (Sigma.mk j) (pieceTurn_port P num j v _).symm

omit [∀ j, Fintype (S j)]

/-- Rotate each vertex after switching along the edges of a local forest. -/
def turnAfterForest (num : (C.assemble P).Numbering) (f : ∀ j, Perm (PieceDart P j)) :
    Perm (C.Edge P × Bool) :=
  num.turn * (C.dartEquiv P).symm.permCongr (Equiv.sigmaCongrRight f)

theorem dartEquiv_turnAfterForest (num : (C.assemble P).Numbering)
    (t f : ∀ j, Perm (PieceDart P j))
    (ht : ∀ p, C.dartEquiv P (num.turn p) = Equiv.sigmaCongrRight t (C.dartEquiv P p))
    (p : C.Edge P × Bool) :
    C.dartEquiv P (C.turnAfterForest P num f p) =
      Equiv.sigmaCongrRight (fun j => t j * f j) (C.dartEquiv P p) := by
  simp only [turnAfterForest, mul_apply, ht, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

theorem card_vertices : Fintype.card (Vertex P) = ∑ j, Fintype.card (P j).Vertex :=
  Fintype.card_sigma

theorem card_edges : Fintype.card (C.Edge P) = Fintype.card C.Wire + ∑ j, Fintype.card (P j).Edge := by
  simp [Edge, Fintype.card_sigma]

section OccurrenceCycles

open HyperbolicObstruction.PictureSwitch

variable {D I : Type*} {L : I → Type*}
    (e : D ≃ Σ i, L i) (g : Perm D) (p : ∀ i, Perm (L i))
    (h : ∀ d, e (g d) = Equiv.sigmaCongrRight p (e d))

include h

/-- An assembled orbit is classified by its occurrence and its local orbit. -/
theorem sameCycle_iff_pieceClass (x y : D) :
    g.SameCycle x y ↔ (⟨(e x).1,Quotient.mk _ (e x).2⟩ : Σ i, VertexClasses (p i)) =
      ⟨(e y).1,Quotient.mk _ (e y).2⟩ := by
  let c : (Σ i, L i) → Σ i, VertexClasses (p i) := fun d => ⟨d.1, Quotient.mk _ d.2⟩
  constructor
  · intro hh
    apply sameCycle_one.mp (semiconj_perm_sameCycle (t := (1 : Perm (Σ i, VertexClasses (p i))))
      (j := fun d => c (e d)) ?_ hh)
    intro d
    rw [h]
    exact congrArg (Sigma.mk (e d).1) (Quotient.sound (SameCycle.rfl (f := p (e d).1)).apply_left)
  · have lift (i : I) (z : L i) : e.symm ⟨i,p i z⟩ = g (e.symm ⟨i,z⟩) := by
      apply e.injective
      simp only [h,Equiv.apply_symm_apply]
      rfl
    obtain ⟨⟨a,x⟩,rfl⟩ := e.symm.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := e.symm.surjective y
    change c (e (e.symm ⟨a,x⟩)) = c (e (e.symm ⟨b,y⟩)) → _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    intro he
    obtain rfl : a = b := congrArg Sigma.fst he
    exact semiconj_perm_sameCycle (j := fun z => e.symm ⟨a,z⟩) (lift a)
      (Quotient.exact (Sigma.mk.inj_iff.mp he).2.eq)

/-- When every local contour has a single orbit, two darts lie on the same
assembled contour precisely when their occurrences coincide. -/
theorem sameCycle_iff_piece (hc : ∀ i (x y : L i), (p i).SameCycle x y) (x y : D) :
    g.SameCycle x y ↔ (e x).1 = (e y).1 := by
  rw [sameCycle_iff_pieceClass e g p h]
  refine ⟨congrArg Sigma.fst, ?_⟩
  generalize e x = a; generalize e y = b
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  rintro rfl
  exact congrArg (Sigma.mk a) (Quotient.sound (hc a x y))

variable [Fintype D] [Fintype I] [∀ i, Fintype (L i)] [DecidableEq D] [∀ i, DecidableEq (L i)]

/-- The assembly cycle count is additive over its occurrence permutations. -/
theorem cycles_of_piecePerm : cycles g = ∑ i, cycles (p i) := by
  let (i : I) := Fintype.ofFinite (VertexClasses (p i))
  let c : D → Σ i, VertexClasses (p i) := fun x => ⟨(e x).1, Quotient.mk _ (e x).2⟩
  have hs : Function.Surjective c := by
    rintro ⟨i,q⟩
    obtain ⟨d,rfl⟩ := Quotient.exists_rep q
    let cls : (Σ i, L i) → Σ i, VertexClasses (p i) := fun z => ⟨z.1, Quotient.mk _ z.2⟩
    exact ⟨e.symm ⟨i,d⟩, congrArg cls (e.apply_symm_apply _)⟩
  rw [cycles_of_classifier g c (sameCycle_iff_pieceClass e g p h) hs, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cycles_eq_card_classes,Nat.card_eq_fintype_card]

/-- The support consists exactly of the moved darts in each piece. -/
theorem support_card_of_piecePerm : g.support.card = ∑ i, (p i).support.card := by
  let forget : (Σ i, ↥(p i).support) → Σ i, L i := fun z => ⟨z.1,z.2.val⟩
  have inj : Function.Injective forget := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl : i = j := congrArg Sigma.fst he
    exact congrArg (Sigma.mk i) (Subtype.ext (Sigma.mk.inj_iff.mp he).2.eq)
  let a : ↥g.support ≃ Σ i, ↥(p i).support :=
    { toFun := fun ⟨d,hd⟩ => ⟨(e d).1, (e d).2, mem_support.mpr fun hh =>
        mem_support.mp hd (e.injective ((h d).trans (congrArg (Sigma.mk _) hh)))⟩
      invFun := fun ⟨i,d⟩ => ⟨e.symm ⟨i,d.val⟩, mem_support.mpr fun he =>
        mem_support.mp d.property (by
          have ht := (h (e.symm ⟨i,d.val⟩)).symm.trans (congrArg e he)
          simp only [Equiv.apply_symm_apply] at ht
          exact (Sigma.mk.inj_iff.mp ht).2.eq)⟩
      left_inv := fun d => Subtype.ext (e.symm_apply_apply d.val)
      right_inv := by
        rintro ⟨i,⟨d,hd⟩⟩
        exact inj (e.apply_symm_apply _) }
  simpa only [Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr a

end OccurrenceCycles

end StubPairing

namespace PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- The old records rotate by the successor in each recorded list of slots. -/
def recordTurn (j : J) : Perm (StubPairing.PieceDart (pieces R) j) :=
  (R j).shape.endEquiv.symm.permCongr (Equiv.sigmaCongrRight fun _ => finRotate _)

private theorem namedDarts_port (v : vertices R) (p : (graph R C).Port v) :
    namedDarts R C p.val = ⟨v, slotEquiv R C v p⟩ := by
  obtain ⟨w,i⟩ := v
  have ho := (namedDarts_owner R C p.val).trans p.property
  have hv := slotEquiv_val R C p
  generalize namedDarts R C p.val = q at ho hv ⊢
  obtain ⟨q,k⟩ := q
  obtain rfl : q = ⟨w,i⟩ := ho
  exact congrArg (Sigma.mk _) (Fin.ext hv.symm)

variable [Fintype J] (r : vertices R) (hc : (graph R C).ConnectedFrom r)

theorem namedDarts_asMap_turn (p : C.Edge (pieces R) × Bool) :
    namedDarts R C ((asMap R C r hc).num.turn p) =
      Equiv.sigmaCongrRight (fun _ => finRotate _) (namedDarts R C p) := by
  let M := asMap R C r hc
  suffices h : ∀ v (q : (graph R C).Port v), namedDarts R C (M.num.turn q.val) =
      Equiv.sigmaCongrRight (fun _ => finRotate _) (namedDarts R C q.val) from h _ ⟨p,rfl⟩
  intro v q
  rw [M.num.turn_port q, namedDarts_port R C v q, namedDarts_port R C v (M.num.successor v q)]
  apply congrArg (Sigma.mk v)
  have deg : ((R v.1).shape.typeAt v.2).degree.val = Fintype.card ((graph R C).Port v) := by
    rw [Fintype.card_congr (slotEquiv R C v), Fintype.card_fin]
  let e := slotEquiv R C v
  let a := finCongr deg
  change e (e.symm (a.symm (finRotate _ (a (e q))))) = _
  rw [e.apply_symm_apply, ← finCongr_rotate, Equiv.symm_apply_apply]

/-- In occurrence coordinates the old map turns entirely inside its record. -/
theorem dartEquiv_asMap_turn (p : C.Edge (pieces R) × Bool) :
    C.dartEquiv (pieces R) ((asMap R C r hc).num.turn p) =
      Equiv.sigmaCongrRight (recordTurn R) (C.dartEquiv (pieces R) p) := by
  let e := C.dartEquiv (pieces R)
  let n := namedDarts R C
  apply (e.symm.trans n).injective
  change n (e.symm (e _)) = n (e.symm _)
  rw [e.symm_apply_apply, namedDarts_asMap_turn]
  change _ = ((e.symm.trans n) (Equiv.sigmaCongrRight (recordTurn R) (e p)))
  suffices h : ∀ d, Equiv.sigmaCongrRight (fun _ => finRotate _) ((e.symm.trans n) d) =
      (e.symm.trans n) (Equiv.sigmaCongrRight (recordTurn R) d) by
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply] using h (e p)
  rintro ⟨j,d⟩
  dsimp only [e, n, namedDarts, Equiv.trans_apply]
  simp only [Equiv.apply_symm_apply]
  change (⟨⟨j,((R j).shape.endEquiv d).1⟩, finRotate _ ((R j).shape.endEquiv d).2⟩ :
      Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val) =
    ⟨⟨j, ((R j).shape.endEquiv (recordTurn R j d)).1⟩, ((R j).shape.endEquiv (recordTurn R j d)).2⟩
  have ht : (R j).shape.endEquiv (recordTurn R j d) = Equiv.sigmaCongrRight
      (fun _ => finRotate _) ((R j).shape.endEquiv d) := (R j).shape.endEquiv.apply_symm_apply _
  rw [ht]
  rfl

end PatchRecord
end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblyReturn
section
/-! # Reading each patch's stub order in the glued map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery

universe u
variable {J : Type u} {S : J → Type u} (P : ∀ i, OpenPiece (S i)) [∀ i, Fintype (S i)]

/-- Local rotations and the selected spanning tree. The final two conditions
say that the selected bands merge the incident vertex disks into one disk. -/
structure PieceDiskData where
  turn : ∀ i, Perm (PieceDart P i)
  forest : ∀ i, Perm (PieceDart P i)
  subpair : ∀ i x, forest i x = x ∨ forest i x = insideMate P i x
  oneBoundary : ∀ i x y, (turn i * forest i).SameCycle x y
  cost : ∀ i, 2 * (cycles (turn i) - cycles (turn i * forest i)) = ((forest i).support.card : ℤ)

variable (C : StubPairing S) [Fintype J]

omit [Fintype J] in
theorem localCover (A : PieceDiskData P) (live : ∀ i, Nonempty (S i)) (i : J) :
    Covers (A.turn i * A.forest i) (Function.Embedding.inr : S i ↪ PieceDart P i) :=
  fun x => ⟨(live i).some, A.oneBoundary i x _⟩

/-- Return at a named stub inside its record or its replacement tree. -/
def PieceDiskData.stubTurn (A : PieceDiskData P) (live : ∀ i, Nonempty (S i)) (i : J) : Perm (S i) :=
  onStubs _ _ (localCover P A live i)

variable (num : (C.assemble P).Numbering) (A : PieceDiskData P)
  (hturn : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
  (live : ∀ i, Nonempty (S i))

private def pieceIn (i : J) (x : PieceDart P i) := (C.dartEquiv P).symm ⟨i,x⟩

include hturn in
private theorem pieceIn_turn (i : J) (x : PieceDart P i) :
    pieceIn P C i ((A.turn i * A.forest i) x) = C.turnAfterForest P num A.forest (pieceIn P C i x) := by
  apply (C.dartEquiv P).injective
  rw [C.dartEquiv_turnAfterForest P num A.turn A.forest hturn]
  simp only [pieceIn, Equiv.apply_symm_apply]
  rfl

omit [∀ i, Fintype (S i)] [Fintype J] in
private theorem pieceIn_mark (i : J) (s : S i) :
    pieceIn P C i (.inr s) = C.stubMark P ⟨i,s⟩ := by
  apply (C.dartEquiv P).injective
  rw [C.dartEquiv_stubMark]
  exact (C.dartEquiv P).apply_symm_apply _

omit [∀ i, Fintype (S i)] [Fintype J] in
private theorem pieceIn_reflect (i : J) (x : PieceDart P i)
    (h : pieceIn P C i x ∈ Set.range (C.stubMark P)) :
    x ∈ Set.range (Function.Embedding.inr : S i ↪ PieceDart P i) := by
  obtain ⟨⟨k,t⟩,h⟩ := h
  have hh := congrArg (C.dartEquiv P) h
  rw [C.dartEquiv_stubMark] at hh
  change (⟨k,.inr t⟩ : Σ i, PieceDart P i) = C.dartEquiv P ((C.dartEquiv P).symm ⟨i,x⟩) at hh
  rw [Equiv.apply_symm_apply] at hh
  cases hh
  exact ⟨_,rfl⟩

include hturn live in
theorem assembledCover : Covers (C.turnAfterForest P num A.forest) (C.stubMark P) := by
  intro x
  obtain ⟨⟨i,z⟩,rfl⟩ := (C.dartEquiv P).symm.surjective x
  let s := (live i).some
  refine ⟨⟨i,s⟩, ?_⟩
  rw [← pieceIn_mark]
  exact semiconj_perm_sameCycle (pieceIn_turn P C num A hturn i) (A.oneBoundary i z (.inr s))

include hturn in
theorem assembled_onStubs :
    onStubs _ _ (assembledCover P C num A hturn live) = Equiv.sigmaCongrRight (A.stubTurn P live) := by
  apply Equiv.ext
  rintro ⟨i,s⟩
  exact onStubs_map _ _ _ _ (localCover P A live i) (assembledCover P C num A hturn live)
    (pieceIn P C i) (Sigma.mk i) (pieceIn_turn P C num A hturn i)
    (pieceIn_mark P C i) (pieceIn_reflect P C i) s

include hturn in
/-- Once interpatch edges are restored, the entire face count is computed on
the common set of stubs, by alternating their pairing with the local rotations. -/
theorem closedFaceCount :
    cycles (C.turnAfterForest P num A.forest * C.outsidePairing P) =
      cycles (Equiv.sigmaCongrRight (A.stubTurn P live) * C.stubMate) := by
  let p := C.turnAfterForest P num A.forest
  have hc := assembledCover P C num A hturn live
  rw [← assembled_onStubs P C num A hturn live]
  apply cycles_close p (C.stubMark P) hc C.stubMate (p * C.outsidePairing P)
  · intro s
    apply congrArg p
    change C.outsidePairing P (C.exteriorMark P (C.ends.symm s)) =
      C.exteriorMark P (C.ends.symm (C.stubMate s))
    rw [C.outsidePairing_mark]
    simp [stubMate]
  · intro x hx
    change p (C.outsidePairing P x) = p x
    apply congrArg p
    apply C.outsidePairing_off_mark
    rintro ⟨q,rfl⟩
    exact hx ⟨C.ends q, by simp [stubMark]⟩

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblyForest
section
/-! # Euler counts for an assembly of patch forests

A turn and a forest step preserve the occurrence coordinate. Their cycle
counts and the number of moved forest darts therefore sum over the pieces.
Each connected disk contour has one cycle in its occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]
    (C : StubPairing S) (P : ∀ i, OpenPiece (S i))
    (num : (C.assemble P).Numbering) (t f : ∀ i, Perm (PieceDart P i))
    (ht : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight t (C.dartEquiv P x))

include ht in
/-- Each local tree contraction decreases its vertex count once per band.
The global forest accounts for exactly that many pairs of moved darts. -/
theorem assembly_forest_cost
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i * f i)) = ((f i).support.card : ℤ)) :
    2 * (cycles num.turn - cycles (num.turn * C.liftPiecePerm P f)) =
      ((C.liftPiecePerm P f).support.card : ℤ) := by
  have h₁ : cycles num.turn = ∑ i, cycles (t i) := by
    simpa only [cycles_eq_card_classes] using cycles_of_piecePerm (C.dartEquiv P) num.turn t ht
  have h₂ : cycles (num.turn * C.liftPiecePerm P f) = ∑ i, cycles (t i * f i) := by
    simpa only [cycles_eq_card_classes] using cycles_of_piecePerm (C.dartEquiv P)
      (num.turn * C.liftPiecePerm P f) _ (C.dartEquiv_turnAfterForest P num t f ht)
  have h₃ : (C.liftPiecePerm P f).support.card = ∑ i, (f i).support.card := by
    convert! support_card_of_piecePerm (C.dartEquiv P) (C.liftPiecePerm P f) f
      (C.dartEquiv_liftPiecePerm P f) using 1
  rw [h₁,h₂,h₃,Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hcost i

variable (orbit : ∀ i (a b : PieceDart P i), (t i * f i).SameCycle a b)

include ht orbit in
omit [∀ i, Fintype (S i)] in
/-- The cycles after the forest step are exactly the occurrence fibers. -/
theorem assembly_forest_orbit (x y : C.Edge P × Bool) :
    (num.turn * C.liftPiecePerm P f).SameCycle x y ↔ (C.dartEquiv P x).1 = (C.dartEquiv P y).1 :=
  sameCycle_iff_piece (C.dartEquiv P) _ _ (C.dartEquiv_turnAfterForest P num t f ht) orbit x y

include ht orbit in
omit [∀ i, Fintype (S i)] in
/-- When every occurrence has a stub, no occurrence disappears from the
count of disk contours. -/
theorem assembly_forest_cycles (stubs : ∀ i, Nonempty (S i)) :
    cycles (num.turn * C.liftPiecePerm P f) = Fintype.card J := by
  apply cycles_of_classifier _ (fun x => (C.dartEquiv P x).1) (C.assembly_forest_orbit P num t f ht orbit)
  intro i
  exact ⟨C.stubMark P ⟨i,(stubs i).some⟩, congrArg Sigma.fst (C.dartEquiv_stubMark P _)⟩

include ht orbit in
/-- Euler's equation for a spherical assembly with the selected internal
forest and the original pairing of exterior stubs. -/
theorem assembly_forest_euler
    (sub : ∀ i d, f i d = d ∨ f i d = insideMate P i d)
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i*f i)) = ((f i).support.card : ℤ))
    (hs : num.rotation.picture.GenusZero) :
    cycles (num.turn * C.liftPiecePerm P f) +
      cycles ((num.turn * C.liftPiecePerm P f) * C.outsidePairing P) -
      ((C.outsidePairing P).support.card : ℤ)/2 =
      2 * (Nat.card (Quotient num.rotation.picture.components) : ℤ) := by
  let M := num.rotation.picture
  have hv : M.vertex = num.turn := num.rotation.picture_vertex
  have cost := C.assembly_forest_cost P num t f ht hcost
  rw [← hv] at cost ⊢
  apply PlanarSurgery.forest_euler_of_fibers M (fun x => (C.dartEquiv P x).1)
    (C.liftPiecePerm P f) (C.outsidePairing P) (C.liftPiecePerm_subpairing P f sub) _ _
    (C.outsidePairing_apply P) _ (by omega) hs
  · intro x
    rw [hv,ht]
    rfl
  · intro x
    rw [C.dartEquiv_liftPiecePerm]
    rfl
  · rw [hv]
    exact C.assembly_forest_orbit P num t f ht orbit

include ht in
/-- When the pieces themselves are trees, the equality on contours is
equivalent to sphericity of the glued numbered map. -/
theorem assembly_inside_euler_iff
    (hcost : ∀ i, 2 * (cycles (t i) - cycles (t i * insideMate P i)) = ((insideMate P i).support.card : ℤ)) :
    (cycles (num.turn * C.liftPiecePerm P (insideMate P)) +
      cycles ((num.turn * C.liftPiecePerm P (insideMate P)) * C.outsidePairing P) -
      ((C.outsidePairing P).support.card : ℤ)/2 =
      2 * (Nat.card (Quotient num.rotation.picture.components) : ℤ)) ↔ num.rotation.picture.GenusZero := by
  let M := num.rotation.picture
  have hv : M.vertex = num.turn := num.rotation.picture_vertex
  have cost := C.assembly_forest_cost P num t (insideMate P) ht hcost
  rw [← hv] at cost ⊢
  apply PlanarSurgery.forest_euler_iff_of_full M _ _
    (C.liftPiecePerm_subpairing P _ fun _ _ => Or.inr rfl) _ (C.inside_mul_outsidePairing P) (by omega)
  rintro ⟨e | e,b⟩
  · left
    apply (C.dartEquiv P).injective
    rw [C.dartEquiv_liftPiecePerm]
    rfl
  · exact Or.inr rfl

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentVertexCycles
section
/-! # Vertex cycles and internal darts of a trivalent replacement tree -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch
namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q : ℕ} (t : TrivalentTree K d q)

private theorem positivePosition_sameCycle (x y : Option Bool) :
    positivePosition.SameCycle x y := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The three positions at a branch form exactly one vertex cycle. -/
theorem cycles_positiveTurn (h : [] ∈ t.branchAddresses) :
    cycles (t.positiveTurn h) = Fintype.card t.Role := by
  let e := (t.treeEndEquiv h).trans (sigmaEquivProd t.Role (Option Bool)).symm
  have turn (a : t.TreeEnd) :
      e (t.positiveTurn h a) = Equiv.sigmaCongrRight (fun _ : t.Role => positivePosition) (e a) := by
    simp only [e, positiveTurn, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  apply cycles_of_classifier _ (fun a => (e a).1)
    (PortGraph.StubPairing.sameCycle_iff_piece e _ _ turn (fun _ => positivePosition_sameCycle))
  exact fun v => ⟨e.symm ⟨v,none⟩, congrArg Sigma.fst (e.apply_symm_apply _)⟩

/-- Each internal wire contributes both its darts to the support; every stub is fixed. -/
theorem internalPairing_support_card :
    t.internalPairing.support.card = 2 * Fintype.card t.InternalWire := by
  have hs : t.internalPairing.support =
      Finset.univ.map (Function.Embedding.inl : t.InternalWire × Bool ↪ t.TreeEnd) := by
    ext e
    rcases e with ⟨w, _ | _⟩ | s <;> simp [internalPairing, mem_support, Finset.mem_map]
  rw [hs, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarSingleOccurrence
section
/-! # Sphericity of a single replacement disk

There are no exterior wires when the assembly has just one occurrence. Its
tree contour is both the contracted vertex and its only face if any darts
exist. With no darts all terms of the picture Euler equation vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]

theorem singleOccurrence_spherical [Subsingleton J] (C : StubPairing S) (P : ∀ i, OpenPiece (S i))
    (num : (C.assemble P).Numbering) (A : PieceDiskData P)
    (ht : ∀ x, C.dartEquiv P (num.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
    (r : Vertex P) (hc : (C.assemble P).ConnectedFrom r) (full : A.forest = insideMate P) :
    num.rotation.picture.GenusZero := by
  cases isEmpty_or_nonempty (C.Edge P) with
  | inl h => simp [PictureMap.GenusZero, PictureMap.euler, cycles_eq_card_classes]
  | inr h =>
    have hout : C.outsidePairing P = 1 := by
      apply Equiv.ext
      intro x
      exact (C.outsidePairing_apply P x).trans (ite_eq_left (Subsingleton.elim _ _))
    have orbits := C.assembly_forest_orbit P num A.turn A.forest ht A.oneBoundary
    rw [full] at orbits
    let p := num.turn * C.liftPiecePerm P (insideMate P)
    have horbit (x y : C.Edge P × Bool) : p.SameCycle x y := (orbits x y).mpr (Subsingleton.elim _ _)
    have hcycles : cycles p = 1 := by
      simpa only [Fintype.card_unit, Nat.cast_one] using cycles_of_classifier p (fun _ => ())
        (fun x y => ⟨fun _ => rfl, fun _ => horbit x y⟩) (fun _ => ⟨(h.some,false),rfl⟩)
    have hcomponent := num.rotation.picture_component_card (PlanarPatch.underlying_connected_of_connectedFrom _ _ hc)
    apply (C.assembly_inside_euler_iff P num A.turn ht (full ▸ A.cost)).mp
    change cycles p + cycles (p * C.outsidePairing P) - _ = _
    rw [hout, mul_one, hcycles, hcomponent]
    simp

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.PlanarAssemblySpherical
section
/-! # Sphericity of a replacement glued along the same external wires

On the common stub set the vertex count is the number of occurrences, every
external wire contributes one edge, and the face permutation crosses a wire
then takes the next stub on the local tree boundary. Equality of those cyclic
orders identifies the Euler count of the two assembled numbered maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

open Equiv Equiv.Perm HyperbolicObstruction.PictureSwitch PlanarSurgery

universe u
variable {J : Type u} {S : J → Type u} [Fintype J] [∀ i, Fintype (S i)]
    (C : StubPairing S) (P Q : ∀ i, OpenPiece (S i))
    (n : (C.assemble P).Numbering) (m : (C.assemble Q).Numbering)
    (A : PieceDiskData P) (B : PieceDiskData Q)
    (ht : ∀ x, C.dartEquiv P (n.turn x) = Equiv.sigmaCongrRight A.turn (C.dartEquiv P x))
    (hu : ∀ x, C.dartEquiv Q (m.turn x) = Equiv.sigmaCongrRight B.turn (C.dartEquiv Q x))

omit [∀ i, Fintype (S i)] in
/-- The component of every nonempty connected numbered assembly is intrinsic
to the incidence graph. -/
private theorem one_component [Nonempty C.Wire] (r : Vertex P) (h : (C.assemble P).ConnectedFrom r) :
    Nat.card (Quotient n.rotation.picture.components) = 1 := by
  let : Nonempty (C.Edge P) := ⟨Sum.inl (Classical.arbitrary C.Wire)⟩
  exact n.rotation.picture_component_card (PlanarPatch.underlying_connected_of_connectedFrom _ r h)

include ht hu in
theorem spherical_replacement_of_live (live : ∀ i, Nonempty (S i)) (r : Vertex P) (s : Vertex Q)
    (hr : (C.assemble P).ConnectedFrom r) (hs : (C.assemble Q).ConnectedFrom s)
    (full : B.forest = insideMate Q)
    (matchTurn : ∀ i, A.stubTurn P live i = B.stubTurn Q live i)
    (hG : n.rotation.picture.GenusZero) : m.rotation.picture.GenusZero := by
  let : Nonempty C.Wire := ⟨(C.ends.symm ⟨r.1,(live r.1).some⟩).1⟩
  have old := C.assembly_forest_euler P n A.turn A.forest ht A.oneBoundary A.subpair A.cost hG
  have c₁ := C.assembly_forest_cycles P n A.turn A.forest ht A.oneBoundary live
  have c₂ := C.assembly_forest_cycles Q m B.turn B.forest hu B.oneBoundary live
  have f₁ := closedFaceCount P C n A ht live
  have f₂ := closedFaceCount Q C m B hu live
  have ho := C.one_component P n r hr
  have hn := C.one_component Q m s hs
  have cost := B.cost
  rw [full] at cost
  apply (C.assembly_inside_euler_iff Q m B.turn hu cost).mp
  rw [← full, c₂, C.outsidePairing_support_card, hn]
  rw [c₁, C.outsidePairing_support_card, ho] at old
  change _ + cycles (C.turnAfterForest P n A.forest * C.outsidePairing P) - _ = _ at old
  change _ + cycles (C.turnAfterForest Q m B.forest * C.outsidePairing Q) - _ = _
  rw [f₁, funext matchTurn] at old
  rwa [f₂]

include ht hu in
/-- Replacing every connected patch by a disk tree with the specified cyclic
stub order preserves sphericity of the assembled map, including zero stubs. -/
theorem spherical_replacement (r : Vertex P) (s : Vertex Q)
    (hr : (C.assemble P).ConnectedFrom r) (hs : (C.assemble Q).ConnectedFrom s)
    (represented : ∀ i, Nonempty (P i).Vertex) (full : B.forest = insideMate Q)
    (matchTurn : ∀ (live : ∀ i, Nonempty (S i)) i, A.stubTurn P live i = B.stubTurn Q live i)
    (hG : n.rotation.picture.GenusZero) : m.rotation.picture.GenusZero := by
  cases subsingleton_or_nontrivial J with
  | inl h => exact C.singleOccurrence_spherical Q m B hu s hs full
  | inr h =>
    have live := C.nonempty_stub (C.occurrence_connected P hr represented)
    exact C.spherical_replacement_of_live P Q n m A B ht hu live r s hr hs full (matchTurn live) hG

end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.CompleteMapLabels
section
/-! # The unique, logarithmic-size local certificate for spherical maps

This is the map-labels lemma of the sharp planar restriction paper. The
vertex and edge predicates are fixed for the entire sum over maps. The
port positions at the two ends retain both incidences of a loop.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PortGraph.MapLabels

open PlanarCertSize PlanarPatch

universe u v

/-- Full certificate alphabet at cap `N` and patch-size cutoff `K`. -/
abbrev Label (N K : ℕ) := PortView (BaseAlphabet N) (2*K+2)

/-- The common predicate on a full view. -/
def viewTest {N : ℕ} (K : ℕ) (ε : ℝ) (z : Label N K) : Prop :=
  starTest (PortView.shorten (show 1 ≤ 2*K+2 by omega) z) ∧ patchValid K ε z

/-- The vertex predicate sees only the type and label. The edge predicate
sees the two endpoint slots and labels. -/
def tests (N K : ℕ) (ε : ℝ) : MapLabelTests (Label N K) :=
  MapLabelTests.views (2*K+1) (viewTest K ε)

def vertexName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .preorderName
def patchName {N K : ℕ} (z : Label N K) : ℕ := vertexVal z.1 .patchName

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : RootedMap V E) {N K : ℕ} {ε : ℝ}

/-- A passing label assignment is exactly the full encoding of a checked
certificate. This correspondence includes all padding and suffix fields. -/
theorem pass_iff_encode (hN : 1 ≤ N) (z : V → Label N K) :
    (tests N K ε).Pass M z ↔ ∃ c : RootedMap.Certificate V E, ∃ h : M.CertificateChecks N K ε c,
      z = PortView.actual M.slots (M.encodeBase hN h) (2*K+2) := by
  rw [tests, MapLabelTests.pass_views_iff]
  constructor
  · rintro ⟨hz,hv⟩
    let b := fun v => (z v).1
    have he : z = PortView.actual M.slots b (2*K+2) := hz
    have ht : TypesAgree M b := fun v => (hv v).2
    have hs (v : V) : starTest (PortView.actual M.slots b 1 v) := by
      have h := (hv v).1.1
      rw [he, PortView.shorten_actual] at h
      exact h
    obtain ⟨hn,hcheck⟩ := unpack_checked M b ht hs
    have hp := (patchValid_actual_iff M b hn.name_injective K ε).mp
      (fun v => he ▸ (hv v).1.2)
    have hc := hcheck K ε hp
    exact ⟨unpack M b, hc, by rw [encode_unpack_eq M b hN ht hs hc]; exact he⟩
  · rintro ⟨c,h,rfl⟩
    let b := M.encodeBase hN h
    have hp := (patchValid_actual_iff M b h.tree.name_injective K ε).mpr h.patches
    refine ⟨rfl,fun v => ⟨⟨?_,hp v⟩,rfl,rfl⟩⟩
    change starTest (PortView.shorten _ (PortView.actual M.slots b (2*K+2) v))
    rw [PortView.shorten_actual]
    exact encode_starTest M hN h v

/-- The patch identifier and vertex name are visible at the center of every view. -/
theorem pass_partition (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z)
    (hcand : M.HasCandidates K ε) :
    Function.Injective (fun v => vertexName (z v)) ∧
    (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
      (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
    ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨c,h,rfl⟩ := (pass_iff_encode M hN z).mp hz
  exact ⟨h.tree.name_injective, h.partition M hcand⟩

variable [DecidableEq E]

/-- A passing label forces the vertex cap and the exact genus-zero condition. -/
theorem pass_member (hN : 1 ≤ N) (z : V → Label N K) (hz : (tests N K ε).Pass M z) :
    Fintype.card V ≤ N ∧ M.Spherical := by
  obtain ⟨_,h,_⟩ := (pass_iff_encode M hN z).mp hz
  exact h.member M

/-- On a member of the family, even the numerical records and their padded
views admit exactly one assignment. -/
theorem existsUnique_passing (hN : 1 ≤ N) (hs : M.Spherical) (hcap : Fintype.card V ≤ N)
    (hcand : M.HasCandidates K ε) : ∃! z : V → Label N K, (tests N K ε).Pass M z := by
  obtain ⟨c,h,hu⟩ := M.existsUnique_certificate hcap hs hcand
  refine ⟨_,(pass_iff_encode M hN _).mpr ⟨c,h,rfl⟩,fun y hy => ?_⟩
  obtain ⟨c',h',rfl⟩ := (pass_iff_encode M hN y).mp hy
  cases hu c' h'
  rfl

/-- Sharp map-labels lemma. The patch bound depends only on the positive edge
budget. The verifier is uniform over all finite connected rooted port graphs,
and the logarithmic bit bound applies to its entire label. -/
theorem map_labels (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N : ℕ, 1 ≤ N →
      Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool)) ∧
      ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (M : RootedMap V E),
        ((∃ z, (tests N K ε).Pass M z) ↔ Fintype.card V ≤ N ∧ M.Spherical) ∧
        (Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z) ∧
        ∀ z, (tests N K ε).Pass M z →
          Function.Injective (fun v => vertexName (z v)) ∧
          (∀ v, Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
            (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
          ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
            patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨K,hK⟩ := uniform_spherical_candidates.{u,v} ε hε
  refine ⟨K,fun N hN => ⟨exists_full_view_encoding hN K,?_⟩⟩
  intro V E _ _ _ _ M
  have cand (hs : M.Spherical) : M.HasCandidates K ε :=
    hK V E M.graph M.num.rotation (underlying_connected_of_connectedFrom _ _ M.connected) hs M.degree
  have uniq (hcap : Fintype.card V ≤ N) (hs : M.Spherical) := existsUnique_passing M hN hs hcap (cand hs)
  exact ⟨⟨fun ⟨z,hz⟩ => pass_member M hN z hz, fun ⟨hcap,hs⟩ => (uniq hcap hs).exists⟩,uniq,
    fun z hz => pass_partition M hN z hz (cand (pass_member M hN z hz).2)⟩

end PortGraph.MapLabels

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPatchIds
section
/-! # Recovering the canonical old patches after expansion

Labels in a copied old record give all its vertices one patch identifier.
Different records might initially advertise the same identifier. On the
assembled graph, every boundary edge changes identifier. A walk inside a
certified identifier class must therefore stay in one occurrence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace PortGraph.StubPairing

universe u
variable {J : Type u} {S : J → Type u} (C : StubPairing S) (P : ∀ j, OpenPiece (S j))
  {I : Type*} (patchId : J → I)
  (crossId : ∀ e, patchId (C.ends (e,false)).1 ≠ patchId (C.ends (e,true)).1)

include crossId in
private theorem same_occurrence_on_edge {x y : Vertex P}
    (h : (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).Adj x y)
    (hid : patchId x.1 = patchId y.1) : x.1 = y.1 := by
  obtain ⟨_, e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid).elim
    · rfl
  · rcases e with e | ⟨j,d⟩
    · exact (crossId e hid.symm).elim
    · rfl

variable [Fintype J]

/-- The certified class containing a given old vertex. -/
def idFiber (report : Vertex P → I) (v : Vertex P) : Finset (Vertex P) :=
  Finset.univ.filter fun w => report w = report v

/-- The vertex set of the old occurrence inserted from a single record. -/
def occurrenceBlock (j : J) : Finset (Vertex P) := Finset.univ.filter fun x => x.1 = j

variable (report : Vertex P → I) (saved : ∀ v, report v = patchId v.1)
  (connected : ∀ v, PlanarPatch.Connected (C.assemble P).tail (C.assemble P).head (idFiber P report v))

include saved crossId connected in
/-- Connectedness of an identifier class and the unequal-identifier check
on exterior edges force two vertices of that class into the same occurrence. -/
theorem same_occurrence_iff (v w : Vertex P) : report v = report w ↔ v.1 = w.1 := by
  constructor
  · intro h
    let B := idFiber P report v
    let G := (PlanarPatch.underlying (C.assemble P).tail (C.assemble P).head).induce (B : Set (Vertex P))
    have mem (x : B) : report x.val = report v := (Finset.mem_filter.mp x.property).2
    have localEq {a b : B} (edge : G.Adj a b) : a.val.1 = b.val.1 := by
      apply same_occurrence_on_edge C P patchId crossId edge
      exact ((saved a.val).symm.trans (mem a)).trans ((mem b).symm.trans (saved b.val))
    let a : B := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    let b : B := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩⟩
    have walk : G.Reachable a b := (connected v).preconnected a b
    rw [SimpleGraph.reachable_eq_reflTransGen] at walk
    have same {x y : B} (p : Relation.ReflTransGen G.Adj x y) : x.val.1 = y.val.1 := by
      induction p with
      | refl => rfl
      | tail _ e ih => exact ih.trans (localEq e)
    exact same walk
  · intro h
    rw [saved, saved, h]

include saved crossId connected in
/-- An actual vertex in each old record lets us conclude global injectivity
of the occurrence identifiers. -/
theorem patchId_injective (nonempty : ∀ j, Nonempty (P j).Vertex) : Function.Injective patchId := by
  intro i j h
  let v : Vertex P := ⟨i,(nonempty i).some⟩
  let w : Vertex P := ⟨j,(nonempty j).some⟩
  exact (same_occurrence_iff C P patchId crossId report saved connected v w).mp
    ((saved v).trans (h.trans (saved w).symm))

include saved crossId connected in
/-- Every certified patch fibre equals the full advertised occurrence. -/
theorem idFiber_eq_occurrenceBlock (v : Vertex P) :
    idFiber P report v = occurrenceBlock P v.1 := by
  ext w
  simp [idFiber, occurrenceBlock, same_occurrence_iff C P patchId crossId report saved connected]

include saved crossId connected in
/-- If the certified fibres belong to the canonical partition, its entire
family is exactly the advertised old occurrences. -/
theorem blocks_eq_occurrences [DecidableEq (Vertex P)] (nonempty : ∀ j, Nonempty (P j).Vertex)
    (blocks : Finset (Finset (Vertex P)))
    (disjoint : (↑blocks : Set (Finset (Vertex P))).PairwiseDisjoint id)
    (inhabited : ∀ B ∈ blocks, B.Nonempty) (fibres : ∀ v, idFiber P report v ∈ blocks) :
    blocks = Finset.univ.image (occurrenceBlock P) := by
  have occurs (i : J) : occurrenceBlock P i ∈ blocks := by
    let v : Vertex P := ⟨i,(nonempty i).some⟩
    exact (idFiber_eq_occurrenceBlock C P patchId crossId report saved connected v) ▸ fibres v
  ext B
  constructor
  · intro hB
    obtain ⟨v,hv⟩ := inhabited B hB
    have hv' : v ∈ occurrenceBlock P v.1 := by simp [occurrenceBlock]
    refine Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint (occurs v.1) hB hne) hv' hv
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact occurs j

section Certificate
open PlanarPatch

variable [DecidableEq (Vertex P)] [DecidableEq (C.Edge P)]

/-- Applying the canonical old certificate to the expanded graph identifies
each occurrence injectively and recovers precisely its canonical vertex block.
The old patch records only have to agree locally on their identifier. -/
theorem certificate_recovers_occurrences (M : RootedMap (Vertex P) (C.Edge P))
    (assembled : M.graph = C.assemble P) {N K : ℕ} {ε : ℝ}
    {c : RootedMap.Certificate (Vertex P) (C.Edge P)} (pass : M.CertificateChecks N K ε c)
    (candidates : M.HasCandidates K ε) (name : J → ℕ)
    (boundary : ∀ e, name (C.ends (e,false)).1 ≠ name (C.ends (e,true)).1)
    (agree : ∀ v : Vertex P, (c.patch v).2 = name v.1) (nonempty : ∀ j, Nonempty (P j).Vertex) :
    Function.Injective name ∧
      canonicalBlocks ⟨c.name,pass.tree.name_injective⟩ M.graph.tail M.graph.head K ε Finset.univ N =
        Finset.univ.image (occurrenceBlock P) := by
  let n := fun v : Vertex P => (c.patch v).2
  have hf (v : Vertex P) : idFiber P n v = RootedMap.patchFiber n v := by
    ext x
    simp [idFiber, RootedMap.patchFiber]
  have hconn (v : Vertex P) : Connected (C.assemble P).tail (C.assemble P).head (idFiber P n v) := by
    rw [← assembled, hf]
    exact ((pass.partition M candidates).1 v).1
  refine ⟨patchId_injective C P name boundary n agree hconn nonempty, ?_⟩
  let key : Vertex P ↪ ℕ := ⟨c.name,pass.tree.name_injective⟩
  have cap : (Finset.univ : Finset (Vertex P)).card ≤ N := by simpa using (pass.member M).1
  obtain ⟨_, hd, hb, _⟩ := (canonical_peeling key M.graph.tail M.graph.head K ε Finset.univ
    (fun R _ => candidates R) cap).partition
  apply blocks_eq_occurrences C P name boundary n agree hconn nonempty _ hd (fun B h => (hb B h).1)
  intro v
  rw [hf]
  exact pass.patchFiber_mem M candidates v

/-- For the actual finite alphabet, the old vertex and edge tests alone
supply the decoded certificate, its spherical-map membership, and the
canonical partition asserted above. -/
theorem passing_recovers_occurrences (M : RootedMap (Vertex P) (C.Edge P))
    (assembled : M.graph = C.assemble P) {N K : ℕ} {ε : ℝ} (hN : 1 ≤ N)
    (labels : Vertex P → MapLabels.Label N K) (pass : (MapLabels.tests N K ε).Pass M labels)
    (candidates : M.HasCandidates K ε) (name : J → ℕ)
    (boundary : ∀ e, name (C.ends (e,false)).1 ≠ name (C.ends (e,true)).1)
    (agree : ∀ v : Vertex P, MapLabels.patchName (labels v) = name v.1)
    (nonempty : ∀ j, Nonempty (P j).Vertex) :
    (Fintype.card (Vertex P) ≤ N ∧ M.Spherical) ∧ Function.Injective name ∧
      canonicalBlocks ⟨fun v => MapLabels.vertexName (labels v),
        (MapLabels.pass_partition M hN labels pass candidates).1⟩
        M.graph.tail M.graph.head K ε Finset.univ N = Finset.univ.image (occurrenceBlock P) := by
  refine ⟨MapLabels.pass_member M hN labels pass,?_⟩
  obtain ⟨c,h,rfl⟩ := (MapLabels.pass_iff_encode M hN labels).mp pass
  exact certificate_recovers_occurrences C P M assembled h candidates name boundary agree nonempty

end Certificate
end PortGraph.StubPairing

end

end SpectralBooks
end LinearAlgebra
end OAI
end
