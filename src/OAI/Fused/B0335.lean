-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0318
import OAI.Fused.B0082x2
import OAI.Fused.B0205
import OAI.Fused.B0172
import OAI.Fused.B0189

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementUniform
section
/-!
# Compiling the replacement tests into the uniform table

A decoration names the saved patch record, its list index and a role in that
tree. An edge test reads only the two endpoint headers of the uniform table.
The two role names and their port numbers identify the prescribed ends of the
replacement. The decoder consequently sees exactly the vertex and edge tests
used to reconstruct a replacement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate

open UniformDecorations

variable {J I : Type*} (T : J → ReplacementTemplate)

abbrev RoleLabel := (j : J) × (T j).Role

/-- The bounded role name is a fixed-width decoration. -/
def roleCode [Fintype (RoleLabel T)] {h : ℕ} (size : Fintype.card (RoleLabel T) ≤ 2^h) :
    RoleLabel T ↪ Bits h := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb size)

private def slot4 (θ : MapType) (i : Fin θ.degree.val) : Fin 4 :=
  i.castLE (Nat.le_of_lt_succ θ.degree.isLt)

/-- Consecutive port numbers, embedded in the four available slots. -/
def actualSlots {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E) :
    M.graph.FourPortNumbering := fun v => (M.num v).toEmbedding.trans (Fin.castLEEmb (M.degree v))

/-- The tests fixed by the finite catalogue. A tag consists of both an old
patch record and its position in that record's list. -/
structure LocalRules where
  slot : Numbering T
  patchId : J → I
  oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop
  recordOK : J → Prop
  marked : RoleLabel T → Prop

namespace LocalRules

variable {T} (R : LocalRules (I := I) T)

def Fits (θ : MapType) (a : RoleLabel T) : Prop :=
  ∀ (i : Fin 4) (b : Bool),
    (∃ k : Fin θ.degree.val, slot4 θ k = i ∧ θ.direction k = b) ↔
      ∃ u : RolePort T a, R.slot a u = i ∧ side T u.val = b

variable {s h : ℕ} (code : RoleLabel T ↪ Bits h)

/-- One type/slot header identifies an end from its role and numbered port. -/
def AtHeader (x : Bits h × Tag) (u : End T) : Prop :=
  code (owner T u) = x.1 ∧ endNumber R.slot u = slot4 x.2.1 x.2.2

/-- Entry at a named role, read in the port order of the uniform table. -/
def entry {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)
    (θ : MapType) (d : Bits h) (x : Fin θ.degree.val → Bits s) : K :=
  if ha : ∃ a, code a = d then
    let a := ha.choose
    if hn : ∀ u, (R.slot a u).val < θ.degree.val then
      coefficient a (fun u => x ⟨(R.slot a u).val,hn u⟩) else 0
  else 0

/-- The single, map-independent specification used on every compressed map. -/
def spec {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K) :
    Spec K s h where
  vertexOK θ d := ∃ a, code a = d ∧ R.recordOK a.1 ∧ (R.marked a ↔ θ.root = true) ∧ R.Fits θ a
  edgeOK x y := ∃ u v, R.AtHeader code x u ∧ R.AtHeader code y v ∧ PairTest R.patchId R.oldEdge u v
  tensor := R.entry code coefficient

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : RootedMap V E)

private theorem fits_iff (z : V → RoleLabel T) (v : V) :
    R.Fits (M.typeAt v) (z v) ↔ VertexTest T (actualSlots M) R.slot z v := by
  have port (i : Fin 4) (b : Bool) :
      (∃ k : Fin (M.typeAt v).degree.val, slot4 _ k = i ∧ (M.typeAt v).direction k = b) ↔
      (∃ p : M.graph.Port v, actualSlots M v p = i ∧ p.val.2 = b) := by
    constructor
    · rintro ⟨k,hk,hb⟩
      refine ⟨(M.num v).symm k, ?_,hb⟩
      exact ((congrArg (slot4 (M.typeAt v)) ((M.num v).apply_symm_apply k))).trans hk
    · rintro ⟨p,hp,hb⟩
      refine ⟨M.num v p,hp,?_⟩
      exact ((view M).direction_slot v p).trans hb
  unfold Fits VertexTest
  simp only [port]

/-- The decoder's exact vertex, root and pairing checks for an actual map. -/
def Accepts (z : V → RoleLabel T) : Prop :=
  (∀ v, R.recordOK (z v).1) ∧ (∀ v, R.marked (z v) ↔ v = M.root) ∧
    ∃ hv : ∀ v, VertexTest T (actualSlots M) R.slot z v,
      ∀ e, PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true)

private theorem end_ext {u w : End T} (ho : owner T u = owner T w)
    (hn : endNumber R.slot u = endNumber R.slot w) : u = w := by
  have number {a : RoleLabel T} (p : End T) (hp : owner T p = a) :
      R.slot a ⟨p,hp⟩ = endNumber R.slot p := by subst a; rfl
  have he := (R.slot (owner T w)).injective ((number u ho).trans hn)
  exact congrArg Subtype.val he

private theorem header_iff (z : V → RoleLabel T)
    (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) (b : Bool) (u : End T) :
    R.AtHeader code ((view M).endpoint (code ∘ z) e b) u ↔ u = readEnd hv e b := by
  have ownerEq := owner_readEnd hv e b
  have slotEq := number_readEnd hv e b
  constructor
  · rintro ⟨hc,hs⟩
    exact R.end_ext ((code.injective hc).trans ownerEq.symm) (hs.trans slotEq.symm)
  · rintro rfl
    exact ⟨congrArg code ownerEq,slotEq⟩

variable {K : Type*} [Zero K] (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → K)

theorem valid_encoded_iff (z : V → RoleLabel T) :
    (R.spec code coefficient).Valid (view M) (code ∘ z) ↔ R.Accepts M z := by
  have vertex (v : V) :
      (R.spec code coefficient).vertexOK (M.typeAt v) (code (z v)) ↔
        R.recordOK (z v).1 ∧ (R.marked (z v) ↔ v = M.root) ∧
        VertexTest T (actualSlots M) R.slot z v := by
    change (∃ a, code a = code (z v) ∧ _) ↔ _
    have root : (M.typeAt v).root = true ↔ v = M.root := by simp [RootedMap.typeAt]
    simp only [EmbeddingLike.apply_eq_iff_eq, root]
    constructor
    · rintro ⟨_,rfl,hR,hM,hF⟩
      exact ⟨hR,hM,(R.fits_iff M z v).mp hF⟩
    · rintro ⟨hR,hM,hF⟩
      exact ⟨_,rfl,hR,hM,(R.fits_iff M z v).mpr hF⟩
  have edges (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v) (e : E) :
      (R.spec code coefficient).edgeOK ((view M).endpoint (code ∘ z) e false)
        ((view M).endpoint (code ∘ z) e true) ↔
        PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true) := by
    change (∃ u v, R.AtHeader _ _ _ ∧ R.AtHeader _ _ _ ∧ _) ↔ _
    simp only [R.header_iff code M z hv]
    constructor
    · rintro ⟨_,_,rfl,rfl,hh⟩
      exact hh
    · intro hh
      exact ⟨_,_,rfl,rfl,hh⟩
  constructor
  · rintro ⟨hV,hE⟩
    have hs := fun v => (vertex v).mp (hV v)
    let hv := fun v => (hs v).2.2
    exact ⟨fun v => (hs v).1, fun v => (hs v).2.1, hv, fun e => (edges hv e).mp (hE e)⟩
  · rintro ⟨hR,hM,hv,he⟩
    exact ⟨fun v => (vertex v).mpr ⟨hR v,hM v,hv v⟩, fun e => (edges hv e).mpr (he e)⟩

/-- Acceptance rejects all unused words, and a passing word at every vertex
decodes to exactly one assignment of roles passing the decoder tests. -/
theorem valid_iff (d : V → Bits h) :
    (R.spec code coefficient).Valid (view M) d ↔
      ∃! z : V → RoleLabel T, code ∘ z = d ∧ R.Accepts M z := by
  constructor
  · intro ok
    choose z hc _ using ok.1
    have hd : code ∘ z = d := funext hc
    refine ⟨z,⟨hd,(R.valid_encoded_iff code M coefficient z).mp (hd ▸ ok)⟩,?_⟩
    exact fun z' hz' => funext fun v => code.injective (congrFun (hz'.1.trans hd.symm) v)
  · rintro ⟨z,⟨rfl,hz⟩,_⟩
    exact (R.valid_encoded_iff code M coefficient z).mpr hz

/-- On an occupied type, the local tensor receives each wire index at the
actual port corresponding to the prescribed role port. -/
theorem entry_at_role (z : V → RoleLabel T) (hv : ∀ v, VertexTest T (actualSlots M) R.slot z v)
    (v : V) (x : M.graph.Port v → Bits s) :
    (R.spec code coefficient).tensor (M.typeAt v) (code (z v))
      (fun i => x ((M.num v).symm i)) =
    coefficient (z v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)) := by
  have num (u : RolePort T (z v)) :
      R.slot (z v) u = actualSlots M v ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u) := by
    let p := (Equiv.ofBijective _ (readPort_bijective hv v)).symm u
    have hp : readPort hv p = u := (Equiv.ofBijective _ (readPort_bijective hv v)).apply_symm_apply u
    exact (congrArg (R.slot _) hp.symm).trans (readPort_spec hv p).1
  simp only [spec]
  unfold entry
  split
  next h =>
    have hh := code.injective h.choose_spec
    dsimp only
    rw [hh]
    split
    next hn =>
      apply congrArg (coefficient (z v))
      funext u
      apply congrArg x
      apply (M.num v).injective
      exact ((M.num v).apply_symm_apply ⟨_,hn u⟩).trans (Fin.ext (congrArg (fun i : Fin 4 => i.val) (num u)))
    next hn =>
      exact False.elim (hn fun u => (congrArg (fun i : Fin 4 => i.val) (num u)) ▸ (M.num v _).isLt)
  next h => exact False.elim (h ⟨_,rfl⟩)

/-- The code identifies accepted role assignments bijectively with the passing
bit decorations. -/
def acceptedEquiv :
    {z : V → RoleLabel T // R.Accepts M z} ≃
      {d : V → Bits h // (R.spec code coefficient).Valid (view M) d} :=
  Equiv.ofBijective
    (fun z => ⟨code ∘ z.val, (R.valid_encoded_iff code M coefficient z.val).mpr z.property⟩)
    ⟨by
        intro z y he
        apply Subtype.ext
        exact funext fun v => code.injective (congrFun (congrArg Subtype.val he) v),
     by
        intro d
        obtain ⟨z,⟨hz,ha⟩,_⟩ := (R.valid_iff code M coefficient d.val).mp d.property
        exact ⟨⟨z,ha⟩,Subtype.ext hz⟩⟩

@[simp] theorem acceptedEquiv_val (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.acceptedEquiv code M coefficient z).val = code ∘ z.val := rfl

section Contraction

variable {A : Type*} [CommSemiring A]
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → A)

/-- Original, role-indexed contraction on an accepted replacement. -/
def roleContraction (z : {z : V → RoleLabel T // R.Accepts M z}) : A :=
  let hv := z.property.2.2.choose
  M.graph.contraction (A := fun _ => Bits s) (fun v x =>
    C (z.val v) (fun u => x ((Equiv.ofBijective _ (readPort_bijective hv v)).symm u)))

theorem decoratedContraction_role (z : {z : V → RoleLabel T // R.Accepts M z}) :
    (R.spec code C).decoratedContraction (view M) (code ∘ z.val) = R.roleContraction M C z := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro v _
  exact R.entry_at_role code M C z.val z.property.2.2.choose v _

/-- The functional of the compressed uniform tables sums the contractions
of exactly the accepted role-labelled replacements. -/
theorem Z_eq_accepted [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ c : MapClass N, ∑ z : {z // R.Accepts c.out.map z}, R.roleContraction c.out.map C z := by
  rw [DecoratedMaps.Z_eq_sum_valid_classes, ← DecoratedMaps.Family.sum_valid_classes]
  apply Finset.sum_congr rfl
  intro c _
  symm
  apply Fintype.sum_equiv (R.acceptedEquiv code c.out.map C)
  intro z
  exact (R.decoratedContraction_role code c.out.map C z).symm

include code C in
/-- Isomorphisms transport the decoded roles by relabeling vertices, with
the same checked record, list position, role number and mark. -/
theorem accepts_iso {W D : Type*} [Fintype W] [Fintype D] [DecidableEq W]
    {H : RootedMap W D} (f : M.Iso H) (z : V → RoleLabel T) (z' : W → RoleLabel T)
    (he : ∀ v, z' (f.vertex v) = z v) :
    R.Accepts M z ↔ R.Accepts H z' := by
  rw [← R.valid_encoded_iff code M C, ← R.valid_encoded_iff code H C]
  exact (R.spec code C).valid_iso f _ _ (fun v => congrArg code (he v))

/-- The class family for the reverse construction has actual tree roles as
labels. Its transport preserves every underlying role name. -/
def acceptedFamily (N : ℕ) : DecoratedMaps.Family N where
  Label A := {z // R.Accepts A.map z}
  move {A B} f :=
    { toFun z := ⟨z.val ∘ f.vertex.symm, (R.accepts_iso code A.map C f z.val _ (by simp)).mp z.property⟩
      invFun z := ⟨z.val ∘ f.vertex, (R.accepts_iso code A.map C f _ z.val (fun _ => rfl)).mpr z.property⟩
      left_inv := fun z => Subtype.ext (by funext v; simp)
      right_inv := fun z => Subtype.ext (by funext v; simp) }
  move_refl _ _ := rfl
  move_trans _ _ _ := rfl

instance [Fintype (RoleLabel T)] (N : ℕ) (A : MapRep N) :
    Fintype ((R.acceptedFamily code C N).Label A) :=
  inferInstanceAs (Fintype {z // R.Accepts A.map z})

/-- Original tensor contraction as a function on accepted labelled map classes. -/
def acceptedWeight {N : ℕ} : (R.acceptedFamily code C N).Class → A :=
  Quotient.lift (fun x : (R.acceptedFamily code C N).Rep => R.roleContraction x.1.map C x.2) (by
    rintro a b ⟨f,hf⟩
    refine (R.decoratedContraction_role code a.1.map C a.2).symm.trans
      (((R.spec code C).decoratedContraction_iso f _ _ ?_).trans
        (R.decoratedContraction_role code b.1.map C b.2))
    intro v
    have := congrFun (congrArg Subtype.val hf) (f.vertex v)
    change (a.2.val ∘ f.vertex.symm) (f.vertex v) = b.2.val (f.vertex v) at this
    exact congrArg code (by simpa using this.symm))

theorem Z_eq_role_classes [Fintype (RoleLabel T)] (N : ℕ) :
    Z N (width s h) (R.spec code C).compiled =
      ∑ q : (R.acceptedFamily code C N).Class, R.acceptedWeight code C q := by
  rw [R.Z_eq_accepted code C, ← DecoratedMaps.Family.sum_valid_classes]
  rfl

end Contraction

/-- Hardwiring the catalogue's role and slot tests preserves the weight
bound of the original local tensor entries. -/
theorem tensor_hasFormula {F X : Type*} [Field F] {W : ℕ} (hW : 1 ≤ W)
    (C : (a : RoleLabel T) → (RolePort T a → Bits s) → MvPolynomial X F)
    (hC : ∀ a x, PlanarPatch.HasFormula W (C a x)) (θ : MapType) (d : Bits h)
    (x : Fin θ.degree.val → Bits s) : PlanarPatch.HasFormula W ((R.spec code C).tensor θ d x) := by
  change PlanarPatch.HasFormula W (R.entry code C θ d x)
  unfold entry
  split
  · dsimp only
    split
    · exact hC ..
    · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW
  · simpa using (PlanarPatch.HasFormula.const (I := X) (0 : F)).mono hW

end LocalRules
end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementForwardMap
section
/-! # The rooted numbered map of a forward replacement

Number each assembled port by its position at its template role. The
local-to-global port equivalence preserves both internal darts and named
stubs. Consequently the forward decoration passes exactly the tests used
to read role tables, and its numbers are the numbers used by reconstruction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.Forward

universe u
variable {O J I : Type u} {T : J → ReplacementTemplate.{u,u,u}}
    [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub]
    (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))

/-- The consecutive numbering selected on every catalogue term, before
choosing the occurrences in a map. -/
abbrev PortOrder (T : J → ReplacementTemplate.{u,u,u})
    [∀ j, Fintype (T j).Wire] [∀ j, Fintype (T j).Stub] :=
  ∀ j (v : (T j).Role), LocalPort (T j) v ≃ Fin (Fintype.card (LocalPort (T j) v))

variable (num3 : PortOrder T) (degree : ∀ j v, Fintype.card (LocalPort (T j) v) ≤ 3)

/-- The four-slot lookup generated by the catalogue's consecutive numbers. -/
def slotOfOrders : Numbering T :=
  catalogueNumbering T fun a => (num3 a.1 a.2).toEmbedding.trans
    (Fin.castLEEmb ((degree a.1 a.2).trans (by decide : 3 ≤ 4)))

/-- Use the catalogue port orders in each selected occurrence. -/
def pieceNumbering : StubPairing.PieceNumbering (pieces (T := T) tag) :=
  fun i v => num3 (tag i) v

omit [∀ j, Fintype (T j).Stub] in
/-- Reading an actual port with the decoder's end names gives its internal
dart or named stub in the piece's local port equivalence. -/
theorem localPortEquiv_portRole (i : O) (v : (T (tag i)).Role) (p : (graph tag C).Port ⟨i,v⟩) :
    localPortEquiv T ⟨tag i,v⟩ (portRole tag C ⟨i,v⟩ p) =
      C.portEquiv (pieces (T := T) tag) i v p := by
  let P := pieces (T := T) tag
  let name : (Σ i, StubPairing.PieceDart P i) → End T
    | ⟨i,.inl (e,b)⟩ => .inl (⟨tag i,e⟩,b)
    | ⟨i,.inr s⟩ => .inr ⟨tag i,s⟩
  have hn (q : C.Edge P × Bool) : namedEnd tag C q = name (C.dartEquiv P q) := by
    rcases q with ⟨e | ⟨j,d⟩,b⟩ <;> rfl
  have readLocal (a : LocalPort (T (tag i)) v) :
      name ⟨i,StubPairing.piecePorts P i ⟨v,a⟩⟩ = (tagPort T (tag i) v a).val := by
    cases a <;> rfl
  have he : portRole tag C ⟨i,v⟩ p =
      (localPortEquiv T ⟨tag i,v⟩).symm (C.portEquiv P i v p) := by
    apply Subtype.ext
    exact (hn p.val).trans ((congrArg name (C.dartEquiv_port P i v p)).trans (readLocal _))
  exact (congrArg (localPortEquiv T ⟨tag i,v⟩) he).trans ((localPortEquiv T ⟨tag i,v⟩).apply_symm_apply _)

/-- The catalogue assembly rotation, using the incidence coordinates. -/
abbrev assemblyRotation [Fintype O] :=
  (C.assembleNumbering (pieces (T := T) tag) (pieceNumbering tag num3)).rotation

variable [Fintype O] [dec : DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]
    (root : StubPairing.Vertex (pieces (T := T) tag))
    (reach : C.occurrenceGraph.ConnectedFrom root.1)

/-- The root is the marked role of the old root occurrence. The tree
structure of each catalogue term supplies its internal connectivity. -/
def asMap : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (C.Edge (pieces tag)) where
  graph := graph tag C
  root := root
  num := fun ⟨i,v⟩ => ((C.portEquiv (pieces tag) i v).trans (num3 (tag i) v)).trans
    (finCongr (Fintype.card_congr (C.portEquiv (pieces tag) i v)).symm)
  degree := fun ⟨i,v⟩ => (Fintype.card_congr (C.portEquiv (pieces tag) i v)).le.trans
    ((degree (tag i) v).trans (by decide))
  connected := C.assemble_connected (pieces tag) root.2 reach
    (fun i => ⟨(T (tag i)).root,(T (tag i)).tree.connected⟩)

local notation "M" => asMap tag C num3 degree root reach
local notation "L" => label (T := T) tag
local notation "slots" => slotOfOrders num3 degree

/-- The turn permutation is the one used by the assembly sphericity theorem,
independently of the implementation of vertex equality. -/
theorem asMap_turn : (M).num.turn = (assemblyRotation tag C num3).turn := by
  let fixed : DecidableEq (StubPairing.Vertex (pieces (T := T) tag)) :=
    @Sigma.instDecidableEqSigma O (fun i => (pieces (T := T) tag i).Vertex)
      (fun _ _ => Classical.propDecidable _) (fun _ _ _ => Classical.propDecidable _)
  obtain rfl : dec = fixed := Subsingleton.elim _ _
  rfl

theorem asMap_spherical [DecidableEq (C.Edge (pieces (T := T) tag))] (h : (assemblyRotation tag C num3).picture.GenusZero) :
    (M).Spherical := by
  have he : (M).num.rotation = assemblyRotation tag C num3 := by
    cases hrot : (M).num.rotation with
    | mk a ha =>
      cases hold : assemblyRotation tag C num3 with
      | mk b hb =>
        have ht := asMap_turn tag C num3 degree root reach
        change (M).num.rotation.turn = _ at ht
        rw [hrot,hold] at ht
        cases ht
        rfl
  change (M).num.rotation.picture.GenusZero
  rw [he]
  exact h

theorem asMap_slot_val (v : StubPairing.Vertex (pieces (T := T) tag)) (p : (graph tag C).Port v) :
    ((M).num v p).val = (slots _ (portRole tag C v p)).val := by
  obtain ⟨i,v⟩ := v
  change ((num3 (tag i) v) (C.portEquiv (pieces (T := T) tag) i v p)).val =
    ((num3 (tag i) v) (localPortEquiv T ⟨tag i,v⟩ (portRole tag C ⟨i,v⟩ p))).val
  exact congrArg (fun x : LocalPort (T (tag i)) v => (num3 (tag i) v x).val)
    (localPortEquiv_portRole tag C i v p).symm

theorem actualSlots_asMap : actualSlots (M) = numbering tag C slots := by
  funext v
  apply Function.Embedding.ext
  intro p
  exact Fin.ext (asMap_slot_val tag C num3 degree root reach v p)

/-- Both sides of every wire use the number of the actual named template end. -/
theorem asMap_portNumber (e : C.Edge (pieces (T := T) tag)) (b : Bool) :
    (M).portNumber e b = (endNumber slots (namedEnd tag C (e,b))).val := by
  let p : (graph tag C).Port ((graph tag C).vertex e b) := ⟨(e,b),rfl⟩
  have number {a : RoleLabel T} (u : RolePort T a) : slots a u = endNumber slots u.val := by
    obtain ⟨u,rfl⟩ := u
    rfl
  exact (asMap_slot_val tag C num3 degree root reach _ p).trans
    (congrArg Fin.val (number (portRole tag C _ p)))

/-- The concrete smaller map with its forward assignment of roles passes
the same vertex, root and paired-wire tests used by the uniform tables. -/
theorem asMap_accepts (R : LocalRules (I := I) T) (hslot : R.slot = slots)
    (records : ∀ i, R.recordOK (tag i)) (mark : ∀ v, R.marked (L v) ↔ v = root)
    (orient : ∀ e b, (T (tag (C.ends (e,b)).1)).direction (C.ends (e,b)).2 = b)
    (distinct : Function.Injective (R.patchId ∘ tag))
    (old : ∀ e : C.Wire, R.oldEdge (liftTag tag _ (C.ends (e,false))) (liftTag tag _ (C.ends (e,true)))) :
    R.Accepts (M) L := by
  refine ⟨fun v => records v.1,mark,?_⟩
  have eqNum : actualSlots (M) = numbering tag C R.slot := by rw [hslot,actualSlots_asMap]
  change ∃ hv : ∀ v, VertexTest T (actualSlots (M)) R.slot L v,
    ∀ e, PairTest R.patchId R.oldEdge (readEnd hv e false) (readEnd hv e true)
  rw [eqNum]
  exact ⟨vertexTests tag C R.slot orient,edgeTests tag C R.slot orient R.patchId R.oldEdge distinct old⟩

end PortGraph.ReplacementTemplate.Forward

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementSmallIso
section
/-! # Recovering the smaller decorated map up to rooted isomorphism

Changing the names of the occurrences preserves every tag, including the
chosen list index. The isomorphism uses the actual internal and exterior
wire bijections of the tree decoder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate

variable {J I O : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {H : RootedMap V E}
  {slot : Numbering T} {z : V → RoleLabel T} {patchId : J → I}
  {oldEdge : (Σ j, (T j).Stub) → (Σ j, (T j).Stub) → Prop}
  (hv : ∀ v, VertexTest T (actualSlots H) slot z v)
  (he : ∀ e, PairTest patchId oldEdge (readEnd hv e false) (readEnd hv e true))

/-- Transport an object in any template family along equality of its tag. -/
def atTag (F : J → Type) {j k : J} (eq : j = k) : F j ≃ F k := Equiv.cast (congrArg F eq)

private theorem pack_atTag (F : J → Type) {j k : J} (eq : j = k) (v : F j) :
    (⟨k,atTag F eq v⟩ : Σ j,F j) = ⟨j,v⟩ := by subst k; rfl

variable (tag : O ↪ J) (C : StubPairing (fun i => (T (tag i)).Stub))
  (occ : Copies (T := T) z ≃ O) (tagEq : ∀ c, c.1 = tag (occ c))
  (extWire : OutsideEdge hv ≃ C.Wire)

/-- Preservation of the paired cuts retains the endpoint occurrence and its
old stub after changing the role and wire coordinates by tag equality. -/
abbrev Paired : Prop := ∀ (e : OutsideEdge hv) b,
  Equiv.sigmaCongr occ (fun c => atTag (fun j => (T j).Stub) (tagEq c)) (endsEquiv hv he (e,b)) =
    C.ends (extWire e,b)

variable (paired : Paired hv he tag C occ tagEq extWire)

/-- Re-index all the decoded pieces by any occurrence coordinates bearing
the same template tags and paired exterior ends. -/
def assemblyChange :
    StubPairing.AssemblyIso (decodedPairing hv he) C (treePiece (T := T) (z := z)) (Forward.pieces tag) where
  occ := occ
  vertex c := atTag (fun j => (T j).Role) (tagEq c)
  wire c := atTag (fun j => (T j).Wire) (tagEq c)
  stub c := atTag (fun j => (T j).Stub) (tagEq c)
  outsideWire := extWire
  incidence c e b := by
    have aux {j k : J} (h : j = k) (e : (T j).Wire) (b : Bool) :
        atTag (fun j => (T j).Role) h ((T j).graph.vertex e b) =
          (T k).graph.vertex (atTag (fun j => (T j).Wire) h e) b := by subst k; rfl
    exact aux (tagEq c) e b
  attach c s := by
    have aux {j k : J} (h : j = k) (s : (T j).Stub) :
        atTag (fun j => (T j).Role) h ((T j).attach s) =
          (T k).attach (atTag (fun j => (T j).Stub) h s) := by subst k; rfl
    exact aux (tagEq c) s
  ends := paired

local notation "changeMap" => assemblyChange hv he tag C occ tagEq extWire paired

/-- The actual smaller vertex goes to its role in the matching occurrence. -/
def smallVertices : V ≃ StubPairing.Vertex (Forward.pieces (T := T) tag) :=
  (vertexEquiv hv he).trans (changeMap).vertices

/-- All internal wires keep their wire role, and all exterior wires map by
the prescribed bijection of the two sets of cut edges. -/
def smallEdges : E ≃ C.Edge (Forward.pieces (T := T) tag) := (decodedEdge hv he).trans (changeMap).edges

local notation "sv" => smallVertices hv he tag C occ tagEq extWire paired
local notation "se" => smallEdges hv he tag C occ tagEq extWire paired

theorem smallLabel (v : V) : Forward.label tag (sv v) = z v :=
  (pack_atTag (fun i => (T i).Role) (tagEq (vertexEquiv hv he v).1) _).trans (vertexEquiv_role hv he v)

theorem smallIncidence (e : E) (b : Bool) :
    sv (H.graph.vertex e b) = (Forward.graph tag C).vertex (se e) b :=
  (congrArg (changeMap).vertices (decoded_incidence hv he e b)).trans ((changeMap).map_incidence _ _)

theorem smallEnd (e : E) (b : Bool) : Forward.namedEnd tag C (se e,b) = readEnd hv e b := by
  obtain ⟨(q|q),rfl⟩ := (edgePartition hv).surjective e
  · have hw : decodedEdge hv he (edgePartition hv (.inl q)) = Sum.inl q :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inl q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_stub hv he q b]
    apply congrArg Sum.inr
    change Forward.liftTag tag (fun j => (T j).Stub) (C.ends (extWire q,b)) = _
    rw [← paired q b]
    exact pack_atTag (fun i => (T i).Stub) (tagEq (endsEquiv hv he (q,b)).1) _
  · have hw : decodedEdge hv he (edgePartition hv (.inr q)) = Sum.inr (wireEquiv hv he q) :=
      congrArg ((Equiv.refl _).sumCongr (wireEquiv hv he)) ((edgePartition hv).symm_apply_apply (.inr q))
    change Forward.namedEnd tag C ((changeMap).edges (decodedEdge hv he _),b) = readEnd hv q.val b
    rw [hw, readEnd_wire hv he q b]
    exact congrArg (fun x => Sum.inl (x,b)) (pack_atTag (fun i => (T i).Wire) (tagEq (wireEquiv hv he q).1) _)

variable [Fintype O] [DecidableEq (StubPairing.Vertex (Forward.pieces (T := T) tag))]
  (H' : RootedMap (StubPairing.Vertex (Forward.pieces (T := T) tag)) (C.Edge (Forward.pieces tag)))
  (src : H'.graph = Forward.graph tag C) (marked : RoleLabel T → Prop)
  (root : ∀ v, marked (z v) ↔ v = H.root)
  (root' : ∀ v, marked (Forward.label tag v) ↔ v = H'.root)
  (ports : ∀ e b, H'.portNumber e b = (endNumber slot (Forward.namedEnd tag C (e,b))).val)

/-- The forward replacement constructed on the recovered occurrences is
isomorphic to the smaller input, preserving the record, list position, and
role at each original vertex. -/
def smallIso : H.Iso H' where
  vertex := sv
  edge := se
  incidence e b := by rw [src]; exact smallIncidence hv he tag C occ tagEq extWire paired e b
  root := (root' _).mp ((smallLabel hv he tag C occ tagEq extWire paired H.root).symm ▸ (root _).mpr rfl)
  number e b := by
    rw [ports,smallEnd hv he tag C occ tagEq extWire paired]
    exact (congrArg Fin.val (number_readEnd hv e b)).symm

end PortGraph.ReplacementTemplate

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementAcceptedRep
section
/-! # An accepted replacement on its finite representative -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementTemplate.LocalRules
open UniformDecorations
variable {J I B V E : Type} {T : J → ReplacementTemplate.{0,0,0}} (R : LocalRules (I := I) T)
    {s h N : ℕ} (code : RoleLabel T ↪ Bits h) [CommSemiring B]
    (coefficient : (a : RoleLabel T) → (RolePort T a → Bits s) → B)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (cap : Fintype.card V ≤ N) (hs : M.Spherical)
    (z : V → RoleLabel T) (hz : R.Accepts M z)

/-- Give the vertices and edges of the accepted replacement consecutive
integer names, carrying its uniquely determined role assignment along. -/
def acceptedRep : (R.acceptedFamily code coefficient N).Rep :=
  let f := M.toRepIso cap hs
  ⟨M.toRep cap hs, z ∘ f.vertex.symm,
    (R.accepts_iso code M coefficient f z _ (fun v => congrArg z (f.vertex.symm_apply_apply v))).mp hz⟩

@[simp] theorem acceptedRep_role (v : V) :
    (R.acceptedRep code coefficient M cap hs z hz).2.val ((M.toRepIso cap hs).vertex v) = z v :=
  congrArg z ((M.toRepIso cap hs).vertex.symm_apply_apply v)

theorem acceptedRep_weight :
    R.acceptedWeight code coefficient ((R.acceptedFamily code coefficient N).classOf
      (R.acceptedRep code coefficient M cap hs z hz)) = R.roleContraction M coefficient ⟨z,hz⟩ := by
  let f := M.toRepIso cap hs
  let a := R.acceptedRep code coefficient M cap hs z hz
  change R.roleContraction a.1.map coefficient a.2 = _
  refine (R.decoratedContraction_role code a.1.map coefficient a.2).symm.trans ?_
  refine Eq.trans ?_ (R.decoratedContraction_role code M coefficient ⟨z,hz⟩)
  symm
  apply (R.spec code coefficient).decoratedContraction_iso f
  exact fun v => congrArg code (R.acceptedRep_role code coefficient M cap hs z hz v)

/-- Replacing the finite presentation of an accepted labelled map gives the
same class. -/
theorem acceptedRep_iso {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (H : RootedMap W D) (capH : Fintype.card W ≤ N) (sH : H.Spherical)
    (y : W → RoleLabel T) (hy : R.Accepts H y)
    (f : M.Iso H) (h : ∀ v, y (f.vertex v) = z v) :
    (R.acceptedFamily code coefficient N).IsIso (R.acceptedRep code coefficient M cap hs z hz)
      (R.acceptedRep code coefficient H capH sH y hy) := by
  let fM := M.toRepIso cap hs
  let fH := H.toRepIso capH sH
  let iso := (fM.symm.trans f).trans fH
  refine ⟨iso, Subtype.ext ?_⟩
  funext v
  obtain ⟨v,rfl⟩ := iso.vertex.surjective v
  change (z ∘ fM.vertex.symm) (iso.vertex.symm (iso.vertex v)) = (y ∘ fH.vertex.symm) (iso.vertex v)
  rw [iso.vertex.symm_apply_apply]
  change z (fM.vertex.symm v) = y (fH.vertex.symm (fH.vertex (f.vertex (fM.vertex.symm v))))
  rw [fH.vertex.symm_apply_apply, h]

end PortGraph.ReplacementTemplate.LocalRules

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementForwardTransport
section
/-! # Transport of a forward tree replacement under change of occurrence names

Matching the record and list index at each occurrence identifies every
internal role, wire and boundary stub. An isomorphism of the original
cut wires then transports the resulting numbered, role-labelled maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.ReplacementTemplate.Forward

variable {O O' J : Type} {T : J → ReplacementTemplate.{0,0,0}}
  [∀ j, Fintype (T j).Role] [∀ j, Fintype (T j).Wire]
  {tag : O ↪ J} {tag' : O' ↪ J}
  {C : StubPairing (fun i => (T (tag i)).Stub)} {D : StubPairing (fun i => (T (tag' i)).Stub)}
  (occ : O ≃ O') (eqTag : ∀ i, tag i = tag' (occ i)) (outside : C.Wire ≃ D.Wire)

/-- All old cuts retain their orientation and their endpoint in each template. -/
abbrev KeepsEnds : Prop := ∀ e b,
  Equiv.sigmaCongr occ (fun i => atTag (fun j => (T j).Stub) (eqTag i)) (C.ends (e,b)) =
    D.ends (outside e,b)

variable (ends : KeepsEnds occ eqTag outside)

/-- Reindex the pieces of a forward replacement by equal catalogue tags. -/
def transportAssembly : StubPairing.AssemblyIso C D (pieces tag) (pieces tag') where
  occ := occ
  vertex i := atTag (fun j => (T j).Role) (eqTag i)
  wire i := atTag (fun j => (T j).Wire) (eqTag i)
  stub i := atTag (fun j => (T j).Stub) (eqTag i)
  outsideWire := outside
  incidence i e b := by
    have same {j k : J} (eq : j = k) (e : (T j).Wire) :
        atTag (fun j => (T j).Role) eq ((T j).graph.vertex e b) =
          (T k).graph.vertex (atTag (fun j => (T j).Wire) eq e) b := by subst k; rfl
    exact same (eqTag i) e
  attach i s := by
    have same {j k : J} (eq : j = k) (s : (T j).Stub) :
        atTag (fun j => (T j).Role) eq ((T j).attach s) =
          (T k).attach (atTag (fun j => (T j).Stub) eq s) := by subst k; rfl
    exact same (eqTag i) s
  ends := ends

private theorem pack_cast (F : J → Type) {j k : J} (h : j = k) (x : F j) :
    (⟨k,atTag F h x⟩ : Σ a, F a) = ⟨j,x⟩ := by subst k; rfl

local notation "A" => transportAssembly occ eqTag outside ends

/-- The entire role label is retained, including the selected list index. -/
theorem transport_label (v : StubPairing.Vertex (pieces (T := T) tag)) :
    label tag' ((A).vertices v) = label tag v :=
  pack_cast (fun j => (T j).Role) (eqTag v.1) v.2

/-- The dart at either side of a transported wire reads the same template end. -/
theorem transport_end (e : C.Edge (pieces (T := T) tag)) (b : Bool) :
    namedEnd tag' D ((A).edges e,b) = namedEnd tag C (e,b) := by
  rcases e with e | ⟨i,e⟩
  · change (Sum.inr (liftTag tag' (fun j => (T j).Stub) (D.ends (outside e,b))) : End T) =
      Sum.inr (liftTag tag (fun j => (T j).Stub) (C.ends (e,b)))
    rw [← ends e b]
    exact congrArg Sum.inr (pack_cast (fun j => (T j).Stub) (eqTag _) _)
  · exact congrArg (fun z => Sum.inl (z,b)) (pack_cast (fun j => (T j).Wire) (eqTag i) e)

variable [Fintype O] [Fintype O']
  [DecidableEq (StubPairing.Vertex (pieces (T := T) tag))]
  [DecidableEq (StubPairing.Vertex (pieces (T := T) tag'))]
  (M : RootedMap (StubPairing.Vertex (pieces (T := T) tag)) (C.Edge (pieces tag)))
  (H : RootedMap (StubPairing.Vertex (pieces (T := T) tag')) (D.Edge (pieces tag')))
  (src : M.graph = graph tag C) (dst : H.graph = graph tag' D)
  (marked : RoleLabel T → Prop)
  (root : ∀ v, marked (label tag v) ↔ v = M.root)
  (root' : ∀ v, marked (label tag' v) ↔ v = H.root)
  (slot : Numbering T)
  (ports : ∀ e b, M.portNumber e b = (endNumber slot (namedEnd tag C (e,b))).val)
  (ports' : ∀ e b, H.portNumber e b = (endNumber slot (namedEnd tag' D (e,b))).val)

/-- The distinguished root and consecutive port numbers are preserved. -/
def transportIso : M.Iso H :=
  (A).rootedIso M H src dst
    ((root' _).mp ((transport_label occ eqTag outside ends M.root).symm ▸ (root _).mpr rfl))
    (fun e b => (ports e b).trans (by rw [ports',transport_end occ eqTag outside ends]))

end PortGraph.ReplacementTemplate.Forward

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementRecordRecovery
section
/-! # Re-extraction recovers the literal patch record

After expanding any collection of patch records, sorting by the certified
names in each occurrence returns exactly the saved list. Every numbered
internal pair and every distinguished stub is recovered.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {J A : Type} {K : ℕ} (R : J → PatchRecord K A)
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- The actual ambient dart of a recorded slot in an expanded occurrence. -/
def ambient (j : J) (p : (R j).shape.Dart) : C.Edge (pieces R) × Bool :=
  (namedDarts R C).symm ⟨⟨j,p.1⟩,p.2⟩

theorem ambient_owner (j : J) (p : (R j).shape.Dart) :
    (graph R C).vertex (ambient R C j p).1 (ambient R C j p).2 = ⟨j,p.1⟩ :=
  (namedDarts_owner R C _).symm.trans (congrArg Sigma.fst ((namedDarts R C).apply_symm_apply _))

theorem ambient_internal (j : J) (e : (R j).shape.Wire) (b : Bool) :
    ambient R C j ((R j).shape.read (.inl (e,b))) = (Sum.inr ⟨j,e⟩,b) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  cases b <;> rfl

theorem ambient_stub (j : J) (s : (R j).shape.Stub) :
    ambient R C j s.val = (Sum.inl (C.ends.symm ⟨j,s⟩).1,(C.ends.symm ⟨j,s⟩).2) := by
  apply (namedDarts R C).symm_apply_eq.mpr
  let f (q : Σ i, (R i).shape.Stub) :
      Σ v : vertices R, Fin ((R v.1).shape.typeAt v.2).degree.val :=
    ⟨⟨q.1,q.2.val.1⟩,q.2.val.2⟩
  exact congrArg f (C.ends.apply_symm_apply ⟨j,s⟩).symm

theorem ambient_pair (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p ≠ p) :
    ambient R C j ((R j).shape.opposite p) = cross (ambient R C j p) := by
  obtain ⟨(⟨e,(_|_)⟩|s),rfl⟩ := (R j).shape.read_bijective.surjective p
  · exact (ambient_internal R C j e true).trans (congrArg cross (ambient_internal R C j e false)).symm
  · change ambient R C j ((R j).shape.opposite ((R j).shape.opposite e.val)) = _
    rw [(R j).shape.involutive]
    exact (ambient_internal R C j e false).trans (congrArg cross (ambient_internal R C j e true)).symm
  · exact False.elim (h s.property)

theorem ambient_stub_exits (j : J) (p : (R j).shape.Dart) (h : (R j).shape.opposite p = p) :
    ((graph R C).vertex (ambient R C j p).1 (!(ambient R C j p).2)).1 ≠ j := by
  let s : (R j).shape.Stub := ⟨p,h⟩
  have he := congrArg Sigma.fst (C.ends.apply_symm_apply ⟨j,s⟩)
  have hx (e : C.Wire) (b : Bool) : (C.ends (e,!b)).1 ≠ (C.ends (e,b)).1 := by
    cases b with
    | false => exact (C.cross e).symm
    | true => exact C.cross e
  have ha := ambient_stub R C j s
  change ambient R C j p = _ at ha
  rw [ha]
  let q := C.ends.symm ⟨j,s⟩
  change ((C.assemble (pieces R)).vertex (.inl q.1) (!q.2)).1 ≠ j
  rw [StubPairing.vertex_exterior]
  exact fun h' => hx q.1 q.2 (h'.trans he.symm)

variable [Fintype J]

/-- The vertices in one expanded occurrence, as an actual finite subset. -/
def occurrence (j : J) : Finset (vertices R) := Finset.univ.filter (fun v => v.1 = j)

@[simp] theorem mem_occurrence (j : J) (v : vertices R) : v ∈ occurrence R j ↔ v.1 = j := by
  simp [occurrence]

def occurrenceEquiv (j : J) : (R j).shape.Vertex ≃ ↥(occurrence R j) where
  toFun i := ⟨⟨j,i⟩,(mem_occurrence R j _).mpr rfl⟩
  invFun v := (mem_occurrence R j _).mp v.property ▸ v.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,v⟩,h⟩
    obtain rfl : i = j := (mem_occurrence R j _).mp h
    rfl

theorem occurrence_card (j : J) : (occurrence R j).card = (R j).shape.size.val := by
  simpa only [Fintype.card_coe, PatchShape.Vertex, Fintype.card_fin] using
    (Fintype.card_congr (occurrenceEquiv R j)).symm

theorem occurrence_nonempty (j : J) : (occurrence R j).Nonempty := Finset.card_pos.mp
  ((R j).shape.positive.trans_eq (occurrence_card R j).symm)

theorem occurrence_small (j : J) : (occurrence R j).card ≤ K :=
  (occurrence_card R j).trans_le (Nat.le_of_lt_succ (R j).shape.size.isLt)

variable (orient : ∀ (e : C.Wire) (b : Bool), (C.ends (e,b)).2.val.side = b)
  (r : vertices R) (hc : (graph R C).ConnectedFrom r)
  (hr : ∀ v : vertices R, ((R v.1).shape.typeAt v.2).root = decide (v = r))

include orient hr in
/-- The reverse construction followed by canonical extraction recovers each
record, including its full certificate fields, internal edge pairs, and stubs. -/
theorem extract_asMap (name : vertices R ↪ ℕ) (j : J)
    (sorted : StrictMono (fun i : (R j).shape.Vertex => name ⟨j,i⟩)) :
    extract (asMap R C r hc) (labels R) (occurrence R j) name
      (occurrence_nonempty R j) (occurrence_small R j) = R j := by
  apply extract_presented _ _ _ _ _ _ _ (occurrenceEquiv R j) sorted
    (fun i => asMap_typeAt R C orient r hc hr ⟨j,i⟩) (fun _ => rfl)
    (ambient R C j) (ambient_owner R C j)
  · intro p
    refine (asMap_portNumber R C r hc _ _).trans ?_
    exact congrArg (fun q => q.2.val) ((namedDarts R C).apply_symm_apply ⟨⟨j,p.1⟩,p.2⟩)
  · intro p h
    exact fun hin => ambient_stub_exits R C j p h ((mem_occurrence R j _).mp hin)
  · exact ambient_pair R C j

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPairRecovery
section
/-! # Re-extraction preserves the exterior wire pairing

For an expansion indexed by its decoded occurrences, each cut end remains
the same sorted old slot, and re-extraction keeps the same two ends of every
exterior wire. This verifies equality of the pairing used by a second forward
replacement, after transporting stubs along the literal record equalities.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord

variable {A J : Type} {K : ℕ} (R : J → PatchRecord K A) [Fintype J]
  (C : StubPairing (fun j => (R j).shape.Stub))

/-- Every expanded occurrence is exactly one recovered old block. -/
def occurrencePartition : Partition (vertices R) J K where
  part := Sigma.fst
  block := occurrence R
  mem_block := mem_occurrence R
  nonempty := occurrence_nonempty R
  bounded := occurrence_small R

variable (r : vertices R) (hc : (graph R C).ConnectedFrom r) (name : vertices R ↪ ℕ)

/-- Renaming a stub by a literal equality of canonical records. -/
def castStub {U T : PatchRecord K A} (h : U = T) : U.shape.Stub ≃ T.shape.Stub :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Stub) h)

private theorem castStub_label {U T : PatchRecord K A} (h : U = T) (s : U.shape.Stub) :
    T.label (castStub h s).val.1 = U.label s.val.1 := by subst T; rfl

private theorem castStub_slot {U T : PatchRecord K A} (h : U = T) (s : U.shape.Stub) :
    (castStub h s).val.2.val = s.val.2.val := by subst T; rfl

variable (saved : ∀ j, R j = (occurrencePartition R).record (asMap R C r hc) (labels R) name j) (readName : A → ℕ) (names : ∀ v, readName (labels R v) = name v)

include saved names in
theorem cast_stub_dart (j : J) (s : (R j).shape.Stub) :
    (occurrencePartition R).oldDart (asMap R C r hc) (labels R) name j (castStub (saved j) s).val = ambient R C j s.val := by
  let u := castStub (saved j) s
  let v := (occurrencePartition R).vertexAt name j u.val.1
  have hl : labels R v = (R j).label s.val.1 := castStub_label (saved j) s
  have ho : v = ⟨j,s.val.1⟩ := name.injective ((names v).symm.trans
    ((congrArg readName hl).trans (names ⟨j,s.val.1⟩)))
  apply dart_ext (asMap R C r hc)
  · exact (actual_owner (asMap R C r hc) ((occurrencePartition R).vertexAt name j) u.val).trans (ho.trans (ambient_owner R C j s.val).symm)
  · have hs : (asMap R C r hc).portNumber (ambient R C j s.val).1 (ambient R C j s.val).2 = s.val.2.val :=
      (asMap_portNumber R C r hc _ _).trans (congrArg (fun q => q.2.val)
        ((namedDarts R C).apply_symm_apply ⟨⟨j,s.val.1⟩,s.val.2⟩))
    exact (actual_slot (asMap R C r hc) ((occurrencePartition R).vertexAt name j) u.val).trans ((castStub_slot (saved j) s).trans hs.symm)

include saved names in
/-- Both oriented endpoints of a surviving cut edge remain its original
occurrence and old stub, without changing the list position carried separately
by that occurrence. -/
theorem pairing_recovered (e : C.Wire) (b : Bool) :
    (Equiv.sigmaCongrRight (fun j => castStub (saved j))) (C.ends (e,b)) =
      ((occurrencePartition R).pairing (asMap R C r hc) (labels R) name).ends (C.exteriorEquiv (pieces R) e,b) := by
  apply ((occurrencePartition R).cutDarts (asMap R C r hc) (labels R) name).eq_symm_apply.mpr
  let a := C.ends (e,b)
  let u := castStub (saved a.1) a.2
  have hd := cast_stub_dart R C r hc name saved readName names a.1 a.2
  have hs := ambient_stub R C a.1 a.2
  change ambient R C a.1 a.2.val = (Sum.inl (C.ends.symm a).1,(C.ends.symm a).2) at hs
  rw [show C.ends.symm a = (e,b) from C.ends.symm_apply_apply _] at hs
  have h := ((occurrencePartition R).cutDarts_read (asMap R C r hc) (labels R) name a.1 u).trans (hd.trans hs)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : C.Edge (pieces R) × Bool => q.2) h)

end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementOldIso
section
/-! # Reindexing an assembly of old records

An occurrence bijection carrying the saved records and paired boundary stubs
induces an isomorphism of the expanded numbered maps. The local vertex
coordinates, labels, and numbered ports are preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.PatchRecord

variable {A J L : Type} {K : ℕ}

def castVertex {U V : PatchRecord K A} (h : U = V) : U.shape.Vertex ≃ V.shape.Vertex :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Vertex) h)

def castWire {U V : PatchRecord K A} (h : U = V) : U.shape.Wire ≃ V.shape.Wire :=
  Equiv.cast (congrArg (fun X : PatchRecord K A => X.shape.Wire) h)

/-- Reindexing data for occurrences and for the surviving exterior wires. -/
structure Reindexing (R : J → PatchRecord K A) (S : L → PatchRecord K A)
    (P : StubPairing (fun j => (R j).shape.Stub)) (Q : StubPairing (fun i => (S i).shape.Stub)) where
  occ : J ≃ L
  saved : ∀ j, R j = S (occ j)
  wire : P.Wire ≃ Q.Wire
  ends : ∀ e b, Equiv.sigmaCongr occ (fun j => castStub (saved j)) (P.ends (e,b)) = Q.ends (wire e,b)

namespace Reindexing

variable {R : J → PatchRecord K A} {S : L → PatchRecord K A}
  {P : StubPairing (fun j => (R j).shape.Stub)} {Q : StubPairing (fun i => (S i).shape.Stub)}
  (d : Reindexing R S P Q)

private theorem cast_incidence {U V : PatchRecord K A} (h : U = V) (e : U.shape.Wire) (b : Bool) :
    castVertex h (U.toPiece.graph.vertex e b) = V.toPiece.graph.vertex (castWire h e) b := by
  subst V
  rfl

private theorem cast_attach {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
    castVertex h (U.toPiece.attach s) = V.toPiece.attach (castStub h s) := by subst V; rfl

/-- The occurrence change of coordinates on all vertices, wires and stubs. -/
def assembly : StubPairing.AssemblyIso P Q (pieces R) (pieces S) where
  occ := d.occ
  vertex j := castVertex (d.saved j)
  wire j := castWire (d.saved j)
  stub j := castStub (d.saved j)
  outsideWire := d.wire
  incidence j := cast_incidence (d.saved j)
  attach j := cast_attach (d.saved j)
  ends := d.ends

theorem vertex_index (v : vertices R) : (d.assembly.vertices v).2.val = v.2.val := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) : (castVertex h i).val = i.val := by
    subst V
    rfl
  exact aux (d.saved v.1) v.2

theorem labels (v : vertices R) : PatchRecord.labels R v = PatchRecord.labels S (d.assembly.vertices v) := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) : U.label i = V.label (castVertex h i) := by
    subst V
    rfl
  exact aux (d.saved v.1) v.2

theorem vertex_type (v : vertices R) :
    (R v.1).shape.typeAt v.2 = (S (d.assembly.vertices v).1).shape.typeAt (d.assembly.vertices v).2 := by
  have aux {U V : PatchRecord K A} (h : U = V) (i : U.shape.Vertex) :
      U.shape.typeAt i = V.shape.typeAt (castVertex h i) := by subst V; rfl
  exact aux (d.saved v.1) v.2

theorem port_slot (e : P.Edge (pieces R)) (b : Bool) :
    (namedDarts R P (e,b)).2.val = (namedDarts S Q (d.assembly.edges e,b)).2.val := by
  rcases e with e | ⟨j,e⟩
  · have slot {U V : PatchRecord K A} (h : U = V) (s : U.shape.Stub) :
        s.val.2.val = (castStub h s).val.2.val := by subst V; rfl
    let number (t : Σ i, (S i).shape.Stub) := t.2.val.2.val
    exact (slot (d.saved _) (P.ends (e,b)).2).trans (congrArg number (d.ends e b))
  · have slot {U V : PatchRecord K A} (h : U = V) (x : U.shape.Wire) :
        (U.shape.read (.inl (x,b))).2.val = (V.shape.read (.inl (castWire h x,b))).2.val := by subst V; rfl
    exact slot (d.saved j) e

variable [Fintype J] [Fintype L] (r : vertices R) (s : vertices S)
  (conn : (graph R P).ConnectedFrom r) (conn' : (graph S Q).ConnectedFrom s)

/-- Agreement between saved and actual types identifies the two marked roots. -/
theorem root_of_types
    (types : ∀ v, (asMap R P r conn).typeAt v = (R v.1).shape.typeAt v.2)
    (types' : ∀ v, (asMap S Q s conn').typeAt v = (S v.1).shape.typeAt v.2) :
    d.assembly.vertices r = s := by
  have h := congrArg MapType.root (((types r).trans (d.vertex_type r)).trans (types' _).symm)
  change decide (r = r) = decide (d.assembly.vertices r = s) at h
  simpa using h.symm

/-- A change of occurrence names and exterior wire names yields an actual
rooted, oriented, port-number-preserving isomorphism of the old maps. -/
def iso (root : d.assembly.vertices r = s) :
    (asMap R P r conn).Iso (asMap S Q s conn') :=
  d.assembly.rootedIso _ _ rfl rfl root fun e b =>
    ((asMap_portNumber R P r conn e b).trans (d.port_slot e b)).trans
      (asMap_portNumber S Q s conn' _ b).symm

end Reindexing
end PortGraph.PatchRecord

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementPairIso
section
/-! # Transport of the canonical cut pairing to another map presentation -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace PortGraph.PatchRecord.Partition

variable {A V E W D J L : Type} {K : ℕ}
  [Fintype V] [Fintype E] [DecidableEq V] [Fintype W] [Fintype D] [DecidableEq W]
  (P : Partition V J K) (Q : Partition W L K) (M : RootedMap V E) (H : RootedMap W D)
  (f : M.Iso H) (occ : J ≃ L) (parts : ∀ v, Q.part (f.vertex v) = occ (P.part v))

/-- Changing presentation preserves cut wires, even if several cut wires
join the same two occurrences. -/
def cutEquiv : M.graph.CrossEdge P.part ≃ H.graph.CrossEdge Q.part :=
  f.edge.subtypeEquiv (by
    intro e
    change (P.part (M.graph.vertex e false) ≠ P.part (M.graph.vertex e true)) ↔
      Q.part (H.graph.vertex (f.edge e) false) ≠ Q.part (H.graph.vertex (f.edge e) true)
    rw [← f.incidence, ← f.incidence, parts, parts, occ.injective.ne_iff])

variable (z : V → A) (z' : W → A) (name : V ↪ ℕ) (name' : W ↪ ℕ)
  (readName : A → ℕ) (hn : ∀ w, readName (z' w) = name' w) (hl : ∀ v, z' (f.vertex v) = z v)
  (saved : ∀ j, P.record M z name j = Q.record H z' name' (occ j))

private theorem castStub_properties {R S : PatchRecord K A} (eq : R = S) (s : R.shape.Stub) :
    S.label (castStub eq s).val.1 = R.label s.val.1 ∧
      (castStub eq s).val.2.val = s.val.2.val := by subst S; exact ⟨rfl,rfl⟩

include saved hn hl in
theorem oldDart_iso (j : J) (s : (P.record M z name j).shape.Stub) :
    Q.oldDart H z' name' (occ j) (castStub (saved j) s).val =
      (f.edge.prodCongr (Equiv.refl Bool)) (P.oldDart M z name j s.val) := by
  let u := castStub (saved j) s
  let v := P.vertexAt name j s.val.1
  let w := Q.vertexAt name' (occ j) u.val.1
  have h := castStub_properties (saved j) s
  have hlabel : z' w = z v := h.1
  have hsite : w = f.vertex v := name'.injective (((hn w).symm.trans
    (congrArg readName (hlabel.trans (hl v).symm))).trans (hn _))
  let p := P.oldDart M z name j s.val
  apply dart_ext H
  · exact (actual_owner H _ u.val).trans (hsite.trans ((congrArg f.vertex
      (actual_owner M _ s.val).symm).trans (f.incidence p.1 p.2)))
  · exact (actual_slot H _ u.val).trans (h.2.trans ((actual_slot M _ s.val).symm.trans (f.number p.1 p.2)))

include saved hn hl in
/-- The extracted, directed pairing is natural for a change of numbered map
presentation, retaining the vertex-stub names determined by full labels. -/
theorem pairing_iso (e : (P.pairing M z name).Wire) (b : Bool) :
    Equiv.sigmaCongr occ (fun j => castStub (saved j)) ((P.pairing M z name).ends (e,b)) =
      (Q.pairing H z' name').ends (cutEquiv P Q M H f occ parts e,b) := by
  apply (Q.cutDarts H z' name').eq_symm_apply.mpr
  let a := (P.pairing M z name).ends (e,b)
  let u := castStub (saved a.1) a.2
  have hd := oldDart_iso P Q M H f occ z z' name name' readName hn hl saved a.1 a.2
  have he := P.stubDart M z name (e,b)
  have h := (Q.cutDarts_read H z' name' (occ a.1) u).trans (hd.trans
    (congrArg (f.edge.prodCongr (Equiv.refl Bool)) he))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun q : D × Bool => q.2) h)

end PortGraph.PatchRecord.Partition

end

end SpectralBooks
end LinearAlgebra
end OAI
end
