-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0318
import OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinCost
import OAI.LinearAlgebra.SpectralBooks.UniformDecorations.GridUniversalPolynomial
import OAI.Fused.B0120
import OAI.Fused.B0205
import OAI.Fused.B0036

-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinUniformCover
section
/-! # Recognizing a numbered rooted map from local names

The vertex type checks the root mark and the number of incident ports. A wire
checks that its named endpoints and both port numbers describe a target wire.
These tests recover the unique rooted map isomorphism, including at loops.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace GridPin

open PortGraph
variable {V E W D : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {M : RootedMap V E} {H : RootedMap W D}

private theorem portNumber_at (M : RootedMap V E) (v : V) (p : M.graph.Port v) :
    M.portNumber p.val.1 p.val.2 = (M.num v p).val := by
  rcases p with ⟨⟨e,b⟩,rfl⟩
  rfl

/-- Maps of vertex and edge names that match the local checks give a covering. -/
def coveringOfLocal (f : V → W) (g : E → D)
    (typeAt : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    Covering M.graph H.graph where
  vertexName := f
  edgeName := g
  incidence := inc
  lift d b v hv := by
    let L (p : M.graph.Port v) : H.graph.Port (f v) :=
      ⟨(g p.val.1,p.val.2), (inc _ _).symm.trans (congrArg f p.property)⟩
    have hL (p : M.graph.Port v) : (M.num v p).val = (H.num (f v) (L p)).val :=
      (portNumber_at M v p).symm.trans ((num _ _).trans (portNumber_at H _ (L p)))
    have inj : Function.Injective L := fun p q h =>
      (M.num v).injective (Fin.ext ((hL p).trans ((congrArg (fun z => (H.num _ z).val) h).trans (hL q).symm)))
    have card : Fintype.card (M.graph.Port v) = Fintype.card (H.graph.Port (f v)) :=
      congrArg (fun θ : MapType => θ.degree.val) (typeAt v)
    have surj := ((Fintype.bijective_iff_injective_and_card L).mpr ⟨inj,card⟩).surjective
    obtain ⟨p,hp⟩ := surj ⟨(d,b),hv.symm⟩
    have hb : p.val.2 = b := congrArg (fun z : H.graph.Port (f v) => z.val.2) hp
    have he : g p.val.1 = d := congrArg (fun z : H.graph.Port (f v) => z.val.1) hp
    subst b
    refine ⟨p.val.1, ⟨p.property, he⟩, ?_⟩
    rintro e ⟨hv',he'⟩
    let q : M.graph.Port v := ⟨(e,p.val.2),hv'⟩
    have hq : L q = L p := Subtype.ext (Prod.ext (he'.trans he.symm) rfl)
    exact congrArg (fun z : M.graph.Port v => z.val.1) (inj hq)

/-- A successful local naming gives a map isomorphism with the given names. -/
def isoOfLocal (f : V → W) (g : E → D)
    (types : ∀ v, M.typeAt v = H.typeAt (f v))
    (inc : ∀ e b, f (M.graph.vertex e b) = H.graph.vertex (g e) b)
    (num : ∀ e b, M.portNumber e b = H.portNumber (g e) b) :
    M.Iso H := by
  let C := coveringOfLocal f g types inc num
  have root (v : V) : v = M.root ↔ f v = H.root := by
    have h := congrArg MapType.root (types v)
    simpa [RootedMap.typeAt] using h
  exact RootedMap.Iso.ofCovering C ((root _).mp rfl)
    ⟨M.root,(root _).mp rfl,fun v hv => (root v).mpr hv⟩ num

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinUniform
section
/-! # Pinning a finite map inside the universal spherical-map polynomial

A vertex guesses its name in a prescribed rooted map and checks its own type.
Each wire compares both endpoint names and both port numbers with a target wire.
The only surviving map class is the prescribed isomorphism class, with a unique
decoration. Its weight is exactly the contraction of the given named tables.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace GridPin

open UniformDecorations PortGraph

variable {V E W D K : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  [Fintype W] [Fintype D] [DecidableEq W]
  {s : ℕ}

/-- A target vertex name fits in the ceiling logarithm of the number of vertices. -/
private def name (W : Type*) [Fintype W] : W ↪ Bits (Nat.clog 2 (Fintype.card W)) :=
  (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

private def readName (H : RootedMap W D) (d : Bits (Nat.clog 2 (Fintype.card W))) : W :=
  letI : Nonempty W := ⟨H.root⟩
  Function.invFun (name W) d

@[simp] private theorem readName_name (H : RootedMap W D) (v : W) :
    readName H (name W v) = v := by
  let : Nonempty W := ⟨H.root⟩
  exact Function.leftInverse_invFun (name W).injective v

variable (H : RootedMap W D)
  (T : (v : W) → (H.graph.Port v → Bits s) → K)

/-- The local name tests and the table indexed by the decoded vertex. -/
def pinSpec [Zero K] : Spec K s (Nat.clog 2 (Fintype.card W)) where
  vertexOK θ d := name W (readName H d) = d ∧ θ = H.typeAt (readName H d)
  edgeOK a b := ∃ e : D,
    readName H a.1 = H.graph.vertex e false ∧ a.2.2.val = H.portNumber e false ∧
    readName H b.1 = H.graph.vertex e true ∧ b.2.2.val = H.portNumber e true
  tensor θ d x :=
    let v := readName H d
    if h : (H.typeAt v).degree.val = θ.degree.val then
      T v (fun p => x ((H.num v p).cast h))
    else 0

/-- Looking up the named entry preserves any formula weight bound. -/
theorem pinSpec_tensor_hasFormula {I F : Type*} [Field F]
    (T : (v : W) → (H.graph.Port v → Bits s) → MvPolynomial I F)
    {B : ℕ} (hB : 1 ≤ B) (hT : ∀ v x, PlanarPatch.HasFormula B (T v x))
    (θ : MapType) (d : Bits (Nat.clog 2 (Fintype.card W))) (x : Fin θ.degree.val → Bits s) :
    PlanarPatch.HasFormula B ((pinSpec H T).tensor θ d x) := by
  dsimp only [pinSpec]
  split
  · exact hT ..
  · simpa using (PlanarPatch.HasFormula.const (I := I) (0 : F)).mono hB

variable [CommSemiring K]

private theorem valid_iff_iso (M : RootedMap V E) (d : V → Bits (Nat.clog 2 (Fintype.card W))) :
    (pinSpec H T).Valid (view M) d ↔ ∃ f : M.Iso H, ∀ v, d v = name W (f.vertex v) := by
  constructor
  · rintro ⟨hv,he⟩
    let f v := readName H (d v)
    have types (v : V) : M.typeAt v = H.typeAt (f v) := (hv v).2
    have edge (e : E) : ∃ e' : D, ∀ b, f (M.graph.vertex e b) = H.graph.vertex e' b ∧
        M.portNumber e b = H.portNumber e' b := by
      obtain ⟨e', ht, hnt, hh, hnh⟩ := he e
      exact ⟨e', fun b => by cases b <;> first | exact ⟨ht,hnt⟩ | exact ⟨hh,hnh⟩⟩
    choose g hg using edge
    exact ⟨isoOfLocal f g types (fun e b => (hg e b).1) (fun e b => (hg e b).2),
      fun v => (hv v).1.symm⟩
  · rintro ⟨f, hd⟩
    constructor
    · intro v
      change name W (readName H (d v)) = d v ∧ M.typeAt v = H.typeAt (readName H (d v))
      rw [hd, readName_name]
      exact ⟨rfl,typeAt_iso f v⟩
    · intro e
      refine ⟨f.edge e, ?_, f.number e false, ?_, f.number e true⟩
      · change readName H (d (M.graph.vertex e false)) = _
        rw [hd, readName_name, f.incidence]
      · change readName H (d (M.graph.vertex e true)) = _
        rw [hd, readName_name, f.incidence]

private theorem pinSpec_tensor_name (v : W) (x : H.graph.Port v → Bits s) :
    (pinSpec H T).tensor (H.typeAt v) (name W v) (fun i => x ((H.num v).symm i)) = T v x := by
  exact atName _ v (readName_name H v) x
where
  atName (d : Bits (Nat.clog 2 (Fintype.card W))) (v : W) (h : readName H d = v)
      (x : H.graph.Port v → Bits s) :
      (pinSpec H T).tensor (H.typeAt v) d (fun i => x ((H.num v).symm i)) = T v x := by
    subst v
    simp [pinSpec]
    apply congrArg (T _)
    funext p
    exact congrArg x ((H.num _).symm_apply_apply p)

private theorem eval_pinSpec_self : eval H (pinSpec H T).compiled =
    H.graph.contraction (A := fun _ => Bits s) T := by
  have valid (d : W → Bits (Nat.clog 2 (Fintype.card W))) :
      (pinSpec H T).Valid (view H) d ↔ d = name W := by
    rw [valid_iff_iso]
    constructor
    · rintro ⟨f,hf⟩
      obtain rfl : f = .refl H := Subsingleton.elim _ _
      exact funext hf
    · rintro rfl
      exact ⟨.refl H, fun _ => rfl⟩
  unfold eval
  rw [Spec.contraction_compiled]
  simp only [valid, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold Spec.decoratedContraction
  congr 1
  exact funext fun v => funext fun x => pinSpec_tensor_name H T v x

/-- In the sum over spherical map classes, only the prescribed map contributes.
Its unique valid decoration evaluates the original named contraction. -/
theorem Z_pinSpec [DecidableEq D] {N : ℕ} (hN : Fintype.card W ≤ N) (hs : H.Spherical) :
    Z N _ (pinSpec H T).compiled = H.graph.contraction (A := fun _ => Bits s) T := by
  classical
  let c := H.toClass hN hs
  unfold Z
  rw [Finset.sum_eq_single c]
  · change classEval (Quotient.mk _ (H.toRep hN hs)) _ = _
    rw [classEval_mk, ← eval_iso (H.toRepIso hN hs)]
    exact eval_pinSpec_self H T
  · intro a _ hne
    rw [classEval_out]
    unfold eval
    rw [Spec.contraction_compiled]
    apply Finset.sum_eq_zero
    intro d _
    apply ite_eq_right_iff.mpr
    intro hv
    exfalso
    obtain ⟨f,_⟩ := (valid_iff_iso H T _ _).mp hv
    apply hne
    rw [← Quotient.out_eq a]
    exact (MapClass.eq_iff_iso a.out _).mpr ⟨f.trans (H.toRepIso hN hs)⟩
  · simp

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPin.GridPinInitial
section
/-! # Initializing the map sum with a bipartite independent-set grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace GridPin

open UniformDecorations Arithmetic.RecursiveBlock

variable {K : Type*} [Field K]

/-- A single family of shared, type-indexed tables realizes a prescribed
spherical map. Its input tables may contain both variables and constants. -/
theorem pinCircuit {V D I : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
    (H : PortGraph.RootedMap V D) {N : ℕ} (hc : Fintype.card V ≤ N) (hs : H.Spherical)
    (T : (v : V) → (H.graph.Port v → Bits 1) → MvPolynomial I K)
    (hT : ∀ v x, PlanarPatch.HasFormula 1 (T v x)) :
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K I (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        H.graph.contraction (A:=fun _ => Bits 1) T =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  let h := Nat.clog 2 (Fintype.card V)
  let S := pinSpec H T
  have hN : 0 < N := (Fintype.card_pos_iff.mpr ⟨H.root⟩).trans_le hc
  have hh : h ≤ Nat.clog 2 (2*N) := Nat.clog_mono_right _ (hc.trans (by omega))
  obtain ⟨hwpos, hw, hcost⟩ := pinBounds hN hh
  obtain ⟨p, heval, hp⟩ := S.compile_family (W:=1) le_rfl
    (pinSpec_tensor_hasFormula H T le_rfl hT)
  refine ⟨width 1 h, hwpos, hw, p, ?_, ?_⟩
  · exact (by simpa only [mul_one] using hp : p.cost ≤ Fintype.card (Address (width 1 h)) * (2^h+1)).trans hcost
  · calc
      H.graph.contraction (A:=fun _ => Bits 1) T = Z N (width 1 h) S.compiled := (Z_pinSpec H T hc hs).symm
      _ = Z N (width 1 h) (fun θ a => familyPolynomial p ⟨θ,a⟩) := by
        apply congrArg (Z N (width 1 h))
        funext θ a
        exact (heval ⟨θ,a⟩).symm
      _ = _ := (bind₁_Zpoly (familyPolynomial p) N).symm

/-- For nonempty vertex classes one type-keyed table family pins the precise
independent-set polynomial in the map sum. The wire width is logarithmic in
the size of the grid and all entries are formed with polynomially many gates. -/
theorem initialPin {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (E : Fin m → Fin n → Prop) :
    let N := m*n + 2*(m+n)
    ∃ W, 0 < W ∧ W ≤ pinConstant * Nat.clog 2 (2*N) ∧
      ∃ p : Family K (Vars m n) (Address W),
        p.cost ≤ 2^(pinConstant * Nat.clog 2 (2*N)) ∧
        IndependentSetGrid.polynomial (R := K) E =
          MvPolynomial.bind₁ (familyPolynomial p) (Zpoly N W) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨W, hpos, hw, p, hc, he⟩ := pinCircuit (rooted m n) (vertex_count _ _).le
    (spherical m n) (bitTable (K := K) E) (bitTable_hasFormula E)
  exact ⟨W, hpos, hw, p, hc, (contraction_bitTable E).symm.trans he⟩

end GridPin

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.UniformDecorations.GridRoundCircuit
section
/-! # Gate and width accounting for the uniform planar compression round -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial PlanarPatch
open scoped BigOperators Classical NNReal

noncomputable section
variable {F : Type*} [Field F]

/-- The complete uniform table family, with its width and gate count after
edge decorations are packed. The original polynomial is an identity in the
table indeterminates at the old width. -/
theorem build_compression_round {n m w s h A B : ℕ} (hn : 0 < n) (hw : 0 < w)
    (S : Spec (MvPolynomial (Address w) F) s h) (hs : s ≤ 8*w)
    (hh : h ≤ w + A * Nat.clog 2 (2*n))
    (hform : ∀ θ d x, HasFormula (2^(B*(w+1))) (S.tensor θ d x))
    (heq : Zpoly n w = Z m (width s h) S.compiled) :
    let D := 2*A + 16
    let C := 49 + 4*D + A + B
    ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'),
        p.cost ≤ 2^(C*(w + Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly m w') := by
  let L := Nat.clog 2 (2*n)
  let D := 2*A+16
  let C := 49+4*D+A+B
  have hL : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hwidth : width s h ≤ 10*w + D*L := by
    rw [width_eq]
    change h ≤ w + A*L at hh
    dsimp [D]
    nlinarith
  obtain ⟨p, hp, hcost⟩ := S.compile_family (W := 2^(B*(w+1))) (Nat.one_le_pow _ _ (by decide)) hform
  refine ⟨width s h, by rw [width_eq]; omega, ?_, p, ?_, ?_⟩
  · have hDC : D ≤ C := by dsimp [C]; omega
    exact hwidth.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hDC) _)
  · have hcard := card_address_le (width s h)
    rw [card_mapType] at hcard
    have hc₁ : 62 ≤ (2:ℕ)^6 := by decide
    have hbit : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; have := Nat.two_pow_pos h; omega
    have htotal := Nat.mul_le_mul (hcard.trans (Nat.mul_le_mul_right _ hc₁))
      (Nat.mul_le_mul_right (2^(B*(w+1))) hbit)
    apply hcost.trans (htotal.trans ?_)
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change h ≤ w + A*L at hh
    change _ ≤ C*(w+L)
    dsimp [C]
    nlinarith only [hwidth, hh, Nat.mul_le_mul_left B hL, hL, hw,
      Nat.zero_le (D*w), Nat.zero_le (A*w), Nat.zero_le (49*L)]
  · rw [heq, bind₁_Zpoly]
    apply congrArg (Z m (width s h))
    funext θ x
    exact (hp ⟨θ,x⟩).symm

/-- A compression round for the universal map polynomial at every scale
contradicts the Tree-case border lower bound on bipartite independent sets.
The base case and pinning circuits are included in this specialization. -/
theorem grid_contradiction_of_rounds [Infinite F]
    (rounds : ∀ a : ℕ, 2 ≤ a → ∃ C : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(C*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w'))
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in Filter.atTop, m n + k n = n)
    {δ : ℝ} (hδ : 0 < δ)
    (lower : ∀ᶠ n : ℕ in Filter.atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^δ))
      (IndependentSetGrid.polynomial (R := F) (E n))) : False := by
  apply independentSetGrid_contradiction m k E order _ hδ lower
  intro a ha
  obtain ⟨C,hr⟩ := rounds a ha
  let D := max C (max GridPin.pinConstant (Fintype.card (PortGraph.MapClass 1)+4))
  have hCD : C ≤ D := le_max_left ..
  have hpD : GridPin.pinConstant ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hbaseD : Fintype.card (PortGraph.MapClass 1)+4 ≤ D := (le_max_right ..).trans (le_max_right ..)
  let b := gridTableCompressionOfCircuits (Zpoly (F := F)) a D
    (fun w _ => (Zpoly_one_cost (F := F) w).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hbaseD)))
    (fun n w hn hw => by
      obtain ⟨w',hpos,hsize,p,hcost,hpoly⟩ := hr n w hn hw
      exact ⟨w', hpos, hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
        p, hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)), hpoly⟩)
  refine ⟨b, ?_⟩
  filter_upwards [order, IndependentSetGrid.eventually_positive_classes m k E order hδ lower] with n ho hmk
  let N := m n*k n + 2*n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨W,hW,hs,p,hcost,heq⟩ := GridPin.initialPin (K := F) hmk.1 hmk.2 (E n)
  rw [ho] at hs hcost heq
  have hl : (Nat.clog 2 (2*N) : ℝ) ≤ max 1 (2 / Real.log 2) * Real.log (2*N) :=
    (clog_two_mul_le hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg
      (by
        have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
        linarith)))
  have hbit : ((GridPin.pinConstant * Nat.clog 2 (2*N) : ℕ) : ℝ) ≤
      D*max 1 (2 / Real.log 2)*Real.log (2*N) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpD) hl (by positivity) (by positivity)
  obtain ⟨r,q,o,hq,hqcost⟩ := exists_program_of_cost (IndependentSetGrid.polynomial (R := F) (E n))
  refine ⟨W,hW,((Nat.cast_le (α := ℝ)).mpr hs).trans hbit,r,q,o,
    hq.trans (IndependentSetGrid.contraction_eq_polynomial (E n)).symm, ?_⟩
  rw [hqcost, heq]
  have h := (Nat.cast_le (α := ℝ)).mpr (polynomialProgramCost_bind_le p (Zpoly N W))
  rw [Nat.cast_add] at h
  apply h.trans (add_le_add_left ?_ _)
  have hp := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_pow, ← Real.rpow_natCast] at hp
  exact hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbit)

end
end UniformDecorations

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.UniformDecorations.GridAllFamilies
section
/-! # Planar compression and pinning for every bipartite graph family

A grid with two nonempty vertex classes uses the pinned map polynomial. When a
class is empty its exact product of linear forms satisfies the same gate budget.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace UniformDecorations

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial Filter
open scoped Classical

variable {F : Type*} [Field F]

private theorem grid_pin_cost {m k : ℕ} (E : Fin m → Fin k → Prop) (hsize : 0 < m+k) :
    let N := m*k + 2*(m+k)
    let bits := GridPin.pinConstant * Nat.clog 2 (2*N)
    ∃ W : ℕ, 0 < W ∧ W ≤ bits ∧
      polynomialProgramCost (IndependentSetGrid.polynomial (R := F) E) ≤
        2^bits + polynomialProgramCost (Zpoly (F := F) N W) := by
  let N := m*k + 2*(m+k)
  by_cases h : 0 < m ∧ 0 < k
  · obtain ⟨W,pos,width,p,cost,identity⟩ := GridPin.initialPin (K := F) h.1 h.2 E
    refine ⟨W,pos,width,?_⟩
    rw [identity]
    exact (polynomialProgramCost_bind_le p _).trans (Nat.add_le_add_right cost _)
  · have he (i : Fin m) (j : Fin k) : ¬ E i j :=
      (h ⟨Nat.zero_lt_of_lt i.isLt, Nat.zero_lt_of_lt j.isLt⟩).elim
    have hN : 0 < N := by dsimp [N]; omega
    have hlog : 0 < Nat.clog 2 (2*N) := Nat.clog_pos (by decide) (by omega)
    have hc : 0 < GridPin.pinConstant := by unfold GridPin.pinConstant; omega
    have hbits : Nat.clog 2 (2*N) ≤ GridPin.pinConstant * Nat.clog 2 (2*N) :=
      Nat.le_mul_of_pos_left _ hc
    refine ⟨1,by decide,hlog.trans_le hbits,?_⟩
    apply (IndependentSetGrid.programCost_edgeless (F := F) he).trans
    calc
      2*(m+k) ≤ 2*N := by dsimp [N]; omega
      _ ≤ 2^(Nat.clog 2 (2*N)) := Nat.le_pow_clog (by decide) _
      _ ≤ 2^(GridPin.pinConstant * Nat.clog 2 (2*N)) := Nat.pow_le_pow_right (by decide) hbits
      _ ≤ _ := Nat.le_add_right _ _

/-- A typed compression circuit at every scale supplies the compression and
pinning premise of `independentSetGrid_contradiction` for any graph family. -/
theorem grid_compress_of_rounds
    (rounds : ∀ a : ℕ, 2 ≤ a → ∃ C : ℕ, ∀ n w : ℕ, 1 < n → 0 < w →
      ∃ w' : ℕ, 0 < w' ∧ w' ≤ 10*w + C*Nat.clog 2 (2*n) ∧
      ∃ p : Family F (Address w) (Address w'), p.cost ≤ 2^(C*(w+Nat.clog 2 (2*n))) ∧
        Zpoly n w = bind₁ (familyPolynomial p) (Zpoly (max 1 (n/a)) w'))
    (m k : ℕ → ℕ) (E : ∀ n, Fin (m n) → Fin (k n) → Prop)
    (order : ∀ᶠ n : ℕ in atTop, m n + k n = n) :
    ∀ a : ℕ, 2 ≤ a → ∃ b : GridTableCompression a,
      ∀ᶠ n : ℕ in atTop, ∃ W : ℕ, 0 < W ∧
        (W:ℝ) ≤ b.widthConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ)) ∧
        ∃ (r : ℕ) (p : Program F ((Fin (m n) ⊕ Fin (k n)) × Bool) r) (o : Fin r),
          registerPolynomial p o = IndependentSetGrid.contraction (E n)
            (fun i s => X (Sum.inl i,s)) (fun _ _ => 1)
            (fun j s => X (Sum.inr j,s)) (fun _ _ => 1) ∧
          (p.cost : ℝ) ≤ (2:ℝ)^(b.pinConstant * Real.log (2 * ((m n * k n + 2*n : ℕ):ℝ))) +
            b.cost (m n * k n + 2*n) W := by
  intro a ha
  obtain ⟨C,hr⟩ := rounds a ha
  let D := max C (max GridPin.pinConstant (Fintype.card (PortGraph.MapClass 1)+4))
  have hCD : C ≤ D := le_max_left ..
  have hpD : GridPin.pinConstant ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hbaseD : Fintype.card (PortGraph.MapClass 1)+4 ≤ D := (le_max_right ..).trans (le_max_right ..)
  let b := gridTableCompressionOfCircuits (Zpoly (F := F)) a D
    (fun w _ => (Zpoly_one_cost (F := F) w).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hbaseD)))
    (fun n w hn hw => by
      obtain ⟨w',hpos,hsize,p,hcost,hpoly⟩ := hr n w hn hw
      exact ⟨w', hpos, hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCD) _),
        p, hcost.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hCD)), hpoly⟩)
  refine ⟨b, ?_⟩
  filter_upwards [order,eventually_gt_atTop 0] with n ho hn
  let N := m n*k n + 2*n
  have hN : 0 < N := by dsimp [N]; omega
  obtain ⟨W,hW,hs,hcost⟩ := grid_pin_cost (F := F) (E n) (by omega)
  rw [ho] at hs hcost
  have hl : (Nat.clog 2 (2*N) : ℝ) ≤ max 1 (2 / Real.log 2) * Real.log (2*N) :=
    (clog_two_mul_le hN).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.log_nonneg
      (by have : (1:ℝ) ≤ N := by exact_mod_cast hN
          linarith)))
  have hbit : ((GridPin.pinConstant * Nat.clog 2 (2*N) : ℕ) : ℝ) ≤
      D*max 1 (2 / Real.log 2)*Real.log (2*N) := by
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hpD) hl (by positivity) (by positivity)
  obtain ⟨r,q,o,hq,hqc⟩ := exists_program_of_cost (IndependentSetGrid.polynomial (R := F) (E n))
  refine ⟨W,hW,((Nat.cast_le (α := ℝ)).mpr hs).trans hbit,r,q,o,
    hq.trans (IndependentSetGrid.contraction_eq_polynomial (E n)).symm, ?_⟩
  rw [hqc]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcost
  rw [Nat.cast_add, Nat.cast_pow, ← Real.rpow_natCast] at hc
  exact hc.trans (add_le_add_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hbit) _)

end UniformDecorations

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoices
section
/-! # Canonical old records and choices of replacement terms

The full passing label at each vertex is unique. Its reported patch identifier
indexes the occurrences, and its preorder name orders the slots of each old
record. Transport of a choice preserves both the record and the list position.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices

open MapLabels

/-- The uniform tests on old maps at one cutoff and vertex cap. -/
structure System (N K : ℕ) (ε : ℝ) : Prop where
  encoding : Nonempty (Label N K ↪ (Fin ((80*5^(2*K+2))*Nat.clog 2 (2*N)) → Bool))
  member : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Fintype.card V ≤ N ∧ M.Spherical
  unique : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E), Fintype.card V ≤ N → M.Spherical → ∃! z, (tests N K ε).Pass M z
  partition_checks : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (M : RootedMap V E) (z : V → Label N K), (tests N K ε).Pass M z →
      Function.Injective (fun v => vertexName (z v)) ∧
      (∀ v, PlanarPatch.Connected M.graph.tail M.graph.head (RootedMap.patchFiber (fun x => patchName (z x)) v) ∧
        (RootedMap.patchFiber (fun x => patchName (z x)) v).card ≤ K) ∧
      ((Finset.univ.filter (fun e : E => patchName (z (M.graph.tail e)) ≠
        patchName (z (M.graph.head e)))).card : ℝ) ≤ ε * Fintype.card V

/-- The cutoff is common to every vertex cap and every summand. -/
theorem exists_systems (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ N, 1 ≤ N → System N K ε := by
  obtain ⟨K,hK⟩ := map_labels.{0,0} ε hε
  refine ⟨K, fun N hN => ?_⟩
  obtain ⟨enc,check⟩ := hK N hN
  exact ⟨enc, fun M z hz => (check _ _ M).1.mp ⟨z,hz⟩,
    fun M => (check _ _ M).2.1, fun M => (check _ _ M).2.2⟩

/-- A record indexing the replacement catalogue has passed every internal test. -/
abbrev Checked (N K : ℕ) (ε : ℝ) :=
  {R : PatchRecord K (Label N K) //
    R.Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge}

namespace System

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

private theorem cap : Fintype.card (Fin M.vertexCount.val) ≤ N := by
  simpa using Nat.le_of_lt_succ M.vertexCount.isLt

/-- Canonical full labelling of a member of the old map family. -/
def label : Fin M.vertexCount.val → Label N K := (C.unique M.map (cap M) M.spherical).choose

theorem pass : (tests N K ε).Pass M.map (C.label M) :=
  (C.unique M.map (cap M) M.spherical).choose_spec.1

theorem eq_label {z} (hz : (tests N K ε).Pass M.map z) : z = C.label M :=
  (C.unique M.map (cap M) M.spherical).choose_spec.2 z hz

def name : Fin M.vertexCount.val ↪ ℕ :=
  ⟨fun v => vertexName (C.label M v), (C.partition_checks M.map _ (C.pass M)).1⟩

/-- Only patch identifiers actually reported by the old vertices occur. -/
abbrev Occ := ↥(Finset.univ.image (fun v => patchName (C.label M v)))

def part (v : Fin M.vertexCount.val) : C.Occ M :=
  ⟨patchName (C.label M v), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def block (j : C.Occ M) : Finset (Fin M.vertexCount.val) :=
  Finset.univ.filter (fun v => patchName (C.label M v) = j.val)

theorem mem_block (j : C.Occ M) (v) : v ∈ C.block M j ↔ C.part M v = j := by
  simp [block, part, Subtype.ext_iff]

theorem part_surjective : Function.Surjective (C.part M) := by
  intro j
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
  exact ⟨v,Subtype.ext hv⟩

theorem nonempty (j : C.Occ M) : (C.block M j).Nonempty := by
  obtain ⟨v,hv⟩ := C.part_surjective M j
  exact ⟨v,(C.mem_block M j v).mpr hv⟩

theorem block_part (v) : C.block M (C.part M v) =
    RootedMap.patchFiber (fun x => patchName (C.label M x)) v := rfl

theorem connected (j : C.Occ M) :
    PlanarPatch.Connected M.map.graph.tail M.map.graph.head (C.block M j) := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).1

theorem bounded (j : C.Occ M) : (C.block M j).card ≤ K := by
  obtain ⟨v,rfl⟩ := C.part_surjective M j
  exact ((C.partition_checks M.map _ (C.pass M)).2.1 v).2

/-- Each crossing edge is counted once, regardless of the multiplicity of
edges between its two patches. -/
theorem cut_budget :
    (Fintype.card (M.map.graph.CrossEdge (C.part M)) : ℝ) ≤ ε * Fintype.card (Fin M.vertexCount.val) := by
  have h := (C.partition_checks M.map _ (C.pass M)).2.2
  simpa [CrossEdge, Fintype.card_subtype, part, Subtype.ext_iff] using h

/-- The old record with certified labels on its sorted original vertex slots. -/
def record (j : C.Occ M) : PatchRecord K (Label N K) :=
  PatchRecord.extract M.map (C.label M) (C.block M j) (C.name M) (C.nonempty M j) (C.bounded M j)

theorem record_valid (j : C.Occ M) :
    (C.record M j).Valid vertexName patchName (tests N K ε).vertex (tests N K ε).edge := by
  apply PatchRecord.extract_valid M.map (C.label M) _ (C.pass M) _ (C.connected M j)
    _ _ _ _ (fun _ => rfl)
  intro v hv w hw
  exact ((Finset.mem_filter.mp hv).2).trans (Finset.mem_filter.mp hw).2.symm

def checked (j : C.Occ M) : Checked N K ε := ⟨C.record M j,C.record_valid M j⟩

/-- The patch name stored at any slot is the occurrence identifier. -/
theorem record_patch (j : C.Occ M) (i : (C.record M j).shape.Vertex) :
    patchName ((C.record M j).label i) = j.val :=
  (Finset.mem_filter.mp (PatchRecord.slotOrder (C.block M j) (C.name M) i).property).2

/-- A passing labelling on any presentation of this map is its canonical
labelling read through the isomorphism. -/
theorem label_iso_of_pass {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {H : RootedMap V E} (f : H.Iso M.map) (z : V → Label N K) (hz : (tests N K ε).Pass H z)
    (v : V) : z v = C.label M (f.vertex v) := by
  let z' := z ∘ f.vertex.symm
  have pull (v) : z v = z' (f.vertex v) := by simp [z']
  have pass' := ((tests N K ε).pass_iso f z z' pull).mp hz
  exact (pull v).trans (congrFun (C.eq_label M pass') (f.vertex v))

variable {M} {H : MapRep N}

theorem label_iso (f : M.map.Iso H.map) (v) : C.label M v = C.label H (f.vertex v) :=
  C.label_iso_of_pass H f _ (C.pass M) v

/-- A relabelling preserves the actual natural-number patch identifiers. -/
def occEquiv (f : M.map.Iso H.map) : C.Occ M ≃ C.Occ H where
  toFun j := ⟨j.val, by
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex v, Finset.mem_univ _, (congrArg patchName (C.label_iso f v).symm).trans hv⟩⟩
  invFun j := ⟨j.val, by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp j.property
    exact Finset.mem_image.mpr ⟨f.vertex.symm w, Finset.mem_univ _, (congrArg patchName (C.label_iso f.symm w).symm).trans hw⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem part_iso (f : M.map.Iso H.map) (v) :
    C.occEquiv f (C.part M v) = C.part H (f.vertex v) :=
  Subtype.ext (congrArg patchName (C.label_iso f v))

theorem block_iso (f : M.map.Iso H.map) (j : C.Occ M) (v) :
    v ∈ C.block M j ↔ f.vertex v ∈ C.block H (C.occEquiv f j) := by
  rw [C.mem_block, C.mem_block, ← C.part_iso f v]
  exact (C.occEquiv f).injective.eq_iff.symm

theorem record_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.record M j = C.record H (C.occEquiv f j) :=
  PatchRecord.extract_iso f (C.block_iso f j) (C.name M) (C.name H)
    (fun v => congrArg vertexName (C.label_iso f v)) _ _ (C.label_iso f) _ _ _ _

theorem checked_iso (f : M.map.Iso H.map) (j : C.Occ M) :
    C.checked M j = C.checked H (C.occEquiv f j) := Subtype.ext (C.record_iso f j)

end System
end PortGraph.ReplacementChoices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoiceFamily
section
/-! # Term choices on isomorphism classes of certified maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace PortGraph.ReplacementChoices.System

universe u

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (Term : Checked N K ε → Type u)
  {A B : MapRep N}

private def moveChoices (f : A.map.Iso B.map)
    (a : ∀ j, Term (C.checked A j)) (j : C.Occ B) : Term (C.checked B j) :=
  cast (congrArg Term (C.checked_iso f ((C.occEquiv f).symm j)))
    (a ((C.occEquiv f).symm j))

/-- Each occurrence chooses one term from the catalogue for its checked record. -/
def family : DecoratedMaps.Family N where
  Label M := ∀ j, Term (C.checked M j)
  move f :=
    { toFun := C.moveChoices Term f
      invFun := C.moveChoices Term f.symm
      left_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl
      right_inv a := by funext j; simp only [moveChoices, cast_cast]; rfl }
  move_refl A a := by funext j; rfl
  move_trans f g a := by
    funext j
    change C.moveChoices Term (f.trans g) a j = C.moveChoices Term g (C.moveChoices Term f a) j
    simp only [moveChoices, cast_cast]
    rfl

instance (M : MapRep N) [∀ R, Fintype (Term R)] : Fintype ((C.family Term).Label M) :=
  inferInstanceAs (Fintype (∀ j, Term (C.checked M j)))

/-- The transported choice is the same term at the corresponding occurrence. -/
theorem family_move_apply (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    HEq ((C.family Term).move f a (C.occEquiv f j)) (a j) :=
  cast_heq _ _

/-- The checked record and its chosen term are preserved as a dependent pair. -/
theorem family_move_sigma (f : A.map.Iso B.map) (a : (C.family Term).Label A) (j : C.Occ A) :
    (⟨C.checked B (C.occEquiv f j), (C.family Term).move f a (C.occEquiv f j)⟩ : Σ R, Term R) =
      ⟨C.checked A j, a j⟩ :=
  Sigma.ext (C.checked_iso f j).symm (C.family_move_apply Term f a j)

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.ReplacementChoicePartition
section
/-! # Pairing the canonical record occurrences of an old map -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PortGraph.ReplacementChoices.System

open scoped BigOperators Classical
open UniformDecorations PatchRecord

variable {N K : ℕ} {ε : ℝ} (C : System N K ε) (M : MapRep N)

/-- The partition used by the old certificate, with the occurrences indexed
by their reported integer identifiers. -/
def partition : Partition (Fin M.vertexCount.val) (C.Occ M) K :=
  ⟨C.part M, C.block M, C.mem_block M, C.nonempty M, C.bounded M⟩

/-- Pair the checked records along the original cut edges of the old map. -/
abbrev pairing : StubPairing (fun j => (C.record M j).shape.Stub) :=
  (C.partition M).pairing M.map (C.label M) (C.name M)

variable {w : ℕ} {B : Type} [CommSemiring B]
    (Term : Checked N K ε → Type) (val : (R : Checked N K ε) → Term R → (R.val.shape.Stub → Bits w) → B)

/-- The selected open tensors, still contracted over the old-width exterior
variables. Different list indices contribute separately. -/
def choiceValue (choice : (C.family Term).Label M) : B :=
  ∑ x : (C.pairing M).Wire → Bits w, ∏ j,
    val (C.checked M j) (choice j) (fun s => x (((C.pairing M).ends.symm ⟨j,s⟩).1))

end PortGraph.ReplacementChoices.System

end

end SpectralBooks
end LinearAlgebra
end OAI
end
