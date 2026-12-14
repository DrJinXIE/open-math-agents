-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Restriction
import OAI.LinearAlgebra.MatrixMultiplication.Tensor.ComplexTensor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import OAI.LinearAlgebra.SpectralBooks.Crossing
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import OAI.LinearAlgebra.SpectralBooks.DimensionLaw
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw
import Mathlib.LinearAlgebra.Matrix.Rank

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ScalarRestriction
section
/-! # Absorbing a scalar in one tensor leg -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A : I → Type*} [∀ i, Fintype (A i)]

/-- Scaling the identity matrix at one site realizes a scalar multiple as a
restriction. The scalar may be zero. -/
theorem scalar_mul_restricts (c : K) (T : (∀ i, A i) → K) :
    Crossing.IsRestriction (c • T) T := by
  classical
  let i₀ := Classical.arbitrary I
  refine ⟨fun i y x ↦ if x = y then (if i = i₀ then c else 1) else 0, fun x ↦ ?_⟩
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff, mul_ite, mul_comm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankSpan
section
/-! # Rank of tensors in a finitely generated span -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

/-- A linear combination of a finite family of tensors of rank at most
`s` has rank at most `s` times the size of the family. -/
theorem rankAtMost_of_mem_span {F X Y Z I : Type*} [CommSemiring F] [Fintype I]
    (W : I → Tensor F X Y Z) {s : ℕ} (hW : ∀ i, (W i).RankAtMost s)
    {T : Tensor F X Y Z} (hT : T ∈ Submodule.span F (Set.range W)) :
    T.RankAtMost (Fintype.card I * s) := by
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hT
  choose a b c h using fun i => (hW i).scale (d i)
  let A (p : I × Fin s) := a p.1 p.2
  let B (p : I × Fin s) := b p.1 p.2
  let C (p : I × Fin s) := c p.1 p.2
  have heq : ∑ i, d i • W i = fun x y z =>
      ∑ p, Tensor.rankOne (A p) (B p) (C p) x y z := by
    funext x y z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => congrFun (congrFun (congrFun (h i) x) y) z)
  rw [heq]
  simpa using Tensor.rankAtMost_sum_rankOne A B C

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationStretch
section
/-!
# The independent diagonals in the permutation stretch

Write the sites as a common site `u` and two families `B`, `C`. The other sites
carry one-dimensional spaces. We keep the coordinates at *each* site of each
family. A tagged permutation acts on the power factors at all sites of `C`.
A local map at `u` reads the tag chosen for a pair of words and completes the
permutation of the private `C` tensor. This yields equation `doubling-independent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

variable {K B C : Type*} [CommSemiring K]

/-- An ordinary restriction, with a separate matrix at every site of `B` and `C`. -/
def SiteRestriction [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (target : Tensor K U' (∀ b, X' b) (∀ c, Y' c))
    (source : Tensor K U (∀ b, X b) (∀ c, Y c)) : Prop :=
  ∃ (A : U' → U → K) (L : ∀ b, X' b → X b → K) (R : ∀ c, Y' c → Y c → K),
    target = Tensor.restrict A (fun x' x => ∏ b, L b (x' b) (x b))
      (fun y' y => ∏ c, R c (y' c) (y c)) source

/-- Choosing one input coordinate for each output coordinate, independently at each
site, gives an ordinary tensor restriction over any commutative semiring. -/
theorem siteRestriction_pullback [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (a : U' → U) (l : ∀ b, X' b → X b) (r : ∀ c, Y' c → Y c)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction (Tensor.pullback a (fun x b => l b (x b)) (fun y c => r c (y c)) T) T := by
  classical
  refine ⟨fun u' u => if u = a u' then 1 else 0,
    fun b x' x => if x = l b x' then 1 else 0,
    fun c y' y => if y = r c y' then 1 else 0, ?_⟩
  rw [Tensor.pullback_eq_restrict]
  simp_rw [Fintype.prod_boole, ← funext_iff]

namespace PermutationStretch

variable {M R W Tag UB UC : Type*} {X : B → Type*} {Y : C → Type*}

/-- A power of a private tensor, keeping its power coordinates at the original sites. -/
def privatePower [Fintype M] (P : UB → (∀ b, X b) → K)
    (u : M → UB) (x : ∀ b, M → X b) : K := ∏ t, P (u t) (fun b => x b t)

/-- Simultaneous permutation at every occupied site fixes a tensor power. -/
theorem privatePower_perm [Fintype M] (P : UB → (∀ b, X b) → K)
    (π : Equiv.Perm M) (u : M → UB) (x : ∀ b, M → X b) :
    privatePower P (u ∘ π) (fun b => x b ∘ π) = privatePower P u x :=
  Equiv.prod_comp π (fun t => P (u t) (fun b => x b t))

/-- A common diagonal on the center and every site of one side of the book. -/
noncomputable def diagonalCoeff (w : W) (x : B → W) : K := by
  classical
  exact if ∀ b, x b = w then 1 else 0

/-- The coefficient of `X^⊗m`, with word coordinates grouped separately from the
coordinates of the two private powers. -/
def sharedPower [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K ((M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
    privatePower P u.2.1 (fun b => (x b).2) * privatePower Q u.2.2 (fun c => (y c).2)

private theorem diagonalCoeff_power [Fintype M] (w : M → R) (x : B → M → R) :
    (∏ t, diagonalCoeff (K := K) (w t) (fun b => x b t)) = diagonalCoeff w x := by
  classical
  have h : (∀ t b, x b t = w t) ↔ ∀ b, x b = w :=
    ⟨fun h b => funext (fun t => h t b), fun h t b => congrFun (h b) t⟩
  simp only [diagonalCoeff, Fintype.prod_boole, h]

/-- The shared power is exactly the sitewise product of `m` copies of a single
common diagonal times the two original private tensors. -/
theorem sharedPower_eq_prod [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K)
    (w : M → R) (u : M → UB) (v : M → UC)
    (x : ∀ b, (M → R) × (M → X b)) (y : ∀ c, (M → R) × (M → Y c)) :
    sharedPower P Q (w, u, v) x y =
      ∏ t, diagonalCoeff (w t) (fun b => (x b).1 t) * diagonalCoeff (w t) (fun c => (y c).1 t) *
        P (u t) (fun b => (x b).2 t) * Q (v t) (fun c => (y c).2 t) := by
  simp only [sharedPower, privatePower, Finset.prod_mul_distrib, diagonalCoeff_power]

/-- Tag each permutation at the center and permute its power coordinates at each
site of `C`. Evaluating a coefficient with a fixed tag selects exactly its summand. -/
def tagged [Fintype M] (π : Tag → Equiv.Perm M)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (Tag × (M → R) × (M → UB) × (M → UC))
      (∀ b, (M → R) × (M → X b)) (∀ c, (M → R) × (M → Y c)) :=
  fun u x y => sharedPower P Q u.2 x
    (fun c => ((y c).1 ∘ π u.1, (y c).2 ∘ π u.1))

/-- The two private powers times two independent `W`-diagonals, one on each side. -/
def independent [Fintype M] (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (W × W × (M → UB) × (M → UC))
      (∀ b, W × (M → X b)) (∀ c, W × (M → Y c)) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.2.1 (fun c => (y c).1) *
    privatePower P u.2.2.1 (fun b => (x b).2) * privatePower Q u.2.2.2 (fun c => (y c).2)

/-- Equation `doubling-independent`. The covering property asks for one permutation
per ordered pair of words. An embedding allows the balanced words `W` to be a
proper subset of the full set `M → R` of diagonal labels. -/
theorem independent_restriction [Fintype B] [Fintype C] [Fintype M] [DecidableEq M] [Fintype R]
    [Fintype Tag] [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (word : W ↪ (M → R)) (π : Tag → Equiv.Perm M)
    (cover : ∀ i j, ∃ k, word j ∘ π k = word i)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    SiteRestriction (independent (M := M) (W := W) P Q) (tagged (R := R) π P Q) := by
  classical
  choose k hk using cover
  let center : W × W × (M → UB) × (M → UC) → Tag × (M → R) × (M → UB) × (M → UC) :=
    fun ⟨i, j, u, v⟩ => (k i j, word i, u, v ∘ π (k i j))
  let left : ∀ b, W × (M → X b) → (M → R) × (M → X b) := fun _ x => (word x.1, x.2)
  let right : ∀ c, W × (M → Y c) → (M → R) × (M → Y c) := fun _ y => (word y.1, y.2)
  have e : independent (M := M) (W := W) P Q = Tensor.pullback center
      (fun x b => left b (x b)) (fun y c => right c (y c)) (tagged π P Q) := by
    funext ⟨i, j, u, v⟩ x y
    have hpair (z : W) : word z ∘ π (k i j) = word i ↔ z = j := by
      rw [← hk i j]
      constructor
      · exact fun h => word.injective (funext (fun t => by simpa using congrFun h ((π (k i j)).symm t)))
      · rintro rfl; rfl
    simp only [independent, Tensor.pullback, center, left, right, tagged, sharedPower,
      diagonalCoeff, Function.Embedding.apply_eq_iff_eq, hpair, privatePower_perm]
    split_ifs <;> rfl
  rw [e]
  exact siteRestriction_pullback center left right _

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationControl
section
/-! # The two upper restrictions for permutation stretch

Tensor coordinates are ordered as the common site, the sites of `B`, and the sites
of `C`. A tag selects a permutation of the tensor factors. For the first restriction
each site of `C` reads its own copy of the tag. For the collapsed placements the maps
act on one grouped site. Distinct tags with the same reordered sequence come from a
single copy of that product tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PermutationControl

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

noncomputable section

variable {K U B C Tag : Type*} [CommSemiring K]

/-- Coefficients of the tagged sum `𝓟(T)`, with the tag in the first slot. -/
def tagged (readC : Tag → C → C) (T : Tensor K U B C) :
    Tensor K (Tag × U) B C :=
  fun x b c => T x.2 b (readC x.1 c)

theorem tagged_sum {J : Type*} [Fintype J] (readC : Tag → C → C)
    (T : J → Tensor K U B C) :
    tagged readC (fun x b c => ∑ j, T j x b c) =
      fun x b c => ∑ j, tagged readC (T j) x b c := rfl

section LocalControl

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Tag] [Fintype U] [Fintype B]

/-- Product with a common diagonal label at `u` and at every site of `C`. -/
def diagonalControl (T : Tensor K U B (∀ i, V i)) :
    Tensor K (Tag × U) B (∀ i, Tag × V i) := by
  classical
  exact fun x b c =>
    if ∀ i, (c i).1 = x.1 then T x.2 b (fun i => (c i).2) else 0

/-- Each matrix in the product over `i` acts at one original site of `C`.
Only that site's own diagonal label is read, and the matrix at `u` keeps its tag. -/
private theorem tagged_eq_restrict_diagonal (T : Tensor K U B (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    ∃ (A : (Tag × U) → (Tag × U) → K) (M : B → B → K)
      (P : ∀ i, V i → (Tag × V i) → K),
    tagged (fun t c i => read t i (c i)) T =
      Tensor.restrict A M (fun c d => ∏ i, P i (c i) (d i)) (diagonalControl T) ∧
      ∀ b d, M b d = (by classical exact if d = b then 1 else 0) := by
  classical
  refine ⟨fun x d => if d = x then 1 else 0, fun b d => if d = b then 1 else 0,
    fun i c d => if d.2 = read d.1 i c then 1 else 0, ?_, fun _ _ => rfl⟩
  funext x b c
  symm
  unfold Tensor.restrict
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (fun i => (x.1, read x.1 i (c i)))]
      · simp [diagonalControl, tagged]
      · intro d _ hd
        by_cases h : ∀ i, (d i).1 = x.1
        · have hn : ¬ ∀ i, (d i).2 = read (d i).1 i (c i) := by
            intro he
            exact hd (funext fun i => Prod.ext (h i) ((he i).trans (by rw [h i])))
          simp [Fintype.prod_boole, hn]
        · simp [diagonalControl, h]
      · simp
    · intro d _ hd
      simp [hd]
    · simp
  · intro d _ hd
    simp [hd]
  · simp

/-- The first upper restriction in the permutation stretch: the matrices are local
even before collapsing either side of the book. -/
theorem tagged_siteRestriction_diagonal {H : Type*} [Fintype H] {X : H → Type*}
    [∀ h, Fintype (X h)] (T : Tensor K U (∀ h, X h) (∀ i, V i))
    (read : Tag → ∀ i, V i → V i) :
    SiteRestriction (tagged (fun t c i => read t i (c i)) T) (diagonalControl (Tag := Tag) T) := by
  classical
  obtain ⟨A, M, P, eq, hM⟩ := tagged_eq_restrict_diagonal T read
  refine ⟨A, fun _ b d => if d = b then 1 else 0, P, ?_⟩
  convert eq using 2
  funext b d
  simp only [Fintype.prod_boole, ← funext_iff, hM]
  split_ifs <;> rfl

end LocalControl

/-- The tagged tensor used for the independent-diagonal lower restriction and the
tagged operator used for the upper restrictions agree coefficient by coefficient. -/
theorem tagged_sharedPower {H I J R UB UC : Type*} [Fintype J]
    {X : H → Type*} {Y : I → Type*} (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K) :
    PermutationStretch.tagged (R := R) perm P Q =
    tagged (fun t y i => ((y i).1 ∘ perm t, (y i).2 ∘ perm t))
      (PermutationStretch.sharedPower P Q) := rfl

/-- When `u,C` are grouped, the entire tagged sum is one linear map on that site. -/
def groupedCMap (readC : Tag → C → C) :
    ((U × C) → K) →ₗ[K] (((Tag × U) × C) → K) where
  toFun v := fun x => v (x.1.2, readC x.1.1 x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tagged_groupedC (readC : Tag → C → C) (T : Tensor K U B C) (b : B) :
    (fun x : (Tag × U) × C => tagged readC T x.1 b x.2) =
      groupedCMap readC (fun x => T x.1 b x.2) := rfl

section Product

variable {J L H I : Type*} [Fintype J] {X : H → Type*} {Y : I → Type*}

/-- An elementary product summand, with its power coordinates kept at each site. -/
def wordProduct (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) :
    Tensor K (J → U) (∀ h, J → X h) (∀ i, J → Y i) :=
  fun u b c => ∏ j, T (s j) (u j) (fun h => b h j) (fun i => c i j)

/-- A product word in nonzero summands is nonzero. The nonzero coordinate of each
factor may be chosen independently. -/
theorem wordProduct_ne_zero [Nontrivial K] [NoZeroDivisors K]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (hT : ∀ l, T l ≠ 0) (s : J → L) :
    wordProduct T s ≠ 0 := by
  classical
  have witness (j : J) : ∃ u b c, T (s j) u b c ≠ 0 := by
    by_contra! hn
    exact hT (s j) (funext fun u => funext fun b => funext fun c => hn u b c)
  choose u b c hn using witness
  intro hz
  have hzero := congrFun (congrFun (congrFun hz u) (fun h j => b j h)) (fun i j => c j i)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)) hzero

omit [Fintype J] in
/-- The tag remembers each permutation block, so a tagged nonzero product remains
nonzero even in positive characteristic. -/
theorem tagged_permutations_ne_zero [Nonempty Tag]
    (perm : Tag → Equiv.Perm J) (T : Tensor K U B (∀ i, J → Y i)) (hT : T ≠ 0) :
    tagged (fun t d i => d i ∘ perm t) T ≠ 0 := by
  classical
  obtain ⟨t⟩ := ‹Nonempty Tag›
  intro hzero
  apply hT
  funext u b c
  have h := congrFun (congrFun (congrFun hzero (t, u)) b) (fun i => c i ∘ (perm t).symm)
  simpa [tagged, Function.comp_assoc] using h

/-- The expansion of a tensor power into its product summands, in the original
coordinate spaces. -/
theorem power_sum_eq_sum_wordProduct [Fintype L] [DecidableEq J]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i))
    (u : J → U) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    (∏ j, ∑ l, T l (u j) (fun h => b h j) (fun i => c i j)) =
      ∑ s : J → L, wordProduct T s u b c := Fintype.prod_sum _

/-- Expanding an ordinary-sum representation of the shared target gives its tagged
power as the sum of the tagged products bounded by the two upper restrictions.
Pairs of power coordinates and powers of pairs are identified by evaluation. -/
theorem tagged_sharedPower_eq_sum_wordProduct [Fintype L] [DecidableEq J]
    {R UB UC : Type*} (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      PermutationStretch.diagonalCoeff w (fun h => (b h).1) *
        PermutationStretch.diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c)
    (a : Tag × (J → R) × (J → UB) × (J → UC))
    (b : ∀ h, (J → R) × (J → X h)) (c : ∀ i, (J → R) × (J → Y i)) :
    PermutationStretch.tagged perm P Q a b c =
      ∑ s : J → L, tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
        (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
        (fun h j => ((b h).1 j, (b h).2 j)) (fun i j => ((c i).1 j, (c i).2 j)) := by
  rcases a with ⟨tag, w, u, v⟩
  simp only [PermutationStretch.tagged, PermutationStretch.sharedPower_eq_prod, tagged,
    wordProduct, Function.comp_apply]
  let f (j : J) (l : L) := T l (w j, u j, v j) (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))
  refine Eq.trans ?_ (Fintype.prod_sum f)
  apply Finset.prod_congr rfl
  intro j _
  exact hsum _ _ _ (fun h => ((b h).1 j, (b h).2 j))
    (fun i => ((c i).1 (perm tag j), (c i).2 (perm tag j)))

/-- Moving a permutation from `C` to the other two blocks reorders the sequence. -/
theorem wordProduct_permuteC (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L)
    (π : Equiv.Perm J) (u : J → U) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    wordProduct T s u b (fun i => c i ∘ π) =
      wordProduct T (s ∘ π.symm) (u ∘ π.symm) (fun h => b h ∘ π.symm) c := by
  simpa [wordProduct, Function.comp_def] using
    Equiv.prod_comp π (fun j => T (s (π.symm j)) (u (π.symm j))
      (fun h => b h (π.symm j)) (fun i => c i j))

/-- Simultaneously reordering the factors of a product acts by coordinate
permutations separately at every site, so cannot increase its price. -/
theorem wordProduct_reorder_restriction [DecidableEq J] [Fintype H] [Fintype I] [Fintype U]
    [∀ h, Fintype (X h)] [∀ i, Fintype (Y i)]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (π : Equiv.Perm J) :
    SiteRestriction (wordProduct T (s ∘ π.symm)) (wordProduct T s) := by
  classical
  let a (u : J → U) := u ∘ π
  let l (h : H) (b : J → X h) := b ∘ π
  let r (i : I) (c : J → Y i) := c ∘ π
  have heq : wordProduct T (s ∘ π.symm) =
      Tensor.pullback a (fun b h => l h (b h)) (fun c i => r i (c i)) (wordProduct T s) := by
    funext u b c
    symm
    simpa only [Tensor.pullback, a, l, r, wordProduct, Function.comp_apply,
      Equiv.symm_apply_apply] using
      Equiv.prod_comp π (fun j => T (s (π.symm j)) (u j) (fun h => b h j) (fun i => c i j))
  rw [heq]
  exact siteRestriction_pullback a l r _

/-- The single map on the grouped site `u,B` supplying all tags in the fiber of
one reordered sequence. A coefficient at an output tag is read from precisely one
basis coordinate and is zero if the tag belongs to another fiber. -/
def groupedBMap (perm : Tag → Equiv.Perm J) (s q : J → L) :
    (((J → U) × (∀ h, J → X h)) → K) →ₗ[K] (((Tag × (J → U)) × (∀ h, J → X h)) → K) := by
  classical
  exact
    { toFun := fun v x =>
        if s ∘ (perm x.1.1).symm = q then
          v (x.1.2 ∘ (perm x.1.1).symm, fun h => x.2 h ∘ (perm x.1.1).symm)
        else 0
      map_add' := by
        intro f g
        funext x
        split <;> simp_all
      map_smul' := by
        intro a f
        funext x
        split <;> simp_all }

/-- The tagged product is an ordinary sum of grouped-site restrictions, one for each
sequence `q`. The number of possible summands is `|L| ^ |J|`. -/
theorem tagged_wordProduct_eq_groupedB_sum [Fintype L] [DecidableEq J]
    (T : L → Tensor K U (∀ h, X h) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J)
    (x : Tag × (J → U)) (b : ∀ h, J → X h) (c : ∀ i, J → Y i) :
    tagged (fun t d i => d i ∘ perm t) (wordProduct T s) x b c =
      ∑ q : J → L, groupedBMap perm s q
        (fun v => wordProduct T q v.1 v.2 c) (x, b) := by
  classical
  simp [tagged, groupedBMap, wordProduct_permuteC T s (perm x.1) x.2 b c]

end Product
end
end PermutationControl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteRestrictionBridge
section
/-!
# Restriction at the common site and the two private site families

A tensor with a distinguished site and two private site families is a tensor on
their disjoint union. This identifies the two matrix descriptions of tensor restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

universe u v

/-- The common site, followed by the two families of private sites. -/
abbrev BookSite (B C : Type*) := Unit ⊕ (B ⊕ C)

/-- The basis at each site, with no grouping of private sites. -/
def bookLeg {B C : Type*} (U : Type u) (X : B → Type u) (Y : C → Type u) :
    BookSite B C → Type u
  | .inl _ => U
  | .inr (.inl b) => X b
  | .inr (.inr c) => Y c

instance {B C : Type*} {U : Type u} {X : B → Type u} {Y : C → Type u}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] :
    ∀ i, Fintype (bookLeg U X Y i)
  | .inl _ => inferInstanceAs (Fintype U)
  | .inr (.inl b) => inferInstanceAs (Fintype (X b))
  | .inr (.inr c) => inferInstanceAs (Fintype (Y c))

variable {K B C : Type*}
variable {U : Type u} {X : B → Type u} {Y : C → Type u}
variable {U' : Type v} {X' : B → Type v} {Y' : C → Type v}

/-- Writing a site assignment as its common coordinate and its two families of
private coordinates. -/
def bookCoordinates : (∀ i, bookLeg U X Y i) ≃ U × (∀ b, X b) × (∀ c, Y c) where
  toFun x := (x (.inl ()), fun b => x (.inr (.inl b)), fun c => x (.inr (.inr c)))
  invFun x
    | .inl _ => x.1
    | .inr (.inl b) => x.2.1 b
    | .inr (.inr c) => x.2.2 c
  left_inv := by intro x; funext i; rcases i with _ | b | c <;> rfl
  right_inv := by rintro ⟨u, x, y⟩; rfl

/-- Interpret grouped coefficient arguments as a tensor on the full site set. -/
def bookTensor (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U X Y i) : K :=
  T (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2

variable [CommSemiring K] [Fintype B] [Fintype C]
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

local instance (priority := 4000) {A : Type*} : DecidableEq A := Classical.decEq A

private theorem bookRestriction_sum (M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (x : ∀ i, bookLeg U' X' Y' i) :
    (∑ a, bookTensor T a * ∏ i, M i (x i) (a i)) = Tensor.restrict (M (.inl ()))
      (fun y' y => ∏ b, M (.inr (.inl b)) (y' b) (y b))
      (fun z' z => ∏ c, M (.inr (.inr c)) (z' c) (z c)) T
      (bookCoordinates x).1 (bookCoordinates x).2.1 (bookCoordinates x).2.2 := by
  let e := bookCoordinates (U := U) (X := X) (Y := Y)
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.prod_sum_type, Fintype.prod_unique,
    Tensor.restrict, bookTensor, e, bookCoordinates, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

/-- Separate site matrices are equivalent to the restriction preorder on arbitrary
site-indexed tensors, in either direction. -/
theorem siteRestriction_iff_isRestriction
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    SiteRestriction T S ↔ Crossing.IsRestriction (bookTensor T) (bookTensor S) := by
  constructor
  · rintro ⟨A, L, R, rfl⟩
    let M : ∀ i, bookLeg U' X' Y' i → bookLeg U X Y i → K
      | .inl _ => A
      | .inr (.inl b) => L b
      | .inr (.inr c) => R c
    exact ⟨M, fun x => (bookRestriction_sum M S x).symm⟩
  · rintro ⟨M, hM⟩
    refine ⟨M (.inl ()), fun b => M (.inr (.inl b)), fun c => M (.inr (.inr c)), ?_⟩
    funext u x y
    let a := bookCoordinates.symm (u, x, y)
    exact (hM a).trans (bookRestriction_sum M S a)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchPrice
section
/-! # Log prices on tensor coefficients at the sites of the stretch

An evaluation on restriction classes can be read on any finite set of local
coordinates. We record the monotonicity and finite ordinary-sum laws of this
coordinate evaluation for use in selecting one common summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

/-- The coordinate evaluation of a price on the sites `u`, `B`, `C`. The
ordinary-sum coefficient is the log price of a binary diagonal on these sites.
At the zero tensor the conventional extension of a nonnegative log price is zero. -/
structure SitePriceEval (K : Type*) [CommSemiring K] (B C : Type) [Fintype B] [Fintype C] where
  value : {U : Type} → {X : B → Type} → {Y : C → Type} → [Fintype U] →
    [∀ b, Fintype (X b)] → [∀ c, Fintype (Y c)] → Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ
  mono : ∀ {U U' : Type} {X X' : B → Type} {Y Y' : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]
    {T : Tensor K U (∀ b, X b) (∀ c, Y c)} {T' : Tensor K U' (∀ b, X' b) (∀ c, Y' c)},
    SiteRestriction T' T → value T' ≤ value T

/-- The ordinary-sum estimate on a fixed format; only the index set and the
coordinates vary. At an all-zero sum the extension by zero gives the same estimate. -/
def SitePriceEval.OrdinarySumBound {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    (p : SitePriceEval K B C) (D : ℝ) : Prop :=
  ∀ {L U : Type} {X : B → Type} {Y : C → Type}
    [Fintype L] [Nonempty L] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), ∃ i,
      p.value (fun u x y => ∑ l, T l u x y) ≤ p.value (T i) + D * Real.logb 2 (Fintype.card L)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchPriceUpper
section
/-! # Upper price bounds for the same tagged product word

In the first collapsed placement the tag and every controlled permutation are
at a single site. In the second, one grouped linear map supplies an entire
fiber of tags, so the ordinary-sum cost is controlled by the number of words
rather than the number of permutations.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section

open PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `C`. The other sites keep their original coordinates. -/
def SitePriceEval.MonoGroupedC (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X : B → Type} {Y Y' : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, Y i)) → K) →ₗ[K] ((V × (∀ i, Y' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 x t.2) (v, y)) ≤ p.value T

/-- Monotonicity under a linear map on the single site obtained by grouping
`u` with all the sites of `B`. -/
def SitePriceEval.MonoGroupedB (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y : C → Type}
    [Fintype U] [Fintype V] [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i))
    (A : ((U × (∀ i, X i)) → K) →ₗ[K] ((V × (∀ i, X' i)) → K)),
    p.value (fun v x y => A (fun t => T t.1 t.2 y) (v, x)) ≤ p.value T

/-- Product additivity and the price of the diagonal on `u,C` give this bound
for a product with a finite common label. -/
def SitePriceEval.DiagonalControlBound (p : SitePriceEval K B C) (E : ℝ) : Prop :=
  ∀ {Tag U : Type} {X : B → Type} {Y : C → Type}
    [Fintype Tag] [Nonempty Tag] [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i)),
    p.value (diagonalControl (Tag := Tag) T) ≤ p.value T + E * Real.logb 2 (Fintype.card Tag)

variable {U J L Tag : Type} {X : B → Type} {Y : C → Type}
  [Fintype U] [Fintype J] [DecidableEq J] [Fintype Tag] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- Equation `doubling-control-a`. -/
theorem taggedWord_price_upper_a (a : SitePriceEval K B C) {E : ℝ}
    (hdiag : a.DiagonalControlBound E) [Nonempty Tag]
    (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L) (perm : Tag → Equiv.Perm J) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) := by
  exact (a.mono (tagged_siteRestriction_diagonal (wordProduct T s)
    (fun t _ y => y ∘ perm t))).trans (hdiag (Tag := Tag) _)

/-- Equation `doubling-control-bc`. The slice inequality is used only at the
tagged tensor. Reordered words with an empty fiber give the zero map, so the
same estimate also holds for those summands over arbitrary characteristic. -/
theorem taggedWord_price_upper_bc (a b c : SitePriceEval K B C) {E : ℝ}
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    [Fintype L] [Nonempty L] (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (s : J → L)
    (perm : Tag → Equiv.Perm J)
    (hslice : let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    a.value (tagged (fun t y i => y i ∘ perm t) (wordProduct T s)) ≤
      b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
  classical
  let Z := tagged (fun t y i => y i ∘ perm t) (wordProduct T s)
  change a.value Z ≤ _ at hslice ⊢
  have hB : b.value Z ≤ b.value (wordProduct T s) :=
    hb (wordProduct T s) (groupedCMap (fun t y i => y i ∘ perm t))
  let G (q : J → L) (S : Tensor K (J → U) (∀ i, J → X i) (∀ i, J → Y i)) :
      Tensor K (Tag × (J → U)) (∀ i, J → X i) (∀ i, J → Y i) := fun u x y =>
    groupedBMap perm s q (fun v => S v.1 v.2 y) (u, x)
  let parts (q : J → L) := G q (wordProduct T q)
  have he : Z = fun u x y => ∑ q, parts q u x y :=
    funext fun u => funext fun x => funext fun y =>
      tagged_wordProduct_eq_groupedB_sum T s perm u x y
  obtain ⟨q, hq⟩ := hcSum parts
  rw [← he] at hq
  have hpart : c.value (parts q) ≤ c.value (wordProduct T s) := by
    by_cases hit : ∃ t, s ∘ (perm t).symm = q
    · obtain ⟨t, rfl⟩ := hit
      exact (hc _ (groupedBMap perm s _)).trans (c.mono (wordProduct_reorder_restriction T s _))
    · have hzero : parts q = G q (wordProduct T s) := by
        funext u x y
        have h : s ∘ (perm u.1).symm ≠ q := fun h => hit ⟨u.1, h⟩
        simp [parts, G, groupedBMap, h]
      rw [hzero]
      exact hc _ (groupedBMap perm s _)
  have hcard : Real.logb 2 (Fintype.card (J → L)) =
      (Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L) := by
    simp [Real.logb_pow]
  rw [hcard] at hq
  calc
    a.value Z ≤ b.value Z + c.value Z := hslice
    _ ≤ b.value (wordProduct T s) +
        (c.value (wordProduct T s) + E * ((Fintype.card J : ℝ) * Real.logb 2 (Fintype.card L))) :=
      add_le_add hB (hq.trans (add_le_add_left hpart _))
    _ = _ := by ring

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchProducts
section
/-! # Pricing the independent diagonals

The common target and the restriction produced by the permutation stretch factor
into private tensors and diagonals. All changes in the order of coordinates
take place separately at each original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

namespace SitePriceEval

/-- Sitewise tensor product in the common-site/two-family coordinates. -/
def splitProduct {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    Tensor K (U × V) (∀ b, X b × X' b) (∀ c, Y c × Y' c) :=
  fun u x y => A u.1 (fun b => (x b).1) (fun c => (y c).1) *
    S u.2 (fun b => (x b).2) (fun c => (y c).2)

/-- Additivity of log price on binary products of nonzero tensors. -/
def BinaryProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)),
    A ≠ 0 → S ≠ 0 → p.value (splitProduct A S) = p.value A + p.value S

/-- Finite product additivity in the power coordinates used for product words. -/
def WordProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {J L U : Type} {X : B → Type} {Y : C → Type} [Fintype J] [DecidableEq J] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)), (∀ l, T l ≠ 0) → ∀ s : J → L,
    p.value (PermutationControl.wordProduct T s) = ∑ j, p.value (T (s j))

/-- A change of basis labels separately at every site preserves any monotone price. -/
theorem value_reindex (p : SitePriceEval K B C)
    {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    {A : Tensor K U (∀ b, X b) (∀ c, Y c)} {S : Tensor K V (∀ b, X' b) (∀ c, Y' c)}
    (e : U ≃ V) (l : ∀ b, X b ≃ X' b) (r : ∀ c, Y c ≃ Y' c)
    (h : ∀ u x y, A u x y = S (e u) (fun b => l b (x b)) (fun c => r c (y c))) :
    p.value A = p.value S := by
  apply le_antisymm
  · apply p.mono
    have ha : A = Tensor.pullback e (fun x b => l b (x b)) (fun y c => r c (y c)) S :=
      funext fun u => funext fun x => funext fun y => h u x y
    rw [ha]
    exact siteRestriction_pullback _ (fun b => l b) (fun c => r c) _
  · apply p.mono
    have hs : S = Tensor.pullback e.symm (fun x b => (l b).symm (x b))
        (fun y c => (r c).symm (y c)) A := by
      funext v x y
      simpa only [Tensor.pullback, Equiv.apply_symm_apply] using
        (h (e.symm v) (fun b => (l b).symm (x b)) (fun c => (r c).symm (y c))).symm
    rw [hs]
    exact siteRestriction_pullback _ (fun b => (l b).symm) (fun c => (r c).symm) _

end SitePriceEval

namespace PermutationStretch

variable {R W M UB UC : Type} {X : B → Type} {Y : C → Type}

/-- A private tensor supported on the common site and the sites in `B`. -/
def placeB (C : Type) (P : UB → (∀ b, X b) → K) : Tensor K UB (∀ b, X b) (C → Unit) :=
  fun u x _ => P u x

/-- A private tensor supported on the common site and the sites in `C`. -/
def placeC (B : Type) (Q : UC → (∀ c, Y c) → K) : Tensor K UC (B → Unit) (∀ c, Y c) :=
  fun u _ y => Q u y

/-- The product of the two private tensors, omitting one-dimensional slots. -/
def joinedPrivate (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (UB × UC) (∀ b, X b) (∀ c, Y c) :=
  fun u x y => P u.1 x * Q u.2 y

/-- Diagonal on `{u} ∪ B`, with one-dimensional slots on `C`. -/
def diagB (B C W : Type) := placeB (K := K) C (diagonalCoeff (W := W) (B := B))

/-- Diagonal on `{u} ∪ C`, with one-dimensional slots on `B`. -/
def diagC (B C W : Type) := placeC (K := K) B (diagonalCoeff (W := W) (B := C))

/-- Diagonal on the union of the two sides. -/
def diagAll (B C W : Type) : Tensor K W (B → W) (C → W) :=
  fun w x y => diagonalCoeff w x * diagonalCoeff w y

/-- The shared diagonal times the two original private tensors
(`doubling-target` in the manuscript). -/
def sharedTarget (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) :
    Tensor K (R × UB × UC) (∀ b, R × X b) (∀ c, R × Y c) :=
  fun u x y =>
    diagonalCoeff u.1 (fun b => (x b).1) * diagonalCoeff u.1 (fun c => (y c).1) *
      P u.2.1 (fun b => (x b).2) * Q u.2.2 (fun c => (y c).2)

omit [Fintype B] [Fintype C] in
private theorem placeB_ne_zero {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    placeB C P ≠ 0 := by
  intro h
  exact hP (funext fun u => funext fun x => congrFun (congrFun (congrFun h u) x) (fun _ => ()))

omit [Fintype B] [Fintype C] in
private theorem placeC_ne_zero {Q : UC → (∀ c, Y c) → K} (hQ : Q ≠ 0) :
    placeC B Q ≠ 0 := by
  intro h
  exact hQ (funext fun u => funext fun y => congrFun (congrFun (congrFun h u) (fun _ => ())) y)

omit [Fintype B] [Fintype C] in
private theorem joinedPrivate_ne_zero {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K}
    (hP : P ≠ 0) (hQ : Q ≠ 0) : joinedPrivate P Q ≠ 0 := by
  contrapose! hP
  obtain ⟨v, y, hv⟩ : ∃ v y, Q v y ≠ 0 := by
    by_contra! hn
    exact hQ (funext fun v => funext (hn v))
  funext u x
  exact (mul_eq_zero.mp (congrFun (congrFun (congrFun hP (u, v)) x) y)).resolve_right hv

omit [Fintype B] in
private theorem diagonalCoeff_ne_zero [Nonempty W] :
    diagonalCoeff (K := K) (B := B) (W := W) ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagonalCoeff] using congrFun (congrFun h w) (fun _ => w)

omit [Fintype B] [Fintype C] in
private theorem diagAll_ne_zero [Nonempty W] : diagAll (K := K) B C W ≠ 0 := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  simpa [diagAll, diagonalCoeff] using congrFun (congrFun (congrFun h w) (fun _ => w)) (fun _ => w)

omit [Fintype B] [Fintype C] in
theorem diagC_ne_zero [Nonempty W] : diagC (K := K) B C W ≠ 0 :=
  placeC_ne_zero diagonalCoeff_ne_zero

omit [Fintype B] in
private theorem privatePower_ne_zero [Fintype M]
    {P : UB → (∀ b, X b) → K} (hP : P ≠ 0) :
    privatePower (M := M) P ≠ 0 := by
  obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
    by_contra! hn
    exact hP (funext fun u => funext (hn u))
  intro hz
  have h := congrFun (congrFun hz (fun _ => u)) (fun b _ => x b)
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hx)) h

omit [Fintype B] [Fintype C] in
theorem sharedTarget_ne_zero [Nonempty R]
    {P : UB → (∀ b, X b) → K} {Q : UC → (∀ c, Y c) → K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    sharedTarget (R := R) P Q ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty R›
  intro hz
  apply joinedPrivate_ne_zero hP hQ
  funext u x y
  simpa [sharedTarget, diagonalCoeff, joinedPrivate] using
    congrFun (congrFun (congrFun hz (w, u)) (fun b => (w, x b))) (fun c => (w, y c))

variable [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- The price of a product of private tensors is the sum of their prices at their
respective placements. -/
theorem value_joinedPrivate (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate P Q) = p.value (placeB C P) + p.value (placeC B Q) := by
  rw [← hmul (placeB C P) (placeC B Q) (placeB_ne_zero hP) (placeC_ne_zero hQ)]
  apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.prodUnique (X b) Unit).symm)
    (fun c => (Equiv.uniqueProd (Y c) Unit).symm)
  intros
  rfl

/-- Pricing the original shared diagonal times the two private tensors. -/
theorem value_sharedTarget [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (sharedTarget (R := R) P Q) =
      p.value (diagAll (K := K) B C R) + (p.value (placeB C P) + p.value (placeC B Q)) := by
  rw [← value_joinedPrivate p hmul P Q hP hQ,
    ← hmul _ _ diagAll_ne_zero (joinedPrivate_ne_zero hP hQ)]
  congr 1
  funext u x y
  simp only [sharedTarget, SitePriceEval.splitProduct, diagAll, joinedPrivate, mul_assoc]

/-- A power of the product of private tensors, in paired power coordinates at
the common site. -/
theorem value_privatePowers [Fintype M] [DecidableEq M] (p : SitePriceEval K B C)
    (hword : p.WordProductAdditive) (P : UB → (∀ b, X b) → K)
    (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (joinedPrivate (privatePower (M := M) P) (privatePower (M := M) Q)) =
      Fintype.card M * p.value (joinedPrivate P Q) := by
  let A (_ : Unit) := joinedPrivate P Q
  let s (_ : M) := ()
  calc
    _ = p.value (PermutationControl.wordProduct A s) := by
      apply p.value_reindex (Equiv.arrowProdEquivProdArrow M (fun _ => UB) (fun _ => UC)).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [joinedPrivate, privatePower, PermutationControl.wordProduct, A, s,
        Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.refl_apply, Finset.prod_mul_distrib]
    _ = _ := by
      rw [hword A (fun _ => joinedPrivate_ne_zero hP hQ) s]
      simp [A]

/-- Regrouping power coordinates independently at each site identifies the
price of the shared power with the length times the one-copy price. -/
theorem value_sharedPower [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]
    (p : SitePriceEval K B C) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (sharedPower (M := M) (R := R) P Q) =
      Fintype.card M * p.value (sharedTarget (R := R) P Q) := by
  let pair (A D : Type) := (Equiv.arrowProdEquivProdArrow M (fun _ => A) (fun _ => D)).symm
  let e := ((Equiv.refl (M → R)).prodCongr (pair UB UC)).trans (pair R (UB × UC))
  let T (_ : Unit) := sharedTarget (R := R) P Q
  let s (_ : M) := ()
  calc
    _ = p.value (PermutationControl.wordProduct T s) := by
      apply p.value_reindex e (fun b => pair R (X b)) (fun c => pair R (Y c))
      rintro ⟨w, u, v⟩ x y
      exact sharedPower_eq_prod P Q w u v x y
    _ = _ := by
      rw [hword T (fun _ => sharedTarget_ne_zero hP hQ) s]
      simp [T]

/-- Pricing the four-factor restriction in the first line of
`doubling-stretched`, over any field. -/
theorem value_independent [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * p.value (joinedPrivate P Q) +
        (p.value (diagB (K := K) B C W) + p.value (diagC (K := K) B C W)) := by
  let dB := diagonalCoeff (K := K) (W := W) (B := B)
  let dC := diagonalCoeff (K := K) (W := W) (B := C)
  let P' := privatePower (M := M) P
  let Q' := privatePower (M := M) Q
  calc
    _ = p.value (SitePriceEval.splitProduct (joinedPrivate dB dC) (joinedPrivate P' Q')) := by
      apply p.value_reindex (Equiv.prodAssoc _ _ _).symm
        (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
      intro u x y
      simp only [SitePriceEval.splitProduct, joinedPrivate, independent, P', Q', dB, dC,
        Equiv.prodAssoc_symm_apply, Equiv.refl_apply, mul_assoc]
    _ = _ := by
      rw [hmul _ _ (joinedPrivate_ne_zero diagonalCoeff_ne_zero diagonalCoeff_ne_zero)
        (joinedPrivate_ne_zero (privatePower_ne_zero hP) (privatePower_ne_zero hQ)),
        value_privatePowers p hword P Q hP hQ,
        value_joinedPrivate p hmul dB dC diagonalCoeff_ne_zero diagonalCoeff_ne_zero]
      exact add_comm _ _

/-- The independent-diagonal lower bound after removing the known price of
the shared diagonal from the one-copy target. -/
theorem value_independent_eq_sharedTarget_sub [Fintype M] [DecidableEq M] [Fintype W] [Nonempty W]
    [Fintype R] [Nonempty R] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) (hword : p.WordProductAdditive)
    (P : UB → (∀ b, X b) → K) (Q : UC → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (hd : p.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hdB : p.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdC : p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.value (independent (M := M) (W := W) P Q) =
      Fintype.card M * (p.value (sharedTarget (R := R) P Q) - D * Real.logb 2 (Fintype.card R)) +
        (D + E) * Real.logb 2 (Fintype.card W) := by
  rw [value_independent p hmul hword P Q hP hQ, value_sharedTarget p hmul P Q hP hQ,
    value_joinedPrivate p hmul P Q hP hQ, hd, hdB, hdC]
  ring

/-- The collapsed-placement target increment (`doubling-increment`). The two
placements agree with the surviving private price, and a tensor entirely
collapsed to the common site has price zero. -/
theorem sharedTarget_increment [Fintype R] [Nonempty R] (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (P : UB → (∀ i, X i) → K) (Q : UC → (∀ i, Y i) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    {D E : ℝ} (had : a.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hbd : b.value (diagAll (K := K) B C R) = D * Real.logb 2 (Fintype.card R))
    (hcd : c.value (diagAll (K := K) B C R) = E * Real.logb 2 (Fintype.card R))
    (hbP : b.value (placeB C P) = a.value (placeB C P)) (hbQ : b.value (placeC B Q) = 0)
    (hcP : c.value (placeB C P) = 0) (hcQ : c.value (placeC B Q) = a.value (placeC B Q)) :
    b.value (sharedTarget (R := R) P Q) + c.value (sharedTarget (R := R) P Q) =
      a.value (sharedTarget (R := R) P Q) + E * Real.logb 2 (Fintype.card R) := by
  rw [value_sharedTarget a ha P Q hP hQ, value_sharedTarget b hb P Q hP hQ,
    value_sharedTarget c hc P Q hP hQ, had, hbd, hcd, hbP, hbQ, hcP, hcQ]
  ring

end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SitePriceEval.StretchWordPrice
section
/-! # Additivity of price on product words -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace SitePriceEval
open PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive)

include hmul

private theorem value_finWordProduct {U L : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : L → Tensor K U (∀ b, X b) (∀ c, Y c)) (hT : ∀ l, T l ≠ 0)
    (n : ℕ) (s : Fin n → L) :
    p.value (wordProduct T s) = ∑ j, p.value (T (s j)) := by
  induction n with
  | zero =>
    let W := wordProduct T s
    let e (V : Type) : (Fin 0 → V) ≃ (Fin 0 → V) × (Fin 0 → V) :=
      (Equiv.prodUnique _ _).symm
    have hW := wordProduct_ne_zero T hT s
    have hself : p.value W = p.value (splitProduct W W) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intros
      simp [splitProduct, W, wordProduct]
    rw [hmul W W hW hW] at hself
    simpa [W] using (show p.value W = 0 by linarith only [hself])
  | succ n ih =>
    let tail : Fin n → L := s ∘ Fin.succ
    let e (V : Type) := (Fin.consEquiv (fun _ : Fin (n + 1) => V)).symm
    have he : p.value (wordProduct T s) =
        p.value (splitProduct (T (s 0)) (wordProduct T tail)) := by
      apply p.value_reindex (e U) (fun b => e (X b)) (fun c => e (Y c))
      intro u x y
      exact Fin.prod_univ_succ (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))
    rw [he, hmul _ _ (hT _) (wordProduct_ne_zero T hT _), ih, Fin.sum_univ_succ]
    rfl

/-- Binary product additivity implies the sum formula for any finite word, even
the empty word. Its coefficient tensor has one coordinate at every site and is
isomorphic to its square. -/
theorem wordProductAdditive_of_binaryProductAdditive : p.WordProductAdditive := by
  intro J L U X Y _ _ _ _ _ T hT s
  let e := Fintype.equivFin J
  let read (V : Type) := e.arrowCongr (Equiv.refl V)
  have he : p.value (wordProduct T s) = p.value (wordProduct T (s ∘ e.symm)) := by
    apply p.value_reindex (read U) (fun b => read (X b)) (fun c => read (Y c))
    intro u x y
    exact (Equiv.prod_comp e.symm (fun j => T (s j) (u j) (fun b => x b j) (fun c => y c j))).symm
  rw [he, value_finWordProduct p hmul T hT]
  exact Equiv.sum_comp e.symm (fun j => p.value (T (s j)))

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchDiagonalControl
section
/-! # Price of the diagonal used to control the tagged permutations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

section
open PermutationControl PermutationStretch

/-- Equation `doubling-control-a` only pays for the shared label on `{u} ∪ C`.
The other factor is exactly the underlying tensor, up to inserting unit slots. -/
theorem SitePriceEval.diagonalControlBound_of_product {K : Type*} [Field K]
    {B C : Type} [Fintype B] [Fintype C] (p : SitePriceEval K B C)
    (hmul : p.BinaryProductAdditive) {E : ℝ} (hE : 0 ≤ E)
    (hdiag : ∀ (W : Type) [Fintype W] [Nonempty W],
      p.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W)) :
    p.DiagonalControlBound E := by
  intro Tag U X Y _ _ _ _ _ T
  by_cases hz : T = 0
  · have leT : p.value (diagonalControl (Tag := Tag) T) ≤ p.value T := by
      apply p.mono
      refine ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, ?_⟩
      funext u x y
      simp [Tensor.restrict, diagonalControl, hz]
    have hcard : (1 : ℝ) ≤ Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
    exact leT.trans (le_add_of_nonneg_right (mul_nonneg hE (Real.logb_nonneg (by norm_num) hcard)))
  · let D := diagC (K := K) B C Tag
    have hre : p.value (diagonalControl (Tag := Tag) T) = p.value (SitePriceEval.splitProduct D T) := by
      apply p.value_reindex (Equiv.refl _) (fun b => (Equiv.uniqueProd (X b) Unit).symm)
        (fun _ => Equiv.refl _)
      intro u x y
      simp [D, SitePriceEval.splitProduct, diagonalControl, diagC, placeC, diagonalCoeff, ite_mul]
    rw [hre, hmul D T diagC_ne_zero hz, hdiag Tag, add_comm]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchSelection
section
/-! # Selecting a common product summand in the permutation stretch

The lower restriction and both upper restrictions are applied to the same tagged
ordinary sum. Choosing a term once, via the ordinary-sum bound for `a`, preserves
both upper estimates when its tag is removed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
open MatrixMultiplication.Foundation

section

open PermutationStretch PermutationControl

variable {K : Type*} [CommSemiring K] {B C : Type} [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    {R UB UC J W L Tag : Type} [Fintype R] [Fintype UB] [Fintype UC]
    [Fintype J] [DecidableEq J] [Fintype W] [Fintype L] [Nonempty L] [Fintype Tag] [Nonempty Tag]

omit [Nonempty L] [Nonempty Tag] in
/-- The source and target of the tagged-power expansion use sitewise permutations
of coordinates. The maps below make the expansion an ordinary sum in a single
format up to restriction. -/
theorem tagged_expansion_restriction (perm : Tag → Equiv.Perm J)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (b : ∀ h, R × X h) (c : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (b h).1) * diagonalCoeff w (fun i => (c i).1) *
        P u (fun h => (b h).2) * Q v (fun i => (c i).2) = ∑ l, T l (w, u, v) b c) :
    SiteRestriction (PermutationStretch.tagged (R := R) perm P Q) (fun u b c => ∑ s : J → L,
      PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c) := by
  let center (a : Tag × (J → R) × (J → UB) × (J → UC)) :=
    (a.1, fun j => (a.2.1 j, a.2.2.1 j, a.2.2.2 j))
  let left (h : B) (b : (J → R) × (J → X h)) := fun j => (b.1 j, b.2 j)
  let right (i : C) (c : (J → R) × (J → Y i)) := fun j => (c.1 j, c.2 j)
  let S := fun u b c => ∑ s : J → L,
    PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c
  have h : PermutationStretch.tagged (R := R) perm P Q =
      Tensor.pullback center (fun b h => left h (b h)) (fun c i => right i (c i)) S :=
    funext fun a => funext fun b => funext fun c => tagged_sharedPower_eq_sum_wordProduct perm P Q T hsum a b c
  change SiteRestriction _ S
  rw [h]
  exact siteRestriction_pullback center left right S

/-- For each power length, a word `s` witnesses all three price inequalities in
the proof of Lemma `stretch`. The input `hslice` is the bound from the two
collapsed slice placements. -/
theorem exists_stretch_word (a b c : SitePriceEval K B C) {D E : ℝ}
    (haSum : a.OrdinarySumBound D) (haDiag : a.DiagonalControlBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hcSum : c.OrdinarySumBound E)
    (word : W ↪ (J → R)) (perm : Tag → Equiv.Perm J) (hcover : ∀ i j, ∃ t, word j ∘ perm t = word i)
    (P : UB → (∀ h, X h) → K) (Q : UC → (∀ i, Y i) → K)
    (T : L → Tensor K (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hsum : ∀ w u v (x : ∀ h, R × X h) (y : ∀ i, R × Y i),
      diagonalCoeff w (fun h => (x h).1) * diagonalCoeff w (fun i => (y i).1) *
        P u (fun h => (x h).2) * Q v (fun i => (y i).2) = ∑ l, T l (w, u, v) x y)
    (hslice : ∀ s : J → L,
      let Z := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
      a.value Z ≤ b.value Z + c.value Z) :
    ∃ (s : J → L) (z : ℝ),
      a.value (independent (W := W) (M := J) P Q) ≤ z + D * Fintype.card J * Real.logb 2 (Fintype.card L) ∧
      z ≤ a.value (wordProduct T s) + E * Real.logb 2 (Fintype.card Tag) ∧
      z ≤ b.value (wordProduct T s) + c.value (wordProduct T s) +
        E * Fintype.card J * Real.logb 2 (Fintype.card L) := by
  let Z (s : J → L) := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
  have hlower := a.mono (independent_restriction word perm hcover P Q)
  have hexpand := a.mono (tagged_expansion_restriction perm P Q T hsum)
  obtain ⟨s, hs⟩ := haSum Z
  refine ⟨s, a.value (Z s), ?_, taggedWord_price_upper_a a haDiag T s perm,
    taggedWord_price_upper_bc a b c hb hc hcSum T s perm (hslice s)⟩
  exact (hlower.trans hexpand).trans (by simpa [Real.logb_pow, mul_assoc] using hs)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationStretch.StretchDiagonals
section
/-! # Diagonal price as a function of the label count

A label is copied to every occupied site. At the two families of private sites
we allow a family of label coordinates, with one coordinate on an occupied
site and none on an unoccupied site. This treats the full diagonal and both
private diagonals with the same product and restriction argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

namespace PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

private def copies (B C H J W : Type) : Tensor K W (B → H → W) (C → J → W) :=
  fun w x y => if (∀ b h, x b h = w) ∧ (∀ c j, y c j = w) then 1 else 0

omit [Fintype B] [Fintype C] in
private theorem copies_ne_zero (B C H J W : Type) [Nonempty W] :
    copies (K := K) B C H J W ≠ 0 := by
  obtain ⟨w⟩ := ‹Nonempty W›
  intro he
  simpa [copies] using congrFun (congrFun (congrFun he w) (fun _ _ => w)) (fun _ _ => w)

variable (p : SitePriceEval K B C) (H J : Type) [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

private theorem value_copies_mono {V W : Type} [Fintype V] [Fintype W] (e : V ↪ W) :
    p.value (copies (K := K) B C H J V) ≤ p.value (copies (K := K) B C H J W) := by
  apply p.mono
  convert siteRestriction_pullback e (fun _ : B => fun (x : H → V) => e ∘ x)
    (fun _ : C => fun (y : J → V) => e ∘ y) (copies (K := K) B C H J W) using 1
  funext w x y
  simp [copies, Tensor.pullback]

private theorem value_copies_mul (hmul : p.BinaryProductAdditive) (V W : Type)
    [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J (V × W)) =
      p.value (copies (K := K) B C H J V) + p.value (copies (K := K) B C H J W) := by
  rw [← hmul _ _ (copies_ne_zero B C H J V) (copies_ne_zero B C H J W)]
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.arrowProdEquivProdArrow H _ _)
    (fun _ => Equiv.arrowProdEquivProdArrow J _ _)
  intro w x y
  have he : ((∀ b h, x b h = w) ∧ (∀ c j, y c j = w)) ↔
      (((∀ b h, (x b h).1 = w.1) ∧ (∀ c j, (y c j).1 = w.1)) ∧
       ((∀ b h, (x b h).2 = w.2) ∧ (∀ c j, (y c j).2 = w.2))) := by
    simp only [Prod.ext_iff, forall_and]
    tauto
  simp only [copies, he, SitePriceEval.splitProduct, Equiv.refl_apply,
    Equiv.arrowProdEquivProdArrow_apply]
  split_ifs <;> simp_all

private theorem value_copies_eq_logb (hmul : p.BinaryProductAdditive) (W : Type)
    [Fintype W] [Nonempty W] :
    p.value (copies (K := K) B C H J W) =
      p.value (copies (K := K) B C H J (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  let f (n : ℕ) := p.value (copies (K := K) B C H J (Fin n))
  have hc {V Z : Type} [Fintype V] [Fintype Z] (e : V ≃ Z) :
      p.value (copies (K := K) B C H J V) = p.value (copies (K := K) B C H J Z) :=
    le_antisymm (value_copies_mono p H J e.toEmbedding) (value_copies_mono p H J e.symm.toEmbedding)
  have hm (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : f (i*j) = f i + f j := by
    have : Nonempty (Fin i) := Fin.pos_iff_nonempty.mp hi
    have : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
    exact (hc (finProdFinEquiv (m := i) (n := j)).symm).trans (value_copies_mul p H J hmul _ _)
  have hone : f 1 = 0 := by have h := hm 1 1 (by decide) (by decide); norm_num at h; exact h
  exact (hc (Fintype.equivFin W)).trans (dimension_price_eq_logb (p := f)
    (fun _ _ _ hij => value_copies_mono p H J (Fin.castLEEmb hij)) hone hm Fintype.card_pos)

private theorem all_unit {P : Unit → Prop} : (∀ u, P u) ↔ P PUnit.unit :=
  ⟨fun h => h (), fun h u => by cases u; exact h⟩

private theorem value_copies_B (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Empty W) = p.value (diagB (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.ofUnique _ _)
  intro w x y
  simp [copies, diagB, placeB, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_C (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Empty Unit W) = p.value (diagC (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.ofUnique _ _)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp [copies, diagC, placeC, diagonalCoeff, Equiv.funUnique, Equiv.piUnique, all_unit]
  split_ifs with h
  · exact (ite_eq_left h).symm
  · exact (ite_eq_right h).symm

private theorem value_copies_all (W : Type) [Fintype W] :
    p.value (copies (K := K) B C Unit Unit W) = p.value (diagAll (K := K) B C W) := by
  apply p.value_reindex (Equiv.refl _) (fun _ => Equiv.funUnique Unit W)
    (fun _ => Equiv.funUnique Unit W)
  intro w x y
  simp only [copies, diagAll, diagonalCoeff, Equiv.refl_apply]
  by_cases hx : ∀ b, x b PUnit.unit = w <;> by_cases hy : ∀ c, y c PUnit.unit = w <;>
    simp [Equiv.funUnique, Equiv.piUnique, all_unit, hx, hy]

/-- Every private diagonal on the left has logarithmic price determined by the
two-label diagonal on that side. -/
theorem value_diagB_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagB (K := K) B C W) =
      p.value (diagB (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_B] using value_copies_eq_logb p Unit Empty hmul W

/-- The same price formula for a diagonal on the right. -/
theorem value_diagC_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagC (K := K) B C W) =
      p.value (diagC (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_C] using value_copies_eq_logb p Empty Unit hmul W

/-- The full shared diagonal is priced by its binary value. -/
theorem value_diagAll_eq_logb (hmul : p.BinaryProductAdditive) (W : Type) [Fintype W] [Nonempty W] :
    p.value (diagAll (K := K) B C W) =
      p.value (diagAll (K := K) B C (Fin 2)) * Real.logb 2 (Fintype.card W) := by
  simpa only [value_copies_all] using value_copies_eq_logb p Unit Unit hmul W

/-- The binary diagonal price on the right is nonnegative, since the
one-label diagonal is its restriction and has zero log price. -/
theorem value_diagC_two_nonneg (hmul : p.BinaryProductAdditive) :
    0 ≤ p.value (diagC (K := K) B C (Fin 2)) := by
  have h1 : p.value (diagC (K := K) B C (Fin 1)) = 0 := by
    simpa only [Fintype.card_fin, Nat.cast_one, Real.logb_one, mul_zero] using
      value_diagC_eq_logb p hmul (Fin 1)
  rw [← h1, ← value_copies_C, ← value_copies_C]
  exact value_copies_mono p Empty Unit (Fin.castLEEmb (by decide))

end PermutationStretch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchCollapse
section
/-! # Diagonals and private vectors at a collapsed placement

At a grouped site a single linear map can multiply by the indicator of
agreement with its central label. Any nonzero private vector at that site
is mutually obtainable with the scalar unit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical
section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

private def weightedRead {I J : Type} (read : J → I) (weight : J → K) :
    (I → K) →ₗ[K] (J → K) where
  toFun f := fun j => weight j * f (read j)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

/-- On nonzero scalar units product additivity forces the price to vanish. -/
theorem SitePriceEval.value_unit_eq_zero (p : SitePriceEval K B C) (hmul : p.BinaryProductAdditive) :
    p.value (fun (_ : Unit) (_ : B → Unit) (_ : C → Unit) => (1 : K)) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  have hn : T ≠ 0 := by
    intro hz
    exact one_ne_zero (congrFun (congrFun (congrFun hz ()) (fun _ => ())) (fun _ => ()))
  have h : p.value T = p.value (SitePriceEval.splitProduct T T) := by
    apply p.value_reindex (Equiv.prodPUnit Unit).symm (fun _ => (Equiv.prodPUnit Unit).symm)
      (fun _ => (Equiv.prodPUnit Unit).symm)
    intros
    simp [T, SitePriceEval.splitProduct]
  rw [hmul T T hn hn] at h
  change p.value T = 0
  linarith

/-- In a placement grouping the common site with `C`, the full diagonal
has the price of the `B` diagonal. -/
theorem SitePriceEval.MonoGroupedC.value_diagAll_eq_diagB {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagB (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (C → W)) => (z.1, (fun _ : C => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagB (K := K) B C W) A using 2
    funext v x y
    simp [A, weightedRead, diagAll, diagB, placeB, mul_comm]
  · let A := LinearMap.funLeft K K (fun (z : W × (C → Unit)) => (z.1, (fun _ : C => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    funext v x y
    simp [A, diagAll, diagB, placeB, diagonalCoeff]

/-- In a placement grouping the common site with `B`, the full diagonal
has the price of the `C` diagonal. -/
theorem SitePriceEval.MonoGroupedB.value_diagAll_eq_diagC {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (W : Type) [Fintype W] :
    p.value (diagAll (K := K) B C W) = p.value (diagC (K := K) B C W) := by
  apply le_antisymm
  · let A := weightedRead (fun (z : W × (B → W)) => (z.1, (fun _ : B => ())))
        (fun z => diagonalCoeff (K := K) z.1 z.2)
    convert hg (diagC (K := K) B C W) A using 2
    rfl
  · let A := LinearMap.funLeft K K (fun (z : W × (B → Unit)) => (z.1, (fun _ : B => z.1)))
    convert hg (diagAll (K := K) B C W) A using 2
    funext v x y
    simp [A, diagAll, diagC, placeC, diagonalCoeff]

/-- A nonzero tensor private to the grouped `C` side is a vector at that site. -/
theorem SitePriceEval.MonoGroupedC.value_placeC_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedC) (hmul : p.BinaryProductAdditive)
    {U : Type} {Y : C → Type} [Fintype U] [∀ i, Fintype (Y i)]
    (Q : U → (∀ i, Y i) → K) (hQ : Q ≠ 0) : p.value (placeC B Q) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeC B Q) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ c, Y c) => ((), (fun _ : C => ())))
        (fun z => Q z.1 z.2)
    convert hg T A using 2
    funext v x y
    simp [A, weightedRead, T, placeC]
  · obtain ⟨u, y, hy⟩ : ∃ u y, Q u y ≠ 0 := by
      by_contra! hh
      exact hQ (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (C → Unit) => (u, y)) (fun _ => (Q u y)⁻¹)
    convert hg (placeC B Q) A using 2
    funext v x y
    simp [A, weightedRead, T, placeC, hy]

/-- A nonzero tensor private to the grouped `B` side is a vector at that site. -/
theorem SitePriceEval.MonoGroupedB.value_placeB_eq_zero {p : SitePriceEval K B C}
    (hg : p.MonoGroupedB) (hmul : p.BinaryProductAdditive)
    {U : Type} {X : B → Type} [Fintype U] [∀ i, Fintype (X i)]
    (P : U → (∀ i, X i) → K) (hP : P ≠ 0) : p.value (placeB C P) = 0 := by
  let T : Tensor K Unit (B → Unit) (C → Unit) := fun _ _ _ => 1
  rw [← p.value_unit_eq_zero hmul]
  change p.value (placeB C P) = p.value T
  apply le_antisymm
  · let A := weightedRead (fun _ : U × (∀ b, X b) => ((), (fun _ : B => ())))
        (fun z => P z.1 z.2)
    convert hg T A using 2
    funext v x y
    simp [A, weightedRead, T, placeB]
  · obtain ⟨u, x, hx⟩ : ∃ u x, P u x ≠ 0 := by
      by_contra! hh
      exact hP (funext fun u => funext (hh u))
    let A := weightedRead (fun _ : Unit × (B → Unit) => (u, x)) (fun _ => (P u x)⁻¹)
    convert hg (placeB C P) A using 2
    funext v x y
    simp [A, weightedRead, T, placeB, hx]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookRaw
section
/-! # Book-site coordinates as a finite tensor format -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

universe u v

variable {K B C : Type*}
  {U : Type u} {X : B → Type u} {Y : C → Type u}
  {U' : Type u} {X' : B → Type u} {Y' : C → Type u}
  [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
  [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]

/-- The finite tensor on the entire book site set, with its format recorded. -/
def bookRaw (T : Tensor K U (∀ b, X b) (∀ c, Y c)) : SiteTensor.Raw (BookSite B C) K :=
  ⟨bookLeg U X Y, inferInstance, bookTensor T⟩

/-- Passing to the raw format preserves the exact coefficient tensor's
nonvanishing. -/
theorem bookRaw_coeff_ne_zero_iff [Zero K] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).coeff ≠ 0 ↔ T ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext u x y
    exact congrFun h (bookCoordinates.symm (u, x, y))
  · rintro rfl
    rfl

/-- Book-site restrictions are precisely restrictions in the full finite tensor format. -/
theorem bookRaw_restricts_iff [CommSemiring K] [Fintype B] [Fintype C]
    (T : Tensor K U' (∀ b, X' b) (∀ c, Y' c)) (S : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    (bookRaw T).Restricts (bookRaw S) ↔ SiteRestriction T S :=
  (siteRestriction_iff_isRestriction T S).symm

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteFlattening
section
/-! # Matrix flattenings of finite-party coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped BigOperators Classical

namespace Crossing

variable {I : Type*} (s : I → Prop) [DecidablePred s]

/-- Separate the indices across the two sides of a cut. -/
abbrev cutEquiv (B : I → Type*) := Equiv.piEquivPiSubtypeProd s B

private theorem cut_symm_left {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // s i}) :
      (cutEquiv s D).symm (u,v) i = u i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
private theorem cut_symm_right {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // ¬ s i}) :
      (cutEquiv s D).symm (u,v) i = v i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Flattening places the indices from the first side of the cut in the rows
and those from the other side in the columns. -/
def cutMatrix {K : Type*} {B : I → Type*} (T : (∀ i, B i) → K) :
    Matrix (∀ i : {i // s i}, B i) (∀ i : {i // ¬ s i}, B i) K :=
  fun r c ↦ T ((cutEquiv s B).symm (r, c))

variable {K : Type*} [Field K] [Fintype I] {A B : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [∀ i, Fintype (B i)] in
/-- Local linear maps multiply the flattened matrix on its left and right.
Both multipliers are products of the local entries on their respective sides. -/
theorem cutMatrix_factor_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) :
    ∃ P Q, cutMatrix s X = P * cutMatrix s Y * Q := by
  classical
  obtain ⟨M, hm⟩ := h
  let P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K :=
    fun r a ↦ ∏ i : {i // s i}, M i.val (r i) (a i)
  let Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K :=
    fun a c ↦ ∏ i : {i // ¬ s i}, M i.val (c i) (a i)
  refine ⟨P, Q, ?_⟩
  ext r c
  rw [cutMatrix, hm, ← Equiv.sum_comp (cutEquiv s A).symm, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  simp only [cut_symm_left, cut_symm_right, P, Q, cutMatrix]
  ring
/-- Matrix rank across any cut decreases under tensor restriction. -/
theorem cutMatrix_rank_le_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) : (cutMatrix s X).rank ≤ (cutMatrix s Y).rank := by
  obtain ⟨P, Q, e⟩ := cutMatrix_factor_of_restriction s X Y h
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TensorDiagonalCopies
section
/-! # Sums of restrictions of a fixed tensor -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- A sum of local restrictions of a fixed tensor is a restriction of its product
with the common-label diagonal on the summand indices. -/
theorem restricts_diagonal_mul_of_coefficients {α : Type v} [Fintype α] {X Y : Raw.{v} I K}
    (h : ∃ M : ∀ (_ : α) i, X.Leg i → Y.Leg i → K, ∀ x,
      X.coeff x = ∑ a, ∑ y, Y.coeff y * ∏ i, M a i (x i) (y i)) :
    X.Restricts ((diagonal I K α).mul Y) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun i x y => M y.1 i x y.2, fun x => ?_⟩
  rw [hM x]
  symm
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => α) Y.Leg
  calc
    _ = ∑ p : (I → α) × (∀ i, Y.Leg i),
        (diagonal I K α).coeff p.1 * Y.coeff p.2 * ∏ i, M (p.1 i) i (x i) (p.2 i) :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, y]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact Finset.sum_comm

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
