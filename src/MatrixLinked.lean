import Mathlib
import OAI.LinearAlgebra.MatrixExponent.UpperBound
import OAI.LinearAlgebra.MatrixExponent.FieldExtension
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireProduct
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalEmbedding

/-!
MO-444412. XIE JIN, assisted by OpenAI Codex.
Lean 4.34.1. Both imported families use their native definitions.
Only the upper bound for the matrix exponent is used.
-/
/- ---------- OMAStatements.S_mo_444412 ---------- -/
section
/-!
# Is 'weak' Strassen Conjecture true?

Source: https://mathoverflow.net/questions/444412
Credit: @MBMMurad

The question: "Strassen conjectured for two tensors T₁ and T₂, rank(T₁ ⊕ T₂) = rank(T₁) + rank(T₂).
This is not generally true according to Yaroslav Shitov's paper. However since rank(T₁ ⊕ T₂) ≥
max(rank(T₁), rank(T₂)), we have rank(T₁ ⊕ T₂) ≥ (1/2)(rank(T₁) + rank(T₂)). [...] I wonder if
there is a constant ε > 0 such that for any T₁ and T₂, rank(T₁ ⊕ T₂) ≥ (1/2 + ε)(rank(T₁) +
rank(T₂))."

Formalization notes:
* Strassen's direct sum conjecture concerns 3-tensors; they are taken over `ℂ` (the setting of
  Shitov's counterexample). A tensor of format `a × b × c` is an array
  `Fin a → Fin b → Fin c → ℂ`, and `rank T` is the least `r` such that `T` is a sum of `r`
  decomposable tensors `u ⊗ v ⊗ w` (the set of such `r` contains `a * b * c`, so it is nonempty).
* `dsum T₁ T₂` is the block-diagonal direct sum, of format `(a₁ + a₂) × (b₁ + b₂) × (c₁ + c₂)`:
  it agrees with `T₁` on the first block, with `T₂` on the second, and is zero elsewhere.
-/

namespace OMA.S_mo_444412

/-- A complex 3-tensor of format `a × b × c`. -/
abbrev Tensor3 (a b c : ℕ) : Type := Fin a → Fin b → Fin c → ℂ

/-- The tensor rank: the least `r` with `T = ∑_{l < r} u_l ⊗ v_l ⊗ w_l`. -/
noncomputable def rank {a b c : ℕ} (T : Tensor3 a b c) : ℕ :=
  sInf {r | ∃ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ),
    ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k}

/-- The direct sum `T₁ ⊕ T₂`, block diagonal in all three modes. -/
def dsum {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (T₁ : Tensor3 a₁ b₁ c₁) (T₂ : Tensor3 a₂ b₂ c₂) :
    Tensor3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := fun i j k =>
  Fin.addCases (motive := fun _ => ℂ)
    (fun i₁ => Fin.addCases (motive := fun _ => ℂ)
      (fun j₁ => Fin.addCases (motive := fun _ => ℂ) (fun k₁ => T₁ i₁ j₁ k₁) (fun _ => 0) k)
      (fun _ => 0) j)
    (fun i₂ => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0)
      (fun j₂ => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (fun k₂ => T₂ i₂ j₂ k₂) k) j) i

/-- Some `ε > 0` has `rank (T₁ ⊕ T₂) ≥ (1/2 + ε) (rank T₁ + rank T₂)` for all complex 3-tensors. -/
def weakStatement : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) (T₁ : Tensor3 a₁ b₁ c₁)
    (T₂ : Tensor3 a₂ b₂ c₂), (1 / 2 + ε) * ((rank T₁ : ℝ) + rank T₂) ≤ rank (dsum T₁ T₂)

end OMA.S_mo_444412
end

/- ---------- OMAReductions.R_mo_444412_R1 ---------- -/
section
/-!
Weak Strassen for complex 3-tensors: an arithmetic reduction.
Credit: XIE JIN (@DrJinXIE), with OpenAI Codex.
Source: https://mathoverflow.net/questions/444412

Motivation: Arithmetic tensor geometry (OpenAI, 11 December 2026),
the proof of the modular preorder lemma (integral representatives by
rescaling) and the direct sum and restriction operations. Here all ranks are
ordinary complex tensor ranks. No spectral additivity for these ranks
is assumed. Neither of the two hypotheses is claimed as a consequence
of the comparison theorem.
-/

namespace OMA.R_mo_444412_R1

open OMA.S_mo_444412

/-- Simultaneous specialization. Preserve both individual ranks and
the upper bound for their direct sum, in the same formats. -/
def H1 : Prop :=
  ∀ {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f),
    ∃ (A : Tensor3 a b c) (B : Tensor3 d e f),
      (∀ i j k, IsAlgebraic ℚ (A i j k)) ∧ (∀ i j k, IsAlgebraic ℚ (B i j k)) ∧
      rank A = rank X ∧ rank B = rank Y ∧ rank (dsum A B) ≤ rank (dsum X Y)

/-- The uniform gain only for equal ranks and algebraic integer entries. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {a b c d e f : ℕ} (A : Tensor3 a b c) (B : Tensor3 d e f),
    (∀ i j k, IsIntegral ℤ (A i j k)) → (∀ i j k, IsIntegral ℤ (B i j k)) →
    rank A = rank B → (1 + δ) * (rank A : ℝ) ≤ rank (dsum A B)

lemma decomp {a b c : ℕ} (T : Tensor3 a b c) :
    ∃ (u : Fin (rank T) → Fin a → ℂ) (v : Fin (rank T) → Fin b → ℂ)
      (w : Fin (rank T) → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k := by
  classical
  let S := {n : ℕ | ∃ (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ)
    (z : Fin n → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, x l i * y l j * z l k}
  change sInf S ∈ S
  apply Nat.sInf_mem
  let I := Fin a × Fin b × Fin c
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun l i => if (e l).1 = i then 1 else 0,
    fun l j => if (e l).2.1 = j then 1 else 0, fun l k => if (e l).2.2 = k then
      T (e l).1 (e l).2.1 k else 0, ?_⟩
  intro i j k
  rw [← Equiv.sum_comp e.symm]
  simp [I, Fintype.sum_prod_type, ite_mul, mul_ite]

lemma bound {a b c r : ℕ} (T : Tensor3 a b c)
    (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ)
    (h : ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k) : rank T ≤ r :=
  Nat.sInf_le (show r ∈ {n | ∃ (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ)
    (z : Fin n → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, x l i * y l j * z l k} from ⟨u,v,w,h⟩)

lemma scale_le {a b c : ℕ} (x : ℂ) (T : Tensor3 a b c) : rank (x • T) ≤ rank T := by
  obtain ⟨u,v,w,h⟩ := decomp T
  apply bound _ (fun l i => x * u l i) v w
  intro i j k
  change x * T i j k = _
  rw [h, Finset.mul_sum]
  simp only [mul_assoc]

lemma scale_eq {a b c : ℕ} {x : ℂ} (hx : x ≠ 0) (T : Tensor3 a b c) :
    rank (x • T) = rank T := by
  refine le_antisymm (scale_le _ _) ?_
  simpa only [inv_smul_smul₀ hx] using scale_le x⁻¹ (x • T)

lemma dsum_scale {a b c d e f : ℕ} (x : ℂ) (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    dsum (x • X) (x • Y) = x • dsum X Y := by
  funext i j k
  refine Fin.addCases ?_ ?_ i <;> intro p <;>
    refine Fin.addCases ?_ ?_ j <;> intro q <;>
    refine Fin.addCases ?_ ?_ k <;> intro r <;> simp [dsum]

lemma dsum_sub {a b c d e f : ℕ} (X U : Tensor3 a b c) (Y V : Tensor3 d e f) :
    dsum (X - U) (Y - V) = dsum X Y + (-1 : ℂ) • dsum U V := by
  funext i j k
  refine Fin.addCases ?_ ?_ i <;> intro p <;>
    refine Fin.addCases ?_ ?_ j <;> intro q <;>
    refine Fin.addCases ?_ ?_ k <;> intro r <;> simp [dsum, sub_eq_add_neg]

lemma rank_add {a b c : ℕ} (X Y : Tensor3 a b c) : rank (X + Y) ≤ rank X + rank Y := by
  obtain ⟨u, v, w, hx⟩ := decomp X
  obtain ⟨u', v', w', hy⟩ := decomp Y
  refine bound (X + Y)
    (Fin.addCases (motive := fun _ => Fin a → ℂ) u u')
    (Fin.addCases (motive := fun _ => Fin b → ℂ) v v')
    (Fin.addCases (motive := fun _ => Fin c → ℂ) w w') ?_
  intro i j k
  simp [Fin.sum_univ_add, hx, hy]

lemma rank_sum {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    rank (dsum X Y) ≤ rank X + rank Y := by
  obtain ⟨u, v, w, hx⟩ := decomp X
  obtain ⟨u', v', w', hy⟩ := decomp Y
  let pad {m n : ℕ} (x : Fin (rank X) → Fin m → ℂ) (y : Fin (rank Y) → Fin n → ℂ) :
      Fin (rank X + rank Y) → Fin (m + n) → ℂ :=
    Fin.addCases (motive := fun _ => Fin (m + n) → ℂ)
      (fun l => Fin.addCases (motive := fun _ => ℂ) (x l) (fun _ => 0))
      (fun l => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (y l))
  refine bound (dsum X Y) (pad u u') (pad v v') (pad w w') ?_
  intro i j k
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> cases k using Fin.addCases <;>
    simp [dsum, pad, Fin.sum_univ_add, hx, hy]

lemma rank_max {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    max (rank X) (rank Y) ≤ rank (dsum X Y) := by
  obtain ⟨u, v, w, h⟩ := decomp (dsum X Y)
  refine max_le ?_ ?_
  · refine bound X (fun l i => u l (Fin.castAdd d i)) (fun l j => v l (Fin.castAdd e j))
      (fun l k => w l (Fin.castAdd f k)) ?_
    intro i j k
    simpa [dsum] using h (Fin.castAdd d i) (Fin.castAdd e j) (Fin.castAdd f k)
  · refine bound Y (fun l i => u l (Fin.natAdd a i)) (fun l j => v l (Fin.natAdd b j))
      (fun l k => w l (Fin.natAdd c k)) ?_
    intro i j k
    simpa [dsum] using h (Fin.natAdd a i) (Fin.natAdd b j) (Fin.natAdd c k)


lemma clear_pair {I J : Type} [Fintype I] [Fintype J] (x : I → ℂ) (y : J → ℂ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) (hy : ∀ j, IsAlgebraic ℚ (y j)) :
    ∃ d : ℂ, d ≠ 0 ∧ (∀ i, IsIntegral ℤ (d * x i)) ∧ (∀ j, IsIntegral ℤ (d * y j)) := by
  classical
  let z : I ⊕ J → ℂ := Sum.elim x y
  have hz : ∀ k, IsAlgebraic ℤ (z k) := by
    intro k
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
    cases k with
    | inl i => exact hx i
    | inr j => exact hy j
  choose r hr hint using fun k => (hz k).exists_integral_multiple
  let d : ℤ := ∏ k, r k
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hr k
  have h : ∀ k, IsIntegral ℤ ((d : ℂ) * z k) := by
    intro k
    rw [← zsmul_eq_mul, show d = _ from (Finset.prod_erase_mul _ r (Finset.mem_univ k)).symm,
      mul_smul]
    exact (hint k).smul _
  exact ⟨d, Int.cast_ne_zero.mpr hd, fun i => h (.inl i), fun j => h (.inr j)⟩

/-- Delete the last summands of a shortest decomposition. The retained
part has exactly the prescribed rank, including at the two endpoints. -/
lemma trim_rank {a b c : ℕ} (T : Tensor3 a b c) (s : ℕ) (hs : s ≤ rank T) :
    ∃ U : Tensor3 a b c, rank (T - U) = s ∧ rank U + s = rank T := by
  obtain ⟨u, v, w, h⟩ : ∃ (u : Fin (s + (rank T - s)) → Fin a → ℂ)
      (v : Fin (s + (rank T - s)) → Fin b → ℂ) (w : Fin (s + (rank T - s)) → Fin c → ℂ),
      ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k := by
    rw [Nat.add_sub_of_le hs]
    exact decomp T
  let U : Tensor3 a b c := fun i j k =>
    ∑ l : Fin (rank T - s), u (Fin.natAdd s l) i * v (Fin.natAdd s l) j * w (Fin.natAdd s l) k
  have hU : rank U ≤ rank T - s := bound U (fun l => u (Fin.natAdd s l))
    (fun l => v (Fin.natAdd s l)) (fun l => w (Fin.natAdd s l)) (fun _ _ _ => rfl)
  have hV : rank (T - U) ≤ s := by
    refine bound _ (fun l : Fin s => u (Fin.castAdd (rank T - s) l))
      (fun l => v (Fin.castAdd (rank T - s) l)) (fun l => w (Fin.castAdd (rank T - s) l)) ?_
    intro i j k
    change T i j k - U i j k = _
    rw [h, Fin.sum_univ_add, add_sub_cancel_right]
  have hT := rank_add (T - U) U
  rw [sub_add_cancel] at hT
  exact ⟨U, by omega, by omega⟩

/-- Specialize a balanced pair, then clear a single common denominator.
This preserves the ordinary complex rank of all three tensors. -/
lemma balanced (h₁ : H1) (h₂ : H2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f),
      rank X = rank Y → (1 + δ) * (rank X : ℝ) ≤ rank (dsum X Y) := by
  obtain ⟨δ, hδ, hi⟩ := h₂
  refine ⟨δ, hδ, ?_⟩
  intro a b c d e f X Y hxy
  obtain ⟨A, B, ha, hb, hA, hB, hAB⟩ := h₁ X Y
  obtain ⟨z, hz, hzA, hzB⟩ := clear_pair
    (fun p : Fin a × Fin b × Fin c => A p.1 p.2.1 p.2.2)
    (fun p : Fin d × Fin e × Fin f => B p.1 p.2.1 p.2.2)
    (fun p => ha _ _ _) (fun p => hb _ _ _)
  have h := hi (z • A) (z • B) (fun i j k => hzA (i,j,k)) (fun i j k => hzB (i,j,k))
    (by rw [scale_eq hz, scale_eq hz, hA, hB, hxy])
  rw [scale_eq hz, hA, dsum_scale, scale_eq hz] at h
  exact h.trans (Nat.cast_le.mpr hAB)

/-- With m the smaller rank and D the direct-sum rank, truncation costs
at most the difference of the ranks. Thus (2+δ)m ≤ 2D. Combining this
with the larger rank being at most D gives the explicit uniform gain. -/
lemma gain {δ m M D : ℝ} (hδ : 0 < δ) (hM : M ≤ D)
    (ht : (1 + δ) * m ≤ D + (M - m)) :
    (1 / 2 + δ / (2 * (4 + δ))) * (m + M) ≤ D := by
  have hp : 0 < 4 + δ := by positivity
  rw [show (1 / 2 + δ / (2 * (4 + δ))) = (2 + δ) / (4 + δ) by field_simp; ring,
    div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hM (le_of_lt hδ)]

theorem main : H1 → H2 → OMA.S_mo_444412.weakStatement := by
  intro h₁ h₂
  obtain ⟨δ, hδ, hbal⟩ := balanced h₁ h₂
  refine ⟨δ / (2 * (4 + δ)), by positivity, ?_⟩
  intro a b c d e f X Y
  let m := min (rank X) (rank Y)
  let M := max (rank X) (rank Y)
  obtain ⟨U, hX, hU⟩ := trim_rank X m (min_le_left _ _)
  obtain ⟨V, hY, hV⟩ := trim_rank Y m (min_le_right _ _)
  have ht := hbal (X - U) (Y - V) (hX.trans hY.symm)
  rw [hX, dsum_sub] at ht
  have hu : rank (dsum X Y + (-1 : ℂ) • dsum U V) + m ≤ rank (dsum X Y) + M := by
    have ha := rank_add (dsum X Y) ((-1 : ℂ) • dsum U V)
    have hb := scale_le (-1 : ℂ) (dsum U V)
    have hc := rank_sum U V
    have hs : m + M = rank X + rank Y := min_add_max _ _
    omega
  have hreal : (rank (dsum X Y + (-1 : ℂ) • dsum U V) : ℝ) + m ≤
      (rank (dsum X Y) : ℝ) + M := by exact_mod_cast hu
  have hmax : (M : ℝ) ≤ rank (dsum X Y) := Nat.cast_le.mpr (rank_max X Y)
  have hs : (m : ℝ) + M = (rank X : ℝ) + rank Y := by
    exact_mod_cast (show m + M = rank X + rank Y from min_add_max _ _)
  rw [← hs]
  exact gain hδ hmax (ht.trans (by linarith only [hreal]))

end OMA.R_mo_444412_R1
end

/- ---------- Specialization ---------- -/
section
/-!
Simultaneous algebraic specialization for complex three-tensors.
Credit: XIE JIN (@DrJinXIE), with OpenAI Codex.
Step mo-444412.R1.H1 of https://lefttosolve.com/p/mo-444412

A family of algebraic-valued maps preserves each fixed finite system
of ring operations eventually. If a smaller decomposition remained
possible frequently, its factors would give a decomposition over a
nontrivial ring of germs. Specializing the finitely many factors back
to the complex numbers would contradict minimality.

The proof obtains equality for the direct-sum rank as well.
-/

namespace WeakSpec

open Filter OMA.S_mo_444412 OMA.R_mo_444412_R1

lemma algebraic_specialization (A : Type) [CommRing A] [Nontrivial A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] :
    ∃ φ : A →ₐ[ℚ] ℂ, ∀ z, IsAlgebraic ℚ (φ z) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  let φ : (A ⧸ m) →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ ℚ m), fun z => ?_⟩
  exact IsAlgebraic.algHom φ (IsAlgebraic.of_finite ℚ (Ideal.Quotient.mkₐ ℚ m z))

lemma spec_family :
    ∃ σ : Finset ℂ → ℂ → ℂ, (∀ s z, IsAlgebraic ℚ (σ s z)) ∧
      (∀ᶠ s in atTop, σ s 0 = 0) ∧ (∀ᶠ s in atTop, σ s 1 = 1) ∧
      (∀ x y, ∀ᶠ s in atTop, σ s (x + y) = σ s x + σ s y) ∧
      (∀ x y, ∀ᶠ s in atTop, σ s (x * y) = σ s x * σ s y) := by
  classical
  let A (s : Finset ℂ) := Algebra.adjoin ℚ (s : Set ℂ)
  have hs : ∀ s, ∃ φ : A s →ₐ[ℚ] ℂ, ∀ z, IsAlgebraic ℚ (φ z) := by
    intro s
    have : Algebra.FiniteType ℚ (A s) := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
    exact algebraic_specialization (A s)
  choose φ hφ using hs
  let σ (s : Finset ℂ) (z : ℂ) := if h : z ∈ A s then φ s ⟨z, h⟩ else 0
  have he (x : ℂ) : ∀ᶠ s in atTop, x ∈ A s := by
    filter_upwards [eventually_ge_atTop ({x} : Finset ℂ)] with s h
    exact Algebra.subset_adjoin (show x ∈ s from h (Finset.mem_singleton_self x))
  refine ⟨σ, ?_, Eventually.of_forall ?_, Eventually.of_forall ?_, ?_, ?_⟩
  · intro s z
    unfold σ
    split
    · exact hφ s _
    · exact isAlgebraic_zero
  · intro s
    rw [show σ s 0 = φ s 0 from dite_eq_left (A s).zero_mem, map_zero]
  · intro s
    rw [show σ s 1 = φ s 1 from dite_eq_left (A s).one_mem, map_one]
  · intro x y
    filter_upwards [he x, he y] with s hx hy
    unfold σ
    rw [dite_eq_left ((A s).add_mem hx hy), dite_eq_left hx, dite_eq_left hy]
    exact map_add (φ s) ⟨x, hx⟩ ⟨y, hy⟩
  · intro x y
    filter_upwards [he x, he y] with s hx hy
    unfold σ
    rw [dite_eq_left ((A s).mul_mem hx hy), dite_eq_left hx, dite_eq_left hy]
    exact map_mul (φ s) ⟨x, hx⟩ ⟨y, hy⟩

/-- A nonzero finite type complex algebra admits a complex point. -/
lemma complex_point (A : Type) [CommRing A] [Nontrivial A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] : Nonempty (A →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  let ψ : (A ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  exact ⟨ψ.comp (Ideal.Quotient.mkₐ ℂ m)⟩

/-- Specialize just the coefficients of the proposed decomposition. -/
lemma down {R : Type} [CommRing R] [Nontrivial R] (φ : ℂ →+* R) {a b c r : ℕ}
    (T : Tensor3 a b c) (u : Fin r → Fin a → R) (v : Fin r → Fin b → R)
    (w : Fin r → Fin c → R)
    (h : ∀ i j k, φ (T i j k) = ∑ l, u l i * v l j * w l k) : rank T ≤ r := by
  let : Algebra ℂ R := φ.toAlgebra
  let s := Set.range (Function.uncurry u) ∪ Set.range (Function.uncurry v) ∪
    Set.range (Function.uncurry w)
  have hs : s.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let A := Algebra.adjoin ℂ s
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨ψ⟩ := complex_point A
  let x : Fin r → Fin a → A := fun l i =>
    ⟨u l i, Algebra.subset_adjoin (Or.inl (Or.inl ⟨(l, i), rfl⟩))⟩
  let y : Fin r → Fin b → A := fun l j =>
    ⟨v l j, Algebra.subset_adjoin (Or.inl (Or.inr ⟨(l, j), rfl⟩))⟩
  let z : Fin r → Fin c → A := fun l k =>
    ⟨w l k, Algebra.subset_adjoin (Or.inr ⟨(l, k), rfl⟩)⟩
  refine bound T (fun l i => ψ (x l i)) (fun l j => ψ (y l j)) (fun l k => ψ (z l k)) ?_
  intro i j k
  have he : algebraMap ℂ A (T i j k) = ∑ l, x l i * y l j * z l k := by
    have hi : Function.Injective A.val := Subtype.val_injective
    apply hi
    simp only [map_sum, map_mul]
    exact h i j k
  simpa only [AlgHom.commutes, map_sum, map_mul, Algebra.algebraMap_self_apply]
    using congrArg ψ he

def image3 {a b c : ℕ} (σ : ℂ → ℂ) (T : Tensor3 a b c) : Tensor3 a b c :=
  fun i j k => σ (T i j k)

/-- Exact evaluation in the ring of germs is eventual equality
of the corresponding sums of products. -/
lemma germ_sum {ι : Type} {F : Filter ι} {r : ℕ}
    (t : ι → ℂ) (u v w : Fin r → ι → ℂ) :
    (Germ.coeRingHom F t =
      ∑ l, Germ.coeRingHom F (u l) * Germ.coeRingHom F (v l) * Germ.coeRingHom F (w l)) ↔
    ∀ᶠ s in F, t s = ∑ l, u l s * v l s * w l s := by
  simp only [← map_mul, ← map_sum]
  change ((t : Germ F ℂ) = ((∑ l, u l * v l * w l : ι → ℂ) : Germ F ℂ)) ↔ _
  rw [Germ.coe_eq]
  simp only [EventuallyEq, Finset.sum_apply, Pi.mul_apply]

lemma eventual_upper {ι : Type} {F : Filter ι} (σ : ι → ℂ → ℂ)
    (φ : ℂ →+* Germ F ℂ) (e : ∀ x, φ x = Germ.coeRingHom F (fun s => σ s x))
    {a b c : ℕ} (T : Tensor3 a b c) :
    ∀ᶠ s in F, rank (image3 (σ s) T) ≤ rank T := by
  obtain ⟨u,v,w,h⟩ := decomp T
  have H : ∀ᶠ s in F, ∀ i j k, σ s (T i j k) =
      ∑ l, σ s (u l i) * σ s (v l j) * σ s (w l k) := by
    simp only [eventually_all]
    intro i j k
    apply (germ_sum (F := F) (fun s => σ s (T i j k)) (fun l s => σ s (u l i))
      (fun l s => σ s (v l j)) (fun l s => σ s (w l k))).mp
    have H := congrArg φ (h i j k)
    simp only [map_sum, map_mul] at H
    simpa only [e] using H
  filter_upwards [H] with s hs
  exact bound _ (fun l i => σ s (u l i)) (fun l j => σ s (v l j))
    (fun l k => σ s (w l k)) hs

lemma frequent_bound {ι : Type} {F : Filter ι} [F.NeBot] (σ : ι → ℂ → ℂ)
    (φ : ℂ →+* Germ F ℂ) (e : ∀ x, φ x = Germ.coeRingHom F (fun s => σ s x))
    {a b c r : ℕ} (T : Tensor3 a b c)
    (h : ∀ᶠ s in F, rank (image3 (σ s) T) = r) : rank T ≤ r := by
  classical
  have aux : ∀ s, ∃ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ)
      (w : Fin r → Fin c → ℂ), rank (image3 (σ s) T) = r →
      ∀ i j k, σ s (T i j k) = ∑ l, u l i * v l j * w l k := by
    intro s
    by_cases he : rank (image3 (σ s) T) = r
    · have hd := decomp (image3 (σ s) T)
      rw [he] at hd
      obtain ⟨u,v,w,hh⟩ := hd
      exact ⟨u,v,w,fun _ => hh⟩
    · exact ⟨0,0,0,fun H => (he H).elim⟩
  choose u v w hw using aux
  apply down φ T (fun l i => Germ.coeRingHom F (fun s => u s l i))
    (fun l j => Germ.coeRingHom F (fun s => v s l j))
    (fun l k => Germ.coeRingHom F (fun s => w s l k))
  intro i j k
  rw [e]
  apply (germ_sum (F := F) (fun s => σ s (T i j k)) (fun l s => u s l i)
    (fun l s => v s l j) (fun l s => w s l k)).mpr
  exact h.mono fun s hs => hw s hs i j k

/-- An exact homomorphism into germs for any finer filter. -/
lemma as_germs {ι : Type} {L : Filter ι} (σ : ι → ℂ → ℂ)
    (h0 : ∀ᶠ s in L, σ s 0 = 0) (h1 : ∀ᶠ s in L, σ s 1 = 1)
    (ha : ∀ x y, ∀ᶠ s in L, σ s (x + y) = σ s x + σ s y)
    (hm : ∀ x y, ∀ᶠ s in L, σ s (x * y) = σ s x * σ s y)
    (F : Filter ι) (hF : F ≤ L) :
    ∃ φ : ℂ →+* Germ F ℂ, ∀ x, φ x = Germ.coeRingHom F (fun s => σ s x) := by
  refine ⟨{ toFun := fun x => Germ.coeRingHom F (fun s => σ s x)
            map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ }, fun _ => rfl⟩
  · exact Germ.coe_eq.mpr (show (fun s => σ s 1) =ᶠ[F] (1 : ι → ℂ) from h1.filter_mono hF)
  · intro x y
    exact Germ.coe_eq.mpr (show (fun s => σ s (x * y)) =ᶠ[F]
      (fun s => σ s x * σ s y) from (hm x y).filter_mono hF)
  · exact Germ.coe_eq.mpr (show (fun s => σ s 0) =ᶠ[F] (0 : ι → ℂ) from h0.filter_mono hF)
  · intro x y
    exact Germ.coe_eq.mpr (show (fun s => σ s (x + y)) =ᶠ[F]
      (fun s => σ s x + σ s y) from (ha x y).filter_mono hF)

lemma rank_stable {ι : Type} {L : Filter ι} (σ : ι → ℂ → ℂ)
    (hg : ∀ F : Filter ι, F ≤ L →
      ∃ φ : ℂ →+* Germ F ℂ, ∀ x, φ x = Germ.coeRingHom F (fun s => σ s x))
    {a b c : ℕ} (T : Tensor3 a b c) :
    ∀ᶠ s in L, rank (image3 (σ s) T) = rank T := by
  obtain ⟨φ,e⟩ := hg L le_rfl
  have lower : ∀ᶠ s in L, rank T ≤ rank (image3 (σ s) T) := by
    by_contra hn
    have hf : ∃ᶠ s in L, ∃ r : Fin (rank T), rank (image3 (σ s) T) = r.val :=
      (not_eventually.mp hn).mono (fun s hs => ⟨⟨_, lt_of_not_ge hs⟩, rfl⟩)
    obtain ⟨r,hr⟩ := frequently_exists.mp hf
    let S := {s | rank (image3 (σ s) T) = r.val}
    let F := L ⊓ Filter.principal S
    have hF : F.NeBot := frequently_iff_neBot.mp hr
    have h : ∀ᶠ s in F, rank (image3 (σ s) T) = r.val :=
      (eventually_mem_principal S).filter_mono inf_le_right
    obtain ⟨ψ,eψ⟩ := hg F inf_le_left
    exact (not_le_of_gt r.isLt) (frequent_bound σ ψ eψ T h)
  filter_upwards [eventual_upper σ φ e T, lower] with s hu hl
  exact le_antisymm hu hl

lemma image_dsum {a b c d e f : ℕ} (z : ℂ → ℂ) (hz : z 0 = 0)
    (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    image3 z (dsum X Y) = dsum (image3 z X) (image3 z Y) := by
  funext i j k
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> cases k using Fin.addCases <;>
    simp [image3, dsum, hz]

lemma simultaneous {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    ∃ (A : Tensor3 a b c) (B : Tensor3 d e f),
      (∀ i j k, IsAlgebraic ℚ (A i j k)) ∧ (∀ i j k, IsAlgebraic ℚ (B i j k)) ∧
      rank A = rank X ∧ rank B = rank Y ∧ rank (dsum A B) = rank (dsum X Y) := by
  classical
  obtain ⟨σ,halg,h0,h1,ha,hm⟩ := spec_family
  have hg := as_germs σ h0 h1 ha hm
  obtain ⟨s,hs,hX,hY,hD⟩ := (h0.and ((rank_stable σ hg X).and
    ((rank_stable σ hg Y).and (rank_stable σ hg (dsum X Y))))).exists
  rw [image_dsum (σ s) hs] at hD
  exact ⟨image3 (σ s) X, image3 (σ s) Y, fun _ _ _ => halg _ _, fun _ _ _ => halg _ _,
    hX, hY, hD⟩

end WeakSpec

theorem OMA.solution : OMA.R_mo_444412_R1.H1 := by
  intro a b c d e f X Y
  obtain ⟨A,B,ha,hb,hA,hB,hD⟩ := WeakSpec.simultaneous X Y
  exact ⟨A,B,ha,hb,hA,hB,hD.le⟩
end

/- ---------- TwoLeg ---------- -/
section
/-!
Two-leg elimination for three-tensor direct sums.
XIE JIN (@DrJinXIE), with OpenAI Codex.
A quantitative bound towards mo-444412.R1.H2.

Let D be the direct-sum rank. There are p,q with
p + q + rank Y ≤ D and rank X ≤ p(q+1).
In particular 4 rank X ≤ (D - rank Y + 1)^2.
One projection on the third leg is kept pure throughout.
-/

namespace TwoLeg

open OMA.S_mo_444412 OMA.R_mo_444412_R1

lemma pick {ι : Type} {a d : ℕ} (S : Finset ι) (x : ι → Fin a → ℂ) (y : ι → Fin d → ℂ) :
    ∃ (B : Finset ι) (L : (Fin a → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (c : ι → B → ℂ),
      B ⊆ S ∧ (∀ l ∈ B, L (x l) = - y l) ∧
      (∀ l ∈ S, ∀ i, x l i = ∑ p : B, c l p * x p i) := by
  classical
  obtain ⟨b, hb, -, hspan, hind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℂ x) (Set.empty_subset (S : Set ι))
  let B := (S.finite_toSet.subset hb).toFinset
  have hB : (B : Set ι) = b := Set.Finite.coe_toFinset _
  rw [← hB] at hb hspan hind
  let basis := Module.Basis.span hind.linearIndependent
  obtain ⟨L, hL⟩ := (basis.constr ℂ (fun p => - y p.val)).exists_extend
  have hcoeff : ∀ l ∈ S, ∃ u : B → ℂ, (∑ p : B, u p • x p) = x l := by
    intro l hl
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    refine Submodule.span_mono ?_ (hspan (Set.mem_image_of_mem x hl))
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  choose! c hc using hcoeff
  refine ⟨B, L, c, hb, ?_, ?_⟩
  · intro l hl
    let p : B := ⟨l, hl⟩
    have h := DFunLike.congr_fun hL (basis p)
    rw [Module.Basis.constr_basis] at h
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, basis,
      Module.Basis.coe_span_apply] using h
  · intro l hl i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hc l hl).symm i

/-- The first block contributes zero even after applying any linear map. -/
lemma push_zero {a d n : ℕ} (u : Fin n → Fin a → ℂ) (z : Fin n → ℂ)
    (h : ∀ t, ∑ l, u l t * z l = 0)
    (L : (Fin a → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (i : Fin d) :
    ∑ l, L (u l) i * z l = 0 := by
  have he : ∑ l, z l • u l = 0 := by
    funext t
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using h t
  have hp := congrArg L he
  rw [map_sum, map_zero] at hp
  simpa only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm]
    using congrFun hp i

/-- Restrict the last factor to the second block. The other two projections
may be arbitrary on the first block as long as they fix the second block. -/
lemma proj {a b c d e f n : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f)
    (u : Fin n → Fin (a + d) → ℂ) (v : Fin n → Fin (b + e) → ℂ)
    (w : Fin n → Fin (c + f) → ℂ)
    (h : ∀ i j k, dsum X Y i j k = ∑ l, u l i * v l j * w l k)
    (L : (Fin a → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (M : (Fin b → ℂ) →ₗ[ℂ] (Fin e → ℂ)) :
    ∀ i j k, Y i j k = ∑ l,
      (L (fun t => u l (Fin.castAdd d t)) i + u l (Fin.natAdd a i)) *
      (M (fun t => v l (Fin.castAdd e t)) j + v l (Fin.natAdd b j)) * w l (Fin.natAdd c k) := by
  intro i j k
  let x (l : Fin n) := L (fun t => u l (Fin.castAdd d t)) i + u l (Fin.natAdd a i)
  let z (l : Fin n) := w l (Fin.natAdd c k)
  have hx (t : Fin (b + e)) :
      ∑ l, x l * v l t * z l = dsum X Y (Fin.natAdd a i) t (Fin.natAdd c k) := by
    have hz := push_zero (fun l s => u l (Fin.castAdd d s)) (fun l => v l t * z l)
      (fun s => by
        have ht : dsum X Y (Fin.castAdd d s) t (Fin.natAdd c k) = 0 := by
          cases t using Fin.addCases <;> simp [dsum]
        rw [h] at ht
        simpa only [z, mul_assoc] using ht) L i
    simp only [x, add_mul, mul_assoc, Finset.sum_add_distrib, hz, zero_add]
    simpa only [z, mul_assoc] using (h (Fin.natAdd a i) t (Fin.natAdd c k)).symm
  have hy := push_zero (fun l t => v l (Fin.castAdd e t)) (fun l => x l * z l)
    (fun t => by
      simpa [dsum, mul_assoc, mul_left_comm] using hx (Fin.castAdd e t)) M j
  change Y i j k = ∑ l, x l *
    (M (fun t => v l (Fin.castAdd e t)) j + v l (Fin.natAdd b j)) * z l
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  have hy' : ∑ l, x l * M (fun t => v l (Fin.castAdd e t)) j * z l = 0 := by
    simpa only [mul_assoc, mul_left_comm] using hy
  rw [hy', zero_add, hx]
  simp [dsum]

lemma finite_bound {a b c : ℕ} {ι : Type} [Fintype ι] (T : Tensor3 a b c)
    (u : ι → Fin a → ℂ) (v : ι → Fin b → ℂ) (w : ι → Fin c → ℂ)
    (h : ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k) : rank T ≤ Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  refine bound T (u ∘ e) (v ∘ e) (w ∘ e) ?_
  intro i j k
  rw [h]
  exact (e.sum_comp fun l => u l i * v l j * w l k).symm

lemma set_bound {a b c : ℕ} {ι : Type} (T : Tensor3 a b c)
    (S : Finset ι) (u : ι → Fin a → ℂ) (v : ι → Fin b → ℂ) (w : ι → Fin c → ℂ)
    (h : ∀ i j k, T i j k = ∑ l ∈ S, u l i * v l j * w l k) : rank T ≤ S.card := by
  rw [← Fintype.card_coe]
  refine finite_bound T (fun l : S => u l) (fun l => v l) (fun l => w l) ?_
  intro i j k
  rw [h]
  exact (Finset.sum_attach S (fun l => u l i * v l j * w l k)).symm

/-- Re-expand two factors over their chosen spanning families. -/
lemma product_bound {a b c : ℕ} {ι : Type} (S A B : Finset ι)
    (x : ι → Fin a → ℂ) (y : ι → Fin b → ℂ) (z : ι → Fin c → ℂ)
    (α : ι → A → ℂ) (β : ι → B → ℂ)
    (hx : ∀ l ∈ S, ∀ i, x l i = ∑ p : A, α l p * x p i)
    (hy : ∀ l ∈ S, ∀ j, y l j = ∑ q : B, β l q * y q j) :
    rank (fun i j k => ∑ l ∈ S, x l i * y l j * z l k) ≤ A.card * B.card := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_prod]
  refine finite_bound _ (fun t : A × B => x t.1) (fun t => y t.2)
    (fun t k => ∑ l ∈ S, α l t.1 * β l t.2 * z l k) ?_
  intro i j k
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  refine Finset.sum_congr rfl ?_
  intro l hl
  rw [hx l hl, hy l hl, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The first two projections can eliminate disjoint families of terms.
The third projection annihilates the entire first block. -/
theorem two_leg {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    ∃ p q : ℕ, p + q + rank Y ≤ rank (dsum X Y) ∧ rank X ≤ p * (q + 1) := by
  classical
  let n := rank (dsum X Y)
  obtain ⟨u, v, w, h⟩ := decomp (dsum X Y)
  let x (l : Fin n) (i : Fin a) := u l (Fin.castAdd d i)
  let y (l : Fin n) (j : Fin b) := v l (Fin.castAdd e j)
  let z (l : Fin n) (k : Fin c) := w l (Fin.castAdd f k)
  let x' (l : Fin n) (i : Fin d) := u l (Fin.natAdd a i)
  let y' (l : Fin n) (j : Fin e) := v l (Fin.natAdd b j)
  let z' (l : Fin n) (k : Fin f) := w l (Fin.natAdd c k)
  obtain ⟨A, L, α, hA, hL, hx⟩ := pick Finset.univ x x'
  let S := Finset.univ \ A
  obtain ⟨B, M, β, hB, hM, hy⟩ := pick S y y'
  refine ⟨A.card, B.card, ?_, ?_⟩
  · let U (l : Fin n) (i : Fin d) := L (x l) i + x' l i
    let V (l : Fin n) (j : Fin e) := M (y l) j + y' l j
    have hY : rank Y ≤ (S \ B).card := by
      refine set_bound Y (S \ B) U V z' ?_
      intro i j k
      have hp : Y i j k = ∑ l, U l i * V l j * z' l k := proj X Y u v w h L M i j k
      rw [hp]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l hl he
      by_cases hla : l ∈ A
      · simp [U, hL l hla]
      · have hlb : l ∈ B := by
          by_contra hb
          exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hl, hla⟩, hb⟩)
        simp [V, hM l hlb]
    have hs : S.card + A.card = rank (dsum X Y) := by
      rw [show S = Finset.univ \ A from rfl, Finset.card_sdiff_add_card_eq_card hA,
        Finset.card_univ, Fintype.card_fin]
    have hd := Finset.card_sdiff_add_card_eq_card hB
    omega
  · let T (P : Finset (Fin n)) : Tensor3 a b c :=
      fun i j k => ∑ l ∈ P, x l i * y l j * z l k
    have hX : X = T S + T A := by
      funext i j k
      change X i j k = (∑ l ∈ S, x l i * y l j * z l k) + ∑ l ∈ A, x l i * y l j * z l k
      unfold S
      rw [Finset.sum_sdiff hA]
      simpa [dsum, x, y, z] using h (Fin.castAdd d i) (Fin.castAdd e j) (Fin.castAdd f k)
    have hT : rank (T S) ≤ A.card * B.card :=
      product_bound S A B x y z α β (fun l _ => hx l (Finset.mem_univ _)) hy
    have hU : rank (T A) ≤ A.card := set_bound _ A x y z (fun _ _ _ => rfl)
    rw [hX, Nat.mul_add, Nat.mul_one]
    exact (rank_add (T S) (T A)).trans (Nat.add_le_add hT hU)

/-- A dimension-free lower bound with a square-root gain over rank Y. -/
theorem square_bound {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    4 * rank X ≤ (rank (dsum X Y) - rank Y + 1) ^ 2 := by
  obtain ⟨p,q,hp,hq⟩ := two_leg X Y
  have h : p + (q + 1) ≤ rank (dsum X Y) - rank Y + 1 := by omega
  calc
    4 * rank X ≤ 4 * (p * (q + 1)) := Nat.mul_le_mul_left _ hq
    _ ≤ (p + (q + 1)) ^ 2 := by
      have hsq := sq_nonneg ((p : ℤ) - ((q : ℤ) + 1))
      zify
      nlinarith
    _ ≤ _ := Nat.pow_le_pow_left h _

/-- A uniform gain for all complex tensors up to the specified rank cap.
The constant depends on B, so this alone does not establish H2. -/
theorem bounded_gain (B : ℕ) (hB : 0 < B)
    {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f)
    (he : rank X = rank Y) (hcap : rank X ≤ B ^ 2) :
    (1 + 1 / (B : ℝ)) * (rank X : ℝ) ≤ rank (dsum X Y) := by
  let s := rank (dsum X Y) - rank Y
  have h1 : 4 * rank X ≤ (s + 1) ^ 2 := square_bound X Y
  have h2 : rank X ≤ s ^ 2 := by
    by_cases hz : s = 0
    · rw [hz] at h1 ⊢
      norm_num at h1 ⊢
      omega
    have h3 : s + 1 ≤ 2 * s := by omega
    have h4 := Nat.pow_le_pow_left h3 2
    nlinarith only [h1,h4]
  have h3 : rank X ≤ B * s := by
    rcases le_total s B with hs | hs
    · rw [sq] at h2
      exact h2.trans (Nat.mul_le_mul_right s hs)
    · rw [sq] at hcap
      exact hcap.trans (Nat.mul_le_mul_left B hs)
  have hy : rank Y ≤ rank (dsum X Y) := (le_max_right _ _).trans (rank_max X Y)
  have hs : s + rank X = rank (dsum X Y) := by unfold s; omega
  have hr : (rank X : ℝ) ≤ B * (s : ℝ) := by exact_mod_cast h3
  have hh : (s : ℝ) + rank X = rank (dsum X Y) := by exact_mod_cast hs
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  rw [← hh, add_mul, one_mul, div_mul_eq_mul_div, one_mul, add_comm]
  exact add_le_add_left ((div_le_iff₀ hb).mpr (by rwa [mul_comm])) _

/-- For a bounded first rank, no genericity assumption on either input is needed. -/
theorem small_gain {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f)
    (hx : rank X ≤ 199 ^ 2) :
    rank X + 100 * rank Y ≤ 100 * rank (dsum X Y) ∧
    101 * (rank X + rank Y) ≤ 201 * rank (dsum X Y) := by
  have h := square_bound X Y
  have H := rank_max X Y
  let s := rank (dsum X Y) - rank Y
  have hs : rank X ≤ 100 * s := by
    by_cases h0 : s = 0
    · change 4 * rank X ≤ (s + 1)^2 at h
      rw [h0] at h
      norm_num at h
      omega
    by_cases ht : s ≤ 397
    · change 4 * rank X ≤ (s + 1)^2 at h
      have : 1 ≤ s := by omega
      nlinarith only [h, Nat.mul_le_mul_left s ht, this]
    · norm_num at hx
      omega
  unfold s at hs
  omega

end TwoLeg
end

/- ---------- Aggregate ---------- -/
section
/-!
A rank upper bound by simultaneous aggregation and cancellation.
The third mode of the second tensor is shared across all blocks.
-/

namespace Aggregate

open OMA.S_mo_444412 OMA.R_mo_444412_R1

noncomputable section

variable {a b c t n h w : ℕ}

def X (x : Fin t → Fin n → Fin a → ℂ) : Tensor3 a n t :=
  fun p i j => x j i p

def Y (U : Fin t → Fin h → Fin b → ℂ) (V : Fin t → Fin h → Fin c → ℂ)
    (α β : Fin n → Fin h) (z : Fin t → Fin n → Fin w → ℂ) : Tensor3 b c w :=
  fun p q k => ∑ j, ∑ i, U j (α i) p * V j (β i) q * z j i k

def join (u : Fin a → ℂ) (v : Fin b → ℂ) : Fin (a + b) → ℂ :=
  Fin.addCases (motive := fun _ => ℂ) u v

def unitVec (i : Fin n) : Fin n → ℂ := fun j => if i = j then 1 else 0

def cp (u : Fin t → Fin n → Fin a → ℂ) (v : Fin t → Fin n → Fin b → ℂ)
    (z : Fin t → Fin n → Fin c → ℂ) : Tensor3 a b c :=
  fun p q k => ∑ j, ∑ i, u j i p * v j i q * z j i k

lemma cp_le (u : Fin t → Fin n → Fin a → ℂ) (v : Fin t → Fin n → Fin b → ℂ)
    (z : Fin t → Fin n → Fin c → ℂ) : rank (cp u v z) ≤ t * n := by
  let e := (Fintype.equivFin (Fin t × Fin n)).symm
  rw [show t * n = Fintype.card (Fin t × Fin n) by simp]
  refine bound _ (fun l => u (e l).1 (e l).2) (fun l => v (e l).1 (e l).2)
    (fun l => z (e l).1 (e l).2) ?_
  intro p q k
  rw [← Equiv.sum_comp e.symm]
  simp [cp, Fintype.sum_prod_type]

lemma sub_le (P Q : Tensor3 a b c) : rank (P - Q) ≤ rank P + rank Q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Q]
  exact (rank_add _ _).trans (Nat.add_le_add_left (scale_le _ _) _)

lemma collect_left (α : Fin n → Fin h) (f : Fin h → ℂ) (g : Fin n → ℂ) :
    ∑ l, f l * (∑ i, if α i = l then g i else 0) = ∑ i, f (α i) * g i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

lemma collect_right (α : Fin n → Fin h) (f : Fin h → ℂ) (g : Fin n → ℂ) :
    ∑ l, (∑ i, if α i = l then g i else 0) * f l = ∑ i, g i * f (α i) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

set_option maxHeartbeats 1200000 in
theorem aggregate (x : Fin t → Fin n → Fin a → ℂ)
    (U : Fin t → Fin h → Fin b → ℂ) (V : Fin t → Fin h → Fin c → ℂ)
    (α β : Fin n → Fin h) (z : Fin t → Fin n → Fin w → ℂ) :
    rank (dsum (X x) (Y U V α β z)) ≤ n*t + a*w + n*w + 2*t*h := by
  let u (j : Fin t) (i : Fin n) := join (x j i) (U j (α i))
  let v (j : Fin t) (i : Fin n) := join (unitVec i) (V j (β i))
  let P := cp u v (fun j i => join (unitVec j) (z j i))
  let Q : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun i k p => ∑ j, u j i p * z j i k)
      (fun i _ => join (unitVec i) 0) (fun _ k => join 0 (unitVec k))
  let R : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun p _ => join (unitVec p) 0)
      (fun p k => join 0 (fun q => ∑ j, ∑ i, x j i p * V j (β i) q * z j i k))
      (fun _ k => join 0 (unitVec k))
  let S : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun j l => join 0 (U j l))
      (fun j l q => ∑ i, if α i = l then v j i q else 0)
      (fun j _ => join (unitVec j) 0)
  let T : Tensor3 (a+b) (n+c) (t+w) :=
    cp (fun j l => join (fun p => ∑ i, if β i = l then x j i p else 0) 0)
      (fun j l => join 0 (V j l)) (fun j _ => join (unitVec j) 0)
  have he : dsum (X x) (Y U V α β z) = P - Q - R - S - T := by
    funext p q k
    cases p using Fin.addCases <;> cases q using Fin.addCases <;> cases k using Fin.addCases <;>
      simp [P, Q, R, S, T, cp, dsum, X, Y, u, v, join, unitVec, ite_mul, mul_ite,
        collect_left, collect_right]
  rw [he]
  have p₀ : rank P ≤ t*n := cp_le _ _ _
  have q₀ : rank Q ≤ n*w := cp_le _ _ _
  have r₀ : rank R ≤ a*w := cp_le _ _ _
  have s₀ : rank S ≤ t*h := cp_le _ _ _
  have t₀ : rank T ≤ t*h := cp_le _ _ _
  have h₁ := sub_le P Q
  have h₂ := sub_le (P - Q) R
  have h₃ := sub_le (P - Q - R) S
  have h₄ := sub_le (P - Q - R - S) T
  rw [Nat.mul_comm n t, Nat.mul_assoc 2 t h]
  omega

end
end Aggregate
end

/- ---------- Rectangle ---------- -/
section
/-!
The number of free parameters in a rank decomposition bounds
the number of algebraically independent entries.
-/

namespace Rectangle

open Cardinal OMA.S_mo_444412 OMA.R_mo_444412_R1

theorem independent (I : Type) [Fintype I] :
    ∃ y : I → ℂ, AlgebraicIndependent ℚ y := by
  classical
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' ℚ ℂ
  have hn : Nonempty ι := by
    by_contra! h
    have : Algebra.IsAlgebraic ℚ ℂ := hv.isEmpty_iff_isAlgebraic.mp h
    have hl := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
    rw [mk_complex, max_eq_right (mk_le_aleph0 (α := ℚ))] at hl
    exact aleph0_lt_continuum.not_ge hl
  have hi : Infinite ι := by
    constructor
    intro hf
    have he := hv.lift_cardinalMk_eq_max_lift
    simp only [lift_id, mk_complex] at he
    have hl : (#ℚ ⊔ #ι) ⊔ ℵ₀ ≤ ℵ₀ :=
      sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl
    exact aleph0_lt_continuum.not_ge (he.le.trans hl)
  let f (i : I) := Infinite.natEmbedding ι (Fintype.equivFin I i).val
  have hf : Function.Injective f := by
    intro i j h
    exact (Fintype.equivFin I).injective (Fin.ext ((Infinite.natEmbedding ι).injective h))
  exact ⟨_, hv.1.comp _ hf⟩

theorem rectangle (a n t : ℕ) :
    ∃ x : Fin t → Fin n → Fin a → ℂ,
      a*n*t ≤ (a+n+t)*rank (Aggregate.X x) := by
  classical
  let I := Fin t × Fin n × Fin a
  obtain ⟨y, hy⟩ := independent I
  let x (j : Fin t) (i : Fin n) (p : Fin a) := y (j,i,p)
  refine ⟨x, ?_⟩
  let r := rank (Aggregate.X x)
  obtain ⟨u,v,z,hd⟩ := decomp (Aggregate.X x)
  let J := (Fin a ⊕ Fin n ⊕ Fin t) × Fin r
  let value : J → ℂ := fun e =>
    Sum.elim (u e.2) (Sum.elim (v e.2) (z e.2)) e.1
  let pol : I → MvPolynomial J ℚ := fun e => ∑ l : Fin r,
    MvPolynomial.X (Sum.inl e.2.2, l) *
    MvPolynomial.X (Sum.inr (Sum.inl e.2.1), l) *
    MvPolynomial.X (Sum.inr (Sum.inr e.1), l)
  have he : (MvPolynomial.aeval value : MvPolynomial J ℚ →ₐ[ℚ] ℂ) ∘ pol = y := by
    funext e
    simp only [Function.comp_apply, pol, map_sum, map_mul, MvPolynomial.aeval_X]
    exact (hd e.2.2 e.2.1 e.1).symm
  have hp : AlgebraicIndependent ℚ pol :=
    AlgebraicIndependent.of_comp (MvPolynomial.aeval value) (he.symm ▸ hy)
  have hc := hp.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype,
    Cardinal.mk_fintype] at hc
  have hh : Fintype.card I ≤ Fintype.card J := by exact_mod_cast hc
  simpa [I, J, r, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_assoc] using hh

end Rectangle
end

/- ---------- RatioTest ---------- -/
section
/-!
Numerical and logical end of the proposed disproof of mo-444412.
The infinitude of witnesses is a hypothesis. No appeal to the proof of the upstream main.
XIE JIN, with OpenAI Codex. Local research draft.
-/

namespace RatioTest
open OMA.S_mo_444412

/-- k can be taken arbitrarily large. N is the number of shared terms. -/
def Witnesses : Prop :=
  ∀ k₀ : ℕ, ∃ (k N a b c d e f : ℕ) (X : Tensor3 a b c) (Y : Tensor3 d e f),
    k₀ ≤ k ∧ 0 < N ∧
    k * N ≤ k * rank X + 2 * N ∧
    k * N ≤ k * rank Y + N ∧
    k * rank (dsum X Y) ≤ k * N + 2 * N

lemma incompatible (k N m u D ε : ℝ) (hN : 0 < N) (he : 0 < ε)
    (hk : 4 ≤ k) (hbig : 4 < ε * k)
    (hm : k * N ≤ k * m + 2*N) (hu : k * N ≤ k * u + N)
    (hD : k * D ≤ k * N + 2*N) (h : (1/2 + ε) * (m + u) ≤ D) : False := by
  have hk' : 0 ≤ k := by linarith only [hk]
  have ha : k*N ≤ k*(m+u) := by
    nlinarith only [hm,hu,mul_le_mul_of_nonneg_right hk hN.le,hN]
  have hb : 4*N < ε*(k*(m+u)) := by
    calc
      4*N < (ε*k)*N := mul_lt_mul_of_pos_right hbig hN
      _ = ε*(k*N) := by ring
      _ ≤ ε*(k*(m+u)) := mul_le_mul_of_nonneg_left ha he.le
  linarith only [mul_le_mul_of_nonneg_left h hk', hD, hb, hm, hu, hN]

theorem negative (hw : Witnesses) : ¬ (OMA.S_mo_444412.weakStatement) := by
  rintro ⟨ε, he, h⟩
  obtain ⟨b, hb⟩ := exists_nat_gt (4 / ε)
  obtain ⟨k,N,a₁,b₁,c₁,a₂,b₂,c₂,X,Y,hk,hN,hm,hu,hD⟩ := hw (max 4 b)
  have h4 : 4 ≤ k := (le_max_left _ _).trans hk
  have hbk : b ≤ k := (le_max_right _ _).trans hk
  have hlarge : 4 < ε * (k : ℝ) := by
    rw [mul_comm]
    apply (div_lt_iff₀ he).mp
    exact hb.trans_le (by exact_mod_cast hbk)
  apply incompatible k N (rank X) (rank Y) (rank (dsum X Y)) ε
    (by exact_mod_cast hN) he (by exact_mod_cast h4) hlarge
    _ _ _ (h a₁ b₁ c₁ a₂ b₂ c₂ X Y)
  · exact_mod_cast hm
  · exact_mod_cast hu
  · exact_mod_cast hD

end RatioTest
end

/- ---------- BlockTest ---------- -/
section
/-!
The remaining hypothesis concerns individual ranks only.
Its mathematical argument is in the accompanying research draft.
-/

open OMA.S_mo_444412
namespace BlockTest

/-- There exist arbitrarily large k and two high-rank arrays in the formats of
the aggregation lemma. The fourth inequality is a dimension constraint only. -/
def IndividualBounds : Prop :=
  ∀ k₀ : ℕ, ∃ (k a t b c h w : ℕ)
    (x : Fin t → Fin t → Fin a → ℂ)
    (U : Fin t → Fin h → Fin b → ℂ)
    (V : Fin t → Fin h → Fin c → ℂ)
    (α β : Fin t → Fin h) (z : Fin t → Fin t → Fin w → ℂ),
    k₀ ≤ k ∧ 0 < t ∧ h*h = t ∧
    k * (a*w + t*w + 2*t*h) ≤ 2 * (t*t) ∧
    k * (t*t) ≤ k * rank (Aggregate.X x) + 2 * (t*t) ∧
    k * (t*t) ≤ k * rank (Aggregate.Y U V α β z) + t*t

theorem witnesses (hb : IndividualBounds) : RatioTest.Witnesses := by
  intro k₀
  obtain ⟨k,a,t,b,c,h,w,x,U,V,α,β,z,hk,ht,_,hs,hX,hY⟩ := hb k₀
  refine ⟨k,t*t,a,t,t,b,c,w,Aggregate.X x,Aggregate.Y U V α β z,hk,
    Nat.mul_pos ht ht,hX,hY,?_⟩
  have hagg := Nat.mul_le_mul_left k (Aggregate.aggregate x U V α β z)
  rw [show t*t+a*w+t*w+2*t*h = t*t+(a*w+t*w+2*t*h) by omega, Nat.mul_add] at hagg
  exact hagg.trans (Nat.add_le_add_left hs _)

/-- Conditional refutation of the exact upstream statement. -/
theorem reduction (hb : IndividualBounds) : ¬ (OMA.S_mo_444412.weakStatement) :=
  RatioTest.negative (witnesses hb)

end BlockTest
end

/- ---------- SingleBlock ---------- -/
section
/-!
Separation of the lower-bound questions. The block assumption mentions a single
ordinary CP rank and no direct sum. Parameter selection uses no limits in Lean.
-/
namespace SingleBlock
open OMA.S_mo_444412

def RectangleBound : Prop :=
  ∀ a n t : ℕ, ∃ x : Fin t → Fin n → Fin a → ℂ,
    a*n*t ≤ (a+n+t)*rank (Aggregate.X x)

def BlockBound : Prop :=
  ∀ k₀ : ℕ, ∃ (k t b c h w : ℕ)
    (U : Fin t → Fin h → Fin b → ℂ)
    (V : Fin t → Fin h → Fin c → ℂ)
    (α β : Fin t → Fin h) (z : Fin t → Fin t → Fin w → ℂ),
    k₀ ≤ k ∧ 2 ≤ k ∧ 0 < t ∧ h*h = t ∧ k*k*w = t ∧ 4*k ≤ h ∧
    k * (t*t) ≤ k * rank (Aggregate.Y U V α β z) + t*t

theorem dimensions {k t h w : ℕ} (hk : 2 ≤ k) (he : h*h=t) (hw : k*k*w=t)
    (hh : 4*k ≤ h) :
    k*((k*t)*w+t*w+2*t*h) ≤ 2*(t*t) := by
  have he1 : k*(k*t*w) = t*t := by
    calc
      _ = k*k*w*t := by ring
      _ = _ := by rw [hw]
  have he2 : 2*(k*(t*w)) ≤ t*t := by
    calc
      _ ≤ k*(k*(t*w)) := Nat.mul_le_mul_right _ hk
      _ = _ := by simpa only [← Nat.mul_assoc] using he1
  have he3 : 2*(k*(2*t*h)) ≤ t*t := by
    calc
      _ = (4*k)*h*t := by ring
      _ ≤ h*h*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
      _ = _ := by rw [he]
  rw [Nat.mul_add, Nat.mul_add, he1]
  omega

lemma first_bound {k t m : ℕ} (ht : 0 < t)
    (hb : k*t*t*t ≤ (k*t+t+t)*m) : k*(t*t) ≤ k*m+2*(t*t) := by
  have h : k*(t*t) ≤ k*m+2*m := by
    refine Nat.le_of_mul_le_mul_right ?_ ht
    linarith only [hb]
  rcases le_total m (t*t) with h1|h1
  · omega
  · exact (Nat.mul_le_mul_left k h1).trans (Nat.le_add_right _ _)

theorem together (hr : RectangleBound) (hy : BlockBound) : BlockTest.IndividualBounds := by
  intro k₀
  obtain ⟨k,t,b,c,h,w,U,V,α,β,z,hk,h2,ht,he,hw,hh,hu⟩ := hy k₀
  obtain ⟨x,hx⟩ := hr (k*t) t t
  exact ⟨k,k*t,t,b,c,h,w,x,U,V,α,β,z,hk,ht,he,
    dimensions h2 he hw hh, first_bound ht hx,hu⟩

theorem negative (hr : RectangleBound) (hy : BlockBound) :
    ¬ (OMA.S_mo_444412.weakStatement) :=
  BlockTest.reduction (together hr hy)

end SingleBlock
end

/- ---------- PriceCheck ---------- -/
section
/-!
Numeric checks for the two-cut argument. These are implications of the price
comparison and the covering estimate, not a construction of a spectral point.
-/

namespace PriceCheck

theorem triangle : (420 : ℝ) * (238/100) < 1000 := by norm_num

theorem norm_lower : (108275:ℝ)/100 < Real.sqrt (420^2 + 998^2) := by
  have h : (0:ℝ) ≤ 420^2 + 998^2 := by norm_num
  by_contra! hx
  have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [Real.sq_sqrt h] at hc
  norm_num at hc

/-- s = log₂ k, l = log₂ R, with eta = 1/5000 and summation overhead ≤ 8. -/
theorem strict_gap (s l : ℝ) (hs : 100000 ≤ s)
    (price : 2*3258*s ≤
      2*(1/5000)*l + 2*3258*s - 2*(1/5000)*s*(Real.sqrt (420^2+998^2)+920)
        + (1/5000)^2*3258*s + 8) :
    2002*s < l := by
  have hz : 0 < s := by linarith
  linarith only [price, hs, mul_lt_mul_of_pos_right norm_lower hz]

/-- k² N ≤ rho ≤ N (2 + log M) / d, after multiplying through by d.
Here L is the real natural logarithm of the dimension M. -/
theorem cover_loss (k N r d L : ℝ) (hk : 0 < k) (hN : 0 < N)
    (hd : N-r ≤ N*d) (hg : 2+L ≤ k)
    (cover : k^2*N*d ≤ N*(2+L)) : k*N ≤ k*r+N := by
  have h : k^2*(N-r) ≤ N*k := by
    calc
      _ ≤ k^2*(N*d) := mul_le_mul_of_nonneg_left hd (sq_nonneg k)
      _ = k^2*N*d := by ring
      _ ≤ _ := cover.trans (mul_le_mul_of_nonneg_left hg hN.le)
  apply le_of_mul_le_mul_left _ hk
  linarith only [h]

end PriceCheck
end

/- ---------- GeoBase ---------- -/
section
/-! Coordinates for the sparse array, and the two ordinary matrix cuts. -/
namespace Geo
abbrev Side (t h : ℕ) := Fin t × Fin h
abbrev Key (t h w : ℕ) := Fin t × Fin h × Fin h × Fin w
def entry {t h w : ℕ} (i : Key t h w) (a b : Side t h) (c : Fin w) : ℂ :=
  if i = (a.1,a.2,b.2,c) ∧ a.1=b.1 then 1 else 0

def Covers (t h w r : ℕ) : Prop :=
  ∃ (E F : Fin r → Side t h → Fin w → ℂ)
    (P Q : Key t h w → Fin r → Side t h → ℂ),
    ∀ i a b c, entry i a b c = (∑ l, P i l a * E l b c) + ∑ l, Q i l b * F l a c

abbrev Space (t h w : ℕ) := Key t h w → ℂ
def expand {t h w : ℕ} (v : Space t h w) (a b : Side t h) (c : Fin w) : ℂ :=
  if a.1 = b.1 then v (a.1,a.2,b.2,c) else 0

def Captured {t h w r : ℕ} (E F : Fin r → Side t h → Fin w → ℂ)
    (v : Space t h w) : Prop :=
  ∃ (p q : Fin r → Side t h → ℂ), ∀ a b c,
    expand v a b c = (∑ l, p l a * E l b c) + ∑ l, q l b * F l a c

end Geo
end

/- ---------- GeoRealize ---------- -/
section
namespace Geo

lemma realize (t h w : ℕ) (he : h*h=t) (v : Space t h w) :
    ∃ (b c : ℕ) (U : Fin t → Fin h → Fin b → ℂ) (V : Fin t → Fin h → Fin c → ℂ)
      (α β : Fin t → Fin h) (z : Fin t → Fin t → Fin w → ℂ)
      (i : Side t h → Fin b) (j : Side t h → Fin c),
      ∀ p q k, Aggregate.Y U V α β z (i p) (j q) k = expand v p q k := by
  let B := Fintype.equivFin (Side t h)
  let A : Fin t ≃ Fin h × Fin h := Fintype.equivOfCardEq (by simp [he])
  let U (j : Fin t) (x : Fin h) (a : Fin (Fintype.card (Side t h))) : ℂ :=
    if B (j,x) = a then 1 else 0
  refine ⟨_,_,U,U,fun l => (A l).1,fun l => (A l).2,
    fun j l k => v (j,(A l).1,(A l).2,k),B,B,?_⟩
  rintro ⟨j,x⟩ ⟨j',y⟩ k
  unfold Aggregate.Y
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single (A.symm (x,y))]
    · by_cases hj : j = j' <;> simp [U,expand,hj]
    · intro l _ hl
      have hne : ¬ ((A l).1 = x ∧ (A l).2 = y) := by
        rintro ⟨hu,hv⟩
        exact hl (A.eq_symm_apply.mpr (Prod.ext hu hv))
      by_cases hx : (A l).1 = x
      · have hy : (A l).2 ≠ y := fun hh => hne ⟨hx,hh⟩
        simp [U,hy]
      · simp [U,hx]
    · simp
  · intro j₁ _ hn
    apply Finset.sum_eq_zero
    intro l _
    simp [U,hn]
  · simp

end Geo
end

/- ---------- Derivatives ---------- -/
section
/-!
Coordinate derivations for finite, algebraically independent families of complex numbers.
-/

namespace Geo

open KaehlerDifferential

lemma extend_etale (S : Type) [CommRing S] [Algebra ℚ S] [Algebra S ℂ]
    [IsScalarTower ℚ S ℂ] [Algebra.FormallyEtale S ℂ] (d : Derivation ℚ S S) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ s, D (algebraMap S ℂ s) = algebraMap S ℂ (d s) := by
  let f := ((Algebra.linearMap S ℂ).comp d.liftKaehlerDifferential).liftBaseChange ℂ
  let e := tensorKaehlerEquivOfFormallyEtale ℚ S ℂ
  refine ⟨(f.comp e.symm.toLinearMap).compDer (KaehlerDifferential.D ℚ ℂ), ?_⟩
  intro s
  change f (e.symm (KaehlerDifferential.D ℚ ℂ (algebraMap S ℂ s))) = _
  simp only [e, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, f,
    LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Derivation.liftKaehlerDifferential_comp_D, Algebra.linearMap_apply]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma basis_deriv {ι : Type} [DecidableEq ι] {z : ι → ℂ}
    (hz : IsTranscendenceBasis ℚ z) (i : ι) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ j, D (z j) = if i = j then 1 else 0 := by
  let S := Algebra.adjoin ℚ (Set.range z)
  let K := IntermediateField.adjoin ℚ (Set.range z)
  have : Algebra.IsAlgebraic K ℂ := hz.isAlgebraic_field
  have : Algebra.FormallyEtale S K := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale K ℂ := .of_isSeparable _ _
  have : Algebra.FormallyEtale S ℂ := .comp _ K _
  let e := hz.1.aevalEquiv
  let d : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ) := MvPolynomial.pderiv i
  have hd : ∀ p, e p = 0 → e (d p) = 0 := by
    intro p hp
    rw [e.injective (hp.trans (map_zero e).symm), map_zero, map_zero]
  obtain ⟨D, hD⟩ := extend_etale S (Derivation.liftOfSurjective (f := e) e.surjective (d := d) hd)
  refine ⟨D, ?_⟩
  intro j
  have hx : algebraMap S ℂ (e (MvPolynomial.X j)) = z j := by
    rw [hz.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  rw [← hx, hD, Derivation.liftOfSurjective_apply]
  by_cases hij : i = j
  · subst j
    simp [d]
  · rw [ite_eq_right hij]
    simp only [d, MvPolynomial.pderiv_X_of_ne (Ne.symm hij), map_zero]

lemma independent_deriv (I : Type) [Fintype I] [DecidableEq I] :
    ∃ (z : I → ℂ) (D : I → Derivation ℚ ℂ ℂ),
      ∀ i j, D i (z j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨z, hz⟩ := Rectangle.independent I
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hz.to_subtype_range
  let g (i : I) : s := ⟨z i, hs ⟨i, rfl⟩⟩
  have hg : Function.Injective g := by
    intro i j h
    exact hz.injective (congrArg Subtype.val h)
  choose D hD using basis_deriv hb
  refine ⟨z, fun i => D (g i), ?_⟩
  intro i j
  simpa only [hg.eq_iff] using hD (g i) (g j)

end Geo
end

/- ---------- BlockDiff ---------- -/
section
/-!
Differentiate the coordinate equations of an exact decomposition. Vanishing
on the third factors imposes at most one linear condition per entry.
-/

namespace Geo

open OMA.S_mo_444412 OMA.R_mo_444412_R1

theorem differential {t h w r : ℕ} (s : Space t h w)
    (D : Key t h w → Derivation ℚ ℂ ℂ)
    (hD : ∀ i j, D i (s j) = if i = j then 1 else 0)
    (u v : Fin r → Side t h → ℂ) (z : Fin r → Fin w → ℂ)
    (hs : ∀ a b k, expand s a b k = ∑ l, u l a * v l b * z l k) :
    ∃ (K : Submodule ℂ (Space t h w)) (E F : Fin r → Side t h → Fin w → ℂ),
      t*h*h*w ≤ Module.finrank ℂ K + r*w ∧ ∀ x ∈ K, Captured E F x := by
  classical
  let T : Space t h w →ₗ[ℂ] Derivation ℚ ℂ ℂ :=
    { toFun := fun x => ∑ i, x i • D i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  have ht (x : Space t h w) (j : Key t h w) : T x (s j) = x j := by
    change Derivation.coeFnAddMonoidHom (∑ i, x i • D i) (s j) = x j
    rw [map_sum, Finset.sum_apply]
    simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, hD, mul_ite]
  let L : Space t h w →ₗ[ℂ] (Fin r × Fin w → ℂ) :=
    { toFun := fun x p => T x (z p.1 p.2)
      map_add' := by
        intro x y
        funext p
        simp
      map_smul' := by
        intro c x
        funext p
        simp [Derivation.smul_apply] }
  refine ⟨LinearMap.ker L, fun l b k => v l b * z l k, fun l a k => u l a * z l k, ?_, ?_⟩
  · have hdim := L.finrank_range_add_finrank_ker
    have hr := Submodule.finrank_le L.range
    rw [show Module.finrank ℂ (Space t h w) = t*h*h*w by
      simp [Space, Key, Nat.mul_assoc]] at hdim
    rw [show Module.finrank ℂ (Fin r × Fin w → ℂ) = r*w by
      simp] at hr
    omega
  · intro x hx
    have hk (l : Fin r) (k : Fin w) : T x (z l k) = 0 :=
      congrFun (LinearMap.mem_ker.mp hx) (l,k)
    refine ⟨fun l a => T x (u l a), fun l b => T x (v l b), ?_⟩
    intro a b k
    have he : T x (expand s a b k) = expand x a b k := by
      by_cases hab : a.1 = b.1 <;> simp [expand, hab, ht]
    rw [← he, hs, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Derivation.leibniz, smul_eq_mul, hk]
    ring

theorem generic_kernel (t h w : ℕ) (he : h*h=t) :
    ∃ (b c : ℕ) (U : Fin t → Fin h → Fin b → ℂ) (V : Fin t → Fin h → Fin c → ℂ)
      (α β : Fin t → Fin h) (z : Fin t → Fin t → Fin w → ℂ)
      (K : Submodule ℂ (Space t h w))
      (E F : Fin (rank (Aggregate.Y U V α β z)) → Side t h → Fin w → ℂ),
      t*t*w ≤ Module.finrank ℂ K + rank (Aggregate.Y U V α β z) * w ∧
      ∀ v ∈ K, Captured E F v := by
  obtain ⟨s, D, hD⟩ := independent_deriv (Key t h w)
  obtain ⟨b,c,U,V,α,β,z,i,j,hy⟩ := realize t h w he s
  obtain ⟨u,v,z',hd⟩ := decomp (Aggregate.Y U V α β z)
  obtain ⟨K,E,F,hk,hcap⟩ :=
    differential s D hD (fun l p => u l (i p)) (fun l q => v l (j q)) z'
      (fun p q k => (hy p q k).symm.trans (hd (i p) (j q) k))
  refine ⟨b,c,U,V,α,β,z,K,E,F,?_,hcap⟩
  rw [Nat.mul_assoc t h h, he] at hk
  exact hk

end Geo
end

/- ---------- Twirl ---------- -/
section
namespace Geo

open Module

variable {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

section

variable [FiniteDimensional ℂ V]

/-- A bounded integral supermodular score has a greatest maximizer. -/
lemma peak (f : Submodule ℂ V → ℤ) (b : ℤ) (hb : ∀ U, f U ≤ b)
    (hs : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W)) :
    ∃ U, (∀ W, f W ≤ f U) ∧ (∀ W, f W = f U → W ≤ U) := by
  obtain ⟨m, ⟨U, hu⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ U, f U = z)
    ⟨b, by rintro z ⟨U, rfl⟩; exact hb U⟩ ⟨_, ⊥, rfl⟩
  have hm' (W) : f W ≤ m := hm _ ⟨W, rfl⟩
  obtain ⟨n, ⟨W, hw, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ W, f W = m ∧ (finrank ℂ W : ℤ) = z)
    ⟨finrank ℂ V, by
      rintro _ ⟨W, _, rfl⟩
      exact_mod_cast W.finrank_le⟩ ⟨_, U, hu, rfl⟩
  refine ⟨W, fun Z => hw.symm ▸ hm' Z, ?_⟩
  intro Z hz
  have he : f (W ⊔ Z) = m := by
    have h₁ := hs W Z
    have h₂ := hm' (W ⊓ Z)
    have h₃ := hm' (W ⊔ Z)
    omega
  have he' := hmax _ ⟨W ⊔ Z, he, rfl⟩
  have hd : finrank ℂ ↥(W ⊔ Z) ≤ finrank ℂ W := by omega
  exact le_sup_right.trans (le_of_eq (Submodule.eq_of_le_of_finrank_le le_sup_left hd).symm)

lemma inf_super (U W T : Submodule ℂ V) :
    finrank ℂ ↥(U ⊓ T) + finrank ℂ ↥(W ⊓ T) ≤
      finrank ℂ ↥((U ⊔ W) ⊓ T) + finrank ℂ ↥((U ⊓ W) ⊓ T) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  apply Nat.add_le_add
  · exact Submodule.finrank_mono
      (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  · exact Submodule.finrank_mono
      (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right))

end

section

variable (ρ : G →* (V ≃ₗ[ℂ] V)) (K : Submodule ℂ V)

noncomputable def overlap (U : Submodule ℂ V) : ℕ :=
  ∑ g, finrank ℂ ↥(U ⊓ K.map (ρ g).toLinearMap)

lemma overlap_super [FiniteDimensional ℂ V] (U W : Submodule ℂ V) :
    overlap ρ K U + overlap ρ K W ≤ overlap ρ K (U ⊔ W) + overlap ρ K (U ⊓ W) := by
  unfold overlap
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => inf_super _ _ _

lemma overlap_move (U : Submodule ℂ V) (g : G) :
    overlap ρ K (U.map (ρ g).toLinearMap) = overlap ρ K U := by
  symm
  unfold overlap
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro h
  change finrank ℂ ↥(U ⊓ K.map (ρ h).toLinearMap) =
    finrank ℂ ↥(U.map (ρ g).toLinearMap ⊓ K.map (ρ (g * h)).toLinearMap)
  rw [← (ρ g).finrank_map_eq (U ⊓ K.map (ρ h).toLinearMap),
    Submodule.map_inf _ (ρ g).injective, ← Submodule.map_comp, map_mul]
  rfl

end

variable [FiniteDimensional ℂ V] (ρ : G →* (V ≃ₗ[ℂ] V)) (K : Submodule ℂ V)

/-- Intersections have at most the independent average dimension. -/
lemma overlap_bound
    (irr : ∀ U : Submodule ℂ V, (∀ g, U.map (ρ g).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (Z : Submodule ℂ V) :
    finrank ℂ V * overlap ρ K Z ≤ Fintype.card G * finrank ℂ K * finrank ℂ Z := by
  let N := finrank ℂ V
  let a := Fintype.card G * finrank ℂ K
  let f (U : Submodule ℂ V) : ℤ := (N : ℤ) * overlap ρ K U - (a : ℤ) * finrank ℂ U
  have hb (U : Submodule ℂ V) : f U ≤ (N : ℤ) * a := by
    have ho : overlap ρ K U ≤ a := by
      calc
        _ ≤ ∑ _g : G, finrank ℂ K := by
          refine Finset.sum_le_sum ?_
          intro g _
          exact (Submodule.finrank_mono inf_le_right).trans_eq ((ρ g).finrank_map_eq K)
        _ = a := by simp [a]
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast Nat.mul_le_mul_left N ho)
  have hs (U W : Submodule ℂ V) : f U + f W ≤ f (U ⊔ W) + f (U ⊓ W) := by
    have h₁ := Nat.mul_le_mul_left N (overlap_super ρ K U W)
    have h₂ := congrArg (a * ·) (Submodule.finrank_sup_add_finrank_inf_eq U W)
    zify at h₁ h₂
    unfold f
    linarith only [h₁, h₂]
  obtain ⟨U, hmax, hgreat⟩ := peak f _ hb hs
  have hinv (g : G) : U.map (ρ g).toLinearMap = U := by
    apply Submodule.eq_of_le_of_finrank_eq _ ((ρ g).finrank_map_eq U)
    apply hgreat
    unfold f
    rw [overlap_move, LinearEquiv.finrank_map_eq]
  have hu : f U = 0 := by
    rcases irr U hinv with rfl | rfl
    · have h0 : overlap ρ K ⊥ = 0 := by
        apply Finset.sum_eq_zero
        intro g _
        rw [bot_inf_eq, finrank_bot]
      simp [f, h0]
    · have htop : overlap ρ K ⊤ = a := by
        calc
          _ = ∑ _g : G, finrank ℂ K := by
            refine Finset.sum_congr rfl ?_
            intro g _
            rw [top_inf_eq, LinearEquiv.finrank_map_eq]
          _ = a := by simp [a]
      simp [f, htop, N]
      ring
  have hz := (hmax Z).trans_eq hu
  exact_mod_cast (sub_nonpos.mp hz)

lemma orbit_step
    (irr : ∀ U : Submodule ℂ V, (∀ g, U.map (ρ g).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (Z : Submodule ℂ V) :
    ∃ g, finrank ℂ V * (finrank ℂ V - finrank ℂ ↥(Z ⊔ K.map (ρ g).toLinearMap)) ≤
      (finrank ℂ V - finrank ℂ K) * (finrank ℂ V - finrank ℂ Z) := by
  have he : ∃ g, finrank ℂ V * finrank ℂ ↥(Z ⊓ K.map (ρ g).toLinearMap) ≤
      finrank ℂ K * finrank ℂ Z := by
    by_contra! h
    have ht : (∑ _ : G, finrank ℂ K * finrank ℂ Z) <
        ∑ g : G, finrank ℂ V * finrank ℂ ↥(Z ⊓ K.map (ρ g).toLinearMap) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => h g)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc, ← Finset.mul_sum] at ht
    exact (overlap_bound ρ K irr Z).not_gt ht
  obtain ⟨g, hg⟩ := he
  refine ⟨g, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq Z (K.map (ρ g).toLinearMap)
  rw [LinearEquiv.finrank_map_eq] at h
  have ha := (Z ⊔ K.map (ρ g).toLinearMap : Submodule ℂ V).finrank_le
  have hb := K.finrank_le
  have hc := Z.finrank_le
  have hp := congrArg (finrank ℂ V * ·) h
  zify [ha, hb, hc] at hg hp ⊢
  linarith only [hg, hp]

/-- At most m translates suffice to reduce codimension geometrically. -/
theorem twirl
    (irr : ∀ U : Submodule ℂ V, (∀ g, U.map (ρ g).toLinearMap = U) → U = ⊥ ∨ U = ⊤)
    (K : Submodule ℂ V) (m : ℕ) :
    ∃ s : Finset G, s.card ≤ m ∧
      finrank ℂ V ^ m * (finrank ℂ V - finrank ℂ ↥(⨆ g ∈ s, K.map (ρ g).toLinearMap)) ≤
        (finrank ℂ V - finrank ℂ K) ^ m * finrank ℂ V := by
  classical
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hs, h⟩ := ih
    let Z : Submodule ℂ V := ⨆ g ∈ s, K.map (ρ g).toLinearMap
    obtain ⟨g, hg⟩ := orbit_step ρ K irr Z
    refine ⟨insert g s, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
    rw [Finset.iSup_insert, sup_comm, pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ hg).trans (by
      rw [mul_left_comm, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left _ h)

end Geo
end

/- ---------- Saturation ---------- -/
section
/-!
A polynomial initial dimension is exhausted by repeated multiplicative contraction.
-/

namespace Geo

open Real

lemma growth_bound (x : ℝ) (hx : 100000000 ≤ x) :
    x ^ 2998 < Real.exp x := by
  have hx₀ : 0 < x := by linarith
  have hs : 10000 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) hx₀.le).mpr (by norm_num; exact hx)
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx₀)
  rw [Real.log_sqrt hx₀.le] at hl
  apply (Real.log_lt_iff_lt_exp (pow_pos hx₀ 2998)).mp
  rw [Real.log_pow]
  norm_num
  nlinarith [Real.sq_sqrt hx₀.le]

lemma saturate (k M d rest : ℕ) (hk : 100000000 ≤ k) (hM : M = k^2998)
    (hd : M < k*d) (hle : d ≤ M)
    (hit : M ^ (k*k) * rest ≤ (M - d)^(k*k) * M) : rest = 0 := by
  have hk₀ : 0 < k := by omega
  have hm₀ : 0 < M := hM.symm ▸ pow_pos hk₀ 2998
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have mp : 0 < (M : ℝ) := by exact_mod_cast hm₀
  have hp : (M : ℝ) < Real.exp k := by
    rw [hM, Nat.cast_pow]
    exact growth_bound k (by exact_mod_cast hk)
  have hm : (d : ℝ) ≤ M := by exact_mod_cast hle
  have hd' : (M : ℝ) < k * (d : ℝ) := by exact_mod_cast hd
  have hc : ((M : ℝ) - d) / M ≤ 1 - (k : ℝ) / (↑(k*k : ℕ) : ℝ) := by
    rw [Nat.cast_mul, sub_div, div_self mp.ne', div_mul_eq_div_div, div_self kp.ne']
    apply sub_le_sub_left
    exact (div_le_div_iff₀ kp mp).mpr (by simpa [mul_comm] using hd'.le)
  have hbound : (((M : ℝ) - d) / M) ^ (k*k) ≤ Real.exp (-(k : ℝ)) := by
    apply (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hm) mp.le) hc (k*k)).trans
    apply Real.one_sub_div_pow_le_exp_neg
    exact_mod_cast (show k ≤ k*k by nlinarith)
  have ht : (M : ℝ) ^ (k*k) * rest ≤ ((M : ℝ) - d) ^ (k*k) * M := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hit
  have hr : (rest : ℝ) < 1 := by
    calc
      (rest : ℝ) ≤ (((M : ℝ) - d) / M) ^ (k*k) * M := by
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos mp _), mul_comm]
        exact ht
      _ ≤ Real.exp (-(k : ℝ)) * M := mul_le_mul_of_nonneg_right hbound mp.le
      _ < 1 := by
        rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
        exact hp
  have : rest < 1 := by exact_mod_cast hr
  omega

end Geo
end

/- ---------- GeoSym ---------- -/
section
/-! A finite family of product symmetries acting irreducibly on the block parameters. -/
namespace Geo
noncomputable section

open scoped Classical
local instance instPermF (n : ℕ) : Fintype (Equiv.Perm (Fin n)) := Fintype.ofFinite _
set_option synthInstance.maxHeartbeats 800000
structure Motion (t h w : ℕ) where
  j : Equiv.Perm (Fin t)
  x : Equiv.Perm (Fin h)
  y : Equiv.Perm (Fin h)
  z : Equiv.Perm (Fin w)
  sj : Fin t → Bool
  sx : Fin h → Bool
  sy : Fin h → Bool
  sz : Fin w → Bool

instance motionFinite (t h w : ℕ) : Fintype (Motion t h w) :=
  Fintype.ofInjective
    (fun g : Motion t h w => ((g.j,g.x,g.y,g.z),(g.sj,g.sx,g.sy,g.sz))) (by
      rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ hh
      simp only [Prod.mk.injEq] at hh
      obtain ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩ := hh
      rfl)

variable {t h w : ℕ}

def sg (b : Bool) : ℂ := if b then -1 else 1
@[simp] lemma sg2 (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
lemma sg_add (b c : Bool) : sg (b != c) = sg b * sg c := by cases b <;> cases c <;> simp [sg]

namespace Motion
def act (g : Motion t h w) (v : Space t h w) (i : Key t h w) : ℂ :=
  sg (g.sj i.1) * sg (g.sx i.2.1) * sg (g.sy i.2.2.1) * sg (g.sz i.2.2.2) *
    v (g.j i.1, g.x i.2.1, g.y i.2.2.1, g.z i.2.2.2)

def rev (g : Motion t h w) : Motion t h w :=
  ⟨g.j.symm,g.x.symm,g.y.symm,g.z.symm,g.sj ∘ g.j.symm,g.sx ∘ g.x.symm,
    g.sy ∘ g.y.symm,g.sz ∘ g.z.symm⟩

def seq (g f : Motion t h w) : Motion t h w :=
  ⟨g.j.trans f.j,g.x.trans f.x,g.y.trans f.y,g.z.trans f.z,
   fun i => g.sj i != f.sj (g.j i), fun i => g.sx i != f.sx (g.x i),
   fun i => g.sy i != f.sy (g.y i), fun i => g.sz i != f.sz (g.z i)⟩

def trivial : Motion t h w :=
  ⟨1,1,1,1,fun _ => false,fun _ => false,fun _ => false,fun _ => false⟩

lemma seq_act (g f : Motion t h w) (v : Space t h w) : (g.seq f).act v = g.act (f.act v) := by
  funext i
  simp only [act, seq, Equiv.trans_apply, sg_add]
  ring

lemma inv_act (g : Motion t h w) (v : Space t h w) : g.rev.act (g.act v) = v := by
  rw [← seq_act]
  funext i
  simp [seq,rev,act,sg]

def linear (g : Motion t h w) : Space t h w ≃ₗ[ℂ] Space t h w where
  toFun := g.act
  invFun := g.rev.act
  left_inv := g.inv_act
  right_inv v := by
    rw [← seq_act]
    funext i
    simp [seq,rev,act,sg]
  map_add' u v := by funext i; simp [act,mul_add]
  map_smul' c v := by funext i; simp [act]; ring

end Motion
def symmetries (t h w : ℕ) : Subgroup (Space t h w ≃ₗ[ℂ] Space t h w) where
  carrier := Set.range Motion.linear
  one_mem' := by
    refine ⟨Motion.trivial, ?_⟩
    apply LinearEquiv.ext
    intro v
    change Motion.act _ v = v
    funext i
    simp [Motion.trivial, Motion.act, sg]
  mul_mem' := by
    rintro _ _ ⟨g,rfl⟩ ⟨f,rfl⟩
    exact ⟨g.seq f, LinearEquiv.ext (g.seq_act f)⟩
  inv_mem' := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.rev, LinearEquiv.ext (fun _ => rfl)⟩

instance symFinite (t h w : ℕ) : Fintype (symmetries t h w) :=
  Fintype.ofSurjective (fun g : Motion t h w => (⟨g.linear,g,rfl⟩ : symmetries t h w))
    (by rintro ⟨_,g,rfl⟩; exact ⟨g,rfl⟩)

lemma preserve {U : Submodule ℂ (Space t h w)}
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U)
    (g : Motion t h w) {v : Space t h w} (hv : v ∈ U) : g.act v ∈ U := by
  have hh := hu ⟨g.linear,g,rfl⟩
  exact hh.le (show g.act v ∈ U.map g.linear.toLinearMap from ⟨v,hv,rfl⟩)

end
end Geo


namespace Geo
noncomputable section
variable {t h w : ℕ}

def delta (i : Key t h w) : Space t h w := fun q => if q=i then 1 else 0

lemma project {U : Submodule ℂ (Space t h w)}
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U)
    (g : Motion t h w) {v : Space t h w} (hv : v ∈ U) :
    (fun i => (v i + g.act v i)/2) ∈ U := by
  have hc := U.smul_mem ((2:ℂ)⁻¹) (U.add_mem hv (preserve hu g hv))
  convert hc using 1
  funext i
  simp [div_eq_inv_mul]

lemma extract_delta {U : Submodule ℂ (Space t h w)}
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U)
    {v : Space t h w} (hv : v ∈ U) (i : Key t h w) (hi : v i ≠ 0) : delta i ∈ U := by
  rcases i with ⟨j,x,y,z⟩
  let g₁ : Motion t h w := { Motion.trivial with sj := fun i => decide (i ≠ j) }
  let g₂ : Motion t h w := { Motion.trivial with sx := fun i => decide (i ≠ x) }
  let g₃ : Motion t h w := { Motion.trivial with sy := fun i => decide (i ≠ y) }
  let g₄ : Motion t h w := { Motion.trivial with sz := fun i => decide (i ≠ z) }
  have hp := project hu g₄ (project hu g₃ (project hu g₂ (project hu g₁ hv)))
  have hq := U.smul_mem (v (j,x,y,z))⁻¹ hp
  convert hq using 1
  funext a
  rcases a with ⟨j',x',y',z'⟩
  simp only [Pi.smul_apply,smul_eq_mul,delta,Motion.act,g₁,g₂,g₃,g₄,Motion.trivial,
    Equiv.Perm.one_apply,sg,decide_eq_true_eq,Bool.false_eq_true,ite_false,Prod.mk.injEq]
  by_cases hj : j'=j
  · subst j'
    by_cases hx : x'=x
    · subst x'
      by_cases hy : y'=y
      · subst y'
        by_cases hz : z'=z
        · subst z'
          simp
          field_simp
        · simp [hz]
      · simp [hy]
    · simp [hx]
  · simp [hj]

lemma irreducible (U : Submodule ℂ (Space t h w))
    (hu : ∀ g : symmetries t h w, U.map g.val.toLinearMap = U) :
    U = ⊥ ∨ U = ⊤ := by
  classical
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
  have he := extract_delta hu hv i hi
  have hb : ∀ a : Key t h w, delta a ∈ U := by
    rintro ⟨j,x,y,z⟩
    rcases i with ⟨p,q,r,s⟩
    let g : Motion t h w := { Motion.trivial with j := Equiv.swap j p, x := Equiv.swap x q, y := Equiv.swap y r, z := Equiv.swap z s }
    have hg := preserve hu g he
    apply extract_delta hu hg
    simp [g,Motion.act,Motion.trivial,delta,sg]
  apply top_unique
  intro v _
  have hv' : v = ∑ i, v i • delta i := by
    funext j
    simp [Finset.sum_apply,delta]
  rw [hv']
  exact Submodule.sum_mem U (fun i _ => U.smul_mem _ (hb i))

end
end Geo


namespace Geo
noncomputable section
variable {t h w r : ℕ}

def captureSpace (E F : Fin r → Side t h → Fin w → ℂ) : Submodule ℂ (Space t h w) where
  carrier := {v | Captured E F v}
  zero_mem' := by
    refine ⟨0,0,?_⟩
    intro a b c
    simp [expand]
  add_mem' := by
    rintro u v ⟨p,q,hp⟩ ⟨s,d,hs⟩
    refine ⟨p+s,q+d,?_⟩
    intro a b c
    have he : expand (u+v) a b c = expand u a b c + expand v a b c := by
      by_cases hh : a.1=b.1 <;> simp [expand,hh]
    rw [he,hp,hs]
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro k u ⟨p,q,hp⟩
    refine ⟨k • p,k • q,?_⟩
    intro a b c
    have he : expand (k • u) a b c = k * expand u a b c := by
      by_cases hh : a.1=b.1 <;> simp [expand,hh]
    rw [he,hp]
    simp only [Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_assoc]

namespace Motion
def Eimage (g : Motion t h w) (E : Fin r → Side t h → Fin w → ℂ)
    (l : Fin r) (b : Side t h) (c : Fin w) :=
  sg (g.sy b.2)*sg (g.sz c) * E l (g.j b.1,g.y b.2) (g.z c)

def Fimage (g : Motion t h w) (F : Fin r → Side t h → Fin w → ℂ)
    (l : Fin r) (a : Side t h) (c : Fin w) :=
  sg (g.sj a.1)*sg (g.sx a.2)*sg (g.sz c) * F l (g.j a.1,g.x a.2) (g.z c)

lemma move {E F : Fin r → Side t h → Fin w → ℂ}
    (g : Motion t h w) {v : Space t h w} (hv : Captured E F v) :
    Captured (g.Eimage E) (g.Fimage F) (g.act v) := by
  obtain ⟨p,q,h⟩ := hv
  refine ⟨fun l a => sg (g.sj a.1)*sg (g.sx a.2)*p l (g.j a.1,g.x a.2),
    fun l b => sg (g.sy b.2) * q l (g.j b.1,g.y b.2),?_⟩
  intro a b c
  have he : expand (g.act v) a b c =
      (sg (g.sj a.1)*sg (g.sx a.2)*sg (g.sy b.2)*sg (g.sz c)) *
      expand v (g.j a.1,g.x a.2) (g.j b.1,g.y b.2) (g.z c) := by
    by_cases hh : a.1=b.1 <;> simp [expand,act,hh]
  rw [he,h,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intros; unfold Eimage; ring
  · apply Finset.sum_congr rfl; intros; unfold Fimage; ring

end Motion

/- Stack all translated two-cut representations into one. -/
lemma stack {G : Type} [Fintype G]
    (E F : G → Fin r → Side t h → Fin w → ℂ)
    (e : Fin (Fintype.card G * r) ≃ (G × Fin r))
    (g : G) {v : Space t h w} (hv : Captured (E g) (F g) v) :
    Captured (fun l => E (e l).1 (e l).2) (fun l => F (e l).1 (e l).2) v := by
  classical
  obtain ⟨p,q,h⟩ := hv
  refine ⟨fun l a => if (e l).1 = g then p (e l).2 a else 0,
    fun l b => if (e l).1 = g then q (e l).2 b else 0,?_⟩
  intro a b c
  rw [h, ← Equiv.sum_comp e.symm (fun l => (if (e l).1 = g then p (e l).2 a else 0) *
    E (e l).1 (e l).2 b c), ← Equiv.sum_comp e.symm (fun l =>
    (if (e l).1 = g then q (e l).2 b else 0) * F (e l).1 (e l).2 a c)]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  congr 1 <;> symm <;> rw [Finset.sum_comm] <;> simp [ite_mul]

end
end Geo
end

/- ---------- GraphLift ---------- -/
section
namespace Geo

/-- The three coordinates are the shared AB index, a triangle edge to P,
and the original index of size h on that same edge. -/
abbrev Node (q h : ℕ) := Fin q × Fin q × Fin h

abbrev Port (q h w : ℕ) := (Fin q × Fin h) × (Fin q × Fin h) × Fin w

def graphEntry {q h w : ℕ} (i : Port q h w) (a b : Node q h) (c : Fin w) : ℂ :=
  if i = (a.2,b.2,c) ∧ a.1=b.1 then 1 else 0

def GraphCovers (q h w r : ℕ) : Prop :=
  ∃ (E F : Fin r → Node q h → Fin w → ℂ)
    (P Q : Port q h w → Fin r → Node q h → ℂ),
    ∀ i a b c, graphEntry i a b c = (∑ l, P i l a * E l b c) + ∑ l, Q i l b * F l a c

/-- A rank-at-most-t decomposition of the q by q matrix multiplication tensor. -/
def MM (q t : ℕ) : Prop :=
  ∃ U V W : Fin t → Fin q → Fin q → ℂ, ∀ a b x y u v : Fin q,
    (∑ j, U j a x * V j b y * W j u v) = (if a=b ∧ x=u ∧ y=v then 1 else 0)

lemma graph_swap {t r : ℕ} (g : Fin t → Fin t → Fin t → Fin r → ℂ) :
    (∑ n, ∑ j, ∑ k, ∑ l, g n j k l) = ∑ l, ∑ n, ∑ j, ∑ k, g n j k l := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_comm

lemma graph_contract {t r : ℕ} (u v w : Fin t → ℂ)
    (P Q : Fin t → Fin r → Fin t → ℂ) (E F : Fin r → Fin t → ℂ) :
    (∑ n, ∑ j, ∑ k, (u j * v k * w n) *
      ((∑ l, P n l j * E l k) + ∑ l, Q n l k * F l j)) =
      (∑ l, (∑ n, ∑ j, u j * w n * P n l j) * ∑ k, v k * E l k) +
        ∑ l, (∑ n, ∑ k, v k * w n * Q n l k) * ∑ j, u j * F l j := by
  conv_lhs => simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [graph_swap]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, mul_comm, mul_left_comm]
  · rw [graph_swap]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm]

lemma graph_eval {t h w q : ℕ} (U V W : Fin t → Fin q → Fin q → ℂ)
    (hm : ∀ a b x y u v : Fin q,
      (∑ j, U j a x * V j b y * W j u v) = (if a=b ∧ x=u ∧ y=v then 1 else 0))
    (i : Port q h w) (a b : Node q h) (c : Fin w) :
    graphEntry i a b c =
      ∑ n, ∑ j, ∑ k, (U j a.1 a.2.1 * V k b.1 b.2.1 * W n i.1.1 i.2.1.1) *
        entry (n,i.1.2,i.2.1.2,i.2.2) (j,a.2.2) (k,b.2.2) c := by
  rcases i with ⟨⟨u, i⟩, ⟨v, j⟩, d⟩
  rcases a with ⟨a, x, i'⟩
  rcases b with ⟨b, y, j'⟩
  by_cases h₀ : i = i' ∧ j = j' ∧ d = c
  · obtain ⟨rfl, rfl, rfl⟩ := h₀
    have he (n l k : Fin t) :
        entry (n,i,j,d) (l,i) (k,j) d = if l = k then (if n = l then 1 else 0) else 0 := by
      rw [← ite_and]
      simp [entry, and_comm]
    simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hm]
    simp [graphEntry, eq_comm, and_comm, and_assoc]
  · have he (n l k : Fin t) : entry (n,i,j,d) (l,i') (k,j') c = 0 := by
      simp [entry, h₀]
    have hg : graphEntry ((u,i),(v,j),d) (a,x,i') (b,y,j') c = 0 := by
      apply ite_eq_right
      rintro ⟨hp, -⟩
      simp only [Prod.mk.injEq] at hp
      exact h₀ ⟨hp.1.2, hp.2.1.2, hp.2.2⟩
    simp [he, hg]

theorem graph_lift {t h w q r : ℕ} (H : Covers t h w r) (M : MM q t) :
    GraphCovers q h w r := by
  obtain ⟨E, F, P, Q, hcov⟩ := H
  obtain ⟨U, V, W, hm⟩ := M
  refine ⟨fun l b c => ∑ k, V k b.1 b.2.1 * E l (k,b.2.2) c,
    fun l a c => ∑ j, U j a.1 a.2.1 * F l (j,a.2.2) c,
    fun i l a => ∑ n, ∑ j, U j a.1 a.2.1 * W n i.1.1 i.2.1.1 *
      P (n,i.1.2,i.2.1.2,i.2.2) l (j,a.2.2),
    fun i l b => ∑ n, ∑ k, V k b.1 b.2.1 * W n i.1.1 i.2.1.1 *
      Q (n,i.1.2,i.2.1.2,i.2.2) l (k,b.2.2), ?_⟩
  intro i a b c
  rw [graph_eval U V W hm]
  simp only [hcov]
  exact graph_contract (fun j => U j a.1 a.2.1) (fun k => V k b.1 b.2.1)
    (fun n => W n i.1.1 i.2.1.1)
    (fun n l j => P (n,i.1.2,i.2.1.2,i.2.2) l (j,a.2.2))
    (fun n l k => Q (n,i.1.2,i.2.1.2,i.2.2) l (k,b.2.2))
    (fun l k => E l (k,b.2.2) c) (fun l j => F l (j,a.2.2) c)

end Geo
end

/- ---------- GraphPrice ---------- -/
section
namespace Geo

abbrev Site := ℝ × ℝ

def OnCircle (u : Site) : Prop := u.1^2 + u.2^2 = 1

noncomputable def separation (u v : Site) : ℝ :=
  Real.sqrt ((u.1 - v.1)^2 + (u.2 - v.2)^2)

noncomputable def pairing (u v : Site) : ℝ := u.1*v.1 + u.2*v.2

noncomputable def hub (e : ℝ) (p : Site) : Site := (e*p.1, e*p.2)

/-- A cut with the first three labels crossing towards the hub x, and the
fourth label entirely at the opposite hub. Each label has antipodal terminals.
The common rank label is sent from one hub to the other. -/
noncomputable def cutCost (m n o l : ℝ) (u v p z x : Site) : ℝ :=
  separation x (-x) * l +
  (separation u x + separation (-u) (-x)) * m +
  (separation v x + separation (-v) (-x)) * n +
  (separation p x + separation (-p) (-x)) * o +
  (separation z (-x) + separation (-z) (-x)) * o

/-- The independent-edge price comparison for the four-edge graph. The first
route is AC | BP, the second is BC | AP, reversing AB and interchanging AP, BP.
Each target edge has length two. Broadcasting the binary choice of summand
from the origin to the eight terminals costs at most eight. -/
def PlanarPrices : Prop :=
  ∀ q h w r : ℕ, 0 < q → 0 < h → 0 < w → 0 < r → GraphCovers q h w r →
    ∀ u v p z x y : Site, OnCircle u → OnCircle v → OnCircle p → OnCircle z →
      let m := Real.logb 2 q
      let n := Real.logb 2 w
      let o := Real.logb 2 (q*h : ℕ)
      let l := Real.logb 2 r
      2*(m+n+o+o) ≤ max (cutCost m n o l u v p z x) (cutCost m n o l (-u) v z p y) + 8

lemma separation_neg (u x : Site) : separation (-u) (-x) = separation u x := by
  unfold separation
  congr 1
  change (-u.1 - -x.1)^2 + (-u.2 - -x.2)^2 = _
  ring

lemma separation_hubs (e : ℝ) (he : 0 ≤ e) {p : Site} (hp : OnCircle p) :
    separation (hub e p) (-(hub e p)) = 2*e := by
  unfold OnCircle at hp
  have h : (e*p.1 - -(e*p.1))^2 + (e*p.2 - -(e*p.2))^2 = (2*e)^2 := by
    linear_combination 4*e^2*hp
  change Real.sqrt ((e*p.1 - -(e*p.1))^2 + (e*p.2 - -(e*p.2))^2) = _
  rw [h, Real.sqrt_sq (by positivity)]

lemma separation_le (e : ℝ) {u p : Site} (hu : OnCircle u) (hp : OnCircle p) :
    separation u (hub e p) ≤ 1 - e*pairing u p + e^2/2 := by
  unfold OnCircle at hu hp
  have h : (separation u (hub e p))^2 = 1 - 2*e*pairing u p + e^2 := by
    unfold separation pairing
    rw [Real.sq_sqrt (by positivity)]
    change (u.1 - e*p.1)^2 + (u.2 - e*p.2)^2 = _
    linear_combination hu + e^2*hp
  linarith only [h, sq_nonneg (separation u (hub e p) - 1)]

lemma internal_cost (e : ℝ) {z p : Site} (hz : OnCircle z) (hp : OnCircle p) :
    separation z (-(hub e p)) + separation z (hub e p) ≤ 2 + e^2 := by
  have h : hub (-e) p = -(hub e p) := by
    ext <;> simp [hub]
  rw [← h]
  linarith only [separation_le e hz hp, separation_le (-e) hz hp]

lemma cut_bound {u v p z : Site} (hu : OnCircle u) (hv : OnCircle v)
    (hp : OnCircle p) (hz : OnCircle z) {s e L : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e)
    (hL : 420 * pairing u p + 998 * pairing v p = L) (l : ℝ) :
    cutCost (420*s) (998*s) (920*s) l u v p z (hub e p) ≤
      2*e*l + 2*3258*s - 2*e*s*(L+920) + e^2*3258*s := by
  unfold cutCost
  simp only [separation_neg, separation_hubs e he hp]
  have hp' : pairing p p = 1 := by simpa [pairing, OnCircle, sq] using hp
  have hpp := separation_le e hp hp
  rw [hp'] at hpp
  linarith only [mul_le_mul_of_nonneg_right (separation_le e hu hp) hs,
    mul_le_mul_of_nonneg_right (separation_le e hv hp) hs,
    mul_le_mul_of_nonneg_right hpp hs, mul_le_mul_of_nonneg_right (internal_cost e hz hp) hs,
    congrArg (fun a => e*s*a) hL]

lemma aligned_flux {u v p : Site} {L : ℝ} (hp : OnCircle p)
    (hx : 420*u.1 + 998*v.1 = L*p.1) (hy : 420*u.2 + 998*v.2 = L*p.2) :
    420 * pairing u p + 998 * pairing v p = L := by
  unfold OnCircle at hp
  unfold pairing
  linear_combination p.1*hx + p.2*hy + L*hp

lemma price_gap (s l : ℝ) (hs : 100000 ≤ s)
    (h : ∀ u v p z x y : Site, OnCircle u → OnCircle v → OnCircle p → OnCircle z →
      2*(420*s+998*s+920*s+920*s) ≤
        max (cutCost (420*s) (998*s) (920*s) l u v p z x)
            (cutCost (420*s) (998*s) (920*s) l (-u) v z p y) + 8) :
    2002*s < l := by
  let L : ℝ := Real.sqrt (420^2+998^2)
  have hL : L^2 = 420^2+998^2 := Real.sq_sqrt (by norm_num)
  have hn : L ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  let u : Site := (1,0)
  let v : Site := (0,1)
  let p : Site := (420/L,998/L)
  let z : Site := (-420/L,998/L)
  have hu : OnCircle u := by norm_num [OnCircle,u]
  have hu' : OnCircle (-u) := by norm_num [OnCircle,u]
  have hv : OnCircle v := by norm_num [OnCircle,v]
  have hp : OnCircle p := by
    change (420/L)^2 + (998/L)^2 = 1
    rw [div_pow, div_pow, ← add_div, hL, div_self (by norm_num)]
  have hz : OnCircle z := by
    change (-420/L)^2 + (998/L)^2 = 1
    rw [div_pow, div_pow, neg_sq, ← add_div, hL, div_self (by norm_num)]
  have ha : 420 * pairing u p + 998 * pairing v p = L := by
    apply aligned_flux hp <;> simp [u, v, p, mul_div_cancel₀ _ hn]
  have hb : 420 * pairing (-u) z + 998 * pairing v z = L := by
    apply aligned_flux hz <;> simp [u, v, z, mul_div_cancel₀ _ hn]
  have hs' : 0 ≤ s := by linarith only [hs]
  have he : (0 : ℝ) ≤ 1/5000 := by norm_num
  apply PriceCheck.strict_gap s l hs
  conv_lhs => rw [show 2*3258*s = 2*(420*s+998*s+920*s+920*s) by ring]
  apply le_trans (h u v p z (hub (1/5000) p) (hub (1/5000) z) hu hv hp hz)
  apply add_le_add_left
  exact max_le (cut_bound hu hv hp hz hs' he ha l) (cut_bound hu' hv hz hp hs' he hb l)

theorem graph_cost (k r : ℕ) (hk : 2 ≤ k) (hs : 100000 ≤ Real.logb 2 k) (hr : 0 < r)
    (H : GraphCovers (k^420) (k^500) (k^998) r) (prices : PlanarPrices) :
    k^2002 < r := by
  have hk' : 0 < k := by omega
  have h : 2002 * Real.logb 2 k < Real.logb 2 r := by
    apply price_gap _ _ hs
    intro u v p z x y hu hv hp hz
    have ht := prices _ _ _ _ (by positivity) (by positivity) (by positivity)
      hr H u v p z x y hu hv hp hz
    simp only [← pow_add, Nat.cast_pow, Real.logb_pow] at ht
    norm_num at ht
    exact ht
  suffices hh : (k:ℝ)^2002 < (r:ℝ) by exact_mod_cast hh
  apply (Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) (by positivity)).mp
  rw [Real.logb_pow]
  norm_num
  exact h

end Geo
end

/- ---------- PortPrices ---------- -/
section
/-!
A local application of Euclidean tensor prices to arrays with eight indices.
The price principles below do not use a graph covering or the sizes of the
tensor family. Each port can be placed at an arbitrary point of the plane.
-/

namespace Geo

structure Eight (I J K L : Type) where
  a : I
  b : I
  c : J
  d : J
  e : K
  f : K
  g : L
  h : L

abbrev Places := Eight Site Site Site Site
abbrev Array8 (I J K L : Type) := Eight I J K L → ℂ

variable {I J K L : Type}

/-- Values can depend only on the indices at the specified point. -/
def LocalAt (s : Places) (p : Site) (T : Array8 I J K L) : Prop :=
  ∀ u v, (s.a = p → u.a = v.a) → (s.b = p → u.b = v.b) →
    (s.c = p → u.c = v.c) → (s.d = p → u.d = v.d) →
    (s.e = p → u.e = v.e) → (s.f = p → u.f = v.f) →
    (s.g = p → u.g = v.g) → (s.h = p → u.h = v.h) → T u = T v

def paired [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] :
    Array8 I J K L :=
  fun i => if i.a = i.b ∧ i.c = i.d ∧ i.e = i.f ∧ i.g = i.h then 1 else 0

def CircleSites (s : Places) : Prop :=
  OnCircle s.a ∧ OnCircle s.b ∧ OnCircle s.c ∧ OnCircle s.d ∧
  OnCircle s.e ∧ OnCircle s.f ∧ OnCircle s.g ∧ OnCircle s.h

/-- Independent pairs of equal labels, a binary sum, transport of the individual
indices and a shared finite label for two local maps. -/
def PortPrices : Prop :=
  ∀ (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Nonempty I] [Nonempty J] [Nonempty K] [Nonempty L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L],
    let a := Real.logb 2 (Fintype.card I)
    let b := Real.logb 2 (Fintype.card J)
    let c := Real.logb 2 (Fintype.card K)
    let d := Real.logb 2 (Fintype.card L)
    ∃ H : Places → Array8 I J K L → ℝ,
      (∀ s, H s 0 = 0) ∧
      (∀ s, H s paired =
        separation s.a s.b * a + separation s.c s.d * b +
        separation s.e s.f * c + separation s.g s.h * d) ∧
      (∀ s, CircleSites s → ∀ U V, H s (U + V) ≤ max (H s U) (H s V) + 8) ∧
      (∀ s t T, H s T ≤ H t T +
        (separation s.a t.a + separation s.b t.b) * a +
        (separation s.c t.c + separation s.d t.d) * b +
        (separation s.e t.e + separation s.f t.f) * c +
        (separation s.g t.g + separation s.h t.h) * d) ∧
      (∀ s p q (r : ℕ), 0 < r → ∀ U V : Fin r → Array8 I J K L,
        (∀ i, LocalAt s p (U i)) → (∀ i, LocalAt s q (V i)) →
        H s (fun j => ∑ i, U i j * V i j) ≤ separation p q * Real.logb 2 r)

lemma onCircle_neg {u : Site} (hu : OnCircle u) : OnCircle (-u) := by
  change (-u.1)^2 + (-u.2)^2 = 1
  simpa only [neg_sq] using (show u.1^2 + u.2^2 = 1 from hu)

lemma antipodes {u : Site} (hu : OnCircle u) : separation u (-u) = 2 := by
  simpa [hub] using separation_hubs 1 (by norm_num) hu

set_option maxHeartbeats 1500000 in
theorem planar_of_ports (hp : PortPrices) : PlanarPrices := by
  intro q h w r hq hh hw hr hg u v p z x y hu hv hp' hz
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero h := ⟨hh.ne'⟩
  let : NeZero w := ⟨hw.ne'⟩
  obtain ⟨E, F, P, Q, hc⟩ := hg
  let A := Fin q × Fin h
  let Z := Eight (Fin q) (Fin w) A A
  obtain ⟨H, -, hwires, hadd, hmove, htwo⟩ :=
    hp (Fin q) (Fin w) (Fin q × Fin h) (Fin q × Fin h)
  simp only [Fintype.card_prod, Fintype.card_fin] at hwires hmove
  let s : Places := ⟨u, -u, v, -v, p, -p, z, -z⟩
  let sx : Places := ⟨x, -x, x, -x, x, -x, -x, -x⟩
  let sy : Places := ⟨-y, y, y, -y, -y, -y, y, -y⟩
  let U (l : Fin r) (j : Z) := E l (j.a, j.e) j.c
  let V (l : Fin r) (j : Z) := P (j.h, j.f, j.d) l (j.b, j.g)
  let W (l : Fin r) (j : Z) := F l (j.b, j.g) j.c
  let T (l : Fin r) (j : Z) := Q (j.h, j.f, j.d) l (j.a, j.e)
  let X : Z → ℂ := fun j => ∑ l, U l j * V l j
  let Y : Z → ℂ := fun j => ∑ l, W l j * T l j
  have he : (paired : Z → ℂ) = X + Y := by
    funext j
    have hgraph := hc (j.h,j.f,j.d) (j.b,j.g) (j.a,j.e) j.c
    simp only [Pi.add_apply, X, Y, U, V, W, T]
    simp only [mul_comm] at hgraph
    rw [← hgraph]
    simp [paired, graphEntry, and_comm, and_assoc, eq_comm]
  have hx : H sx X ≤ separation x (-x) * Real.logb 2 r := by
    apply htwo sx x (-x) r hr U V
    · intro l i j ha _ hc' _ he' _ _ _
      simp only [U, ha rfl, hc' rfl, he' rfl]
    · intro l i j _ hb _ hd _ hf hg' hh'
      simp only [V, hb rfl, hd rfl, hf rfl, hg' rfl, hh' rfl]
  have hy : H sy Y ≤ separation y (-y) * Real.logb 2 r := by
    apply htwo sy y (-y) r hr W T
    · intro l i j _ hb hc' _ _ _ hg' _
      simp only [W, hb rfl, hc' rfl, hg' rfl]
    · intro l i j ha _ _ hd he' hf _ hh'
      simp only [T, ha rfl, hd rfl, he' rfl, hf rfl, hh' rfl]
  have hs : CircleSites s :=
    ⟨hu,onCircle_neg hu,hv,onCircle_neg hv,hp',onCircle_neg hp',hz,onCircle_neg hz⟩
  have hl : H s (X + Y) = 2 * (Real.logb 2 q + Real.logb 2 w +
      Real.logb 2 (q*h : ℕ) + Real.logb 2 (q*h : ℕ)) := by
    rw [← he, hwires]
    simp only [s, antipodes hu, antipodes hv, antipodes hp', antipodes hz]
    ring
  dsimp only
  rw [← hl]
  refine (hadd s hs X Y).trans (add_le_add_left (max_le_max ?_ ?_) 8)
  · apply (hmove s sx X).trans
    simp only [s, sx, cutCost]
    linarith only [hx]
  · apply (hmove s sy Y).trans
    simp only [s, sy, cutCost, neg_neg]
    linarith only [hy]

end Geo
end

/- ---------- GeoMerge ---------- -/
section
namespace Geo
set_option exponentiation.threshold 3000

noncomputable section
open Module OMA.S_mo_444412
variable {t h w r : ℕ}

lemma merge (K : Submodule ℂ (Space t h w))
    (E F : Fin r → Side t h → Fin w → ℂ)
    (hc : ∀ v ∈ K, Captured E F v) (s : Finset (symmetries t h w))
    (hs : (⨆ g ∈ s, K.map g.val.toLinearMap) = ⊤) : Covers t h w (s.card*r) := by
  classical
  have hrep : ∀ g : s, ∃ f : Motion t h w, f.linear = g.val.val :=
    fun g => g.val.property
  choose m hm using hrep
  let e : Fin (Fintype.card s * r) ≃ (s × Fin r) :=
    Fintype.equivOfCardEq (by simp)
  let E' := fun (l : Fin (Fintype.card s * r)) => (m (e l).1).Eimage E (e l).2
  let F' := fun (l : Fin (Fintype.card s * r)) => (m (e l).1).Fimage F (e l).2
  have ht : (⊤ : Submodule ℂ (Space t h w)) ≤ captureSpace E' F' := by
    rw [← hs]
    refine iSup_le fun g => iSup_le fun hg => ?_
    rintro _ ⟨v,hv,rfl⟩
    let i : s := ⟨g,hg⟩
    have he : (m i).linear = g.val := hm i
    rw [← he]
    exact stack (fun i => (m i).Eimage E) (fun i => (m i).Fimage F) e i
      ((m i).move (hc v hv))
  have ha : ∀ i : Key t h w, Captured E' F' (delta i) :=
    fun i => ht (Submodule.mem_top)
  unfold Captured at ha
  choose P Q hPQ using ha
  rw [← Fintype.card_coe]
  refine ⟨E',F',P,Q,?_⟩
  intro i a b c
  rw [← hPQ]
  by_cases hh : a.1 = b.1
  · simp [expand,delta,entry,hh,eq_comm]
  · simp [expand,entry,hh]

lemma rank_to_cuts (k : ℕ) (hk : 100000000 ≤ k) (hm : t*t*w = k^2998)
    (ht : h*h=t) (hw : 0 < w) (K : Submodule ℂ (Space t h w))
    (E F : Fin r → Side t h → Fin w → ℂ)
    (hd : t*t*w ≤ finrank ℂ K + r*w) (hc : ∀ v ∈ K, Captured E F v)
    (hs : k*r + t*t < k*(t*t)) :
    ∃ R : ℕ, R ≤ k*k*(t*t) ∧ Covers t h w R := by
  let M := finrank ℂ (Space t h w)
  have hM : M = t*t*w := by
    simp only [M, Key, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.mul_assoc h h,ht,Nat.mul_assoc]
  have hlarge : M < k * finrank ℂ K := by
    have h1 := Nat.mul_lt_mul_of_pos_right hs hw
    have h2 := Nat.mul_le_mul_left k hd
    rw [hM]
    linarith only [h1,h2]
  obtain ⟨s,hsz,he⟩ := twirl (symmetries t h w).subtype irreducible K (k*k)
  let W := ⨆ g ∈ s, K.map g.val.toLinearMap
  have heq : M - finrank ℂ W = 0 :=
    saturate k M (finrank ℂ K) _ hk (hM.trans hm) hlarge (Submodule.finrank_le K) he
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le W) (Nat.sub_eq_zero_iff_le.mp heq))
  have hr : r ≤ t*t := by
    by_contra! H
    have hle := Nat.mul_le_mul_left k H.le
    omega
  exact ⟨s.card*r,Nat.mul_le_mul hsz hr,merge K E F hc s htop⟩

lemma graph_pos {q h w r : ℕ} (hq : 0 < q) (hh : 0 < h) (hw : 0 < w)
    (H : GraphCovers q h w r) : 0 < r := by
  by_contra! hz
  have : r=0 := by omega
  subst r
  rcases H with ⟨E,F,P,Q,he⟩
  let a : Node q h := (⟨0,hq⟩,⟨0,hq⟩,⟨0,hh⟩)
  let c : Fin w := ⟨0,hw⟩
  have h0 := he (a.2,a.2,c) a a c
  simp [graphEntry] at h0

/-- This implication has no analytic assumptions. A failure of the desired block
rank bound would construct a low-cost decomposition on the two specified cuts. -/
theorem block_at (k : ℕ) (hk : 100000000 ≤ k)
    (mm : MM (k^420) (k^1000))
    (lower : ∀ R : ℕ, 0 < R → GraphCovers (k^420) (k^500) (k^998) R → k^2002 < R) :
    ∃ (b c : ℕ) (U : Fin (k^1000) → Fin (k^500) → Fin b → ℂ)
      (V : Fin (k^1000) → Fin (k^500) → Fin c → ℂ)
      (α β : Fin (k^1000) → Fin (k^500))
      (z : Fin (k^1000) → Fin (k^1000) → Fin (k^998) → ℂ),
    k * (k^1000*k^1000) ≤ k * rank (Aggregate.Y U V α β z) + k^1000*k^1000 := by
  have ht : k^500*k^500 = k^1000 := (pow_add k 500 500).symm
  have hk0 : 0 < k := by omega
  have hm : k^1000*k^1000*k^998 = k^2998 := by rw [← pow_add, ← pow_add]
  obtain ⟨b,c,U,V,α,β,z,K,E,F,hd,hc⟩ := generic_kernel _ _ _ ht
  refine ⟨b,c,U,V,α,β,z,?_⟩
  by_contra! hx
  obtain ⟨R,hR,hC⟩ := rank_to_cuts k hk hm ht (pow_pos hk0 998) K E F hd hc hx
  have hg := graph_lift hC mm
  have hp := graph_pos (pow_pos hk0 _) (pow_pos hk0 _) (pow_pos hk0 _) hg
  have he : k*k*(k^1000*k^1000) = k^2002 := by
    rw [← pow_two, ← pow_add, ← pow_add]
  exact (lower R hp hg).not_ge (hR.trans he.le)

lemma assemble (k₀ k : ℕ) (h0 : k₀ ≤ k) (hk : 100000000 ≤ k)
    (mm : MM (k^420) (k^1000))
    (lower : ∀ R : ℕ, 0 < R → GraphCovers (k^420) (k^500) (k^998) R → k^2002 < R) :
    ∃ (k t b c h w : ℕ)
      (U : Fin t → Fin h → Fin b → ℂ) (V : Fin t → Fin h → Fin c → ℂ)
      (α β : Fin t → Fin h) (z : Fin t → Fin t → Fin w → ℂ),
      k₀ ≤ k ∧ 2 ≤ k ∧ 0 < t ∧ h*h = t ∧ k*k*w = t ∧ 4*k ≤ h ∧
      k * (t*t) ≤ k * rank (Aggregate.Y U V α β z) + t*t := by
  obtain ⟨b,c,U,V,α,β,z,hz⟩ := block_at k hk mm lower
  have hk0 : 0 < k := by omega
  refine ⟨k,k^1000,b,c,k^500,k^998,U,V,α,β,z,h0,by omega,pow_pos hk0 _,
    (pow_add k 500 500).symm,?_,?_,hz⟩
  · rw [← pow_two, ← pow_add]
  · calc
      4*k ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ k^500 := Nat.pow_le_pow_right hk0 (by decide)

end
end Geo
end

/- ---------- ArrayLower ---------- -/
section
/-! The geometric lower bound for the precise second array, not just its existence.
The two external inputs are kept explicit. No axioms are added here. -/
namespace Geo
noncomputable section
open OMA.S_mo_444412 OMA.R_mo_444412_R1
set_option exponentiation.threshold 3000

lemma partials {I : Type} [DecidableEq I] (s : I → ℂ)
    (hi : AlgebraicIndependent ℚ s) :
    ∃ D : I → Derivation ℚ ℂ ℂ, ∀ i j, D i (s j) = if i=j then 1 else 0 := by
  classical
  obtain ⟨T, hT, hb⟩ := exists_isTranscendenceBasis_superset hi.to_subtype_range
  let f (i : I) : T := ⟨s i, hT ⟨i,rfl⟩⟩
  have hf : Function.Injective f := fun _ _ h => hi.injective (congrArg Subtype.val h)
  choose D hD using basis_deriv hb
  refine ⟨fun i => D (f i),?_⟩
  intro i j
  simpa only [hf.eq_iff] using hD (f i) (f j)

def asArray {t h w : ℕ} (s : Space t h w) : Tensor3 (t*h) (t*h) w :=
  let i : Fin (t*h) ≃ Side t h := Fintype.equivOfCardEq (by simp [Side])
  fun a b c => expand s (i a) (i b) c

lemma array_kernel {t h w : ℕ} (ht : h*h = t) (s : Space t h w)
    (hi : AlgebraicIndependent ℚ s) :
    ∃ (K : Submodule ℂ (Space t h w)) (E F : Fin (rank (asArray s)) → Side t h → Fin w → ℂ),
      t*t*w ≤ Module.finrank ℂ K + rank (asArray s) * w ∧ ∀ x ∈ K, Captured E F x := by
  obtain ⟨D,hD⟩ := partials s hi
  obtain ⟨u,v,z,hd⟩ := decomp (asArray s)
  let i : Fin (t*h) ≃ Side t h := Fintype.equivOfCardEq (by simp [Side])
  have hh : ∀ a b c, expand s a b c = ∑ l, u l (i.symm a)*v l (i.symm b)*z l c := by
    intro a b c
    rw [← hd]
    change expand s a b c = expand s (i (i.symm a)) (i (i.symm b)) c
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨K,E,F,hk,hc⟩ := differential s D hD
    (fun l a => u l (i.symm a)) (fun l b => v l (i.symm b)) z hh
  rw [Nat.mul_assoc t h h,ht] at hk
  exact ⟨K,E,F,hk,hc⟩

/-- The second tensor has rank at least (1-1/k)k^2000. -/
theorem array_lower (prices : PortPrices) (k : ℕ)
    (hk : 100000000 ≤ k) (hlog : 100000 ≤ Real.logb 2 k)
    (mm : MM (k^420) (k^1000))
    (s : Space (k^1000) (k^500) (k^998)) (hi : AlgebraicIndependent ℚ s) :
    k * k^2000 ≤ k * rank (asArray s) + k^2000 := by
  have ht : k^500*k^500 = k^1000 := (pow_add k 500 500).symm
  have hk0 : 0 < k := by omega
  have hm : k^1000*k^1000*k^998 = k^2998 := by rw [← pow_add, ← pow_add]
  obtain ⟨K,E,F,hd,hc⟩ := array_kernel ht s hi
  rw [show k^2000 = k^1000*k^1000 from pow_add k 1000 1000]
  by_contra! hx
  obtain ⟨R,hR,hC⟩ := rank_to_cuts k hk hm ht (pow_pos hk0 998) K E F hd hc hx
  have hg := graph_lift hC mm
  have hp := graph_pos (pow_pos hk0 _) (pow_pos hk0 _) (pow_pos hk0 _) hg
  have he : k*k*(k^1000*k^1000) = k^2002 := by
    rw [← pow_two, ← pow_add, ← pow_add]
  exact (graph_cost k R (by omega) hlog hp hg (planar_of_ports prices)).not_ge (hR.trans he.le)

def MatrixSupply : Prop := ∃ K : ℕ, ∀ k ≥ K, MM (k^420) (k^1000)

lemma large_log : ∃ B : ℕ, ∀ k ≥ B, 100000 ≤ Real.logb 2 (k : ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_ge ((2:ℝ) ^ (100000:ℕ))
  refine ⟨B,?_⟩
  intro k hk
  have hp : 0 < (2:ℝ)^(100000:ℕ) := pow_pos (by norm_num) _
  have h : (2:ℝ)^(100000:ℕ) ≤ k := hB.trans (by exact_mod_cast hk)
  have hl := Real.logb_le_logb_of_le (b:=2) (by norm_num) hp h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
  simpa only [mul_one,Nat.cast_ofNat] using hl

theorem block_bound (prices : PortPrices) (mm : MatrixSupply) : SingleBlock.BlockBound := by
  obtain ⟨B,hB⟩ := large_log
  obtain ⟨C,hC⟩ := mm
  intro k₀
  let k := max (max B C) (max k₀ 100000000)
  have hk : 100000000 ≤ k := by unfold k; omega
  exact assemble k₀ k (by unfold k; omega) hk (hC k (by unfold k; omega))
    (fun r hr H => graph_cost k r (by omega) (hB k (by unfold k; omega)) hr H
      (planar_of_ports prices))

end
end Geo
end

/- ---------- MMBridge ---------- -/
section
namespace Geo

/- The finite-rank form of the external square exponent bound.

For the complex field the three statements in openai/math are
    SpectralBooks.square_exponent,
    SpectralBooks.formalOmega_square_eq_omega,
    MatrixExponent.omega_lt_iff_rank.
Their combination, in the upper-bound direction, is written out below.
The coefficient convention is MatrixExponent.RankLE from RationalCircuits.lean.
The files were read at 0a7d702ba75db81ba09de7600adeefcd637588c1 under
lean/OAI/LinearAlgebra/.  This file does not import that separate project. -/

def SquareRankLE (n r : ℕ) : Prop :=
  ∃ a b c : Fin r → Fin n × Fin n → ℂ, ∀ x y z : Fin n × Fin n,
    ∑ i : Fin r, a i x * b i y * c i z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

def SquareExponentUpper : Prop :=
  ∀ s : ℝ, (9 : ℝ) / 4 < s →
    ∃ n r : ℕ, 2 ≤ n ∧ SquareRankLE n r ∧ (r : ℝ) < (n : ℝ) ^ s

lemma mm_of_square {n r : ℕ} (h : SquareRankLE n r) : MM n r := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨fun j a x => A j (x,a), fun j b y => B j (b,y), fun j u v => C j (u,v), ?_⟩
  intro a b x y u v
  simpa only [and_left_comm] using h (x,a) (b,y) (u,v)

lemma mm_down {n r q : ℕ} (h : MM n r) (hq : q ≤ n) : MM q r := by
  obtain ⟨A,B,C,h⟩ := h
  let e := Fin.castLEEmb hq
  refine ⟨fun j a x => A j (e a) (e x), fun j b y => B j (e b) (e y),
    fun j u v => C j (e u) (e v), ?_⟩
  intro a b x y u v
  simpa only [e.injective.eq_iff] using h (e a) (e b) (e x) (e y) (e u) (e v)

lemma mm_pad {n r t : ℕ} (h : MM n r) (ht : r ≤ t) : MM n t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨A,B,C,h⟩ := h
  let pad (U : Fin r → Fin n → Fin n → ℂ) : Fin (r+d) → Fin n → Fin n → ℂ :=
    Fin.addCases (motive := fun _ => Fin n → Fin n → ℂ) U (fun _ => 0)
  refine ⟨pad A, pad B, pad C, ?_⟩
  intro a b x y u v
  simpa [pad, Fin.sum_univ_add] using h a b x y u v

lemma and_indicator (p q r s t u : Prop) [Decidable p] [Decidable q] [Decidable r]
    [Decidable s] [Decidable t] [Decidable u] :
    ((if p ∧ q ∧ r then 1 else 0) * (if s ∧ t ∧ u then 1 else 0) : ℂ) =
      if (p ∧ s) ∧ (q ∧ t) ∧ (r ∧ u) then 1 else 0 := by
  have he : ((p ∧ q ∧ r) ∧ s ∧ t ∧ u) ↔ ((p ∧ s) ∧ (q ∧ t) ∧ (r ∧ u)) := by tauto
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, he]

lemma mm_mul {n r m t : ℕ} (h : MM n r) (h' : MM m t) : MM (n*m) (r*t) := by
  obtain ⟨A,B,C,h⟩ := h
  obtain ⟨A',B',C',h'⟩ := h'
  let e : Fin (n*m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let d : Fin (r*t) ≃ Fin r × Fin t := finProdFinEquiv.symm
  let mul (U : Fin r → Fin n → Fin n → ℂ) (V : Fin t → Fin m → Fin m → ℂ)
      (i : Fin (r*t)) (a x : Fin (n*m)) := U (d i).1 (e a).1 (e x).1 * V (d i).2 (e a).2 (e x).2
  refine ⟨mul A A', mul B B', mul C C', ?_⟩
  intro a b x y u v
  let X (l : Fin r) := A l (e a).1 (e x).1 * B l (e b).1 (e y).1 * C l (e u).1 (e v).1
  let Y (l : Fin t) := A' l (e a).2 (e x).2 * B' l (e b).2 (e y).2 * C' l (e u).2 (e v).2
  calc
    _ = ∑ i : Fin (r*t), X (d i).1 * Y (d i).2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold mul X Y
      ring
    _ = (∑ i, X i) * ∑ j, Y j := by
      rw [d.sum_comp (fun p => X p.1 * Y p.2), Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      unfold X Y
      rw [h, h']
      have he (s t : Fin (n*m)) : s = t ↔ (e s).1 = (e t).1 ∧ (e s).2 = (e t).2 :=
        e.injective.eq_iff.symm.trans Prod.ext_iff
      simp only [he a b, he x u, he y v]
      exact and_indicator _ _ _ _ _ _

lemma mm_powers {n r : ℕ} (h : MM n r) (j : ℕ) : MM (n^j) (r^j) := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 1, ?_⟩
    intro a b x y u v
    simp [Subsingleton.elim a b, Subsingleton.elim x u, Subsingleton.elim y v]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact mm_mul ih h

lemma mm_numeric {n r : ℕ} (h : (r : ℝ) < (n : ℝ) ^ ((19 : ℝ) / 8)) :
    r ^ 8 ≤ n ^ 19 := by
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg r) h.le 8
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (19 : ℝ) / 8 * (↑(8 : ℕ)) =
    (↑(19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  exact_mod_cast hp

theorem mm_seed (n r : ℕ) (hn : 2 ≤ n) (hr : SquareRankLE n r) (hp : r^8 ≤ n^19) :
    ∀ k ≥ n, MM (k^420) (k^1000) := by
  intro k hk
  have hk' : 1 ≤ k := by omega
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near (one_le_pow₀ hk' (n := 420))
    (show 1 < n by omega)
  refine mm_pad (mm_down (mm_powers (mm_of_square hr) (j+1)) hj'.le) ?_
  have hn' : n ^ (j+1) ≤ k ^ (420+1) := by
    rw [pow_succ, pow_succ k 420]
    exact Nat.mul_le_mul hj hk
  apply (Nat.pow_le_pow_iff_left (show 8 ≠ 0 by decide)).mp
  calc
    (r ^ (j+1)) ^ 8 = (r ^ 8) ^ (j+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (j+1)]
    _ ≤ (n ^ 19) ^ (j+1) := Nat.pow_le_pow_left hp _
    _ = (n ^ (j+1)) ^ 19 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 19]
    _ ≤ (k ^ (420+1)) ^ 19 := Nat.pow_le_pow_left hn' _
    _ ≤ (k ^ 1000) ^ 8 := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hk' (by decide)

theorem mm_eventually (h : SquareExponentUpper) :
    ∃ K : ℕ, ∀ k ≥ K, MM (k^420) (k^1000) := by
  obtain ⟨n, r, hn, hr, hp⟩ := h (19 / 8) (by norm_num)
  exact ⟨n, mm_seed n r hn hr (mm_numeric hp)⟩

end Geo
end

/- ---------- GeometricRank ---------- -/
section
/-!
Geometric lower bound for the second tensor in MO-444412.
Local research by XIE JIN with OpenAI Codex.

The proof starts from two external inputs. Both remain explicit hypotheses.
  PortPrices is an eight-port consequence of planar spectral prices.
  Seed requires just one finite matrix multiplication decomposition.
-/
namespace Geo
open OMA.S_mo_444412
set_option exponentiation.threshold 3000

def Seed : Prop := ∃ n r : ℕ, 2 ≤ n ∧ SquareRankLE n r ∧ r^8 ≤ n^19

theorem seed_of_square (upper : SquareExponentUpper) : Seed := by
  obtain ⟨n,r,hn,hr,hp⟩ := upper (19/8) (by norm_num)
  exact ⟨n,r,hn,hr,mm_numeric hp⟩

theorem supply_of_seed (seed : Seed) : MatrixSupply := by
  obtain ⟨n,r,hn,hr,hp⟩ := seed
  exact ⟨n,mm_seed n r hn hr hp⟩

/-- Uniform in all choices of the independent coefficients of the second array. -/
theorem geometric_lower (prices : PortPrices) (seed : Seed) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ s : Space (k^1000) (k^500) (k^998),
      AlgebraicIndependent ℚ s → k*k^2000 ≤ k*rank (asArray s) + k^2000 := by
  obtain ⟨B,hB⟩ := large_log
  obtain ⟨C,hC⟩ := supply_of_seed seed
  refine ⟨max (max B C) 100000000,?_⟩
  intro k hk
  exact array_lower prices k (by omega) (hB k (by omega)) (hC k (by omega))

theorem block_from_inputs (prices : PortPrices) (seed : Seed) :
    SingleBlock.BlockBound :=
  block_bound prices (supply_of_seed seed)

theorem negative_from_inputs (prices : PortPrices) (seed : Seed) :
    ¬ (OMA.S_mo_444412.weakStatement) :=
  SingleBlock.negative Rectangle.rectangle (block_from_inputs prices seed)

theorem not_H2_from_inputs (prices : PortPrices) (seed : Seed) :
    ¬ OMA.R_mo_444412_R1.H2 :=
  fun h => negative_from_inputs prices seed (OMA.R_mo_444412_R1.main OMA.solution h)

theorem block_from_exponent (prices : PortPrices) (upper : SquareExponentUpper) :
    SingleBlock.BlockBound :=
  block_from_inputs prices (seed_of_square upper)

end Geo

#check Geo.geometric_lower
#check Geo.block_from_inputs
#check Geo.negative_from_inputs
#check Geo.not_H2_from_inputs
#print axioms Geo.independent_deriv
#print axioms Geo.realize
#print axioms Geo.differential
#print axioms Geo.generic_kernel
#print axioms Geo.twirl
#print axioms Geo.irreducible
#print axioms Geo.saturate
#print axioms Geo.merge
#print axioms Geo.rank_to_cuts
#print axioms Geo.graph_lift
#print axioms Geo.cut_bound
#print axioms Geo.price_gap
#print axioms Geo.planar_of_ports
#print axioms Geo.graph_cost
#print axioms Geo.mm_seed
#print axioms Geo.mm_eventually
#print axioms Geo.block_at
#print axioms Geo.array_kernel
#print axioms Geo.array_lower
#print axioms Geo.geometric_lower
#print axioms Geo.block_from_inputs
#print axioms Geo.block_from_exponent
#print axioms Geo.negative_from_inputs
#print axioms Geo.not_H2_from_inputs
end

/- ---------- EightSlots ---------- -/
section
namespace Geo

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

noncomputable section
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
abbrev Slot := ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2))

def pt (u : Site) : Plane2 := !₂[u.1,u.2]

lemma pt_distance (u v : Site) : dist (pt u) (pt v) = separation u v := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, pt, separation, Real.dist_eq]

lemma pt_circle {x : Site} (hx : OnCircle x) : dist (pt x) 0 ≤ 1 := by
  have he : pt (0,0) = 0 := by ext i; fin_cases i <;> simp [pt]
  rw [← he, pt_distance]
  simp [separation,show x.1 ^ 2 + x.2 ^ 2 = 1 from hx]

def positions (s : Places) : Slot → Plane2 :=
  Sum.elim (Sum.elim ![pt s.a,pt s.b] ![pt s.c,pt s.d])
    (Sum.elim ![pt s.e,pt s.f] ![pt s.g,pt s.h])

lemma pos_circle {s : Places} (hc : CircleSites s) : ∀ i, dist (positions s i) 0 ≤ 1 := by
  rcases hc with ⟨ha,hb,hc,hd,he,hf,hg,hh⟩
  rintro ((i|i)|(i|i)) <;> fin_cases i <;> apply pt_circle <;> assumption

abbrev lens (I J K L : Type) : Slot → Type :=
  Sum.elim (Sum.elim (fun _ => I) (fun _ => J)) (Sum.elim (fun _ => K) (fun _ => L))

variable {I J K L : Type}

def unpack (x : ∀ i, lens I J K L i) : Eight I J K L :=
  ⟨x (.inl (.inl 0)), x (.inl (.inl 1)), x (.inl (.inr 0)), x (.inl (.inr 1)),
   x (.inr (.inl 0)), x (.inr (.inl 1)), x (.inr (.inr 0)), x (.inr (.inr 1))⟩

lemma depends_here (s : Places) (p : Site) (U : Array8 I J K L) (H : LocalAt s p U)
    (x y : ∀ i, lens I J K L i) (h : ∀ i, positions s i = pt p → x i = y i) :
    U (unpack x) = U (unpack y) := by
  apply H
  · intro e; exact h (.inl (.inl 0)) (congrArg pt e)
  · intro e; exact h (.inl (.inl 1)) (congrArg pt e)
  · intro e; exact h (.inl (.inr 0)) (congrArg pt e)
  · intro e; exact h (.inl (.inr 1)) (congrArg pt e)
  · intro e; exact h (.inr (.inl 0)) (congrArg pt e)
  · intro e; exact h (.inr (.inl 1)) (congrArg pt e)
  · intro e; exact h (.inr (.inr 0)) (congrArg pt e)
  · intro e; exact h (.inr (.inr 1)) (congrArg pt e)

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

instance instLens (i : Slot) : Fintype (lens I J K L i) := by
  rcases i with ((i|i)|(i|i))
  · exact inferInstanceAs (Fintype I)
  · exact inferInstanceAs (Fintype J)
  · exact inferInstanceAs (Fintype K)
  · exact inferInstanceAs (Fintype L)

def asRaw (T : Array8 I J K L) : Raw.{0} Slot ℂ :=
  ⟨lens I J K L,instLens,fun i => T (unpack i)⟩

lemma port_move (P : SpectralPlacementPrices ℂ Plane2) (s t : Places)
    (T : Array8 I J K L) :
    P.price (asRaw T) (positions s) ≤ P.price (asRaw T) (positions t) +
        (separation s.a t.a + separation s.b t.b) * Real.logb 2 (Fintype.card I) +
        (separation s.c t.c + separation s.d t.d) * Real.logb 2 (Fintype.card J) +
        (separation s.e t.e + separation s.f t.f) * Real.logb 2 (Fintype.card K) +
        (separation s.g t.g + separation s.h t.h) * Real.logb 2 (Fintype.card L) := by
  have hh := P.transport (asRaw T) (positions s) (positions t)
  rw [Real.dist_eq] at hh
  have h := (le_abs_self _).trans hh
  simp only [Fintype.sum_sum_type,Fin.sum_univ_two] at h
  have d (a b : Site) := pt_distance a b
  simp only [asRaw,positions,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,
    Matrix.cons_val_one,d,lens] at h
  rw [sub_le_iff_le_add'] at h
  simp only [add_mul,add_assoc] at h ⊢
  exact h

end
end Geo
end

/- ---------- HubReal ---------- -/
section
namespace Geo

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- A wire may have unused auxiliary sites. The two endpoint maps are allowed
to act at the same site. -/
lemma hub_restricts {I J : Type} [Fintype I] [Fintype J] {r : ℕ}
    (σ : I → J) (loc : Fin 2 → J) (T : Raw.{0} I ℂ) (x₀ : ∀ i, T.Leg i)
    (U V : Fin r → ((i : I) → T.Leg i) → ℂ)
    (hu : ∀ l x y, (∀ i, σ i = loc 0 → x i = y i) → U l x = U l y)
    (hv : ∀ l x y, (∀ i, σ i = loc 1 → x i = y i) → V l x = V l y)
    (ht : ∀ x, T.coeff x = ∑ l, U l x * V l x) :
    (T.group σ).Restricts ((Raw.diagonal (Fin 2) ℂ (Fin r)).group loc) := by
  classical
  let W := (Raw.diagonal (Fin 2) ℂ (Fin r)).group loc
  let term (l : Fin r) (j : J) : W.Leg j := fun _ => l
  have hterm : W.coeff = Crossing.basisTensor term := by
    funext y
    change (∑ l : Fin r, if (fun k => y (loc k) ⟨k,rfl⟩) = (fun _ => l)
               then (1 : ℂ) else 0) = ∑ l, if y = term l then 1 else 0
    refine Finset.sum_congr rfl fun l _ => ?_
    have he : (fun k => y (loc k) ⟨k,rfl⟩) = (fun _ => l) ↔ y = term l := by
      constructor
      · intro h
        funext j k
        rcases k with ⟨k, rfl⟩
        exact congrFun h k
      · rintro rfl
        rfl
    simp only [he]
  change Crossing.IsRestriction (T.group σ).coeff W.coeff
  rw [hterm, Crossing.restriction_basisTensor_iff]
  let fill (j : J) (b : (T.group σ).Leg j) (i : I) : T.Leg i :=
    if h : σ i = j then b ⟨i,h⟩ else x₀ i
  let MU (j : J) (b : (T.group σ).Leg j) (a : W.Leg j) : ℂ :=
    if h : loc 0 = j then U (a ⟨0,h⟩) (fill j b) else 1
  let MV (j : J) (b : (T.group σ).Leg j) (a : W.Leg j) : ℂ :=
    if h : loc 1 = j then V (a ⟨1,h⟩) (fill j b) else 1
  refine ⟨fun j b a => MU j b a * MV j b a, fun x => ?_⟩
  let y (i : I) := x (σ i) ⟨i,rfl⟩
  have hf (j : J) (i : I) (hi : σ i = j) : y i = fill j (x j) i := by
    subst j
    simp [fill, y]
  change T.coeff y = _
  rw [ht]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.prod_eq_single (loc 0)]
    · simp only [MU, dite_eq_left rfl]
      exact hu l _ _ (hf _)
    · intro j _ hj
      simp [MU, Ne.symm hj]
    · simp
  · rw [Finset.prod_eq_single (loc 1)]
    · simp only [MV, dite_eq_left rfl]
      exact hv l _ _ (hf _)
    · intro j _ hj
      simp [MV, Ne.symm hj]
    · simp

lemma hub_binary_ne : (Raw.diagonal (Fin 2) ℂ (Fin 2)).coeff ≠ 0 := by
  classical
  intro hzero
  have h := congrFun hzero (fun _ => (0 : Fin 2))
  have he (a : Fin 2) : (fun _ : Fin 2 => (0 : Fin 2)) = (fun _ => a) ↔ 0 = a :=
    ⟨fun h => congrFun h 0, by rintro rfl; rfl⟩
  change (Raw.diagonal (Fin 2) ℂ (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : ℂ) at h
  simp [Raw.diagonal, he] at h

/-- A decomposition with one rank label can be generated at two hubs, even
when some legs are unused by both maps or the tensor is zero. -/
theorem two_hub {I : Type} [Fintype I] {r : ℕ}
    (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    (s : I → EuclideanSpace ℝ (Fin 2)) (p q : EuclideanSpace ℝ (Fin 2)) (T : Raw.{0} I ℂ)
    (U V : Fin r → ((i : I) → T.Leg i) → ℂ) (hr : 0 < r)
    (hu : ∀ l x y, (∀ i, s i = p → x i = y i) → U l x = U l y)
    (hv : ∀ l x y, (∀ i, s i = q → x i = y i) → V l x = V l y)
    (ht : ∀ x, T.coeff x = ∑ l, U l x * V l x) :
    P.price T s ≤ dist p q * Real.logb 2 r := by
  classical
  by_cases hT : T.coeff = 0
  · rw [P.zero_tensor T hT]
    exact mul_nonneg dist_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hr))
  obtain ⟨x₀, _⟩ : ∃ x, T.coeff x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  obtain ⟨a,b,hab⟩ := exists_pair_ne (EuclideanSpace ℝ (Fin 2))
  let sites := insert p (insert q (insert a (insert b (Finset.univ.image s))))
  let : Nontrivial (↥sites) :=
    ⟨⟨⟨a, by simp [sites]⟩, ⟨b, by simp [sites]⟩, fun h => hab (congrArg Subtype.val h)⟩⟩
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let e : (↥sites) ↪ EuclideanSpace ℝ (Fin 2) := ⟨Subtype.val, Subtype.val_injective⟩
  let σ : I → (↥sites) := fun i => ⟨s i, by simp [sites]⟩
  let loc : Fin 2 → (↥sites) := ![⟨p, by simp [sites]⟩, ⟨q, by simp [sites]⟩]
  have hres := hub_restricts σ loc T x₀ U V
    (fun l x y h => hu l x y (fun i hi => h i (Subtype.ext hi)))
    (fun l x y h => hv l x y (fun i hi => h i (Subtype.ext hi))) ht
  obtain ⟨φ, hc, hn⟩ := P.normalized_group e
  let c := P.price (Raw.diagonal (↥sites) ℂ (Fin 2)) e
  have hd : rawLogPrice φ c ((Raw.diagonal (Fin 2) ℂ (Fin 2)).group loc) = dist p q :=
    (hn loc _ hub_binary_ne).symm.trans (P.wire (e ∘ loc))
  have h := rawLogPrice_mono φ hc.le hres
  rw [rawLogPrice_group_diagonal, Fintype.card_fin, hd] at h
  exact (hn σ T hT).trans_le h

end Geo
end

/- ---------- AddReal ---------- -/
section
namespace Geo

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- The two-summand inequality on fixed index spaces. -/
lemma log_price_add {I : Type} [Fintype I] [Nonempty I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    {c : ℝ} (hc : 0 ≤ c) {A : I → Type} [∀ i, Fintype (A i)]
    (U V : ((i : I) → A i) → ℂ) :
    rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      max (rawLogPrice φ c ⟨A, inferInstance, U⟩)
        (rawLogPrice φ c ⟨A, inferInstance, V⟩) + c := by
  by_cases hz : U + V = 0
  · rw [rawLogPrice_zero φ c _ hz]
    exact add_nonneg ((rawLogPrice_nonneg φ hc _).trans (le_max_left _ _)) hc
  let T : Fin 2 → ((i : I) → A i) → ℂ := ![U,V]
  have hs : ∑ j, T j = U + V := Fin.sum_univ_two T
  obtain ⟨j, _, hj⟩ := ordinary_sum_logb_le φ T (by rwa [hs]) hc
  rw [hs, Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at hj
  refine hj.trans (add_le_add_left ?_ _)
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The binary diagonal can be sent from the origin to the occupied sites. -/
lemma diag_price_le (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    {J : Type} [Fintype J] (x : J → EuclideanSpace ℝ (Fin 2))
    (hx : ∀ j, dist (x j) 0 ≤ 1) (hj : Fintype.card J ≤ 8) :
    P.price (Raw.diagonal J ℂ (Fin 2)) x ≤ 8 := by
  have ht := P.transport (Raw.diagonal J ℂ (Fin 2)) x (fun _ => 0)
  rw [P.collapsed, Real.dist_eq, sub_zero] at ht
  calc
    _ ≤ _ := (le_abs_self _).trans ht
    _ ≤ ∑ _j : J, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa [Raw.diagonal, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hx j
    _ ≤ 8 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hj

/-- Ordinary sums cost at most eight additional bits for eight unit-ball positions.
Indices sharing a position are grouped before applying the normalization. -/
theorem price_add (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    {I : Type} [Fintype I] (s : I → EuclideanSpace ℝ (Fin 2))
    (hs : ∀ i, dist (s i) 0 ≤ 1) (hi : Fintype.card I = 8)
    {A : I → Type} [∀ i, Fintype (A i)] (U V : ((i : I) → A i) → ℂ) :
    P.price ⟨A, inferInstance, U + V⟩ s ≤
      max (P.price ⟨A, inferInstance, U⟩ s) (P.price ⟨A, inferInstance, V⟩ s) + 8 := by
  classical
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let σ := Set.rangeFactorization s
  let x : Set.range s ↪ EuclideanSpace ℝ (Fin 2) := ⟨Subtype.val, Subtype.val_injective⟩
  rcases subsingleton_or_nontrivial (Set.range s) with h | h
  · obtain ⟨i⟩ := ‹Nonempty I›
    have he : s = fun _ => s i := funext fun j =>
      congrArg (fun a => x a) (Subsingleton.elim (σ j) (σ i))
    rw [he, P.collapsed, P.collapsed, P.collapsed]
    norm_num
  have hx (j : Set.range s) : dist (x j) 0 ≤ 1 := by
    rcases j with ⟨_, i, rfl⟩
    exact hs i
  have hd := diag_price_le P x hx ((Fintype.card_range_le s).trans_eq hi)
  obtain ⟨φ, hc, hh⟩ := P.normalized_group x
  let ψ := groupSpectralPoint σ Set.rangeFactorization_surjective φ
  let c := P.price (Raw.diagonal (Set.range s) ℂ (Fin 2)) x
  have he (T : Raw.{0} I ℂ) : P.price T s = rawLogPrice ψ c T := by
    by_cases hz : T.coeff = 0
    · rw [P.zero_tensor _ hz, rawLogPrice_zero _ _ _ hz]
    exact hh σ T hz
  rw [he, he, he]
  exact (log_price_add ψ hc.le U V).trans (add_le_add_right hd _)

end Geo
end

/- ---------- WiresReal ---------- -/
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace Geo
noncomputable section

/-- Extra unoccupied sites allow the same normalization even in the collapsed case. -/
lemma cover_places {A X : Type} [Fintype A] [Nontrivial X] (x : A → X) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nontrivial J) (y : J ↪ X) (σ : A → J), x = y ∘ σ := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  let s := insert p (insert q (Finset.univ.image x))
  have h : Nontrivial ↥s :=
    ⟨⟨⟨p, by simp [s]⟩, ⟨q, by simp [s]⟩, fun he => hpq (congrArg Subtype.val he)⟩⟩
  exact ⟨↥s, inferInstance, h, ⟨Subtype.val, Subtype.val_injective⟩,
    fun i => ⟨x i, by simp [s]⟩, rfl⟩

def wsplit {A B : Type} (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ) : Raw.{0} (A ⊕ B) ℂ where
  Leg := Sum.elim X.Leg Y.Leg
  finiteLeg := fun i => match i with
    | .inl a => X.finiteLeg a
    | .inr b => Y.finiteLeg b
  coeff := fun x => X.coeff (fun i => x (.inl i)) * Y.coeff (fun j => x (.inr j))

lemma wsplit_ne {A B : Type} (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ)
    (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) : (wsplit X Y).coeff ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  let z : ∀ i, (wsplit X Y).Leg i := fun i => match i with
    | .inl a => u a
    | .inr b => v b
  intro e
  exact mul_ne_zero (show X.coeff u ≠ 0 from hu) (show Y.coeff v ≠ 0 from hv) (congrFun e z)

lemma wsplit_group {A B J : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty J]
    (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ) (σ : A ⊕ B → J) :
    ofRaw ((wsplit X Y).group σ) =
      ofRaw ((X.group (σ ∘ Sum.inl)).mul (Y.group (σ ∘ Sum.inr))) := by
  let S := (wsplit X Y).group σ
  let U := X.group (σ ∘ Sum.inl)
  let V := Y.group (σ ∘ Sum.inr)
  let fst (j : J) (x : S.Leg j) : U.Leg j := fun t => x ⟨.inl t.1, t.2⟩
  let snd (j : J) (x : S.Leg j) : V.Leg j := fun t => x ⟨.inr t.1, t.2⟩
  let join (j : J) (x : U.Leg j × V.Leg j) : S.Leg j := fun t => match t with
    | ⟨.inl a,h⟩ => x.1 ⟨a,h⟩
    | ⟨.inr b,h⟩ => x.2 ⟨b,h⟩
  let e (j : J) : S.Leg j ≃ (U.mul V).Leg j := {
    toFun := fun x => (fst j x, snd j x)
    invFun := join j
    left_inv := by
      intro x
      funext ⟨k,h⟩
      cases k <;> rfl
    right_inv := by
      intro y
      apply Prod.ext <;> funext ⟨k,h⟩ <;> rfl }
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent e (by intro x; rfl))

lemma wsplit_price {A B Z : Type} [Fintype A] [Fintype B] [MetricSpace Z] [Nontrivial Z]
    (P : SpectralPlacementPrices ℂ Z) (X : Raw.{0} A ℂ) (Y : Raw.{0} B ℂ)
    (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) (x : A ⊕ B → Z) :
    P.price (wsplit X Y) x =
      P.price X (x ∘ Sum.inl) + P.price Y (x ∘ Sum.inr) := by
  obtain ⟨J, hJ, hnJ, y, σ, rfl⟩ := cover_places x
  obtain ⟨φ, _, hp⟩ := P.normalized_group y
  change P.price _ (y ∘ σ) =
    P.price X (y ∘ (σ ∘ Sum.inl)) + P.price Y (y ∘ (σ ∘ Sum.inr))
  rw [hp σ _ (wsplit_ne X Y hx hy), hp _ X hx, hp _ Y hy, wsplit_group]
  exact rawLogPrice_mul φ _ _ _
    ((X.group_ne_zero_iff _).mpr hx) ((Y.group_ne_zero_iff _).mpr hy)

lemma wire_coeff (I : Type) [Fintype I] [DecidableEq I] (x : Fin 2 → I) :
    (Raw.diagonal (Fin 2) ℂ I).coeff x = if x 0 = x 1 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at (K := ℂ) (1 : Fin 2) x]
  congr 1
  exact propext ⟨fun h => h 0, fun h i => by fin_cases i <;> first | exact h | rfl⟩

lemma wire_ne (I : Type) [Fintype I] [Nonempty I] :
    (Raw.diagonal (Fin 2) ℂ I).coeff ≠ 0 := by
  classical
  intro he
  let i := Classical.arbitrary I
  have e := congrFun he (fun _ => i)
  change (Raw.diagonal (Fin 2) ℂ I).coeff (fun _ => i) = (0 : ℂ) at e
  simp [wire_coeff] at e

lemma wire_price {Z : Type} [MetricSpace Z] [Nontrivial Z]
    (P : SpectralPlacementPrices ℂ Z) (I : Type) [Fintype I] [Nonempty I] (x : Fin 2 → Z) :
    P.price (Raw.diagonal (Fin 2) ℂ I) x = dist (x 0) (x 1) * Real.logb 2 (Fintype.card I) := by
  rw [← P.wire x]
  obtain ⟨J, hJ, hnJ, y, σ, rfl⟩ := cover_places x
  obtain ⟨φ, _, hp⟩ := P.normalized_group y
  rw [hp σ _ (wire_ne I), hp σ _ (wire_ne (Fin 2))]
  exact rawLogPrice_group_diagonal φ σ _ (α := I)

def fourWires (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L] :
    Raw.{0} ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) ℂ :=
  wsplit (wsplit (Raw.diagonal (Fin 2) ℂ I) (Raw.diagonal (Fin 2) ℂ J))
    (wsplit (Raw.diagonal (Fin 2) ℂ K) (Raw.diagonal (Fin 2) ℂ L))

lemma fourWires_price (P : SpectralPlacementPrices ℂ (EuclideanSpace ℝ (Fin 2)))
    (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Nonempty I] [Nonempty J] [Nonempty K] [Nonempty L]
    (x : ((Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)) → EuclideanSpace ℝ (Fin 2)) :
    P.price (fourWires I J K L) x =
      dist (x (.inl (.inl 0))) (x (.inl (.inl 1))) * Real.logb 2 (Fintype.card I) +
      dist (x (.inl (.inr 0))) (x (.inl (.inr 1))) * Real.logb 2 (Fintype.card J) +
      dist (x (.inr (.inl 0))) (x (.inr (.inl 1))) * Real.logb 2 (Fintype.card K) +
      dist (x (.inr (.inr 0))) (x (.inr (.inr 1))) * Real.logb 2 (Fintype.card L) := by
  unfold fourWires
  rw [wsplit_price P _ _ (wsplit_ne _ _ (wire_ne I) (wire_ne J))
    (wsplit_ne _ _ (wire_ne K) (wire_ne L)), wsplit_price P _ _ (wire_ne I) (wire_ne J),
    wsplit_price P _ _ (wire_ne K) (wire_ne L)]
  simp only [wire_price, Function.comp_apply, add_assoc]

end
end Geo
end

/- ---------- PlaneLink ---------- -/
section
/-! Adapters for the actual upstream structures (ported to Lean 4.33.1).
Neither of the two deep existence/theorem inputs is postulated globally.
-/

namespace Geo
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OMA.S_mo_444412

lemma raw_eq {I : Type} {A : I → Type} (f g : ∀ i, Fintype (A i))
    (T U : ((i : I) → A i) → ℂ) (h : ∀ x, T x = U x) :
    (⟨A,f,T⟩ : Raw.{0} I ℂ) = ⟨A,g,U⟩ := by
  rw [funext h,Subsingleton.elim f g]

lemma wire_eight {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    (a : Fin 2 → I) (b : Fin 2 → J) (c : Fin 2 → K) (d : Fin 2 → L) :
    (if a 0 = a 1 ∧ b 0 = b 1 ∧ c 0 = c 1 ∧ d 0 = d 1 then (1:ℂ) else 0) =
    ((Raw.diagonal (Fin 2) ℂ I).coeff a * (Raw.diagonal (Fin 2) ℂ J).coeff b) *
    ((Raw.diagonal (Fin 2) ℂ K).coeff c * (Raw.diagonal (Fin 2) ℂ L).coeff d) := by
  rw [Geo.wire_coeff I,Geo.wire_coeff J,Geo.wire_coeff K,Geo.wire_coeff L]
  by_cases h : a 0 = a 1 <;> by_cases i : b 0 = b 1 <;>
    by_cases j : c 0 = c 1 <;> by_cases l : d 0 = d 1 <;> simp [h,i,j,l]

set_option maxHeartbeats 1400000 in
lemma raw_paired (I J K L : Type) [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] :
    asRaw (paired : Array8 I J K L) = fourWires I J K L := by
  apply raw_eq (A:=lens I J K L)
  intro x
  exact wire_eight (I:=I) (J:=J) (K:=K) (L:=L)
    (fun i => x (.inl (.inl i))) (fun i => x (.inl (.inr i)))
    (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i)))

theorem ports_of_plane (P : SpectralPlacementPrices ℂ Plane2) : PortPrices := by
  intro I J K L _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨fun s T => P.price (asRaw T) (positions s),?_,?_,?_,?_,?_⟩
  · intro s
    exact P.zero_tensor (asRaw (0 : Array8 I J K L)) rfl (positions s)
  · intro s
    change P.price (asRaw (paired : Array8 I J K L)) (positions s) = _
    rw [raw_paired I J K L,fourWires_price]
    simp only [positions,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,
      Matrix.cons_val_one,pt_distance]
  · intro s hc U V
    exact price_add P (positions s) (pos_circle hc)
      (by simp [Slot]) (A := lens I J K L)
      (fun x => U (unpack x)) (fun x => V (unpack x))
  · exact port_move P
  · intro s p q r hr U V hu hv
    rw [← pt_distance]
    exact two_hub P (positions s) (pt p) (pt q)
      (asRaw (fun j => ∑ i, U i j * V i j))
      (fun l x => U l (unpack x)) (fun l x => V l (unpack x)) hr
      (fun l => depends_here s p (U l) (hu l))
      (fun l => depends_here s q (V l) (hv l)) (fun _ => rfl)

open OAI.LinearAlgebra.MatrixExponent

lemma seed_of_omega (ho : OAI.LinearAlgebra.MatrixExponent.omega ℂ < 19/8) : Seed := by
  obtain ⟨n,r,hn,hw,hp⟩ := omega_lt_iff_rank.mp ho
  exact ⟨n,r,hn,hw,mm_numeric hp⟩

theorem from_plane (P : SpectralPlacementPrices ℂ Plane2)
    (ho : OAI.LinearAlgebra.MatrixExponent.omega ℂ < 19/8) :
    SingleBlock.BlockBound :=
  block_from_inputs (ports_of_plane P) (seed_of_omega ho)

theorem from_plane_array (P : SpectralPlacementPrices ℂ Plane2)
    (ho : OAI.LinearAlgebra.MatrixExponent.omega ℂ < 19/8) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ s : Space (k^1000) (k^500) (k^998),
      AlgebraicIndependent ℚ s → k*k^2000 ≤ k*rank (asArray s) + k^2000 :=
  geometric_lower (ports_of_plane P) (seed_of_omega ho)

end Geo
end


namespace Geo
open OMA.S_mo_444412
open OAI.LinearAlgebra
open OAI.LinearAlgebra.SpectralBooks

theorem matrix_bound : OAI.LinearAlgebra.MatrixExponent.omega ℂ < 19/8 :=
  (OAI.LinearAlgebra.MatrixExponent.upper_bound ℂ).trans_lt (by norm_num)

theorem matrix_seed : Seed := seed_of_omega matrix_bound

theorem only_plane (P : SpectralPlacementPrices ℂ Plane2) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ s : Space (k^1000) (k^500) (k^998),
      AlgebraicIndependent ℚ s → k*k^2000 ≤ k*rank (asArray s) + k^2000 :=
  from_plane_array P matrix_bound

theorem block_via_plane (P : SpectralPlacementPrices ℂ Plane2) :
    SingleBlock.BlockBound :=
  from_plane P matrix_bound

theorem question_via_plane (P : SpectralPlacementPrices ℂ Plane2) :
    ¬ OMA.S_mo_444412.weakStatement :=
  SingleBlock.negative Rectangle.rectangle (block_via_plane P)

theorem not_H2_via_plane (P : SpectralPlacementPrices ℂ Plane2) :
    ¬ OMA.R_mo_444412_R1.H2 :=
  fun h => question_via_plane P (OMA.R_mo_444412_R1.main OMA.solution h)

end Geo

#check Geo.matrix_bound
#check Geo.matrix_seed
#check Geo.only_plane
#check Geo.block_via_plane
#check Geo.question_via_plane
#check Geo.not_H2_via_plane
#print axioms OAI.LinearAlgebra.MatrixExponent.upper_bound
#print axioms Geo.matrix_bound
#print axioms Geo.matrix_seed
#print axioms Geo.only_plane
#print axioms Geo.block_via_plane
#print axioms Geo.question_via_plane
#print axioms Geo.not_H2_via_plane
