-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.NaiveAlgorithm
import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.RecursiveBlockPrograms
import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.ProgramComposition
import Mathlib.Algebra.MvPolynomial.Monad
import OAI.LinearAlgebra.MatrixMultiplication.Arithmetic.Padding
import OAI.Fused.B0035a
import Mathlib.Tactic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import OAI.Fused.B0035ba
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.MvPolynomial.Degrees
import OAI.LinearAlgebra.SpectralBooks.BorderBaseChange

-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalCircuit
section
/-! # Formal polynomial semantics for division-free arithmetic circuits

Registers in the repository's straight-line programs can be interpreted in the
polynomial ring on the inputs. This distinguishes formal identities over a finite
field from equality of polynomial functions on its rational points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators
noncomputable section

variable {F I R : Type*} [CommRing F]

/-- The polynomial produced at one gate from the polynomials in its registers. -/
def gatePolynomial (g : Gate F I R) (v : R → MvPolynomial I F) : MvPolynomial I F :=
  g.casesOn (fun c => C c) (fun i => X i)
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- Formal polynomial in each register of a straight-line program. -/
def registerPolynomial : {r : ℕ} → Program F I r → Fin r → MvPolynomial I F
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gatePolynomial g (registerPolynomial p)) (registerPolynomial p)

@[simp] theorem registerPolynomial_zero {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    registerPolynomial (p.step g) 0 = gatePolynomial g (registerPolynomial p) := rfl

@[simp] theorem registerPolynomial_succ {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r))
    (i : Fin r) : registerPolynomial (p.step g) i.succ = registerPolynomial p i := rfl

/-- Formal correctness in the paper, including over a finite ground field. -/
def FormalCorrect {a b c : ℕ} (P : MatrixAlgorithm F a b c) : Prop :=
  ∀ i k, registerPolynomial P.program (P.output i k) =
    ∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k))

private theorem gatePolynomial_mapRegister {S : Type*} (f : R → S)
    (v : S → MvPolynomial I F) (g : Gate F I R) :
    gatePolynomial (g.mapRegister f) v = gatePolynomial g (v ∘ f) := by
  cases g <;> rfl

theorem registerPolynomial_append_new {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin s) :
    registerPolynomial (p.append q) (Program.newIndex r s i) = registerPolynomial q i := by
  induction q with
  | nil => exact i.elim0
  | @step s q g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Program.append, Program.newIndex_zero, registerPolynomial_zero,
        gatePolynomial_mapRegister]
      congr 1
      exact funext ih
    · simpa only [Program.append, Program.newIndex_succ, registerPolynomial_succ] using ih j

theorem registerPolynomial_append_old {r s : ℕ} (p : Program F I r)
    (q : Program F I s) (i : Fin r) :
    registerPolynomial (p.append q) (Program.oldIndex r s i) = registerPolynomial p i := by
  induction q with
  | nil => simp [Program.append]
  | @step s q g ih =>
    simpa only [Program.append, Program.oldIndex_succ, registerPolynomial_succ] using ih

end

noncomputable section

variable {F I : Type*} [Field F]

-- Keep the matcher name exported by earlier builds of this module.
set_option linter.auxLemma false in
abbrev expressionPolynomial.match_1 := @Expression.cost.match_1

theorem registerPolynomial_compile (e : Expression F I) :
    registerPolynomial e.compile.program e.compile.output = expressionPolynomial e := by
  induction e <;> simp_all [Expression.compile, expressionPolynomial, gatePolynomial,
    registerPolynomial_append_old, registerPolynomial_append_new]

private theorem registerPolynomial_compileFinFamily (n : ℕ) (f : Fin n → Expression F I)
    (i : Fin n) :
    registerPolynomial (Expression.compileFinFamily n f).program
      ((Expression.compileFinFamily n f).output i) = expressionPolynomial (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Expression.compileFinFamily, registerPolynomial_append_old, registerPolynomial_compile]
    · simp [Expression.compileFinFamily, registerPolynomial_append_new, ih]

theorem registerPolynomial_compileFamily {O : Type*} [Fintype O]
    (f : O → Expression F I) (i : O) :
    registerPolynomial (Expression.compileFamily f).program ((Expression.compileFamily f).output i)
      = expressionPolynomial (f i) := by
  simp [Expression.compileFamily, registerPolynomial_compileFinFamily]

theorem expressionPolynomial_sumFin {n : ℕ} (f : Fin n → Expression F I) :
    expressionPolynomial (Expression.sumFin f) = ∑ i, expressionPolynomial (f i) := by
  induction n with
  | zero => simp [Expression.sumFin, expressionPolynomial]
  | succ n ih => simp [Expression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

/-- The usual entrywise algorithm computes the formal matrix product over every field. -/
theorem formalCorrect_naiveAlgorithm (F : Type*) [Field F] (a b c : ℕ) :
    FormalCorrect (naiveAlgorithm (F := F) a b c) := by
  intro i k
  simp [naiveAlgorithm, registerPolynomial_compileFamily, naiveEntry, expressionPolynomial_sumFin,
    expressionPolynomial]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalLinearExpr
section
/-! # Formal polynomials computed by families of linear expressions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
open scoped BigOperators

noncomputable section

variable {F I O : Type*} [Field F]

private theorem expressionPolynomial_linear_sumFin (n : ℕ) (f : Fin n → Expression F I) :
    expressionPolynomial (LinearExpression.sumFin n f) = ∑ i, expressionPolynomial (f i) := by
  induction n with
  | zero => simp [LinearExpression.sumFin, expressionPolynomial]
  | succ n ih => simp [LinearExpression.sumFin, expressionPolynomial, ih, Fin.sum_univ_succ]

/-- A linear expression compiles to its coefficient-weighted sum of input variables. -/
theorem expressionPolynomial_linear {Term : Type*} [Fintype Term]
    (a : Term → F) (wire : Term → I) :
    expressionPolynomial (LinearExpression.linear a wire) = ∑ i, C (a i) * X (wire i) := by
  rw [LinearExpression.linear, expressionPolynomial_linear_sumFin]
  exact (Fintype.equivFin Term).symm.sum_comp (fun i => C (a i) * X (wire i))

/-- The output polynomial of a compiled family is the polynomial of the selected expression. -/
theorem registerPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    registerPolynomial (Family.expressions e).program ((Family.expressions e).output o) =
      expressionPolynomial (e o) :=
  registerPolynomial_compileFamily e o

/-- Each output may sum over its own finite set of input terms. -/
theorem registerPolynomial_expressions_linear [Fintype O] {Term : O → Type*}
    [∀ o, Fintype (Term o)] (a : (o : O) → Term o → F) (wire : (o : O) → Term o → I) (o : O) :
    let p := Family.expressions (fun j => LinearExpression.linear (a j) (wire j))
    registerPolynomial p.program (p.output o) = ∑ i, C (a o i) * X (wire o i) :=
  (registerPolynomial_expressions _ o).trans (expressionPolynomial_linear _ _)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalSubstitute
section
/-! # Formal polynomial semantics of program substitution -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

variable {F I J : Type*} [Field F]

private theorem registerPolynomial_substitute_all {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) :
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).oldOutput i) = registerPolynomial p i) ∧
    (∀ i, registerPolynomial (p.substitute q inputs).program
      ((p.substitute q inputs).output i) =
      bind₁ (fun j => registerPolynomial p (inputs j)) (registerPolynomial q i)) := by
  induction q with
  | nil => exact ⟨fun _ => rfl, fun i => i.elim0⟩
  | step q g ih =>
    obtain ⟨hold, hnew⟩ := ih
    constructor
    · intro i
      cases g <;> exact hold i
    · intro i
      cases g <;> refine Fin.cases ?_ (fun j => hnew j) i <;> simp [gatePolynomial]
      case constant => rfl
      case input j => exact hold (inputs j)
      case add j k => exact congrArg₂ (· + ·) (hnew j) (hnew k)
      case sub j k => exact congrArg₂ (· - ·) (hnew j) (hnew k)
      case mul j k => exact congrArg₂ (· * ·) (hnew j) (hnew k)

/-- Substitution into a program acts on its register polynomials by polynomial substitution. -/
theorem registerPolynomial_substitute {r s : ℕ} (p : Program F I r)
    (q : Program F J s) (inputs : J → Fin r) (j : Fin s) :
    registerPolynomial (p.substitute q inputs).program ((p.substitute q inputs).output j) =
      bind₁ (fun i => registerPolynomial p (inputs i)) (registerPolynomial q j) :=
  (registerPolynomial_substitute_all p q inputs).2 j

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalPadding
section
/-! # Zero padding preserves formal matrix identities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
noncomputable section

variable {F I J : Type*} [Field F]

/-- Replacing each circuit input by a variable or a scalar realizes the
corresponding substitution on its formal output polynomial. -/
theorem registerPolynomial_mapSource (f : I → J ⊕ F) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapSource f) i =
      aeval (fun j => Sum.elim X C (f j) : I → MvPolynomial J F) (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g with
    | input j =>
      cases h : f j <;> simp [Program.mapSource, Gate.mapSource, gatePolynomial, h]
    | constant z => simp [Program.mapSource, Gate.mapSource, gatePolynomial]
    | add a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | sub a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]
    | mul a b => simp [Program.mapSource, Gate.mapSource, gatePolynomial, ih]

theorem FormalCorrect.pad {a b c A B C : ℕ} {P : MatrixAlgorithm F A B C}
    (hP : FormalCorrect P) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    FormalCorrect (P.pad ha hb hc) := by
  intro i k
  change registerPolynomial (P.program.mapSource _) (P.output (i.castLE ha) (k.castLE hc)) = _
  rw [registerPolynomial_mapSource, hP, map_sum]
  simp only [map_mul, aeval_X]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hb) (fun a b hab => Fin.ext (congrArg (fun v : Fin B => v.val) hab))
    _ _ ?_ ?_
  · intro j hj
    have hlarge : ¬ j.val < b := fun hsmall => hj ⟨⟨j.val, hsmall⟩, Fin.ext rfl⟩
    simp [padSource, hlarge, i.isLt]
  · intro j
    simp [padSource, i.isLt, j.isLt, k.isLt]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchFormula
section
/-! # Formula sizes for contractions in a tree patch

The weight of a division-free expression is its number of arithmetic gates plus one.
Weights add under binary gates. This gives one bound for all the contractions
that eliminate scalar branches and absorb matrices at adjacent vertices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace PlanarPatch

open Arithmetic MvPolynomial

variable {F I : Type*} [Field F]

/-- The polynomial is represented formally by a formula of the indicated weight. -/
def HasFormula (n : ℕ) (p : MvPolynomial I F) : Prop :=
  ∃ e : Expression F I, expressionPolynomial e = p ∧ e.cost + 1 ≤ n

namespace HasFormula

theorem mono {a b : ℕ} {p : MvPolynomial I F} (hp : HasFormula a p) (h : a ≤ b) :
    HasFormula b p := by
  obtain ⟨e, he, hc⟩ := hp
  exact ⟨e, he, hc.trans h⟩

theorem const (c : F) : HasFormula 1 (C c : MvPolynomial I F) :=
  ⟨.constant c, rfl, le_rfl⟩

theorem input (i : I) : HasFormula 1 (X i : MvPolynomial I F) :=
  ⟨.input i, rfl, le_rfl⟩

theorem add {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p + r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.add e f, rfl, by simp only [Expression.cost]; omega⟩

theorem mul {a b : ℕ} {p r : MvPolynomial I F} (hp : HasFormula a p) (hr : HasFormula b r) :
    HasFormula (a + b) (p * r) := by
  obtain ⟨e, rfl, hc⟩ := hp
  obtain ⟨f, rfl, hd⟩ := hr
  exact ⟨.mul e f, rfl, by simp only [Expression.cost]; omega⟩

theorem finSum {n W : ℕ} {p : Fin n → MvPolynomial I F} (hW : 1 ≤ W)
    (hp : ∀ a, HasFormula W (p a)) : HasFormula ((n + 1) * W) (∑ a, p a) := by
  induction n with
  | zero =>
    simpa using (const (I := I) (0 : F)).mono hW
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact ((hp 0).add (ih (fun a ↦ hp a.succ))).mono (by rw [Nat.succ_mul (n + 1) W, Nat.add_comm])

end HasFormula

variable {C D q i j k l p : ℕ}

private theorem oneSum {n : ℕ} {f : Fin n → MvPolynomial I F} (hC : 1 ≤ C) (hn : n ≤ D)
    (hf : ∀ a, HasFormula (4 * C) (f a)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, f a) := by
  apply (HasFormula.finSum (by omega) hf).mono
  calc
    (n + 1) * (4 * C) ≤ (D + 1) * (4 * C) := by gcongr
    _ ≤ (D + 1) * (4 * C) * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by ring

private theorem twoSum {n m : ℕ} {f : Fin n → Fin m → MvPolynomial I F}
    (hC : 1 ≤ C) (hn : n ≤ D) (hm : m ≤ D) (hf : ∀ a b, HasFormula (4 * C) (f a b)) :
    HasFormula (4 * (D + 1)^2 * C) (∑ a, ∑ b, f a b) := by
  have hp : 0 < (m + 1) * (4 * C) := Nat.mul_pos (by omega) (by omega)
  apply (HasFormula.finSum hp fun a ↦ HasFormula.finSum (by omega) (hf a)).mono
  calc
    (n + 1) * ((m + 1) * (4 * C)) ≤ (D + 1) * ((D + 1) * (4 * C)) := by gcongr
    _ = _ := by ring

theorem hasFormula_linId (q : ℕ) (o a : Fin q) :
    HasFormula 1 (linId (K := MvPolynomial I F) q o a) := by
  by_cases h : a = o
  · simpa [linId, h] using (HasFormula.const (I := I) (1 : F))
  · simpa [linId, h] using (HasFormula.const (I := I) (0 : F))

theorem hasFormula_linEval {M : LinTable (MvPolynomial I F) q i} {v : Fin i → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (hv : ∀ a, HasFormula C (v a)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (linEval M v o) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hv a)).mono (by omega)

theorem hasFormula_linComp {M : LinTable (MvPolynomial I F) q i}
    {N : LinTable (MvPolynomial I F) i j} (hC : 1 ≤ C) (hi : i ≤ D)
    (hM : ∀ o a, HasFormula C (M o a)) (hN : ∀ a b, HasFormula C (N a b))
    (o : Fin q) (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (linComp M N o b) :=
  oneSum hC hi fun a ↦ ((hM o a).mul (hN a b)).mono (by omega)

theorem hasFormula_triLeftScalar {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} (hC : 1 ≤ C) (hi : i ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a)) (o : Fin q)
    (b : Fin j) : HasFormula (4 * (D + 1)^2 * C) (triLeftScalar B v o b) :=
  oneSum hC hi fun a ↦ ((hB o a b).mul (hv a)).mono (by omega)

theorem hasFormula_triRightScalar {B : TriTable (MvPolynomial I F) q i j}
    {w : Fin j → MvPolynomial I F} (hC : 1 ≤ C) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hw : ∀ b, HasFormula C (w b)) (o : Fin q)
    (a : Fin i) : HasFormula (4 * (D + 1)^2 * C) (triRightScalar B w o a) :=
  oneSum hC hj fun b ↦ ((hB o a b).mul (hw b)).mono (by omega)

theorem hasFormula_triEval {B : TriTable (MvPolynomial I F) q i j}
    {v : Fin i → MvPolynomial I F} {w : Fin j → MvPolynomial I F}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (hv : ∀ a, HasFormula C (v a))
    (hw : ∀ b, HasFormula C (w b)) (o : Fin q) :
    HasFormula (4 * (D + 1)^2 * C) (triEval B v w o) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hv a)).mul (hw b)).mono (by omega)

theorem hasFormula_triPrecomp {B : TriTable (MvPolynomial I F) q i j}
    {M : LinTable (MvPolynomial I F) i k} {N : LinTable (MvPolynomial I F) j l}
    (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D) (hB : ∀ o a b, HasFormula C (B o a b))
    (hM : ∀ a s, HasFormula C (M a s)) (hN : ∀ b t, HasFormula C (N b t))
    (o : Fin q) (s : Fin k) (t : Fin l) :
    HasFormula (4 * (D + 1)^2 * C) (triPrecomp B M N o s t) :=
  twoSum hC hi hj fun a b ↦ (((hB o a b).mul (hM a s)).mul (hN b t)).mono (by omega)

theorem hasFormula_triPostcomp {M : LinTable (MvPolynomial I F) p q}
    {B : TriTable (MvPolynomial I F) q i j} (hC : 1 ≤ C) (hq : q ≤ D)
    (hM : ∀ o t, HasFormula C (M o t)) (hB : ∀ t a b, HasFormula C (B t a b))
    (o : Fin p) (a : Fin i) (b : Fin j) :
    HasFormula (4 * (D + 1)^2 * C) (triPostcomp M B o a b) :=
  oneSum hC hq fun t ↦ ((hM o t).mul (hB t a b)).mono (by omega)

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuit
section
/-!
# Degree-component border circuit size

The circuits are division-free straight-line programs with arbitrary fanout. Their scalar and
variable inputs are free, and each binary addition, subtraction or multiplication costs one.
Only coefficients of the specified total degree enter the affine space of the border model.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open Arithmetic MvPolynomial

variable {F σ ρ : Type*}

section PolynomialEvaluation

variable [CommRing F]

/-- Every formal polynomial occurs at an output register of a finite circuit. -/
theorem exists_registerPolynomial (f : MvPolynomial σ F) :
    ∃ (r : ℕ) (p : Program F σ r) (o : Fin r), registerPolynomial p o = f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨1, Program.nil.step (.constant a), 0, rfl⟩
  | add f g hf hg =>
    obtain ⟨r, p, i, rfl⟩ := hf
    obtain ⟨s, q, j, rfl⟩ := hg
    refine ⟨_, (p.append q).step (.add (Program.oldIndex _ _ i) (Program.newIndex _ _ j)), 0, ?_⟩
    exact congrArg₂ (· + ·) (registerPolynomial_append_old p q i) (registerPolynomial_append_new p q j)
  | mul_X f j hf =>
    obtain ⟨r, p, i, rfl⟩ := hf
    exact ⟨_, (p.step (.input j)).step (.mul i.succ 0), 0, rfl⟩

end PolynomialEvaluation

variable [Field F]

/-- One coordinate for each monomial of total degree exactly `d`. -/
abbrev DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

/-- Coefficients of the degree-`d` homogeneous component in the monomial basis. -/
def degreeCoefficientVector {R : Type*} [CommSemiring R] (d : ℕ) (f : MvPolynomial σ R) :
    DegreeMonomial σ d → R :=
  fun m ↦ f.coeff m.val

@[simp] theorem degreeCoefficientVector_homogeneousComponent (d : ℕ) (f : MvPolynomial σ F) :
    degreeCoefficientVector d (homogeneousComponent d f) = degreeCoefficientVector d f := by
  funext m
  simp [degreeCoefficientVector, coeff_homogeneousComponent, m.property]

/-- Degree-`d` coefficient vectors of outputs with at most `s` arithmetic gates. -/
def circuitCoefficientVectors (F σ : Type*) [Field F] (d s : ℕ) : Set (DegreeMonomial σ d → F) :=
  {v | ∃ (r : ℕ) (p : Program F σ r) (o : Fin r),
    p.cost ≤ s ∧ degreeCoefficientVector d (registerPolynomial p o) = v}

/-- Membership in the Zariski closure of the degree-component circuit outputs over the algebraic
closure. This is the inequality `L̲_F^[d](f) ≤ s` for homogeneous `f`. -/
def DegreeBorderSizeAtMost (d s : ℕ) (f : MvPolynomial σ F) : Prop :=
  degreeCoefficientVector d (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
    zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
      (circuitCoefficientVectors (AlgebraicClosure F) σ d s))

theorem DegreeBorderSizeAtMost.mono {d s t : ℕ} {f : MvPolynomial σ F}
    (h : DegreeBorderSizeAtMost d s f) (hst : s ≤ t) : DegreeBorderSizeAtMost d t f := by
  apply zeroLocus_anti_mono (vanishingIdeal_anti_mono ?_) h
  rintro v ⟨r, p, o, hp, hv⟩
  exact ⟨r, p, o, hp.trans hst, hv⟩

theorem exists_degreeBorderSizeAtMost (d : ℕ) (f : MvPolynomial σ F) :
    ∃ s, DegreeBorderSizeAtMost d s f := by
  obtain ⟨r, p, o, hp⟩ := exists_registerPolynomial
    (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)
  refine ⟨p.cost, zeroLocus_vanishingIdeal_le _ ⟨r, p, o, le_rfl, ?_⟩⟩
  rw [hp]

/-- The least size of a circuit in the degree-component border model. -/
def degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) : ℕ := by
  classical exact Nat.find (exists_degreeBorderSizeAtMost d f)

theorem degreeBorderSize_le_iff (d s : ℕ) (f : MvPolynomial σ F) :
    degreeBorderSize d f ≤ s ↔ DegreeBorderSizeAtMost d s f := by
  classical
  exact ⟨fun h ↦ (Nat.find_spec (exists_degreeBorderSizeAtMost d f)).mono h, Nat.find_min' (exists_degreeBorderSizeAtMost d f)⟩

/-- Lower bound with a real threshold, as used for the bound `2^(n^ε)`. -/
def DegreeBorderSizeAtLeast (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) : Prop :=
  b ≤ (degreeBorderSize d f : ℝ)

theorem degreeBorderSizeAtLeast_iff (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) :
    DegreeBorderSizeAtLeast d b f ↔ ∀ s : ℕ, DegreeBorderSizeAtMost d s f → b ≤ (s : ℝ) := by
  constructor
  · intro h s hs
    exact h.trans (by exact_mod_cast (degreeBorderSize_le_iff d s f).mpr hs)
  · intro h
    exact h _ ((degreeBorderSize_le_iff d _ f).mp le_rfl)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DivisionModel
section
/-! # Straight-line programs with division

A program computes rational functions in independent matrix entries. A division gate is
valid exactly when its divisor is a nonzero rational function. Thus formal correctness
is meaningful over both finite and infinite fields.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped BigOperators

/-- Straight-line programs over the field of rational functions in the inputs. -/
inductive RationalProgram (F I : Type*) : ℕ → Type _ where
  | nil : RationalProgram F I 0
  | step {r : ℕ} (p : RationalProgram F I r) (g : Gate F I (Fin r)) :
      RationalProgram F I (r + 1)
  | quot {r : ℕ} (p : RationalProgram F I r) (i j : Fin r) : RationalProgram F I (r + 1)

namespace RationalProgram

variable {F I R : Type*} {r : ℕ}

/-- Total number of scalar arithmetic operations. -/
def cost : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p g => p.cost + g.cost
  | _, .quot p _ _ => p.cost + 1

/-- Number of multiplications and divisions. -/
def productQuotientCount : {r : ℕ} → RationalProgram F I r → ℕ
  | _, .nil => 0
  | _, .step p (.mul _ _) => p.productQuotientCount + 1
  | _, .step p _ => p.productQuotientCount
  | _, .quot p _ _ => p.productQuotientCount + 1

theorem productQuotientCount_le_cost (p : RationalProgram F I r) :
    p.productQuotientCount ≤ p.cost := by
  induction p with
  | nil => rfl
  | step p g ih => cases g <;> simp [productQuotientCount, cost, Gate.cost] <;> omega
  | quot p i j ih => exact Nat.succ_le_succ ih

/-- Regard a division-free program as a rational program with the same registers. -/
def ofDivisionFree : {r : ℕ} → Program F I r → RationalProgram F I r
  | _, .nil => .nil
  | _, .step p g => .step (ofDivisionFree p) g

@[simp] theorem cost_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).cost = p.cost := by
  induction p <;> simp_all [ofDivisionFree, cost, Program.cost]

noncomputable section

variable [Field F]

/-- Interpret the ordinary gates in the rational function field. -/
def gateValue (g : Gate F I R) (v : R → FractionRing (MvPolynomial I F)) :
    FractionRing (MvPolynomial I F) :=
  g.casesOn (fun c => algebraMap _ _ (C c : MvPolynomial I F)) (fun i => algebraMap _ _ (X i : MvPolynomial I F))
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- The rational function recorded at a register. Register zero holds the latest gate. -/
def value : {r : ℕ} → RationalProgram F I r → Fin r → FractionRing (MvPolynomial I F)
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gateValue g p.value) p.value
  | _, .quot p i j => Fin.cases (p.value i / p.value j) p.value

/-- Every denominator occurring during the computation is generically nonzero. -/
def Valid : {r : ℕ} → RationalProgram F I r → Prop
  | _, .nil => True
  | _, .step p _ => p.Valid
  | _, .quot p _ j => p.Valid ∧ p.value j ≠ 0

@[simp] theorem valid_ofDivisionFree (p : Program F I r) : (ofDivisionFree p).Valid := by
  induction p <;> simp_all [ofDivisionFree, Valid]

@[simp] theorem value_ofDivisionFree (p : Program F I r) (i : Fin r) :
    (ofDivisionFree p).value i = algebraMap _ _ (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ ih i
    cases g <;> simp [ofDivisionFree, value, gateValue, gatePolynomial, ih]

end
end RationalProgram

/-- A rectangular matrix multiplication algorithm with division gates. -/
structure RationalMatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : RationalProgram F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace RationalMatrixAlgorithm

variable {F : Type*} {a b c : ℕ}

def cost (P : RationalMatrixAlgorithm F a b c) : ℕ := P.program.cost

/-- Embed a division-free matrix multiplication algorithm in the division model. -/
def ofDivisionFree (P : MatrixAlgorithm F a b c) : RationalMatrixAlgorithm F a b c :=
  ⟨P.registers, RationalProgram.ofDivisionFree P.program, P.output⟩

@[simp] theorem cost_ofDivisionFree (P : MatrixAlgorithm F a b c) :
    (ofDivisionFree P).cost = P.cost := RationalProgram.cost_ofDivisionFree P.program

variable [Field F]

/-- Validity of the divisions and the formal identities for all output coordinates. -/
def Correct (P : RationalMatrixAlgorithm F a b c) : Prop :=
  P.program.Valid ∧ ∀ i k, P.program.value (P.output i k) = algebraMap _ _
    (∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k)) : MvPolynomial (MatrixInput a b c) F)

theorem correct_ofDivisionFree {P : MatrixAlgorithm F a b c} (h : FormalCorrect P) :
    (ofDivisionFree P).Correct :=
  ⟨RationalProgram.valid_ofDivisionFree _, fun i k =>
    (RationalProgram.value_ofDivisionFree _ _).trans (congrArg _ (h i k))⟩

/-- Entrywise matrix multiplication supplies a correct division-model algorithm at cubic cost. -/
theorem exists_correct_cost_eq_naive (F : Type*) [Field F] (a b c : ℕ) :
    ∃ P : RationalMatrixAlgorithm F a b c, P.Correct ∧ P.cost = 2 * a * b * c :=
  ⟨_, correct_ofDivisionFree (formalCorrect_naiveAlgorithm F a b c), by simp⟩

end RationalMatrixAlgorithm

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ParseSpan
section
/-!
# Homogeneous components of arithmetic circuits in the parse table

For each degree, expand linear dependencies between gates in topological order.
In degree one only variable inputs remain. In a higher degree only products of
positive-degree components of earlier registers remain.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial Finset.HasAntidiagonal

noncomputable section

variable {K σ : Type*} [CommRing K]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Multiplication of homogeneous components is convolution in the total degree. -/
theorem homogeneousComponent_product (d : ℕ) (f g : MvPolynomial σ K) :
    homogeneousComponent d (f * g) =
      ∑ uv ∈ antidiagonal d,
        homogeneousComponent uv.1 f * homogeneousComponent uv.2 g := by
  let A := homogeneousSubmodule σ K
  have h (x : MvPolynomial σ K) (j : ℕ) :
      (DirectSum.decompose A x j : MvPolynomial σ K) = homogeneousComponent j x :=
    MvPolynomial.decomposition.decompose'_apply x j
  rw [← h]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp_rw [h]

/-- The generators admitted by `M` only need to involve registers older than the output.
In the program's register convention, the most recent register has index zero. -/
private theorem homogeneousComponent_register_mem {r d : ℕ} (p : Program K σ r) (o : Fin r)
    (hd : 0 < d) (M : Submodule K (MvPolynomial σ K))
    (hX : d = 1 → ∀ x : σ, X x ∈ M)
    (hprod : ∀ a b : Fin r, o < a → o < b → ∀ u v : ℕ, 0 < u → 0 < v → u + v = d →
      homogeneousComponent u (registerPolynomial p a) *
        homogeneousComponent v (registerPolynomial p b) ∈ M) :
    homogeneousComponent d (registerPolynomial p o) ∈ M := by
  induction p with
  | nil => exact o.elim0
  | @step r p gate ih =>
    refine Fin.cases (motive := fun o ↦ (∀ a b : Fin (r+1), o < a → o < b →
        ∀ u v : ℕ, 0 < u → 0 < v → u + v = d →
          homogeneousComponent u (registerPolynomial (p.step gate) a) *
            homogeneousComponent v (registerPolynomial (p.step gate) b) ∈ M) →
        homogeneousComponent d (registerPolynomial (p.step gate) o) ∈ M)
        ?_ (fun i hi ↦ ?_) o hprod
    · intro h
      have hprev (i : Fin r) : homogeneousComponent d (registerPolynomial p i) ∈ M :=
        ih i fun a b _ _ ↦ h a.succ b.succ (Fin.succ_pos _) (Fin.succ_pos _)
      rw [registerPolynomial_zero]
      cases gate with
      | constant z =>
        simp [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_C σ z), hd.ne']
      | input x =>
        by_cases h1 : d = 1
        · simpa [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_X K x), h1] using hX h1 x
        · simp [gatePolynomial, homogeneousComponent_of_mem (isHomogeneous_X K x), h1]
      | add i j => simpa only [gatePolynomial, map_add] using M.add_mem (hprev i) (hprev j)
      | sub i j => simpa only [gatePolynomial, map_sub] using M.sub_mem (hprev i) (hprev j)
      | mul i j =>
        simp only [gatePolynomial, homogeneousComponent_product]
        apply M.sum_mem
        rintro ⟨u, v⟩ huv
        have huv' : u + v = d := mem_antidiagonal.mp huv
        by_cases hu : u = 0
        · subst u
          simp only [zero_add] at huv'
          subst v
          simpa only [homogeneousComponent_zero, MvPolynomial.smul_eq_C_mul] using
            M.smul_mem ((registerPolynomial p i).coeff 0) (hprev j)
        by_cases hv : v = 0
        · subst v
          simp only [add_zero] at huv'
          subst u
          simpa only [homogeneousComponent_zero, MvPolynomial.smul_eq_C_mul, mul_comm] using
            M.smul_mem ((registerPolynomial p j).coeff 0) (hprev i)
        exact h i.succ j.succ (Fin.succ_pos _) (Fin.succ_pos _) u v
          (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv) huv'
    · exact ih i fun a b ha hb ↦ hi a.succ b.succ (Fin.succ_lt_succ_iff.mpr ha)
          (Fin.succ_lt_succ_iff.mpr hb)

/-- Linear coefficients for a register's degree-one parse table entry. -/
theorem exists_parse_linear [Fintype σ] {r : ℕ} (p : Program K σ r) (g : Fin r) :
    ∃ c : σ → K, homogeneousComponent 1 (registerPolynomial p g) = ∑ i, C (c i) * X i := by
  let M := Submodule.span K (Set.range (X : σ → MvPolynomial σ K))
  have h := homogeneousComponent_register_mem p g (by decide : 0 < 1) M
    (fun _ x ↦ Submodule.subset_span ⟨x, rfl⟩) (fun a b _ _ u v hu hv hsum ↦ by omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  exact ⟨c, by simpa only [MvPolynomial.smul_eq_C_mul] using hc.symm⟩

/-- Product coefficients for a register's degree-`k + 2` parse table entry. -/
theorem exists_parse_product {r : ℕ} (p : Program K σ r) (g : Fin r) (k : ℕ) :
    ∃ c : Fin (k+1) × Fin r × Fin r → K,
      homogeneousComponent (k+2) (registerPolynomial p g) = ∑ q, C (c q) *
        homogeneousComponent (q.1.val+1) (registerPolynomial p q.2.1) *
        homogeneousComponent (k-q.1.val+1) (registerPolynomial p q.2.2) := by
  let product (q : Fin (k+1) × Fin r × Fin r) :=
    homogeneousComponent (q.1.val+1) (registerPolynomial p q.2.1) *
      homogeneousComponent (k-q.1.val+1) (registerPolynomial p q.2.2)
  let M := Submodule.span K (Set.range product)
  have h := homogeneousComponent_register_mem p g (by omega : 0 < k+2) M (by omega)
    (fun a b _ _ u v hu hv huv ↦ by
      apply Submodule.subset_span
      refine ⟨(⟨u-1, by omega⟩, a, b), ?_⟩
      simp only [product]
      rw [show u - 1 + 1 = u by omega, show k - (u - 1) + 1 = v by omega])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  exact ⟨c, by simpa only [product, MvPolynomial.smul_eq_C_mul, mul_assoc] using hc.symm⟩

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GateTrim
section
/-! # Bounding the register count of division-free programs

Inputs and constants cost no arithmetic operations. We can defer their
introduction until they occur as operands of a charged gate or as the output.
Each binary operation then uses at most three new registers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {F I : Type*} [CommRing F]

private def outputs {r : ℕ} (p : Program F I r) : Set (MvPolynomial I F) :=
  Set.range (registerPolynomial p)

private def available {r : ℕ} (p : Program F I r) : Set (MvPolynomial I F) :=
  outputs p ∪ (Set.range C ∪ Set.range X)

private theorem outputs_step {r : ℕ} (p : Program F I r) (g : Gate F I (Fin r)) :
    outputs p ⊆ outputs (p.step g) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, rfl⟩

private theorem available_mono {r m : ℕ} {p : Program F I r} {q : Program F I m}
    (h : outputs p ⊆ outputs q) : available p ⊆ available q :=
  Set.union_subset_union_left _ h

/-- Materialize a single deferred input or constant, if required. -/
private theorem materialize {r : ℕ} (p : Program F I r) {f : MvPolynomial I F}
    (h : f ∈ available p) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ r + 1 ∧ q.cost = p.cost ∧
      outputs p ⊆ outputs q ∧ f ∈ outputs q := by
  rcases h with h | ⟨c, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨r, p, by omega, rfl, Set.Subset.rfl, h⟩
  · exact ⟨r + 1, p.step (.constant c), le_rfl, rfl, outputs_step _ _, 0, rfl⟩
  · exact ⟨r + 1, p.step (.input i), le_rfl, rfl, outputs_step _ _, 0, rfl⟩

private theorem binary_step {r : ℕ} (p : Program F I r) {f h : MvPolynomial I F}
    (hf : f ∈ available p) (hh : h ∈ available p)
    (g : ∀ {n}, Fin n → Fin n → Gate F I (Fin n))
    (op : MvPolynomial I F → MvPolynomial I F → MvPolynomial I F)
    (hc : ∀ {n} (i j : Fin n), (g i j).cost = 1)
    (hv : ∀ {n} (i j : Fin n) (v : Fin n → MvPolynomial I F),
      gatePolynomial (g i j) v = op (v i) (v j)) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ r + 3 ∧ q.cost = p.cost + 1 ∧
      available p ⊆ available q ∧ op f h ∈ available q := by
  obtain ⟨a, A, ha, hAc, hA, hfA⟩ := materialize p hf
  obtain ⟨b, B, hb, hBc, hB, hhB⟩ := materialize A (available_mono hA hh)
  obtain ⟨i, hi⟩ := hB hfA
  obtain ⟨j, hj⟩ := hhB
  refine ⟨b + 1, B.step (g i j), by omega, ?_, ?_, Or.inl ⟨0, ?_⟩⟩
  · simp only [Program.cost, hc, hBc, hAc]
  · exact available_mono (hA.trans (hB.trans (outputs_step _ _)))
  · rw [registerPolynomial_zero, hv, hi, hj]

private theorem registers_available_step {r m : ℕ} {p : Program F I r} {q : Program F I m}
    (g : Gate F I (Fin r)) (h : ∀ i, registerPolynomial p i ∈ available q)
    (hg : gatePolynomial g (registerPolynomial p) ∈ available q) :
    ∀ i, registerPolynomial (p.step g) i ∈ available q :=
  Fin.cases hg h

private theorem defer_sources {r : ℕ} (p : Program F I r) :
    ∃ (m : ℕ) (q : Program F I m), m ≤ 3 * p.cost ∧ q.cost = p.cost ∧
      ∀ i, registerPolynomial p i ∈ available q := by
  induction p with
  | nil => exact ⟨0, .nil, le_rfl, rfl, fun i => i.elim0⟩
  | step p gate ih =>
    obtain ⟨m, q, hm, hq, h⟩ := ih
    have binary (g : ∀ {n}, Fin n → Fin n → Gate F I (Fin n))
        (op : MvPolynomial I F → MvPolynomial I F → MvPolynomial I F)
        (hc : ∀ {n} (i j : Fin n), (g i j).cost = 1)
        (hv : ∀ {n} (i j : Fin n) (v : Fin n → MvPolynomial I F),
          gatePolynomial (g i j) v = op (v i) (v j)) (i j) :
        ∃ (k : ℕ) (Q : Program F I k), k ≤ 3 * (p.step (g i j)).cost ∧
          Q.cost = (p.step (g i j)).cost ∧
          ∀ z, registerPolynomial (p.step (g i j)) z ∈ available Q := by
      obtain ⟨k, Q, hk, hQc, hQ, hnew⟩ := binary_step q (h i) (h j) g op hc hv
      refine ⟨k, Q, ?_, ?_, registers_available_step _ (fun z => hQ (h z)) ?_⟩
      · simp only [Program.cost, hc]
        omega
      · simp only [Program.cost, hc, hQc, hq]
      · rwa [hv]
    cases gate with
    | constant c =>
      exact ⟨m, q, hm, hq, registers_available_step _ h (Or.inr (Or.inl ⟨c, rfl⟩))⟩
    | input i =>
      exact ⟨m, q, hm, hq, registers_available_step _ h (Or.inr (Or.inr ⟨i, rfl⟩))⟩
    | add i j => exact binary Gate.add (· + ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j
    | sub i j => exact binary Gate.sub (· - ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j
    | mul i j => exact binary Gate.mul (· * ·) (fun _ _ => rfl) (fun _ _ _ => rfl) i j

/-- An output computed in at most `s` arithmetic operations has a program
with the same operation bound and at most `3 * s + 1` registers. -/
theorem exists_bounded_register_program {r s : ℕ} (p : Program F I r) (o : Fin r)
    (hs : p.cost ≤ s) :
    ∃ (m : ℕ) (q : Program F I m) (i : Fin m), m ≤ 3 * s + 1 ∧ q.cost ≤ s ∧
      registerPolynomial q i = registerPolynomial p o := by
  obtain ⟨a, A, ha, hAc, hA⟩ := defer_sources p
  obtain ⟨b, B, hb, hBc, _, i, hi⟩ := materialize A (hA o)
  exact ⟨b, B, i, by omega, by omega, hi⟩

private theorem pad_output {r m : ℕ} (p : Program F I m) (o : Fin m) (hm : m ≤ r) :
    ∃ (q : Program F I r) (i : Fin r), registerPolynomial q i = registerPolynomial p o := by
  induction hm with
  | refl => exact ⟨p, o, rfl⟩
  | step h ih =>
    obtain ⟨q, i, hi⟩ := ih
    exact ⟨q.step (.constant 0), i.succ, hi⟩

/-- A circuit of cost at most `s` may use a fixed register format with its
distinguished output in slot zero, uniformly in the circuit and its output. -/
theorem exists_fixed_register_program {r s : ℕ} (p : Program F I r) (o : Fin r)
    (hs : p.cost ≤ s) :
    ∃ q : Program F I (3 * s + 3), registerPolynomial q 0 = registerPolynomial p o := by
  obtain ⟨m, q, i, hm, _, hi⟩ := exists_bounded_register_program p o hs
  obtain ⟨v, j, hj⟩ := pad_output q i hm
  refine ⟨(v.step (.constant 0)).step (.add j.succ 0), ?_⟩
  simpa [gatePolynomial] using hj.trans hi

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FormalBlockFamily
section
/-! # Polynomial output of recursive block program families -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic Arithmetic.RecursiveBlock MvPolynomial
noncomputable section

variable {F I J O : Type*} [Field F]

/-- The formal polynomial at a designated output of a circuit family. -/
def familyPolynomial (p : Family F I O) (o : O) : MvPolynomial I F :=
  registerPolynomial p.program (p.output o)

/-- Composition of circuit families substitutes the inner output polynomials. -/
theorem familyPolynomial_compose (p : Family F I J) (q : Family F J O) (o : O) :
    familyPolynomial (p.compose q) o =
      bind₁ (familyPolynomial p) (familyPolynomial q o) :=
  registerPolynomial_substitute p.program q.program p.output (q.output o)

theorem registerPolynomial_mapInput (f : I → J) {r : ℕ}
    (p : Program F I r) (i : Fin r) :
    registerPolynomial (p.mapInput f) i = rename f (registerPolynomial p i) := by
  induction p with
  | nil => exact i.elim0
  | step p g ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    cases g <;> simp [Program.mapInput, Gate.mapInput, gatePolynomial, ih]

private theorem familyPolynomial_parallel (r : ℕ) (p : Fin r → Family F I O)
    (o : Fin r × O) :
    familyPolynomial (Family.parallel r p) o = familyPolynomial (p o.1) o.2 := by
  induction r with
  | zero => exact o.1.elim0
  | succ r ih =>
    rcases o with ⟨i, o⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact registerPolynomial_append_old _ _ _
    · exact (registerPolynomial_append_new _ _ _).trans (ih _ (j, o))

/-- A copy of a circuit renames each variable by attaching its copy index. -/
theorem familyPolynomial_copies (r : ℕ) (p : Family F I O) (o : Fin r × O) :
    familyPolynomial (Family.copies r p) o =
      rename (fun i => (o.1, i)) (familyPolynomial p o.2) := by
  rw [Family.copies, familyPolynomial_parallel]
  exact registerPolynomial_mapInput _ _ _

theorem familyPolynomial_ofMatrix {a b c : ℕ} (p : MatrixAlgorithm F a b c)
    (o : Fin a × Fin c) :
    familyPolynomial (Family.ofMatrix p) o = registerPolynomial p.program (p.output o.1 o.2) :=
  rfl

/-- Compiling a family of expressions computes their formal polynomials. -/
theorem familyPolynomial_expressions [Fintype O] (e : O → Expression F I) (o : O) :
    familyPolynomial (Family.expressions e) o = expressionPolynomial (e o) :=
  registerPolynomial_expressions e o

variable {n₁ n₂ n₃ r m₁ m₂ m₃ : ℕ}

theorem familyPolynomial_inputFamily_left
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (s : Fin m₁) (t : Fin m₂) :
    familyPolynomial (inputFamily (m₃ := m₃) a b) (q, .inl (s, t)) =
      ∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

theorem familyPolynomial_inputFamily_right
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (q : Fin r) (t : Fin m₂) (u : Fin m₃) :
    familyPolynomial (inputFamily (m₁ := m₁) a b) (q, .inr (t, u)) =
      ∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u)) := by
  rw [inputFamily, familyPolynomial_expressions, inputExpressions, expressionPolynomial_linear]

/-- Substitution into the output linear combinations joins the two output indices. -/
theorem bind₁_outputFamily {V : Type*} (c : Fin r → Fin n₃ × Fin n₁ → F)
    (v : Fin r × (Fin m₁ × Fin m₃) → MvPolynomial V F)
    (i : Fin n₁) (k : Fin n₃) (s : Fin m₁) (u : Fin m₃) :
    bind₁ v (familyPolynomial (outputFamily c) (join i s, join k u)) =
      ∑ q, C (c q (k, i)) * v (q, (s, u)) := by
  simp only [outputFamily, familyPolynomial_expressions, outputExpressions,
    expressionPolynomial_linear, join, Equiv.symm_apply_apply, map_sum, map_mul,
    bind₁_C_right, bind₁_X_right]

/-- The formal products of the input block linear combinations computed by recursive copies. -/
theorem familyPolynomial_recursiveProducts
    (a : Fin r → Fin n₁ × Fin n₂ → F) (b : Fin r → Fin n₂ × Fin n₃ → F)
    (P : MatrixAlgorithm F m₁ m₂ m₃) (hP : FormalCorrect P)
    (q : Fin r) (s : Fin m₁) (u : Fin m₃) :
    familyPolynomial (recursiveProducts a b P) (q, (s, u)) =
      ∑ t : Fin m₂,
        (∑ x, C (a q x) * X (.inl (join x.1 s, join x.2 t))) *
        (∑ y, C (b q y) * X (.inr (join y.1 t, join y.2 u))) := by
  rw [recursiveProducts, familyPolynomial_compose, familyPolynomial_copies,
    familyPolynomial_ofMatrix, hP, bind₁_rename, map_sum]
  simp only [map_mul, bind₁_X_right, Function.comp_apply, familyPolynomial_inputFamily_left,
    familyPolynomial_inputFamily_right]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchPruneCost
section
/-! # Gate cost of pruning a tree of patch tables

We run the scalar, unary, and trivalent pruning operations on formal polynomials
in the original patch entries. Each level performs at most two successive finite
contractions. The resulting expressions compile to one division-free program,
with an output register for every table entry of the pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PlanarPatch

open Arithmetic
noncomputable section

variable {F I V : Type*} [Field F] {d : V → ℕ}

private abbrev Poly := MvPolynomial I F

/-- A common formula-weight bound on every local coefficient of an unpruned tree. -/
def OrderedTensorTree.FormulaBound (C : ℕ) :
    {q : ℕ} → OrderedTensorTree (MvPolynomial I F) d q → Prop
  | _, .scalar v => ∀ o, HasFormula C (v o)
  | _, .stub _ M => ∀ o a, HasFormula C (M o a)
  | _, .unary M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C
  | _, .branch B t u => (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C

/-- A common formula-weight bound on the coefficient tables of the output tree. -/
def TrivalentTree.FormulaBound {q : ℕ} (C : ℕ) (t : TrivalentTree (MvPolynomial I F) d q) :=
  ∀ e : t.Entry, HasFormula C (t.entry e)

private theorem branch_formulaBound {q i j C : ℕ} {B : TriTable (Poly (I := I) (F := F)) q i j}
    {t : TrivalentTree _ d i} {u : TrivalentTree _ d j} :
    (TrivalentTree.branch B t u).FormulaBound C ↔
      (∀ o a b, HasFormula C (B o a b)) ∧ t.FormulaBound C ∧ u.FormulaBound C := by
  constructor
  · intro h
    exact ⟨fun o a b ↦ h (Sum.inl (o,a,b)),
      fun e ↦ h (Sum.inr (Sum.inl e)), fun e ↦ h (Sum.inr (Sum.inr e))⟩
  · rintro ⟨h, ht, hu⟩ (⟨o,a,b⟩ | (e | e))
    · exact h o a b
    · exact ht e
    · exact hu e

private theorem TrivalentTree.FormulaBound.mono {q a b : ℕ} {t : TrivalentTree (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := fun e ↦ (h e).mono hab

private def Pruned.FormulaBound {q : ℕ} (C : ℕ) : Pruned (MvPolynomial I F) d q → Prop
  | .scalar v => ∀ o, HasFormula C (v o)
  | .tree M t => (∀ o a, HasFormula C (M o a)) ∧ t.FormulaBound C

private theorem Pruned.FormulaBound.mono {q a b : ℕ} {t : Pruned (MvPolynomial I F) d q}
    (h : t.FormulaBound a) (hab : a ≤ b) : t.FormulaBound b := by
  cases t with
  | scalar => exact fun o ↦ (h o).mono hab
  | tree => exact ⟨fun o i ↦ (h.1 o i).mono hab, h.2.mono hab⟩

/-- A single table contraction on at most two summed indices grows the
weight bound by at most this factor. -/
def contractionFactor (D : ℕ) := 4 * (D+1)^2

private theorem le_factor_mul (D C : ℕ) : C ≤ contractionFactor D * C := by
  apply Nat.le_mul_of_pos_left
  unfold contractionFactor
  positivity

private theorem Pruned.formulaBound_post {q i C D : ℕ} {M : LinTable (MvPolynomial I F) q i}
    {t : Pruned _ d i} (hC : 1 ≤ C) (hi : i ≤ D) (hM : ∀ o a, HasFormula C (M o a))
    (ht : t.FormulaBound C) : (post M t).FormulaBound (contractionFactor D * C) := by
  cases t with
  | scalar v => exact fun o ↦ hasFormula_linEval hC hi hM ht o
  | tree N t =>
    exact ⟨fun o a ↦ hasFormula_linComp hC hi hM ht.1 o a, ht.2.mono (le_factor_mul ..)⟩

private theorem Pruned.formulaBound_fuse {q i j C D : ℕ} {B : TriTable (MvPolynomial I F) q i j}
    {t : Pruned _ d i} {u : Pruned _ d j} (hC : 1 ≤ C) (hi : i ≤ D) (hj : j ≤ D)
    (hB : ∀ o a b, HasFormula C (B o a b)) (ht : t.FormulaBound C) (hu : u.FormulaBound C) :
    (fuse B t u).FormulaBound (contractionFactor D * (contractionFactor D * C)) := by
  have h₁ := le_factor_mul D C
  have h₂ := le_factor_mul D (contractionFactor D * C)
  cases t with
  | scalar v =>
    cases u with
    | scalar w => exact fun o ↦ (hasFormula_triEval hC hi hj hB ht hu o).mono h₂
    | tree N u =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hj
        (fun o b ↦ hasFormula_triLeftScalar hC hi hB ht o b)
        (fun c a ↦ (hu.1 c a).mono h₁) o a, hu.2.mono (h₁.trans h₂)⟩
  | tree M t =>
    cases u with
    | scalar w =>
      exact ⟨fun o a ↦ hasFormula_linComp (hC.trans h₁) hi
        (fun o a ↦ hasFormula_triRightScalar hC hj hB hu o a)
        (fun c a ↦ (ht.1 c a).mono h₁) o a, ht.2.mono (h₁.trans h₂)⟩
    | tree N u =>
      exact ⟨fun o a ↦ (hasFormula_linId q o a).mono (hC.trans (h₁.trans h₂)),
        branch_formulaBound.mpr ⟨fun o a b ↦ (hasFormula_triPrecomp hC hi hj hB ht.1 hu.1 o a b).mono h₂,
          ht.2.mono (h₁.trans h₂), hu.2.mono (h₁.trans h₂)⟩⟩

private def budget (D C h : ℕ) := contractionFactor D ^ (2*h) * C

private theorem budget_mono (D C : ℕ) {h k : ℕ} (hh : h ≤ k) : budget D C h ≤ budget D C k := by
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (Nat.mul_le_mul_left 2 hh)

private theorem budget_base (D C h : ℕ) : C ≤ budget D C h := by
  simpa [budget] using budget_mono D C (Nat.zero_le h)

private theorem budget_succ (D C h : ℕ) :
    budget D C (h+1) = contractionFactor D * (contractionFactor D * budget D C h) := by
  simp only [budget, Nat.mul_add, Nat.mul_one, pow_add]
  ring

private theorem OrderedTensorTree.formulaBound_prune {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) :
    t.prune.FormulaBound (budget D C t.height) := by
  induction t with
  | scalar => simpa [height, budget, prune, Pruned.FormulaBound, FormulaBound] using ht
  | stub v M =>
    simp only [height, budget, Nat.mul_zero, pow_zero, one_mul, prune]
    exact ⟨ht, fun e ↦ Empty.elim e⟩
  | unary M t ih =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C t.height
    exact (Pruned.formulaBound_post (hC.trans h₀) (root_bounded t hb.2)
      (fun o a ↦ (ht.1 o a).mono h₀) (ih hb.2 ht.2)).mono (le_factor_mul ..)
  | branch B t u ih jh =>
    rw [height, budget_succ, prune]
    have h₀ := budget_base D C (max t.height u.height)
    exact Pruned.formulaBound_fuse (hC.trans h₀) (root_bounded t hb.2.1) (root_bounded u hb.2.2)
      (fun o a b ↦ (ht.1 o a b).mono h₀)
      ((ih hb.2.1 ht.2.1).mono (budget_mono D C (le_max_left ..)))
      ((jh hb.2.2 ht.2.2).mono (budget_mono D C (le_max_right ..)))

/-- Pruning preserves the contraction as a formal polynomial in the patch inputs.
Every coefficient in the resulting tree admits an expression of bounded weight. -/
theorem OrderedTensorTree.trivalent_pruning_formulaBound {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) (hports : 2 ≤ t.labels.length) :
    ∃ (u : TrivalentTree (MvPolynomial I F) d q), u.labels = t.labels ∧ u.Bounded D ∧
      u.vertices + 2 = t.labels.length + 1 ∧ (∀ x, u.eval x = t.eval x) ∧
      u.FormulaBound (contractionFactor D ^ (2*t.height+1) * C) := by
  have hl := t.labels_prune
  have he := t.eval_prune
  have hdim := t.bounded_prune hb
  have hc := t.formulaBound_prune hC hb ht
  cases hp : t.prune with
  | scalar v =>
    rw [hp] at hl
    change [] = t.labels at hl
    simp [← hl] at hports
  | tree M u =>
    rw [hp] at hl hdim hc
    cases u with
    | port v =>
      change [v] = t.labels at hl
      simp [← hl] at hports
    | branch B l r =>
      let u := TrivalentTree.branch (triPostcomp M B) l r
      have hlu : u.labels = t.labels := hl
      have hdu : u.Bounded D := ⟨t.root_bounded hb, hdim.2⟩
      refine ⟨u, hlu, hdu, ?_, ?_, ?_⟩
      · have hh := u.vertices_add_one_eq_length
        rw [hlu] at hh
        omega
      · intro x
        specialize he x
        rw [hp] at he
        exact (triEval_postcomp M B _ _).trans he
      · have h₀ := hC.trans (budget_base D C t.height)
        obtain ⟨hB, hL, hR⟩ := branch_formulaBound.mp hc.2
        have hu : u.FormulaBound (contractionFactor D * budget D C t.height) :=
          branch_formulaBound.mpr ⟨fun o a b ↦ hasFormula_triPostcomp h₀ hdim.1 hc.1 hB o a b,
            hL.mono (le_factor_mul ..), hR.mono (le_factor_mul ..)⟩

        convert hu using 1
        simp only [budget, pow_succ]
        ring

/-- Pruning preserves the contraction as a formal polynomial in the patch inputs.
The same straight-line program computes all entries of the resulting tree. -/
theorem OrderedTensorTree.trivalent_pruning_cost {q D C : ℕ}
    (t : OrderedTensorTree (MvPolynomial I F) d q)
    (hC : 1 ≤ C) (hb : t.Bounded D) (ht : t.FormulaBound C) (hports : 2 ≤ t.labels.length) :
    ∃ (u : TrivalentTree (MvPolynomial I F) d q), u.labels = t.labels ∧ u.Bounded D ∧
      u.vertices + 2 = t.labels.length + 1 ∧ (∀ x, u.eval x = t.eval x) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : u.Entry → Fin r),
        (∀ e, registerPolynomial p (out e) = u.entry e) ∧
          p.cost ≤ u.vertices * D^3 * (contractionFactor D ^ (2*t.height+1) * C) := by
  obtain ⟨u, hl, hbu, hv, he, hu⟩ := t.trivalent_pruning_formulaBound hC hb ht hports
  refine ⟨u, hl, hbu, hv, he, ?_⟩
  choose E hE hcost using hu
  let p := Expression.compileFamily E
  refine ⟨p.registers, p.program, p.output,
    fun e ↦ (registerPolynomial_compileFamily E e).trans (hE e), ?_⟩
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : u.Entry, contractionFactor D ^ (2*t.height+1) * C :=
      Finset.sum_le_sum (fun e _ ↦ (Nat.le_succ _).trans (hcost e))
    _ = Fintype.card u.Entry * (contractionFactor D ^ (2*t.height+1) * C) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (u.card_entry_le hbu)

end
end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchBatchCost
section
/-! # Computing all pruned tables of a patch

A single program computes the table entries for all terms in the straightening
identity. The exponent is linear in the wire width when the patch size, hence
the maximum number of vertices and the triangulation depth, is fixed.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace PlanarPatch

open Arithmetic

variable {F I V T : Type*} [Field F] [Fintype T] {d : V → ℕ} {q : ℕ}

/-- Compile every entry at every vertex in every summand into one program. -/
theorem compile_tree_tables {D W n : ℕ} (u : T → TrivalentTree (MvPolynomial I F) d q)
    (hb : ∀ k, (u k).Bounded D) (hn : ∀ k, (u k).vertices ≤ n)
    (hw : ∀ k, (u k).FormulaBound W) :
    ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
      (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
        p.cost ≤ Fintype.card T * n * D^3 * W := by
  classical
  choose E hE hC using fun ke : (k : T) × (u k).Entry ↦ hw ke.1 ke.2
  let p := Expression.compileFamily E
  refine ⟨p.registers, p.program, fun k e ↦ p.output ⟨k,e⟩,
    fun k e ↦ (registerPolynomial_compileFamily E ⟨k,e⟩).trans (hE ⟨k,e⟩), ?_⟩
  have hc : Fintype.card ((k : T) × (u k).Entry) ≤ Fintype.card T * (n * D^3) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : T, n * D^3 := Finset.sum_le_sum fun k _ ↦
        ((u k).card_entry_le (hb k)).trans (Nat.mul_le_mul_right _ (hn k))
      _ = _ := by simp
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : (k : T) × (u k).Entry, W :=
      Finset.sum_le_sum fun ke _ ↦ (Nat.le_succ _).trans (hC ke)
    _ = Fintype.card ((k : T) × (u k).Entry) * W := by simp
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right W hc

/-- With width at most `8*w`, each pruning operation has formula growth
at most `2^(20*(w+1))`. -/
theorem contractionFactor_le_pow {D w : ℕ} (hD : D ≤ 2^(8*w)) :
    contractionFactor D ≤ 2^(20*(w+1)) := by
  have hd : D+1 ≤ 2^(8*w+1) := by
    rw [pow_succ]
    have hp : 0 < 2^(8*w) := by positivity
    omega
  calc
    _ ≤ 4 * (2^(8*w+1))^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd 2)
    _ = 2^(2 + (8*w+1)*2) := by rw [pow_add 2 2, pow_mul 2 (8*w+1) 2]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The gate budget for the whole patch, with the dependence on the width
and the fixed patch parameters separated explicitly. -/
theorem patch_table_gate_budget {m n D C H w a c : ℕ}
    (hm : m ≤ 2^(w+c)) (hD : D ≤ 2^(8*w)) (hC : C ≤ 2^(a*(w+1))) :
    m*n*D^3*(contractionFactor D^(2*H+1)*C) ≤
      2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  have hn : n ≤ (2 : ℕ)^n := Nat.lt_two_pow_self.le
  have bound := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul hm hn) (Nat.pow_le_pow_left hD 3))
    (Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) (2*H+1)) hC)
  refine bound.trans ?_
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.zero_le (c*w), Nat.zero_le (n*w)]

/-- For given polynomial tables, prune an entire straightening decomposition
and compute the resulting coefficients together. There are at most `2^(w+c)`
terms, bonds have dimension at most `2^(8*w)`, and the starting coefficient
weight is at most `2^(a*(w+1))`. The final program has `2^O(w+1)` gates for
fixed `c, n, H, a`. -/
theorem compile_pruned_patch_with_formulas {w c a H n D C : ℕ}
    (t : T → OrderedTensorTree (MvPolynomial I F) d q)
    (hm : Fintype.card T ≤ 2^(w+c)) (hD : D ≤ 2^(8*w))
    (hC : 1 ≤ C) (hsize : C ≤ 2^(a*(w+1)))
    (hb : ∀ k, (t k).Bounded D) (hc : ∀ k, (t k).FormulaBound C)
    (hh : ∀ k, (t k).height ≤ H)
    (hp : ∀ k, 2 ≤ (t k).labels.length) (hn : ∀ k, (t k).labels.length ≤ n+1) :
    ∃ (u : T → TrivalentTree (MvPolynomial I F) d q),
      (∀ k, (u k).labels = (t k).labels ∧ (u k).Bounded D ∧
        (u k).vertices + 2 = (t k).labels.length + 1 ∧ ∀ x, (u k).eval x = (t k).eval x) ∧
      (∀ k, (u k).FormulaBound (2^((20*(2*H+1)+a)*(w+1)))) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
        (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
          p.cost ≤ 2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  classical
  choose u hul hub huv hue huf using fun k ↦
    (t k).trivalent_pruning_formulaBound hC (hb k) (hc k) (hp k)
  refine ⟨u, fun k ↦ ⟨hul k, hub k, huv k, hue k⟩, ?_⟩
  have hweight (k : T) : (u k).FormulaBound (contractionFactor D^(2*H+1)*C) := by
    intro e
    apply (huf k e).mono
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by unfold contractionFactor; positivity) (by have := hh k; omega)
  have hvertex (k : T) : (u k).vertices ≤ n := by have := huv k; have := hn k; omega
  obtain ⟨r,p,out,he,hs⟩ := compile_tree_tables u hub hvertex hweight
  refine ⟨fun k e => (hweight k e).mono ?_, r,p,out,he,hs.trans (patch_table_gate_budget hm hD hsize)⟩
  calc
    _ ≤ (2^(20*(w+1)))^(2*H+1) * 2^(a*(w+1)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (contractionFactor_le_pow hD) _) hsize
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- For given polynomial tables, prune an entire straightening decomposition
and compute the resulting coefficients together. There are at most `2^(w+c)`
terms, bonds have dimension at most `2^(8*w)`, and the starting coefficient
weight is at most `2^(a*(w+1))`. The final program has `2^O(w+1)` gates for
fixed `c, n, H, a`. -/
theorem compile_pruned_patch {w c a H n D C : ℕ}
    (t : T → OrderedTensorTree (MvPolynomial I F) d q)
    (hm : Fintype.card T ≤ 2^(w+c)) (hD : D ≤ 2^(8*w))
    (hC : 1 ≤ C) (hsize : C ≤ 2^(a*(w+1)))
    (hb : ∀ k, (t k).Bounded D) (hc : ∀ k, (t k).FormulaBound C)
    (hh : ∀ k, (t k).height ≤ H)
    (hp : ∀ k, 2 ≤ (t k).labels.length) (hn : ∀ k, (t k).labels.length ≤ n+1) :
    ∃ (u : T → TrivalentTree (MvPolynomial I F) d q),
      (∀ k, (u k).labels = (t k).labels ∧ (u k).Bounded D ∧
        (u k).vertices + 2 = (t k).labels.length + 1 ∧ ∀ x, (u k).eval x = (t k).eval x) ∧
      ∃ (r : ℕ) (p : Program F I r) (out : (k : T) → (u k).Entry → Fin r),
        (∀ k e, registerPolynomial p (out k e) = (u k).entry e) ∧
          p.cost ≤ 2^((c+1+n+24+20*(2*H+1)+a)*(w+1)) := by
  obtain ⟨u,hu,_,hprogram⟩ := compile_pruned_patch_with_formulas t hm hD hC hsize hb hc hh hp hn
  exact ⟨u,hu,hprogram⟩

end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuitShapes
section
/-!
# Scalar parameters of a circuit shape

Erase the scalar labels of a division-free program. Restoring arbitrary labels gives a polynomial
map from a finite affine space to the space of degree-`d` coefficient vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial

noncomputable section

variable {σ A B : Type*}

/-- Assign a scalar to an unlabelled gate when it is a scalar input. -/
private def labelGate (a : A) {ρ : Type*} : Gate Unit σ ρ → Gate A σ ρ
  | .constant _ => .constant a
  | .input i => .input i
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

/-- The scalar label of a register is used precisely when the register is a scalar input. -/
def labelProgram : {r : ℕ} → Program Unit σ r → (Fin r → A) → Program A σ r
  | 0, .nil, _ => .nil
  | _ + 1, .step p g, a => (labelProgram p (fun i ↦ a i.succ)).step (labelGate (a 0) g)

private theorem labelProgram_cost {r : ℕ} (p : Program Unit σ r) (a : Fin r → A) :
    (labelProgram p a).cost = p.cost := by
  induction p with
  | nil => rfl
  | step p g ih =>
    cases g <;> simp only [labelProgram, labelGate, Program.cost_step, ih, Gate.cost]

/-- Every labelled program is realized by its unlabelled shape. -/
private theorem exists_labelProgram [Zero A] {r : ℕ} (p : Program A σ r) :
    ∃ (q : Program Unit σ r) (a : Fin r → A), labelProgram q a = p := by
  induction p with
  | nil => exact ⟨.nil, Fin.elim0, rfl⟩
  | step p g ih =>
    obtain ⟨q, a, rfl⟩ := ih
    cases g with
    | constant c => exact ⟨q.step (.constant ()), Fin.cases c a, rfl⟩
    | input i => exact ⟨q.step (.input i), Fin.cases 0 a, rfl⟩
    | add i j => exact ⟨q.step (.add i j), Fin.cases 0 a, rfl⟩
    | sub i j => exact ⟨q.step (.sub i j), Fin.cases 0 a, rfl⟩
    | mul i j => exact ⟨q.step (.mul i j), Fin.cases 0 a, rfl⟩

/-- Mapping all scalar labels in a fixed circuit commutes with computing its formal output. -/
private theorem map_labelProgram_register [CommRing A] [CommRing B] (h : A →+* B)
    {r : ℕ} (q : Program Unit σ r) (a : Fin r → A) (i : Fin r) :
    MvPolynomial.map h (registerPolynomial (labelProgram q a) i) =
      registerPolynomial (labelProgram q (h ∘ a)) i := by
  induction q with
  | nil => exact Fin.elim0 i
  | step p g ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases g <;> simp [labelProgram, labelGate, gatePolynomial, ih, Function.comp_def]
    · exact ih (fun j ↦ a j.succ) j

/-- A size-bounded circuit shape with one designated output. The size bound counts binary
operations, so it is independent of scalar labels. -/
structure CircuitShape (σ : Type*) (s : ℕ) where
  registers : ℕ
  program : Program Unit σ registers
  output : Fin registers
  cost_le : program.cost ≤ s

/-- Polynomial map on the scalar labels of the registers of this shape. Coordinates corresponding
to variable inputs and arithmetic gates do not affect the map. -/
def circuitShapeCoordinates (K : Type*) [Field K] {s : ℕ} (d : ℕ) (q : CircuitShape σ s)
    (i : DegreeMonomial σ d) : MvPolynomial (Fin q.registers) K :=
  degreeCoefficientVector d (registerPolynomial (labelProgram q.program X) q.output) i

private theorem aeval_circuitShapeCoordinates {K L : Type*} [Field K] [Field L] [Algebra K L]
    {s : ℕ} (d : ℕ) (q : CircuitShape σ s) (a : Fin q.registers → L)
    (i : DegreeMonomial σ d) :
    aeval a (circuitShapeCoordinates K d q i) =
      degreeCoefficientVector d (registerPolynomial (labelProgram q.program a) q.output) i := by
  let h : MvPolynomial (Fin q.registers) K →+* L := (aeval a).toRingHom
  have hm := map_labelProgram_register h q.program X q.output
  have ha : h ∘ X = a := _root_.funext fun j ↦ aeval_X a j
  rw [ha] at hm
  simpa only [circuitShapeCoordinates, degreeCoefficientVector, coeff_map, h, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    using congrArg (fun f : MvPolynomial σ L ↦ f.coeff i.val) hm

/-- The union of parametrized circuit-shape images is exactly the family of degree-component
outputs, in any extension field. -/
theorem mem_circuitCoefficientVectors_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d s : ℕ} {v : DegreeMonomial σ d → L} :
    v ∈ circuitCoefficientVectors L σ d s ↔
      ∃ (q : CircuitShape σ s) (a : Fin q.registers → L),
        (fun i ↦ aeval a (circuitShapeCoordinates K d q i)) = v := by
  constructor
  · rintro ⟨r, p, o, hp, rfl⟩
    obtain ⟨q, a, rfl⟩ := exists_labelProgram p
    let shape : CircuitShape σ s := ⟨r, q, o, (labelProgram_cost q a) ▸ hp⟩
    exact ⟨shape, a, _root_.funext (aeval_circuitShapeCoordinates (K := K) d shape a)⟩
  · rintro ⟨q, a, rfl⟩
    refine ⟨q.registers, labelProgram q.program a, q.output,
      (labelProgram_cost q.program a).trans_le q.cost_le, ?_⟩
    exact (_root_.funext (aeval_circuitShapeCoordinates (K := K) d q a)).symm

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ParseTable
section
/-! # Integral graded parse tables for homogeneous circuit outputs

Each node of an ordered parse chooses a variable at a leaf or an ordered pair of slots at
a product. Natural index `k` in `parseForm` denotes homogeneous degree `k + 1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial
open scoped Classical

noncomputable section

/-- A leaf weight or a product weight indexed by the parent slot, degree, split, and child slots. -/
abbrev ParseParameter (n : ℕ) (G σ : Type*) := (G × σ) ⊕ (G × Fin (n+1) × Fin (n+1) × G × G)

variable {n : ℕ} {G σ R S : Type*} [Fintype G] [Fintype σ] [CommSemiring R] [CommSemiring S]

/-- The form of degree `k+1` in the designated slot. At degrees up to `n` all degree and split
indices lie in the parameter format without wrapping. -/
def parseForm (x : ParseParameter n G σ → R) : ℕ → G → MvPolynomial σ R
  | 0, g => ∑ i, C (x (.inl (g,i))) * X i
  | k + 1, g => ∑ q : Fin (k+1) × G × G,
      C (x (.inr (g, Fin.ofNat (n+1) k, Fin.ofNat (n+1) q.1.val, q.2.1, q.2.2))) *
        parseForm x q.1.val q.2.1 * parseForm x (k-q.1.val) q.2.2
termination_by k _ => k
decreasing_by all_goals have := q.1.isLt; omega

theorem parseForm_zero (x : ParseParameter n G σ → R) (g : G) :
    parseForm x 0 g = ∑ i, C (x (.inl (g,i))) * X i := by rw [parseForm]

theorem parseForm_succ (x : ParseParameter n G σ → R) (k : ℕ) (g : G) :
    parseForm x (k+1) g = ∑ q : Fin (k+1) × G × G,
      C (x (.inr (g, Fin.ofNat (n+1) k, Fin.ofNat (n+1) q.1.val, q.2.1, q.2.2))) *
        parseForm x q.1.val q.2.1 * parseForm x (k-q.1.val) q.2.2 := by rw [parseForm]

/-- The universal parse polynomial specializes over every coefficient semiring. -/
theorem map_parseForm (f : R →+* S) (x : ParseParameter n G σ → R) (k : ℕ) (g : G) :
    map f (parseForm x k g) = parseForm (f ∘ x) k g := by
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
    cases k with
    | zero => simp only [parseForm_zero, map_sum, map_mul, map_C, map_X, Function.comp_apply]
    | succ k =>
      rw [parseForm_succ, parseForm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [map_mul, map_C, Function.comp_apply, ih _ q.1.isLt,
        ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _))]

/-- The integral coordinate map in the full space of homogeneous degree-`n` coefficients. -/
def parseCoordinates (n : ℕ) (g : G) (m : DegreeMonomial σ n) :
    MvPolynomial (ParseParameter n G σ) ℤ :=
  (parseForm (X : ParseParameter n G σ → MvPolynomial _ ℤ) (n - 1) g).coeff m.val

theorem eval₂_parseCoordinates {R : Type*} [CommRing R] (g : G) (m : DegreeMonomial σ n)
    (x : ParseParameter n G σ → R) :
    eval₂ (Int.castRingHom R) x (parseCoordinates n g m) = (parseForm x (n - 1) g).coeff m.val := by
  let f := eval₂Hom (Int.castRingHom R) x
  have hx : f ∘ (X : ParseParameter n G σ → MvPolynomial _ ℤ) = x := by
    funext j
    exact eval₂_X _ _ j
  have h := map_parseForm f (X : ParseParameter n G σ → MvPolynomial _ ℤ) (n - 1) g
  rw [hx] at h
  exact (coeff_map f _ _).symm.trans (congrArg (fun p : MvPolynomial σ R ↦ p.coeff m.val) h)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCircuitTransport
section
/-! # Scalar extension for degree-component border circuits -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

private theorem circuitCoefficientVectors_eq_image (K L σ : Type*) [Field K] [Field L] [Algebra K L]
    (d s : ℕ) :
    circuitCoefficientVectors L σ d s = polynomialFamilyImage L (@circuitShapeCoordinates σ K _ s d) := by
  ext v
  exact mem_circuitCoefficientVectors_iff (K := K)

/-- Over an infinite ground field, testing membership in the Zariski closure of bounded-size
degree-component circuit outputs gives the same answer after any field extension. -/
theorem circuitClosure_map_iff {K L σ : Type*} [Field K] [Field L] [Algebra K L] [Infinite K]
    (d s : ℕ) (f : MvPolynomial σ K) :
    (degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) ∈
      zeroLocus L (vanishingIdeal L (circuitCoefficientVectors L σ d s))) ↔
    (degreeCoefficientVector d f ∈ zeroLocus K (vanishingIdeal K (circuitCoefficientVectors K σ d s))) := by
  have hmap : degreeCoefficientVector d (MvPolynomial.map (algebraMap K L) f) =
      algebraMap K L ∘ degreeCoefficientVector d f := by
    funext m
    exact coeff_map _ _ _
  rw [hmap, circuitCoefficientVectors_eq_image K L, circuitCoefficientVectors_eq_image K K]
  exact mem_polynomialFamilyClosure_baseChange_iff L _ _

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BorderCharacteristic
section
/-!
# Characteristic invariance of degree-component border circuit size

For a polynomial with integer coefficients, the border complexity of its image in a field
depends only on the characteristic. The common comparison field is the algebraic closure of
the prime field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

/-- Extending the coefficient field preserves degree-component border size. -/
theorem degreeBorderSizeAtMost_map_iff {P F σ : Type*} [Field P] [Field F]
    [Algebra P F] (d s : ℕ) (f : MvPolynomial σ P) :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (algebraMap P F) f) ↔
      DegreeBorderSizeAtMost d s f := by
  let : Algebra P (AlgebraicClosure F) :=
    ((algebraMap F (AlgebraicClosure F)).comp (algebraMap P F)).toAlgebra
  let e : AlgebraicClosure P →ₐ[P] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure P) (AlgebraicClosure F) := e.toRingHom.toAlgebra
  have h := circuitClosure_map_iff (K := AlgebraicClosure P) (L := AlgebraicClosure F) d s
    (MvPolynomial.map (algebraMap P (AlgebraicClosure P)) f)
  unfold DegreeBorderSizeAtMost
  simp only [MvPolynomial.map_map] at h ⊢
  convert h using 3
  congr 2
  ext a
  exact (e.commutes a).symm

private theorem map_intCast_atMost_iff {σ : Type*} (d s : ℕ) (f : MvPolynomial σ ℤ)
    (P E : Type*) [Field P] [Field E] [Algebra P E] :
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom E) f) ↔
    DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom P) f) := by
  have h := degreeBorderSizeAtMost_map_iff (F := E) d s (MvPolynomial.map (Int.castRingHom P) f)
  rwa [MvPolynomial.map_map, show (algebraMap P E).comp (Int.castRingHom P) =
    Int.castRingHom E from Subsingleton.elim _ _] at h

/-- The border complexity of an integer polynomial agrees over all fields of a fixed
characteristic, including characteristic zero. -/
theorem degreeBorderSize_eq_of_charP (F G : Type*) [Field F] [Field G] (p : ℕ)
    [CharP F p] [CharP G p] {σ : Type*} (d : ℕ) (f : MvPolynomial σ ℤ) :
    degreeBorderSize d (MvPolynomial.map (Int.castRingHom F) f) =
      degreeBorderSize d (MvPolynomial.map (Int.castRingHom G) f) := by
  have equiv (s : ℕ) :
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom F) f) ↔
      DegreeBorderSizeAtMost d s (MvPolynomial.map (Int.castRingHom G) f) := by
    have compare (P : Type) [Field P] [Algebra P F] [Algebra P G] :=
      (map_intCast_atMost_iff d s f P F).trans (map_intCast_atMost_iff d s f P G).symm
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · let : Fact p.Prime := ⟨hp⟩
      let := ZMod.algebra F p
      let := ZMod.algebra G p
      exact compare (ZMod p)
    · let : CharZero F := (CharP.charP_zero_iff_charZero F).mp inferInstance
      let : CharZero G := (CharP.charP_zero_iff_charZero G).mp inferInstance
      exact compare ℚ
  apply le_antisymm <;> apply (degreeBorderSize_le_iff ..).mpr
  · exact (equiv _).mpr ((degreeBorderSize_le_iff ..).mp le_rfl)
  · exact (equiv _).mp ((degreeBorderSize_le_iff ..).mp le_rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end
