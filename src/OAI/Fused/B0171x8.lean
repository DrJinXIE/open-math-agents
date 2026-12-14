-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.BranchFiniteCuts
import OAI.Computability.BorderVNP.BranchTarget
import OAI.Fused.B0070x4
import OAI.Fused.B0032
import OAI.Fused.B0130x5
import OAI.Fused.B0155x0
import OAI.Computability.BorderVNP.BranchWeightedAffineEquation
import OAI.Computability.BorderVNP.BranchSliceTable
import OAI.Computability.BorderVNP.BranchArithmetic
import OAI.Computability.BorderVNP.BranchCurveGeometric
import OAI.Fused.B0102x1

-- SOURCE OAI.Computability.BorderVNP.BranchAdviceBits
section
/-! # Bit lengths of the finite fields used to choose the branch

The parameter count and degree are polynomial in the paper's size parameter `M`.
The number of output coordinates and their scalar exponents can be exponential. Every
extension-cardinality threshold used to choose the slices and the displacement vector
has polynomial binary logarithm under precisely these bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP VPVNP.RadicalCertificate

private theorem clog_max {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded (fun m ↦ Nat.clog 2 (f m)))
    (hg : PolynomiallyBounded (fun m ↦ Nat.clog 2 (g m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (max (f m) (g m))) :=
  (PolynomiallyBounded.clog_add hf hg).of_le fun m ↦ Nat.clog_mono_right _ (by omega)

private theorem perron_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (perronSimplexBound (h m) (d m))) := by
  let c := fun k ↦ (PolynomiallyBounded.const k).clog
  exact PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_add hd (c 1))) hh)

private theorem fiber_pin_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (fiberPinBound (h m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hH := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (c 2).clog hd)
    ((c 4).mul (hh.add (c 2)))
  exact PolynomiallyBounded.clog_mul (c 2).clog (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd) (c 1).clog) hh)

private theorem mixture_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (mixtureBound (h m) (B m) (n m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hrad := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul
    (clog_max hB (c 1).clog) (((hh.add (c 1)).mul hd).add (c 1)).clog) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hn)
    (PolynomiallyBounded.clog_mul (hh.add (c 1)).clog hrad)

/-- The finite constant grid for all fiber cuts has polynomial bit length, even with
exponentially many output coordinates and exponentially large slice exponents. -/
theorem sliceGridBound_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (n m))) := by
  let c := PolynomiallyBounded.const
  have hgeom := clog_max (c 3).clog (PolynomiallyBounded.clog_mul (c 2).clog
    (perron_clog (hh.add (c 2)) (hd.add (c 3)).clog))
  exact clog_max (fiber_pin_clog (hh.add (c 1)) hgeom) (mixture_clog hh (hd.add (c 1))
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hB hh.clog) (c 1).clog)
    (PolynomiallyBounded.clog_add (hh.add (c 1)).clog hn))

/-- The exceptional polynomial in the generic displacement variables has singly
exponential degree, measured in the same size parameter as the grid for the fiber. -/
theorem displacementDegree_clog {h d r : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (r m))) := by
  let c := PolynomiallyBounded.const
  exact perron_clog (hh.add (c 1))
    ((((hh.mul ((c 2).mul hr)).add (c 1)).mul (hd.add (c 1))).add (c 1)).clog

/-- Each extension produced by the grid construction keeps polynomial bit length. -/
theorem grid_field_card_clog {q e D : ℕ → ℕ}
    (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q m)))
    (hD : PolynomiallyBounded (fun m ↦ Nat.clog 2 (D m)))
    (he : ∀ m, e m ≤ q m * max (D m) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m)) :=
  (PolynomiallyBounded.clog_mul hq (clog_max hD (PolynomiallyBounded.const 1).clog)).of_le
    fun m ↦ Nat.clog_mono_right _ (he m)

/-- The entire matrix of row advice (one scalar, offset, target and `h` slopes per row)
requires polynomially many bits over the final field. -/
theorem slice_advice_bits {h e : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (he : PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m))) :
    PolynomiallyBounded (fun m ↦ h m * (h m + 3) * Nat.clog 2 (e m)) :=
  (hh.mul (hh.add (PolynomiallyBounded.const 3))).mul he

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchAdviceBitsTable
section
/-! # The size bounds specialized to the universal homogeneous table

The paired family of degree `n` has `2n` variables, so all its coordinates fit in
`(n+1)^(2n)` digit slots. The table for a gate budget `s` uses the actual terminal and
binary-production labels from Lemma 2.2. Its degree in those parameters is at most
`2n−1`. Size estimates below are indexed by `M`, allowing `s` to grow faster than a
polynomial in `n` while `n,s ≤ M`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP

private theorem digit_le_of_degree {k n : ℕ} (ν : DegreeMonomial (Fin k) n) (i : Fin k) :
    ν.val i ≤ n := (Finsupp.le_degree i ν.val).trans ν.prop.le

/-- The number of formal coefficient coordinates is bounded by the full digit box. -/
theorem card_degreeMonomial_le (k n : ℕ) :
    Nat.card (DegreeMonomial (Fin k) n) ≤ (n+1)^k := by
  let enc (ν : DegreeMonomial (Fin k) n) (i : Fin k) : Fin (n+1) := ⟨ν.val i, Nat.lt_succ_of_le (digit_le_of_degree ν i)⟩
  have hinj : Function.Injective enc := fun x y eq ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun eq i)
  simpa only [Nat.card_eq_fintype_card (α := Fin k → Fin (n+1)), Fintype.card_fun, Fintype.card_fin]
    using Nat.card_le_card_of_injective enc hinj

/-- The paper's digit exponent on all degree-`n` monomials, including non-multilinear
monomials whose prescribed coefficient is zero. -/
def pairedDegreeExponent (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) : ℕ :=
  digitExponent (n+1) ν.val

/-- The slice coefficients occupy distinct slots, also at length zero. -/
theorem pairedDegreeExponent_injective (n : ℕ) : Function.Injective (pairedDegreeExponent n) := by
  cases n with
  | zero =>
    intro x y _
    apply Subtype.ext
    apply Finsupp.ext
    exact fun i ↦ Fin.elim0 (i.cast (by decide))
  | succ n =>
    intro x y eq
    exact Subtype.ext (DFunLike.coe_injective (digitExponent_inj (by omega)
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree x i))
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree y i)) eq))

/-- All original coefficient slots are below the first hyperplane exponent. -/
theorem pairedDegreeExponent_lt (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) :
    pairedDegreeExponent n ν < (n+1)^(2*n) := by
  cases n with
  | zero => simp [pairedDegreeExponent, digitExponent]
  | succ n => exact digitExponent_lt (by omega) (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree ν i))

/-- Number of advice input parameters in the genuine universal parse table. -/
def pairedTableParameters (n s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin (2*n)) (ParseTable.State (Fin (2*n)) s) n)

/-- The table has polynomially many labels in the length and gate budget. -/
theorem pairedTableParameters_le (n s : ℕ) :
    pairedTableParameters n s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
  cases n with
  | zero => simp [pairedTableParameters, ParseTable.State]
  | succ n =>
    simpa [pairedTableParameters] using ParseTable.parameter_count_le (Fin (2*(n+1))) n s

/-- The parameter count remains polynomial when both `n` and `s` are measured against `M`. -/
theorem pairedTableParameters_polynomial {n s : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded s) : PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m)) := by
  let c := PolynomiallyBounded.const
  have vars := (c 2).mul hn
  have states := (vars.add hs).add (c 1)
  exact ((states.mul vars).add ((hn.pow 2).mul (states.pow 3))).of_le fun m ↦ pairedTableParameters_le ..

/-- Actual simultaneous grid and displacement degree bounds for the paired table. -/
theorem pairedTable_choice_bits {n s : ℕ → ℕ} (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded s) :
    let h := fun m ↦ pairedTableParameters (n m) (s m)
    let d := fun m ↦ 2 * n m - 1
    let B := fun m ↦ (n m + 1) ^ (2 * n m)
    let N := fun m ↦ Nat.card (DegreeMonomial (Fin (2 * n m)) (n m))
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (N m))) ∧
      PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (d m + 1))) := by
  let c := PolynomiallyBounded.const
  let vars := fun m ↦ 2 * n m
  have hv : PolynomiallyBounded vars := (c 2).mul hn
  have hd : PolynomiallyBounded (fun m ↦ 2 * n m - 1) := hv.of_le fun _ ↦ Nat.sub_le ..
  have hB := PolynomiallyBounded.clog_pow (hn.add (c 1)).clog hv
  have hh := pairedTableParameters_polynomial hn hs
  exact ⟨sliceGridBound_clog hh hd hB (hB.of_le fun m ↦ Nat.clog_mono_right _ (card_degreeMonomial_le ..)),
    displacementDegree_clog hh hd (hd.add (c 1))⟩

/-- Combined bit lengths of the two geometric choice thresholds at actual length and gate
budget, before extending the field of constants. -/
noncomputable def pairedChoiceBitBudget (n s : ℕ) : ℕ :=
  let h := pairedTableParameters n s
  let d := 2*n - 1
  Nat.clog 2 (sliceGridBound h d ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) +
    Nat.clog 2 (displacementDegree h d (d+1))

/-- One pair of constants works simultaneously for every length and gate budget below
`M`. They are chosen before the circuit, its size, its field, or its characteristic. -/
theorem uniform_paired_choice_bits :
    ∃ A c : ℕ, ∀ M n s : ℕ, n ≤ M → s ≤ M → pairedChoiceBitBudget n s ≤ A*(M+1)^c := by
  let budget (M : ℕ) (u : Fin (M+1) × Fin (M+1)) := pairedChoiceBitBudget u.1.val u.2.val
  have hmax (M : ℕ) := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (budget M)
  choose u _ hu using hmax
  have h₁ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).1.isLt
  have h₂ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).2.isLt
  obtain ⟨hgrid, hdisp⟩ := pairedTable_choice_bits h₁ h₂
  obtain ⟨A, c, hbound⟩ := (hgrid.add hdisp).exists_global_bound
  refine ⟨A, c, fun M n s hn hs ↦ ?_⟩
  let z : Fin (M+1) × Fin (M+1) := (⟨n, Nat.lt_succ_of_le hn⟩, ⟨s, Nat.lt_succ_of_le hs⟩)
  exact (Finset.le_sup (f := budget M) (Finset.mem_univ z)).trans ((hu M) ▸ hbound M)

/-- Both field extensions, and every scalar in the whole advised system of equations, fit
the polynomial-bit budget when the input length and gate budget are at most `M`. -/
theorem pairedTable_field_advice_bits (n s q₀ q₁ q₂ : ℕ → ℕ) (hn : ∀ m, n m ≤ m)
    (hs : ∀ m, s m ≤ m) (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₀ m)))
    (first : ∀ m, q₁ m ≤ q₀ m * max (sliceGridBound (pairedTableParameters (n m) (s m))
      (2*n m-1) ((n m+1)^(2*n m)) (Nat.card (DegreeMonomial (Fin (2*n m)) (n m)))) 1)
    (second : ∀ m, q₂ m ≤ q₁ m * max (displacementDegree (pairedTableParameters (n m) (s m))
      (2*n m-1) (2*n m-1+1)) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₂ m)) ∧
      PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m) *
        (pairedTableParameters (n m) (s m)+3) * Nat.clog 2 (q₂ m)) := by
  have hn' := PolynomiallyBounded.id.of_le hn
  have hs' := PolynomiallyBounded.id.of_le hs
  obtain ⟨h₁, h₂⟩ := pairedTable_choice_bits hn' hs'
  have he := grid_field_card_clog (grid_field_card_clog hq h₁ first) h₂ second
  exact ⟨he, slice_advice_bits (pairedTableParameters_polynomial hn' hs') he⟩

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchParseFamily
section
/-!
# The actual degree-component coefficient table for the branch construction

The graph chart uses a finite numbering of the grammar labels. Its output coordinates
remain the entire degree component, including nonsquarefree monomials. The weighted
equations use the exponents in base `n+1` specified in Section 9.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- Label dimension of the universal table on `v` variables and degree `k+1`. -/
abbrev parameterCount (v k s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin v) (State (Fin v) s) (k+1))

/-- Actual coefficient map over any specified field, with the grammar labels numbered. -/
noncomputable def numberedTable (K : Type*) [Field K] (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) : MvPolynomial (Fin (parameterCount v k s)) K :=
  rename (Fintype.equivFin _) (map (Int.castRingHom K) (table (Fin v) k s ν))

/-- Numbering the parameters and casting the coefficients preserves the parse-degree bound. -/
theorem numberedTable_degree (K : Type*) [Field K] (v k s : ℕ) (ν : DegreeMonomial (Fin v) (k+1)) :
    (numberedTable K v k s ν).totalDegree ≤ 2*k+1 :=
  (totalDegree_rename_le ..).trans ((Finset.sup_mono (support_map_subset _ _)).trans (table_degree_le _ _ _ _))

/-- A nonempty variable set supplies a terminal label and a nonempty parameter chart. -/
theorem parameterCount_pos {v : ℕ} (hv : 0 < v) (k s : ℕ) : 0 < parameterCount v k s := by
  let : Nonempty (GrammarLabel (Fin v) (State (Fin v) s) (k+1)) := ⟨Sum.inl (0,⟨0,hv⟩)⟩
  exact Fintype.card_pos

/-- The genuine digit exponents distinguish the entire degree component. -/
theorem degreeMonomial_digits (v k : ℕ) :
    Function.Injective (fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val) ∧
      ∀ ν : DegreeMonomial (Fin v) (k+1), digitExponent (k+2) ν.val < (k+2)^v := by
  have hd (ν : DegreeMonomial (Fin v) (k+1)) (j) : ν.val j < k+2 :=
    (Finsupp.le_degree j ν.val).trans_lt (by rw [ν.property]; omega)
  refine ⟨fun p q hp => Subtype.ext (DFunLike.ext' (digitExponent_inj (by omega) (hd p) (hd q) hp)),
    fun p => digitExponent_lt (by omega) (hd p)⟩

/-- Renaming the label parameters by their enumeration preserves the actual image set. -/
theorem numberedTable_image (K : Type*) [Field K] (v k s : ℕ) :
    polynomialImage (numberedTable K v k s) =
      polynomialImage (fun i => map (Int.castRingHom K) (table (Fin v) k s i)) :=
  polynomialImage_rename (Fintype.equivFin _) _

/-- The field change of the numbered table is the coefficientwise extension of the table. -/
theorem numberedTable_map {E K : Type*} [Field E] [Field K] (i : E →+* K) (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    map i (numberedTable E v k s ν) = numberedTable K v k s ν := by
  rw [numberedTable, numberedTable, map_rename, map_map]
  exact congrArg (rename _) (congrArg (fun f : ℤ →+* K => map f (table (Fin v) k s ν))
    (Subsingleton.elim ..))

/-- The §9 input for every integral polynomial supplied by a genuine degree-component
border approximation, over the algebraic closure of the original field. -/
theorem numbered_table_closure_of_borderApprox {F : Type*} [Field F] (v k s : ℕ)
    (p : MvPolynomial (Fin v) ℤ)
    (hp : BorderApprox (k+1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable (AlgebraicClosure F) v k s)) := by
  rw [numberedTable_image]
  exact tableClosure_of_borderApprox_int p k s hp

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchNumberedReader
section
/-! # The numbered universal table in the affine-equation reader

The chart variables use the enumeration of production labels of the universal grammar.
For every assignment to these variables, the degree-component sum in the weighted
affine equation is exactly one dynamic-programming table entry. All degree-component
monomials are accounted for, even when a coefficient specializes to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable

variable {E R : Type*} [Field E] [Field R] {v k s : ℕ}

/-- Read grammar production labels from the numbered parameter vector. -/
noncomputable def numberedGrammar (x : Fin (parameterCount v k s) → R) :
    ParseGrammar R (Fin v) (State (Fin v) s) (k+1) where
  terminal j i := x (Fintype.equivFin _ (.inl (j,i)))
  binary d j r l u := x (Fintype.equivFin _ (.inr ⟨d,j,r,l,u⟩))

/-- Evaluating any one coordinate of the numbered table reads the corresponding
coefficient of the specialized grammar polynomial. -/
theorem eval_numberedTable (f : E →+* R) (x : Fin (parameterCount v k s) → R)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    eval₂Hom f x (numberedTable E v k s ν) =
      ((numberedGrammar x).eval (Fin.last k) 0).coeff ν.val := by
  let G := numberedGrammar x
  have he : G.labelValue = x ∘ Fintype.equivFin _ := by
    funext j
    rcases j with ⟨j,i⟩ | ⟨d,j,r,l,u⟩ <;> rfl
  rw [numberedTable, coe_eval₂Hom, eval₂_rename, eval₂_map,
    show f.comp (Int.castRingHom E) = Int.castRingHom R from Subsingleton.elim .., ← he]
  exact G.specialize_coefficient _ _ _

/-- The full weighted sum of the numbered table's coordinates is one entry in the
shared layer-by-layer table, evaluated at the indicated powers of the slice scalar. -/
theorem numberedTable_weighted [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (x : Fin (parameterCount v k s) → R) (a : R) :
    ∑ ν : DegreeMonomial (Fin v) (k+1), eval₂Hom f x (numberedTable E v k s ν) *
      a ^ digitExponent (k+2) ν.val =
    (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] := by
  classical
  rw [show (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] =
      eval (fun i => a^((k+2)^i.val)) ((numberedGrammar x).eval (Fin.last k) 0) from
    tableRows_correct _ _ _ _ (Fin.last k) 0, eval_at_digit_powers]
  simp_rw [eval_numberedTable]
  let p := (numberedGrammar x).eval (Fin.last k) 0
  have hh : p.IsHomogeneous (k+1) := (numberedGrammar x).eval_isHomogeneous (Fin.last k) 0
  let inc (i : p.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun he => (mem_support_iff.mp i.property) (hh.coeff_eq_zero he)⟩
  have hi : Function.Injective inc := fun i j h => Subtype.ext (congrArg (fun q : DegreeMonomial (Fin v) (k+1) => q.val) h)
  change _ = ∑ i ∈ p.support, p.coeff i * a ^ digitExponent (k+2) i
  rw [← Finset.sum_coe_sort p.support]
  symm
  apply Fintype.sum_of_injective inc hi
  · intro ν hn
    have h : ν.val ∉ p.support := fun h => hn ⟨⟨ν.val, h⟩, Subtype.ext rfl⟩
    rw [notMem_support_iff.mp h, zero_mul]
  · intro i
    rfl

/-- Evaluation of the selected branch equation for the actual universal numbered
coefficient map. The only access to the output coefficient vector is via its scalar offset. -/
theorem eval_numbered_affineEquation [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (chart : Option (Fin (parameterCount v k s))) (c : DegreeMonomial (Fin v) (k+1) → E)
    (pins : Finset (Fin (parameterCount v k s + 1))) (p : Fin (parameterCount v k s + 1) → E)
    (a target : Fin (parameterCount v k s) → E) (i : Fin (parameterCount v k s)) (t : R)
    (x : Fin (parameterCount v k s) → R) :
    let e := fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val
    let B := (k+2)^v
    let val := eval₂Hom f x
    let den := val (affineChartDen (K := E) chart)
    let row := fun j => graphSliceRow c pins p e B (a j)
    eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) =
      den * ((tableRows (numberedGrammar x) (fun j => (f (a i))^((k+2)^j.val)) (k+1) le_rfl)[k][0] -
        f (weightedOffset c pins p e B (a i))) +
      (∑ j : pins, val (affineChartDen ((_root_.finSuccEquiv _) j.val)) *
        (f (a i))^(residualExponent e B pins (.inr j))) +
      t * (val (affineChartNum chart i) - f (target i) * den) := by
  intro e B val den row
  rw [show eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) = _ from
    eval_weighted_affineEquation f _ chart c pins p e B a target i t x]
  rw [numberedTable_weighted f x]

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchConstruction
section
/-!
# From image closure to the finite advice-field branch

This is the curve construction of Proposition 9.2. The coefficient map and prescribed
point are defined over a finite field. The hypothesis is membership in the actual
image closure over its algebraic closure. The resulting system is in the original
affine parameters and one deformation variable, has bounded degree and uses the
weighted rows specified by finite scalar advice. Its generic point specializes all
prescribed output coordinates simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial

variable {E₀ : Type v} {K : Type u} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K]
  [Algebra E₀ K] {I : Type*} [Fintype I] {h : ℕ}

private theorem map_graphSliceRow {E L : Type*} [Field E] [Field L] (f : E →+* L)
    (c : I → E) (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    map f (graphSliceRow c s p e B a) = graphSliceRow (f ∘ c) s (f ∘ p) e B (f a) := by
  simp only [graphSliceRow, map_sum, map_mul, map_C, map_pow]
  apply Finset.sum_congr rfl
  intro j _
  cases j <;> simp [fiberResiduals]

/-- Advice data for the weighted slices and the affine deformation. -/
structure CurveAdvice (E : Type*) (h : ℕ) where
  /-- Index of the chosen standard projective chart. -/
  chart : Option (Fin h)
  /-- Parameter coordinates fixed during the first finite cut. -/
  pins : Finset (Fin (h+1))
  /-- Constants used in these coordinate hyperplanes. -/
  pinValue : Fin (h+1) → E
  /-- Scalars selecting the weighted slices. -/
  scalar : Fin h → E
  /-- Constant displacement yielding a generically nonsingular curve. -/
  target : Fin h → E

/-- The square branch system computed from the advice, before any specialization of t. -/
noncomputable def CurveAdvice.equations {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (B : ℕ) :
    Fin h → MvPolynomial (Option (Fin h)) E :=
  affineEquation Y advice.chart
    (fun i => graphSliceRow c advice.pins advice.pinValue e B (advice.scalar i)) advice.target

/-- Each full row has total degree at most the table degree plus two. -/
theorem CurveAdvice.equations_degree {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (d B : ℕ)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (j : Fin h) :
    (advice.equations Y c e B j).totalDegree ≤ d+2 :=
  affineEquation_degree Y advice.chart hd _ (fun _ => graphSliceRow_degree ..) advice.target j

set_option maxHeartbeats 2000000 in
/-- The finite field, bounded equations, geometric branch, arithmetic branch and finite
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branches_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          Nonempty (GeometricBranch (fun i => map E.subtype (YE i)) (E.subtype ∘ cE)
            (fun i => genericRow (map E.subtype (G i)))) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  let T := DeformationField K
  have : Infinite T := Infinite.of_injective (algebraMap K T) (algebraMap K T).injective
  let t := algebraMap (Polynomial K) T Polynomial.X
  let yK := fun i => map (algebraMap E₀ K) (Y i)
  let cK := algebraMap E₀ K ∘ c
  have hyK (i) : (yK i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset _ _)).trans (hY i)
  obtain ⟨k,E₁,hE₁,hcard₁,hk,s,p,a,hcut,z,hz⟩ := exists_finite_slices yK c e d B hh hyK he hB hc
  let := Fintype.ofFinite E₁
  let D₁ := fun i => graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i)
  let D := fun i => map E₁.subtype (D₁ i)
  have hD (i) : (D i).totalDegree ≤ 1 :=
    (Finset.sup_mono (support_map_subset E₁.subtype (D₁ i))).trans
      (graphSliceRow_degree (E := E₁) _ s p e B (a i))
  obtain ⟨E₂,hE₂,hcard₂,v,f,hv,q,heq⟩ := choose_affine_slice_target (T := T) E₁ yK k hyK D hD
  let E := E₂.restrictScalars E₀
  have : Finite E := hE₂
  let vv := E₂.subtype ∘ v
  obtain ⟨M⟩ := geometric_branch_of_finite_slice yK k hk D hD hyK hcut z cK hz.1 hz.2 vv f hv q heq
  let inc : E →+* K := E.subtype
  let inc₁ : E₁ →+* K := E₁.subtype
  let lift : E₁ →+* E := algebraMap E₁ E₂
  let vE : Fin h → E := v
  let advice : CurveAdvice E h := ⟨k,s,lift ∘ p,lift ∘ a,vE⟩
  let yE := fun i => map (algebraMap E₀ E) (Y i)
  let cE := algebraMap E₀ E ∘ c
  let G := advice.equations yE cE e B
  have yi : (fun i => map inc (yE i)) = yK := by
    funext i; rw [show yE i = map (algebraMap E₀ E) (Y i) from rfl, map_map]; rfl
  have ci : inc ∘ cE = cK := rfl
  have di (i) : map inc (graphSliceRow cE s (lift ∘ p) e B (lift (a i))) = D i := by
    change map inc _ = map inc₁ (graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i))
    rw [map_graphSliceRow inc, map_graphSliceRow inc₁]
    rfl
  have gi (i) : map (deformationMap inc) (genericRow (G i)) =
      affineRow k t (fun j => map (algebraMap K T) (affineSlice yK k (D j))) (algebraMap K T ∘ vv) i := by
    rw [genericRow_map]
    let D₂ := fun j => graphSliceRow cE s (lift ∘ p) e B (lift (a j))
    change genericRow (map inc (affineEquation yE k D₂ vE i)) = _
    rw [map_affineEquation inc, yi, show (fun j => map inc (D₂ j)) = D from funext di]
    change genericRow (affineEquation yK k D vv i) = _
    exact specialize_affineEquation (algebraMap K T) yK k D vv i t
  have m : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => map (deformationMap inc) (genericRow (G i))) := by
    rw [yi, ci, funext gi]
    exact M
  have geom : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => genericRow (map inc (G i))) := by
    rw [← funext (fun i => genericRow_map inc (G i))]
    exact m
  have hcard : Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
      max (displacementDegree h d (d+1)) 1 := by
    change Nat.card E₂ ≤ _
    rw [Nat.card_eq_fintype_card] at hcard₁
    exact hcard₂.trans (Nat.mul_le_mul_right _ hcard₁)
  exact ⟨E,hE₂,hcard,advice,advice.equations_degree yE cE e d B
    (fun i => (Finset.sup_mono (support_map_subset _ _)).trans (hY i)),
    ⟨geom⟩, advice_field_branch inc yE cE _ m⟩

/-- The finite field, bounded equations, generically nonsingular branch and arithmetic
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branch_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  obtain ⟨E, hE, hcard, advice, hdeg, _, branch⟩ :=
    branches_of_imageClosure Y c e d B hh hY he hB hc
  exact ⟨E, hE, hcard, advice, hdeg, branch⟩

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchTableConstruction
section
/-!
# Proposition 9.2 for the degree-component universal circuit table

The coefficient vector includes every monomial of the prescribed total degree in the
paired variables. This theorem takes the image-closure inclusion obtained after the
common characteristic specialization and returns the finite arithmetic branch used by
the residue construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial ParseTable BranchSpecialization

set_option maxHeartbeats 2000000 in
/-- The actual paired table yields one branch over a finite extension of the already
chosen constant field. It realizes every prescribed coefficient in a single discrete
valuation ring, and every affine equation uses the weighted parse-table advice. -/
theorem numbered_branch_of_tableClosure (E₀ : Type v) (K : Type u) [Field E₀] [Fintype E₀]
    [Field K] [IsAlgClosed K] [Algebra E₀ K] (k s : ℕ) (p : MvPolynomial (Fin (2*(k+1))) ℤ)
    (hc : Int.castRingHom K ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable K (2*(k+1)) k s))) :
    let n := k+1
    let m := parameterCount (2*n) k s
    let _ := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
    ∃ E : IntermediateField E₀ K, Finite E ∧
      Nat.card E ≤ Fintype.card E₀ *
        max (sliceGridBound m (2*k+1) ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) 1 *
        max (displacementDegree m (2*k+1) (2*k+2)) 1 ∧
      ∃ advice : CurveAdvice E m,
        let Y := numberedTable E (2*n) k s
        let c := Int.castRingHom E ∘ coeffVector n p
        let G := advice.equations Y c (pairedDegreeExponent n) ((n+1)^(2*n))
        (∀ i, (G i).totalDegree ≤ 2*k+3) ∧
          ∃ branch : GeometricBranch Y c (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  intro n m inst
  let c := Int.castRingHom E₀ ∘ coeffVector n p
  have hcast {E : Type u} [Field E] (i : E₀ →+* E) : i ∘ c = Int.castRingHom E ∘ coeffVector n p := by
    have hc' : i.comp (Int.castRingHom E₀) = Int.castRingHom E := Subsingleton.elim _ _
    funext j
    exact RingHom.congr_fun hc' _
  have hclosure : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin m → K => fun i => eval x
        (map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))) := by
    change _ ∈ imageClosure (polynomialImage (fun i => map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))
    rw [hcast (algebraMap E₀ K), funext (numberedTable_map (algebraMap E₀ K) (2*n) k s)]
    exact hc
  obtain ⟨E,hE,hsize,a,hd,hg⟩ := branch_of_imageClosure (numberedTable E₀ (2*n) k s)
    c (pairedDegreeExponent n) (2*k+1) ((n+1)^(2*n)) (parameterCount_pos (by dsimp [n]; omega) k s)
    (numberedTable_degree E₀ (2*n) k s) (pairedDegreeExponent_injective n) (pairedDegreeExponent_lt n) hclosure
  have eqY := funext (numberedTable_map (algebraMap E₀ E) (2*n) k s)
  have eqc := hcast (algebraMap E₀ E)
  refine ⟨E,hE,?_,a,?_,?_⟩
  · rw [Nat.card_eq_fintype_card (α := DegreeMonomial (Fin (2*n)) n)]
    exact hsize
  · rw [← eqY, ← eqc]
    exact hd
  · rw [← eqY, ← eqc]
    exact hg

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueNumberedQuery
section
/-!
# The signed row on the numbered coefficient table

The geometric branch is constructed for a table on `2n` variables, with
every grammar label numbered. Reindexing the paired signed polynomial and
the requested monomials gives the signed live contraction over precisely
that table. The row degree is bounded before evaluation at any branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The full degree monomial obtained by numbering the paired input variables. -/
noncomputable def numberedMonomial {n : ℕ} (e : Fin n × Bool ≃ Fin (2*n))
    (d : DegreeMonomial (Fin n × Bool) n) : DegreeMonomial (Fin (2*n)) n :=
  ⟨d.val.mapDomain e, (Finsupp.degree_mapDomain _ _).trans d.property⟩

/-- Numbering both the queried degree monomial and the signed polynomial preserves
the coefficient value at every physical query. -/
theorem numbered_live_eq_eval {n : ℕ} {K : Type*} [CommRing K] (e : Fin n × Bool ≃ Fin (2*n))
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (rename e (Pstar n))))
        (queryPolynomial K (fun l r => numberedMonomial e (pairedQuery layout pins l r))) := by
  rw [live_eq_eval, eval_queryPolynomial, eval_queryPolynomial, map_rename]
  congr 1
  funext l
  apply Finset.prod_congr rfl
  intro r _
  exact (coeff_rename_mapDomain e e.injective _ _).symm

/-- The polynomial in the numbered parameters used by a substituted row. -/
noncomputable def numberedSubstituted (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E :=
  ∑ links, ∏ proc, numberedTable E _ k s (numberedMonomial e (pairedQuery layout pins links proc))

/-- The degree budget of the substituted row comes from one bounded-degree table
coordinate per live processor, independently of the number of shared wire assignments. -/
theorem numberedSubstituted_degree (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : (numberedSubstituted E k s e layout pins).totalDegree ≤
      Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun proc _ => numberedTable_degree E _ k s (numberedMonomial e (pairedQuery layout pins links proc)))

variable {β ι E κ : Type*} [Field E] [Field κ] [Fintype β] [Fintype ι]

/-- The exact pin row evaluated on the numbered system whose closure is used in §9. -/
theorem numbered_signed_pinRow (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (φ : E →+* LaurentSeries κ) (v : Fin (parameterCount (2*(k+1)) k s) → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (Ω : Index β (Fin (parameterCount (2*(k+1)) k s)) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order)
    (hc : ∀ a, (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a))
    (i : Index β (Fin (parameterCount (2*(k+1)) k s)) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (numberedSubstituted E k s e layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  let Q := queryPolynomial (ZMod p) (fun l r => numberedMonomial e (pairedQuery layout pins l r))
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v (numberedTable E _ k s) c hy hc Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) (numberedTable E _ k s) Q =
      numberedSubstituted E k s e layout pins := substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from
    (numbered_live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _
    ((numberedSubstituted_degree E k s e layout pins).trans hL) _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueParseReindex
section
/-!
# Numbering the variables and states of the residue coefficient table

The integral table in the branch argument has numbered input variables. The diagonal
queries use paired variables. Relabeling all terminal and binary productions transports
the entire table, including every nonsquarefree degree-component query.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar

variable {V W H J : Type*}

/-- Relabel the variables of a degree-component monomial without changing its degree. -/
noncomputable def degreeEquiv (e : V ≃ W) (d : ℕ) : DegreeMonomial V d ≃ DegreeMonomial W d :=
  (Finsupp.equivCongrLeft e).subtypeEquiv fun a => by
    change a.degree = d ↔ (Finsupp.equivCongrLeft e a).degree = d
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- The underlying exponent vector is transported by the same variable map. -/
theorem degreeEquiv_val (e : V ≃ W) {d : ℕ} (μ : DegreeMonomial V d) :
    (degreeEquiv e d μ).val = μ.val.mapDomain e := Finsupp.equivMapDomain_eq_mapDomain e μ.val

/-- Renaming a formal polynomial transports every full degree-component coefficient. -/
theorem coefficient_reindex {K : Type*} [CommSemiring K] (e : V ≃ W) {d : ℕ}
    (P : MvPolynomial V K) (μ : DegreeMonomial V d) :
    (rename e P).coeff (degreeEquiv e d μ).val = P.coeff μ.val := by
  rw [degreeEquiv_val, coeff_rename_mapDomain e e.injective]

/-- Relabel a terminal's variable and state, and the three states of a binary production.
The degree layer and ordered split index are fixed. -/
def labelEquiv (e : V ≃ W) (h : H ≃ J) (n : ℕ) :
    GrammarLabel V H n ≃ GrammarLabel W J n :=
  (h.prodCongr e).sumCongr (Equiv.sigmaCongrRight fun d =>
    h.prodCongr ((Equiv.refl (Fin d.val)).prodCongr (h.prodCongr h)))

variable [Fintype V] [Fintype W] [Fintype H] [Fintype J]

/-- The layer polynomial of the universal grammar is equivariant in the variables and states.
Its coefficient ring is renamed by the induced equivalence of grammar labels. -/
theorem eval_reindex (e : V ≃ W) (h : H ≃ J) {n : ℕ} (d : Fin n) (i : H) :
    (universalGrammar W J n).eval d (h i) = rename e
      (map (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).eval d i)) := by
  have ht (i : H) (v : V) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).terminal i v) =
      (universalGrammar W J n).terminal (h i) (e v) := rename_X _ _
  have hb (d : Fin n) (i : H) (b : Fin d.val) (j k : H) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).binary d i b j k) =
      (universalGrammar W J n).binary d (h i) b (h j) (h k) := rename_X _ _
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing i with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [(universalGrammar W J n).eval_terminal hd, (universalGrammar V H n).eval_terminal hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, rename_C, rename_X, ht]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    · rw [(universalGrammar W J n).eval_binary hd, (universalGrammar V H n).eval_binary hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, rename_C, hb]
      symm
      apply Finset.sum_congr rfl
      intro b _
      apply Fintype.sum_equiv h
      intro j
      apply Fintype.sum_equiv h
      intro k
      rw [← ih (leftDegree d b) (leftDegree_lt d b) j, ← ih (rightDegree d b) (rightDegree_lt d b) k]

/-- The state cast preserves the numerical index of every shared-circuit grammar state. -/
def stateEquiv (e : V ≃ W) (s : ℕ) : State V s ≃ State W s :=
  finCongr (by rw [Fintype.card_congr e])

/-- The state read by the universal coefficient table is preserved. -/
theorem stateEquiv_zero (e : V ≃ W) (s : ℕ) : stateEquiv e s 0 = 0 := rfl

/-- Transport the full degree-component table between any two enumerations of the input
variables, preserving each coefficient as a formal integer polynomial in the production labels. -/
theorem table_reindex (e : V ≃ W) (k s : ℕ) (μ : DegreeMonomial V (k + 1)) :
    table W k s (degreeEquiv e (k + 1) μ) =
      rename (labelEquiv e (stateEquiv e s) (k + 1)) (table V k s μ) := by
  unfold table coordinate
  rw [← stateEquiv_zero e s, eval_reindex e (stateEquiv e s), coefficient_reindex, coeff_map]
  rfl

/-- Row-major numbering of the two variables at each input position. -/
def pairedNumbering (n : ℕ) : (Fin n × Bool) ≃ Fin (2 * n) :=
  ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm).trans (finProdFinEquiv.trans
    (finCongr (Nat.mul_comm n 2)))

/-- Carry production labels to the precise numbered chart coordinates used in §9. -/
noncomputable def numberedLabelEquiv {v : ℕ} (e : V ≃ Fin v) (k s : ℕ) :
    GrammarLabel V (State V s) (k + 1) ≃ Fin (Branch.parameterCount v k s) :=
  (labelEquiv e (stateEquiv e s) (k + 1)).trans (Fintype.equivFin _)

/-- The branch's numbered coefficient map is the label renaming of the unnumbered
integral parse table, after extension of its coefficients to the selected field. -/
theorem numberedTable_reindex (K : Type*) [Field K] {v : ℕ} (e : V ≃ Fin v)
    (k s : ℕ) (μ : DegreeMonomial V (k+1)) :
    Branch.numberedTable K v k s (degreeEquiv e (k+1) μ) =
      rename (numberedLabelEquiv e k s) (map (Int.castRingHom K) (table V k s μ)) := by
  rw [Branch.numberedTable, table_reindex e, map_rename, rename_rename]
  rfl

end ParseTable

end BorderVNP
end Computability
end OAI
end
