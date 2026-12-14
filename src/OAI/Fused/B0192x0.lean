-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0171x8
import OAI.Fused.B0155x0
import OAI.Fused.B0131x3
import OAI.Computability.BorderVNP.ModelBaseChange
import OAI.Fused.B0179
import OAI.Computability.BorderVNP.ResiduePinsQuantitative
import OAI.Fused.B0106x0
import OAI.Computability.BorderVNP.BranchCurveEvaluation

-- SOURCE OAI.Computability.BorderVNP.ResidueNumberedClosure
section
/-!
# Variable numbering before the border construction

Bijective renaming reorders the coefficient space, including all nonsquarefree
monomials, and reuses precisely the original shared arithmetic gates. It
therefore commutes with degree-component closure at the same gate budget.
This gives the §9.2 input directly from the border hypothesis for the signed
polynomial in paired variables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {V W K : Type*} [Field K]

private noncomputable def pullIndex (e : V ≃ W) (d : ℕ) (i : DegreeMonomial W d) : DegreeMonomial V d :=
  ⟨i.val.mapDomain e.symm, (Finsupp.degree_mapDomain _ _).trans i.property⟩

private theorem pull_coeff (e : V ≃ W) (d : ℕ) (P : MvPolynomial V K) (i : DegreeMonomial W d) :
    coeffVector d (rename e P) i = coeffVector d P (pullIndex e d i) := by
  have he : (i.val.mapDomain e.symm).mapDomain e = i.val := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  change (rename e P).coeff i.val = P.coeff (i.val.mapDomain e.symm)
  simpa only [he] using coeff_rename_mapDomain e e.injective P (i.val.mapDomain e.symm)

/-- Reordering variables transports the affine image closure at the same gate count. -/
theorem geometricApprox_rename_equiv (e : V ≃ W) {d s : ℕ} {P : MvPolynomial V K}
    (h : geometricApprox d s P) : geometricApprox d s (rename e P) := by
  let f (i : DegreeMonomial W d) : MvPolynomial (DegreeMonomial V d) K := X (pullIndex e d i)
  have hc := imageClosure_polynomial h f
  unfold geometricApprox
  rw [show coeffVector d (rename e P) = (fun i => eval (coeffVector d P) (f i)) from
    funext fun i => (pull_coeff e d P i).trans (eval_X _).symm]
  refine imageClosure_mono ?_ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  let proj : VPVNP.Projection K V W := fun i => .inl (e i)
  have hp : proj.hom = (rename (R := K) e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [VPVNP.Projection.hom]
    · intro i
      simp [VPVNP.Projection.hom, proj]
  exact ⟨m, hm, c.subst proj id, by
    rw [VPVNP.Circuit.project_polynomial, hp]
    exact funext fun i => (pull_coeff e d c.polynomial i).trans (eval_X _).symm⟩

/-- Bijective numbering gives equivalent degree-component border approximations. -/
theorem borderApprox_rename_equiv_iff (e : V ≃ W) (d s : ℕ) (P : MvPolynomial V K) :
    BorderApprox d s (rename e P) ↔ BorderApprox d s P := by
  unfold BorderApprox
  rw [map_rename]
  constructor
  · intro h
    have h' := geometricApprox_rename_equiv e.symm h
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply] using h'
  · exact geometricApprox_rename_equiv e

/-- The full numbered-table closure needed to specialize the signed family. -/
theorem numbered_signed_tableClosure {F : Type*} [Field F] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (h : BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1)))) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) (rename e (Pstar (k+1))) ∈
      imageClosure (BranchSpecialization.polynomialImage
        (Branch.numberedTable (AlgebraicClosure F) (2*(k+1)) k s)) := by
  apply Branch.numbered_table_closure_of_borderApprox
  rw [map_rename, borderApprox_rename_equiv_iff]
  exact h

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReduction
section
/-! # One finite characteristic for all inputs to the border diagonal

The fixed tables are chosen before the length. The prime, their joint reduction
and the closure of the full signed coefficient vector are then chosen together.
In characteristic zero the prime may depend on the length. In positive
characteristic the field of fixed constants can be chosen once for all lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing BranchSpecialization

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- The common tuple of shortening and auxiliary table entries preserves every
integral relation. In particular it can specialize each cube identity at fixed widths. -/
def PreservesTables (G : PaidIdentity K D m) (aux : ι → K)
    {E : Type*} [Field E] (y : G.Entry ⊕ ι → E) : Prop :=
  ∀ f : MvPolynomial (G.Entry ⊕ ι) ℤ,
    eval₂Hom (Int.castRingHom K) (Sum.elim G.entry aux) f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0

/-- All degree coefficients of the signed family lie in the same numbered image closure.
The degree here is the positive length `k+1`. -/
def NumberedClosure (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) : Prop :=
  Int.castRingHom (AlgebraicClosure E) ∘ coeffVector (k+1) (rename ord (Pstar (k+1))) ∈
    imageClosure (polynomialImage (Branch.numberedTable (AlgebraicClosure E) (2*(k+1)) k s))

/-- At a fixed positive characteristic the finite reduction and its table values
are chosen before the length, the circuit, and its ground field. -/
theorem fixed_prime_tables (p : ℕ) [Fact p.Prime] [CharP K p] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
      PreservesTables G aux y ∧
      ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F p],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) → NumberedClosure E k s ord := by
  obtain ⟨E, fE, cE, finiteE, y, _, preserve⟩ := G.finiteFieldWith aux p
  refine ⟨E, fE, cE, finiteE, y, preserve, ?_⟩
  intro k s ord F _ _ hp
  apply numbered_signed_tableClosure
  apply borderSize_le_iff.mp
  rw [borderSize_intCast_eq (K := E) (F := F) p]
  exact borderSize_le_iff.mpr hp

/-- In characteristic zero one prime works for the fixed layouts and every
coordinate in the coefficient vector, with bounded residue degree and polynomial
prime bit length. The exclusion size and residue-degree bound precede the length. -/
theorem varying_prime_tables [CharZero K] (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ e B : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharZero F],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e ∧
          ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
            Nat.card E ≤ p^B ∧ PreservesTables G aux y ∧ NumberedClosure E k s ord := by
  obtain ⟨z,B,hz,reduce⟩ := G.goodReductionWith aux
  let e := Nat.clog 2 z.natAbs
  refine ⟨e,B,?_⟩
  intro k s ord F _ _ hp
  have numbered : BorderApprox (k+1) s (map (Int.castRingHom F) (rename ord (Pstar (k+1)))) := by
    rw [map_rename, borderApprox_rename_equiv_iff]
    exact hp
  obtain ⟨p,prime,bitBound,avoid,closure⟩ := ParseTable.exists_prime_preserving_tableClosure
    (rename ord (Pstar (k+1))) k s e z hz (Nat.le_pow_clog (by decide) _) numbered
  obtain ⟨E,fE,cE,finiteE,y,cardE,_,preserve⟩ := reduce p prime avoid
  refine ⟨p,prime,bitBound,E,fE,cE,finiteE,y,cardE,preserve,?_⟩
  unfold NumberedClosure
  rw [Branch.numberedTable_image]
  exact closure (AlgebraicClosure E)

/-- The reduced shortening has the original number of terms, the very same
placed networks, and the same strict saving. -/
noncomputable def reducedIdentity (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) : PaidIdentity E D m :=
  G.specializeWith aux y h

omit [Fintype ι] in
/-- Integral relations in just the auxiliary table block survive in the common reduction. -/
theorem preserves_aux (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) (f : MvPolynomial ι ℤ)
    (hf : eval₂Hom (Int.castRingHom K) aux f = 0) :
    eval₂Hom (Int.castRingHom E) (y ∘ Sum.inr) f = 0 := by
  have hr := h (rename (Sum.inr : ι → G.Entry ⊕ ι) f)
  simpa [eval₂Hom_rename, Function.comp_def, hf] using hr

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonField
section
/-! # Polynomial bit bounds for a common reduction of the whole signed diagonal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type}

/-- The common prime, finite field and scalar entries chosen before any live
or substituted pin in the diagonal program. -/
structure CommonField (G : PaidIdentity K D m) (aux : ι → K) (q k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) where
  /-- Characteristic of the finite computation. -/
  p : ℕ
  prime : p.Prime
  fixed : q = 0 ∨ p = q
  /-- Finite field containing the common scalar entries. -/
  E₀ : Type
  [field : Field E₀]
  [char_p : CharP E₀ p]
  [finite : Finite E₀]
  /-- Reduction of each fixed shortening and auxiliary table position. -/
  entry : G.Entry ⊕ ι → E₀
  preserves : PreservesTables G aux entry
  closure : NumberedClosure E₀ k s ord

attribute [instance] CommonField.field CommonField.char_p CommonField.finite

/-- One polynomial bounds the prime bit length, and one fixed exponent bounds
the residue field degree, for every length and every small circuit. The fields
in the border hypothesis may vary with the length. -/
theorem commonField_of_borderApprox [Fintype ι] (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ B A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ R : CommonField G aux q k s ord, Nat.card R.E₀ ≤ R.p ^ B ∧
          Nat.clog 2 R.p ≤ A * (2*(k+1)+s+1)^C := by
  rcases CharP.char_is_prime_or_zero K q with hq | rfl
  · let : Fact q.Prime := ⟨hq⟩
    obtain ⟨E, fE, cE, finiteE, y, hy, all⟩ := fixed_prime_tables.{u,v} q G aux
    refine ⟨Nat.card E, Nat.clog 2 q, 0, ?_⟩
    intro k s ord F _ _ hp
    let R : CommonField G aux q k s ord :=
      ⟨q,hq,Or.inr rfl,E,y,hy,all k s ord F hp⟩
    refine ⟨R, ?_, by simp [R]⟩
    exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq.two_le _))
  · let := CharP.charP_to_charZero K
    obtain ⟨e,B,all⟩ := varying_prime_tables.{u,v} G aux
    obtain ⟨A,C,bound⟩ := ParseTable.exists_uniform_tablePrimeExponent_bound
    refine ⟨B,A*(e+1)^C,C,?_⟩
    intro k s ord F _ _
    let := CharP.charP_to_charZero F
    intro hp
    obtain ⟨p,prime,hpSize,E,fE,cE,finiteE,y,hcard,hy,hclosure⟩ := all k s ord F hp
    let R : CommonField G aux 0 k s ord :=
      ⟨p,prime,Or.inl rfl,E,y,hy,hclosure⟩
    refine ⟨R,hcard,?_⟩
    let M := 2*(k+1)+s+e
    have hexp := bound (Fin (2*(k+1))) k s e M (by simp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [M]; omega) (by dsimp [M]; omega)
    change Nat.clog 2 p ≤ _
    calc
      Nat.clog 2 p ≤ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e :=
        Nat.clog_le_of_le_pow hpSize
      _ ≤ A * (M+1)^C := hexp
      _ ≤ A * ((e+1)*(2*(k+1)+s+1))^C := by
        gcongr
        dsimp [M]
        nlinarith
      _ = _ := by rw [mul_pow]; ring

/-- The actual shortening over the chosen field. Its local tables read the first
block of the jointly chosen tuple, so later scalar extensions use those same values. -/
noncomputable def CommonField.shortening {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} (R : CommonField G aux q k s ord) :
    PaidIdentity R.E₀ D m := reducedIdentity G aux R.entry R.preserves

/-- Specialization leaves each concrete placed network available for the fixed compiler. -/
theorem CommonField.shortening_network {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} (R : CommonField G aux q k s ord)
    (a : Fin G.count) : R.shortening.net a = G.net a := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonBranch
section
/-! # The arithmetic branch of the signed family in the common coefficient field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing Branch
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}

/-- The entire signed target vector, using the variable numbering of the actual branch. -/
noncomputable abbrev signedTarget (E : Type*) [Field E] (k : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :=
  Int.castRingHom E ∘ coeffVector (k+1) (rename ord (Pstar (k+1)))

/-- The advised chart equations on the full signed universal table. -/
noncomputable def signedEquations (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (advice : CurveAdvice E (pairedTableParameters (k+1) s)) :=
  let n := k+1
  letI := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
  advice.equations (numberedTable E (2*n) k s) (signedTarget E k ord)
    (pairedDegreeExponent n) ((n+1)^(2*n))

/-- The finite extension, scalar advice and actual nonsingular geometric branch
used for every query at this length. -/
structure AdvisedBranch (R : CommonField G aux q k s ord) where
  /-- Finite extension in which all the advised rows are defined. -/
  E : IntermediateField R.E₀ (AlgebraicClosure R.E₀)
  [finite : Finite E]
  /-- Chosen chart, slicing scalars, coordinate pins and displacement. -/
  advice : CurveAdvice E (pairedTableParameters (k+1) s)
  degree : ∀ i, (signedEquations E k s ord advice i).totalDegree ≤ 2*k+3
  /-- The nonsingular function-field branch through the prescribed coefficients. -/
  branch : GeometricBranch (numberedTable E (2*(k+1)) k s) (signedTarget E k ord)
    (fun i => genericRow (signedEquations E k s ord advice i))
  [finiteResidue : Finite (IsLocalRing.ResidueField branch.place)]

attribute [instance] AdvisedBranch.finite AdvisedBranch.finiteResidue

private theorem log_product_bound {a b c n : ℕ} (h : n ≤ a * max b 1 * max c 1) :
    Nat.clog 2 n ≤ Nat.clog 2 a + Nat.clog 2 b + Nat.clog 2 c := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ?_) ?_)
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow

/-- The table closure from the common specialization supplies one finite branch.
Its field bit length costs only the initial constants and the two bounded
geometric choices. -/
theorem CommonField.exists_advisedBranch (R : CommonField G aux q k s ord) :
    ∃ chart : AdvisedBranch R, Nat.clog 2 (Nat.card chart.E) ≤
      Nat.clog 2 (Nat.card R.E₀) + pairedChoiceBitBudget (k+1) s := by
  let := Fintype.ofFinite R.E₀
  have hc := numbered_branch_of_tableClosure R.E₀ (AlgebraicClosure R.E₀)
    k s (rename ord (Pstar (k+1))) R.closure
  obtain ⟨E,hE,hcard,a,deg,b,hb⟩ := hc
  let chart : AdvisedBranch R := ⟨E,a,deg,b⟩
  refine ⟨chart,?_⟩
  have ht := log_product_bound hcard
  change Nat.clog 2 (Nat.card E) ≤ _
  rw [Nat.card_eq_fintype_card (α := R.E₀)]
  dsimp only [pairedChoiceBitBudget]
  rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*k+1+1 = 2*k+2 by omega, ← Nat.add_assoc]
  exact ht

/-- The same chosen entries, cast into the finite chart field, satisfy every
joint relation from the original shortening and cube. -/
theorem AdvisedBranch.preserves_tables {R : CommonField G aux q k s ord}
    (chart : AdvisedBranch R) :
    PreservesTables G aux (algebraMap R.E₀ chart.E ∘ R.entry) := by
  intro f hf
  have h := congrArg (algebraMap R.E₀ chart.E) (R.preserves f hf)
  rw [map_zero] at h
  have hc : (algebraMap R.E₀ chart.E).comp (Int.castRingHom R.E₀) =
      Int.castRingHom chart.E := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hc, Function.comp_def] using h

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonAdvice
section
/-! # Joint finite table, chart and advice bounds before the live pin choice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial Branch VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Scalar storage for the fixed tables and the advised chart rows, including
the output offset of each weighted row. One extra bit per field word allows a
positive word width. The chart index and its pinned-coordinate mask are counted
in the final summand. -/
noncomputable def chartBitBudget (u h fieldBits primeBits : ℕ) : ℕ :=
  primeBits + (u + h*(h+3)+1)*(fieldBits+1) + 2*(h+1)

private theorem field_clog_of_card {p B f : ℕ} (hf : f ≤ p^B) :
    Nat.clog 2 f ≤ Nat.clog 2 p * B := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact hf.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) B)

/-- For all lengths and every field of a fixed characteristic, a small border
circuit yields one common finite scalar field, one nonsingular arithmetic
branch and a polynomial bound for the scalar data, before any pin is selected. -/
theorem joint_advice_of_borderApprox (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
            (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) ≤ A*(2*(k+1)+s+2)^C := by
  obtain ⟨B,A,C,select⟩ := commonField_of_borderApprox.{u,v} q G aux
  obtain ⟨a,c,choice⟩ := uniform_paired_choice_bits
  let u := Fintype.card (G.Entry ⊕ ι)
  let prime (M : ℕ) := A*M^C
  let field (M : ℕ) := prime M * B + a*(M+1)^c
  let h (M : ℕ) := M*M + M^2*M^3
  let bound (M : ℕ) := chartBitBudget u (h M) (field M) (prime M)
  have hi := PolynomiallyBounded.id
  have hp : PolynomiallyBounded prime := (PolynomiallyBounded.const A).mul (hi.pow C)
  have hf : PolynomiallyBounded field :=
    (hp.mul (PolynomiallyBounded.const B)).add ((PolynomiallyBounded.const a).mul ((hi.add (PolynomiallyBounded.const 1)).pow c))
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have hb : PolynomiallyBounded bound :=
    (hp.add ((((PolynomiallyBounded.const u).add (hh.mul (hh.add (PolynomiallyBounded.const 3)))).add (PolynomiallyBounded.const 1)).mul
      (hf.add (PolynomiallyBounded.const 1)))).add ((PolynomiallyBounded.const 2).mul (hh.add (PolynomiallyBounded.const 1)))
  obtain ⟨a',c',upper⟩ := hb.exists_global_bound
  refine ⟨a',c',?_⟩
  intro k s ord F _ _ hp'
  obtain ⟨R,hbase,hprime⟩ := select k s ord F hp'
  obtain ⟨chart,he⟩ := R.exists_advisedBranch
  let M := 2*(k+1)+s+1
  have h₁ : pairedTableParameters (k+1) s ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    have hn : k+1 ≤ M := by dsimp [M]; omega
    have h2 : 2*(k+1) ≤ M := by dsimp [M]; omega
    change M*(2*(k+1)) + (k+1)^2*M^3 ≤ M*M + M^2*M^3
    gcongr
  have h₂ : Nat.clog 2 (Nat.card chart.E) ≤ field M := by
    refine he.trans (Nat.add_le_add ?_ (choice M (k+1) s (by dsimp [M]; omega) (by dsimp [M]; omega)))
    exact (field_clog_of_card hbase).trans (Nat.mul_le_mul_right _ hprime)
  refine ⟨R,chart,?_⟩
  calc
    _ ≤ bound M := by
      dsimp only [bound, chartBitBudget, u]
      gcongr
    _ ≤ _ := upper M

variable {a b h copies width : ℕ}

/-- The common finite chart field also realizes the fixed cube table identity,
at the exact same scalar addresses used in the diagonal tally. -/
theorem AdvisedBranch.cube_tables {G : PaidIdentity K D m}
    {x : Cube.TableEntry a b h copies width → K} (hx : Cube.ValidTables x)
    {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G x q k s ord}
    (chart : AdvisedBranch R) :
    Cube.ValidTables (fun j => algebraMap R.E₀ chart.E (R.entry (Sum.inr j))) :=
  hx.specializeWith G (algebraMap R.E₀ chart.E ∘ R.entry) chart.preserves_tables

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueNumberedExpansion
section
/-!
# Relabeling the assigned terms of a substituted row

The production labels read by the physical network and the numbers read by the
residue evaluator index the same coefficient parameters. Numbering a complete
expansion preserves its weights and sends each exponent vector to the
correspondingly numbered exponent vector, including repeated occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Branch ParseTable
open scoped BigOperators Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]
variable {E : Type*} [Field E]

/-- The numbered contraction used at the geometric branch is precisely the relabeling
of the signed diagonal's substituted polynomial. -/
theorem numberedSubstituted_eq_rename (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    numberedSubstituted E k s e layout pins = rename (numberedLabelEquiv e k s)
      (substituted E k s layout pins) := by
  have hm (μ : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :
      numberedMonomial e μ = degreeEquiv e (k+1) μ :=
    Subtype.ext (degreeEquiv_val e μ).symm
  simp only [numberedSubstituted, substituted, map_sum, map_prod, hm, numberedTable_reindex]

/-- Any assignment expansion of the physical row yields the same assignment
expansion on the numbered variables after mapping every multiplicity vector. -/
theorem numberedSubstituted_expand {Path : Type*} [Fintype Path] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (μ : Path → PairedParameters k s →₀ ℕ) (a : Path → E)
    (hex : substituted E k s layout pins = ∑ i, monomial (μ i) (a i)) :
    numberedSubstituted E k s e layout pins =
      ∑ i, monomial ((μ i).mapDomain (numberedLabelEquiv e k s)) (a i) := by
  rw [numberedSubstituted_eq_rename, hex, map_sum]
  simp only [rename_monomial]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueSignedBranch
section
/-!
# The boundary row for the signed family at a nonsingular arithmetic place

The power and nonzero pin are chosen at the branch before the physical
layouts, literals, and input pins. A place above the prescribed full table
coefficients supplies the Laurent specialization of every row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResidueBox ResiduePins Residue.JetRing Branch Module MvPolynomial IsLocalRing
open scoped Classical BigOperators

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Prime-field scalar action used to read the finite residue field. -/
noncomputable local instance residueScalars : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

/-- Quantitative residue action on the signed physical contraction, using the actual
finite-field chart equations and the original regularity/nonunit conditions at the place. -/
theorem signed_branch_rows (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    ∃ u > 0, p^u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧
      ∃ Ω : Index β (Fin h) H → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : Index β (Fin h) H),
        ∑ j, pinEntry (entryWeight p B H (p^u) (pow_pos (Fact.out : p.Prime).pos u) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  intro h S H
  let ρ := branchLaurentExpansion p π hπ K
  let φ := ρ.comp (algebraMap E K)
  let v := ρ ∘ x
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  have hout (a) : 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order ∧
      (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 = algebraMap (ZMod p) (ResidueField V) (c a) := by
    have ha := completed_prime_output V p π hπ (c a) (hy a) (hc a)
    have hm := map_eval₂Hom (algebraMap E K) x ρ (numberedTable E _ k s a)
    change 0 ≤ (ρ (eval₂Hom (algebraMap E K) x _)).order ∧
      (ρ (eval₂Hom (algebraMap E K) x _)).coeff 0 = _ at ha
    rw [hm] at ha
    exact ha
  obtain ⟨_, u, hu, _, hbound, hfix, hΩ, ha⟩ := quantitative_residue_pins V p π hπ t ht h0 x hgen g hg hJ B L
  refine ⟨u, hu, hbound, hfix, _, hΩ, ?_⟩
  intro layout pins i
  exact numbered_signed_pinRow p k s e φ v B H L (p^u) (pow_pos (Fact.out : p.Prime).pos u)
    g _ ha layout pins hL (fun a => (hout a).1) (fun a => (hout a).2) i

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedTallies
section
/-! # Number the actual subtotal words in the same order as the arithmetic branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial ParseTable
open scoped BigOperators Classical

variable {Team Team' Param Param' Gadget E : Type*} [Fintype Team] [Fintype Team']
    [Fintype Param] [Fintype Param'] [Fintype Gadget] [Field E] {b : ℕ}

namespace Tally

/-- Relabel both arrays without changing any occurrence. The team map is the
physical row-major enumeration and the parameter map is the chosen numbering
of the actual grammar labels. -/
def renumber (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) : Tally Team' Param' Gadget b where
  powers i p j := t.powers (teams.symm i) (params.symm p) j
  counts i g := t.counts (teams.symm i) g

omit [Fintype Gadget] in
/-- Numbering sends the formal exponent through the ordinary domain map. -/
theorem renumber_exponents (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) :
    (t.renumber teams params).exponents = t.exponents.mapDomain params := by
  simp only [exponents, Finsupp.mapDomain_finsetSum, batchExponent, Finsupp.mapDomain_single]
  apply Fintype.sum_equiv teams.symm
  intro i
  apply Fintype.sum_equiv params.symm
  intro p
  simp only [renumber, Equiv.apply_symm_apply]
  rfl

omit [Fintype Param] [Fintype Param'] in
/-- Scalar multiplicities use the identical table-position alphabet. -/
theorem renumber_coefficient (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) (values : Gadget → E) :
    (t.renumber teams params).coefficient values = t.coefficient values := by
  unfold coefficient
  apply Finset.prod_congr rfl
  intro g _
  exact congrArg (fun a : ℕ => values g ^ a) (teams.symm.sum_comp (fun i => t.counts i g))

end Tally

/-- The physical expansion, in the exact team and parameter coordinates
required by the numbered signed branch and the native subtotal reader. -/
theorem numbered_tally_expansion {Pin Wire Proc Path : Type*}
    [Fintype Wire] [Fintype Proc] [Fintype Path] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (teams : Team ≃ Team') (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) (values : Gadget → E)
    (t : Path → Tally Team (PairedParameters k s) Gadget b)
    (h : substituted E k s layout pins = ∑ j, monomial (t j).exponents ((t j).coefficient values)) :
    numberedSubstituted E k s ord layout pins =
      ∑ j, monomial ((t j).renumber teams (numberedLabelEquiv ord k s)).exponents
        (((t j).renumber teams (numberedLabelEquiv ord k s)).coefficient values) := by
  simp only [Tally.renumber_exponents, Tally.renumber_coefficient]
  exact numberedSubstituted_expand k s ord layout pins _ _ h

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueBranchDiagonal
section
/-!
# Contradiction at the completed arithmetic branch

The fixed Frobenius power and distinguished nonzero pin are selected before
the choice of any processor program or input layout. At least one live column
then differs from the assignment evaluator with its extra unit branch. This
is the algebraic contradiction at the end of §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins ResidueBox Residue.JetRing Branch Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Every layout and term expansion, chosen after the distinguished pin, is
incompatible with the proposed column identity (11.3) for all live pins. -/
theorem branch_excludes_unit_evaluator (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    signed_branch_rows (Pin := Pin) (Wire := Wire) V p π hπ t ht h0 k s e x hgen g hg hJ B L hL hy hc
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueGeometricBranch
section
/-!
# Applying the residue diagonal to the geometric branch of Proposition 9.2

The affine time coordinate and Jacobian are recovered from the generic
equations over `E(t)`. The discrete place provides its own uniformizer
and preserves the original prime-field boundary values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResidueBox ResiduePins Residue.JetRing Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a nonzero pin acting on every signed row. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_rows (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ Ω : I → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : I),
        ∑ j, pinEntry (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  let F := DeformationField E
  let K := branch.L
  let V := branch.place
  let ψ := (algebraMap F K).comp (algebraMap (Polynomial E) F)
  let : Algebra (Polynomial E) K := ψ.toAlgebra
  let : IsScalarTower (Polynomial E) F K := .of_algebraMap_eq fun _ => rfl
  have he : ψ.comp Polynomial.C = algebraMap E K := by
    apply RingHom.ext
    intro a
    change algebraMap F K (algebraMap (Polynomial E) F (algebraMap E (Polynomial E) a)) = _
    rw [← IsScalarTower.algebraMap_apply E (Polynomial E) F, ← IsScalarTower.algebraMap_apply E F K]
  let : IsScalarTower E (Polynomial E) K := .of_algebraMap_eq fun a => (RingHom.congr_fun he a).symm
  let : CharP K p := charP_of_injective_ringHom (algebraMap E K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let : IsDiscreteValuationRing V := branch.discrete
  let coeff : E →+* V := (algebraMap E K).codRestrict V.toSubring
    (finite_constants_regular (algebraMap E K) V)
  let : CharP V p := charP_of_injective_ringHom coeff.injective p
  let : CharP (ResidueField V) p := charP_of_injective_ringHom ((residue V).comp coeff).injective p
  let : Finite (ResidueField V) := inferInstanceAs (Finite (ResidueField branch.place))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hψ : Function.Injective ψ := (algebraMap F K).injective.comp (IsFractionRing.injective _ _)
  let t : Kˣ := Units.mk0 (ψ Polynomial.X) ((map_ne_zero_iff ψ hψ).mpr Polynomial.X_ne_zero)
  obtain ⟨hg,hJ⟩ := branch_affine_equations branch
  change ∀ i, eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (g i) = 0 at hg
  change eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (boxJacobian g) ≠ 0 at hJ
  rw [he] at hg hJ
  rw [eval_boxJacobian] at hJ
  apply signed_branch_rows V p π hπ t rfl branch.parameter_zero k s e
    branch.x branch.generates g hg hJ B L hL
  · exact fun i => (branch.outputs i).1
  · intro i
    have hc := (branch.outputs i).2
    change eval₂ (algebraMap E K) branch.x (numberedTable E _ k s i) -
      algebraMap E K ((Int.castRingHom E) ((rename e (Pstar (k+1))).coeff i.val)) ∈ V.nonunits at hc
    have hh (z : ℤ) : algebraMap E K (Int.castRingHom E z) =
        algebraMap (ZMod p) K (Int.castRingHom (ZMod p) z) := RingHom.congr_fun
      (Subsingleton.elim ((algebraMap E K).comp (Int.castRingHom E))
        ((algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)))) z
    simpa only [coeffVector, coeff_map, hh] using hc

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a distinguished nonzero pin. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_excludes_unit_evaluator (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    geometric_branch_rows (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI
end
