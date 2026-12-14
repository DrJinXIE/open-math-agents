-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0059
import OAI.Fused.B0048
import OAI.Fused.B0052
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice

-- SOURCE OAI.LinearAlgebra.SpectralBooks.OldSiteEmbedding
section
/-! # Adjoining an unoccupied tensor site

The new leg has a single basis vector, so adjoining it preserves old
restrictions, products and nonvanishing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor

universe v u w
variable {I : Type u} {K : Type w}

namespace Raw

/-- Extend a tensor on the old sites by the one-dimensional new leg. -/
def embedOld (X : Raw.{v} I K) : Raw.{v} (Option I) K where
  Leg := fun j => j.elim PUnit X.Leg
  finiteLeg := fun j => by cases j <;> dsimp <;> infer_instance
  coeff := fun x => X.coeff fun i => x (some i)

/-- The enlarged coordinates are in bijection with the original ones. -/
def embedOldCoords (X : Raw.{v} I K) :
    (∀ j, X.embedOld.Leg j) ≃ (∀ i, X.Leg i) where
  toFun x i := x (some i)
  invFun x j := match j with
    | none => PUnit.unit
    | some i => x i
  left_inv x := by funext j; cases j <;> rfl
  right_inv x := rfl

@[simp] theorem embedOld_coeff_ne_zero_iff [Zero K] (X : Raw.{v} I K) :
    X.embedOld.coeff ≠ 0 ↔ X.coeff ≠ 0 := by
  constructor
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords x))
  · intro h he
    exact h (funext fun x => congrFun he (X.embedOldCoords.symm x))

variable [Fintype I] [CommSemiring K]

/-- Extend each old local map by the identity on the new scalar leg. -/
theorem embedOld_restricts {X Y : Raw.{v} I K} (h : X.Restricts Y) :
    X.embedOld.Restricts Y.embedOld := by
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hM⟩ := h
  let N : ∀ j, X.embedOld.Leg j → Y.embedOld.Leg j → K
    | none => fun _ _ => 1
    | some i => M i
  refine ⟨N, fun x => ?_⟩
  change X.coeff (fun i => x (some i)) = _
  refine (hM (X.embedOldCoords x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords.symm
  intro y
  rw [Fintype.prod_option]
  simp [embedOld, embedOldCoords, N]
  rfl

/-- A map on the scalar leg acts by a scalar which an old site can absorb. -/
@[simp] theorem embedOld_restricts_iff [Nonempty I] {X Y : Raw.{v} I K} :
    X.embedOld.Restricts Y.embedOld ↔ X.Restricts Y := by
  refine ⟨?_, embedOld_restricts⟩
  rintro ⟨M, hM⟩
  let : DecidableEq (Option I) := Classical.decEq _
  let c := M none PUnit.unit PUnit.unit
  let Z : Raw.{v} I K := {Y with coeff := c • Y.coeff}
  have hZ : Z.Restricts Y := scalar_mul_restricts c Y.coeff
  refine restrict_trans (Y := Z.coeff) ?_ hZ
  refine ⟨fun i => M (some i), fun x => ?_⟩
  refine (hM (X.embedOldCoords.symm x)).trans ?_
  apply Fintype.sum_equiv Y.embedOldCoords
  intro y
  rw [Fintype.prod_option]
  let P := ∏ i, M (some i) (x i) (y (some i))
  change Y.coeff (Y.embedOldCoords y) * (c * P) = (c * Y.coeff (Y.embedOldCoords y)) * P
  ac_rfl

private theorem embedOld_one_equivalent :
    (one I K).embedOld.Equivalent (one (Option I) K : Raw.{v} _ _) := by
  refine reindex_equivalent (fun j => ?_) (fun _ => rfl)
  cases j <;> exact Equiv.refl _

private theorem embedOld_mul_equivalent (X Y : Raw.{v} I K) :
    (X.mul Y).embedOld.Equivalent (X.embedOld.mul Y.embedOld) := by
  let e : ∀ j, (X.mul Y).embedOld.Leg j ≃ (X.embedOld.mul Y.embedOld).Leg j
    | none => (Equiv.punitProd PUnit).symm
    | some i => Equiv.refl _
  exact reindex_equivalent e fun _ => rfl

end Raw

variable [Fintype I] [CommSemiring K]

/-- The old restriction class on the enlarged site set. -/
def embedOldClass : TensorClass.{v} I K → TensorClass.{v} (Option I) K :=
  Quotient.map Raw.embedOld fun _ _ h => ⟨Raw.embedOld_restricts h.1, Raw.embedOld_restricts h.2⟩

@[simp] theorem embedOldClass_ofRaw (X : Raw.{v} I K) :
    embedOldClass (ofRaw X) = ofRaw X.embedOld := rfl

theorem embedOldClass_mono : Monotone (embedOldClass (I := I) (K := K)) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts

@[simp] theorem embedOldClass_one [Nonempty I] :
    embedOldClass (1 : TensorClass.{v} I K) = 1 :=
  ofRaw_eq_iff.mpr Raw.embedOld_one_equivalent

@[simp] theorem embedOldClass_mul [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass (X * Y) = embedOldClass X * embedOldClass Y :=
  Quotient.inductionOn₂ X Y fun x y => ofRaw_eq_iff.mpr (Raw.embedOld_mul_equivalent x y)

/-- Restriction order on the old classes is preserved and reflected. -/
@[simp] theorem embedOldClass_le_iff [Nonempty I] (X Y : TensorClass.{v} I K) :
    embedOldClass X ≤ embedOldClass Y ↔ X ≤ Y :=
  Quotient.inductionOn₂ X Y fun _ _ => Raw.embedOld_restricts_iff

theorem embedOldClass_injective [Nonempty I] : Function.Injective (embedOldClass.{v} (I := I) (K := K)) := by
  intro X Y h
  exact le_antisymm ((embedOldClass_le_iff _ _).1 h.le) ((embedOldClass_le_iff _ _).1 h.ge)

section Field

variable {I : Type u} {K : Type w} [Fintype I] [Nonempty I] [Field K]

omit [Nonempty I] in
theorem embedOldClass_ne_zero_iff (X : TensorClass.{v} I K) :
    embedOldClass X ≠ 0 ↔ X ≠ 0 := by
  induction X using Quotient.inductionOn with | _ X =>
    change ofRaw X.embedOld ≠ 0 ↔ ofRaw X ≠ 0
    simp only [ne_eq, ofRaw_eq_zero_iff]
    exact X.embedOld_coeff_ne_zero_iff

/-- Adjoining the new scalar leg gives an additive homomorphism in log-product notation. -/
def embedOldProduct : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K where
  toFun x := Additive.ofMul ⟨embedOldClass (classOfProduct x),
    (embedOldClass_ne_zero_iff _).2 x.toMul.property⟩
  map_zero' := Subtype.ext embedOldClass_one
  map_add' _ _ := Subtype.ext (embedOldClass_mul _ _)

@[simp] theorem classOfProduct_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classOfProduct (embedOldProduct x) = embedOldClass (classOfProduct x) := rfl

theorem embedOldProduct_injective :
    Function.Injective (embedOldProduct.{v} (I := I) (K := K)) := by
  intro X Y heq
  apply Subtype.ext
  apply embedOldClass_injective
  exact congrArg classOfProduct heq

end Field

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionPlacement
section
/-! # Old placements after adjoining a site

Grouping along the inclusion of the old sites contributes an empty product of
coordinate bases at the new site. This scalar factor realizes the old tensor
embedding, including when several slots occupy the same old site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable {A I : Type} {K : Type*} [Fintype A] [Fintype I] [CommSemiring K]

private def groupSomeLegEquiv (T : Raw.{v} I K) (j : Option I) :
    (T.group some).Leg j ≃ T.embedOld.Leg j := by
  cases j with
  | none =>
    exact ⟨fun _ => PUnit.unit, fun _ t => (nomatch t.property),
      fun _ => funext fun t => (nomatch t.property), fun _ => rfl⟩
  | some i =>
    exact ⟨fun x => x ⟨i, rfl⟩,
      fun x t => (Option.some.inj t.property).symm ▸ x,
      fun x => by
        funext ⟨k, hk⟩
        cases Option.some.inj hk
        rfl,
      fun _ => rfl⟩

/-- The tensor with a trivial new slot is the old tensor placed by inclusion. -/
theorem ofRaw_embedOld_eq_group_some (T : Raw.{v} I K) :
    ofRaw T.embedOld = ofRaw (T.group some) := by
  symm
  exact ofRaw_eq_iff.mpr (Raw.reindex_equivalent (groupSomeLegEquiv T) (fun _ => rfl))

/-- Any placement using the old sites agrees with its composite with the inclusion. -/
theorem ofRaw_embedOld_group (T : Raw.{v} A K) (σ : A → I) :
    ofRaw (T.group σ).embedOld = ofRaw (T.group (some ∘ σ)) :=
  (ofRaw_embedOld_eq_group_some _).trans (ofRaw_eq_iff.mpr (Raw.group_group_equivalent T σ some))

section Prices

variable {F : Type*} [Field F] [Nonempty I]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I F → _ → Prop))
variable (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) F → _ → Prop))

/-- Agreement on the nonzero old tensors gives agreement for all their placements,
including zero tensors, at the respective price scales. -/
theorem rawLogPrice_group_some_comp (c d : ℝ)
    (h : ∀ X : Raw.{v} I F, X.coeff ≠ 0 →
      rawLogPrice ψ d X.embedOld = rawLogPrice φ c X)
    (T : Raw.{v} A F) (σ : A → I) :
    rawLogPrice ψ d (T.group (some ∘ σ)) = rawLogPrice φ c (T.group σ) := by
  by_cases hT : T.coeff = 0
  · have hzero {J : Type} (p : A → J) : (T.group p).coeff = 0 :=
      funext fun x => congrFun hT _
    rw [rawLogPrice_zero ψ _ _ (hzero _), rawLogPrice_zero φ _ _ (hzero _)]
  · have he := h (T.group σ) ((T.group_ne_zero_iff σ).mpr hT)
    simpa only [rawLogPrice, ofRaw_embedOld_group] using he

end Prices
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.OldSiteContraction
section
/-! # The old price of an embedded tensor factor

Contracting the extra leg commutes with tensoring by a tensor supported on
the old sites. Maximizing over the contracting covector adds the old factor's
logarithmic price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

omit [Nonempty I] in
/-- Old factors pass unchanged through contraction of the extra leg. -/
theorem contractNew_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (ξ : (X.embedOld.mul T).Leg none → K) :
    ofRaw ((X.embedOld.mul T).contractNew ξ) =
      ofRaw (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
  apply ofRaw_eq_iff.mpr
  apply reindex_equivalent (fun i ↦ Equiv.refl (X.Leg i × T.Leg (some i)))
  intro a
  change (∑ c : PUnit × T.Leg none, ξ c *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm (c, a) j).2))) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  change (∑ b, ξ (PUnit.unit, b) *
      (X.coeff (fun i ↦ (a i).1) * T.coeff (fun j ↦
        ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2))) =
    X.coeff (fun i ↦ (a i).1) * ∑ b, ξ (PUnit.unit, b) *
      T.coeff (Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have eq : (fun j ↦
      ((Equiv.piOptionEquivProd (β := (X.embedOld.mul T).Leg)).symm ((PUnit.unit, b), a) j).2) =
      Equiv.piOptionEquivProd.symm (b, fun i ↦ (a i).2) := by
    funext j
    cases j <;> rfl
  rw [eq]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- At nonzero tensors, the contraction price is additive in an embedded old factor. -/
theorem contractionPrice_embedOld_mul (X : Raw.{v} I K) (T : Raw.{v} (Option I) K)
    (hX : X.coeff ≠ 0) (hT : T.coeff ≠ 0) :
    contractionPrice φ (X.embedOld.mul T) = rawLogPrice φ 1 X + contractionPrice φ T := by
  have hcontract (ξ : (X.embedOld.mul T).Leg none → K) :
      rawLogPrice φ 1 ((X.embedOld.mul T).contractNew ξ) =
        rawLogPrice φ 1 (X.mul (T.contractNew (fun b ↦ ξ (PUnit.unit, b)))) := by
    simp only [rawLogPrice, Raw.contractNew_embedOld_mul]
  have hlower (η : T.Leg none → K) (hn : (T.contractNew η).coeff ≠ 0) :
      rawLogPrice φ 1 X + rawLogPrice φ 1 (T.contractNew η) ≤
        contractionPrice φ (X.embedOld.mul T) := by
    have h := le_contractionPrice φ (X.embedOld.mul T) (fun c ↦ η c.2)
    rw [hcontract, rawLogPrice_mul φ 1 _ _ hX hn] at h
    exact h
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [hcontract]
    let U := T.contractNew (fun b ↦ ξ (PUnit.unit, b))
    change rawLogPrice φ 1 (X.mul U) ≤ _
    by_cases hu : U.coeff = 0
    · have hz : (X.mul U).coeff = 0 := by ext; simp [Raw.mul, hu]
      rw [rawLogPrice_zero φ 1 _ hz]
      exact add_nonneg (rawLogPrice_nonneg φ zero_le_one X) (contractionPrice_nonneg φ T)
    · rw [rawLogPrice_mul φ 1 _ _ hX hu]
      exact add_le_add_right (le_contractionPrice φ T _) _
  · suffices h : contractionPrice φ T ≤
        contractionPrice φ (X.embedOld.mul T) - rawLogPrice φ 1 X by linarith
    apply ciSup_le
    intro η
    by_cases hn : (T.contractNew η).coeff = 0
    · obtain ⟨ζ, hz⟩ := T.exists_contractNew_ne_zero hT
      have hp := hlower ζ hz
      have hzpos := rawLogPrice_nonneg φ zero_le_one (T.contractNew ζ)
      rw [rawLogPrice_zero φ 1 _ hn]
      linarith
    · have hp := hlower η hn
      linarith

/-- Tensoring a nonzero class by an old class adds its spectral log price. -/
theorem classContractionPrice_embedOldProduct_add (x : NonzeroProduct.{v} I K)
    (t : NonzeroProduct.{v} (Option I) K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x + t)) =
      logPoint φ x + classContractionPrice φ (classOfProduct t) := by
  obtain ⟨X, hX⟩ := Quotient.exists_rep (classOfProduct x)
  obtain ⟨T, hT⟩ := Quotient.exists_rep (classOfProduct t)
  change ofRaw X = classOfProduct x at hX
  change ofRaw T = classOfProduct t at hT
  have h := contractionPrice_embedOld_mul φ X T
    (fun h ↦ x.toMul.property (hX.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
    (fun h ↦ t.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff _).2 h)))
  change classContractionPrice φ (embedOldClass (classOfProduct x) * classOfProduct t) =
    Real.logb 2 (φ.val (classOfProduct x) : ℝ) + _
  rw [← hX, ← hT, embedOldClass_ofRaw, ← ofRaw_mul]
  change contractionPrice φ (X.embedOld.mul T) = _ + contractionPrice φ T
  simpa only [rawLogPrice, one_mul] using h

/-- The unit at the enlarged site set has contraction price zero. -/
@[simp] theorem classContractionPrice_one : classContractionPrice φ 1 = 0 := by
  let U := Raw.one.{v} (Option I) K
  change contractionPrice φ U = 0
  apply le_antisymm _ (contractionPrice_nonneg φ _)
  apply ciSup_le
  intro ξ
  let i₀ : I := Classical.choice inferInstance
  have h : (U.contractNew ξ).Restricts (Raw.one I K) := by
    refine ⟨fun i _ _ ↦ if i = i₀ then ξ PUnit.unit else 1, fun _ ↦ ?_⟩
    change (∑ b : PUnit, ξ b * (1 : K)) =
      ∑ _ : I → PUnit, (1 : K) * ∏ i, (if i = i₀ then ξ PUnit.unit else (1 : K))
    simp only [Fintype.sum_unique, mul_one, one_mul, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    exact Fintype.sum_unique (f := fun b : PUnit ↦ ξ b)
  simpa [rawLogPrice, φ.property.2.1] using rawLogPrice_mono φ zero_le_one h

/-- On an old class the contraction price recovers the prescribed spectral evaluation. -/
@[simp] theorem classContractionPrice_embedOldProduct (x : NonzeroProduct.{v} I K) :
    classContractionPrice φ (classOfProduct (embedOldProduct x)) = logPoint φ x := by
  simpa [show classOfProduct (0 : NonzeroProduct.{v} (Option I) K) = 1 from rfl] using
    classContractionPrice_embedOldProduct_add φ x 0

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end
