-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0098x0
import OAI.Fused.B0105x1
import OAI.Fused.B0070x4
import OAI.Fused.B0109
import OAI.Fused.B0077x1
import OAI.Fused.B0024x0
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import OAI.Fused.B0019x3
import OAI.Fused.B0074x0
import OAI.Fused.B0104
import Mathlib.Tactic.DeriveFintype
import OAI.Computability.VPVNP.Evaluator
import OAI.Fused.B0007x4
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import OAI.Computability.VPVNP.RAMValidatorBoundaryWord
import Mathlib.Data.Fintype.Sigma

-- SOURCE OAI.Computability.VPVNP.ParseOracleFlags
section
/-!
# A fixed flag table for the integer label coefficient oracle

In §8.1 each coefficient of `Bₓ` counts ordered parses with the requested leaves
and production multiplicities. The same incidence clauses and the same two columns
of event tags work for every word `x` and every nominated exponent vector.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open OrderedParse HardnessCNF
open scoped Classical

variable {V H α : Type*} {D m k : ℕ}

/-- One unit of multiplicity for a tag, or zero for an absent tag. -/
noncomputable def tagUnit (tag : Option α) : α →₀ ℕ :=
  tag.elim 0 (fun a ↦ Finsupp.single a 1)

/-- Count occurrences by scanning the selected coordinates of a single tag column. -/
noncomputable def tallyFlags (tags : Fin k → Option α) (flags : Fin k → Bool) : α →₀ ℕ :=
  ∑ i, if flags i then tagUnit (tags i) else 0

/-- At each coordinate the tally is the number of selected flags carrying that tag. -/
theorem tallyFlags_apply [DecidableEq α] (tags : Fin k → Option α) (flags : Fin k → Bool) (a : α) :
    tallyFlags tags flags a = (Finset.univ.filter fun i ↦ flags i = true ∧ tags i = some a).card := by
  rw [tallyFlags, Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases flags i <;> cases tags i <;> simp [tagUnit, Finsupp.single_apply]

/-- Production label of an event in the finite rectangular table. A binary event
outside the degree or split range has no label. -/
def ParseEvent.grammarLabel? (D : ℕ) (event : ParseEvent V H) : Option (GrammarLabel V H D) :=
  match event.production with
  | .inl v => some (.inl (event.state, v))
  | .inr (b, i, j) =>
    if hd : event.layer < D then
      if hb : b < event.layer then some (.inr ⟨⟨event.layer, hd⟩, event.state, ⟨b, hb⟩, i, j⟩)
      else none
    else none

/-- The fixed advice used for the flag count. The two tag columns depend only on
the candidate event. The clauses additionally fix the root layer and state. -/
structure ParseOracleMetadata (V H : Type*) (D k : ℕ) where
  /-- The fixed CNF constraints on candidate event flags used to check parse incidence. -/
  clauses : CNF k
  /-- The optional terminal-variable tag counted when the flag at this address is selected. -/
  terminal : Fin k → Option V
  /-- The optional grammar production label counted when the flag at this address is selected. -/
  label : Fin k → Option (GrammarLabel V H D)

/-- Incidence plus the two queried multiplicities. No auxiliary Boolean witnesses
are introduced by the two counts. -/
def ParseOracleMetadata.Accepts (M : ParseOracleMetadata V H D k) (input : V →₀ ℕ)
    (e : GrammarLabel V H D →₀ ℕ) (flags : Fin k → Bool) : Prop :=
  Satisfies M.clauses flags ∧ tallyFlags M.terminal flags = input ∧ tallyFlags M.label flags = e

/-- Enumerate candidate events and attach their terminal and production tags, with incidence
clauses rooted at offset zero, layer `d` and state `h`. -/
noncomputable def parseOracleMetadata (V H : Type*) [Fintype V] [Fintype H] (D : ℕ)
    (d : Fin D) (h : H) : ParseOracleMetadata V H D (Fintype.card (EventCode V H D)) where
  clauses := incidenceCNF (EventCode.enumerate V H D) 0 d.val h
  terminal i := (EventCode.enumerate V H D i).leafVariable?
  label i := (EventCode.enumerate V H D i).grammarLabel? D

private theorem sum_terminal_events {t : ℕ} (p : OrderedParse V H t) (l : ℕ) (h : H) :
    ∑ e ∈ p.events l h, tagUnit e.leafVariable? = (p.leaves.map fun v ↦ Finsupp.single v 1).sum := by
  induction p generalizing l h with
  | leaf v => simp [events, rootEvent, leaves, ParseEvent.leafVariable?, tagUnit]
  | node b i j left right ih₁ ih₂ =>
    rw [events, Finset.sum_insert (rootEvent_notMem_children b i j left right l h),
      Finset.sum_union (disjoint_childEvents b i j left right l), ih₁, ih₂]
    simp [rootEvent, leaves, ParseEvent.leafVariable?, tagUnit]

private theorem sum_label_events {t : ℕ} (p : OrderedParse V H t) (hd : t < D) (l : ℕ) (h : H) :
    ∑ e ∈ p.events l h, tagUnit (e.grammarLabel? D) = histogram ⟨t, hd⟩ h p := by
  induction p generalizing l h with
  | leaf v => simp [events, rootEvent, histogram, ParseEvent.grammarLabel?, tagUnit]
  | @node t b i j left right ih₁ ih₂ =>
    rw [events, Finset.sum_insert (rootEvent_notMem_children b i j left right l h),
      Finset.sum_union (disjoint_childEvents b i j left right l), histogram]
    rw [ih₁ (leftDegree ⟨t+1, hd⟩ b).isLt, ih₂ (rightDegree ⟨t+1, hd⟩ b).isLt]
    simp [rootEvent, ParseEvent.grammarLabel?, tagUnit, hd, b.isLt, leftDegree, rightDegree,
      add_assoc]

variable [Fintype V] [Fintype H]

private theorem tally_enumerate (tags : ParseEvent V H → Option α)
    (z : Fin (Fintype.card (EventCode V H D)) → Bool) :
    tallyFlags (fun i ↦ tags (EventCode.enumerate V H D i)) z =
      ∑ e ∈ EventCode.selected V H D z, tagUnit (tags e) := by
  rw [EventCode.selected, Finset.sum_image (EventCode.enumerate_injective V H D).injOn,
    Finset.sum_filter]
  rfl

private theorem tally_satisfying (d : Fin D) (h : H)
    (z : {z // Satisfies (incidenceCNF (EventCode.enumerate V H D) 0 d.val h) z}) :
    let p := EventCode.satisfyingEquiv V H D d h z
    let M := parseOracleMetadata V H D d h
    tallyFlags M.terminal z.val = (p.leaves.map fun v ↦ Finsupp.single v 1).sum ∧
      tallyFlags M.label z.val = histogram d h p := by
  dsimp only [parseOracleMetadata]
  rw [tally_enumerate, tally_enumerate, ← EventCode.events_satisfyingEquiv V H D d h z]
  exact ⟨sum_terminal_events _ _ _, sum_label_events _ d.isLt _ _⟩

/-- The integer coefficient equals the count of passing flag words, with one such
word for each matching ordered parse. The metadata are fixed independently of both
arguments of the oracle, `x` and `e`. -/
theorem coeff_labelQuery_eq_flagCount (d : Fin D) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H D →₀ ℕ) :
    (labelQuery d h x).coeff e =
      ((Finset.univ.filter ((parseOracleMetadata (Fin m × Bool) H D d h).Accepts
        (pairedExponent x) e)).card : ℤ) := by
  let V := Fin m × Bool
  let E := EventCode.satisfyingEquiv V H D d h
  let M := parseOracleMetadata V H D d h
  have hcheck (z : {z // Satisfies M.clauses z}) : M.Accepts (pairedExponent x) e z.val ↔
      ((E z).leaves : Multiset V) = (List.ofFn (fun i ↦ (i, x i)) : Multiset V) ∧
        histogram d h (E z) = e := by
    obtain ⟨ht, hl⟩ := tally_satisfying d h z
    change (Satisfies M.clauses z.val ∧ tallyFlags M.terminal z.val = pairedExponent x ∧
      tallyFlags M.label z.val = e) ↔ _
    rw [ht, hl, pairedExponent, terminalExponents_eq_query_iff]
    exact and_iff_right z.property
  rw [coeff_labelQuery_eq_card]
  congr 1
  symm
  refine Finset.card_bij
    (fun z hz ↦ E ⟨z, (Finset.mem_filter.mp hz).2.1⟩) ?_ ?_ ?_
  · intro z hz
    have ha := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcheck ⟨z, ha.1⟩).mp ha⟩
  · intro z _ w _ heq
    exact congrArg Subtype.val (E.injective heq)
  · intro p hp
    let z := E.symm p
    have hpass : M.Accepts (pairedExponent x) e z.val := by
      apply (hcheck z).mpr
      simpa [z] using (Finset.mem_filter.mp hp).2
    exact ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩, E.apply_symm_apply p⟩

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralMidpointTower
section
/-!
# The countable union of finite spectral midpoint extensions

For Corollary 2.5, retain the original parties and index the new parties by
their creation times. A pair is scheduled at arbitrarily late stages, so a
stage at which both parties already exist adds their midpoint. Old distances
are preserved at every subsequent stage. Every finite list therefore has
its full distance matrix in one finite spectrum.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u

private def TowerStage (J : Type) : ℕ → Type
  | 0 => J
  | n + 1 => Option (TowerStage J n)

@[instance_reducible] private def stageFintype {J : Type} [Fintype J] : (n : ℕ) → Fintype (TowerStage J n)
  | 0 => inferInstanceAs (Fintype J)
  | n + 1 => @instFintypeOption _ (stageFintype n)

private theorem stageNontrivial {J : Type} [Nontrivial J] : (n : ℕ) → Nontrivial (TowerStage J n)
  | 0 => inferInstanceAs (Nontrivial J)
  | n + 1 => by
    let : Nontrivial (TowerStage J n) := stageNontrivial n
    exact inferInstanceAs (Nontrivial (Option (TowerStage J n)))

attribute [local instance] stageFintype stageNontrivial

variable {J : Type}

/-- A party named by its creation time first exists at the next stage. -/
private def birth : J ⊕ ℕ → ℕ
  | .inl _ => 0
  | .inr m => m + 1

open scoped Classical in
private noncomputable def representative [Inhabited J] : (n : ℕ) → J ⊕ ℕ → TowerStage J n
  | 0, x => x.elim (fun j : J ↦ j) (fun _ ↦ (default : J))
  | n + 1, x => if x = Sum.inr n then none else some (representative n x)

private theorem representative_old [Inhabited J] {x : J ⊕ ℕ} {n : ℕ} (hx : birth x ≤ n) :
    representative (n + 1) x = some (representative n x) := by
  have hne : x ≠ Sum.inr n := by rintro rfl; simp [birth] at hx
  simp [representative, hne]
  rfl

private theorem representative_new [Inhabited J] (n : ℕ) :
    representative (J := J) (n + 1) (.inr n) = none := by
  simp [representative]
  rfl

/-- The left unpairing coordinate encodes the pair and the right coordinate
can be chosen arbitrarily large. -/
private def scheduled [Encodable J] [Inhabited J] (n : ℕ) : (J ⊕ ℕ) × (J ⊕ ℕ) :=
  (Encodable.decode (α := (J ⊕ ℕ) × (J ⊕ ℕ)) n.unpair.1).getD (.inl default, .inl default)

private theorem scheduled_late [Encodable J] [Inhabited J] (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧ scheduled n = (x, y) := by
  let m := max (birth x) (birth y)
  let n := Nat.pair (Encodable.encode (x,y)) m
  exact ⟨n, (le_max_left _ _).trans (Nat.right_le_pair _ m),
    (le_max_right _ _).trans (Nat.right_le_pair _ m), by simp [scheduled, n]⟩

variable {k : Type u} [Field k] [Fintype J] [Inhabited J] [Encodable J]

private noncomputable def extendAt {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    SpectralPoint k (Option A) :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose

private theorem extendAt_spec {A : Type} [Fintype A] (G : SpectralPoint k A) (a b : A) :
    (∀ T, (extendAt G a b).value (embedOld T) = G.value T) ∧
    (extendAt G a b).wireDistance (some a) none = G.wireDistance a b / 2 ∧
    (extendAt G a b).wireDistance none (some b) = G.wireDistance a b / 2 :=
  (G.exists_split_extension a b (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num))
    (div_nonneg (G.wireDistance_nonneg _ _) (by norm_num)) (add_halves _)).choose_spec

private noncomputable def stagePoint (F : SpectralPoint k J) :
    (n : ℕ) → SpectralPoint k (TowerStage J n)
  | 0 => F
  | n + 1 => extendAt (stagePoint F n) (representative n (scheduled n).1) (representative n (scheduled n).2)

private noncomputable def stageDist (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ) : ℝ :=
  (stagePoint F n).wireDistance (representative n x) (representative n y)

private theorem stageDist_stable (F : SpectralPoint k J) (n : ℕ) (x y : J ⊕ ℕ)
    (hx : birth x ≤ n) (hy : birth y ≤ n) : stageDist F (n+1) x y = stageDist F n x y := by
  simp only [stageDist, representative_old hx, representative_old hy]
  exact (stagePoint F n).wireDistance_extension _ (extendAt_spec _ _ _).1 _ _

private theorem stage_midpoint (F : SpectralPoint k J) (x y : J ⊕ ℕ) :
    ∃ n, birth x ≤ n ∧ birth y ≤ n ∧
      stageDist F (n+1) x (.inr n) = stageDist F n x y / 2 ∧
      stageDist F (n+1) (.inr n) y = stageDist F n x y / 2 := by
  obtain ⟨n, hx, hy, hpair⟩ := scheduled_late x y
  refine ⟨n, hx, hy, ?_⟩
  simp only [stageDist, representative_old hx, representative_old hy, representative_new, stagePoint, hpair]
  exact (extendAt_spec _ _ _).2

end WireTensor


namespace WireTensor.SpectralPoint

universe u

attribute [local instance] stageFintype stageNontrivial

open VPVNP.SpectralGeometry VPVNP.WireGeometry

variable {k : Type u} [Field k] {J : Type} [Fintype J] [Nontrivial J]

/-- The finite spectral pseudometric extends to a countable pseudometric
space with a midpoint for each pair. Each finite configuration of the new
space occurs, with scale one, in a finite spectral point. -/
theorem exists_midpoint_tower (F : SpectralPoint k J) :
    ∃ M : PseudoMetricSpace (J ⊕ ℕ),
      (∀ a b : J, @dist (J ⊕ ℕ) M.toDist (.inl a) (.inl b) = F.wireDistance a b) ∧
      @RealizableConfigurations k _ _ M ∧ ∀ a b, ∃ z, @AtFraction _ M a b (1 / 2) z := by
  classical
  let : Encodable J := Fintype.toEncodable J
  let : Inhabited J := Classical.inhabited_of_nonempty inferInstance
  let M := unionPseudoMetric birth (stageDist F) (stageDist_stable F)
    (fun n _ ↦ (stagePoint F n).wireDistance_self _)
    (fun n _ _ ↦ (stagePoint F n).wireDistance_comm _ _)
    (fun n _ _ _ ↦ (stagePoint F n).wireDistance_triangle _ _ _)
  refine ⟨M, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro m f
    obtain ⟨n, _, hn⟩ := unionDist_finite_stage (stageDist_stable F) f
    exact ⟨{ Parties := TowerStage J n, spectrum := stagePoint F n, scale := 1,
             scale_pos := zero_lt_one, label := fun i ↦ representative n (f i),
             distances := fun i j ↦ (hn i j).trans (one_mul _).symm }⟩
  · intro x y
    obtain ⟨n, hx, hy, hl, hr⟩ := stage_midpoint F x y
    refine ⟨.inr n, ?_⟩
    have hn : birth (J := J) (.inr n) ≤ n + 1 := le_rfl
    change unionDist birth (stageDist F) x (.inr n) = (1 / 2) * unionDist birth (stageDist F) x y ∧
      unionDist birth (stageDist F) (.inr n) y = (1 - 1 / 2) * unionDist birth (stageDist F) x y
    rw [unionDist_eq_stage (stageDist_stable F) hx hy,
      unionDist_eq_stage (stageDist_stable F) (Nat.le_succ_of_le hx) hn,
      unionDist_eq_stage (stageDist_stable F) hn (Nat.le_succ_of_le hy), hl, hr]
    constructor <;> ring

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifBase
section
/-!
# Fixed base identities for wire motifs

In Theorem 6.1, a finite supply grid beats each demand grid point at every
spectral point. The supply witness may depend on the spectral point.
Taking the direct sum of the supply grid and applying strict comparison
yields one copy bound for all powers. Distributing the powers yields actual
ordinary sums of local maps. Each summand is indexed by one copy and an
ordered list of grid points, with widths added edge by edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBase

open WireTensor WireTensor.RestrictionClass

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]
variable {D S : Type} [Fintype D] [Fintype S] {W Z : Type*} [Fintype W] [Finite Z]

/-- The ordinary tensor of binary equality wires with a given integer width profile. -/
noncomputable abbrev binaryWires {k : Type u} [CommSemiring k] {E : Type} [Fintype E]
    (a b : E → J) (width : E → ℕ) :
    Tensor.{u,v,0} k J := wireNetwork a b (fun e ↦ Fin (2 ^ width e))

/-- The supply widths of a selector are the totals of the selected grid profiles. -/
def payload {h : ℕ} (w : W → S → ℕ) (σ : Fin h → W) (e : S) : ℕ := ∑ i, w (σ i) e

/-- The base identity (6.2) before grouping repeated copies by payload. -/
def BaseIdentity (k : Type u) [CommSemiring k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) (K h : ℕ) : Prop :=
  let X := binaryWires (k := k) a b (fun e ↦ h * z e)
  let T (σ : Fin K × (Fin h → W)) := binaryWires (k := k) c d (payload w σ.2)
  ∃ L : ∀ σ j, X.Basis j → (T σ).Basis j → k, X.coeff = ∑ σ, applyLocal (L σ) (T σ).coeff

/-- The supply profile in the strict width comparison can vary with the spectral point. -/
def StrictAtSpectrum (k : Type u) [Field k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) : Prop :=
  ∀ F : SpectralPoint k J, ∃ i : W,
    (∑ e, (z e : ℝ) * F.wireDistance (a e) (b e)) <
      ∑ e, (w i e : ℝ) * F.wireDistance (c e) (d e)

private theorem selector_expansion {A : Type*} [CommSemiring A] (y : W → A) (K h : ℕ) :
    (K : A) * (∑ i, y i) ^ h =
      ∑ σ : Fin K × (Fin h → W), ∏ j, y (σ.2 j) := by
  rw [Fintype.sum_pow, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem copy_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    (hs : StrictAtSpectrum k a b c d z w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ h : ℕ,
      binaryNetworkClass (k := k) a b z ^ h ≤
        (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h := by
  classical
  let a₀ := Classical.choice (inferInstance : Nonempty J)
  let rank := flatteningRankHom (k := k) a₀
  let : CharZero (RestrictionClass k J) := rank.charZero
  let X := binaryNetworkClass (k := k) a b z
  let Y : RestrictionClass k J := ∑ i, binaryNetworkClass c d (w i)
  have comp (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) : f X < f Y := by
    let F := toSpectralPoint f hf
    obtain ⟨i, hi⟩ := hs F
    have h₁ : f X < f (binaryNetworkClass c d (w i)) := by
      change (F.value (binaryWires a b z) : ℝ) < (F.value (binaryWires c d (w i)) : ℝ)
      rw [F.value_binary_wireNetwork, F.value_binary_wireNetwork]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hi
    change _ < f (∑ j, binaryNetworkClass c d (w j))
    rw [map_sum]
    exact h₁.trans_le (Finset.single_le_sum
      (fun j _ ↦ by simpa using hf (orderBounds.zero_le (binaryNetworkClass c d (w j))))
      (Finset.mem_univ i))
  have hy : Y ≠ 0 := by
    intro hY
    let F := flatteningPoint (k := k) a₀
    have hm := ofSpectralPoint_monotone F
    have hx := comp (ofSpectralPoint F) hm
    rw [hY, map_zero] at hx
    exact hx.not_ge (by simpa using hm (orderBounds.zero_le X))
  exact Spectral.strict_spectral_comparison orderBounds rank (flatteningRankHom_monotone a₀) hy comp

private theorem baseIdentity_of_bound (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ)
    {K h : ℕ} (bound : binaryNetworkClass (k := k) a b z ^ h ≤
      (K : RestrictionClass k J) * (∑ i, binaryNetworkClass c d (w i)) ^ h) :
    BaseIdentity k a b c d z w K h := by
  classical
  apply ordinary_sum_of_class_le
  change binaryNetworkClass (k := k) a b (fun e ↦ h * z e) ≤
    ∑ σ : Fin K × (Fin h → W), binaryNetworkClass c d (payload w σ.2)
  rw [binaryNetworkClass_pow]
  rw [selector_expansion] at bound
  have term (σ : Fin K × (Fin h → W)) :
      binaryNetworkClass (k := k) c d (payload w σ.2) =
        ∏ j, binaryNetworkClass c d (w (σ.2 j)) :=
    binaryNetworkClass_sum c d Finset.univ (fun j ↦ w (σ.2 j))
  simp_rw [term]
  exact bound

private theorem cast_mono {n m : ℕ} (h : n ≤ m) :
    (n : RestrictionClass k J) ≤ (m : RestrictionClass k J) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [Nat.cast_add, add_zero] using
    orderBounds.add_mono (le_refl (n : RestrictionClass k J)) (orderBounds.zero_le (r : _))

/-- A single copy count gives base identities for every demand profile in a
finite grid and every power, over the specified field. -/
theorem uniform_base_identity (a b : D → J) (c d : S → J) (z : Z → D → ℕ) (w : W → S → ℕ)
    (hs : ∀ j, StrictAtSpectrum k a b c d (z j) w) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ j h, BaseIdentity k a b c d (z j) w K h := by
  classical
  let := Fintype.ofFinite Z
  choose K _ hbound using fun j ↦ copy_bound a b c d (z j) w (hs j)
  let N := (∑ j, K j) + 1
  refine ⟨N, Nat.le_add_left _ _, fun j h ↦ baseIdentity_of_bound _ _ _ _ _ _ ?_⟩
  have hj : K j ≤ N := (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (K i))
    (Finset.mem_univ j)).trans (Nat.le_succ _)
  apply (hbound j h).trans
  simpa only [mul_comm] using
    orderBounds.mul_mono ((∑ i, binaryNetworkClass (k := k) c d (w i)) ^ h) (cast_mono hj)

open MotifGrid

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

/-- The weighted comparison (6.1) gives a simultaneous base identity on the
integer width grid at every positive denominator multiple. -/
theorem connected_grid_base_identity (G : StrictGrids p q H R) (a b : D → J)
    (P : MotifSelector.Supply J S) (hq : ∀ e, 0 < q e)
    (hcomp : ∀ F : SpectralPoint k J, distanceEnergy p (fun i ↦ F.wireDistance (a i) (b i)) ≤
      H * distanceEnergy q (fun i ↦ F.wireDistance (P.src i) (P.dst i)))
    {t : ℕ} (ht : 0 < t) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (z : G.demands) h, BaseIdentity k a b P.src P.dst
      (G.demandWidths t z) (G.supplyWidths t) K h := by
  apply uniform_base_identity
  intro z F
  exact G.integer_strict ht z _ _ (fun e ↦ F.wireDistance_nonneg _ _)
    (F.connected_distanceEnergy_pos P.src P.dst P.color_eq_of_connected q hq) (hcomp F)

/-- Choosing the denominator multiple before the tensor power makes the
selector fraction as small as prescribed. The same base identity works for
all rounded demand profiles and bounds the norm of every selector's payload. -/
theorem exists_base_block (G : StrictGrids p q H R) (a b : D → J)
    (P : MotifSelector.Supply J S) (hq : ∀ e, 0 < q e)
    (hcomp : ∀ F : SpectralPoint k J, distanceEnergy p (fun i ↦ F.wireDistance (a i) (b i)) ≤
      H * distanceEnergy q (fun i ↦ F.wireDistance (P.src i) (P.dst i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t h K : ℕ), 0 < t ∧ 0 < h ∧ 1 ≤ K ∧
      (MotifWidths.selectorBits K G.supplies.card h : ℝ) / (h * (t * G.denominator) : ℝ) < δ ∧
      (∀ z : G.demands, BaseIdentity k a b P.src P.dst
        (G.demandWidths t z) (G.supplyWidths t) K h) ∧
      ∀ σ : Fin h → G.supplies, widthNorm q (fun e ↦ (payload (G.supplyWidths t) σ e : ℝ)) ≤
        (h * (t * G.denominator) : ℕ) * R := by
  classical
  have atScale (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧ (0 < t → ∀ (z : G.demands) h,
      BaseIdentity k a b P.src P.dst (G.demandWidths t z) (G.supplyWidths t) K h) := by
    by_cases ht : 0 < t
    · obtain ⟨K, hK, hbase⟩ := connected_grid_base_identity G a b P hq hcomp ht
      exact ⟨K, hK, fun _ ↦ hbase⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hbase using atScale
  obtain ⟨t, h, ht, hh, hover⟩ := MotifWidths.exists_selector_block G.denominator
    G.supplies.card G.denominator_pos K hδ
  exact ⟨t, h, K t, ht, hh, hK t, hover, fun z ↦ hbase t ht z h,
    MotifWidths.base_payload_bound G hq t h⟩

end MotifBase

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorIndexChoice
section
/-!
# A binary machine choice below an input bound

The evaluator guesses a basis index after each linear step. It also makes a
final choice below the prime-field residue. This finite-control routine consumes
the little-endian bits of the bound and guesses one bit for each. Comparing
successive, more significant bits requires only one bit of state. A successful
choice writes the guessed bits in big-endian order onto the output stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.IndexChoice

open RAMTape

/-- Finite control for a bounded binary guess. It retains the comparison with the bound as it
reads and writes successive bits. -/
inductive Phase where
  | read (less : Bool)
  | guess (less boundBit : Bool)
  | write (less guessBit : Bool)
  | finish (less : Bool)
  deriving DecidableEq, Fintype

private def nextLess (less guessBit boundBit : Bool) : Bool :=
  if guessBit = boundBit then less else boundBit

/-- Each bit takes a pop, a two-way choice and a push. A final pop and
comparison either return to the continuation or halt in rejection. -/
def guessBelow {K : Type*} (bound dest : K) : Routine K Phase where
  entry := .read false
  code
    | .read less => .pop bound fun b ↦ some (b.elim (.finish less) (.guess less))
    | .guess less b => .choose (some (.write (nextLess less false b) false))
        (some (.write (nextLess less true b) true))
    | .write less b => .push dest b (some (.read less))
    | .finish true => .goto none
    | .finish false => .halt false

private def below (less : Bool) (guess bound : List Bool) : Prop :=
  TapeWord.value guess < TapeWord.value bound ∨
    (TapeWord.value guess = TapeWord.value bound ∧ less = true)

private instance (less : Bool) (guess bound : List Bool) : Decidable (below less guess bound) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem below_cons (less a b : Bool) (x y : List Bool) :
    below less (a :: x) (b :: y) ↔ below (nextLess less a b) x y := by
  cases less <;> cases a <;> cases b <;> simp [below, nextLess, TapeWord.value] <;> omega

variable {K : Type*} [DecidableEq K] (bound dest : K) (hne : bound ≠ dest)

/-- Replace the exhausted bound by the empty stack and prepend the guessed
bits, high bit first, to the destination. -/
def written (s : Stacks K) (bits : List Bool) : Stacks K :=
  Function.update (Function.update s bound []) dest (bits.reverse ++ s dest)

include hne in
private theorem written_step (s : Stacks K) (tail bits : List Bool) (b : Bool) :
    written bound dest (Function.update (Function.update s bound tail) dest (b :: s dest)) bits =
      written bound dest s (b :: bits) := by
  funext k
  by_cases hd : k = dest
  · subst k
    simp [written, List.append_assoc]
  · by_cases hb : k = bound
    · subst k
      simp [written, Function.update_of_ne hne]
    · simp [written, Function.update_of_ne, hd, hb]

include hne in
private theorem count_read (fuel : ℕ) (c : ℕ → Stacks K → ℕ) (less : Bool)
    (bs : List Bool) (s : Stacks K) (hs : s bound = bs) :
    (guessBelow bound dest).countFrom c (fuel + (3 * bs.length + 2)) (some (.read less)) s =
      ∑ f : Fin bs.length → Bool,
        if below less (List.ofFn f) bs then c fuel (written bound dest s (List.ofFn f)) else 0 := by
  induction bs generalizing less s with
  | nil =>
    have hup : Function.update s bound [] = s := by rw [← hs, Function.update_eq_self]
    cases less <;> simp [Routine.countFrom, guessBelow, hs, below, written, TapeWord.value, hup]
  | cons b bs ih =>
    let s' := Function.update s bound bs
    let out (a : Bool) := Function.update s' dest (a :: s dest)
    have hsrc (a) : out a bound = bs := by simp [out, s', Function.update_of_ne hne]
    have step (r : ℕ) :
        (guessBelow bound dest).countFrom c (r+3) (some (.read less)) s =
          (guessBelow bound dest).countFrom c r (some (.read (nextLess less false b))) (out false) +
          (guessBelow bound dest).countFrom c r (some (.read (nextLess less true b))) (out true) := by
      simp only [Routine.countFrom, guessBelow, hs, List.head?_cons, List.tail_cons, Option.elim_some]
      simp only [out, s', Function.update_of_ne hne.symm]
    rw [show fuel + (3 * (b :: bs).length + 2) = (fuel + (3 * bs.length + 2)) + 3 by
      simp only [List.length_cons]; omega, step, ih _ (out false) (hsrc false),
      ih _ (out true) (hsrc true)]
    let test (f : Fin (bs.length + 1) → Bool) :=
      if below less (List.ofFn f) (b :: bs) then c fuel (written bound dest s (List.ofFn f)) else 0
    change _ = ∑ f, test f
    rw [← (Fin.consEquiv (fun _ : Fin (bs.length + 1) ↦ Bool)).sum_comp test,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp only [Fin.consEquiv_apply, test, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, below_cons,
      out, s', written_step bound dest hne]

include hne in
/-- The continuation runs once per legal binary representation, at exactly
the same remaining fuel on all successful branches. -/
theorem count_guessBelow (c : ℕ → Stacks K → ℕ) (fuel : ℕ) (s : Stacks K) :
    (guessBelow bound dest).count c (fuel + (3 * (s bound).length + 2)) s =
      ∑ f : Fin (s bound).length → Bool,
        if TapeWord.value (List.ofFn f) < TapeWord.value (s bound) then
          c fuel (written bound dest s (List.ofFn f)) else 0 := by
  simpa only [Routine.count, guessBelow, below, Bool.false_eq_true, and_false, or_false] using
    count_read bound dest hne fuel c false (s bound) s rfl

include hne in
/-- With a bound encoded as one word, the integer count is the sum over the
legal index type. There are no duplicate representations or modulo aliases. -/
theorem count_guessBelow_fin {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    (guessBelow bound dest).count c (fuel + (3*w + 2)) s =
      ∑ i : Fin n.val, c fuel (written bound dest s
        (BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w))) := by
  classical
  let g (bs : List Bool) := if TapeWord.value bs < TapeWord.value (s bound) then
    c fuel (written bound dest s bs) else 0
  have hl : (s bound).length = w := hs ▸ BurstRAM.length_wordBits n
  have hr : ∀ m l : ℕ, m = l → (∑ x : Fin m → Bool, g (List.ofFn x)) =
      ∑ x : Fin l → Bool, g (List.ofFn x) := fun m _ h ↦ h ▸ rfl
  conv_lhs => rw [← hl, count_guessBelow bound dest hne]
  change (∑ x : Fin (s bound).length → Bool, g (List.ofFn x)) = _
  rw [hr _ _ hl, ← (RAMSerialization.wordBits w).sum_comp (fun x ↦ g (List.ofFn x))]
  dsimp only [g]
  rw [hs, TapeWord.value_wordBits]
  change (∑ i : BurstRAM.Word w, if TapeWord.value (BurstRAM.wordBits i) < n.val then
    c fuel (written bound dest s (BurstRAM.wordBits i)) else 0) = _
  rw [show (∑ i : BurstRAM.Word w, if TapeWord.value (BurstRAM.wordBits i) < n.val then
      c fuel (written bound dest s (BurstRAM.wordBits i)) else 0) =
    ∑ i : {i : BurstRAM.Word w // i.val < n.val}, c fuel (written bound dest s (BurstRAM.wordBits i.val)) by
      simp only [TapeWord.value_wordBits, ← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _]
  let e : Fin n.val ≃ {i : BurstRAM.Word w // i.val < n.val} :=
    { toFun := fun i ↦ ⟨Fin.castLE n.isLt.le i, i.isLt⟩
      invFun := fun i ↦ ⟨i.val.val, i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.sum_comp (fun i ↦ c fuel (written bound dest s (BurstRAM.wordBits i.val)))).symm

include hne in
/-- Returning with one successful leaf per legal final guess realizes the
representative of the prime-field residue as an integer path count. -/
theorem count_final_residue {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (fuel : ℕ) :
    (guessBelow bound dest).count (fun _ _ ↦ 1) (fuel + (3*w + 2)) s = n.val := by
  rw [count_guessBelow_fin bound dest hne n s hs]
  simp

include hne in
private theorem allStops_read (c : ℕ → Stacks K → Prop) (fuel : ℕ) (less : Bool)
    (bs : List Bool) (s : Stacks K) (hs : s bound = bs)
    (hc : ∀ xs : List Bool, xs.length = bs.length → below less xs bs →
      c fuel (written bound dest s xs)) :
    (guessBelow bound dest).AllStopsFrom c (fuel+(3*bs.length+2)) (some (.read less)) s := by
  induction bs generalizing less s with
  | nil =>
    have hup : Function.update s bound [] = s := by rw [← hs, Function.update_eq_self]
    cases less with
    | false => simp [Routine.AllStopsFrom, guessBelow, hs]
    | true =>
      have hv := hc [] rfl (by simp [below])
      simpa [Routine.AllStopsFrom, guessBelow, hs, written, hup] using hv
  | cons b bs ih =>
    let rest := Function.update s bound bs
    let out (a : Bool) := Function.update rest dest (a :: s dest)
    have hsrc (a) : out a bound = bs := by simp [out, rest, Function.update_of_ne hne]
    have recur (a : Bool) := ih (nextLess less a b) (out a) (hsrc a) (by
      intro xs hx hv
      simpa only [out, rest, written_step bound dest hne] using
        hc (a :: xs) (by simp [hx]) ((below_cons ..).mpr hv))
    rw [show fuel+(3*(b::bs).length+2) = (fuel+(3*bs.length+2))+3 by simp; omega]
    have step (r : ℕ) :
        (guessBelow bound dest).AllStopsFrom c (r+3) (some (.read less)) s ↔
        (guessBelow bound dest).AllStopsFrom c r (some (.read (nextLess less false b))) (out false) ∧
        (guessBelow bound dest).AllStopsFrom c r (some (.read (nextLess less true b))) (out true) := by
      simp only [Routine.AllStopsFrom, guessBelow, hs, List.head?_cons, List.tail_cons, Option.elim_some,
        out, rest, Function.update_of_ne hne.symm]
    exact (step _).mpr ⟨recur false, recur true⟩

include hne in
/-- Every nonrejecting branch returns a legal ordinal with the same residual
clock, while every illegal choice has already halted. -/
theorem allStops_guessBelow {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → Prop) (fuel : ℕ)
    (hc : ∀ i : Fin n.val, c fuel (written bound dest s
      (BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w)))) :
    (guessBelow bound dest).AllStops c (fuel+(3*w+2)) s := by
  have h := allStops_read bound dest hne c fuel false (BurstRAM.wordBits n) s hs (by
    intro xs hx hv
    rw [BurstRAM.length_wordBits] at hx
    have hh : TapeWord.value xs < n.val := by simpa [below, TapeWord.value_wordBits] using hv
    let i : Fin n.val := ⟨TapeWord.value xs, hh⟩
    have same : BurstRAM.wordBits (Fin.castLE n.isLt.le i : BurstRAM.Word w) = xs :=
      TapeWord.eq_of_length_value (by simp [hx]) (by simp [i, TapeWord.value_wordBits])
    simpa only [same] using hc i)
  simpa only [Routine.AllStops, guessBelow, BurstRAM.length_wordBits] using h

include hne in
private theorem stops_read (b : Bool) (bs : List Bool) (s : Stacks K)
    (hs : s bound = bs) (less : Bool) :
    StopsWithin ((guessBelow bound dest).close b) (3*bs.length+3) (some (.read less)) s := by
  induction bs generalizing s less with
  | nil => cases less <;> simp [StopsWithin, guessBelow, Routine.close, hs]
  | cons d ds ih =>
    let rest := Function.update s bound ds
    let out (a : Bool) := Function.update rest dest (a :: rest dest)
    have hsrc (a) : out a bound = ds := by simp [out, rest, Function.update_of_ne hne]
    have step (t : ℕ) : StopsWithin ((guessBelow bound dest).close b) (t+3) (some (.read less)) s ↔
        StopsWithin ((guessBelow bound dest).close b) t (some (.read (nextLess less false d))) (out false) ∧
        StopsWithin ((guessBelow bound dest).close b) t (some (.read (nextLess less true d))) (out true) := by
      simp only [StopsWithin, Routine.close, guessBelow, hs, List.head?_cons, List.tail_cons,
        Option.elim_some, out, rest]
    rw [show 3*(d::ds).length+3 = (3*ds.length+3)+3 by simp; omega, step]
    exact ⟨ih _ (hsrc false) _, ih _ (hsrc true) _⟩

include hne in
/-- Even illegal index guesses halt within the same linear instruction clock. -/
theorem guessBelow_stops (b : Bool) (s : Stacks K) :
    StopsWithin ((guessBelow bound dest).close b) (3*(s bound).length+3)
      (some (guessBelow bound dest).entry) s :=
  stops_read bound dest hne b (s bound) s rfl false

include hne in
/-- Close the returning routine as an accepting machine: its actual binary
branch tree has exactly the specified number of accepting leaves. -/
theorem final_residue_paths {w : ℕ} (n : BurstRAM.Word w) (s : Stacks K)
    (hs : s bound = BurstRAM.wordBits n) :
    stackPaths ((guessBelow bound dest).close true) (3*w+3)
      (some (guessBelow bound dest).entry) s = n.val := by
  rw [Routine.stackPaths_close]
  change (guessBelow bound dest).count _ _ s = _
  rw [show 3*w+3 = 1+(3*w+2) by omega,
    count_guessBelow_fin bound dest hne n s hs]
  simp

end Evaluator.IndexChoice

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorMatrixStep
section
/-!
# Streaming one matrix-index path of the finite algebra evaluator

A linear step chooses its next basis index once, reads that single matrix
entry, and multiplies the running weight. The routines before and after the
choice are deterministic. The count formula allows their costs to depend on
the index and passes the exact remaining fuel to the next matrix step.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator

open RAMTape

variable {K P Q : Type*} [DecidableEq K] (bound dest : K)
    (prepare : Routine K P) (advance : Routine K Q)

/-- The first routine prepares the basis dimension. After the binary choice,
the second routine queries the chosen entry and updates both the current index
and the field product, keeping only the data for the next step. -/
def matrixStep : Routine K ((P ⊕ IndexChoice.Phase) ⊕ Q) :=
  (prepare.followedBy (IndexChoice.guessBelow bound dest)).followedBy advance

/-- Count a machine step, with arbitrary subsequent computation. The per-index
postprocessing times need only admit a common bound. -/
theorem matrixStep_count {w : ℕ} (hne : bound ≠ dest) (n : BurstRAM.Word w)
    {s ready : Stacks K} {prepTime : ℕ} (hp : prepare.Runs prepTime s ready)
    (hb : ready bound = BurstRAM.wordBits n) (next : Fin n.val → Stacks K)
    (ticks : Fin n.val → ℕ) (ha : ∀ i, advance.Runs (ticks i)
      (IndexChoice.written bound dest ready (BurstRAM.wordBits (Fin.castLE n.isLt.le i))) (next i))
    (c : ℕ → Stacks K → ℕ) (fuel : ℕ) (ht : ∀ i, ticks i ≤ fuel) :
    (matrixStep bound dest prepare advance).count c (fuel + (3*w + 2) + prepTime) s =
      ∑ i, c (fuel - ticks i) (next i) := by
  rw [matrixStep, Routine.count_followedBy, Routine.count_followedBy, hp.count_eq,
    IndexChoice.count_guessBelow_fin bound dest hne n ready hb]
  apply Finset.sum_congr rfl
  intro i _
  have h := (ha i).count_eq c (fuel - ticks i)
  rwa [Nat.sub_add_cancel (ht i)] at h

/-- A common step budget allows every branch to be charged its own actual
query time. The delays are independent of the choice of continuation. -/
theorem matrixStep_count_of_bound {w : ℕ} (hne : bound ≠ dest) (n : BurstRAM.Word w)
    {s ready : Stacks K} {prepTime : ℕ} (hp : prepare.Runs prepTime s ready)
    (hb : ready bound = BurstRAM.wordBits n) (next : Fin n.val → Stacks K)
    {stepBound : ℕ} (ha : ∀ i, ∃ t, prepTime + (3*w + 2) + t ≤ stepBound ∧
      advance.Runs t (IndexChoice.written bound dest ready
        (BurstRAM.wordBits (Fin.castLE n.isLt.le i))) (next i))
    (hprep : prepTime + (3*w + 2) ≤ stepBound) (fuel : ℕ) (hfuel : stepBound ≤ fuel) :
    ∃ delay : Fin n.val → ℕ, (∀ i, delay i ≤ stepBound) ∧ ∀ c,
      (matrixStep bound dest prepare advance).count c fuel s =
        ∑ i, c (fuel - delay i) (next i) := by
  choose ticks htime hrun using ha
  let first := prepTime + (3*w + 2)
  refine ⟨fun i ↦ first + ticks i, htime, fun c ↦ ?_⟩
  have hn : fuel - first + (3*w+2) + prepTime = fuel := by dsimp [first]; omega
  have hh := matrixStep_count bound dest prepare advance hne n hp hb next ticks hrun c (fuel - first)
    (fun i ↦ by have := htime i; dsimp [first]; omega)
  simpa only [hn, Nat.sub_sub] using hh

/-- Convert the running field product to its prime-field residue. A failed
endpoint test sets the bound to zero. A successful endpoint test uses the
residue word as the bound and each legal choice accepts immediately. -/
def residueBranches (finalize : Routine K P) : Routine K ((P ⊕ IndexChoice.Phase) ⊕ Unit) :=
  (finalize.followedBy (IndexChoice.guessBelow bound dest)).followedBy (Routine.halt true)

/-- For the terminating routine the ordinary integer leaf count equals the
encoded residue, at every clock that covers its two routines and final halt. -/
theorem residueBranches_count (finalize : Routine K P) {w : ℕ} (hne : bound ≠ dest)
    (n : BurstRAM.Word w) {s ready : Stacks K} {t : ℕ} (hp : finalize.Runs t s ready)
    (hb : ready bound = BurstRAM.wordBits n) (c : ℕ → Stacks K → ℕ) (fuel : ℕ) :
    (residueBranches bound dest finalize).count c (fuel+1 + (3*w+2) + t) s = n.val := by
  rw [residueBranches, Routine.count_followedBy, Routine.count_followedBy, hp.count_eq,
    IndexChoice.count_guessBelow_fin bound dest hne n ready hb]
  simp [Routine.count, Routine.countFrom, Routine.halt]

end Evaluator

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSuccessorEnds
section
/-!
# Detecting the two ends of the site chain

A site has an outgoing edge when a bit in its address is zero. It has an
incoming edge when a bit is one. The scan saves and restores the address and
returns both edge-presence flags in finite control.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open TapeWord BurstRAM

/-- States for scanning and restoring the site address while recording whether outgoing and
incoming edges exist. -/
inductive State where
  | read (outgoing incoming : Bool)
  | save (outgoing incoming bit : Bool)
  | restore (outgoing incoming : Bool)
  | put (outgoing incoming bit : Bool)
  | done (outgoing incoming : Bool)
  deriving DecidableEq, Fintype

variable {K : Type*}

/-- The control scans a site address once, then transfers its bits back. -/
def code (src tmp : K) : StackCode K State
  | .read o i => .pop src fun b => b.elim (.restore o i) fun x => .save (o || !x) (i || x) x
  | .save o i x => .push tmp x (.read o i)
  | .restore o i => .pop tmp fun b => b.elim (.done o i) (.put o i)
  | .put o i x => .push src x (.restore o i)
  | .done _ _ => .halt true

theorem any_zero (xs : List Bool) : xs.any (!·) = decide (value xs + 1 < 2 ^ xs.length) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := value_lt xs
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value, pow_succ] <;> omega

theorem any_one (xs : List Bool) : xs.any id = decide (0 < value xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.any_cons, ih]
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp [value]

variable [DecidableEq K] (src tmp : K)

private def bank (s : Stacks K) (x t : List Bool) : Stacks K :=
  Function.update (Function.update s tmp t) src x

private theorem bank_src (s : Stacks K) (x t : List Bool) : bank src tmp s x t src = x := by
  simp [bank]

private theorem bank_tmp (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) :
    bank src tmp s x t tmp = t := by
  simp [bank, Function.update_of_ne (Ne.symm h)]

private theorem write_src (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) src v = bank src tmp s v t := by
  simp only [bank, Function.update_idem]

private theorem write_tmp (h : src ≠ tmp) (s : Stacks K) (x t v : List Bool) :
    Function.update (bank src tmp s x t) tmp v = bank src tmp s x v := by
  rw [bank, Function.update_comm h, Function.update_idem, bank]

local macro "end_step" h:term : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [bank_src, bank_tmp _ _ $h, List.head?_cons, List.tail_cons, List.head?_nil,
    List.tail_nil, Option.elim_some, Option.elim_none, write_src, write_tmp _ _ $h])

private theorem read_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * x.length + 1) (.read o i) (bank src tmp s x t)
      (.restore (o || x.any (!·)) (i || x.any id)) (bank src tmp s [] (x.reverse ++ t)) := by
  induction x generalizing t o i with
  | nil =>
    simp only [List.any_nil, Bool.or_false, List.reverse_nil, List.nil_append]
    end_step h
    exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.any_cons, id_eq, ← Bool.or_assoc]
    end_step h
    end_step h
    exact ih _ _ _

private theorem restore_run (h : src ≠ tmp) (s : Stacks K) (x t : List Bool) (o i : Bool) :
    StackRuns (code src tmp) (2 * t.length + 1) (.restore o i) (bank src tmp s x t)
      (.done o i) (bank src tmp s (t.reverse ++ x) []) := by
  induction t generalizing x with
  | nil =>
    end_step h
    exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    end_step h
    end_step h
    exact ih _

/-- The entire bank is restored, including the address. The empty address
returns two false flags, as required for the single-site chain. -/
theorem run (h : src ≠ tmp) (s : Stacks K) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * (s src).length + 2) (.read false false) s
      (.done (decide (value (s src) + 1 < 2 ^ (s src).length)) (decide (0 < value (s src)))) s := by
  let xs := s src
  have hf := read_run src tmp h s xs [] false false
  have hr := restore_run src tmp h s [] xs.reverse (xs.any (!·)) (xs.any id)
  have hs : bank src tmp s xs [] = s := by
    simp [bank, xs, ← ht]
  simp only [Bool.false_or, List.append_nil, List.length_reverse, List.reverse_reverse, hs] at hf hr
  have hc := hf.trans hr
  rw [any_zero, any_one] at hc
  convert hc using 1
  dsimp [xs]
  omega

theorem word_run {d : ℕ} (h : src ≠ tmp) (s : Stacks K) (v : Word d)
    (hv : s src = wordBits v) (ht : s tmp = []) :
    StackRuns (code src tmp) (4 * d + 2) (.read false false) s
      (.done (decide (v.val + 1 < 2 ^ d)) (decide (0 < v.val))) s := by
  simpa only [hv, length_wordBits, value_wordBits] using run src tmp h s ht

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSuccessorTags
section
/-!
# Scanning the small integer tags of a successor message

Status and record-kind words use the values zero through three. Scanning a
little-endian word, the control remembers its low two bits and tests whether
any higher bit is set. The same scan tests whether a padding or clamp word
is zero. It works on arbitrary lists, including empty and malformed words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorTags

open TapeWord

/-- Successor word classes for unsigned values zero through three and values at least four. -/
inductive Tag where
  | zero | one | two | three | large
  deriving DecidableEq

instance : Fintype Tag := derive_fintype% _

/-- The enumeration maps all values of at least four to its final constructor. -/

theorem Tag.ofNat_large {n : ℕ} (h : 4 ≤ n) : Tag.ofNat n = .large := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

/-- States for remembering the low two bits and detecting set higher bits during a
little-endian tag scan. -/
inductive State where
  | first
  | second (low : Bool)
  | high (tag : Tag)
  | done (tag : Tag)
  deriving DecidableEq, Fintype

/-- The transition on one actual bit. -/
def advance : State → Bool → State
  | .first, b => .second b
  | .second low, b => .high (Tag.ofNat (low.toNat + 2 * b.toNat))
  | .high t, b => .high (if b then .large else t)
  | .done t, _ => .done t

/-- The tag when the source word has been exhausted. -/
def finish : State → Tag
  | .first => .zero
  | .second b => Tag.ofNat b.toNat
  | .high t | .done t => t

private theorem high_fold (xs : List Bool) (t : Tag) :
    finish (xs.foldl advance (.high t)) = if value xs = 0 then t else .large := by
  induction xs generalizing t with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [advance, ih, value]

/-- The width-independent scan classifies the full unsigned word. -/
theorem finish_fold (word : List Bool) :
    finish (word.foldl advance .first) = Tag.ofNat (value word) := by
  cases word with
  | nil => rfl
  | cons low rest =>
    cases rest with
    | nil => simp [advance, finish, value]
    | cons b xs =>
      simp only [List.foldl_cons, advance, high_fold, value]
      by_cases h : value xs = 0
      · simp [h]
      · rw [ite_eq_right h]
        exact (Tag.ofNat_large (by omega)).symm

/-- On the empty pop, return the classification in finite control. -/
def code {K : Type*} (src : K) : StackCode K State
  | .done _ => .halt true
  | q => .pop src fun bit => bit.elim (.done (finish q)) (advance q)

private def scanning : State → Prop
  | .done _ => False
  | _ => True

private theorem pop_eq {K : Type*} (src : K) (q : State) (hq : scanning q) :
    code src q = .pop src (fun bit => bit.elim (.done (finish q)) (advance q)) := by
  cases q <;> first | rfl | exact hq.elim

private theorem scan_runs {K : Type*} [DecidableEq K] (src : K) (base : Stacks K)
    (xs : List Bool) (q : State) (hq : scanning q) :
    StackRuns (code src) (xs.length + 1) q (Function.update base src xs)
      (.done (finish (xs.foldl advance q))) (Function.update base src []) := by
  induction xs generalizing q with
  | nil =>
    refine .cons (.pop (pop_eq src q hq)) ?_
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none,
      Function.update_idem]
    exact .nil ..
  | cons b xs ih =>
    refine .cons (.pop (pop_eq src q hq)) ?_
    simp only [Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem, List.foldl_cons]
    exact ih (advance q b) (by cases q <;> trivial)

/-- The designated stack is emptied in one pop per bit plus one empty pop. -/
theorem run {K : Type*} [DecidableEq K] (src : K) (s : Stacks K) :
    StackRuns (code src) ((s src).length + 1) .first s
      (.done (Tag.ofNat (value (s src)))) (Function.update s src []) := by
  simpa only [Function.update_eq_self, finish_fold] using
    scan_runs src s (s src) .first trivial

theorem word_run {K : Type*} [DecidableEq K] {w : ℕ} (src : K) (s : Stacks K)
    (a : BurstRAM.Word w) (h : s src = BurstRAM.wordBits a) :
    StackRuns (code src) (w + 1) .first s (.done (Tag.ofNat a.val)) (Function.update s src []) := by
  simpa only [h, BurstRAM.length_wordBits, value_wordBits] using run src s

end RAMTape.SuccessorTags

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersLog
section
/-!
# Reading the ceiling binary logarithm from a padded word

After reversing the bit stack, skip the leading zeros. For each bit below
the leading one emit one mark. A final extra mark is needed exactly when
one of those lower bits was set.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCeilLog

open TapeWord

/-- Labels for the padded word, its reversed copy, and the unary ceiling-log output. -/
inductive Port | word | tmp | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- States for reversing the word, skipping leading zeros, counting lower positions, and
rounding up if any lower bit is set. -/
inductive State
  | reverse | save (bit : Bool) | leading | lower (nonzero : Bool) | mark (nonzero : Bool)
  | extra | done
  deriving DecidableEq, Fintype

/-- Emit one unary mark per position below the highest set bit and one more if a lower bit is
set, giving the ceiling binary logarithm. -/
def code : StackCode Port State
  | .reverse => .pop .word fun b => b.elim .leading .save
  | .save b => .push .tmp b .reverse
  | .leading => .pop .tmp fun
      | none => .done
      | some false => .leading
      | some true => .lower false
  | .lower nz => .pop .tmp fun b => b.elim (if nz then .extra else .done) (fun v => .mark (nz || v))
  | .mark nz => .push .out true (.lower nz)
  | .extra => .push .out true .done
  | .done => .halt true

/-- Place the word, its temporary reversal, and accumulated output on the logarithm scanner’s
ports. -/
def store (word tmp out : List Bool) : Stacks Port
  | .word => word
  | .tmp => tmp
  | .out => out

private theorem write_store (w t o l : List Bool) (k : Port) :
    Function.update (store w t o) k l = match k with
      | .word => store l t o
      | .tmp => store w l o
      | .out => store w t l := by funext j; cases k <;> cases j <;> simp [store]

local macro "log_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, write_store])

private theorem reverse_run (x t out : List Bool) :
    StackRuns code (2*x.length+1) .reverse (store x t out) .leading (store [] (x.reverse ++ t) out) := by
  induction x generalizing t with
  | nil => log_step; exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    log_step
    log_step
    exact ih (b :: t)

private theorem lower_run (x out : List Bool) (nz : Bool) :
    let extra := (nz || x.any id).toNat
    StackRuns code (2*x.length+1+extra) (.lower nz) (store [] x out) .done
      (store [] [] (List.replicate (x.length+extra) true ++ out)) := by
  induction x generalizing nz out with
  | nil =>
    cases nz <;> simp only [List.length_nil, List.any_nil, Bool.or_false, Bool.toNat_false,
      Bool.toNat_true, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.replicate_zero, List.nil_append,
      List.replicate_one, List.singleton_append]
    · log_step; exact .nil ..
    · log_step; log_step; exact .nil ..
  | cons b xs ih =>
    have h := ih (true :: out) (nz || b)
    have he : (nz || (b::xs).any id) = ((nz || b) || xs.any id) := by simp [Bool.or_assoc]
    dsimp only
    rw [he]
    simp only [List.length_cons, Nat.mul_succ, Nat.succ_add, List.replicate_succ']
    rw [List.append_assoc, List.singleton_append]
    rw [show (2*xs.length+(nz || b || xs.any id).toNat).succ.succ.succ =
      (2*xs.length+1+(nz || b || xs.any id).toNat)+1+1 by omega]
    log_step
    log_step
    exact h

/-- If the most significant bit is set, the ceiling logarithm counts the
bits below it and tests whether any of them is set. -/
theorem clog_leading_one (x : List Bool) :
    Nat.clog 2 (value ((true :: x).reverse)) = x.length + (x.any id).toNat := by
  have hx : value x.reverse = 0 ↔ x.any id = false := by
    induction x with
    | nil => simp [value]
    | cons b xs ih =>
      cases b <;> simp [List.reverse_cons, value_append, value, ih]
  have hlt : value x.reverse < 2^x.length := by simpa using value_lt x.reverse
  simp only [List.reverse_cons, value_append, List.length_reverse, value, Nat.mul_zero,
    Bool.toNat_true, Nat.add_zero, Nat.mul_one]
  cases h : x.any id with
  | false => simp [hx.mpr h, Nat.clog_pow 2 _ (by decide)]
  | true =>
    have hp : 0 < value x.reverse := Nat.pos_of_ne_zero (fun he => by rw [hx.mp he] at h; contradiction)
    simp only [Bool.toNat_true]
    apply le_antisymm
    · apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      omega
    · apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      omega

private theorem leading_run (x out : List Bool) :
    ∃ t ≤ 2*x.length+2, StackRuns code t .leading (store [] x out) .done
      (store [] [] (List.replicate (Nat.clog 2 (value x.reverse)) true ++ out)) := by
  induction x with
  | nil =>
    refine ⟨1, by decide, ?_⟩
    simp only [List.reverse_nil, value, Nat.clog_zero_right, List.replicate_zero, List.nil_append]
    log_step
    exact .nil ..
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨t, ht, run⟩ := ih
      refine ⟨t+1, by simp only [List.length_cons, Nat.mul_succ]; omega, ?_⟩
      simp only [List.reverse_cons, value_append, value, Bool.toNat_false, Nat.mul_zero,
        Nat.add_zero]
      log_step
      exact run
    | true =>
      let k := (xs.any id).toNat
      have hk : k ≤ 1 := by unfold k; cases xs.any id <;> decide
      refine ⟨(2*xs.length+1+k)+1, by simp only [List.length_cons, Nat.mul_succ]; omega, ?_⟩
      rw [clog_leading_one]
      log_step
      simpa only [Bool.false_or] using lower_run xs out false

/-- Read every word, including zero and words with high padding, in linear time. -/
theorem runs (x out : List Bool) :
    ∃ t ≤ 4*x.length+3, StackRuns code t .reverse (store x [] out) .done
      (store [] [] (List.replicate (Nat.clog 2 (value x)) true ++ out)) := by
  obtain ⟨t, ht, run⟩ := leading_run x.reverse out
  have h := reverse_run x [] out
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at ht run h
  exact ⟨_, by omega, h.trans run⟩

end RAMTape.WordCeilLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeUnaryWordValue
section
/-!
# Binary word increment for the unary input routine

Reading one unary mark adds one to a fixed-width little-endian word. The scan
keeps a single carry bit in finite control, including the carry out of the
highest bit. The input-length and unit words both fit the allocated width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.UnaryWord

open BurstRAM TapeWord

/-- Add the incoming carry to a little-endian bit list and retain the overflow bit. -/
def incScan : Bool → List Bool → List Bool × Bool
  | carry, [] => ([], carry)
  | carry, b :: bits =>
    let (rest, final) := incScan (b && carry) bits
    ((b ^^ carry) :: rest, final)

theorem incScan_length (carry : Bool) (bits : List Bool) :
    (incScan carry bits).1.length = bits.length := by
  induction bits generalizing carry with
  | nil => rfl
  | cons b bits ih => simp [incScan, ih]

theorem incScan_value (carry : Bool) (bits : List Bool) :
    value (incScan carry bits).1 + 2 ^ bits.length * (incScan carry bits).2.toNat =
      value bits + carry.toNat := by
  induction bits generalizing carry with
  | nil => simp [incScan, value]
  | cons b bits ih =>
    have h := ih (b && carry)
    have hdigit : (b ^^ carry).toNat + 2 * (b && carry).toNat = b.toNat + carry.toNat := by
      cases b <;> cases carry <;> decide
    simp only [incScan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    omega

/-- If the increment fits in the allocated word, the result retains its full value. -/
theorem incScan_value_of_lt (carry : Bool) (bits : List Bool)
    (hfit : value bits + carry.toNat < 2 ^ bits.length) :
    value (incScan carry bits).1 = value bits + carry.toNat := by
  have h := incScan_value carry bits
  cases hc : (incScan carry bits).2 <;> simp [hc] at h <;> omega

theorem zeros_value (k : ℕ) : value (List.replicate k false) = 0 :=
  TapeWord.value_zeros k

/-- Allocated word width for a program parameter `p` and unary input length `n`. -/
def width (p n : ℕ) : ℕ := (p + 1) * (n + 1)

theorem width_pos (p n : ℕ) : 0 < width p n := Nat.mul_pos (by omega) (by omega)

/-- The encoded length fits even for a zero program parameter. -/
def inputWord (p n : ℕ) : Word (width p n) :=
  ⟨n, by
    have hn : n + 1 ≤ width p n := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.lt_of_succ_le hn).trans (Nat.lt_pow_self (by decide))⟩

@[simp] theorem inputWord_val (p n : ℕ) : (inputWord p n).val = n := rfl

/-- The word one is available for every input, including the empty input. -/
def unitWord (p n : ℕ) : Word (width p n) :=
  ⟨1, lt_of_le_of_lt (width_pos p n) (Nat.lt_pow_self (by decide))⟩

@[simp] theorem unitWord_val (p n : ℕ) : (unitWord p n).val = 1 := rfl

theorem zeros_wordBits (w : ℕ) : List.replicate w false = wordBits (0 : Word w) :=
  eq_of_length_value (by simp) (by simp [value_wordBits])

theorem unit_wordBits (p n : ℕ) :
    true :: List.replicate (width p n - 1) false = wordBits (unitWord p n) := by
  apply eq_of_length_value
  · simp only [List.length_cons, List.length_replicate, length_wordBits]
    have := width_pos p n
    omega
  · simp [value, value_wordBits]

end RAMTape.UnaryWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryBits
section
/-!
# Bit-by-bit checks of adjacent RAM records

Two equal-width physical records are scanned together, from low to high bit
within each of the five fields. The finite control recognizes the tag, tracks
address and value equality, and tests the current value for zero. The same
scan also tests complete-slot equality for an outgoing message.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary TapeWord

/-- Position in the tag scan, distinguishing the low bit, second bit, and remaining high bits. -/
inductive TagPhase where
  | low | second | high
  deriving DecidableEq

instance : Fintype TagPhase :=
  ⟨{.low, .second, .high}, fun p ↦ by cases p <;> simp⟩

/-- Finite summary of the two tags, field comparisons, and zero test accumulated while scanning
adjacent records. -/
structure Flags where
  /-- Position of the next tag bit in the low, second, or high part of the word. -/
  phase : TagPhase
  /-- Running test that the predecessor tag denotes an occupied slot. -/
  prevUsed : Bool
  /-- Running test that the current tag denotes an occupied slot. -/
  currUsed : Bool
  /-- Running test that the current tag denotes a read. -/
  currRead : Bool
  /-- Whether all address-bit pairs compared so far agree. -/
  addressEq : Bool
  /-- Whether all value-bit pairs compared so far agree. -/
  valueEq : Bool
  /-- Whether every current value bit examined so far is zero. -/
  currZero : Bool
  /-- Whether every pair of record bits examined so far agrees. -/
  allEqual : Bool
  deriving DecidableEq

set_option synthInstance.maxSize 4096 in
deriving instance Fintype for Flags

/-- Start at the low tag bit with empty comparisons and zero tests satisfied. -/
def initial : Flags := ⟨.low, false, false, false, true, true, true, true⟩

private def payload (j : Fin 5) (s : Flags) (eq zero : Bool) : Flags :=
  {s with addressEq := if j = 1 then s.addressEq && eq else s.addressEq
          valueEq := if j = 2 then s.valueEq && eq else s.valueEq
          currZero := if j = 2 then s.currZero && zero else s.currZero
          allEqual := s.allEqual && eq}

private def highTag (s : Flags) (az bz eq : Bool) : Flags :=
  {s with prevUsed := s.prevUsed && az, currUsed := s.currUsed && bz,
          currRead := s.currRead && bz, allEqual := s.allEqual && eq}

/-- One physical bit pair. After the first two tag bits, any set bit makes the
corresponding tag invalid. This requires only three phases for every width. -/
def stepField (j : Fin 5) (s : Flags) (a b : Bool) : Flags :=
  if j = 0 then
    match s.phase with
    | .low => {s with phase := .second, prevUsed := a, currUsed := b, currRead := !b,
                      allEqual := s.allEqual && (a == b)}
    | .second => {s with phase := .high, prevUsed := s.prevUsed || a, currUsed := s.currUsed || b,
                         currRead := s.currRead && b, allEqual := s.allEqual && (a == b)}
    | .high => highTag s (!a) (!b) (a == b)
  else payload j s (a == b) (!b)

/-- Update the boundary flags from one pair of bits at the given field index. -/
abbrev step := stepField

/-- Fold a paired-bit update over two words until either stream ends. -/
def foldWord (next : Flags → Bool → Bool → Flags) : Flags → List Bool → List Bool → Flags
  | s, a :: as, b :: bs => foldWord next (next s a b) as bs
  | s, _, _ => s

/-- Compare the bits of a single field using its field-specific flag update. -/
abbrev foldField (j : Fin 5) := foldWord (stepField j)

@[simp] theorem foldField_nil (j : Fin 5) (s : Flags) (ys : List Bool) :
    foldField j s [] ys = s := rfl

theorem foldField_cons (j : Fin 5) (s : Flags) (a b : Bool) (xs ys : List Bool) :
    foldField j s (a :: xs) (b :: ys) = foldField j (stepField j s a b) xs ys := rfl

/-- Scan the specified field indices in order, passing each comparison’s flags to the next. -/
def foldFields : List (Fin 5) → Flags → (Fin 5 → List Bool) → (Fin 5 → List Bool) → Flags
  | [], s, _, _ => s
  | j :: js, s, a, b => foldFields js (foldField j s (a j) (b j)) a b

variable {w : ℕ}

/-- The five fields of a physical slot, each encoded as a low-bit-first word. -/
def recordWords (a : RawSlot w) : List (List Bool) := List.ofFn fun i ↦ BurstRAM.wordBits (a i)

/-- Compare two complete physical slots from the initial flags in field order. -/
def foldRecord (a b : RawSlot w) : Flags :=
  foldFields (List.finRange 5) initial (fun i ↦ BurstRAM.wordBits (a i)) (fun i ↦ BurstRAM.wordBits (b i))

/-- Accept a read if its value matches an occupied predecessor at the same address, or is zero
when there is no such predecessor. -/
def checked (s : Flags) : Bool :=
  !s.currRead || (if s.prevUsed && s.addressEq then s.valueEq else s.currZero)

/-- For an occupied predecessor require complete record equality. For an unused predecessor
require an unused current slot. -/
def equalChecked (s : Flags) : Bool := if s.prevUsed then s.allEqual else !s.currUsed

private theorem same_cons (a b : Bool) (xs ys : List Bool) :
    decide (a :: xs = b :: ys) = ((a == b) && decide (xs = ys)) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem zero_cons (a : Bool) (xs : List Bool) :
    decide (value (a :: xs) = 0) = (!a && decide (value xs = 0)) := by
  cases a <;> simp [value]

private theorem payload_append (j : Fin 5) (s : Flags) (ae az be bz : Bool) :
    payload j (payload j s ae az) be bz = payload j s (ae && be) (az && bz) := by
  by_cases h₁ : j = 1 <;> by_cases h₂ : j = 2 <;> simp [payload, h₁, h₂, Bool.and_assoc]

private theorem highTag_append (s : Flags) (az bz ae cz dz be : Bool) :
    highTag (highTag s az bz ae) cz dz be = highTag s (az && cz) (bz && dz) (ae && be) := by
  simp [highTag, Bool.and_assoc]

private theorem fold_payload (j : Fin 5) (hj : j ≠ 0) (s : Flags) (xs ys : List Bool)
    (hlen : xs.length = ys.length) :
    foldField j s xs ys = payload j s (decide (xs = ys)) (decide (value ys = 0)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [payload, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ _ (Nat.succ.inj hlen), same_cons, zero_cons]
      simp only [stepField, hj, ite_false, payload_append]

private theorem fold_high (s : Flags) (h : s.phase = .high) (xs ys : List Bool)
    (hlen : xs.length = ys.length) : foldField 0 s xs ys =
      highTag s (decide (value xs = 0)) (decide (value ys = 0)) (decide (xs = ys)) := by
  induction xs generalizing ys s with
  | nil =>
    have : ys = [] := by simpa using hlen.symm
    subst ys
    simp [highTag, value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [foldField_cons, ih _ (by simp [stepField, h, highTag]) _ (Nat.succ.inj hlen),
        same_cons, zero_cons, zero_cons]
      simp only [stepField, h, ite_true, highTag_append]

private theorem used_digits (lo hi : Bool) (n : ℕ) :
    ((lo || hi) && decide (n = 0)) =
      decide (0 < lo.toNat + 2 * (hi.toNat + 2 * n) ∧ lo.toNat + 2 * (hi.toNat + 2 * n) ≤ 3) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private theorem read_digits (lo hi : Bool) (n : ℕ) :
    ((!lo && hi) && decide (n = 0)) = decide (lo.toNat + 2 * (hi.toNat + 2 * n) = 2) := by
  apply Bool.eq_iff_iff.mpr
  cases lo <;> cases hi <;> simp <;> omega

private def tagSummary (a b : ℕ) (eq : Bool) : Flags :=
  {initial with phase := .high, prevUsed := decide (0 < a ∧ a ≤ 3), currUsed := decide (0 < b ∧ b ≤ 3),
                currRead := decide (b = 2), allEqual := eq}

private theorem fold_tag (xs ys : List Bool) (hl : xs.length = ys.length) (hw : 2 ≤ xs.length) :
    foldField 0 initial xs ys = tagSummary (value xs) (value ys) (decide (xs = ys)) := by
  obtain ⟨a₀, a₁, xs, rfl⟩ : ∃ a₀ a₁ as, xs = a₀ :: a₁ :: as := by
    cases xs with
    | nil => simp at hw
    | cons a as => cases as <;> simp_all; omega
  obtain ⟨b₀, b₁, ys, rfl⟩ : ∃ b₀ b₁ bs, ys = b₀ :: b₁ :: bs := by
    cases ys with
    | nil => simp at hl
    | cons b bs => cases bs <;> simp_all
  rw [foldField_cons, foldField_cons, fold_high _ rfl _ _ (by simpa using hl)]
  simp only [tagSummary, highTag, stepField, initial, ite_true, Bool.true_and, used_digits, read_digits,
    value, same_cons]
  simp only [Bool.and_assoc]
  rfl

private theorem wordBits_eq {a b : Word w} : BurstRAM.wordBits a = BurstRAM.wordBits b ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    simpa only [value_wordBits] using congrArg value h
  · rintro rfl
    rfl

private theorem fold_payload_word (j : Fin 5) (hj : j ≠ 0) (s : Flags) (a b : Word w) :
    foldField j s (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      payload j s (decide (a = b)) (decide (b.val = 0)) := by
  rw [fold_payload _ hj _ _ _ (by simp), value_wordBits, decide_eq_decide.mpr wordBits_eq]

private theorem fold_tag_word (hw : 2 ≤ w) (a b : Word w) :
    foldField 0 initial (BurstRAM.wordBits a) (BurstRAM.wordBits b) =
      tagSummary a.val b.val (decide (a = b)) := by
  rw [fold_tag _ _ (by simp) (by simpa using hw), value_wordBits, value_wordBits,
    decide_eq_decide.mpr wordBits_eq]

private abbrev Used {w : ℕ} (a : RawSlot w) : Prop := 0 < (a 0).val ∧ (a 0).val ≤ 3

private theorem used_tags {w : ℕ} {a : RawSlot w} (h : Used a) :
    (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by
  unfold Used at h
  omega

private theorem unused_parse {w : ℕ} (hw : 2 ≤ w) (a : RawSlot w) (h : ¬Used a) :
    (parsedSlot hw a).record = none := by
  unfold Used at h
  have h₁ : (a 0).val ≠ 1 := by omega
  have h₂ : (a 0).val ≠ 2 := by omega
  have h₃ : (a 0).val ≠ 3 := by omega
  simp [parsedSlot, recordFormat]

private theorem parsed_read_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      ((b 0).val = 2 → (if Used a ∧ a 1 = b 1 then b 2 = a 2 else (b 2).val = 0)) := by
  rw [readOK_spec]
  by_cases hb : Used b
  · rcases used_tags hb with ht | ht | ht
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
    · by_cases ha : Used a
      · rcases used_tags ha with h | h | h <;> by_cases he : a 1 = b 1 <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, h, previousValue, he,
            Fin.val_inj]
      · rw [unused_parse hw a ha]
        simp [parsedSlot, recordFormat, WordRecord.record, ht, previousValue, ha]
    · simp [parsedSlot, recordFormat, WordRecord.record, ht]
  · have ht : (b 0).val ≠ 2 := fun he ↦ hb (by simp [Used, he])
    simp [unused_parse hw b hb, ht]

private theorem fields_iff {w : ℕ} (a b : RawSlot w) (h : (a 0).val = (b 0).val) :
    (a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4) ↔ a = b := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    funext i
    fin_cases i <;> first | exact Fin.ext h | assumption
  · rintro rfl
    simp

private theorem parsed_equal_iff {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 = true ↔
      if Used a then a = b else ¬Used b := by
  rw [equalSlot_spec]
  by_cases ha : Used a
  · rw [ite_eq_left ha]
    constructor
    · intro he
      by_cases hb : Used b
      · rcases used_tags ha with ht | ht | ht <;> rcases used_tags hb with ht' | ht' | ht' <;>
          simp [parsedSlot, recordFormat, WordRecord.record, ht, ht', Fin.val_inj] at he
        all_goals exact (fields_iff a b (ht.trans ht'.symm)).1 he
      · rw [unused_parse hw b hb] at he
        rcases used_tags ha with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht] at he
    · rintro rfl
      rfl
  · rw [ite_eq_right ha, unused_parse hw a ha]
    by_cases hb : Used b
    · rcases used_tags hb with ht | ht | ht <;> simp [parsedSlot, recordFormat, ht]
    · simp [unused_parse hw b hb, hb]

private theorem complete_equal (a b : RawSlot w) :
    ((((decide (a 0 = b 0) && decide (a 1 = b 1)) && decide (a 2 = b 2)) &&
      decide (a 3 = b 3)) && decide (a 4 = b 4)) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨h₀, hs⟩
    exact (fields_iff a b (congrArg Fin.val h₀)).1 hs
  · rintro rfl
    simp

private theorem foldRecord_summary (hw : 2 ≤ w) (a b : RawSlot w) :
    foldRecord a b = ⟨.high, decide (Used a), decide (Used b), decide ((b 0).val = 2),
      decide (a 1 = b 1), decide (a 2 = b 2), decide ((b 2).val = 0), decide (a = b)⟩ := by
  rw [foldRecord, show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
  simp only [foldFields, fold_tag_word hw, fold_payload_word 1 (by decide), fold_payload_word 2 (by decide),
    fold_payload_word 3 (by decide), fold_payload_word 4 (by decide)]
  simp [payload, tagSummary, initial, Used, complete_equal]

/-- For arbitrary tuples, the read flag is precisely the word validator's decision. -/
theorem checked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    checked (foldRecord a b) = (readOK (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_read_iff, foldRecord_summary hw]
  by_cases hr : (b 0).val = 2 <;> by_cases ha : Used a <;> by_cases he : a 1 = b 1 <;>
    simp [checked, hr, ha, he, eq_comm (a := a 2)]

/-- Complete-slot equality ignores the payload when both tags parse as empty. -/
theorem equalChecked_foldRecord (hw : 2 ≤ w) (a b : RawSlot w) :
    equalChecked (foldRecord a b) = (equalSlot (parsedSlot hw a).record (parsedSlot hw b).record).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [parsed_equal_iff, foldRecord_summary hw]
  change (if decide (Used a) then decide (a = b) else !decide (Used b)) = true ↔ _
  by_cases ha : Used a
  · rw [ite_eq_left (decide_eq_true ha), ite_eq_left ha, decide_eq_true_eq]
  · rw [ite_eq_right (fun h ↦ ha (of_decide_eq_true h)), ite_eq_right ha]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryDecision
section
/-!
# Decision of the RAM boundary tape pass

The pass retains the last physical record, including padding, and latches
every read check. Missing predecessor and successor fields are checked bit
by bit against zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary RAMMemory RAMSort

variable {w B : ℕ}

/-- Flatten the five word encodings of one physical slot into its bit stream. -/
def recordBytes (x : RawSlot w) : List Bool := (recordWords x).flatten

/-- Concatenate the physical slot encodings in block order. -/
def blockBytes (xs : List (RawSlot w)) : List Bool := xs.flatMap recordBytes

@[simp] theorem length_recordBytes (x : RawSlot w) : (recordBytes x).length = 5 * w := by
  simp [recordBytes, recordWords]
  omega

@[simp] theorem length_blockBytes (xs : List (RawSlot w)) :
    (blockBytes xs).length = xs.length * (5 * w) := by
  simp [blockBytes, List.length_flatMap]

/-- Each visited record replaces the predecessor, even after a failed check. -/
def rows (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) : RawSlot w × Bool :=
  match records with
  | [] => (previous, ok)
  | current :: rest => rows current rest (ok && checked (foldRecord previous current))

/-- An interior send is compared with the last physical record. At either
missing edge the transmitted bits must all be zero. -/
def decision (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (records : List (RawSlot w)) : Bool :=
  let result := rows previous records (hasPrev || (recordBytes previous).all (!·))
  result.2 && if hasNext then equalChecked (foldRecord result.1 sent) else (recordBytes sent).all (!·)

private theorem rows_last (previous : RawSlot w) (records : List (RawSlot w)) (ok : Bool) :
    (rows previous records ok).1 = records.getLast?.getD previous := by
  induction records generalizing previous ok with
  | nil => rfl
  | cons current rest ih => simp [rows, ih, List.getLast?_cons]

private theorem rows_check (hw : 2 ≤ w) (previous : RawSlot w) (records : List (RawSlot w))
    (ok : Bool) :
    (rows previous records ok).2 = true ↔ ok = true ∧
      PaddedCheck (parsedSlot hw previous).record (records.map fun r ↦ (parsedSlot hw r).record) := by
  induction records generalizing previous ok with
  | nil => simp [rows, PaddedCheck]
  | cons current rest ih =>
    rw [rows, ih, Bool.and_eq_true, checked_foldRecord hw, readOK_spec, List.map_cons]
    cases h : (parsedSlot hw current).record <;> simp [PaddedCheck, and_assoc]

/-- The tape decision is the parsed-slot scan conjoined with a zero-bit
test on each missing endpoint. The raw records may use any tag or payload. -/
theorem decision_scan (hw : 2 ≤ w) (hasPrev hasNext : Bool) (previous sent : RawSlot w)
    (block : Fin B → RawSlot w) :
    decision hasPrev hasNext previous sent (List.ofFn block) =
      ((hasPrev || (recordBytes previous).all (!·)) &&
        (scan (parsedSlot hw previous).record (if hasNext then some (parsedSlot hw sent).record else none)
          (fun i ↦ (parsedSlot hw (block i)).record)).1 &&
        (hasNext || (recordBytes sent).all (!·))) := by
  cases B with
  | zero =>
    cases hasNext with
    | false =>
      change (_ && _) = (_ && true && _)
      simp [rows]
    | true =>
      change (_ && equalChecked (foldRecord previous sent)) =
        (_ && (true && (equalSlot (parsedSlot hw sent).record (parsedSlot hw previous).record).1) && true)
      apply Bool.eq_iff_iff.mpr
      simp [rows, equalChecked_foldRecord hw, equalSlot_spec]
      grind only
  | succ b =>
    have hB : 0 < b + 1 := Nat.succ_pos b
    have hlast : (List.ofFn block).getLast? = some (block ⟨(b + 1) - 1, by omega⟩) := by
      rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)),
        List.getLast_ofFn]
    apply Bool.eq_iff_iff.mpr
    simp only [decision, Bool.and_eq_true, rows_check hw, rows_last, hlast, Option.getD_some,
      List.map_ofFn, Function.comp_def, scan_ok_iff hB]
    cases hasNext <;> simp [equalChecked_foldRecord hw, equalSlot_spec, lastSlot, and_assoc]
    grind only

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end
