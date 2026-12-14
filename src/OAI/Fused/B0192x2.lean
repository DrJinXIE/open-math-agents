-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.ResidueAdviceCircuit
import OAI.Fused.B0192x0
import OAI.Fused.B0076x4
import OAI.Fused.B0130x5
import OAI.Computability.BorderVNP.TeamClockedProgram
import OAI.Fused.B0021

-- SOURCE OAI.Computability.BorderVNP.ResidueAdviceBudget
section
/-! # Uniform gate bound for the actual arithmetic-branch advice equations

Numbering the table coordinates and clearing its deformation parameter leaves a
degree-five bound, uniform in the advice field and the selected affine chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable

/-- A concrete common majorant for every arithmetic-branch advice equation. -/
theorem adviceGateBudget_le {v k s M : ℕ} (hv : v ≤ M) (hk : k ≤ M) (hs : s ≤ M) :
    adviceGateBudget v k s ≤ 64 * (M+1)^5 := by
  have hcount : parameterCount v k s ≤ (v+s+1)*v + (k+1)^2*(v+s+1)^3 := by
    simpa only [parameterCount, Fintype.card_fin] using parameter_count_le (Fin v) k s
  unfold adviceGateBudget tableGateBudget
  calc
    _ ≤ (k+1)*(v+s+1)*(2*v+3*((k+1)*(v+s+1)*(v+s+1))) +
        2*((v+s+1)*v + (k+1)^2*(v+s+1)^3 + 1) + 7 := by gcongr
    _ ≤ (M+1)*(M+M+1)*(2*M+3*((M+1)*(M+M+1)*(M+M+1))) +
        2*((M+M+1)*M + (M+1)^2*(M+M+1)^3 + 1) + 7 := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Polynomial coordinate, degree and circuit-size parameters give polynomial advice
gate counts, with the same exponent five in their common majorant. -/
theorem polynomiallyBounded_adviceGateBudget {v k s : ℕ → ℕ}
    (hv : PolynomiallyBounded v) (hk : PolynomiallyBounded k) (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => adviceGateBudget (v n) (k n) (s n)) := by
  let h := ((hv.add hk).add hs).add (.const 1)
  apply ((PolynomiallyBounded.const 64).mul (h.pow 5)).of_le
  intro n
  exact adviceGateBudget_le (M := v n+k n+s n) (by omega) (by omega) (by omega)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBranchScale
section
/-! # The selected arithmetic data fit the signed diagonal at the paper's scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch MvPolynomial
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- At every sufficiently large length a small circuit yields an advised branch
whose entire chart and fixed scalar data fit in an arbitrarily small fixed
fraction of one batch. This choice precedes all pin and routing choices. -/
theorem eventually_advised_branches (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, k+1 = n → ∀ s ≤ stretch σ n,
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            factor * chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
              (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) < stretch ρ n := by
  obtain ⟨A,C,select⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (factor*A*5^C) C] with n hbudget
  intro k hk s hs ord F _ _ hp
  obtain ⟨R,chart,hc⟩ := select k s ord F hp
  refine ⟨R,chart,?_⟩
  have hm : 2*(k+1)+s+2 ≤ 5*adviceScale σ ρ n := by
    unfold adviceScale
    omega
  calc
    _ ≤ factor*(A*(2*(k+1)+s+2)^C) := Nat.mul_le_mul_left factor hc
    _ ≤ factor*(A*(5*adviceScale σ ρ n)^C) := by gcongr
    _ = factor*A*5^C*adviceScale σ ρ n^C := by rw [mul_pow]; ring
    _ < _ := hbudget

/-- Every monomial from the chosen unary powers, including unrestricted choices,
fits this Section 11 degree bound. -/
def batchDegree (teams h r k : ℕ) : ℕ :=
  teams * h * (2 ^ Nat.clog 2 (r*(2*k+1)+1) - 1)

/-- This covers the full substituted row at every choice of external pins. -/
theorem processors_fit_degree (teams h r k : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Fin teams × Fin r) * (2*k+1) ≤ batchDegree teams h r k := by
  have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
  have hbits : r*(2*k+1) ≤ 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by omega
  simp only [Fintype.card_prod, Fintype.card_fin, batchDegree]
  rw [Nat.mul_assoc teams r]
  exact (Nat.mul_le_mul_left teams hbits).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Binary length of the full degree bound depends logarithmically on both
replication counts, the number of parameters, and the parse degree. -/
theorem batchDegree_bits (teams h r k : ℕ) :
    Nat.clog 2 (batchDegree teams h r k + 1) ≤
      Nat.clog 2 (teams+1) + Nat.clog 2 (h+1) + Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
  let b := Nat.clog 2 (r*(2*k+1)+1)
  have z : r*(2*k+1)+1 ≤ (r+1)*(2*k+2) := by nlinarith
  have w : b ≤ Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact z.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc (Nat.clog 2 (teams+1) + _) _ _, pow_add, pow_add]
  have hb : 1 ≤ 2^b := Nat.one_le_two_pow
  calc
    batchDegree teams h r k + 1 ≤ (teams+1)*(h+1)*2^b := by
      change teams*h*(2^b-1)+1 ≤ _
      have hl := Nat.sub_le (2^b) 1
      nlinarith only [Nat.mul_le_mul_left (teams*h) hl, hb, Nat.zero_le (teams*2^b), Nat.zero_le (h*2^b)]
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
      (Nat.pow_le_pow_right (by decide) w)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReaderInputs
section
/-! # A common numerical bound for the inputs to the residue reader

The count of terms in a batch may be stretched-exponential. The reader
works with its binary length and with the polynomial-size table parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- Sum of the degrees of the actual chosen deformation equations. -/
noncomputable def AdvisedBranch.degreeSum (chart : AdvisedBranch R) : ℕ :=
  ∑ i, (signedEquations chart.E k s ord chart.advice i).totalDegree

theorem AdvisedBranch.degreeSum_le (chart : AdvisedBranch R) :
    chart.degreeSum ≤ pairedTableParameters (k+1) s * (2*k+3) := by
  apply (Finset.sum_le_sum (fun i _ => chart.degree i)).trans_eq
  simp

private theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- A ceiling for each input of the uniform finite-field matrix reader. -/
structure ReaderInputs [Fintype ι] (chart : AdvisedBranch R) (teams r multBits T : ℕ) : Prop where
  parameters : pairedTableParameters (k+1) s ≤ T
  degrees : Nat.clog 2 (chart.degreeSum + 1) ≤ T
  monomials : Nat.clog 2 (batchDegree teams (pairedTableParameters (k+1) s) r k + 1) ≤ T
  fieldBits : Nat.clog 2 (Nat.card chart.E) ≤ T
  gates : adviceGateBudget (2*(k+1)) k s ≤ T
  labels : Fintype.card (G.Entry ⊕ ι) ≤ T
  multiplicities : multBits ≤ T

/-- All seven reader inputs are bounded by one polynomial. The ceiling on the
batch count is logarithmic. The number of teams and the binary width of each
expanded multiplicity are separate parameters of the physical construction. -/
theorem common_reader_inputs [Fintype ι] (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s teams r multBits M : ℕ), 2*(k+1)+s+1 ≤ M → teams ≤ M →
      Nat.clog 2 (r+1) ≤ M → multBits ≤ M →
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          ReaderInputs chart teams r multBits (A*(M+1)^C) := by
  obtain ⟨A,C,chooseChart⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  let u := Fintype.card (G.Entry ⊕ ι)
  let h (M : ℕ) := M*M + M^2*M^3
  let budget (M : ℕ) := h M + (h M*(M+3)+1) + (3*M+h M+4) + A*(M+1)^C + 64*(M+1)^5 + u + M
  have hi := PolynomiallyBounded.id
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have degreeCost := (hh.mul (hi.add (.const 3))).add (.const 1)
  have bitCost := (((PolynomiallyBounded.const 3).mul hi).add hh).add (.const 4)
  have adviceCost := (PolynomiallyBounded.const A).mul ((hi.add (.const 1)).pow C)
  have gateCost := (PolynomiallyBounded.const 64).mul ((hi.add (.const 1)).pow 5)
  have hbudget : PolynomiallyBounded budget :=
    ((((((hh.add degreeCost).add bitCost).add adviceCost).add gateCost).add (.const u)).add hi)
  obtain ⟨A',C',uniform⟩ := hbudget.exists_global_bound
  refine ⟨A',C',?_⟩
  intro k s teams r mb M hM hteams hr hmb ord F _ _ hp
  obtain ⟨R,chart,hdata⟩ := chooseChart k s ord F hp
  have hn : k+1 ≤ M := by omega
  have hv : 2*(k+1) ≤ M := by omega
  let count := pairedTableParameters (k+1) s
  have hcount : count ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    change (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 ≤ M*M+M^2*M^3
    gcongr
  have hsum := (clog_two_le (chart.degreeSum+1)).trans
    (Nat.succ_le_succ (chart.degreeSum_le.trans (Nat.mul_le_mul hcount (show 2*k+3 ≤ M+3 by omega))))
  have hdeg := batchDegree_bits teams count r k
  have hmono : Nat.clog 2 (batchDegree teams count r k + 1) ≤ 3*M+h M+4 := by
    have ht := clog_two_le (teams+1)
    have hh := clog_two_le (count+1)
    have hk := clog_two_le (2*k+2)
    omega
  let f := Nat.clog 2 (Nat.card chart.E)
  have hfield : f ≤ A*(M+1)^C := by
    have hf : f ≤ chartBitBudget u count f (Nat.clog 2 R.p) := by
      unfold chartBitBudget
      nlinarith [Nat.zero_le ((u+count*(count+3))*f)]
    exact (hf.trans hdata).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _))
  have hg := adviceGateBudget_le hv (show k ≤ M by omega) (show s ≤ M by omega)
  have hu := uniform M
  dsimp only [budget] at hu
  refine ⟨R,chart,⟨hcount.trans ?_,hsum.trans ?_,hmono.trans ?_,hfield.trans ?_,hg.trans ?_,?_,?_⟩⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNative
section
/-!
# The physical program in the signed contraction

Fix one validator before choosing the processor length. Its prefix occupies
actual literal slots. The remaining slots may encode site descriptions,
residue advice, pin indices, links, or unused zero fields. The same eventual
length threshold covers every choice of these bits and every processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]

/-- Every site in the physical contraction uses the same literal code.
The processor threshold is chosen before the number of sites, link layout,
program data and live pin. The decoded runs include their own prefixes. -/
theorem eventually_native_contraction (input : Port) (u : ℕ) (hu : 1 ≤ u)
    (hclock : 2 * (u + 2) + 1 ≤ 100) (code : StackCode Port State)
    (negative : State → Bool) (start : State) :
    let program := TeamClocked.machine input u code negative start
    ∀ᶠ n : ℕ in atTop, ∀ (Pin Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Pin Wire)
      (tails : Proc → List (InputSlot Pin Wire)),
      (∀ s, List.ofFn (layout s) =
        (programPrefix program).map InputSlot.literal ++ tails s) →
      ∀ pins, signedContraction layout pins =
        ∑ links, ∏ s, TeamStack.paths code negative (n ^ u) start
          (StackCompiler.labeledInput input
            (programPrefix program ++ (tails s).map (InputSlot.read pins links))) := by
  intro program
  filter_upwards [TeamClocked.eventually_prefix_value input u hu hclock code negative start]
    with n compiled
  intro Pin Wire Proc _ _ layout tails hprefix pins
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read pins links
  have hraw : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read pins links) := by
    change List.ofFn (InputSlot.read pins links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have len := congrArg List.length hraw.symm
  rw [List.length_ofFn] at len
  have h := compiled ((tails s).map (InputSlot.read pins links)) len
  change signedCount word = _
  rw [← hraw] at h ⊢
  change signedCount (List.ofFn word).get = _ at h
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast,
    Fin.cast_eq_self] using h

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLayout
section
/-!
# Literal, pin and link positions of the border diagonal

The first field of each physical processor is the literal, beginning with the
same program. The extra field of team zero carries the matrix pin consecutively
across its processors. Exterior blocks join equal processor numbers in the
two teams. The interior communication layout can be supplied independently.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- An internal edge name belongs to one team. An exterior bit belongs to an
unordered team pair, one processor number, and one slot of its direct link. -/
abbrev Wire (R r link : ℕ) (Edge : Type) :=
  (Fin (R + 1) × Edge) ⊕ (Routing.Block (R + 1) × Fin r × Fin link)

/-- Both ends of a direct physical link name the same unordered block. -/
def blockOf (u v : Fin (R + 1)) (hne : u ≠ v) : Routing.Block (R + 1) :=
  if huv : u < v then ⟨(u, v), huv⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) hne.symm⟩

/-- Reading a paired exterior slot at the opposite endpoint uses the same
summation variable. -/
theorem blockOf_swap (u v : Fin (R + 1)) (hne : u ≠ v) :
    blockOf u v hne = blockOf v u hne.symm := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [blockOf, h, not_lt_of_gt h]

/-- The designated team reads the first `d` available pin bits in processor
order. All later slots and all other teams' pin fields are fixed zeros. -/
def pinSlot (d : ℕ) (u : Fin (R + 1)) (j : Fin r) (a : Fin t) : InputSlot (Fin d) (Wire R r link Edge) :=
  if u = 0 then
    let position := finProdFinEquiv (j, a)
    if h : position.val < d then .pin ⟨position.val, h⟩ else .literal false
  else .literal false

/-- Each supplied pin bit occurs at exactly its processor-field position in team zero. -/
theorem pinSlot_at (hfit : d ≤ r * t) (i : Fin d) :
    let p := finProdFinEquiv.symm (i.castLE hfit)
    pinSlot (Edge := Edge) (link := link) d (0 : Fin (R + 1)) p.1 p.2 = .pin i := by
  dsimp only
  simp [pinSlot, Nat.mod_add_div, i.isLt]

/-- The exterior slot is ordered by the rank of the other team among those
different from the current one, then by its direct-link bit. -/
def exteriorSlot (u : Fin (R + 1)) (j : Fin r) (offset : Fin (R * link)) :
    InputSlot (Fin d) (Wire R r link Edge) :=
  let ij := finProdFinEquiv.symm offset
  .link (.inr (blockOf u (u.succAbove ij.1) (u.ne_succAbove ij.1), j, ij.2))

/-- The tail following the program literal. It includes the remaining
literal values, live pin field, exterior blocks, interior links and padding. -/
def tail (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) : List (InputSlot (Fin d) (Wire R r link Edge)) :=
  (List.ofFn fun a => InputSlot.literal (tailBits u j a)) ++
    (List.ofFn fun a : Fin (R * link) => exteriorSlot u j a) ++
    (List.ofFn fun a : Fin (programBits.length + t) => pinSlot d u j a) ++
    (List.ofFn fun a => (interior j a).elim (.literal false) fun e => .link (.inl (u, e))) ++
    List.replicate pad (.literal false)

/-- The two literal-width fields use precisely their declared lengths. -/
theorem length_raw (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) :
    (programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad u j).length =
      2 * (programBits.length + t) + R * link + inner + pad := by
  simp [tail]
  omega

/-- Each of the `n` inputs is an actual slot, even if it is only fixed padding. -/
def slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  let pad := n - (2 * (programBits.length + t) + R * link + inner)
  let raw : List (InputSlot (Fin d) (Wire R r link Edge)) := programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad site.1 site.2
  have hr : raw.length = n := (length_raw ..).trans (Nat.add_sub_of_le fit)
  fun j => raw.get (j.cast hr.symm)

/-- The actual `n`-bit layout starts with the common program and delivers
exactly the displayed literal tail to the stack interpreter. -/
theorem ofFn_slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) :
    List.ofFn (slots programBits tailBits interior d link fit site) =
      programBits.map InputSlot.literal ++ tail programBits tailBits interior d link
        (n - (2 * (programBits.length + t) + R * link + inner)) site.1 site.2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_raw]
    omega
  · intros
    rw [List.getElem_ofFn]
    rfl

end Diagonal.Layout

end BorderVNP
end Computability
end OAI
end
