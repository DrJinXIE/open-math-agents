-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Logic.Equiv.Sum

-- SOURCE OAI.Computability.VPVNP.LivePublicExpr
section
/-!
# Length-only operands of the live instruction table

The physical reader supplies the input length, address width, bucket size and
word width. Literals belong to the fixed program. Arithmetic is performed on
natural numbers before packing each output as a word. `Fits` checks every
intermediate result, including inputs to division and logarithms.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveProgram

/-- Public dimensions read by the live processor, comprising input length, site-address width,
bucket capacity, and RAM word width. -/
structure Geometry where
  /-- The physical input length in bits. -/
  n : ℕ
  /-- Bit width of the site address, so a group has two to this power sites. -/
  d : ℕ
  /-- The per-site RAM bucket capacity. -/
  H : ℕ
  /-- Bit width of a RAM word in this geometry. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Length expression formed from geometry parameters, literals, natural arithmetic, constant
division, binary logarithms, and powers of two. -/
inductive PublicExpr where
  | lit (v : ℕ)
  | n | d | H | w
  | add (a b : PublicExpr)
  | sub (a b : PublicExpr)
  | mul (a b : PublicExpr)
  | divConst (a : PublicExpr) (b : ℕ)
  | log2 (a : PublicExpr)
  | clog2 (a : PublicExpr)
  | pow2 (a : PublicExpr)
  deriving DecidableEq, Repr

namespace PublicExpr

/-- Evaluate a public expression in natural numbers, using truncated subtraction, floor
division, and the indicated floor or ceiling binary logarithm. -/
def eval (g : Geometry) : PublicExpr → ℕ
  | .lit v => v
  | .n => g.n
  | .d => g.d
  | .H => g.H
  | .w => g.w
  | .add a b => a.eval g + b.eval g
  | .sub a b => a.eval g - b.eval g
  | .mul a b => a.eval g * b.eval g
  | .divConst a b => a.eval g / b
  | .log2 a => Nat.log 2 (a.eval g)
  | .clog2 a => Nat.clog 2 (a.eval g)
  | .pow2 a => 2^(a.eval g)

/-- Bound on every intermediate register. The denominator of `divConst` is
also a program literal and must fit if division is performed with word arithmetic. -/
def Fits (g : Geometry) (bound : ℕ) (e : PublicExpr) : Prop :=
  e.eval g < bound ∧ match e with
  | .add a b | .sub a b | .mul a b => a.Fits g bound ∧ b.Fits g bound
  | .divConst a b => a.Fits g bound ∧ b < bound
  | .log2 a | .clog2 a | .pow2 a => a.Fits g bound
  | _ => True

/-- Fixed nonnegative integer powers use repeated multiplication. -/
def natPow (a : PublicExpr) : ℕ → PublicExpr
  | 0 => .lit 1
  | k+1 => .mul (natPow a k) a

@[simp] theorem eval_natPow (a : PublicExpr) (k : ℕ) (g : Geometry) :
    (a.natPow k).eval g = (a.eval g)^k := by
  induction k with
  | zero => simp [natPow, eval]
  | succ k ih => simp [natPow, eval, ih, Nat.pow_succ]

end PublicExpr
end LiveProgram

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LeafBijection
section
/-!
# Matching terminal occurrences to query slots

The terminal word and the query have a label-preserving bijection of positions
exactly when they represent the same multiset. For a query with distinct labels
the bijection is unique.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

/-- An assignment of every terminal occurrence to a distinct query slot with its label. -/
abbrev LeafBijection {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :=
  { e : Fin l.length ≃ Fin m // ∀ i, l.get i = q (e i) }

namespace LeafBijection

private theorem exists_equiv_of_perm {V : Type*} {l r : List V} (h : l.Perm r) :
    ∃ e : Fin l.length ≃ Fin r.length, ∀ i, l.get i = r.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | @cons a l r _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨((finSuccEquiv l.length).trans (Equiv.optionCongr e)).trans
      (finSuccEquiv r.length).symm, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap a b l =>
    let z : Fin (l.length + 2) := 0
    let o : Fin (l.length + 2) := (0 : Fin (l.length + 1)).succ
    refine ⟨Equiv.swap z o, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [show (0 : Fin (l.length + 2)) = z from rfl, Equiv.swap_apply_left]
      rfl
    · rw [show (0 : Fin (l.length + 1)).succ = o from rfl, Equiv.swap_apply_right]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [z]) (fun h => Fin.succ_ne_zero k (Fin.succ_inj.mp h))]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e, he⟩ := ih₁
    obtain ⟨f, hf⟩ := ih₂
    exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

/-- Assignments exist exactly for the multiset of terminals selected by the query. -/
theorem nonempty_iff {V : Type*} {m : ℕ} (l : List V) (q : Fin m → V) :
    Nonempty (LeafBijection l q) ↔
      (l : Multiset V) = (List.ofFn q : Multiset V) := by
  rw [Multiset.coe_eq_coe]
  constructor
  · rintro ⟨⟨e, he⟩⟩
    have hlen : l.length = m := by simpa using Fintype.card_congr e
    subst m
    have h : l.get = q ∘ e := funext he
    have hw : l = List.ofFn (q ∘ e) := (List.ofFn_get l).symm.trans (congrArg List.ofFn h)
    exact (congrArg (fun w => w.Perm (List.ofFn q)) hw).mpr (Equiv.Perm.ofFn_comp_perm e q)
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_of_perm h
    refine ⟨⟨e.trans (finCongr List.length_ofFn), fun i => ?_⟩⟩
    exact (he i).trans (List.get_ofFn q (e i))

/-- Distinct query labels determine the assignment at every terminal occurrence. -/
theorem subsingleton_of_injective {V : Type*} {m : ℕ} (l : List V)
    {q : Fin m → V} (hq : Function.Injective q) : Subsingleton (LeafBijection l q) :=
  ⟨fun a b => Subtype.ext <| Equiv.ext fun i => hq ((a.2 i).symm.trans (b.2 i))⟩

end LeafBijection
end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireTensor
section
/-!
# Multipartite tensors and local restrictions

Finite coefficient arrays implement the restriction preorder of Section 2 of
*VP and VNP differ over every field*. Each party has its own finite basis. A
local restriction independently applies one matrix at each party. The ordinary
sum of arrays in the same bases differs from the direct sum, which uses separate
local coordinate blocks at every party.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

/-- A scalar for every simultaneous choice of one basis index at each party. -/
abbrev Array (k : Type u) {J : Type v} (B : J → Type w) := ((j : J) → B j) → k

/-- A tensor given by its entries in a finite basis at each party. -/
structure Tensor (k : Type u) (J : Type v) where
  /-- The basis-index type for the tensor factor at each party. -/
  Basis : J → Type w
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- The coefficients of the tensor in the specified product basis. -/
  coeff : Array k Basis

attribute [instance] Tensor.finiteBasis

variable {k : Type u} {J : Type v}

/-- Apply a linear map at each party, contracting its old index against the
corresponding column of the matrix. -/
noncomputable def applyLocal [Fintype J] [CommSemiring k] {B : J → Type*} {C : J → Type*}
    [∀ j, Fintype (B j)] (L : ∀ j, C j → B j → k) (T : Array k B) : Array k C := by
  classical exact fun c ↦ ∑ b, (∏ j, L j (c j) (b j)) * T b

/-- The tensor restriction preorder, oriented from supply to demand. -/
def Restricts [Fintype J] [CommSemiring k] (Y : Tensor.{u,v,w} k J) (X : Tensor.{u,v,w'} k J) : Prop :=
  ∃ L : ∀ j, X.Basis j → Y.Basis j → k, applyLocal L Y.coeff = X.coeff

/-- Product with parallel factors regrouped at each party. -/
def tensorProduct [Mul k] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j × U.Basis j
  finiteBasis _ := inferInstance
  coeff p := T.coeff (fun j ↦ (p j).1) * U.coeff (fun j ↦ (p j).2)

/-- The simple unit tensor with singleton bases. -/
def unit [One k] : Tensor.{u,v,w} k J where
  Basis _ := PUnit
  finiteBasis _ := inferInstance
  coeff _ := 1

/-- The all-parties equality tensor. -/
noncomputable def diagonal [Zero k] [One k] (I : Type w) [Fintype I] : Tensor k J where
  Basis _ := I
  finiteBasis _ := inferInstance
  coeff x := by classical exact if ∃ i, ∀ j, x j = i then 1 else 0

/-- The direct sum includes the first array in the left block and the second
array in the right block. The coefficient vanishes on every mixed block. -/
noncomputable def directSum [Fintype J] [CommSemiring k]
    (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j ⊕ U.Basis j
  finiteBasis _ := inferInstance
  coeff := by
    classical
    exact applyLocal (fun _ i b ↦ if i = Sum.inl b then 1 else 0) T.coeff +
      applyLocal (fun _ i b ↦ if i = Sum.inr b then 1 else 0) U.coeff

/-- A wire has one endpoint index at `a`, one at `b`, and trivial factors at
other parties. The proof-indexed functions keep both local factors even when
the two endpoints coincide. -/
noncomputable def wire [Zero k] [One k] (a b : J) (I : Type w) [Fintype I] : Tensor k J where
  Basis j := (j = a → I) × (j = b → I)
  finiteBasis j := by classical exact inferInstance
  coeff x := by classical exact if (x a).1 rfl = (x b).2 rfl then 1 else 0

section Restrictions

variable [Fintype J] [CommSemiring k]

/-- Selecting one old coordinate at each party pulls back the coefficient array. -/
theorem applyLocal_pullback {B C : J → Type*} [∀ j, Fintype (B j)]
    [∀ j, DecidableEq (B j)] (f : ∀ j, C j → B j) (T : Array k B) :
    applyLocal (fun j c b ↦ if f j c = b then 1 else 0) T =
      fun c ↦ T (fun j ↦ f j (c j)) := by
  classical
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

theorem applyLocal_id {B : J → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (T : Array k B) :
    applyLocal (fun _ c b ↦ if c = b then 1 else 0) T = T :=
  applyLocal_pullback (fun _ ↦ id) T

/-- Composing two local restrictions multiplies the matrices at each party. -/
theorem applyLocal_comp {A B C : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (M : ∀ j, C j → B j → k) (L : ∀ j, B j → A j → k) (T : Array k A) :
    applyLocal M (applyLocal L T) =
      applyLocal (fun j c a ↦ ∑ b, M j c b * L j b a) T := by
  classical
  funext c
  simp only [applyLocal, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem Restricts.refl (T : Tensor k J) : Restricts T T := by
  classical
  exact ⟨_, applyLocal_id T.coeff⟩

theorem Restricts.trans {T U V : Tensor k J} (hTU : Restricts T U) (hUV : Restricts U V) :
    Restricts T V := by
  obtain ⟨L, hL⟩ := hTU
  obtain ⟨M, hM⟩ := hUV
  exact ⟨_, (applyLocal_comp M L T.coeff).symm.trans (by rw [hL, hM])⟩

/-- Relabeling the finite bases at every party gives mutual local restrictions. -/
theorem restricts_of_reindex {T U : Tensor k J} (e : ∀ j, U.Basis j ≃ T.Basis j)
    (h : ∀ c, U.coeff c = T.coeff (fun j ↦ e j (c j))) :
    Restricts T U ∧ Restricts U T := by
  classical
  constructor
  · exact ⟨_, (applyLocal_pullback (fun j ↦ e j) T.coeff).trans (funext h).symm⟩
  · refine ⟨_, (applyLocal_pullback (fun j ↦ (e j).symm) U.coeff).trans ?_⟩
    funext b
    simp [h]

end Restrictions

section Products

variable [Fintype J] [CommSemiring k]

/-- Independent restrictions of two tensors combine after the parallel local
factors are regrouped, by taking their Kronecker products at each party. -/
theorem Restricts.tensorProduct {T T' U U' : Tensor k J} (hT : Restricts T T')
    (hU : Restricts U U') : Restricts (tensorProduct T U) (tensorProduct T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  refine ⟨fun j p q ↦ L j p.1 q.1 * M j p.2 q.2, ?_⟩
  funext c
  let f (b : ∀ j, T.Basis j) := (∏ j, L j (c j).1 (b j)) * T.coeff b
  let g (b : ∀ j, U.Basis j) := (∏ j, M j (c j).2 (b j)) * U.coeff b
  change (∑ b : ∀ j, T.Basis j × U.Basis j,
    (∏ j, L j (c j).1 (b j).1 * M j (c j).2 (b j).2) *
      (T.coeff (fun j ↦ (b j).1) * U.coeff (fun j ↦ (b j).2))) =
    T'.coeff (fun j ↦ (c j).1) * U'.coeff (fun j ↦ (c j).2)
  rw [← hL, ← hM]
  change _ = (∑ b, f b) * ∑ b, g b
  calc
    _ = ∑ p : (∀ j, T.Basis j) × (∀ j, U.Basis j), f p.1 * g p.2 := by
      apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J T.Basis U.Basis)
      intro b
      rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
      rfl
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

end Products

section DirectSum
variable [Fintype J] [CommSemiring k]

/-- Coefficients on the first block of the direct sum. -/
theorem directSum_coeff_inl [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inl (x j)) = T.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- Coefficients on the second block of the direct sum. -/
theorem directSum_coeff_inr [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → U.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inr (x j)) = U.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- An entry using the left block at one party and the right block at another is zero. -/
theorem directSum_coeff_mixed (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j ⊕ U.Basis j) {a b : J} {i : T.Basis a} {l : U.Basis b}
    (ha : x a = Sum.inl i) (hb : x b = Sum.inr l) :
    (directSum T U).coeff x = 0 := by
  classical
  have hleft (y : (j : J) → T.Basis j) : ¬ ∀ j, x j = Sum.inl (y j) := by
    intro h
    simpa [hb] using h b
  have hright (y : (j : J) → U.Basis j) : ¬ ∀ j, x j = Sum.inr (y j) := by
    intro h
    simpa [ha] using h a
  simp [directSum, applyLocal, Fintype.prod_boole, hleft, hright]

/-- A local map on a direct sum acts separately on the two blocks, after which
the resulting arrays are added in the ordinary sense. -/
theorem applyLocal_directSum {C : J → Type*} (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k J) (L : ∀ j, C j → (T.Basis j ⊕ U.Basis j) → k) :
    applyLocal L (directSum T U).coeff =
      applyLocal (fun j c b ↦ L j c (.inl b)) T.coeff +
      applyLocal (fun j c b ↦ L j c (.inr b)) U.coeff := by
  classical
  funext c
  simp only [directSum, applyLocal, Pi.add_apply, Fintype.prod_boole, ite_mul,
    one_mul, zero_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro x hx <;>
    simp [← funext_iff]

/-- Merging corresponding coordinates of the two blocks realizes the
ordinary sum as a restriction of the direct sum. -/
theorem directSum_restricts_add {B : J → Type w} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    Restricts (directSum (Tensor.mk B b T) (Tensor.mk B b U)) (Tensor.mk B b (T + U)) := by
  classical
  let L (j : J) (c : B j) (p : B j ⊕ B j) : k := if c = p.elim id id then 1 else 0
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (C := B) (Tensor.mk B b T) (Tensor.mk B b U) L).trans ?_
  change applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) T +
      applyLocal (fun j (c x : B j) ↦ if c = x then 1 else 0) U = T + U
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end DirectSum

/-- Local restrictions on the two summands act independently on the corresponding
blocks at each party. -/
theorem directSum_restricts [Fintype J] [CommSemiring k]
    {T : Tensor k J} {U : Tensor k J} {T' : Tensor k J} {U' : Tensor k J} (hT : Restricts T T') (hU : Restricts U U') :
    Restricts (directSum T U) (directSum T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  let K (j : J) (c : T'.Basis j ⊕ U'.Basis j) (b : T.Basis j ⊕ U.Basis j) : k :=
    match c, b with
    | .inl x, .inl y => L j x y
    | .inr x, .inr y => M j x y
    | _, _ => 0
  refine ⟨K, (applyLocal_directSum (C := fun j ↦ T'.Basis j ⊕ U'.Basis j) T U K).trans ?_⟩
  simp only [directSum, ← hL, ← hM, applyLocal_comp]
  congr 1
  · apply congrArg (fun m ↦ applyLocal m T.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]
  · apply congrArg (fun m ↦ applyLocal m U.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]

section Summand
variable [Fintype J] [CommSemiring k] [Nonempty J]

/-- Projection onto the first coordinate block restricts a direct sum to its first summand. -/
theorem directSum_restricts_left (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (directSum T U) T := by
  classical
  let L (j : J) (c : T.Basis j) : T.Basis j ⊕ U.Basis j → k :=
    Sum.elim (fun b ↦ if c = b then 1 else 0) (fun _ ↦ 0)
  refine ⟨L, (applyLocal_directSum (C := T.Basis) T U L).trans ?_⟩
  change applyLocal (fun j (c x : T.Basis j) ↦ if c = x then 1 else 0) T.coeff +
      applyLocal (fun _ _ _ ↦ 0) U.coeff = T.coeff
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- Projection onto the second coordinate block restricts a direct sum to its second summand. -/
theorem directSum_restricts_right (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (directSum T U) U := by
  classical
  let L (j : J) (c : U.Basis j) : T.Basis j ⊕ U.Basis j → k :=
    Sum.elim (fun _ ↦ 0) (fun b ↦ if c = b then 1 else 0)
  refine ⟨L, (applyLocal_directSum (C := U.Basis) T U L).trans ?_⟩
  change applyLocal (fun _ _ _ ↦ 0) T.coeff +
      applyLocal (fun j (c x : U.Basis j) ↦ if c = x then 1 else 0) U.coeff = U.coeff
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end Summand

/-- Move the factors indexed by `R` to the prescribed parties, grouping all
factors at the same party into one local basis. -/
noncomputable def placedTensor {R : Type*} [Fintype R] (place : R → J) (B : R → Type w)
    [∀ r, Fintype (B r)] (T : Array k B) : Tensor k J where
  Basis j := (r : R) → j = place r → B r
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun r ↦ x (place r) r rfl)

/-- The tensor enforcing equality of the indices at both ends of every edge.
The local basis lists its incoming and outgoing endpoint indices separately. -/
noncomputable def wireNetwork [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] : Tensor k J where
  Basis j := ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)
  finiteBasis _ := by classical exact inferInstance
  coeff x := by classical exact ∏ e, if (x (a e)).1 e rfl = (x (b e)).2 e rfl then 1 else 0

/-- Encode a global assignment of indices to edges as the local half-wire
assignments at a party. This is the point on the diagonal of the wire tensor. -/
def edgeAssignment {E : Type*} (a b : E → J) {I : E → Type w} (x : (e : E) → I e) (j : J) :
    ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e) :=
  ⟨fun e _ ↦ x e, fun e _ ↦ x e⟩

private def endpointEquiv {E : Type*} (a b : E → J) (I : E → Type w) :
    (((e : E) → I e) × ((e : E) → I e)) ≃
      ((j : J) → ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)) where
  toFun xy _ := ⟨fun e _ ↦ xy.1 e, fun e _ ↦ xy.2 e⟩
  invFun x := ⟨fun e ↦ (x (a e)).1 e rfl, fun e ↦ (x (b e)).2 e rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext
    · funext e h
      subst j
      rfl
    · funext e h
      subst j
      rfl

open scoped Classical in
/-- Contraction of the equality network leaves exactly one sum per edge,
including when there are parallel edges or repeated parties. -/
theorem applyLocal_wireNetwork [Fintype J] [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] {C : J → Type*}
    (L : ∀ j, C j → (wireNetwork (k := k) a b I).Basis j → k) (c : (j : J) → C j) :
    applyLocal L (wireNetwork a b I).coeff c =
      ∑ x : (e : E) → I e, ∏ j, L j (c j) (edgeAssignment a b x j) := by
  classical
  unfold applyLocal
  let f := fun z : (j : J) → (wireNetwork (k := k) a b I).Basis j ↦
    (∏ j, L j (c j) (z j)) * (wireNetwork (k := k) a b I).coeff z
  change (∑ z, f z) = _
  calc
    _ = ∑ xy, f (endpointEquiv a b I xy) := ((endpointEquiv a b I).sum_comp f).symm
    _ = _ := ?_
  dsimp only [f]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp [wireNetwork, endpointEquiv, Fintype.prod_boole, ← funext_iff, mul_ite, edgeAssignment]

end WireTensor

namespace WireTensor

variable {k : Type u} {J : Type v} [Fintype J] [Nonempty J]

/-- A nonzero coefficient gives a restriction to the unit tensor. Each party
selects its coordinate, and one party divides by the selected coefficient. -/
theorem restricts_unit_of_ne_zero [Field k] (T : Tensor.{u,v,w} k J) (hT : T.coeff ≠ 0) :
    Restricts T (unit.{u,v,0} (k := k) (J := J)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, T.coeff p ≠ 0 :=
    Classical.not_forall.mp (fun h ↦ hT (funext h))
  let a : J := Classical.choice inferInstance
  let L (j : J) (_ : PUnit) (i : T.Basis j) : k :=
    if i = p j then (if j = a then (T.coeff p)⁻¹ else 1) else 0
  refine ⟨L, ?_⟩
  funext c
  change (∑ b : (j : J) → T.Basis j, (∏ j, L j (c j) (b j)) * T.coeff b) = 1
  rw [Finset.sum_eq_single p]
  · simpa [L, Finset.prod_ite_eq'] using inv_mul_cancel₀ hp
  · intro b _ hbp
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ p j := Classical.not_forall.mp (fun h ↦ hbp (funext h))
    have hprod : (∏ j, L j (c j) (b j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj])
    rw [hprod, zero_mul]
  · simp

/-- The diagonal indexed by all tuples of basis coordinates restricts to
the tensor, giving the product of the local dimensions as a rank bound.
One party contributes the selected coefficient, and all parties check their
component of the tuple. -/
theorem diagonal_restricts_of_card [CommSemiring k] (T : Tensor.{u,v,w} k J) :
    Restricts (diagonal (Fin (∏ j, Fintype.card (T.Basis j)))) T := by
  classical
  let I := Fin (∏ j, Fintype.card (T.Basis j))
  let e : ((j : J) → T.Basis j) ≃ I := Fintype.equivFinOfCardEq Fintype.card_pi
  let a : J := Classical.choice inferInstance
  let L (j : J) (i : T.Basis j) (s : I) : k :=
    if i = e.symm s j then (if j = a then T.coeff (e.symm s) else 1) else 0
  refine ⟨L, ?_⟩
  funext p
  simp only [applyLocal, diagonal]
  rw [Finset.sum_eq_single (fun _ ↦ e p)]
  · simp [L, Finset.prod_ite_eq']
  · intro x _ hx
    split_ifs with hdiag
    · obtain ⟨s, hs⟩ := hdiag
      obtain ⟨j, hj⟩ : ∃ j, p j ≠ e.symm s j := by
        apply Classical.not_forall.mp
        intro he
        have hep : e p = s := by rw [funext he, e.apply_symm_apply]
        exact hx (funext (fun i ↦ (hs i).trans hep.symm))
      have hprod : (∏ j, L j (p j) (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hs j, hj])
      rw [hprod, zero_mul]
    · simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end WireTensor

namespace WireTensor

private theorem nonpos_of_nat_mul_bounded {x C : ℝ} (h : ∀ m : ℕ, (m : ℝ) * x ≤ C) :
    x ≤ 0 := by
  by_contra! hx
  obtain ⟨m, hm⟩ := exists_nat_gt (C / x)
  exact (not_lt_of_ge (h m)) ((div_lt_iff₀ hx).mp hm)

/-- In Section 2.1, the monotonicity and multiplicativity of the value on
integer-dimensional wires force the power law. For each power of `q`, compare
the adjacent powers of two and then apply the same comparison to their images. -/
theorem monotone_dimension_power_law (f : ℕ →* ℝ) (hf : Monotone f) {q : ℕ} (hq : 0 < q) :
    f q = (q : ℝ) ^ (Real.log (f 2) / Real.log 2) := by
  have hf_one (i : ℕ) (hi : 0 < i) : 1 ≤ f i := by
    simpa using hf (show 1 ≤ i from hi)
  have hf_pos (i : ℕ) (hi : 0 < i) : 0 < f i := zero_lt_one.trans_le (hf_one i hi)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 ≤ Real.log (f 2) := Real.log_nonneg (hf_one _ (by decide))
  have hlog {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : Real.log i ≤ Real.log j :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hbounds (m : ℕ) :
      (m : ℝ) * (Real.log (f q) * Real.log 2 - Real.log q * Real.log (f 2)) ≤
          Real.log (f 2) * Real.log 2 ∧
      (m : ℝ) * (Real.log q * Real.log (f 2) - Real.log (f q) * Real.log 2) ≤
          Real.log (f 2) * Real.log 2 := by
    let r := Nat.log 2 (q ^ m)
    have hlo : 2 ^ r ≤ q ^ m := Nat.pow_log_le_self 2 (pow_ne_zero _ hq.ne')
    have hhi : q ^ m ≤ 2 ^ r.succ := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hlo_log := hlog (by positivity) hlo
    have hhi_log := hlog (pow_pos hq _) hhi
    have hlo_image := Real.log_le_log (hf_pos _ (by positivity)) (hf hlo)
    have hhi_image := Real.log_le_log (hf_pos _ (pow_pos hq _)) (hf hhi)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ] at hlo_log hhi_log
    simp only [map_pow, Real.log_pow, Nat.cast_succ] at hlo_image hhi_image
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hhi_image hb.le,
        mul_le_mul_of_nonneg_right hlo_log hd]
    · linarith only [mul_le_mul_of_nonneg_right hlo_image hb.le,
        mul_le_mul_of_nonneg_right hhi_log hd]
  have hcross : Real.log (f q) * Real.log 2 = Real.log q * Real.log (f 2) :=
    le_antisymm (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).1))
      (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).2))
  rw [Real.rpow_def_of_pos (by exact_mod_cast hq), ← Real.exp_log (hf_pos q hq)]
  congr 1
  calc
    Real.log (f q) = (Real.log q * Real.log (f 2)) / Real.log 2 :=
      (eq_div_iff hb.ne').mpr hcross
    _ = _ := by ring


section WireArithmetic

variable {k : Type u} {J : Type v}

section Wires

variable [Fintype J] [CommSemiring k]

/-- Swapping the endpoints of a wire permutes the local bases. -/
theorem wire_swap (a b : J) (I : Type*) [Fintype I] :
    Restricts (wire (k := k) a b I) (wire b a I) ∧
      Restricts (wire (k := k) b a I) (wire a b I) := by
  classical
  apply restricts_of_reindex (fun _ ↦ Equiv.prodComm _ _)
  intro z
  change (if (z b).1 rfl = (z a).2 rfl then (1 : k) else 0) =
    if (z a).2 rfl = (z b).1 rfl then 1 else 0
  rw [@eq_comm _ ((z b).1 rfl) ((z a).2 rfl)]

/-- A wire on a smaller index set is obtained by coordinate selection at its endpoints. -/
theorem wire_restricts_of_embedding (a b : J) {I K : Type*} [Fintype I] [Fintype K]
    (e : I ↪ K) : Restricts (wire (k := k) a b K) (wire a b I) := by
  classical
  let f (j : J) (z : (j = a → I) × (j = b → I)) :
      (j = a → K) × (j = b → K) := (e ∘ z.1, e ∘ z.2)
  refine ⟨_, (applyLocal_pullback f (wire (k := k) a b K).coeff).trans ?_⟩
  funext z
  simp [wire, f]

theorem wire_restricts_of_le (a b : J) {m n : ℕ} (h : m ≤ n) :
    Restricts (wire (k := k) a b (Fin n)) (wire a b (Fin m)) :=
  wire_restricts_of_embedding a b (Fin.castLEEmb h)

/-- The two coordinate components of an ordered pair give the two parallel wires. -/
theorem wire_tensorProduct (a b : J) (I K : Type*) [Fintype I] [Fintype K] :
    Restricts (wire (k := k) a b (I × K)) (tensorProduct (wire a b I) (wire a b K)) ∧
      Restricts (tensorProduct (wire (k := k) a b I) (wire a b K)) (wire a b (I × K)) := by
  classical
  let e (j : J) :
      ((j = a → I) × (j = b → I)) × ((j = a → K) × (j = b → K)) ≃
        ((j = a → I × K) × (j = b → I × K)) :=
    { toFun := fun z ↦ (fun h ↦ (z.1.1 h, z.2.1 h), fun h ↦ (z.1.2 h, z.2.2 h))
      invFun := fun z ↦ ((fun h ↦ (z.1 h).1, fun h ↦ (z.2 h).1),
                         (fun h ↦ (z.1 h).2, fun h ↦ (z.2 h).2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro z
  have he : (e a (z a)).1 rfl = (e b (z b)).2 rfl ↔
      (z a).1.1 rfl = (z b).1.2 rfl ∧ (z a).2.1 rfl = (z b).2.2 rfl :=
    Prod.mk.injEq _ _ _ _ |>.to_iff
  simp only [wire, tensorProduct]
  split_ifs <;> simp_all <;> contradiction

/-- Sending each copy of the unit to the matching pair of endpoint basis
vectors produces a wire of the same dimension. -/
theorem diagonal_restricts_wire (a b : J) (I : Type*) [Fintype I] :
    Restricts (diagonal (k := k) I) (wire a b I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = b → I)) (i : I) : k :=
    if (∀ h, z.1 h = i) ∧ (∀ h, z.2 h = i) then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  simp only [applyLocal, diagonal, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single (fun _ ↦ (z a).1 rfl)]
  · have he : (∀ j, (∀ h : j = a, (z j).1 h = (z a).1 rfl) ∧
                (∀ h : j = b, (z j).2 h = (z a).1 rfl)) ↔ (z a).1 rfl = (z b).2 rfl := by
      constructor
      · exact fun h ↦ ((h b).2 rfl).symm
      · intro h j
        exact ⟨by rintro rfl; rfl, by rintro rfl; exact h.symm⟩
    have hc : ∃ i : I, ∀ _ : J, (z a).1 rfl = i := ⟨_, fun _ ↦ rfl⟩
    simp only [hc, ite_true, mul_one, he]
  · intro x _ hx
    split_ifs with hloc hdiag
    · obtain ⟨i, hi⟩ := hdiag
      exact False.elim (hx (funext (fun j ↦ (hi j).trans ((hi a).symm.trans ((hloc a).1 rfl).symm))))
    all_goals simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Wires

section UnitWires

variable [Fintype J] [CommSemiring k]

/-- A one-dimensional wire is the simple unit, including when its endpoints coincide. -/
theorem wire_one (a b : J) :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a b (Fin 1)) ∧
      Restricts (wire (k := k) a b (Fin 1)) unit.{u,v,0} := by
  classical
  let (j : J) : Unique ((j = a → Fin 1) × (j = b → Fin 1)) :=
    uniqueOfSubsingleton (fun _ ↦ 0, fun _ ↦ 0)
  apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((j = a → Fin 1) × (j = b → Fin 1)))
  intro z
  simp [wire, unit, Subsingleton.elim ((z a).1 rfl) ((z b).2 rfl)]

/-- A loop carries both endpoint indices at a single party, so its Kronecker
delta can be created by a linear map from that party's one-dimensional leg. -/
theorem unit_restricts_loop (a : J) (I : Type*) [Fintype I] :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a a I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = a → I)) (_ : PUnit) : k :=
    if ∀ h, z.1 h = z.2 h then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  have he : (∀ j, ∀ h : j = a, (z j).1 h = (z j).2 h) ↔ (z a).1 rfl = (z a).2 rfl :=
    ⟨fun h ↦ h a rfl, fun h _ eq ↦ by subst eq; exact h⟩
  change (∑ x : J → PUnit, (∏ j, L j (z j) (x j)) * 1) = _
  rw [Fintype.sum_unique]
  simp [wire, L, Fintype.prod_boole, he]

end UnitWires

/-- Contracting the common endpoint of two wires produces the wire between
their outside endpoints. This works even when some of the three parties coincide. -/
theorem restricts_wire_triangle [Fintype J] [CommSemiring k] (a b c : J)
    (I : Type w) [Fintype I] :
    Restricts (tensorProduct (wire (k := k) a b I) (wire b c I)) (wire a c I) := by
  classical
  let ok (j : J) (z : (wire (k := k) a c I).Basis j)
      (y : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) : Prop :=
    (∀ h : j = a, z.1 h = y.1.1 h) ∧ (∀ h : j = b, y.1.2 h = y.2.1 h) ∧
      (∀ h : j = c, z.2 h = y.2.2 h)
  refine ⟨fun j z y ↦ if ok j z y then 1 else 0, ?_⟩
  funext z
  let y₀ (j : J) : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j :=
    ((fun _ ↦ (z a).1 rfl, fun _ ↦ (z a).1 rfl),
     (fun _ ↦ (z c).2 rfl, fun _ ↦ (z c).2 rfl))
  have hok : (∀ j, ok j (z j) (y₀ j)) ↔ (z a).1 rfl = (z c).2 rfl := by
    refine ⟨fun h ↦ (h b).2.1 rfl, fun h j ↦ ⟨?_, ?_, ?_⟩⟩
    · rintro rfl
      rfl
    · rintro rfl
      exact h
    · rintro rfl
      rfl
  have uniqueY (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j)
      (h : ∀ j, ok j (z j) (y j))
      (hl : (y a).1.1 rfl = (y b).1.2 rfl) (hr : (y b).2.1 rfl = (y c).2.2 rfl) :
      y = y₀ := by
    funext j
    apply Prod.ext
    · apply Prod.ext
      · funext hj
        subst j
        exact ((h a).1 rfl).symm
      · funext hj
        subst j
        exact hl.symm.trans ((h a).1 rfl).symm
    · apply Prod.ext
      · funext hj
        subst j
        exact hr.trans ((h c).2.2 rfl).symm
      · funext hj
        subst j
        exact ((h c).2.2 rfl).symm
  have product (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) :
      (∏ j, if ok j (z j) (y j) then (1 : k) else 0) =
        if ∀ j, ok j (z j) (y j) then 1 else 0 := Fintype.prod_boole (p := fun j ↦ ok j (z j) (y j))
  rw [applyLocal, Finset.sum_eq_single y₀]
  · rw [product, if_congr hok (rfl : (1 : k) = 1) (rfl : (0 : k) = 0)]
    simp [tensorProduct, wire, y₀]
  · intro y _ hy
    rw [product]
    simp only [tensorProduct, wire]
    split_ifs with h hl hr <;> simp only [zero_mul, mul_zero, one_mul]
    exact (hy (uniqueY y h hl hr)).elim
  · simp

end WireArithmetic

end WireTensor


universe z

namespace WireTensor

variable {k J R : Type*} [CommSemiring k] [Fintype J] [Fintype R]

/-- The extra edge in `Option R` carries the factorization index. -/
def cutBasis (B : R → Type z) (K : Type z) : Option R → Type z
  | none => K
  | some r => B r

instance cutBasisFintype (B : R → Type z) (K : Type z) [∀ r, Fintype (B r)] [Fintype K]
    (e : Option R) : Fintype (cutBasis B K e) := by
  cases e with
  | none => exact inferInstanceAs (Fintype K)
  | some r => exact inferInstanceAs (Fintype (B r))

/-- The terminals feed into the center on their own side. The remaining edge
carries the common matrix-factorization index from the first center to the second. -/
def cutSource (place : R → J) (center : Bool → J) : Option R → J
  | none => center false
  | some r => place r

/-- Send each routed wire to the center on its selected side of the cut, and the auxiliary wire
to the true-side center. -/
def cutTarget (side : R → Bool) (center : Bool → J) : Option R → J
  | none => center true
  | some r => center (side r)

private theorem prod_at [DecidableEq J] (a : J) (f : ∀ j, j = a → k) :
    ∏ j, (if h : j = a then f j h else 1) = f a rfl := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private def cutBasisEquiv (B : R → Type z) (K : Type z) :
    K × ((r : R) → B r) ≃ ((e : Option R) → cutBasis B K e) where
  toFun p | none => p.1 | some r => p.2 r
  invFun x := (x none, fun r ↦ x (some r))
  left_inv _ := rfl
  right_inv x := by funext e; cases e <;> rfl

open scoped Classical in
/-- Any matrix factorization across a cut of the terminal roles can be realized
by terminal-to-center wires plus a rank wire between the two centers. Roles and
centers may coincide as parties. Used for both shifted cuts in Lemma 3.2. -/
theorem cutFactorization_restricts (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type z) [∀ r, Fintype (B r)] (K : Type z) [Fintype K]
    (F : ((r : R) → side r = false → B r) → K → k)
    (G : ((r : R) → side r = true → B r) → K → k) :
    Restricts (wireNetwork (cutSource place center) (cutTarget side center) (cutBasis B K))
      (placedTensor place B (fun x ↦ ∑ z, F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z)) := by
  classical
  let _ : DecidableEq (Option R) := Classical.decEq _
  let a := cutSource place center
  let b := cutTarget side center
  let I := cutBasis B K
  let L (j : J) (u : (r : R) → j = place r → B r)
      (w : (wireNetwork (k := k) a b I).Basis j) : k :=
    (∏ r, if h : j = place r then (if u r h = w.1 (some r) h then (1 : k) else 0) else 1) *
    (if h : j = center false then
      F (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.1 none h) else 1) *
    (if h : j = center true then
      G (fun r hr ↦ w.2 (some r) (h.trans (congrArg center hr).symm)) (w.2 none h) else 1)
  refine ⟨L, ?_⟩
  funext u
  refine (applyLocal_wireNetwork a b I L u).trans ?_
  let f := fun x : (e : Option R) → I e ↦ ∏ j, L j (u j) (edgeAssignment a b x j)
  change (∑ x, f x) = _
  calc
    _ = ∑ p, f (cutBasisEquiv B K p) := ((cutBasisEquiv B K).sum_comp f).symm
    _ = _ := ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  let out := fun r ↦ u (place r) r rfl
  have hp (x : (r : R) → B r) : f (cutBasisEquiv B K (z, x)) =
      (if out = x then 1 else 0) * F (fun r _ ↦ x r) z * G (fun r _ ↦ x r) z := by
    dsimp only [f, L, edgeAssignment, cutBasisEquiv, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]
    simp_rw [prod_at]
    simp [Fintype.prod_boole, out, ← funext_iff]
  change (∑ x, f (cutBasisEquiv B K (z, x))) = _
  simp_rw [hp]
  simp [ite_mul, out]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireSpectrum
section
/-!
# Spectral points on finite multipartite tensors

A spectral point of Section 2 of *VP and VNP differ over every field* is a
nonnegative, normalized, additive and multiplicative function that is monotone
under local linear restriction. This presentation uses coefficient arrays and
derives invariance under mutual restrictions from monotonicity.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor

/-- A spectral point on finite multipartite tensors over `k`. -/
structure SpectralPoint (k : Type u) (J : Type v) [Field k] [Fintype J] where
  /-- The nonnegative real value assigned to each tensor by this point of the asymptotic
  spectrum. -/
  value : Tensor.{u,v,0} k J → ℝ≥0
  monotone {Y X} : Restricts Y X → value X ≤ value Y
  value_unit : value unit = 1
  value_zero (T) : T.coeff = 0 → value T = 0
  value_directSum (T U) : value (directSum T U) = value T + value U
  value_tensorProduct (T U) : value (tensorProduct T U) = value T * value U

section Diagonals

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- A bijection of labels gives mutual restrictions between the diagonals. -/
theorem diagonal_reindex_mutual {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    Restricts (diagonal (k := k) (J := J) I) (diagonal K) ∧
      Restricts (diagonal (k := k) (J := J) K) (diagonal I) := by
  apply restricts_of_reindex (fun _ ↦ e.symm)
  intro x
  change J → K at x
  have h : (∃ i : K, ∀ j, x j = i) ↔ (∃ i : I, ∀ j, e.symm (x j) = i) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, fun j ↦ congrArg e.symm (hi j)⟩
    · rintro ⟨i, hi⟩
      exact ⟨e i, fun j ↦ (e.apply_symm_apply (x j)).symm.trans (congrArg e (hi j))⟩
  simp only [diagonal]
  split_ifs <;> tauto

private theorem diagonal_sum_coeff [Nonempty J] {I K : Type} [Fintype I] [Fintype K]
    (x : J → I ⊕ K) :
    (directSum (diagonal I) (diagonal K)).coeff x = (diagonal (k := k) (I ⊕ K)).coeff x := by
  classical
  by_cases h : ∃ i, ∀ j, x j = i
  · obtain ⟨i | i, hi⟩ := h
    · have hx : x = fun _ ↦ Sum.inl i := funext hi
      rw [hx]
      exact (directSum_coeff_inl (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
    · have hx : x = fun _ ↦ Sum.inr i := funext hi
      rw [hx]
      exact (directSum_coeff_inr (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
  · simp only [directSum, Pi.add_apply, applyLocal, diagonal, Fintype.prod_boole, h, ↓reduceIte]
    calc
      _ = (0 : k) + 0 := by
        apply congrArg₂ (· + ·)
        all_goals
          apply Finset.sum_eq_zero
          intro y _
          split_ifs with hy ha
          · obtain ⟨a, ha⟩ := ha
            exact False.elim (h ⟨_, fun j ↦ by rw [hy j, ha j]⟩)
          all_goals simp
      _ = _ := by simp

/-- The diagonal on a disjoint union and the direct sum of the diagonals have
the same coefficients in the sum basis. -/
theorem diagonal_sum_mutual [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    Restricts (diagonal (k := k) (J := J) (I ⊕ K)) (directSum (diagonal I) (diagonal K)) ∧
      Restricts (directSum (diagonal (k := k) (J := J) I) (diagonal K)) (diagonal (I ⊕ K)) :=
  restricts_of_reindex (fun _ ↦ Equiv.refl _) diagonal_sum_coeff

/-- A one-dimensional diagonal is mutually restrictable with the unit. -/
theorem diagonal_unit_mutual :
    Restricts (diagonal (k := k) (J := J) (Fin 1)) unit.{u,v,0} ∧
      Restricts (unit.{u,v,0} (k := k) (J := J)) (diagonal (Fin 1)) := by
  apply restricts_of_reindex (fun _ ↦ Equiv.ofUnique PUnit (Fin 1))
  intro x
  have h : ∃ i : Fin 1, ∀ j : J, Equiv.ofUnique PUnit (Fin 1) (x j) = i :=
    ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  simp only [unit, diagonal]
  split_ifs <;> tauto

end Diagonals

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Mutual restrictions give equal spectral values. -/
theorem value_eq_of_mutual {T U : Tensor.{u,v,0} k J} (h : Restricts T U ∧ Restricts U T) :
    F.value T = F.value U := le_antisymm (F.monotone h.2) (F.monotone h.1)

/-- Ordinary addition of arrays in common bases is subadditive at a spectral point. -/
theorem value_add_le {B : J → Type} [b : ∀ j, Fintype (B j)] (T U : Array k B) :
    F.value (.mk B b (T + U)) ≤ F.value (.mk B b T) + F.value (.mk B b U) :=
  (F.monotone (directSum_restricts_add T U)).trans_eq (F.value_directSum _ _)

/-- The unit restriction bounds each nonzero tensor's spectral value from below. -/
theorem one_le_value [Nonempty J] (T : Tensor.{u,v,0} k J) (hT : T.coeff ≠ 0) :
    1 ≤ F.value T := F.value_unit.symm.le.trans (F.monotone (restricts_unit_of_ne_zero T hT))


/-- Subadditivity for finite ordinary sums in common bases. -/
theorem value_sum_le {B : J → Type} [b : ∀ j, Fintype (B j)] {ι : Type*}
    (s : Finset ι) (T : ι → Array k B) :
    F.value (.mk B b (∑ i ∈ s, T i)) ≤ ∑ i ∈ s, F.value (.mk B b (T i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (F.value_zero _ rfl).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (F.value_add_le _ _).trans (add_le_add_right ih _)

/-- Changing the finite index set of a diagonal by a bijection preserves its value. -/
theorem value_diagonal_congr {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (diagonal I) = F.value (diagonal K) :=
  F.value_eq_of_mutual (diagonal_reindex_mutual e)

/-- The diagonal indexed by a disjoint union is the direct sum of its two diagonals. -/
theorem value_diagonal_sum [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    F.value (diagonal (I ⊕ K)) = F.value (diagonal I) + F.value (diagonal K) :=
  (F.value_eq_of_mutual (diagonal_sum_mutual I K)).trans (F.value_directSum _ _)

private theorem value_diagonal_one : F.value (diagonal (Fin 1)) = 1 :=
  (F.value_eq_of_mutual diagonal_unit_mutual).trans F.value_unit

/-- Every spectral point has value `n` on the `n`-dimensional all-parties diagonal. -/
theorem value_diagonal_fin [Nonempty J] (n : ℕ) : F.value (diagonal (Fin n)) = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    apply F.value_zero
    funext x
    simp [diagonal]
  | succ n ih =>
    calc
      F.value (diagonal (Fin (n + 1))) = F.value (diagonal (Fin n ⊕ Fin 1)) :=
        (F.value_diagonal_congr finSumFinEquiv).symm
      _ = F.value (diagonal (Fin n)) + F.value (diagonal (Fin 1)) := F.value_diagonal_sum _ _
      _ = _ := by rw [ih, F.value_diagonal_one, Nat.cast_succ]

/-- The diagonal value counts its finite index set. -/
theorem value_diagonal [Nonempty J] (I : Type) [Fintype I] :
    F.value (diagonal I) = Fintype.card I :=
  (F.value_diagonal_congr (Fintype.equivFin I)).trans (F.value_diagonal_fin _)

/-- The coordinate rank bound controls the spectral value of every tensor. -/
theorem value_le_basis_product [Nonempty J] (T : Tensor.{u,v,0} k J) :
    F.value T ≤ (∏ j, Fintype.card (T.Basis j) : ℕ) :=
  (F.monotone (diagonal_restricts_of_card T)).trans_eq (F.value_diagonal_fin _)

end SpectralPoint


variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- Product of a finite family of tensors, regrouping all factors at each party. -/
noncomputable def tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    Tensor.{u,v,0} k J where
  Basis j := (e : E) → (T e).Basis j
  finiteBasis _ := by classical exact inferInstance
  coeff x := ∏ e, (T e).coeff (fun j ↦ x j e)

namespace SpectralPoint

variable (F : SpectralPoint k J)

private theorem value_finProduct (n : ℕ) (T : Fin n → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ i, F.value (T i) := by
  classical
  induction n with
  | zero =>
    have h : Restricts unit (tensorFamilyProduct T) ∧ Restricts (tensorFamilyProduct T) unit := by
      apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((i : Fin 0) → (T i).Basis j))
      intro c
      simp [tensorFamilyProduct, unit]
    simpa using (F.value_eq_of_mutual h).symm.trans F.value_unit
  | succ n ih =>
    let rest := tensorFamilyProduct (fun i : Fin n ↦ T i.succ)
    have h : Restricts (tensorProduct (T 0) rest) (tensorFamilyProduct T) ∧
        Restricts (tensorFamilyProduct T) (tensorProduct (T 0) rest) := by
      apply restricts_of_reindex (fun j ↦ (Fin.consEquiv (fun i ↦ (T i).Basis j)).symm)
      intro c
      change (∏ e, (T e).coeff (fun j ↦ c j e)) = _
      rw [Fin.prod_univ_succ]
      rfl
    rw [← F.value_eq_of_mutual h, F.value_tensorProduct, Fin.prod_univ_succ]
    exact congrArg (F.value (T 0) * ·) (ih _)

/-- Finite multiplicativity, including the empty product. -/
theorem value_tensorFamilyProduct {E : Type} [Fintype E] (T : E → Tensor.{u,v,0} k J) :
    F.value (tensorFamilyProduct T) = ∏ e, F.value (T e) := by
  classical
  let e := (Fintype.equivFin E).symm
  let Ts (i : Fin (Fintype.card E)) := T (e i)
  have h : Restricts (tensorFamilyProduct Ts) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (tensorFamilyProduct Ts) := by
    apply restricts_of_reindex (fun j ↦ (Equiv.piCongrLeft (fun i ↦ (T i).Basis j) e).symm)
    intro c
    change (∏ i, (T i).coeff (fun j ↦ c j i)) = _
    rw [← e.prod_comp (fun i ↦ (T i).coeff (fun j ↦ c j i))]
    rfl
  rw [← F.value_eq_of_mutual h, value_finProduct]
  exact e.prod_comp (fun i ↦ F.value (T i))

/-- The value of an equality-wire network is the product of the values of its individual
edges, even if endpoints repeat or different wires have different index types. -/
theorem value_wireNetwork {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] : F.value (wireNetwork a b I) =
      ∏ e, F.value (wire (a e) (b e) (I e)) := by
  classical
  let T (e : E) : Tensor k J := wire (a e) (b e) (I e)
  have h : Restricts (wireNetwork a b I) (tensorFamilyProduct T) ∧
      Restricts (tensorFamilyProduct T) (wireNetwork a b I) := by
    apply restricts_of_reindex (fun j ↦ Equiv.arrowProdEquivProdArrow E
      (fun e ↦ j = a e → I e) (fun e ↦ j = b e → I e))
    intro c
    rfl
  exact (F.value_eq_of_mutual h).trans (F.value_tensorFamilyProduct T)

end SpectralPoint

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Equal wire index cardinalities give equal spectral values. -/
theorem value_wire_equiv (a b : J) {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (wire a b I) = F.value (wire a b K) :=
  F.value_eq_of_mutual ⟨wire_restricts_of_embedding _ _ e.symm.toEmbedding,
    wire_restricts_of_embedding _ _ e.toEmbedding⟩

/-- The spectral value of a wire as a multiplicative function of its dimension. -/
noncomputable def wireDimension (a b : J) : ℕ →* ℝ where
  toFun q := F.value (wire a b (Fin q))
  map_one' := by
    exact_mod_cast (F.value_eq_of_mutual (wire_one a b)).symm.trans F.value_unit
  map_mul' m n := by
    have h := F.value_wire_equiv a b (finProdFinEquiv (m := m) (n := n))
    rw [F.value_eq_of_mutual (wire_tensorProduct a b (Fin m) (Fin n)),
      F.value_tensorProduct] at h
    exact_mod_cast h.symm

theorem wireDimension_monotone (a b : J) : Monotone (F.wireDimension a b) :=
  fun _ _ h ↦ NNReal.coe_le_coe.mpr (F.monotone (wire_restricts_of_le a b h))

theorem one_le_wireDimension (a b : J) {q : ℕ} (hq : 0 < q) : 1 ≤ F.wireDimension a b q := by
  simpa using F.wireDimension_monotone a b (show 1 ≤ q from hq)

/-- Base-two logarithm of the two-dimensional wire value, as in Section 2.1. -/
noncomputable def wireDistance (a b : J) : ℝ :=
  Real.log (F.wireDimension a b 2) / Real.log 2

theorem wireDistance_nonneg (a b : J) : 0 ≤ F.wireDistance a b :=
  div_nonneg (Real.log_nonneg (F.one_le_wireDimension a b (by decide))) (Real.log_pos (by norm_num)).le

theorem wireDistance_self (a : J) : F.wireDistance a a = 0 := by
  have hle := (F.monotone (unit_restricts_loop a (Fin 2))).trans_eq F.value_unit
  have heq := le_antisymm (show F.wireDimension a a 2 ≤ 1 by exact_mod_cast hle)
    (F.one_le_wireDimension a a (by decide))
  simp [wireDistance, heq]

theorem wireDistance_comm (a b : J) : F.wireDistance a b = F.wireDistance b a := by
  exact congrArg (fun x : ℝ≥0 ↦ Real.log x / Real.log 2)
    (F.value_eq_of_mutual (wire_swap a b (Fin 2)))

theorem wireDistance_triangle (a b c : J) :
    F.wireDistance a c ≤ F.wireDistance a b + F.wireDistance b c := by
  have h := F.monotone (restricts_wire_triangle a b c (Fin 2))
  rw [F.value_tensorProduct] at h
  have hval : F.wireDimension a c 2 ≤ F.wireDimension a b 2 * F.wireDimension b c 2 := by
    exact_mod_cast h
  have hp (i j : J) : 0 < F.wireDimension i j 2 := zero_lt_one.trans_le
    (F.one_le_wireDimension i j (by decide))
  have hlog := Real.log_le_log (hp a c) hval
  rw [Real.log_mul (hp a b).ne' (hp b c).ne'] at hlog
  simpa only [wireDistance, ← add_div] using
    div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- The wire pseudometric induced by a spectral point on the party set. -/
@[instance_reducible] noncomputable def wirePseudoMetric : PseudoMetricSpace J where
  dist := F.wireDistance
  dist_self := F.wireDistance_self
  dist_comm := F.wireDistance_comm
  dist_triangle := F.wireDistance_triangle

theorem wireDistance_le_one (a b : J) : F.wireDistance a b ≤ 1 := by
  have : Nonempty J := ⟨a⟩
  have h := (F.monotone (diagonal_restricts_wire a b (Fin 2))).trans_eq (F.value_diagonal_fin 2)
  have hle : F.wireDimension a b 2 ≤ 2 := by exact_mod_cast h
  have hp := zero_lt_one.trans_le (F.one_le_wireDimension a b (by decide : 0 < 2))
  exact (div_le_one (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr (Real.log_le_log hp hle)

/-- Every positive-dimensional wire follows the same power law at this spectral point. -/
theorem value_wire_eq_rpow (a b : J) {q : ℕ} (hq : 0 < q) :
    (F.value (wire a b (Fin q)) : ℝ) = (q : ℝ) ^ F.wireDistance a b :=
  monotone_dimension_power_law (F.wireDimension a b) (F.wireDimension_monotone a b) hq

/-- The spectral value of a matrix factorization is bounded by the product of the
wire values between terminals and centers and the wire between centers. -/
theorem value_cutFactorization_le {R : Type} [Fintype R]
    (place : R → J) (side : R → Bool) (center : Bool → J)
    (B : R → Type) [∀ r, Fintype (B r)] (K : Type) [Fintype K]
    (L : ((r : R) → side r = false → B r) → K → k)
    (M : ((r : R) → side r = true → B r) → K → k) :
    F.value (placedTensor place B (fun x ↦ ∑ z, L (fun r _ ↦ x r) z * M (fun r _ ↦ x r) z)) ≤
      F.value (wire (center false) (center true) K) *
        ∏ r, F.value (wire (place r) (center (side r)) (B r)) := by
  have h := F.monotone (cutFactorization_restricts place side center B K L M)
  rw [F.value_wireNetwork, Fintype.prod_option] at h
  exact h


/-- Each edge contributes its index cardinality raised to the distance between
its endpoints. This includes parallel edges and loops. -/
theorem value_wireNetwork_eq_prod_rpow {E : Type} [Fintype E] (a b : E → J) (I : E → Type)
    [∀ e, Fintype (I e)] (hI : ∀ e, 0 < Fintype.card (I e)) :
    (F.value (wireNetwork a b I) : ℝ) =
      ∏ e, (Fintype.card (I e) : ℝ) ^ F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork, NNReal.coe_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [F.value_wire_equiv _ _ (Fintype.equivFin (I e))]
  exact F.value_wire_eq_rpow _ _ (hI e)

/-- The value of binary wires with varying bit widths, as used in Section 6. -/
theorem value_binary_wireNetwork {E : Type} [Fintype E] (a b : E → J) (width : E → ℕ) :
    (F.value (wireNetwork a b (fun e ↦ Fin (2 ^ width e))) : ℝ) =
      (2 : ℝ) ^ ∑ e, (width e : ℝ) * F.wireDistance (a e) (b e) := by
  rw [F.value_wireNetwork_eq_prod_rpow _ _ _ (fun e ↦ by simp)]
  rw [Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- The base-two logarithm of a binary wire network's spectral value is the
sum of edge widths weighted by wire distances. -/
theorem log2_value_binary_wireNetwork {E : Type} [Fintype E] (a b : E → J) (width : E → ℕ) :
    Real.log (F.value (wireNetwork a b (fun e ↦ Fin (2 ^ width e)))) / Real.log 2 =
      ∑ e, (width e : ℝ) * F.wireDistance (a e) (b e) := by
  rw [F.value_binary_wireNetwork, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StarTensor
section
/-!
# Adding a center to a tensor

In the star construction of Theorem 2.4, the added party holds one end of
every wire. Its product basis is indexed by the full tuple of leaf indices.
A covector at the center can therefore specify the entries of an arbitrary
old-party tensor independently.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- Extend an old tuple of indices by an index for the additional party. -/
def withCenter {B : Option J → Type w} (c : B none) (x : (j : J) → B (some j)) :
    (t : Option J) → B t
  | none => c
  | some j => x j

/-- Embed an old tensor by using a one-dimensional factor at the center. -/
def embedOld (T : Tensor.{u,v,w} k J) : Tensor.{u,v,w} k (Option J) where
  Basis
    | none => PUnit
    | some j => T.Basis j
  finiteBasis
    | none => inferInstance
    | some j => T.finiteBasis j
  coeff x := T.coeff (fun j ↦ x (some j))

/-- Evaluate a covector on the center leg while keeping all the old legs. -/
def contractCenter [CommSemiring k] (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (some j)
  finiteBasis j := T.finiteBasis (some j)
  coeff x := ∑ c, ξ c * T.coeff (withCenter c x)

/-- The basis of a star of wires. The center stores a tuple and leaf `j`
stores only its component at `j`. -/
def starBasis (I : J → Type v) : Option J → Type v
  | none => (j : J) → I j
  | some j => I j

/-- Equality wires from the center to every old party, in their product basis. -/
noncomputable def starTensor [Fintype J] [Zero k] [One k]
    (I : J → Type v) [∀ j, Fintype (I j)] : Tensor k (Option J) where
  Basis := starBasis I
  finiteBasis
    | none => by classical exact Pi.instFintype
    | some j => inferInstanceAs (Fintype (I j))
  coeff x := by
    classical exact if x none = fun j ↦ x (some j) then 1 else 0

/-- A single unrestricted covector on the center of the star realizes any
coefficient array in the indicated local dimensions. -/
theorem contractCenter_starTensor [Fintype J] [CommSemiring k]
    (I : J → Type v) [b : ∀ j, Fintype (I j)] (T : Array k I) :
    contractCenter (starTensor I) T = Tensor.mk I b T := by
  classical
  unfold contractCenter
  dsimp only [starTensor, starBasis, withCenter]
  congr 1
  funext x
  rw [Finset.sum_eq_single x]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- A tensor power with its copies indexed by `Fin n` and their local legs
grouped at each party. -/
def tensorPowerFin [CommMonoid k] (n : ℕ) (T : Tensor.{u,v,w} k J) :
    Tensor.{u,v,w} k J where
  Basis j := Fin n → T.Basis j
  finiteBasis j := inferInstanceAs (Fintype (Fin n → T.Basis j))
  coeff x := ∏ a, T.coeff (fun j ↦ x j a)


private def starNetworkBasisEquiv (I : J → Type v) (t : Option J) :
    starBasis I t ≃ (((j : J) → t = none → I j) × ((j : J) → t = some j → I j)) :=
  match t with
  | none =>
    { toFun := fun c ↦ ⟨fun j _ ↦ c j, fun _ h ↦ nomatch h⟩
      invFun := fun x j ↦ x.1 j rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        apply Prod.ext
        · rfl
        · funext j h; exact nomatch h }
  | some i =>
    { toFun := fun c ↦ ⟨(fun _ h ↦ nomatch h), fun j h ↦ cast (congrArg I (Option.some.inj h)) c⟩
      invFun := fun x ↦ x.2 i rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by
        apply Prod.ext
        · funext j h; exact nomatch h
        · funext j h
          obtain rfl := Option.some.inj h
          rfl }

/-- The tuple-indexed star is the wire network joining the center to each
leaf, up to invertible local changes of basis. -/
theorem starTensor_wireNetwork [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] :
    Restricts (wireNetwork (k := k) (fun _ ↦ none) some I) (starTensor I) ∧
    Restricts (starTensor I) (wireNetwork (k := k) (fun _ ↦ none) some I) := by
  classical
  apply restricts_of_reindex (starNetworkBasisEquiv I)
  intro x
  simp only [starTensor, wireNetwork, Fintype.prod_boole]
  congr 1
  apply propext
  change (x none = fun j ↦ x (some j)) ↔ ∀ j : J, x none j = x (some j)
  exact funext_iff

private def starProductBasisEquiv (I K : J → Type v) (t : Option J) :
    starBasis (fun j ↦ I j × K j) t ≃ (starBasis I t × starBasis K t) :=
  match t with
  | none => Equiv.arrowProdEquivProdArrow J I K
  | some _ => Equiv.refl _

private theorem indicator_eq_product [MulZeroOneClass k] {P Q R : Prop}
    [Decidable P] [Decidable Q] [Decidable R] (h : P ↔ Q ∧ R) :
    (if P then (1 : k) else 0) = (if Q then 1 else 0) * (if R then 1 else 0) := by
  split_ifs <;> simp_all

/-- Multiplying two stars independently combines their two sets of wire
indices at each leaf and at the center. -/
theorem starTensor_tensorProduct [Fintype J] [CommSemiring k]
    (I K : J → Type v) [∀ j, Fintype (I j)] [∀ j, Fintype (K j)] :
    Restricts (tensorProduct (starTensor (k := k) I) (starTensor K))
      (starTensor (fun j ↦ I j × K j)) ∧
    Restricts (starTensor (k := k) (fun j ↦ I j × K j))
      (tensorProduct (starTensor I) (starTensor K)) := by
  classical
  apply restricts_of_reindex (starProductBasisEquiv I K)
  intro x
  let f : (j : J) → I j × K j := x none
  let g : (j : J) → I j × K j := fun j ↦ x (some j)
  let e := Equiv.arrowProdEquivProdArrow J I K
  have he : f = g ↔ (e f).1 = (e g).1 ∧ (e f).2 = (e g).2 :=
    e.injective.eq_iff.symm.trans Prod.ext_iff
  apply indicator_eq_product
  exact he

private def starPowerBasisEquiv (I : J → Type v) (n : ℕ) (t : Option J) :
    starBasis (fun j ↦ Fin n → I j) t ≃ (Fin n → starBasis I t) :=
  match t with
  | none => ⟨fun x a j ↦ x j a, fun x j a ↦ x a j, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | some _ => Equiv.refl _

/-- The power of a star has one enlarged wire of dimension `|I j| ^ n` at
each leaf. This identifies its joint center, including the zeroth power. -/
theorem starTensor_powerFin [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] (n : ℕ) :
    Restricts (tensorPowerFin n (starTensor (k := k) I))
      (starTensor (fun j ↦ Fin n → I j)) ∧
    Restricts (starTensor (k := k) (fun j ↦ Fin n → I j))
      (tensorPowerFin n (starTensor I)) := by
  classical
  apply restricts_of_reindex (starPowerBasisEquiv I n)
  intro x
  simp only [starTensor, tensorPowerFin, Fintype.prod_boole]
  congr 1
  apply propext
  change (x none = fun j ↦ x (some j)) ↔
    ∀ a : Fin n, (fun j ↦ x none j a) = fun j ↦ x (some j) a
  constructor
  · intro h a
    exact funext fun j ↦ congrFun (congrFun h j) a
  · intro h
    exact funext fun j ↦ funext fun a ↦ congrFun (h a) j

/-- Arbitrary leaf coefficients on a power of the star are realized by one
covector on its entire center leg. Its coordinates transpose the copy and
party indices. -/
theorem contractCenter_starPowerFin [Fintype J] [CommSemiring k]
    (I : J → Type v) [∀ j, Fintype (I j)] (n : ℕ) (T : Array k (fun j ↦ Fin n → I j)) :
    ∃ ξ : (tensorPowerFin n (starTensor (k := k) I)).Basis none → k,
      (contractCenter (tensorPowerFin n (starTensor I)) ξ).coeff = T := by
  classical
  refine ⟨fun c ↦ T (fun j a ↦ c a j), ?_⟩
  funext x
  change (j : J) → Fin n → I j at x
  simp only [contractCenter, tensorPowerFin, starTensor, withCenter, starBasis]
  let c : Fin n → (j : J) → I j := fun a j ↦ x j a
  rw [Finset.sum_eq_single c]
  · simp [c]
  · intro b _ hb
    have h : ¬ ∀ a : Fin n, b a = fun j ↦ x j a := fun H ↦ hb (funext H)
    obtain ⟨a, ha⟩ := Classical.not_forall.mp h
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) (by simp only [ha, ↓reduceIte]))
  · intro h
    exact (h (Finset.mem_univ _)).elim

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorDistributivity
section
/-!
# Direct sums and products up to local restriction

Relabeling local bases lets us permute and regroup direct summands, and distribute
a tensor product over a direct sum. Pure coordinate blocks carry the entries of
their summands and mixed blocks vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- An assignment to disjoint local bases lies in one block at every party, or uses both. -/
theorem sum_assignment_cases {A : J → Type*} {B : J → Type*} (x : ∀ j, A j ⊕ B j) :
    (∃ a : ∀ j, A j, x = fun j ↦ Sum.inl (a j)) ∨
      (∃ b : ∀ j, B j, x = fun j ↦ Sum.inr (b j)) ∨
      (∃ (i j : J) (a : A i) (b : B j), x i = Sum.inl a ∧ x j = Sum.inr b) := by
  classical
  by_cases hl : ∀ j, ∃ a, x j = Sum.inl a
  · choose a ha using hl
    exact Or.inl ⟨a, funext ha⟩
  by_cases hr : ∀ j, ∃ b, x j = Sum.inr b
  · choose b hb using hr
    exact Or.inr (Or.inl ⟨b, funext hb⟩)
  push Not at hl hr
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hl
  cases hai : x i with
  | inr b => exact (hi b hai).elim
  | inl a =>
    cases hbj : x j with
    | inl b => exact (hj b hbj).elim
    | inr b => exact Or.inr (Or.inr ⟨i, j, a, b, hai, hbj⟩)

/-- Regrouping the three coordinate blocks at every party preserves the tensor. -/
theorem directSum_assoc_mutual [Fintype J] [CommSemiring k] (T U V : Tensor k J) :
    Restricts (directSum (directSum T U) V) (directSum T (directSum U V)) ∧
      Restricts (directSum T (directSum U V)) (directSum (directSum T U) V) := by
  classical
  let e (j : J) := Equiv.sumAssoc (T.Basis j) (U.Basis j) (V.Basis j)
  let M (j : J) (c b : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j)) : k := if c = b then 1 else 0
  let L (j : J) (c : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j))
      (b : (T.Basis j ⊕ U.Basis j) ⊕ V.Basis j) := M j c (e j b)
  have h :
      applyLocal L (directSum (directSum T U) V).coeff =
      applyLocal M (directSum T (directSum U V)).coeff := by
    erw [applyLocal_directSum (directSum T U) V L, applyLocal_directSum T (directSum U V) M,
      applyLocal_directSum T U, applyLocal_directSum U V, add_assoc]
    rfl
  have hL : L = fun j c b ↦ if (e j).symm c = b then 1 else 0 := by
    funext j c b
    simp [L, M, Equiv.symm_apply_eq]
  dsimp only [M] at h
  erw [hL, applyLocal_pullback (fun j c ↦ (e j).symm c), applyLocal_id] at h
  apply restricts_of_reindex (fun j ↦ (e j).symm)
  exact fun c ↦ (congrFun h c).symm

variable [CommSemiring k] [Fintype J] [Nonempty J]

/-- Swapping the left and right local blocks interchanges the summands. -/
theorem directSum_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (directSum T U) (directSum U T) ∧ Restricts (directSum U T) (directSum T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.sumComm (U.Basis j) (T.Basis j))
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · exact (directSum_coeff_inl U T a).trans (directSum_coeff_inr T U a).symm
  · exact (directSum_coeff_inr U T b).trans (directSum_coeff_inl T U b).symm
  · rw [directSum_coeff_mixed U T x hi hj]
    symm
    apply directSum_coeff_mixed T U _ (a := j) (b := i) (i := b) (l := a)
    · rw [hj]
      rfl
    · rw [hi]
      rfl

/-- Local distribution of product coordinates over a disjoint union gives
mutual restrictions for the distributive law. -/
theorem tensorProduct_directSum_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (directSum U V))
      (directSum (tensorProduct T U) (tensorProduct T V)) ∧
    Restricts (directSum (tensorProduct T U) (tensorProduct T V))
      (tensorProduct T (directSum U V)) := by
  let e (j : J) := (Equiv.prodSumDistrib (T.Basis j) (U.Basis j) (V.Basis j)).symm
  apply restricts_of_reindex e
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · rw [directSum_coeff_inl]
    change _ = T.coeff (fun j ↦ (a j).1) * (directSum U V).coeff (fun j ↦ Sum.inl (a j).2)
    rw [directSum_coeff_inl]
    rfl
  · rw [directSum_coeff_inr]
    change _ = T.coeff (fun j ↦ (b j).1) * (directSum U V).coeff (fun j ↦ Sum.inr (b j).2)
    rw [directSum_coeff_inr]
    rfl
  · rw [directSum_coeff_mixed _ _ x hi hj]
    change 0 = T.coeff _ * (directSum U V).coeff (fun l ↦ (e l (x l)).2)
    have hl : (e i (x i)).2 = Sum.inl a.2 := by rw [hi]; rfl
    have hr : (e j (x j)).2 = Sum.inr b.2 := by rw [hj]; rfl
    rw [directSum_coeff_mixed U V _ hl hr, mul_zero]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorRestriction
section
/-!
# Tensor classes modulo mutual restriction

Each class retains its concrete restriction comparisons. The smaller class
is the demand and the larger class is the supply. Direct sums and products
descend to the quotient because independent local maps act on both factors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v

variable (k : Type u) (J : Type v) [Field k] [Fintype J]

/-- Identifying exactly those tensors that restrict to each other. -/
def restrictionSetoid : Setoid (Tensor.{u,v,0} k J) where
  r T U := Restricts T U ∧ Restricts U T
  iseqv := ⟨fun T => ⟨.refl T, .refl T⟩, fun h => h.symm,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

/-- The restriction classes used to form the semiring of Section 2. -/
def RestrictionClass := Quotient (restrictionSetoid k J)

namespace RestrictionClass

variable {k J}

/-- Map a concrete tensor to its equivalence class under mutual restriction by local linear
maps. -/
def ofTensor (T : Tensor.{u,v,0} k J) : RestrictionClass k J :=
  Quotient.mk (restrictionSetoid k J) T

theorem ofTensor_eq_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T = ofTensor U ↔ Restricts T U ∧ Restricts U T :=
  Quotient.eq

theorem ofTensor_surjective : Function.Surjective (ofTensor (k := k) (J := J)) :=
  Quotient.exists_rep

instance : LE (RestrictionClass k J) where
  le x y := Quotient.liftOn₂ x y (fun T U => Restricts U T) <| by
    intro a b c d hab hcd
    exact propext ⟨fun h => hcd.2.trans (h.trans hab.1), fun h => hcd.1.trans (h.trans hab.2)⟩

theorem ofTensor_le_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T ≤ ofTensor U ↔ Restricts U T := Iff.rfl

instance : PartialOrder (RestrictionClass k J) where
  le_refl x := Quotient.inductionOn x Restricts.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h g => Restricts.trans g h
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h g => Quotient.sound ⟨g, h⟩

noncomputable instance : Add (RestrictionClass k J) where
  add := Quotient.map₂ directSum fun _ _ h _ _ g =>
    ⟨directSum_restricts h.1 g.1, directSum_restricts h.2 g.2⟩

instance : Mul (RestrictionClass k J) where
  mul := Quotient.map₂ tensorProduct fun _ _ h _ _ g =>
    ⟨h.1.tensorProduct g.1, h.2.tensorProduct g.2⟩

noncomputable instance : Zero (RestrictionClass k J) := ⟨ofTensor (diagonal (Fin 0))⟩

instance : One (RestrictionClass k J) := ⟨ofTensor unit⟩

@[simp] theorem ofTensor_directSum (T U : Tensor.{u,v,0} k J) :
    ofTensor (directSum T U) = ofTensor T + ofTensor U := rfl

@[simp] theorem ofTensor_tensorProduct (T U : Tensor.{u,v,0} k J) :
    ofTensor (tensorProduct T U) = ofTensor T * ofTensor U := rfl

@[simp] theorem ofTensor_diagonal_zero : ofTensor (diagonal (Fin 0)) = (0 : RestrictionClass k J) :=
  rfl

@[simp] theorem ofTensor_unit : ofTensor unit = (1 : RestrictionClass k J) := rfl

end RestrictionClass
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorUnitLaws
section
/-!
# Tensor identities under mutual local restriction

Regrouping or permuting tensor factors only relabels their local bases.
The diagonal with empty bases represents zero under local restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k] [Fintype J]

/-- The simple tensor is the multiplicative unit up to local restriction. -/
theorem tensorProduct_unit_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (unit.{u,v,0})) T ∧
      Restricts T (tensorProduct T (unit.{u,v,0})) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodPUnit (T.Basis j)).symm)
  intro x
  exact (mul_one (T.coeff x)).symm

/-- Reassociating three tensor factors preserves the local restriction class. -/
theorem tensorProduct_assoc_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct (tensorProduct T U) V) (tensorProduct T (tensorProduct U V)) ∧
      Restricts (tensorProduct T (tensorProduct U V)) (tensorProduct (tensorProduct T U) V) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodAssoc (T.Basis j) (U.Basis j) (V.Basis j)).symm)
  intro x
  exact (mul_assoc _ _ _).symm

/-- Swapping the two factors preserves the local restriction class. -/
theorem tensorProduct_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T U) (tensorProduct U T) ∧
      Restricts (tensorProduct U T) (tensorProduct T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.prodComm (U.Basis j) (T.Basis j))
  intro x
  exact mul_comm _ _

variable [Nonempty J]

/-- The empty diagonal is the additive unit up to local restriction. -/
theorem directSum_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (directSum T (diagonal (Fin 0))) T ∧
      Restricts T (directSum T (diagonal (Fin 0))) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.sumEmpty (T.Basis j) (Fin 0)).symm)
  intro x
  exact (directSum_coeff_inl T (diagonal (Fin 0)) x).symm

/-- Every tensor restricts to the empty diagonal. -/
theorem restricts_zero (T : Tensor.{u,v,0} k J) : Restricts T (diagonal (Fin 0)) := by
  refine ⟨fun _ _ _ ↦ 0, ?_⟩
  funext c
  exact Fin.elim0 (c (Classical.choice ‹Nonempty J›))

/-- The empty diagonal restricts exactly to tensors with zero coefficient array. -/
theorem zero_restricts_iff (T : Tensor.{u,v,0} k J) :
    Restricts (diagonal (Fin 0)) T ↔ T.coeff = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    rw [← hL]
    funext x
    simp [applyLocal, diagonal]
  · intro hT
    refine ⟨fun _ _ _ ↦ 0, ?_⟩
    rw [hT]
    funext x
    simp [applyLocal, diagonal]

/-- The tensor product with the empty diagonal has zero coefficient array. -/
theorem tensorProduct_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (diagonal (Fin 0))) (diagonal (Fin 0)) ∧
      Restricts (diagonal (Fin 0)) (tensorProduct T (diagonal (Fin 0))) := by
  refine ⟨restricts_zero _, (zero_restricts_iff _).2 ?_⟩
  funext x
  exact Fin.elim0 (x (Classical.choice ‹Nonempty J›)).2

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MatrixWire
section
/-!
# Matrix restrictions of a wire

A wire carries the summation index of a matrix factorization between its two
endpoints. Taking the rows or the columns as the factorization index bounds
the wire dimension by either local dimension in the split-star construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J I K Z : Type*} [Fintype I] [Fintype K] [Fintype Z]

/-- Place the row and column indices of a matrix at the indicated parties. -/
noncomputable def matrixTensor (a b : J) (M : Matrix I K k) : Tensor k J where
  Basis j := (j = a → I) × (j = b → K)
  finiteBasis _ := by classical exact inferInstance
  coeff x := M ((x a).1 rfl) ((x b).2 rfl)

theorem matrixTensor_one [DecidableEq I] [Zero k] [One k] (a b : J) :
    matrixTensor a b (1 : Matrix I I k) = wire a b I := by
  unfold matrixTensor wire
  congr 1
  funext x
  simp [Matrix.one_apply]

private def wireEndpoints (a b : J) (Z : Type*) :
    (Z × Z) ≃ ((j : J) → (j = a → Z) × (j = b → Z)) where
  toFun p _ := (fun _ ↦ p.1, fun _ ↦ p.2)
  invFun x := ((x a).1 rfl, (x b).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext <;> funext h <;> subst j <;> rfl

variable [Fintype J] [CommSemiring k]

/-- An exact factorization with inner index `Z` is obtained by acting with
its two factors at the respective ends of a `Z`-dimensional wire. -/
theorem wire_restricts_matrixTensor_of_factorization (a b : J) (M : Matrix I K k)
    (A : Matrix I Z k) (B : Matrix Z K k) (h : ∀ i j, M i j = ∑ z, A i z * B z j) :
    Restricts (wire (k := k) a b Z) (matrixTensor a b M) := by
  classical
  let L (j : J) (x : (j = a → I) × (j = b → K)) (y : (j = a → Z) × (j = b → Z)) :=
    (if e : j = a then A (x.1 e) (y.1 e) else 1) *
    (if e : j = b then B (y.2 e) (x.2 e) else 1)
  refine ⟨L, ?_⟩
  funext x
  let f (y : ∀ j, (j = a → Z) × (j = b → Z)) :=
    (∏ j, L j (x j) (y j)) * (wire (k := k) a b Z).coeff y
  change (∑ y, f y) = M ((x a).1 rfl) ((x b).2 rfl)
  rw [← (wireEndpoints a b Z).sum_comp f, Fintype.sum_prod_type, h]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [f, L, wireEndpoints, wire, Equiv.coe_fn_mk]
  simp only [Finset.prod_mul_distrib, Fintype.prod_dite_eq']
  simp [mul_ite]

/-- Use the row index as the wire index and put the whole matrix at the column endpoint. -/
theorem wire_restricts_matrixTensor_left (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b I) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M (1 : Matrix I I k) M
  intro i j
  simp [Matrix.one_apply, ite_mul]

/-- Use the column index as the wire index and put the whole matrix at the row endpoint. -/
theorem wire_restricts_matrixTensor_right (a b : J) (M : Matrix I K k) :
    Restricts (wire (k := k) a b K) (matrixTensor a b M) := by
  classical
  apply wire_restricts_matrixTensor_of_factorization a b M M (1 : Matrix K K k)
  intro i j
  simp [Matrix.one_apply, mul_ite]

end WireTensor

end VPVNP
end Computability
end OAI
end
