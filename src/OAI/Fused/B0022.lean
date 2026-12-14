-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.Fin
import Lean
import Mathlib.Init
import Mathlib.Lean.Expr.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Fin

-- SOURCE OAI.Computability.BorderVNP.Diagonal
section
/-!
# The two pin indices in the border diagonal

In equations (11.1)–(11.3) the polynomial obtained by substitution is indexed
by a row. The live input selects a column. The regularity test is applied to
the sum over all contraction assignments in a row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

section Substitution

variable {Query Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The polynomial `F_I` of (11.1). A shared physical wire has one Boolean
assignment in the outer sum, regardless of its number of processor uses. -/
noncomputable def queryPolynomial (k : Type*) [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) : MvPolynomial Query k := by
  classical
  exact ∑ links, ∏ proc, X (query links proc)

/-- Specializing the query variables at the live coefficient vector gives
the contraction with one factor per processor. -/
theorem eval_queryPolynomial {k : Type*} [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) (c : Query → k) :
    eval c (queryPolynomial k query) = ∑ links, ∏ proc, c (query links proc) := by
  classical
  simp [queryPolynomial]

/-- Substituting the full polynomial table for each queried coefficient gives
the contraction `A_I` over the parameter ring, before taking a boundary value. -/
theorem substitute_queryPolynomial {k E Param : Type*} [CommSemiring k] [CommSemiring E]
    (base : k →+* E) (Y : Query → MvPolynomial Param E)
    (query : (Wire → Bool) → Proc → Query) :
    eval₂Hom (C.comp base) Y (queryPolynomial k query) =
      ∑ links, ∏ proc, Y (query links proc) := by
  classical
  simp [queryPolynomial]

end Substitution

section Rows

variable {Param I k E : Type*} [CommRing k] [CommSemiring E]

/-- Apply the residue matrix for each monomial and add the entries at a
fixed pair of pins. Only additivity in the gadget coefficient is required. -/
noncomputable def pinEntry (W : (Param →₀ ℕ) → I → I → E →+ k) (i h : I) :
    MvPolynomial Param E →+ k :=
  (Finsupp.liftAddHom fun μ => W μ i h).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- One assigned term contributes its own residue-matrix entry. -/
@[simp] theorem pinEntry_monomial (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (μ : Param →₀ ℕ) (a : E) :
    pinEntry W i h (monomial μ a) = W μ i h a :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The entry of the whole polynomial is the coefficient-weighted sum from
equation (10.1), even if a coefficient arises by cancellation of assignments. -/
theorem pinEntry_eq_support_sum (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (A : MvPolynomial Param E) :
    pinEntry W i h A = ∑ μ ∈ A.support, W μ i h (A.coeff μ) := by
  nth_rw 1 [A.as_sum]
  simp only [map_sum, pinEntry_monomial]

variable [Fintype I]

/-- Pair the live column equation with the residue vector and use the
substituted row equations. The extra branch would force its chosen nonzero
residue coordinate to vanish. This holds also in characteristic two. -/
theorem incompatible_pin_equations [DecidableEq I] (hstar : I) (Ω Z : I → k)
    (K : I → I → k) (hnonzero : Ω hstar ≠ 0)
    (hrow : ∀ i, ∑ h, K i h * Ω h = Z i * Ω i)
    (hcol : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, K i h) : False := by
  have htotal :
      (∑ h, Z h * Ω h) = Ω hstar + ∑ i, Z i * Ω i := by
    calc
      (∑ h, Z h * Ω h) =
          ∑ h, ((if h = hstar then 1 else 0) + ∑ i, K i h) * Ω h := by
            simp_rw [← hcol]
      _ = (∑ h, (if h = hstar then (1 : k) else 0) * Ω h) +
          ∑ h, ∑ i, K i h * Ω h := by
            simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      _ = Ω hstar + ∑ i, ∑ h, K i h * Ω h := by
            congr 1
            · simp [ite_mul]
            · exact Finset.sum_comm
      _ = Ω hstar + ∑ i, Z i * Ω i := by simp_rw [hrow]
  exact hnonzero ((add_eq_right.mp htotal.symm))

/-- In (11.3) the evaluator guesses one expansion assignment and evaluates
one matrix entry. Additivity converts this path sum into the column equation
for the same row polynomials tested by (10.1). -/
theorem incompatible_assignment_evaluator [DecidableEq I] {Path : I → Type*}
    [∀ i, Fintype (Path i)] (W : (Param →₀ ℕ) → I → I → E →+ k)
    (hstar : I) (Ω Z : I → k) (hnonzero : Ω hstar ≠ 0)
    (A : I → MvPolynomial Param E)
    (μ : ∀ i, Path i → Param →₀ ℕ) (a : ∀ i, Path i → E)
    (hexpand : ∀ i, A i = ∑ e, monomial (μ i e) (a i e))
    (hresidue : ∀ i, ∑ h, pinEntry W i h (A i) * Ω h = Z i * Ω i)
    (hlive : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, ∑ e, W (μ i e) i h (a i e)) :
    False := by
  apply incompatible_pin_equations hstar Ω Z (fun i h => pinEntry W i h (A i)) hnonzero hresidue
  intro h
  simpa only [hexpand, map_sum, pinEntry_monomial] using hlive h

end Rows

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallies
section
/-!
# Private monomial tallies for the border diagonal

Every surviving assignment in Section 11 reads the bit at each unary power
slot and selects an entry at each fixed gadget occurrence. The subtotals
and the resulting residue-matrix argument can be reconstructed without
evaluating any parameter on the branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

variable {Param Team : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Exponent contributed by the binary power slots of a single substituted
batch. A power slot with its input set to zero contributes zero. -/
noncomputable def batchExponent (bits : Param → Fin b → Bool) : Param →₀ ℕ :=
  ∑ p, Finsupp.single p (∑ j : Fin b, if bits p j then 2 ^ j.val else 0)

private theorem sum_powers_two (b : ℕ) : (∑ j : Fin b, 2 ^ j.val) + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

/-- Even unconstrained unary choices in one batch contribute at most the
number of parameters times the largest binary value. -/
theorem batchExponent_degree_le (bits : Param → Fin b → Bool) :
    (batchExponent bits).degree ≤ Fintype.card Param * (2 ^ b - 1) := by
  classical
  rw [batchExponent, map_sum]
  simp only [Finsupp.degree_single]
  calc
    _ ≤ ∑ _p : Param, ∑ j : Fin b, 2 ^ j.val := by
      gcongr with p hp j hj
      split <;> simp
    _ = Fintype.card Param * (2 ^ b - 1) := by
      have hs := sum_powers_two b
      have e : (∑ j : Fin b, 2 ^ j.val) = 2 ^ b - 1 := by omega
      simp [e]

/-- The total degree bound `R h (2^b − 1)` for a fully assigned term,
including any Boolean assignment admitted after shortening. -/
theorem exponent_degree_le (bits : Team → Param → Fin b → Bool) :
    (∑ t, batchExponent (bits t)).degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) := by
  rw [map_sum]
  calc
    _ ≤ ∑ _t : Team, Fintype.card Param * (2 ^ b - 1) :=
      Finset.sum_le_sum fun t _ => batchExponent_degree_le (bits t)
    _ = _ := by simp [mul_assoc]

/-- The product of the unary weights is the monomial specified by the team
tallies. This identity takes place in the formal parameter ring. -/
theorem unary_weights_eq_monomial {E : Type*} [CommSemiring E]
    (bits : Team → Param → Fin b → Bool) :
    (∏ t, ∏ p, ∏ j : Fin b,
      if bits t p j then (X p : MvPolynomial Param E) ^ (2 ^ j.val) else 1) =
      monomial (∑ t, batchExponent (bits t)) 1 := by
  rw [monomial_sum_one]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [batchExponent, monomial_sum_one]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← X_pow_eq_monomial, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split <;> simp_all

variable {Gadget E : Type*} [Fintype Gadget] [CommSemiring E]

/-- Reconstruct the product of gadget values from the per-team count arrays.
The expression uses the convention `a^0 = 1` also at a zero entry. -/
theorem gadget_weights_eq_tally (values : Gadget → E) (δ : Team → Gadget → ℕ) :
    (∏ t, ∏ g, values g ^ δ t g) = ∏ g, values g ^ (∑ t, δ t g) := by
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

/-- Every consistent assignment supplies exactly one broadcast of its
subtotals, including the binary use bit of every weighted unary slot. -/
theorem unique_tally_broadcast {Path Broadcast : Type*} [Fintype Path] [Fintype Broadcast]
    [DecidableEq Broadcast] (compute : Path → Broadcast) (weight : Path → Broadcast → E) :
    (∑ e, ∑ d, if compute e = d then weight e d else 0) =
      ∑ e, weight e (compute e) := by
  simp

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
section
/-! # Recovering a native operation from its returned data

Both a retained reporter and its earlier writer store the indices needed by their
joint operations. Recovering the argument positions on the general declaration
first avoids searching for those indices in a complete calibrated circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.RecordedApplication

open Lean Meta

private def throughBinder (type : Expr) (last : Name) (count : Nat := 0) : MetaM Nat := do
  match type with
  | .forallE name _ body _ =>
    if name == last then return count + 1
    throughBinder body last (count + 1)
  | _ => throwError "the native declaration has no initial segment ending in {last}"

private def findBinder (parameters : Array Expr) (label : Name) : MetaM Expr := do
  for parameter in parameters do
    if (← parameter.fvarId!.getUserName) == label then return parameter
  throwError "the native declaration has no {label} argument in the requested segment"

/-- Read the arguments through the named binder of `operation` from the pre-existing
typed `evidence`. The same `coordinates` projection is applied to the declaration's
general parameters and to the particular physical receipts. A missing general
parameter fails elaboration before any application is constructed. -/
def fromEvidence (operation last : Name) (evidence : Array (Name × Expr))
    (coordinates : Array Expr → MetaM (Array Expr × List Level)) : MetaM Expr := do
  let info ← getConstInfo operation
  let count ← throughBinder info.type last
  let positions ← forallBoundedTelescope info.type (some count) fun parameters _ => do
    let general ← evidence.mapM fun (label, _) => findBinder parameters label
    let (available, _) ← coordinates general
    parameters.mapM fun parameter => do
      let some position := available.idxOf? parameter
        | throwError "the receipts do not determine the native argument {← parameter.fvarId!.getUserName}"
      return position
  let (observed, levels) ← coordinates (evidence.map Prod.snd)
  unless levels.length == info.levelParams.length do
    throwError "the native declaration and its receipt have different universe parameters"
  let arguments ← positions.mapM fun i => do
    let some value := observed[i]? | throwError "the returned receipt has too few coordinates"
    return value
  return mkAppN (mkConst operation levels) arguments

end Diagonal.RecordedApplication

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedOwnerRead
section
/-! # The stored receiving word at the owner of the published site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

/-- Read the receiving team's word through the actual owner's projection on an installed frame. -/
theorem publishedOwnerWord {cells teams : Nat} {installed configured : Nat → Fin teams}
    {word : Fin cells → Nat} (projection : installed=configured)
    (read : ∀ c, word c=(installed c.val).val) :
    ∀ c, word c=(configured c.val).val :=
  fun c => (read c).trans (congrArg Fin.val (congrFun projection c.val))

open Lean Meta Elab Term

/-- Apply the published-owner equality to the same finite cell and stored word. The word and both
owner tables are read from the supplied register observation and the actual writer projection. -/
elab "publishedOwnerRead% " read:term:max " via " projection:term:max : term => do
  let observed ← elabTerm read none
  let projected ← elabTerm projection none
  let some ownerEq ← whnfUntil (← inferType projected) ``Eq | throwError "expected the installed owner projection"
  let installed := ownerEq.getAppArgs[1]!
  let configured := ownerEq.getAppArgs[2]!
  forallBoundedTelescope (← inferType observed) (some 1) fun atCell observation => do
    unless atCell.size == 1 do throwError "expected an observation of every finite cell"
    let c := atCell[0]!
    let some cellType ← whnfUntil (← inferType c) ``Fin | throwError "expected the physical cell index"
    let some wordEq ← whnfUntil observation ``Eq | throwError "expected the stored receiving word"
    let some teamType ← whnfUntil (← inferType (mkApp installed (mkProj ``Fin 0 c))) ``Fin |
      throwError "expected the finite team recorded by the installed owner"
    let words ← mkLambdaFVars atCell wordEq.getAppArgs[1]!
    return mkAppN (mkConst ``publishedOwnerWord) #[cellType.getAppArgs.back!,teamType.getAppArgs.back!,
      installed,configured,words,projected,observed]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInstalledReturnMemory
section
/-! # The geometry memory of the recorded native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Elab Term Meta

/-- Apply an installed-return theorem using the memory in the site's recorded
equality. This retains the original return and supplies its memory argument
without inferring the selected site's physical layout again. -/
elab (name := recordedReturnMemory) "recordedReturnMemory%" fn:term:max ret:term:max
    recorded:term:max : term => do
  let applyReturn ← elabTerm fn none
  let original ← elabTerm ret none
  let site ← elabTerm recorded none
  let memory ← mkProjection site `geometryMemory
  let some equality ← whnfUntil (← inferType memory) ``Eq |
    throwError "expected the recorded return's geometry memory equality"
  return mkAppN applyReturn #[original, equality.getAppArgs[1]!, memory]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRemainingRequest
section
/-! # Dependent continuation after a verified prefix

An issued execution takes a boot followed by its dependent time receipt.
Naming the type after these arguments allows an application to retain the
remaining native requests without expanding their dependent telescope.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe ua ub uc

/-- Remaining requests after supplying the actual boot and its charged time. -/
def remainingRequest {A : Sort ua} {B : A → Sort ub} {C : (a : A) → B a → Sort uc}
    (_request : (a : A) → (b : B a) → C a b) (a : A) (b : B a) : Sort uc := C a b

/-- Supply a verified input and its receipt, keeping the remaining
dependent requests grouped in the result type. -/
def supplyReceipt {A : Sort ua} {B : A → Sort ub} {C : (a : A) → B a → Sort uc}
    (request : (a : A) → (b : B a) → C a b) (a : A) (b : B a) :
    remainingRequest request a b := request a b

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalStoredReportShape
section
/-! # The source parameters carried by an original funded report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta Elab Term

/-- Form a dependent package for the original source parameters of a funded
report. The supplied site parameters stay fixed at their physical values.
The last field is the original report's entire certified subtype. -/
partial def originalStoredReportTypeAt (pointType : Expr) (fixed : Array (Name × Expr)) : MetaM Expr := do
  let .forallE name ty body bi ← whnf pointType | throwError "missing the original funded report"
  let key := name.eraseMacroScopes
  if key == `original then
    unless (← whnfUntil ty ``Subtype).isSome do throwError "expected the certified funded report"
    return ty
  if let some (_, value) := fixed.find? (fun arg => arg.1 == key) then
    return ← originalStoredReportTypeAt (body.instantiate1 value) fixed
  unless #[`E,`I,`P,`iP,`bank,`fit,`cells,`emission,`Seed,`seed,`native].contains key || bi.isInstImplicit do
    throwError "unexpected unbundled report operand {name}"
  withLocalDecl name bi ty fun x => do
    let rest ← originalStoredReportTypeAt (body.instantiate1 x) fixed
    let fibre ← mkLambdaFVars #[x] rest
    return mkApp2 (mkConst ``PSigma [← getLevel ty, ← getLevel rest]) ty fibre

/-- Extract the original `Subtype` from its dependent package of source
parameters. This projection retains the supplied report itself. -/
partial def storedReportAtOriginalSite (x : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType x)
  if ty.isAppOf ``Subtype then return x
  unless ty.isAppOf ``PSigma do throwError "expected the stored field and its funded report"
  storedReportAtOriginalSite (mkProj ``PSigma 1 x)

/-- The certified original report at a single registered site. -/
elab "storedOriginalReportAt%" point:term:max : term => do
  storedReportAtOriginalSite (← elabTerm point none)

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPostInputMap
section
/-! # Keeping the inputs of a dependent post-call procedure -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe v i e c

variable {Op : Prop} {Values : Type v} {Pin : Type i} {Entries : Values → Type e}
    {Checks : (values : Values) → Pin → Entries values → Type c}
    {Post Charge : (values : Values) → (pin : Pin) → (entries : Entries values) →
      Checks values pin entries → Prop}

/-- The original operational condition and post-call inputs, with the
specified conclusion at the original pin. The operand fixes all the input
types even when they contain previously selected physical return data. -/
def PostInputTarget
    (_ : Op → ∀ values pin entries checks, Post values pin entries checks → Charge values pin entries checks)
    (atPin : Pin → Prop) : Prop :=
  Op → ∀ values pin entries checks, Post values pin entries checks → atPin pin

/-- First read the earned charge and then apply it to the chosen conclusion,
keeping the same operational witness, route data, and pin. -/
theorem PostInputTarget.map {atPin : Pin → Prop}
    (receive : Op → ∀ values pin entries checks, Post values pin entries checks → Charge values pin entries checks)
    (finish : Op → ∀ values pin entries checks, Charge values pin entries checks → atPin pin) :
    PostInputTarget receive atPin :=
  fun op values pin entries checks post => finish op values pin entries checks (receive op values pin entries checks post)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparse
section
/-!
# Sparse records for the private cell contraction (§§7.3, 8.3 and 11)

Addresses count bits in the cell's assignment bank. Internal wires occupy one slot each
and supplied boundary and delivery bits follow them. A one-copy site box lives in a
directory and can be invoked at many strides without duplicating its description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- A rectangular bit slice. Copies advance by `copyStride`, lanes by `laneStride`. -/
structure Port where
  /-- Starting assignment-bank position. -/
  base : ℕ
  /-- Distance between corresponding bits of consecutive copies. -/
  copyStride : ℕ
  /-- Distance between consecutive lanes in a copy. -/
  laneStride : ℕ
  deriving DecidableEq

/-- Number of a single bit in a repeated port. -/
def Port.atBit (p : Port) (copy lane : ℕ) : ℕ := p.base + copy * p.copyStride + lane * p.laneStride

/-- A one-copy private factor. A row is addressed in little-endian order by the
listed relative wire indices. A Boolean table passes or rejects the assignment.
A signed table toggles its sign on true rows. A gadget table counts its selected
position even if that position will later evaluate to the field scalar zero. -/
inductive Factor where
  | truth (wires : List ℕ) (rows : List Bool)
  | sign (wires : List ℕ) (negativeRows : List Bool)
  | gadget (wires : List ℕ) (position : List ℕ)
  | unary (wire : ℕ) (reportedUse : Port)
  deriving DecidableEq

/-- Route one term's original input lanes to the compact cable indexed by the
number of strictly earlier occurrences of that term in the selector word. -/
structure Route where
  /-- Term code whose copies use this route. -/
  term : ℕ
  /-- Number of lanes in each occurrence. -/
  lanes : ℕ
  /-- Port addressed by original copy index. -/
  original : Port
  /-- Port addressed by occurrence index within the term. -/
  compact : Port
  deriving DecidableEq

/-- Public descriptors for repeated local constraints. Concatenation is equality
on consecutive ranges. For a box, `id` selects private metadata stored once. -/
inductive Record where
  | zero (copies lanes : ℕ) (p : Port)
  | equal (copies lanes : ℕ) (src dst : Port)
  | box (id base copies stride : ℕ)
  | profile (copies : ℕ) (selector : Port) (selectorWidth : ℕ)
      (histogram : List ℕ) (routes : List Route)
  deriving DecidableEq

/-- A cell input provides a private box directory and the sparse public rows.
Multiplicity bits report the number of selected positions with a given gadget ID. -/
structure Directory where
  /-- Per-site private one-copy factor descriptions. -/
  boxes : List (List Factor)
  /-- Public wiring and profile descriptions. -/
  records : List Record
  /-- Little-endian bit addresses of the proposed count for each gadget ID. -/
  reportedCounts : List (List ℕ)
  deriving DecidableEq

/-- Read a little-endian nonnegative integer at an ordered list of bit addresses. -/
def word (bank : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: xs => (if bank a then 1 else 0) + 2 * word bank xs

/-- The bit addresses occupied by one copy of a contiguous or strided port. -/
def Port.lanes (p : Port) (copy width : ℕ) : List ℕ :=
  (List.range width).map (p.atBit copy)

/-- A profile's selected term at a copy. -/
def label (bank : ℕ → Bool) (selector : Port) (width i : ℕ) : ℕ :=
  word bank (selector.lanes i width)

/-- Number of occurrences strictly before the named copy. -/
def earlier (bank : ℕ → Bool) (selector : Port) (width term i : ℕ) : ℕ :=
  ((List.range i).map (label bank selector width)).count term

/-- All selector codes are in range, the advertised histogram is correct, and
the lanes of each selected term are in occurrence order on its compact cable. -/
def profileValid (bank : ℕ → Bool) (copies : ℕ) (selector : Port) (width : ℕ)
    (histogram : List ℕ) (routes : List Route) : Prop :=
  (∀ i < copies, label bank selector width i < histogram.length) ∧
  (∀ a : Fin histogram.length, earlier bank selector width a copies = histogram[a]) ∧
  ∀ r ∈ routes, r.term < histogram.length ∧ ∀ i < copies, label bank selector width i = r.term →
    ∀ lane < r.lanes, bank (r.original.atBit i lane) =
      bank (r.compact.atBit (earlier bank selector width r.term i) lane)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseSemantics
section
/-! # Semantics of a compact directory at a cell

The cell reads every required Boolean entry and counts the selected gadget positions
before any scalar is evaluated. A missing box or row rejects its assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The two ends of every repeated interval carry the same bit. -/
def equalValid (bank : ℕ → Bool) (copies lanes : ℕ) (src dst : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (src.atBit i k) = bank (dst.atBit i k)

/-- Unary zero pins give every padding bit one possible assignment. -/
def zeroValid (bank : ℕ → Bool) (copies lanes : ℕ) (p : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (p.atBit i k) = false

/-- A successful local read may toggle the sign and may count one gadget position.
A false Boolean row, an absent truth-table row, or an incorrectly reported unary use
rejects the entire assignment. -/
def Factor.observe (f : Factor) (bank : ℕ → Bool) (offset copy : ℕ) : Option (Bool × Option ℕ) :=
  match f with
  | .truth wires rows =>
    if rows[word bank (wires.map (offset + ·))]? = some true then some (false, none) else none
  | .sign wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun b => (b, none))
  | .gadget wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun g => (false, some g))
  | .unary wire reportedUse =>
    if bank (offset + wire) = bank (reportedUse.atBit copy 0) then some (false, none) else none

/-- A factor occurrence in a particular copy of a private site description. -/
structure Occurrence where
  /-- The one-copy table whose row is read. -/
  factor : Factor
  /-- The first private bit of this box copy. -/
  offset : ℕ
  /-- Original copy number for the corresponding outer use bits. -/
  copy : ℕ
  deriving DecidableEq

/-- Expand the box metadata privately in record, copy, and factor order. -/
def Directory.occurrences (D : Directory) : List Occurrence :=
  D.records.flatMap fun r => match r with
  | .box id base copies stride => (List.range copies).flatMap fun i =>
      (D.boxes.getD id []).map (fun f => ⟨f, base + i * stride, i⟩)
  | _ => []

/-- Public rows constrain bit slots and certify that private directory references exist. -/
def Record.Valid (boxes : List (List Factor)) (bank : ℕ → Bool) : Record → Prop
  | .equal copies lanes src dst => equalValid bank copies lanes src dst
  | .zero copies lanes p => zeroValid bank copies lanes p
  | .box id _ _ _ => id < boxes.length
  | .profile copies s w hist routes => profileValid bank copies s w hist routes

/-- Read the list of sign and gadget observations, rejecting on the first absent row. -/
def Directory.observations (D : Directory) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  D.occurrences.mapM fun occ => occ.factor.observe bank occ.offset occ.copy

/-- Each gadget position is checked against its proposed count, including positions
whose actual scalar in the finite field is zero. -/
def countsValid (bank : ℕ → Bool) (reported : List (List ℕ)) (obs : List (Bool × Option ℕ)) : Prop :=
  let ids := obs.filterMap Prod.snd
  (∀ a ∈ ids, a < reported.length) ∧
    ∀ a : Fin reported.length, ids.count a.val = word bank reported[a]

/-- Signed weight for one assignment of all ports and private wires. -/
noncomputable def Directory.weight (D : Directory) (bank : ℕ → Bool) : Int := by
  classical
  exact match D.observations bank with
  | none => 0
  | some obs => if (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs then
      if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileWidths
section
/-! # Selector-width bounds for public profile records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The binary selector has at most one lane per explicitly supplied histogram entry. -/
def Record.ProfileWidthOK : Record → Prop
  | .profile _ _ w hist _ => w ≤ hist.length
  | _ => True

/-- Bound the number of selector-lane descriptors by the stored number of terms. -/
def Record.clipProfile : Record → Record
  | .profile c p w hist rs => .profile c p (min hist.length w) hist rs
  | r => r

/-- Width clipping fixes every admissible source record. -/
theorem Record.clipProfile_eq (r : Record) (hr : r.ProfileWidthOK) : r.clipProfile = r := by
  cases r with
  | profile c p w hist rs => simp [clipProfile, Nat.min_eq_right (show w ≤ hist.length from hr)]
  | zero | equal | box => rfl

/-- All selector widths in the directory can be recovered in unary from its stored histograms. -/
def Directory.ProfileWidths (D : Directory) : Prop := ∀ r ∈ D.records, r.ProfileWidthOK

/-- Directory whose public profile records have their widths clipped to the number of terms. -/
def Directory.clipProfiles (D : Directory) : Directory := {D with records := D.records.map Record.clipProfile}

/-- The complete native emitter produces the original public guard sequence on admissible data. -/
theorem Directory.clipProfiles_eq (D : Directory) (hd : D.ProfileWidths) : D.clipProfiles = D := by
  have hr : D.records.map Record.clipProfile = D.records := by
    simpa using List.map_congr_left (g := id) (fun r h => r.clipProfile_eq (hd r h))
  unfold clipProfiles
  rw [hr]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellWord
section
/-! # Little-endian addresses for sparse profile rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem word_sum (bank : ℕ → Bool) {n : ℕ} (addr : Fin n → ℕ) :
    word bank (List.ofFn addr) = ∑ i, (bank (addr i)).toNat * 2^i.val := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [List.ofFn_succ, word, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    · cases bank (addr 0) <;> rfl
    · apply Finset.sum_congr rfl
      intro i _
      ac_rfl

/-- The sparse reader and the crossing code assign exactly the same
little-endian index, including the empty word. -/
theorem word_ofFn (bank : ℕ → Bool) {n : ℕ} (addr : Fin n → ℕ) :
    word bank (List.ofFn addr) = (finFunctionFinEquiv (fun i => finTwoEquiv.symm (bank (addr i)))).val := by
  rw [word_sum, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases bank (addr i) <;> rfl

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectorySigns
section
/-! # Signs of true private factor observations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Such a factor emits a positive observation on every passing row. -/
def Factor.SignFree : Factor → Prop
  | .sign .. => False
  | _ => True

/-- All tables physically stored in this packet have positive observations. -/
def Directory.SignFree (D : Directory) : Prop := ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.SignFree

theorem Factor.observe_sign {f : Factor} (h : f.SignFree) (bank : ℕ → Bool) (off copy : ℕ)
    {o : Bool × Option ℕ} (ho : f.observe bank off copy = some o) : o.1 = false := by
  cases f with
  | sign => cases h
  | truth ws rs | unary ws rs =>
    simp only [observe] at ho
    split at ho
    · cases ho; rfl
    · cases ho
  | gadget ws rs =>
    simp only [observe] at ho
    cases he : rs[word bank (ws.map (off+·))]? <;> simp only [he,Option.map_none,Option.map_some] at ho
    all_goals cases ho <;> rfl

private theorem occurrence_factor {D : Directory} (h : D.SignFree) {o : Occurrence} (hm : o ∈ D.occurrences) :
    o.factor.SignFree := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hm
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
    obtain ⟨_,_,hmapped⟩ := List.mem_flatMap.mp hr
    obtain ⟨f,hf,eqo⟩ := List.mem_map.mp hmapped
    subst o
    by_cases hi : id < D.boxes.length
    · rw [List.getD_eq_getElem D.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) _ hf
    · rw [List.getD_eq_default D.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hr

private theorem all_signs (xs : List Occurrence) (h : ∀ a ∈ xs, a.factor.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)}
    (hm : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) = some os) :
    ∀ o ∈ os, o.1 = false := by
  induction xs generalizing os with
  | nil => simp at hm; subst os; simp
  | cons a xs ih =>
    cases ha : a.factor.observe bank a.offset a.copy with
    | none => simp [List.mapM_cons,ha] at hm
    | some b =>
      cases hs : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) with
      | none => simp [List.mapM_cons,ha,hs] at hm
      | some bs =>
        simp [List.mapM_cons,ha,hs] at hm
        subst os
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ht
        · exact Factor.observe_sign (h _ List.mem_cons_self) bank a.offset a.copy ha
        · exact ih (fun x hx => h _ (.tail _ hx)) hs o ht

theorem Directory.SignFree.signs {D : Directory} (h : D.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)} (hs : D.observations bank = some os) : ∀ o ∈ os, o.1=false :=
  all_signs D.occurrences (fun _ ha => occurrence_factor h ha) bank hs

private theorem xor_false (xs : List (Bool × Option ℕ)) (h : ∀ x ∈ xs, x.1 = false) :
    (xs.map Prod.fst).foldl Bool.xor false = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.foldl_cons,h a List.mem_cons_self]
    exact ih fun x hx => h x (.tail _ hx)

/-- The local signed sum contributes exactly one on each passing assignment;
this includes every selected zero-valued field coefficient. -/
theorem Directory.SignFree.weight_eq {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.observations bank = some os ∧ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧
      countsValid bank D.reportedCounts os then 1 else 0 := by
  classical
  unfold Directory.weight
  cases hs : D.observations bank with
  | none => simp
  | some os => simp only [Option.some.injEq,exists_eq_left',xor_false os (h.signs bank hs),Bool.false_eq_true,ite_false]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
section
/-! # Stable site order of padded public geometry records

The native sorting key consists of the physical site and the original row
ordinal. Consequently it keeps all records of one site in their original
order, even when several records carry identical payloads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

private def score {s M : ℕ} (tag : Fin M → Fin s) (i : Fin M) :=
  (tag i).val*(2*M) + i.val

private def bucket {s M : ℕ} (tag : Fin M → Fin s) (site : Fin s) :=
  (List.finRange M).filter fun i => decide (tag i = site)

private theorem higher_score {s M : ℕ} {tag : Fin M → Fin s} {i j : Fin M} (h : tag i < tag j) :
    score tag i < score tag j := by
  have hi := i.isLt
  calc
    score tag i < ((tag i).val+1)*(2*M) := by unfold score; rw [Nat.add_mul]; omega
    _ ≤ (tag j).val*(2*M) := Nat.mul_le_mul_right _ h
    _ ≤ score tag j := Nat.le_add_right _ _

private theorem score_injective {s M : ℕ} (tag : Fin M → Fin s) : Function.Injective (score tag) := by
  intro i j he
  have hi : i.val < 2*M := by have := i.isLt; omega
  have hj : j.val < 2*M := by have := j.isLt; omega
  apply Fin.ext
  simpa [score,Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg (· % (2*M)) he

private theorem bucket_sorted {s M : ℕ} (tag : Fin M → Fin s) :
    ((List.finRange s).flatMap (bucket tag)).Pairwise (fun i j => score tag i < score tag j) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro site _
    apply ((List.pairwise_lt_finRange M).filter _).imp_of_mem
    intro i j hi hj h
    have hi' : tag i = site := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = site := by simpa [bucket] using (List.mem_filter.mp hj).2
    simp only [score,hi',hj',Nat.add_lt_add_iff_left]
    exact h
  · apply (List.pairwise_lt_finRange s).imp
    intro a b hab i hi j hj
    have hi' : tag i = a := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = b := by simpa [bucket] using (List.mem_filter.mp hj).2
    exact higher_score (hi' ▸ hj' ▸ hab)

/-- A genuine sorting permutation with the physical radix key enumerates
the same row IDs as the site-by-site stable grouping. -/
theorem sorted_ordinals {s M : ℕ} (tag : Fin M → Fin s) (π : Equiv.Perm (Fin M))
    (sorted : Monotone fun i => 2*(tag (π i)).val*M+(π i).val) :
    List.ofFn π = (List.finRange s).flatMap (fun t => (List.finRange M).filter fun i => decide (tag i = t)) := by
  let out := (List.finRange s).flatMap (bucket tag)
  have hstrict := bucket_sorted tag
  have hp : (List.ofFn π).Perm out := by
    apply (List.perm_ext_iff_of_nodup ?_ ?_).mpr
    · intro i
      have hin : i ∈ List.ofFn π := List.mem_ofFn.mpr ⟨π.symm i,π.apply_symm_apply i⟩
      have hout : i ∈ out := List.mem_flatMap.mpr ⟨tag i,List.mem_finRange _,by simp [bucket]⟩
      exact iff_of_true hin hout
    · rw [List.ofFn_eq_map]
      exact (List.nodup_finRange _).map π.injective
    · exact hstrict.imp (fun h he => by subst he; exact (lt_irrefl _ h))
  apply hp.eq_of_pairwise (le := fun i j => score tag i ≤ score tag j)
  · intro i j _ _ h₁ h₂
    exact score_injective tag (le_antisymm h₁ h₂)
  · apply List.pairwise_ofFn.mpr
    intro i j h
    simpa only [score,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using sorted h.le
  · exact hstrict.imp le_of_lt

/-- Carry any payload through the stable index sort, without needing it to be
comparable or injective. -/
theorem sorted_payloads {X : Type*} {s M : ℕ} (site : X → Fin s) (data : Fin M → X)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*(site (data (π i))).val*M+(π i).val) :
    List.ofFn (fun i => data (π i)) =
      (List.finRange s).flatMap fun t => (List.ofFn data).filter fun x => decide (site x = t) := by
  have h := congrArg (List.map data) (sorted_ordinals (fun i => site (data i)) π sorted)
  simpa only [List.map_ofFn,List.map_flatMap,List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def] using h

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySitePrefix
section
/-! # Real record prefix after the public stable site sort

The final key is used only for padding. In particular the last actual site
keeps every record, even when that site denotes an inactive physical cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

variable {A : Type*} {sites : ℕ}

/-- Physical sort key, reserving one site strictly beyond all real site names. -/
def rowKey (raw : List (Fin sites × A)) (i : ℕ) : ℕ :=
  if h : i < raw.length then raw[i].1.val else sites

private def placedSite : Option (Fin sites × A) → Fin (sites+1)
  | some z => z.1.castSucc
  | none => Fin.last sites

private theorem placed_key (raw : List (Fin sites × A)) (i : ℕ) :
    (placedSite raw[i]?).val = rowKey raw i := by
  by_cases h : i < raw.length
  · simp [rowKey,h,placedSite]
  · simp [rowKey,h,placedSite]

private theorem padded_list {X : Type*} (raw : List X) {M : ℕ} (fit : raw.length ≤ M) :
    List.ofFn (fun i : Fin M => raw[i.val]?) = raw.map some ++ List.replicate (M-raw.length) none := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases h : i < raw.length
    · simp [List.getElem_append_left (by simpa using h : i < (raw.map some).length),
        List.getElem?_eq_getElem h]
    · simp [List.getElem_append_right (by simpa using Nat.le_of_not_lt h : (raw.map some).length ≤ i),
        List.getElem?_eq_none (by omega : raw.length ≤ i)]

private theorem real_rows (t : Fin sites) (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = t.castSucc))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = (raw.filterMap (fun z => if z.1=t then some z.2 else none)).map some := by
  induction raw with
  | nil => simp [placedSite,Ne.symm (Fin.castSucc_ne_last t)]
  | cons z zs ih =>
    by_cases h : z.1 = t <;> simp_all [placedSite]

private theorem padding_rows (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = Fin.last sites))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = List.replicate pads none := by
  induction raw with
  | nil => simp [placedSite]
  | cons z zs ih =>
    have hz : placedSite (some z) ≠ Fin.last sites := Fin.castSucc_ne_last _
    simpa only [List.map_cons,List.cons_append,List.filter_cons,decide_eq_false hz,
      Bool.false_eq_true,↓reduceIte] using ih

private theorem take_indices {X : Type*} {M k : ℕ} (fit : k ≤ M) (f : Fin M → X) :
    (List.ofFn f).take k = List.ofFn (fun i : Fin k => f (Fin.castLE fit i)) := by
  apply List.ext_getElem
  · simp [fit]
  · intro i hi hj; simp

/-- The real output prefix of a full padded sorting network is the site-major
concatenation of the chronological per-site records. The theorem covers
empty lists, empty sites, and repeated words at the same site. -/
theorem sorted_prefix (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    List.ofFn (fun j : Fin raw.length => raw[(π (Fin.castLE fit j)).val]?.map Prod.snd) =
      ((List.finRange sites).flatMap
        (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).map some := by
  let f := fun i : Fin M => raw[i.val]?
  let proj := fun x : Option (Fin sites × A) => x.map Prod.snd
  let g := fun t : Fin sites => raw.filterMap (fun z => if z.1=t then some z.2 else none)
  have hs : Monotone fun i => 2*(placedSite (f (π i))).val*M+(π i).val := by
    simpa only [f,placed_key] using sorted
  have full := congrArg (List.map proj) (sorted_payloads placedSite f π hs)
  have expanded : List.ofFn (fun i : Fin M => proj (f (π i))) =
      ((List.finRange sites).flatMap g).map some ++ List.replicate (M-raw.length) none := by
    simpa only [f,proj,List.map_ofFn,Function.comp_def,padded_list raw fit,
      List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,List.map_flatMap,real_rows,padding_rows,g] using full
  have hlen := congrArg List.length expanded
  simp only [List.length_ofFn,List.length_append,List.length_replicate] at hlen
  have hsize : (((List.finRange sites).flatMap g).map some).length = raw.length := by omega
  rw [← take_indices fit (fun i : Fin M => proj (f (π i))),expanded]
  change (((List.finRange sites).flatMap g).map some ++ _).take raw.length = _
  rw [← hsize,List.take_append_of_le_length (le_refl _),List.take_length]

/-- Exactly the original number of real payloads is emitted by the stable sort. -/
theorem sorted_prefix_length (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    ((List.finRange sites).flatMap
      (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).length = raw.length := by
  have eq := congrArg List.length (sorted_prefix raw fit π sorted)
  simpa only [List.length_ofFn,List.length_map] using eq.symm

/-- The row at every real output slot names an actual input row. Its payload
is precisely the word fetched at this ordinal of the site-major stream. -/
theorem sorted_prefix_get (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val)
    (j : Fin raw.length) :
    let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
    ∃ h : (π (Fin.castLE fit j)).val < raw.length,
      out[j.val]? = some (raw[(π (Fin.castLE fit j)).val]'h).2 := by
  let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
  have ho : j.val < out.length := (sorted_prefix_length raw fit π sorted).symm ▸ j.isLt
  let read := fun i : Fin raw.length => raw[(π (Fin.castLE fit i)).val]?.map Prod.snd
  have eq : List.ofFn read = out.map some := sorted_prefix raw fit π sorted
  have hget := congrArg (fun l : List (Option A) => l[j.val]?) eq
  have hj : j.val < (List.ofFn read).length := by simp
  have hmap : j.val < (out.map some).length := by simpa using ho
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hmap,List.getElem_ofFn,List.getElem_map] at hget
  have hval : raw[(π (Fin.castLE fit j)).val]?.map Prod.snd = some out[j.val] :=
    Option.some.inj hget
  have real : (π (Fin.castLE fit j)).val < raw.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hval
    contradiction
  refine ⟨real,?_⟩
  rw [List.getElem?_eq_getElem real] at hval
  exact (List.getElem?_eq_getElem ho).trans hval.symm

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierCountRanks
section
/-!
# Positions of the end markers in a sorted list of parameter uses

A marker is sorted after all uses of its own label. Its zero-based position
is the number of earlier markers plus the number of uses at labels through
this label. Thus adjacent marker positions recover the entire histogram,
even for an empty run. Lower sort-key fields may carry guessed marker
positions: the check against the actual output position forces those guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

variable {U P : Type*} [Fintype U] [Fintype P] {k L : ℕ}

/-- Original unsorted rows consist of uses, one end marker per key, and padding. -/
abbrev Rows (U : Type*) (k : ℕ) (P : Type*) := U ⊕ (Fin k ⊕ P)

/-- Uses precede their marker; all padding lies at the end. -/
def key (label : U → Fin k) : Rows U k P → ℕ
  | .inl u => 2 * (label u).val
  | .inr (.inl i) => 2 * i.val + 1
  | .inr (.inr _) => 2 * k

/-- Number of uses of a given parameter label. -/
def useCount (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u = i)).card

/-- The required position of a given end marker. -/
def markerRank (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u ≤ i)).card + i.val

private theorem filter_lt {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun i => i < j) = Finset.Iio j := by
  ext i
  simp

/-- A sorted bijection of all the records places each marker at its prescribed
rank. There is no choice of order within an equal run that can alter this rank. -/
theorem marker_rank_eq (label : U → Fin k) (order : Fin L ≃ Rows U k P)
    (hm : Monotone (fun j => key label (order j))) (i : Fin k) :
    (order.symm (.inr (.inl i))).val = markerRank label i := by
  classical
  let m := order.symm (.inr (.inl i))
  have atMarker : key label (order m) = 2 * i.val + 1 := by simp [m, key]
  have only {z : Rows U k P} (hz : key label z = 2 * i.val + 1) : z = .inr (.inl i) := by
    rcases z with u | j | p
    · simp only [key] at hz; omega
    · simp only [key] at hz
      have : j = i := Fin.ext (by omega)
      simp [this]
    · simp only [key] at hz; omega
  have comp (j : Fin L) : j < m ↔ key label (order j) < 2 * i.val + 1 := by
    constructor
    · intro h
      have hle := (hm h.le).trans (le_of_eq atMarker)
      apply lt_of_le_of_ne hle
      intro he
      exact h.ne (order.injective ((only he).trans (order.apply_symm_apply _).symm))
    · intro h
      by_contra! hj
      exact (not_lt_of_ge ((le_of_eq atMarker.symm).trans (hm hj))) h
  have left : (Finset.Iio m).card =
      ∑ j : Fin L, if key label (order j) < 2 * i.val + 1 then 1 else 0 := by
    simp_rw [← comp]
    simp [filter_lt]
  rw [Fin.card_Iio] at left
  change m.val = _
  rw [left, order.sum_comp (fun z => if key label z < 2 * i.val + 1 then 1 else 0),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have uses (u : U) : 2 * (label u).val < 2 * i.val + 1 ↔ label u ≤ i := by
    change _ ↔ (label u).val ≤ i.val
    omega
  have markers (j : Fin k) : 2 * j.val + 1 < 2 * i.val + 1 ↔ j < i := by
    change _ ↔ j.val < i.val
    omega
  have pad : ¬ (2 * k < 2 * i.val + 1) := by omega
  simp [key, uses, markers, pad, markerRank, filter_lt]

/-- The first marker has no preceding marker; its position is the first count. -/
theorem markerRank_zero {k : ℕ} (label : U → Fin (k + 1)) :
    markerRank label 0 = useCount label 0 := by
  simp [markerRank, useCount]

/-- Adjacent end markers have one position of their own between the two cumulative counts. -/
theorem markerRank_succ {k : ℕ} (label : U → Fin (k + 1)) (i : Fin k) :
    markerRank label i.succ = markerRank label i.castSucc + 1 + useCount label i.succ := by
  classical
  let s := Finset.univ.filter (fun u => label u ≤ i.castSucc)
  let t := Finset.univ.filter (fun u => label u = i.succ)
  have hset : Finset.univ.filter (fun u => label u ≤ i.succ) = s ∪ t := by
    ext u
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (label u).val ≤ i.val + 1 ↔ (label u).val ≤ i.val ∨ label u = i.succ
    rw [Fin.ext_iff]
    simp only [Fin.val_succ]
    omega
  have disj : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun u hu ht => ?_
    have hle : label u ≤ i.castSucc := (Finset.mem_filter.mp hu).2
    have he : label u = i.succ := (Finset.mem_filter.mp ht).2
    rw [he] at hle
    exact Fin.castSucc_lt_succ.not_ge hle
  simp only [markerRank, useCount, hset, Finset.card_union_of_disjoint disj, Fin.val_succ, Fin.val_castSucc]
  change s.card + t.card + (i.val + 1) = s.card + i.val + 1 + t.card
  omega

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end
