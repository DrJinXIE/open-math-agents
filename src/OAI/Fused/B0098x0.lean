-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0073
import Mathlib.Data.List.Nodup
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import OAI.Computability.VPVNP.RAMTapeInputParametersWidth

-- SOURCE OAI.Computability.VPVNP.ParseHistogram
section
/-!
# Production histograms for ordered grammar parses

In §§8.1 and 9.3 of *VP and VNP differ over every field*, each occurrence of a production
adds one to its label's exponent. The paired-word coefficient counts an ordered tree
together with a bijection from its leaves to the positions of the queried word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {V H : Type*} {n m : ℕ}

/-- The exponent of each terminal or binary production label in a given ordered parse. -/
noncomputable def histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    GrammarLabel V H n →₀ ℕ :=
  match d, p with
  | ⟨0, _⟩, .leaf v => Finsupp.single (.inl (h, v)) 1
  | ⟨k + 1, hk⟩, .node b i j left right =>
    Finsupp.single (.inr ⟨⟨k + 1, hk⟩, h, b, i, j⟩) 1 +
      histogram (leftDegree ⟨k + 1, hk⟩ b) i left +
      histogram (rightDegree ⟨k + 1, hk⟩ b) j right
termination_by d.val
decreasing_by
  all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- Every occurrence contributes its own label, and multiplication adds the occurrences. -/
theorem universalGrammar_weight_eq_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (universalGrammar V H n).weight d h p = monomial (histogram d h p) (1 : ℤ) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [histogram, weight_leaf]
        rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [histogram, weight_node,
          ih (leftDegree d b) (leftDegree_lt d b) i l,
          ih (rightDegree d b) (rightDegree_lt d b) j r]
        simp [universalGrammar, X, d]

/-- A parse with `d.val + 1` leaves uses `d.val` internal labels and one terminal label per leaf. -/
theorem histogram_degree (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (histogram d h p).degree = 2 * d.val + 1 := by
  classical
  have hom := universalGrammar_weight_isHomogeneous d h p
  rw [universalGrammar_weight_eq_histogram] at hom
  apply (hom.degree_eq_sum_deg_support (s := histogram d h p) ?_).symm
  simp

theorem histogram_sum [Fintype V] [Fintype H] (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ∑ label, histogram d h p label = 2 * d.val + 1 := by
  rw [← Finsupp.degree_eq_sum, histogram_degree]

/-- One of the choices counted in the coefficient query, retaining the ordered tree
and its bijective assignment to the paired bit positions. -/
abbrev ParseChoice (H : Type*) (d : Fin n) (x : Fin m → Bool) :=
  Σ p : OrderedParse (Fin m × Bool) H d.val, LeafBijection p.leaves (fun i => (i, x i))

/-- The query polynomial `Bₓ` is the integer sum of the histogram monomials of its parses. -/
theorem labelQuery_eq_sum_histogram [Fintype H] (d : Fin n) (h : H) (x : Fin m → Bool) :
    labelQuery d h x = ∑ a : ParseChoice H d x, monomial (histogram d h a.1) 1 := by
  rw [labelQuery, coeff_eval_paired_bijections, Fintype.sum_sigma]
  simp_rw [universalGrammar_weight_eq_histogram]

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedCounterPreorder
section
/-!
# Preorder choices for the coefficient counter

A terminal choice names its input position. The terminal bit comes from that
position in the assembled word. A binary choice gives the ordered child states
and their split. Its legal range depends on the pending subtree's degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open ParseGrammar

variable {n m : ℕ} {H : Type*}

/-- Branch data at one pending node. The stack determines the required constructor. -/
inductive Token (m : ℕ) (H : Type*) where
  | terminal (position : Fin m)
  | binary (split : ℕ) (leftState rightState : H)
  deriving DecidableEq

/-- Serialize an ordered parse by visiting the parent before either child. -/
def preorder {d : ℕ} : OrderedParse (Fin m × Bool) H d → List (Token m H)
  | .leaf v => [.terminal v.1]
  | .node b i j left right => .binary b.val i j :: (preorder left ++ preorder right)

@[simp] theorem length_preorder {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) :
    (preorder p).length = 2 * d + 1 := by
  induction p with
  | leaf => rfl
  | node b _ _ _ _ hl hr =>
    simp [preorder, hl, hr]
    have := b.isLt
    omega

/-- Every terminal of the parse reads the bit in its specified position. -/
def Agrees (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) : Prop :=
  ∀ v ∈ p.leaves, v.2 = x v.1

@[simp] theorem agrees_leaf (x : Fin m → Bool) (v : Fin m × Bool) :
    Agrees x (OrderedParse.leaf (H := H) v) ↔ v.2 = x v.1 := by
  simp [Agrees, OrderedParse.leaves]

@[simp] theorem agrees_node (x : Fin m → Bool) {d : ℕ} (b : Fin (d + 1)) (i j : H)
    (left : OrderedParse (Fin m × Bool) H b.val) (right : OrderedParse (Fin m × Bool) H (d - b.val)) :
    Agrees x (.node b i j left right) ↔ Agrees x left ∧ Agrees x right := by
  simp [Agrees, OrderedParse.leaves, or_imp, forall_and]

/-- Decode one tree and return the unconsumed choices. -/
def readTree (x : Fin m → Bool) : (d : ℕ) → List (Token m H) →
    Option (OrderedParse (Fin m × Bool) H d × List (Token m H))
  | 0, .terminal j :: more => some (.leaf (j, x j), more)
  | k + 1, .binary b i j :: more => do
    if hb : b < k + 1 then
      let (left, rest) ← readTree x b more
      let (right, tail) ← readTree x (k - b) rest
      return (.node ⟨b, hb⟩ i j left right, tail)
    else none
  | _, _ => none
termination_by d _ => d
decreasing_by all_goals omega

theorem readTree_preorder (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (hp : Agrees x p) (tail : List (Token m H)) :
    readTree x d (preorder p ++ tail) = some (p, tail) := by
  induction p generalizing tail with
  | leaf v =>
    rw [agrees_leaf] at hp
    obtain ⟨j, v⟩ := v
    change v = x j at hp
    subst v
    simp [preorder, readTree]
  | node b i j left right hl hr =>
    obtain ⟨hl', hr'⟩ := (agrees_node ..).mp hp
    simp [preorder, List.append_assoc, readTree, b.isLt, hl hl', hr hr']

theorem readTree_sound (x : Fin m → Bool) (d : ℕ) (ts : List (Token m H))
    (p : OrderedParse (Fin m × Bool) H d) (tail : List (Token m H))
    (hr : readTree x d ts = some (p, tail)) :
    Agrees x p ∧ ts = preorder p ++ tail := by
  induction d using Nat.strong_induction_on generalizing ts tail with
  | h d ih =>
    cases d with
    | zero =>
      cases ts with
      | nil => simp [readTree] at hr
      | cons t more =>
        cases t with
        | binary => simp [readTree] at hr
        | terminal j =>
          simp [readTree] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp [preorder]
    | succ k =>
      cases ts with
      | nil => simp [readTree] at hr
      | cons t more =>
        cases t with
        | terminal => simp [readTree] at hr
        | binary b i j =>
          by_cases hb : b < k + 1
          · cases hl : readTree x b more with
            | none => simp [readTree, hb, hl] at hr
            | some l =>
              obtain ⟨left, rest⟩ := l
              cases hright : readTree x (k - b) rest with
              | none => simp [readTree, hb, hl, hright] at hr
              | some r =>
                obtain ⟨right, endBits⟩ := r
                simp [readTree, hb, hl, hright] at hr
                obtain ⟨rfl, rfl⟩ := hr
                obtain ⟨h₁, e₁⟩ := ih b hb more left rest hl
                obtain ⟨h₂, e₂⟩ := ih (k - b) (by omega) rest right endBits hright
                simp [h₁, h₂, preorder, e₁, e₂, List.append_assoc]
          · simp [readTree, hb] at hr

/-- Leaf locations encountered by the mark array, in visitation order. -/
def positions (ts : List (Token m H)) : List (Fin m) :=
  ts.filterMap fun
    | .terminal j => some j
    | .binary .. => none

@[simp] theorem positions_preorder {d : ℕ} (p : OrderedParse (Fin m × Bool) H d) :
    positions (preorder p) = p.leaves.map Prod.fst := by
  induction p with
  | leaf => rfl
  | node b i j l r hl hr =>
    simpa [positions, preorder, OrderedParse.leaves, List.filterMap_append] using
      congrArg₂ List.append hl hr

private theorem agrees_of_bijection (x : Fin m → Bool) {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (e : LeafBijection p.leaves (fun j => (j, x j))) : Agrees x p := by
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  rw [e.property i]

private theorem marks_of_bijection {d : ℕ} (p : OrderedParse (Fin m × Bool) H d)
    (x : Fin m → Bool) (e : LeafBijection p.leaves (fun j => (j, x j))) :
    (positions (preorder p)).Nodup := by
  rw [positions_preorder, List.nodup_iff_injective_getElem]
  intro i j he
  let i' : Fin p.leaves.length := ⟨i.val, by simpa using i.isLt⟩
  let j' : Fin p.leaves.length := ⟨j.val, by simpa using j.isLt⟩
  have he' : e.val i' = e.val j' := by
    have hx := congrArg Prod.fst (e.property i')
    have hy := congrArg Prod.fst (e.property j')
    refine hx.symm.trans ((Eq.trans ?_ hy))
    simpa [i', j', List.get_eq_getElem] using he
  exact Fin.ext (congrArg (fun a : Fin p.leaves.length => a.val) (e.val.injective he'))

private noncomputable def bijectionOfMarks {d : ℕ} (hsize : d + 1 = m)
    (p : OrderedParse (Fin m × Bool) H d) (x : Fin m → Bool) (ha : Agrees x p)
    (hn : (positions (preorder p)).Nodup) : LeafBijection p.leaves (fun j => (j, x j)) := by
  let loc (i : Fin p.leaves.length) := (p.leaves.get i).1
  have hb : Function.Bijective loc := by
    apply (Fintype.bijective_iff_injective_and_card loc).2
    refine ⟨?_, by simp [hsize]⟩
    rw [positions_preorder, List.nodup_iff_injective_getElem] at hn
    intro i j hij
    apply Fin.ext
    let i' : Fin (p.leaves.map Prod.fst).length := ⟨i.val, by simpa using i.isLt⟩
    let j' : Fin (p.leaves.map Prod.fst).length := ⟨j.val, by simpa using j.isLt⟩
    exact congrArg (fun a : Fin (p.leaves.map Prod.fst).length => a.val) (@hn i' j' (by simpa [loc, i', j', List.get_eq_getElem] using hij))
  refine ⟨Equiv.ofBijective loc hb, fun i => Prod.ext rfl ?_⟩
  exact ha _ (List.get_mem ..)

/-- Complete decoder with the distinct-position check used by the counter.
The computation returns the unique decoded parse and rejects trailing tokens. -/
def checkedTree (x : Fin m → Bool) (d : ℕ) (ts : List (Token m H)) :
    Option (OrderedParse (Fin m × Bool) H d) := do
  let (p, tail) ← readTree x d ts
  if tail.isEmpty && decide (positions ts).Nodup then return p else none

theorem checkedTree_eq_some_iff (x : Fin m → Bool) {d : ℕ} (ts : List (Token m H))
    (p : OrderedParse (Fin m × Bool) H d) :
    checkedTree x d ts = some p ↔
      Agrees x p ∧ ts = preorder p ∧ (positions ts).Nodup := by
  constructor
  · intro h
    cases hr : readTree x d ts with
    | none => simp [checkedTree, hr] at h
    | some v =>
      obtain ⟨q, tail⟩ := v
      simp [checkedTree, hr] at h
      obtain ⟨⟨rfl, hn⟩, rfl⟩ := h
      obtain ⟨ha, he⟩ := readTree_sound x d ts q [] hr
      exact ⟨ha, by simpa using he, hn⟩
  · rintro ⟨ha, rfl, hn⟩
    have hr := readTree_preorder x p ha []
    rw [List.append_nil] at hr
    simp [positions_preorder] at hn
    simp [checkedTree, hr, hn]

/-- Accepting token lists retain every ordered parse and its unique matching
leaf bijection. The two domain sizes agree since the parse has exactly one
leaf per bit of the input. -/
noncomputable def choiceEquiv (d : Fin n) (hsize : d.val + 1 = m) (x : Fin m → Bool) :
    {ts : List (Token m H) // (checkedTree x d.val ts).isSome} ≃ ParseChoice H d x where
  toFun t := by
    let p := (checkedTree x d.val t.val).get t.property
    have he : checkedTree x d.val t.val = some p := (Option.some_get _).symm
    have hs := (checkedTree_eq_some_iff ..).1 he
    exact ⟨p, bijectionOfMarks hsize p x hs.1 (hs.2.1 ▸ hs.2.2)⟩
  invFun a := ⟨preorder a.1, by
    rw [(checkedTree_eq_some_iff x _ a.1).2
      ⟨agrees_of_bijection x a.1 a.2, rfl, marks_of_bijection a.1 x a.2⟩]
    rfl⟩
  left_inv t := by
    apply Subtype.ext
    exact ((checkedTree_eq_some_iff ..).1 (Option.some_get t.property).symm).2.1.symm
  right_inv a := by
    have hs := (checkedTree_eq_some_iff x _ a.1).2
      ⟨agrees_of_bijection x a.1 a.2, rfl, marks_of_bijection a.1 x a.2⟩
    have he : (checkedTree x d.val (preorder a.1)).get (by simp [hs]) = a.1 :=
      Option.some.inj ((Option.some_get _).trans hs)
    apply Sigma.ext he
    have := LeafBijection.subsingleton_of_injective a.1.leaves
      (q := fun j : Fin m => (j, x j)) (fun _ _ h => congrArg Prod.fst h)
    exact heq_of_eqRec_eq (congrArg (fun t => LeafBijection t.leaves (fun j => (j, x j))) he)
      (Subsingleton.elim _ _)

end PrimedCounter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedCounterStack
section
/-!
# Stack execution of the primed parser

At each visit the machine pops the pending frame, produces one histogram label,
and pushes zero or two frames. The left child is visited first. The executable
scan below agrees with recursive tree decoding for every continuation stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open ParseGrammar

variable {n m : ℕ} {H : Type*}

/-- One pending grammar node represented by its bounded degree index and nonterminal state. -/
abbrev Frame (n : ℕ) (H : Type*) := Fin n × H
/-- A production histogram key for either a terminal position and bit or a binary split with
its parent and child states. -/
abbrev Label (n m : ℕ) (H : Type*) := GrammarLabel (Fin m × Bool) H n

/-- Pop one frame. The emitted label identifies the counter to increment, and
the replacement frames are prepended to the remaining stack. -/
def step (x : Fin m → Bool) : Frame n H → Token m H → Option (Label n m H × List (Frame n H))
  | (⟨0, _⟩, h), .terminal j => some (.inl (h, j, x j), [])
  | (⟨k + 1, hk⟩, h), .binary b i j =>
    if hb : b < k + 1 then
      let d : Fin n := ⟨k + 1, hk⟩
      let split : Fin d.val := ⟨b, hb⟩
      some (.inr ⟨d, h, split, i, j⟩, [(leftDegree d split, i), (rightDegree d split, j)])
    else none
  | _, _ => none

/-- Execute the flat stream of node choices. Completion requires exhausting
both the input stream and the pending stack at the same visit. -/
def scan (x : Fin m → Bool) : List (Frame n H) → List (Token m H) → Option (List (Label n m H))
  | [], [] => some []
  | [], _ :: _ | _ :: _, [] => none
  | f :: stack, t :: ts => do
    let (a, children) ← step x f t
    let rest ← scan x (children ++ stack) ts
    return a :: rest

/-- The production labels of a tree in visit order. -/
def labels (d : Fin n) (h : H) (p : OrderedParse (Fin m × Bool) H d.val) : List (Label n m H) :=
  match d, p with
  | ⟨0, _⟩, .leaf v => [.inl (h, v)]
  | ⟨k + 1, hk⟩, .node b i j l r =>
    let deg : Fin n := ⟨k + 1, hk⟩
    .inr ⟨deg, h, b, i, j⟩ :: (labels (leftDegree deg b) i l ++ labels (rightDegree deg b) j r)
termination_by d.val
decreasing_by all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- The integer counter vector formed by adding one for each visit. -/
noncomputable def tally (as : List (Label n m H)) : Label n m H →₀ ℕ :=
  (as.map (fun a => Finsupp.single a 1)).sum

@[simp] theorem tally_append (as bs : List (Label n m H)) : tally (as ++ bs) = tally as + tally bs := by
  simp [tally]

theorem tally_labels (d : Fin n) (h : H) (p : OrderedParse (Fin m × Bool) H d.val) :
    tally (labels d h p) = histogram d h p := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p
      simp [labels, histogram, tally]
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [labels, histogram]
        change Finsupp.single (.inr ⟨d, h, b, i, j⟩) 1 +
          tally (labels (leftDegree d b) i l ++ labels (rightDegree d b) j r) = _
        rw [tally_append, ih _ (leftDegree_lt d b) i l, ih _ (rightDegree_lt d b) j r]
        exact (add_assoc ..).symm

/-- Unrolling one root in a continuation stack consumes exactly one encoded
tree. This also handles malformed or truncated inputs and unused trailing choices. -/
theorem scan_cons (x : Fin m → Bool) (d : Fin n) (h : H) (stack : List (Frame n H))
    (ts : List (Token m H)) :
    scan x ((d, h) :: stack) ts =
      ((readTree x d.val ts).bind fun (p, tail) =>
        (scan x stack tail).map (fun rest => labels d h p ++ rest)) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h stack ts with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases ts with
    | nil => cases k <;> simp [scan, readTree]
    | cons t more =>
      cases k with
      | zero =>
        cases t with
        | binary => simp [scan, step, readTree]
        | terminal j =>
          cases hh : scan x stack more <;> simp [scan, step, readTree, labels, hh]
      | succ k =>
        cases t with
        | terminal => simp [scan, step, readTree]
        | binary b i j =>
          by_cases hb : b < k + 1
          · let d : Fin n := ⟨k + 1, hk⟩
            let b' : Fin d.val := ⟨b, hb⟩
            have hl := ih (leftDegree d b') (leftDegree_lt d b') i
              ((rightDegree d b', j) :: stack) more
            have hr := ih (rightDegree d b') (rightDegree_lt d b') j stack
            cases hh₁ : readTree x b more with
            | none =>
              simp [leftDegree, hh₁, d, b'] at hl
              simp [scan, step, readTree, hb, hh₁, hl, leftDegree]
            | some v =>
              obtain ⟨l, rest⟩ := v
              cases hh₂ : readTree x (k - b) rest with
              | none =>
                specialize hr rest
                simp [rightDegree, d, b', hh₂] at hr
                simp [leftDegree, d, b', hh₁, hr, rightDegree] at hl
                simp [scan, step, readTree, hb, hh₁, hh₂, hl, leftDegree, rightDegree]
              | some v =>
                obtain ⟨r, tail⟩ := v
                specialize hr rest
                simp [rightDegree, d, b', hh₂] at hr
                simp [leftDegree, d, b', hh₁, hr, rightDegree] at hl
                cases ht : scan x stack tail <;>
                  simp_all [scan, step, readTree, labels, leftDegree, rightDegree, List.append_assoc]
          · simp [scan, step, readTree, hb]

/-- An empty continuation stack cannot accept trailing choices. -/
theorem scan_nil (x : Fin m → Bool) (ts : List (Token m H)) :
    scan (n := n) x [] ts = if ts = [] then some [] else none := by cases ts <;> rfl

/-- Complete traversal from the prescribed root emits exactly the labels of
the unique parse recovered from this list of choices. -/
theorem scan_root (x : Fin m → Bool) (d : Fin n) (h : H) (ts : List (Token m H)) :
    scan x [(d,h)] ts = ((readTree x d.val ts).bind fun (p, tail) =>
      if tail.isEmpty then some (labels d h p) else none) := by
  rw [scan_cons]
  cases hr : readTree x d.val ts with
  | none => rfl
  | some v =>
    obtain ⟨p, tail⟩ := v
    cases tail <;> simp [scan]

/-- Linear mark checks and the stack traversal have the same acceptance
predicate as the recursive reader; every accepted tree supplies its histogram. -/
theorem scan_marked (x : Fin m → Bool) (d : Fin n) (h : H) (ts : List (Token m H)) :
    (if (positions ts).Nodup then (scan x [(d,h)] ts).map tally else none) =
      (checkedTree x d.val ts).map (histogram d h) := by
  rw [scan_root]
  cases hr : readTree x d.val ts with
  | none => simp [checkedTree, hr]
  | some v =>
    obtain ⟨p, tail⟩ := v
    cases tail <;> by_cases hn : (positions ts).Nodup <;> simp [checkedTree, hr, hn, tally_labels]

end PrimedCounter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrammarSize
section
/-! # Size bounds for the ordered circuit grammar

A tree at layer `d` has `d` binary productions and `d + 1` terminals. There
are Catalan many ordered shapes, two state choices at each binary production,
and one variable choice at each terminal. The labels are shared among all parses.
-/

namespace OAI
namespace Computability
namespace VPVNP

open ParseGrammar

variable (V H : Type*) [Fintype V] [Fintype H]

/-- Number of ordered parses with fixed root state. -/
theorem card_orderedParse (d : ℕ) : Fintype.card (OrderedParse V H d) =
    catalan d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa using Fintype.card_congr (OrderedParse.leafEquiv (V := V) (H := H))
    | succ d =>
      rw [Fintype.card_congr (OrderedParse.nodeEquiv (V := V) (H := H) d),
        Fintype.card_sigma, catalan_succ, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      have hsplit : b.val ≤ d := Nat.le_of_lt_succ b.isLt
      simp only [Fintype.card_prod, ih b.val b.isLt, ih (d - b.val) (by omega)]
      have hs : 2 * (d + 1) = 2 * b.val + 2 * (d - b.val) + 1 + 1 := by omega
      have hv : d + 1 + 1 = (b.val + 1) + (d - b.val + 1) := by omega
      simp only [hs, hv, pow_add, pow_one]
      ring

/-- The shape count at layer `d` is at most `4 ^ d`. -/
theorem catalan_le_four_pow (d : ℕ) : catalan d ≤ 4 ^ d := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow d)

/-- A bound on the number of parses prior to imposing a coefficient query. -/
theorem card_orderedParse_le (d : ℕ) : Fintype.card (OrderedParse V H d) ≤
    4 ^ d * Fintype.card H ^ (2 * d) * Fintype.card V ^ (d + 1) := by
  rw [card_orderedParse]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (catalan_le_four_pow d))

/-- The grammar has polynomially many scalar labels in the variable count, the
state count and the degree cutoff. -/
theorem card_grammarLabel_le (n : ℕ) : Fintype.card (GrammarLabel V H n) ≤
    Fintype.card H * Fintype.card V + n ^ 2 * Fintype.card H ^ 3 := by
  rw [card_grammarLabel]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  calc
    (∑ d : Fin n, d.val) ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun d _ => d.isLt.le
    _ = n ^ 2 := by simp [pow_two]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrammarCoefficientBounds
section
/-!
# Bounds for the coefficients of the label equations

The coefficient of a label monomial in the integer query `Bₓ` counts ordered
parses with that exact histogram whose terminals match the input word. The number
of such trees bounds every coefficient uniformly over subsequent choices of scalars.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar
open scoped Classical

variable {H : Type*} [Fintype H] {n m : ℕ}

/-- The integer label coefficient counts matching trees, once per ordered parse. -/
theorem coeff_labelQuery_eq_card (d : Fin n) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H n →₀ ℕ) :
    (labelQuery d h x).coeff e =
      ((Finset.univ.filter fun p : OrderedParse (Fin m × Bool) H d.val ↦
        (p.leaves : Multiset (Fin m × Bool)) = (List.ofFn (fun i ↦ (i, x i)) : Multiset _) ∧
          histogram d h p = e).card : ℤ) := by
  classical
  rw [labelQuery, pairedExponent,
    coeff_eval_query_multiset (universalGrammar (Fin m × Bool) H n) d h (fun i ↦ (i, x i)),
    coeff_sum, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all [coeff_monomial]

/-- Every queried coefficient is nonnegative and at most the total count of ordered
parses. In particular its bit length is bounded independently of field constants. -/
theorem coeff_labelQuery_bounds (d : Fin n) (h : H) (x : Fin m → Bool)
    (e : GrammarLabel (Fin m × Bool) H n →₀ ℕ) :
    0 ≤ (labelQuery d h x).coeff e ∧
      (labelQuery d h x).coeff e ≤
        (4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card (Fin m × Bool) ^ (d.val + 1) : ℕ) := by
  rw [coeff_labelQuery_eq_card]
  constructor
  · positivity
  · exact_mod_cast (Finset.card_filter_le _ _).trans
      (Finset.card_univ.le.trans (card_orderedParse_le (Fin m × Bool) H d.val))

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersWidthCost
section
/-!
# Cost of computing the incident width

The exact instruction count includes every copy, multiplication and scratch clear. The
largest term is proportional to the payload `(d+10)^4 * H * (d+1).choose 2`, which gives
a degree-seven bound in the combined address and bucket sizes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

open Tally

/-- Total instruction count of the four stages, grouped by the intermediate register values. -/
theorem work_eq (d H : ℕ) :
    program.work (initial d H) =
      548 + 14*d + 15*(d+10) + 20*(d+10)^2 + 93*(d+10)^4 + 5*d.choose 2 +
        7*(H*(d+1).choose 2) + 6*H + 207*((d+10)^4*(H*(d+1).choose 2)) + 2*(d+1).choose 2 := by
  rw [work_program]
  simp (config := { decide := true }) [wordProgram, payloadProgram, countProgram, cleanup,
    words, initial, payloads, counted]
  ring

private theorem choose_two_le_square (n : ℕ) : n.choose 2 ≤ n^2 := by
  rw [Nat.choose_two_right, pow_two]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem work_le_seventh (d H : ℕ) : program.work (initial d H) ≤ 917*(d+H+11)^7 := by
  let B := d + H + 11
  have hB : 0 < B := by dsimp [B]; omega
  have mono {i j : ℕ} (h : i ≤ j) : B^i ≤ B^j := Nat.pow_le_pow_right hB h
  have ht : d + 10 ≤ B := by dsimp [B]; omega
  have hh : H ≤ B := by dsimp [B]; omega
  have hs : (d+10)^2 ≤ B^2 := Nat.pow_le_pow_left ht _
  have hw : (d+10)^4 ≤ B^4 := Nat.pow_le_pow_left ht _
  have hL : (d+1).choose 2 ≤ B^2 :=
    (choose_two_le_square _).trans (Nat.pow_le_pow_left (by omega) _)
  have hJ : d.choose 2 ≤ B^2 :=
    (choose_two_le_square _).trans (Nat.pow_le_pow_left (by omega) _)
  have hblocks : H * (d+1).choose 2 ≤ B^3 := by
    calc
      _ ≤ B * B^2 := Nat.mul_le_mul hh hL
      _ = B^3 := by ring
  have hpayload : (d+10)^4 * (H*(d+1).choose 2) ≤ B^7 := by
    calc
      _ ≤ B^4 * B^3 := Nat.mul_le_mul hw hblocks
      _ = B^7 := by ring
  have h1 : 1 ≤ B^7 := (by simpa using mono (by decide : 0 ≤ 7))
  have h2 : B ≤ B^7 := by simpa using mono (by decide : 1 ≤ 7)
  have h3 := mono (by decide : 2 ≤ 7)
  have h4 := mono (by decide : 3 ≤ 7)
  have h5 := mono (by decide : 4 ≤ 7)
  rw [work_eq]
  change _ ≤ 917 * B^7
  omega

/-- Bound used by the fixed live-validator clock. -/
theorem work_le (d H : ℕ) : program.work (initial d H) ≤ 10^12 * (d+H+11)^12 :=
  (work_le_seventh d H).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI
end
