-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0289
import OAI.Fused.B0155x0
import OAI.Fused.B0291a
import OAI.Fused.B0290
import OAI.Fused.B0107x0

-- SOURCE OAI.Computability.BorderVNP.ParseBatchChildren
section
/-! # The physical child-address verifier for an ordered parse block

Each production requests two rows at its preorder child positions. The payload
is the declared layer and state. Canonical formatting, the root and interval
tests, and both sorted reads together certify the entire raw block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchChildren

open VPVNP VPVNP.VerifierNetwork ParseRecords ParseBatchSort ParseBatchLookup ParseBatchTrees
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n : ℕ}

/-- Physical input and output fields available after running the local row verifier. -/
abbrev Live (m g n : ℕ) (d : Fin n) := RowPins m g n d ⊕ (Fin (2*d.val+1) × BitSlot (workingWidth m g n))

private def tabWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j =>
  (rawWord (workingWidth m g n) k j).rename (fun t => .inl (u,t))

private def reqWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j => .input (.inr (u,.inr (k,j)))

/-- Each table payload and requested payload consists of a layer word and a state word. -/
def columns (m g : ℕ) (d : Fin n) : TwoReads.Columns (Live m g n d) (2*d.val+1)
    (workingWidth m g n) (workingWidth m g n + workingWidth m g n) where
  table u := prepend (tabWord m g d u 1) (tabWord m g d u 0)
  active u := .input (.inr (u,.inl true))
  address u s := reqWord m g d u (if s then 3 else 0)
  payload u s := prepend (reqWord m g d u (if s then 4 else 1))
    (reqWord m g d u (if s then 5 else 2))

private theorem columns_size (m g : ℕ) (d : Fin n) : TwoReads.UnitFields (columns m g d) := by
  have ht (u : Fin (2*d.val+1)) (k : Fin 6) (j) : (tabWord m g d u k j).size ≤ 1 := by
    simp [tabWord, rawWord_size]
  refine ⟨fun u => forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
    (tabWord m g d u 1) (tabWord m g d u 0) (ht u 1) (ht u 0), fun _ => le_rfl,
    fun _ _ _ => le_rfl, ?_⟩
  intro u s
  apply forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
  · exact fun _ => le_rfl
  · exact fun _ => le_rfl

private theorem prepend_eq_iff {w a : ℕ} {u v : Fin a → Bool} {x y : Fin w → Bool} :
    prepend u x = prepend v y ↔ value u = value v ∧ value x = value y := by
  constructor
  · intro h
    have hi := congrArg (· ∘ highPin w) h
    have lo := congrArg (· ∘ lowPin a) h
    rw [high_prepend, high_prepend] at hi
    rw [low_prepend, low_prepend] at lo
    exact ⟨congrArg value hi, congrArg value lo⟩
  · rintro ⟨hi,lo⟩
    rw [value_injective _ hi, value_injective _ lo]

private theorem child_checks_iff (d : Fin n) (h : Fin g)
    (z : RowPins m g n d → Bool)
    (rs : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hz : ∀ u, unpack m g n (fieldsOfBits fun j => z (u,j)) = some (rs u)) :
    TwoReads.Checks (columns m g d) ((rowFrame m d h).withInput.eval z) ↔
      ∀ u, ∀ q ∈ childRequests u.val (rs u), ∃ t : Fin (2*d.val+1),
        t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  let E := fun e : Expr (Live m g n d) => e.eval ((rowFrame m d h).withInput.eval z)
  have tab (u : Fin (2*d.val+1)) (k : Fin 6) :
      value (E ∘ tabWord m g d u k) = (pack (rs u)).word k := by
    have he : E ∘ tabWord m g d u k = fun j =>
        (rawWord (workingWidth m g n) k j).eval (fun t => z (u,t)) := by
      funext j
      simp [E, tabWord]
    rw [he, ← unpack_eq_some_iff.mp (hz u)]
    exact rawWord_value (by dsimp [workingWidth]; omega) k (fun t => z (u,t))
  have td (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 1) = depth (rs u) := by
    rw [tab]
    cases rs u <;> rfl
  have ts (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 0) = (state (rs u)).val := by
    rw [tab]
    cases rs u <;> rfl
  have tag (u : Fin (2*d.val+1)) : E ((columns m g d).active u) = (pack (rs u)).binary := by
    change (rowFrame m d h).withInput.eval z (.inr (u,.inl true)) = _
    rw [Frame.withInput_eval_inr, rowFrame_tag, ← unpack_eq_some_iff.mp (hz u)]
    rfl
  unfold TwoReads.Checks
  apply forall_congr'
  intro u
  rcases hr : rs u with t | ⟨a,v,b,i,j⟩
  · have ha := tag u
    rw [hr] at ha
    change (∀ s, E ((columns m g d).active u) = true → _) ↔ _
    simp [ha, pack, childRequests]
  · have hp := hz u
    rw [hr] at hp
    have ha := tag u
    rw [hr] at ha
    have hc (k : Fin 6) :
        value (E ∘ reqWord m g d u k) = requestValues u.val a b i j k := by
      have he : E ∘ reqWord m g d u k = fun t => (rowFrame m d h).eval z (u,.inr (k,t)) := by
        funext t
        exact Frame.withInput_eval_inr ..
      rw [he]
      exact rowFrame_requestWords m d h u z a v i j b hp k
    change (∀ s, E ((columns m g d).active u) = true → ∃ t : Fin (2*d.val+1),
      t.val = value (E ∘ (columns m g d).address u s) ∧
      E ∘ (columns m g d).table t = E ∘ (columns m g d).payload u s) ↔ _
    change E ((columns m g d).active u) = true at ha
    rw [ha]
    simp only [true_implies, Bool.forall_bool, columns, Bool.false_eq_true, ite_false, ite_true,
      map_prepend, prepend_eq_iff, td, ts, hc, childRequests, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    change ((∃ t : Fin (2*d.val+1), t.val = u.val+1 ∧ depth (rs t) = b.val ∧ (state (rs t)).val = i.val) ∧
      ∃ t : Fin (2*d.val+1), t.val = u.val+2*(b.val+1) ∧ depth (rs t) = a.val-1-b.val ∧
        (state (rs t)).val = j.val) ↔ _
    simp only [Fin.val_eq_val]


private noncomputable def localChecks (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (RowPins m g n d) Unit :=
  (rowFrame m d h).step fun _ => ParseBatchVerifier.every
    (fun u : Fin (2*d.val+1) => .input (u,.inl false))

private noncomputable def reads (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  TwoReads.frame (rowFrame m d h).withInput (by omega) (columns m g d)

/-- The one-tree shared-gate child verifier. Its inputs are precisely the physical
raw rows, with no additional guessed answers. -/
noncomputable def childFrame (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  (Crossing.parallelFrame (localChecks m d h) (reads m d h)).step fun _ =>
    .and (.input (.inl ())) (.input (.inr ()))

/-- Acceptance on arbitrary raw bits is equivalent to canonical decoding and all
typed preorder structure tests. -/
theorem childFrame_eval (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (childFrame m d h).eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs := by
  let z : RowPins m g n d → Bool := fun ij => bs ij.1 ij.2
  have hwidth : 2*d.val+1 ≤ 2^workingWidth m g n := by
    have hw := workingWidth_bound m g n
    have hn : n ≤ max m (max g n) := (le_max_right g n).trans (le_max_right m _)
    have hd := d.isLt
    omega
  change (childFrame m d h).eval z () = true ↔ _
  rw [structure_iff_rows]
  simp only [childFrame, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, localChecks,
    ParseBatchVerifier.every_eval, reads, TwoReads.frame_eval _ _ hwidth, rowFrame_valid]
  constructor
  · rintro ⟨hl,hc⟩
    choose rs hu hk hr using hl
    refine ⟨rs, hu, (valid_ofFn_iff d h rs).mpr ⟨fun u => ⟨hk u, hr u⟩, ?_⟩⟩
    exact (child_checks_iff d h z rs hu).mp hc
  · rintro ⟨rs, hu, hv⟩
    obtain ⟨hrow, hc⟩ := (valid_ofFn_iff d h rs).mp hv
    exact ⟨fun u => ⟨rs u, hu u, hrow u⟩, (child_checks_iff d h z rs hu).mpr hc⟩

/-- Explicit one-tree gate bound before replacing all widths by a common logarithm. -/
theorem childFrame_size (m : ℕ) (d : Fin n) (h : Fin g) :
    let J := 2*d.val+1
    let a := workingWidth m g n
    let b := TwoReads.sortBits J
    let p := a+a
    (childFrame m d h).size ≤
      2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
        b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  have hrow := rowFrame_size m d h
  have hl : (localChecks m d h).size ≤ (rowFrame m d h).size + (2*J+1) := by
    apply (Frame.step_size_le _ _ _ (fun _ => ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl))).trans
    simp [J]
  have hr := TwoReads.frame_size (rowFrame m d h).withInput (by omega) (columns m g d) (columns_size m g d)
  change (reads m d h).size ≤ _ at hr
  have hall : (childFrame m d h).size ≤ (localChecks m d h).size + (reads m d h).size + 3 := by
    apply (Frame.step_size_le _ _ 3 (by intro _; exact le_rfl)).trans
    simp
  simp only [Frame.withInput_size] at hr
  dsimp only [J,a] at *
  omega

end ParseBatchChildren

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierTrees
section
/-!
# The Boolean verifier for all guessed preorder trees in Lemma 2.3

For arbitrary assignments to the raw ports, the circuit accepts precisely the
tuple of parses of the queried monomials. The preparation and sorting circuits
use no auxiliary private guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords BorderVNP.ParseBatchChildren

variable {m g n r : ℕ}

/-- Concrete one-tree verifier, including all format, interval, root, child and leaf
checks. -/
noncomputable def treeFrame (m : ℕ) (d : Fin n) (h : Fin g) : Frame (TreePins m g n d) Unit :=
  checkTree d (childFrame m d h)

/-- Acceptance of a guessed tree block has exactly the manuscript's intended
parse and leaf multiplicities. -/
theorem treeFrame_eval (d : Fin n) (h : Fin g) (hm : m = d.val+1) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (treeFrame m d h).eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs :=
  checkTree_eval d h hm _ (childFrame_eval d h) x bs

/-- The complete, unconditional batched tree-verification circuit. The external query
ports and raw record guesses are its only inputs. The gate bound is linear in the
number of query bits times a cubic logarithm. -/
theorem exists_acceptFrame (d : Fin n) (h : Fin g) (hm : m = d.val+1) (hr : 0 < r)
    (hw : max m (max g n)+1 ≤ 2*m*r) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 1000607*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  let b := TwoReads.sortBits J
  have hc : (childFrame m d h).size ≤ 10000 * childWork J a b :=
    (childFrame_size m d h).trans (child_layout_le J a b)
  have hcap : (childFrame m d h).size ≤ 1000000*m*(Nat.clog 2 (2*m*r)+3)^3 :=
    hc.trans ((Nat.mul_le_mul_left 10000 (childWork_le d hm hr hw)).trans_eq (by ring))
  exact exists_acceptFrame_of_shape d h hm hr hw _ (childFrame_eval d h) 1000000 3 hcap

end ParseBatchTrees

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryEpoch
section
/-! # An inner shortening tree as the next outer epoch's local profile circuit

The epoch reads the flat, ordered K^b child states and the disjoint local slots
of its b internal shortening rounds. Its output frame can be used directly
as a local transform in the outer history traversal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}

/-- Relabel the genuine inner dependent sum by its final physical state. -/
def flatChoice (S : System k b A) (c : Fin (k^b) → A 0) : ProfileSum (A b) :=
  let a := leavesEquiv k (A 0) b c
  ⟨(S.histories b le_rfl a).Index, inferInstance, state b le_rfl a⟩

/-- The local word of an outer epoch is exactly its full inner profile bit tree. -/
def flatWord (C : Codec S G) (c : Fin (k^b) → A 0) (q : (flatChoice S c).Index) : Slot k G b → Bool :=
  encode C b le_rfl (leavesEquiv k (A 0) b c) q

omit [∀ j, Fintype (G j)] in
theorem flatWord_injective (C : Codec S G) (c : Fin (k^b) → A 0) : Function.Injective (flatWord C c) :=
  encode_injective C b le_rfl _

private noncomputable def leafFrames (k b : ℕ) (T : Type) [Fintype T] :=
  leavesEquiv k (Frame (Fin (k^b) × T) T) b (fun i => Frame.initial fun j => (i,j))

/-- A full inner traversal as a single physical epoch frame on its row-major child state wires. -/
noncomputable def flatEpoch (step : Steps k b W G) :
    Frame (LocalPins (k^b) (W 0) (Slot k G b)) (Result (W b)) :=
  compile step b le_rfl (leafFrames k b (W 0))

private theorem every_flat {T : Type*} (test : T → Prop) (n : ℕ) (t : Fin (k^n) → T) (ht : ∀ i, test (t i)) :
    everyLeaf test n (leavesEquiv k T n t) := by
  induction n with
  | zero => exact ht 0
  | succ n ih => exact fun i => ih (fun j => t (copyIndex k n (i,j))) (fun j => ht _)

theorem flatEpoch_size (step : Steps k b W G) (M : ℕ) (hm : ∀ j (hj : j<b), (step j hj).size + (2*k+4) ≤ M) :
    (flatEpoch step).size ≤ historyTreeCost k 1 M b :=
  compile_size step b le_rfl (leafFrames k b (W 0)) 0 M
    (every_flat (fun f : Frame (Fin (k^b) × W 0) (W 0) => f.size ≤ 0) b _ (fun _ => le_rfl)) hm

private theorem flat_leaf_state {σ : Type*} [Fintype σ] (rep : Represents A W) (n : ℕ)
    (x : σ → Bool) (c : Fin (k^n) → A 0) (f : Fin (k^n) → Frame σ (W 0))
    (hr : ∀ i, rep 0 ((f i).eval x) (c i)) :
    LeafState rep x n (leavesEquiv k (A 0) n c) (leavesEquiv k (Frame σ (W 0)) n f) := by
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    exact fun i => ih (fun j => c (copyIndex k n (i,j))) (fun j => f (copyIndex k n (i,j))) (fun j => hr _)

/-- Guard and successor specification for the outer traversal, derived from its actual inner
node frames. The guess bits encode precisely one summand of the complete adaptive epoch. -/
theorem flatEpoch_correct (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (c : Fin (k^b) → A 0) (y : Fin (k^b) → W 0 → Bool)
    (hy : ∀ i, rep 0 (y i) (c i)) (g : Slot k G b → Bool) :
    let raw := Sum.elim (fun p : Fin (k^b) × W 0 => y p.1 p.2) g
    ((flatEpoch step).eval raw (.inr ()) = true ↔ ∃ q, g = flatWord C c q) ∧
    ∀ q, g = flatWord C c q → rep b (fun j => (flatEpoch step).eval raw (.inl j)) ((flatChoice S c).term q) := by
  intro raw
  let x := fun p : Fin (k^b) × W 0 => y p.1 p.2
  let f := fun i : Fin (k^b) => Frame.initial (fun j : W 0 => (i,j))
  have hs (i) : (f i).eval x = y i := funext (Frame.initial_eval _ _)
  have hl := flat_leaf_state rep b x c f (fun i => (hs i).symm ▸ hy i)
  exact semantics C rep step correct b le_rfl _ _ x hl g

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
section
/-! # Forgetting auxiliary state in a physical histogram tree

A projection retains the actual local branch index at each child tuple. Its
recursive action on a history applies those branch equivalences at each node.
Thus profiles leading to the same physical pack retain their separate indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

variable {k b : ℕ} {X A : ℕ → Type*}

/-- A map of adaptive states with exact correspondence of the local branches
and the physical state saved at each branch. -/
structure Projection (R : System k b X) (S : System k b A) where
  /-- Physical state carried by the decorated state. -/
  physical : ∀ n, X n → A n
  /-- Local branch correspondence before saving. -/
  branch : ∀ n (hn : n < b) (c : Fin k → X n),
    (R.choose n hn c).Index ≃ (S.choose n hn (physical n ∘ c)).Index
  /-- Forgetting the decoration commutes with this actual successor. -/
  successor : ∀ n hn c q, physical (n+1) ((R.choose n hn c).term q) =
    (S.choose n hn (physical n ∘ c)).term (branch n hn c q)

namespace Projection

variable {R : System k b X} {S : System k b A} (p : Projection R S)

/-- Forget auxiliary data on the bottom inputs of the same tree. -/
def leaves : (n : ℕ) → Leaves k (X 0) n → Leaves k (A 0) n
  | 0, a => p.physical 0 a
  | n+1, a => fun i => leaves n (a i)

/-- Correspondence of two history enumerations and the resulting physical states. -/
structure History (n : ℕ) (hn : n ≤ b) (x : Leaves k (X 0) n) (a : Leaves k (A 0) n) where
  /-- Map of branch histories. -/
  index : (R.histories n hn x).Index ≃ (S.histories n hn a).Index
  /-- Projected stored state on each particular history. -/
  root : ∀ q, p.physical n (state n hn x q) = state n hn a (index q)

private def castBranch (S : System k b A) {n : ℕ} (hn : n < b) {a a' : Fin k → A n}
    (h : a = a') : (S.choose n hn a).Index ≃ (S.choose n hn a').Index := h ▸ Equiv.refl _

private theorem castBranch_term (S : System k b A) {n : ℕ} (hn : n < b) {a a' : Fin k → A n}
    (h : a = a') (q : (S.choose n hn a).Index) :
    (S.choose n hn a).term q = (S.choose n hn a').term (castBranch S hn h q) := by
  subst a'; rfl

/-- Canonical recursive map. Every child history is mapped separately, then
the specified local correspondence acts on its chosen root histogram. -/
def histories : (n : ℕ) → (hn : n ≤ b) → (x : Leaves k (X 0) n) → p.History n hn x (p.leaves n x)
  | 0, _, _ => ⟨Equiv.refl _, fun _ => rfl⟩
  | n+1, hn, x => by
    have lower : n ≤ b := by omega
    have stage : n < b := by omega
    let child (i : Fin k) := histories n lower (x i)
    let children := Equiv.piCongrRight fun i => (child i).index
    let input (c : ∀ i, (R.histories n lower (x i)).Index) :=
      fun i => state (S := R) n lower (x i) (c i)
    let target (c : ∀ i, (S.histories n lower (p.leaves n (x i))).Index) :=
      fun i => state (S := S) n lower (p.leaves n (x i)) (c i)
    have agree (c) : p.physical n ∘ input c = target (children c) := funext fun i => (child i).root (c i)
    let fiber (c) := (p.branch n stage (input c)).trans (castBranch S stage (agree c))
    refine ⟨Equiv.sigmaCongr (β₁ := fun c => (R.choose n stage (input c)).Index)
      (β₂ := fun c => (S.choose n stage (target c)).Index) children fiber,?_⟩
    rintro ⟨c,q⟩
    exact (p.successor n stage (input c) q).trans (castBranch_term S stage (agree c) _)

/-- Projection acts on the genuine row-major flat leaves without reordering. -/
theorem leaves_flat (n : ℕ) (x : Fin (k^n) → X 0) :
    p.leaves n (leavesEquiv k _ n x) = leavesEquiv k _ n (p.physical 0 ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun i => ih (fun j => x (copyIndex k n (i,j)))

/-- Map all branch choices at the given decorated flat inputs to the actual
physical histories on their specified projections. -/
def flat (x : Fin (k^b) → X 0) (a : Fin (k^b) → A 0) (start : ∀ i, p.physical 0 (x i) = a i) :
    p.History b le_rfl (leavesEquiv k _ b x) (leavesEquiv k _ b a) := by
  have he := (p.leaves_flat b x).trans (congrArg (leavesEquiv k _ b) (funext start))
  exact he ▸ p.histories b le_rfl (leavesEquiv k _ b x)

/-- The bounded machine forgets only its capacity proof. Its local profile
correspondence is literally the identity at every child tuple. -/
def capacity (S : System k b A) (good : ∀ n, A n → Prop) (closed : Capacity.Closed S good) :
    Projection (Capacity.restrict S good closed) S where
  physical _ := Subtype.val
  branch _ _ _ := Equiv.refl _
  successor _ _ _ _ := rfl

end Projection
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryAdapters
section
/-! # Wiring subdivision and final placement around the checked inner history

The input preparation, the full shortening tree, and the returned site layout
are each computed once. The final layout frame can also use the original
child descriptors. The history guard is passed through on its own output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Crossing VPVNP.VerifierNetwork

variable {k b : ℕ} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {X V : Type} [Fintype X] [Fintype V]
variable (pre : Frame X (Fin (k^b) × W 0)) (step : Steps k b W G) (post : Frame (X ⊕ W b) V)

private noncomputable def inputStage : Frame (X ⊕ Slot k G b) (LocalPins (k^b) (W 0) (Slot k G b)) :=
  (pre.subst (Frame.initial Sum.inl)).withInput.select (Sum.elim Sum.inr (fun j => .inl (.inr j)))

private theorem inputStage_eval (x : X → Bool) (g : Slot k G b → Bool) :
    (inputStage (G := G) pre).eval (Sum.elim x g) = Sum.elim (pre.eval x) g := by
  have hx : (Frame.initial (Sum.inl : X → X ⊕ Slot k G b)).eval (Sum.elim x g) = x :=
    funext fun i => Frame.initial_eval _ _ _
  funext j
  cases j <;> simp [inputStage,hx]

private noncomputable def outputStage :
    Frame ((X ⊕ Slot k G b) ⊕ Result (W b)) (Result V) :=
  parallelFrame
    (post.subst (Frame.initial (Sum.elim (fun i => .inl (.inl i)) (fun j => .inr (.inl j)))))
    (Frame.initial (fun _ : Unit => .inr (.inr ())))

/-- Actual public Boolean epoch with input subdivisions and output site placement. -/
noncomputable def wrappedEpoch : Frame (X ⊕ Slot k G b) (Result V) :=
  (outputStage (G := G) post).subst (((flatEpoch step).subst (inputStage pre)).withInput)

/-- The surrounding frames add exactly their individual gate counts. -/
theorem wrappedEpoch_size :
    (wrappedEpoch pre step post).size = pre.size + (flatEpoch step).size + post.size := by
  simp [wrappedEpoch,outputStage,inputStage,parallelFrame_size]

/-- The returned validity bit is exactly the inner tree's validity bit. -/
theorem wrappedEpoch_flag (x : X → Bool) (g : Slot k G b → Bool) :
    (wrappedEpoch pre step post).eval (Sum.elim x g) (.inr ()) =
      (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inr ()) := by
  simp [wrappedEpoch,outputStage,inputStage_eval]

/-- The public placement procedure sees the computed root state and the original child pins. -/
theorem wrappedEpoch_state (x : X → Bool) (g : Slot k G b → Bool) :
    (fun j => (wrappedEpoch pre step post).eval (Sum.elim x g) (.inl j)) =
      post.eval (Sum.elim x (fun j => (flatEpoch step).eval (Sum.elim (pre.eval x) g) (.inl j))) := by
  funext j
  simp only [wrappedEpoch,outputStage,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [inputStage_eval]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeTransport
section
/-! # Numeric port-arity transport of a finite history circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open VPVNP.VerifierNetwork

/-- Transport a public state family to an equal numeric port arity. The original
circuit still reads its native guess pins and produces the same acceptance flag. -/
def resizeSteps {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) : Steps k b (W c) G :=
  h ▸ f

/-- A change of arity along numerical equality adds no Boolean gates. -/
theorem resizeSteps_size {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G) (i : Fin b) :
    (resizeSteps h W G f i.val i.isLt).size = (f i.val i.isLt).size := by subst c; rfl

/-- Read a transported flat history on the original native port and guess pins.
The two casts only rename the physical state wires at the leaves and root. -/
theorem resizeSteps_flat_read {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) (G : ℕ → Type)
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (G i)] (f : Steps k b (W a) G)
    (x : Fin (k^b) → W c 0 → Bool) (g : Slot k G b → Bool) (o : Result (W a b)) :
    (flatEpoch (resizeSteps h W G f)).eval (Sum.elim (fun z => x z.1 z.2) g)
        (Sum.map (cast (congrArg (fun p => W p b) h)) id o) =
      (flatEpoch f).eval (Sum.elim (fun z => x z.1 (cast (congrArg (fun p => W p 0) h) z.2)) g) o := by
  subst c
  cases o <;> rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryTensor
section
/-! # Replacing the dependent tensor-history sum by the checked Boolean profile bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive VPVNP.VerifierNetwork
open scoped Classical

variable {k b : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {S : System k b A}
variable {σ R : Type*} [Fintype σ]

/-- Summing over all static profile bit strings with invalid strings contributing zero reproduces
the exact dependent sum, preserving multiplicity of equal output states. -/
theorem sum_transcripts [AddCommMonoid R] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool) (hl : LeafState rep x n a fs)
    (readout : (W n → Bool) → R) (value : A n → R) (hr : ∀ z s, rep n z s → readout z = value s) :
    (∑ g : Slot k G n → Bool, if flag step n hn fs x g then readout (output step n hn fs x g) else 0) =
      ∑ q : (S.histories n hn a).Index, value (state n hn a q) := by
  classical
  let acc := fun g : Slot k G n → Bool => flag step n hn fs x g = true
  let y := fun g : Slot k G n → Bool => readout (output step n hn fs x g)
  change (∑ g : Slot k G n → Bool, if acc g then y g else 0) = _
  have sumA : (∑ g : Slot k G n → Bool, if acc g then y g else 0) = ∑ z : {g // acc g}, y z.val := by
    rw [← Finset.sum_filter, Finset.sum_subtype (p := acc) _ (fun _ => by simp) y]
  rw [sumA, ← (acceptedEquiv C rep step correct n hn a fs x hl).sum_comp]
  apply Finset.sum_congr rfl
  intro q _
  change readout (output step n hn fs x (encode C n hn a q)) = _
  exact hr _ _ ((semantics C rep step correct n hn a fs x hl _).2 q rfl)

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Exact physical contraction after replacing every dependent profile choice by the public
static bits accepted by the compiled Boolean history verifier. -/
theorem tensor_transcripts [CommSemiring R] (C : Codec S G) (rep : Represents A W) (step : Steps k b W G)
    (correct : LocalCorrect C rep step) (pack : ∀ j, A j → Shortening.Pack D (Port k P j) (width bits k j) R)
    (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (fs : Leaves k (Frame σ (W 0)) n) (x : σ → Bool) (hl : LeafState rep x n a fs)
    (ports : Crossing.Ports (width bits k n)) (readout : (W n → Bool) → R)
    (hr : ∀ z s, rep n z s → readout z = (pack n s).tensor ports) :
    (parallelLeaves (pack 0) n a).tensor ports =
      ∑ g : Slot k G n → Bool, if flag step n hn fs x g then readout (output step n hn fs x g) else 0 := by
  rw [sum_transcripts C rep step correct n hn a fs x hl readout _ hr]
  exact S.tensor_histories pack exact n hn a ports

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryOuter
section
/-! # Repeated public epochs with the exact Proposition 7.2 history index -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- A finite prefix of the outer profile expansion in Proposition 7.2. -/
def outerSystem (T : ℕ) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) : System K T A :=
  ⟨fun t _ => epoch t⟩

/-- Identical bottom bundles at every leaf. -/
def repeatLeaf {U : Type*} (K : ℕ) (u : U) : (n : ℕ) → Leaves K U n
  | 0 => u
  | n+1 => fun _ => repeatLeaf K u n

private def project {X Y : Type*} (p : ProfileSum X) (f : X → Y) : ProfileSum Y :=
  ⟨p.Index,p.finite,fun q => f (p.term q)⟩

/-- Forgetting only the bookkeeping name gives literally the same dependent profile sum,
including its term map, as the manuscript's recursive packHistory. -/
theorem outer_profiles (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) :
    let S := outerSystem T epoch
    project (S.histories d hd (repeatLeaf K bottom d)) (S.layer d).state = packHistory bottom epoch d := by
  intro S
  induction d with
  | zero => rfl
  | succ d ih =>
    change combineProfiles (fun _ : Fin K => project (S.histories d (by omega) (repeatLeaf K bottom d))
      (S.layer d).state) (epoch d) = combineProfiles (fun _ => packHistory bottom epoch d) (epoch d)
    rw [ih (by omega)]

/-- Index equivalence for the true outer pack history after all finite shortening epochs. -/
def outerEquiv (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1))) (d : ℕ) (hd : d ≤ T) :
    ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index ≃ (packHistory bottom epoch d).Index :=
  Equiv.cast (congrArg ProfileSum.Index (outer_profiles bottom epoch d hd))

private theorem term_cast {U : Type*} {p q : ProfileSum U} (h : p=q) (i : p.Index) :
    q.term ((Equiv.cast (congrArg ProfileSum.Index h)) i) = p.term i := by subst q; rfl

/-- The index equivalence preserves the actual physical pack, even when many profile choices
lead to the same pack. -/
theorem outerEquiv_state (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (d : ℕ) (hd : d ≤ T) (q : ((outerSystem T epoch).histories d hd (repeatLeaf K bottom d)).Index) :
    (packHistory bottom epoch d).term (outerEquiv bottom epoch d hd q) = state d hd (repeatLeaf K bottom d) q :=
  term_cast (outer_profiles bottom epoch d hd) q

variable {σ : Type*} [Fintype σ]

/-- Combining the true outer history equivalence with the physical bit verifier gives exactly
one public assignment per Proposition 7.2 summand. The local frame may itself be flatEpoch,
including all subrounds inside each epoch. -/
noncomputable def acceptedOuter (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (h : rep 0 (f.eval x) bottom) :
    (packHistory bottom epoch T).Index ≃
      {g : Slot K G T → Bool // flag step T le_rfl (repeatLeaf K f T) x g = true} := by
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact fun _ => ih
  exact (outerEquiv bottom epoch T le_rfl).symm.trans
    (acceptedEquiv C rep step correct T le_rfl (repeatLeaf K bottom T) (repeatLeaf K f T) x (hl T))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
