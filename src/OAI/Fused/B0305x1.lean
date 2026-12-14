-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0305x0
import OAI.Fused.B0290
import OAI.Fused.B0270x6
import OAI.Fused.B0283x0

-- SOURCE OAI.Computability.BorderVNP.PackedHistoryAllWordProjection
section
/-! # Projections of compiled history frames on all input and guess words

The retained state and the subtree validity bit agree even when a local
profile or an earlier child's profile fails its guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open private leafFrames from OAI.Fused.B0305x0

variable {k b : ℕ} {W V G : ℕ → Type}
    [∀ j, Fintype (W j)] [∀ j, Fintype (V j)] [∀ j, Fintype (G j)]

/-- Every local state projection commutes with the retained word and the validity
wire on arbitrary child states and arbitrary local profile guesses. -/
def StepsProject (pick : ∀ j, V j → W j) (aug : Steps k b W G) (plain : Steps k b V G) : Prop :=
  ∀ j hj (x : LocalPins k (W j) (G j) → Bool) (r : Result (V (j+1))),
    (aug j hj).eval x (Sum.map (pick (j+1)) id r) =
      (plain j hj).eval (x ∘ Sum.map (Prod.map id (pick j)) id) r

/-- Correspondence of two arrays of leaf frames in the original row-major tree. -/
def LeavesProject {U Z : Type*} (rel : U → Z → Prop) : (n : ℕ) → Leaves k U n → Leaves k Z n → Prop
  | 0, u, z => rel u z
  | n+1, u, z => ∀ i, LeavesProject rel n (u i) (z i)

variable {σ τ : Type*} [Fintype σ] [Fintype τ]
    {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}

/-- The retained output and the physical validity bit of the entire tree
are preserved on every choice string, including malformed ones. The two
initial frames can read different input domains. -/
theorem StepsProject.tree (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (fs : Leaves k (Frame σ (W 0)) n) (gs : Leaves k (Frame τ (V 0)) n)
    (x : σ → Bool) (y : τ → Bool)
    (leaves : LeavesProject (fun (f : Frame σ (W 0)) (h : Frame τ (V 0)) => f.eval x ∘ pick 0 = h.eval y) n fs gs)
    (g : Slot k G n → Bool) :
    output aug n hn fs x g ∘ pick n = output plain n hn gs y g ∧
      flag aug n hn fs x g = flag plain n hn gs y g := by
  induction n with
  | zero =>
    have initial : (fs : Frame σ (W 0)).eval x ∘ pick 0 = (gs : Frame τ (V 0)).eval y := leaves
    exact ⟨(congrArg (fun f => f ∘ pick 0) (output_zero aug fs x g)).trans
      (initial.trans (output_zero plain gs y g).symm), (flag_zero aug fs x g).trans (flag_zero plain gs y g).symm⟩
  | succ n ih =>
    have children (i : Fin k) := ih (by omega) (fs i) (gs i) (leaves i) (childGuess g i)
    have inputs : localInput aug n hn fs x g ∘ Sum.map (Prod.map id (pick n)) id =
        localInput plain n hn gs y g := by
      funext z
      cases z with
      | inl z => exact congrFun (children z.1).1 z.2
      | inr z => rfl
    have node (r : Result (V (n+1))) :
        (aug n hn).eval (localInput aug n hn fs x g) (Sum.map (pick (n+1)) id r) =
        (plain n hn).eval (localInput plain n hn gs y g) r :=
      (project n hn _ r).trans (congrArg (fun x => (plain n hn).eval x r) inputs)
    constructor
    · funext z
      change output aug (n+1) hn fs x g (pick (n+1) z) = output plain (n+1) hn gs y g z
      rw [output_succ, output_succ]
      exact node (.inl z)
    · apply Bool.eq_iff_iff.mpr
      rw [flag_succ, flag_succ]
      exact and_congr (forall_congr' fun i => iff_of_eq (congrArg (· = true) (children i).2))
        (iff_of_eq (congrArg (· = true) (node (.inr ()))))

/-- In the outer normalized history the same seed initializer is repeated at
every leaf. Its single pointwise input relation suffices on all profiles. -/
theorem StepsProject.repeatLeaf (project : StepsProject pick aug plain) (n : ℕ) (hn : n ≤ b)
    (f : Frame σ (W 0)) (h : Frame τ (V 0)) (x : σ → Bool) (y : τ → Bool)
    (leaf : f.eval x ∘ pick 0 = h.eval y) (g : Slot k G n → Bool) :
    output aug n hn (repeatLeaf k f n) x g ∘ pick n = output plain n hn (repeatLeaf k h n) y g ∧
      flag aug n hn (repeatLeaf k f n) x g = flag plain n hn (repeatLeaf k h n) y g := by
  apply project.tree
  clear g hn
  induction n with
  | zero => exact leaf
  | succ n ih => exact fun _ => ih

/-- Projecting a flattened epoch preserves every compiled state bit and the
flag for every original input, without a precondition on the guess word. -/
theorem StepsProject.flatEpoch (project : StepsProject pick aug plain)
    (x : LocalPins (k^b) (W 0) (Slot k G b) → Bool) (r : Result (V b)) :
    (flatEpoch aug).eval x (Sum.map (pick b) id r) =
      (flatEpoch plain).eval (x ∘ Sum.map (Prod.map id (pick 0)) id) r := by
  let xa : Fin (k^b) × W 0 → Bool := fun j => x (.inl j)
  let xp : Fin (k^b) × V 0 → Bool := fun j => xa (j.1, pick 0 j.2)
  let g : Slot k G b → Bool := fun j => x (.inr j)
  have mapped {U Z : Type} (rel : U → Z → Prop) (t : ℕ)
      (u : Fin (k^t) → U) (z : Fin (k^t) → Z) (all : ∀ i, rel (u i) (z i)) :
      LeavesProject rel t (leavesEquiv k U t u) (leavesEquiv k Z t z) := by
    induction t with
    | zero => exact all 0
    | succ t ih => exact fun i => ih (fun j => u (copyIndex k t (i,j))) (fun j => z (copyIndex k t (i,j))) (fun _ => all _)
  have leaves : LeavesProject (fun (f : Frame (Fin (k^b) × W 0) (W 0)) (h : Frame (Fin (k^b) × V 0) (V 0)) =>
      f.eval xa ∘ pick 0 = h.eval xp) b (leafFrames k b (W 0)) (leafFrames k b (V 0)) := by
    unfold leafFrames
    apply mapped
    intro i
    funext z
    exact (Frame.initial_eval _ xa (pick 0 z)).trans (Frame.initial_eval (fun v : V 0 => (i,v)) xp z).symm
  have all := project.tree b le_rfl _ _ xa xp leaves g
  have left : Sum.elim xa g = x := by funext z; cases z <;> rfl
  have right : Sum.elim xp g = x ∘ Sum.map (Prod.map id (pick 0)) id := by funext z; cases z <;> rfl
  cases r with
  | inl v =>
    have hv := congrFun all.1 v
    simpa only [Function.comp_apply, output, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inl] using hv
  | inr v =>
    cases v
    simpa only [flag, left, right, PackedHistoryCircuit.flatEpoch, Sum.map_inr, id_eq] using all.2

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryOuterReadout
section
/-! # Public transcript sum of an iterated physical pack expansion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing Crossing VPVNP.VerifierNetwork
open scoped Classical

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type}
variable [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable {σ R : Type*} [Fintype σ] [AddCommMonoid R]

/-- A public bit assignment contributes the value of its actual outer physical pack.
Invalid assignments contribute zero, and the whole sum reproduces precisely the
manuscript's dependent packHistory with its original multiplicities. -/
theorem sum_outer (bottom : A 0) (epoch : ∀ t, (Fin K → A t) → ProfileSum (A (t+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (ok : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (h : rep 0 (f.eval x) bottom)
    (readout : (W T → Bool) → R) (value : A T → R) (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot K G T → Bool, if flag step T le_rfl (repeatLeaf K f T) x g then
      readout (output step T le_rfl (repeatLeaf K f T) x g) else 0) =
      ∑ q, value ((packHistory bottom epoch T).term q) := by
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact fun _ => ih
  rw [sum_transcripts C rep step ok T le_rfl _ _ x (hl T) readout value hr]
  rw [← (outerEquiv bottom epoch T le_rfl).sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value (outerEquiv_state bottom epoch T le_rfl q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryOuterCapacity
section
/-! # All genuine outer histories above a bounded bottom pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork
open scoped Classical

variable {k T : ℕ} {A : ℕ → Type*}
    (epoch : ∀ t, (Fin k → A t) → ProfileSum (A (t+1)))
    (good : ∀ t, A t → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (bottom : {a // good 0 a})

private theorem erase_repeat {X : Type*} {p : X → Prop} (x : {a // p a}) (n : ℕ) :
    Capacity.eraseLeaves n (repeatLeaf k x n) = repeatLeaf k x.val n := by
  induction n with
  | zero => rfl
  | succ n ih => exact funext fun _ => ih

/-- The public bounded-state verifier retains the entire original outer pack expansion.
The equivalence preserves the computed pack including its routing records. -/
theorem outer_bounded_indices :
    let S := Capacity.restrict (outerSystem T epoch) good closed
    let a := repeatLeaf k bottom T
    ∃ idx : (S.histories T le_rfl a).Index ≃ (packHistory bottom.val epoch T).Index,
      ∀ q, (packHistory bottom.val epoch T).term (idx q) = (state (S := S) T le_rfl a q).val := by
  intro S a
  have he := Capacity.history_equiv (outerSystem T epoch) good closed T le_rfl a
  rw [show Capacity.eraseLeaves T a = _ from erase_repeat bottom T] at he
  obtain ⟨f,hf⟩ := he
  exact ⟨f.trans (outerEquiv bottom.val epoch T le_rfl),fun q =>
    (outerEquiv_state bottom.val epoch T le_rfl (f q)).trans (hf q)⟩

variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)] {σ : Type*} [Fintype σ]
    (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (step : Steps k T W G)
    (ok : LocalCorrect C (fun j z a => rep j z a.val) step)
    (f : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (f.eval x) bottom.val)

include base in
private theorem leaf_repeated (n : ℕ) : LeafState (fun j z a => rep j z (a : {s // good j s}).val) x n
    (repeatLeaf k bottom n) (repeatLeaf k f n) := by
  induction n with
  | zero => exact base
  | succ n ih => exact fun _ => ih

/-- Fixed guessed bits above admissible leaves encode every original physical branch exactly
once, even when the mathematical factory accepts arbitrarily large packs on other inputs. -/
noncomputable def acceptedOuterBounded :
    (packHistory bottom.val epoch T).Index ≃
      {g : Slot k G T → Bool // flag step T le_rfl (repeatLeaf k f T) x g = true} :=
  (outer_bounded_indices epoch good closed bottom).choose.symm.trans
    (acceptedEquiv C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x (leaf_repeated good bottom rep f x base T))

/-- On the accepted word for a genuine branch the circuit yields its original routed pack. -/
theorem acceptedOuterBounded_state (q : (packHistory bottom.val epoch T).Index) :
    rep T (output step T le_rfl (repeatLeaf k f T) x
      ((acceptedOuterBounded epoch good closed bottom C rep step ok f x base q).val))
      ((packHistory bottom.val epoch T).term q) := by
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  have he := (outer_bounded_indices epoch good closed bottom).choose_spec (idx.symm q)
  change (packHistory bottom.val epoch T).term (idx (idx.symm q)) = _ at he
  rw [idx.apply_symm_apply q] at he
  rw [he]
  exact (semantics C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) _).2 (idx.symm q) rfl

include ok base in
/-- The original physical history sum equals the public bit sum on the bounded-state DAG. -/
theorem sum_outer_bounded {R : Type*} [AddCommMonoid R] (readout : (W T → Bool) → R) (value : A T → R)
    (hr : ∀ z s, rep T z s → readout z = value s) :
    (∑ g : Slot k G T → Bool, if flag step T le_rfl (repeatLeaf k f T) x g then
      readout (output step T le_rfl (repeatLeaf k f T) x g) else 0) =
      ∑ q, value ((packHistory bottom.val epoch T).term q) := by
  rw [sum_transcripts C (fun j z a => rep j z a.val) step ok T le_rfl _ _ x
    (leaf_repeated good bottom rep f x base T) readout (fun a => value a.val) (fun z a h => hr z a.val h)]
  let idx := (outer_bounded_indices epoch good closed bottom).choose
  rw [← idx.sum_comp]
  exact Finset.sum_congr rfl fun q _ => congrArg value ((outer_bounded_indices epoch good closed bottom).choose_spec q).symm

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBroadcast
section
/-! # Actual reserved broadcast positions for the adaptive profile history

Child transcripts are consecutive, in child order, followed by the local
profile pins in the supplied directory order. The unused tail of the reserved
bank is forced to zero. The exact outer history index is therefore equivalent
to a passing physical word in the auxiliary field of the evaluation header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Packing VPVNP.VerifierNetwork

/-- Length of the concatenation of the child transcripts and local pin words. -/
def broadcastWidth (k : ℕ) (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => k*broadcastWidth k width n + width n

/-- Child-major recursive numbering of physical profile slots. The ordering of
each node's own fixed pins is supplied by its actual site descriptor. -/
def broadcastOrder {G : ℕ → Type} (k : ℕ) (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) :
    (n : ℕ) → Slot k G n ≃ Fin (broadcastWidth k width n)
  | 0 => ⟨Empty.elim,Fin.elim0,(fun j => nomatch j),(fun j => Fin.elim0 j)⟩
  | n+1 =>
    let children := ((Equiv.refl (Fin k)).prodCongr (broadcastOrder k width order n)).trans finProdFinEquiv
    (children.sumCongr (order n)).trans finSumFinEquiv

/-- Exact active width used by the packed-history circuit's accounting theorem. -/
theorem broadcastWidth_eq_card {G : ℕ → Type} [∀ j, Fintype (G j)] (k : ℕ) (width : ℕ → ℕ)
    (order : ∀ j, G j ≃ Fin (width j)) (n : ℕ) :
    broadcastWidth k width n = Fintype.card (Slot k G n) := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (broadcastOrder k width order n)).symm

variable {α : Type*} {active reserve : ℕ}

/-- Place the actual bit at its directory position and force every unused slot to zero. -/
def paddedProfile (order : α ≃ Fin active) (bits : α → Bool) (i : Fin reserve) : Bool :=
  if h : i.val < active then bits (order.symm ⟨i.val,h⟩) else false

/-- Recover active bits from their assigned physical positions. -/
def readProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool) : α → Bool :=
  fun i => word ((order i).castLE fit)

/-- Accept exactly the flag-tested active profile with a canonically zero padding tail. -/
def validProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop)
    (word : Fin reserve → Bool) : Prop :=
  ok (readProfile order fit word) ∧ ∀ i, active ≤ i.val → word i = false

/-- Padded physical bank words satisfying the flag and padding test have exactly
the same valid choices as the original active slot bank. -/
def acceptedPadded (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop) :
    {bits : α → Bool // ok bits} ≃ {word : Fin reserve → Bool // validProfile order fit ok word} := by
  have rd (bits : α → Bool) : readProfile order fit (paddedProfile order bits) = bits := by
    funext i
    simp only [readProfile,paddedProfile,Fin.val_castLE,dite_eq_left (order i).isLt,Fin.eta,Equiv.symm_apply_apply]
  refine ⟨fun b => ⟨paddedProfile order b.val,(rd b.val).symm ▸ b.property,fun i hi => dite_eq_right (not_lt.mpr hi)⟩,
    fun w => ⟨readProfile order fit w.val,w.property.1⟩,fun b => Subtype.ext (rd b.val),fun w => ?_⟩
  apply Subtype.ext
  funext i
  by_cases h : i.val < active
  · simp [paddedProfile,readProfile,h]
  · exact (dite_eq_right h).trans (w.property.2 i (Nat.le_of_not_gt h)).symm

/-- Convert any checked history equivalence, including one obtained by restricting
the physical states to their width capacities, to the same reserved broadcast bank. -/
def acceptedBroadcastOfEquiv {I : Type*} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) (checked : I ≃ {bits : α → Bool // ok bits}) :
    I ≃ {word : Fin reserve → Bool // validProfile order fit ok word} :=
  checked.trans (acceptedPadded order fit ok)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]

/-- Each genuine dependent outer pack history corresponds to exactly one accepted
fixed-width physical broadcast word. The flag is the actual compiled outer circuit's
test on the child-major ordering, including all the local epoch checks. -/
noncomputable def acceptedOuterBroadcast (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
    (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve) :
    (packHistory bottom epoch T).Index ≃
      {word : Fin reserve → Bool // validProfile (broadcastOrder K width order T) fit
        (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) word} :=
  acceptedBroadcastOfEquiv _ fit _ (acceptedOuter bottom epoch C rep step correct f x hx)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBudget
section
/-! # Gate and guess budget for the compiled full Boolean history

Both the frame and its actual static input type are charged. The bound remains
uniform in the team count, in the computed leaf frames, and in the state
and profile bank formats at each height.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

/-- Eventual strict cost bound on the actual compiled frame and its static profile pins. -/
def CompiledBudget (k b D Q : ℕ) (α τ growth γ : ℝ) : Prop :=
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
        (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
        ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
        everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
        (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
        (∀ j < b*T, Fintype.card (G j) ≤ U) →
        ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
          r * (n : ℝ)^γ

/-- Any strictly larger exponent than the sparse resource exponent absorbs a fixed gate
serialization factor and the entire profile-word bank. -/
theorem eventually_compiled_history_below {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α+9/10+1/100+τ/2000 < γ) : CompiledBudget k b D Q α τ growth γ := by
  let β := (2*α+9/10+1/100+τ/2000+γ)/2
  have hβ : 2*α+9/10+1/100+τ/2000 < β := by dsimp [β]; linarith
  have hβγ : β < γ := by dsimp [β]; linarith
  obtain ⟨ω,hω,work⟩ := eventually_historyTreeCost_below b D hα hτ hτ' hk hteams hg hgrowth β hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work A hA, eventually_rpow_gap hβγ (Q+1)] with n htree hgap
  intro r hr hmax T cap σ _ W G _ _ step fs L M U hL hM hU hf hm hu
  have hs := compile_size step (b*T) le_rfl fs L M hf hm
  have hc := slot_card_le k G (b*T) U hu
  have hx : ((compile step (b*T) le_rfl fs).size : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hs : ((compile step (b*T) le_rfl fs).size : ℝ) ≤ historyTreeCost k (L+1) M (b*T)).trans_lt
      (htree r hr hmax (L+1) M hL hM)
  have hy : (Fintype.card (Slot k G (b*T)) : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hc : (Fintype.card (Slot k G (b*T)) : ℝ) ≤ historyTreeCost k 0 U (b*T)).trans_lt
      (htree r hr hmax 0 U (by simpa using (Nat.cast_nonneg (L+1)).trans hL) hU)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^β) + r*(n:ℝ)^β :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)) hy
    _ = r*((Q+1)*(n:ℝ)^β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)

/-- The public frame and all guessed count bits fit below exponent 0.92, leaving room for the native traversal in Proposition 7.2(ii). -/
theorem eventually_compiled_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (92/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

/-- The compiled history also fits the block scheduler allowance at exponent 0.95. -/
theorem eventually_compiled_history {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (95/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOuterReplay
section
/-! # Independent private assignments on the public outer tree of site epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Outer

open Crossing Shortening Adaptive Packing
open scoped BigOperators Classical

universe u

variable {D K b : ℕ} {P Team Param Gadget Hidden E : Type} [Fintype Team] [Fintype Param]
    [Fintype Hidden] [Field E] {bits : P → ℕ} {A : ℕ → Type u}
    (layout : ∀ n, A n → Network D (Port K P n) (width bits K n))
    (bottom : A 0) (epoch : ∀ n, (Fin K → A n) → ProfileSum (A (n+1)))

/-- Row-major enumeration of the original batches after these packing stages. -/
local instance {n : ℕ} : Fintype (Port K Team n) := Replay.batchFinite K Team n

/-- The local evaluator for one actual site epoch, with a separate
conditioned tagged table for every child. `SiteReplay.term` supplies this
map on the geometric execution and its attained profile index. -/
abbrev Advance :=
  ∀ n (child : Fin K → A n),
    (∀ i, Tracked (Port K Team n) Param Gadget b (layout n (child i))) →
    (q : (epoch n child).Index) →
      Tracked (Port K Team (n+1)) Param Gadget b (layout (n+1) ((epoch n child).term q))

variable (base : Hidden → Tracked Team Param Gadget b (layout 0 bottom))
    (advance : Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := b) layout epoch)

/-- Replay the very same public epoch index used by the packing procedure.
The independently supplied bottom private strings are indexed row-major. -/
noncomputable def term : (n : ℕ) → (Fin (K^n) → Hidden) →
    (q : (packHistory bottom epoch n).Index) →
      Tracked (Port K Team n) Param Gadget b (layout n ((packHistory bottom epoch n).term q))
  | 0, z, _ => base (z 0)
  | n+1, z, q =>
    let h := packHistory bottom epoch n
    let child := fun i : Fin K => h.term (q.1 i)
    let tagged := fun i : Fin K => term n (fun j => z (copyIndex K n (i,j))) (q.1 i)
    advance n child tagged q.2

omit [Fintype Hidden] in
/-- The product over the conditioned inputs is the sum over exactly the
public profile histories returned by the recursive outer packing procedure. -/
theorem sum_terms (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (z : Fin (K^n) → Hidden) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ((base (z i)).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  induction n with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => ((base (z i)).valued values).tensor (fun p => x (i,p)))).trans
      (Fintype.sum_unique (fun _ : PUnit => ((base (z 0)).valued values).tensor (fun p => x (0,p)))).symm
  | succ n ih =>
    let h := packHistory bottom epoch n
    let val := fun i : Fin (K^(n+1)) => ((base (z i)).valued values).tensor (fun p => x (i,p))
    have flat := (copyIndex K n).prod_comp val
    rw [Fintype.prod_prod_type] at flat
    refine flat.symm.trans ?_
    let z' := fun (i : Fin K) (j : Fin (K^n)) => z (copyIndex K n (i,j))
    let x' := fun (i : Fin K) (p : Fin (K^n) × P) => x (copyIndex K n (i,p.1),p.2)
    trans ∏ i : Fin K, ∑ q : h.Index,
      ((term layout bottom epoch base advance n (z' i) q).valued values).tensor (nestedPorts bits K n (x' i))
    · exact Finset.prod_congr rfl fun i _ => ih (by omega) (z' i) (x' i)
    rw [Fintype.prod_sum]
    change _ = ∑ q : Σ c : Fin K → h.Index, (epoch n (fun i => h.term (c i))).Index, _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact exact n (by omega) (fun i => h.term (c i))
      (fun i => term layout bottom epoch base advance n (z' i) (c i)) (nestedPorts bits K (n+1) x)

/-- Sum over all fine inputs as well, commuting the finite hidden choices
past the public profile enumeration. This order matches a processor that
chooses the common public history before reading private cell factors. -/
theorem sum_private_and_public (values : Gadget → E) (top : ℕ)
    (exact : ∀ n, n < top → ∀ child tagged x, (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance n child tagged q).valued values).tensor x)
    (n : ℕ) (hn : n ≤ top) (x : Ports (fun q : Fin (K^n) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z : Fin (K^n) → Hidden, ((term layout bottom epoch base advance n z q).valued values).tensor
        (nestedPorts bits K n x) := by
  rw [Fintype.prod_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => sum_terms layout bottom epoch base advance values top exact n hn z x

end Diagonal.CellEntries.Outer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBroadcastRAM
section
/-! # Reading the dependent outer pack history from the native header copy

The first copied word is the evaluation mode. The reserved profile word begins
one address later, before the declarations and subtotal claims. The physical
bits include the forced zero suffix of the profile reservation. The public
profile equivalence decodes them to the original dependent history index and
its represented final state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM VPVNP.VerifierNetwork Packing TeamContraction JointHeader
open DiagonalResidueRAM (word word_val)
open RoutingISA (readings)

variable {R d w reserve : ℕ}

/-- Read the first auxiliary field of the evaluation header from the actual RAM. -/
def profileRAM (m : Memory w) (base : ℕ) (i : Fin reserve) : Bool :=
  decide ((m (base+1+i.val)).val = 1)

/-- The profile precedes every declaration and subtotal word. The returned machine word
is exactly the Boolean field bit at the specified offset, also when the machine width is zero. -/
theorem profile_word_at {m : Memory w} {base tallyBits : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat := by
  have tail := FlatAt.right (xs := [true])
    (ys := (List.ofFn profile ++ declarations) ++ (DiagonalTallyRAM.broadcast tallyBits claims).flatten) copy
  have bank : FlatAt m (base+1) (List.ofFn profile) := tail.left.left
  have hi : i.val < (List.ofFn profile).length := by simp
  have h := bank ⟨i.val,hi⟩
  change m (base+1+i.val) = word w (List.ofFn profile)[i.val].toNat at h
  simpa only [List.getElem_ofFn] using h

/-- Optional zero padding of the common physical header leaves each profile read at
the same absolute address. -/
theorem profile_word_at_padded {m : Memory w} {base tallyBits extra : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat :=
  profile_word_at profile declarations claims copy.left i

/-- At positive width, the natural readings of every copied profile bit are precisely zero or one. -/
theorem profile_reading_at {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : readings m (base+1+i.val) = (profile i).toNat := by
  change (m _).val = _
  rw [profile_word_at_padded profile declarations claims copy, word_val _ _
    ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hw.ne'))]

/-- Decode the whole fixed-width bank directly from RAM, before consuming declarations
and tally bits. -/
theorem profileRAM_eq_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra)) :
    profileRAM m base = profile := by
  funext i
  change decide (readings m (base+1+i.val) = 1) = profile i
  rw [profile_reading_at hw profile declarations claims copy i]
  cases profile i <;> rfl

/-- Reading the unpadded header gives the same entire profile bank. -/
theorem profileRAM_eq {m : Memory w} {base tallyBits : ℕ} (hw : 0 < w)
    (profile : Fin reserve → Bool) (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims)) :
    profileRAM m base = profile :=
  profileRAM_eq_of_copy (extra := 0) hw profile declarations claims (by simpa [padded] using copy)

/-- A valid physical profile copy has the zero machine word at every unused
reserved position, independently of any subsequent declaration or claim. -/
theorem profileRAM_padding {α : Type*} {active : ℕ} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) {m : Memory w} {base tallyBits extra : ℕ}
    (profile : Fin reserve → Bool) (valid : validProfile order fit ok profile)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) (hi : active ≤ i.val) : m (base+1+i.val) = 0 := by
  rw [profile_word_at_padded profile declarations claims copy i,valid.2 i hi]
  rfl

/-- Removing the reserved zero suffix from a broadcast word restores all the bits
of the checked encoder, including encoders whose states carry capacity proofs. -/
theorem readProfile_of_broadcast {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I) :
    readProfile order fit ((acceptedBroadcastOfEquiv order fit ok checked) q).val = (checked q).val := by
  change readProfile order fit (paddedProfile order (checked q).val) = _
  funext i
  simp [readProfile,paddedProfile]

/-- Exact physical readback for any checked outer profile equivalence. The recovered active
bits are the actual encoder output, and its inverse on the full padded bank recovers the index. -/
theorem decodeBroadcastOfEquiv_of_copy {I α : Type*} {active : ℕ} (order : α ≃ Fin active)
    (fit : active ≤ reserve) (ok : (α → Bool) → Prop) (checked : I ≃ {g // ok g}) (q : I)
    {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedBroadcastOfEquiv order fit ok checked
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    (∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q) ∧
      readProfile order fit (profileRAM m base) = (checked q).val := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨⟨h ▸ (E q).property, E.injective ((E.apply_symm_apply _).trans (Subtype.ext h))⟩,?_⟩
  rw [h]
  exact readProfile_of_broadcast order fit ok checked q

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]
  (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
  (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
  (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
  (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)

/-- The output state computed from a decoded physical profile represents exactly the
corresponding term of the dependent pack history. This also applies to factory histories,
whose term contains the physical pack and its routes. -/
theorem acceptedOuterBroadcast_state (q : (packHistory bottom epoch T).Index) :
    let bank := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit q
    rep T (output step T le_rfl (repeatLeaf K f T) x (readProfile (broadcastOrder K width order T) fit bank.val))
      ((packHistory bottom epoch T).term q) := by
  intro bank
  let Q := outerEquiv bottom epoch T (le_refl T)
  let idx := Q.symm q
  let code := encode C T (le_refl T) (repeatLeaf K bottom T) idx
  have read : readProfile (broadcastOrder K width order T) fit bank.val = code := by
    change readProfile (broadcastOrder K width order T) fit (paddedProfile (broadcastOrder K width order T) code) = code
    funext i
    simp [readProfile,paddedProfile]
  have hl (n : ℕ) : LeafState rep x n (repeatLeaf K bottom n) (repeatLeaf K f n) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact fun _ => ih
  have hs := (semantics C rep step correct T le_rfl _ _ x (hl T) code).2 idx rfl
  rw [read]
  have finalState := outerEquiv_state bottom epoch T (le_refl T) idx
  change (packHistory bottom epoch T).term (Q idx) = _ at finalState
  rw [show Q idx = q from Q.apply_symm_apply q] at finalState
  exact finalState.symm ▸ hs

/-- Decoding from a valid physical RAM word recovers the unique history and its represented
final state. Distinct histories are distinguished even when their final packs agree. -/
theorem decodeOuterRAM {m : Memory w} {base : ℕ}
    (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    let q := E.symm ⟨profileRAM m base,passed⟩
    (∃! i, (E i).val = profileRAM m base) ∧
      rep T (output step T le_rfl (repeatLeaf K f T) x
        (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
        ((packHistory bottom epoch T).term q) := by
  intro E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  refine ⟨⟨q,congrArg Subtype.val eqv,fun i hi => E.injective (Subtype.ext (hi.trans (congrArg Subtype.val eqv).symm))⟩,?_⟩
  have state := acceptedOuterBroadcast_state bottom epoch C rep step correct f x hx width order fit q
  change rep T (output step T le_rfl (repeatLeaf K f T) x
    (readProfile (broadcastOrder K width order T) fit (E q).val)) ((packHistory bottom epoch T).term q) at state
  rwa [eqv] at state

/-- A genuine history written into the copied evaluation header decodes back to itself.
The subtotal bank, declaration bits and optional header padding may be arbitrary. -/
theorem decodeOuterRAM_of_copy {m : Memory w} {base tallyBits extra : ℕ} (hw : 0 < w)
    (q : (packHistory bottom epoch T).Index) (declarations : List Bool) (claims : Fin R → Fin d → ℕ) :
    let E := acceptedOuterBroadcast bottom epoch C rep step correct f x hx width order fit
    FlatAt m base (padded (evaluation (List.ofFn (E q).val ++ declarations) tallyBits claims) extra) →
    ∃ passed, E.symm ⟨profileRAM m base,passed⟩ = q := by
  intro E copy
  have h := profileRAM_eq_of_copy hw (E q).val declarations claims copy
  refine ⟨h ▸ (E q).property, ?_⟩
  apply E.injective
  exact (E.apply_symm_apply _).trans (Subtype.ext h)

/-- For the capacity-restricted factory encoder, accepted physical bits still
decode to the original unrestricted history index and its actual final routed pack. -/
theorem boundedOuterRAM_state (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (code : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (localOK : LocalCorrect code (fun j z a => rep j z a.val) step) (hLeaf : rep 0 (f.eval x) leaf.val)
    {m : Memory w} {base : ℕ} (passed : validProfile (broadcastOrder K width order T) fit
      (fun g => flag step T le_rfl (repeatLeaf K f T) x g = true) (profileRAM m base)) :
    let checked := acceptedOuterBounded epoch good closed leaf code rep step localOK f x hLeaf
    let E := acceptedBroadcastOfEquiv (broadcastOrder K width order T) fit _ checked
    let q := E.symm ⟨profileRAM m base,passed⟩
    rep T (output step T le_rfl (repeatLeaf K f T) x
      (readProfile (broadcastOrder K width order T) fit (profileRAM m base)))
      ((packHistory leaf.val epoch T).term q) := by
  intro checked E q
  have eqv : E q = ⟨profileRAM m base,passed⟩ := E.apply_symm_apply _
  have h := readProfile_of_broadcast (broadcastOrder K width order T) fit _ checked q
  change readProfile (broadcastOrder K width order T) fit (E q).val = (checked q).val at h
  rw [eqv] at h
  rw [h]
  exact acceptedOuterBounded_state epoch good closed leaf code rep step localOK f x hLeaf q

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGuardedFrame
section
/-! # Wiring the physical profile reservation into the public history frame

The active profile fields use their child-major ordinals. The trailing reservation is checked
for zero in the same shared gate program as the original validity flag. Every selected output
bit refers directly to its original gate result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve : ℕ}

private def inputPin (order : S ≃ Fin active) (fit : active ≤ reserve) : σ ⊕ S → σ ⊕ Fin reserve :=
  Sum.elim Sum.inl (fun j => .inr ((order j).castLE fit))

private def padPos (fit : active ≤ reserve) (j : Fin (reserve-active)) : Fin reserve := ⟨active+j.val,by omega⟩

private def padCheck (fit : active ≤ reserve) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) :=
  .and (.input (.inr (.inr ()))) (every fun j : Fin (reserve-active) => .not (.input (.inl (.inr (padPos fit j)))))

private noncomputable def padPost (fit : active ≤ reserve) : Frame ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) (V ⊕ Unit) :=
  (((Frame.initial id).step (fun _ : Unit => padCheck fit)).withInput).select
    (Sum.elim (fun i => .inl (.inr (.inl i))) Sum.inr)

/-- A gate list taking the copied physical bits, retaining all live outputs and testing the
unused tail of the public profile array exactly once. -/
noncomputable def paddedFrame (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) : Frame (σ ⊕ Fin reserve) (V ⊕ Unit) :=
  (padPost fit).subst (f.subst (Frame.initial (inputPin order fit))).withInput

private theorem wired (order : S ≃ Fin active) (fit : active ≤ reserve)
    (x : σ → Bool) (word : Fin reserve → Bool) :
    (Frame.initial (inputPin order fit)).eval (Sum.elim x word) = Sum.elim x (readProfile order fit word) := by
  funext j; cases j <;> simp [inputPin,readProfile]

/-- Original output bits are read at the exact physical profile assignment. -/
theorem paddedFrame_state (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) (i : V) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inl i) =
      f.eval (Sum.elim x (readProfile order fit word)) (.inl i) := by
  simp [paddedFrame,padPost,wired]

/-- The gate guard rejects each malformed active assignment and every nonzero tail bit. -/
theorem paddedFrame_valid (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (x : σ → Bool) (word : Fin reserve → Bool) :
    (paddedFrame f order fit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word := by
  let u := (f.subst (Frame.initial (inputPin order fit))).withInput.eval (Sum.elim x word)
  have hi : (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _)).eval u = u := funext (Frame.initial_eval id u)
  rw [paddedFrame,Frame.subst_eval]
  change (padPost fit).eval u (.inr ()) = true ↔ _
  simp only [padPost,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.step_eval,hi,padCheck,
    StatementCircuit.Expr.eval,Bool.and_eq_true,every_eval,Bool.not_eq_true',validProfile]
  have original : u (.inr (.inr ())) = f.eval (Sum.elim x (readProfile order fit word)) (.inr ()) := by simp [u,wired]
  rw [original]
  apply and_congr_right; intro _
  have bit (j : Fin (reserve-active)) : u (.inl (.inr (padPos fit j))) = word (padPos fit j) := by simp [u]
  simp only [bit]
  refine ⟨fun h i hi => ?_,fun h j => h _ (by dsimp [padPos]; omega)⟩
  have eq : padPos fit (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active)) = i := Fin.ext (by dsimp [padPos]; omega)
  simpa only [eq] using h (⟨i.val-active,by have := i.isLt; omega⟩ : Fin (reserve-active))

/-- Only the padding checks and one final conjunction are added to the shared frame. -/
theorem paddedFrame_size (f : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve) :
    (paddedFrame f order fit).size ≤ f.size + 3*(reserve-active)+3 := by
  have hv := every_size (fun j : Fin (reserve-active) =>
    (StatementCircuit.Expr.not (.input (.inl (.inr (padPos fit j)))) : Expr ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)))) 2 (fun _ => le_rfl)
  have check : (padCheck (σ := σ) (V := V) fit).size ≤ 3*(reserve-active)+3 := by
    simp only [padCheck,StatementCircuit.Expr.size]; omega
  have h := Frame.step_size_le (Frame.initial (id : ((σ ⊕ Fin reserve) ⊕ (V ⊕ Unit)) → _))
    (fun _ : Unit => padCheck fit) _ (fun _ => check)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [paddedFrame,padPost,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,
    Nat.zero_add,Nat.add_assoc] using Nat.add_le_add_left h f.size

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
