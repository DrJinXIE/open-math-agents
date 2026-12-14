-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0026
import OAI.Computability.BorderVNP.CoverDeckProductRoute
import OAI.Fused.B0018
import OAI.Fused.B0083
import OAI.Fused.B0076x4

-- SOURCE OAI.Computability.BorderVNP.PackedGridDeck
section
/-! # Simple private paths in the actual product of congruence covers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open BorderVNP.Cover

/-- The public channel alphabet is fixed by the number of surface factors and the finite
symmetric list of quaternion routing generators, independently of the cover level. -/
abbrev Direction (q : ℕ) := Fin q × {a : Orderˣ // a ∈ routingGenerators}

/-- Right multiplication by one fixed letter in one coordinate of the product host. -/
noncomputable def step (q l : ℕ) (a : Direction q) : Fin q → Deck l :=
  productStep q l (a.1, ⟨a.2.val,routingGenerators_mem _ a.2.property⟩)

/-- The same public alphabet supplies the reverse of every step. -/
theorem inverse_letter (q l : ℕ) (j : Direction q) :
    ∃ k, step q l k = (step q l j)⁻¹ := by
  refine ⟨(j.1,⟨j.2.val⁻¹,routingGenerators_inv _ j.2.property⟩),?_⟩
  funext i
  by_cases hi : i = j.1 <;> simp [step,productStep,hi]
  exact QuotientGroup.mk_inv ((gamma l).subgroupOf (gamma 1)) (⟨j.2.val,routingGenerators_mem _ j.2.property⟩ : gamma 1)

/-- The actual cubic diameter bound holds over the public finite alphabet. -/
theorem short_words (q d : ℕ) (u : Fin q → Deck (d+2)) :
    ∃ w : List (Direction q), w.length ≤ q*(1+3*d^3) ∧ (w.map (step q (d+2))).prod = u := by
  obtain ⟨w,hg,hl,hp⟩ := product_deck_diameter q d 1 u
  let encode (x : {a // a ∈ w}) : Direction q := (x.val.1,⟨x.val.2.val,hg _ x.property⟩)
  refine ⟨w.attach.map encode,by simpa using hl,?_⟩
  have he : (w.attach.map encode).map (step q (d+2)) = w.map (productStep q (d+2)) := by
    rw [List.map_map]
    change w.attach.map (fun x => productStep q (d+2) x.val) = _
    exact List.attach_map_val
  simpa [he] using hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedProfiles
section
/-! # Adaptive epoch profiles and exterior contraction

Proposition 7.2 applies Lemma 6.1 to a tree of packs. A parent chooses profiles *after* its
children's profiles are known. The indexing below therefore keeps the dependent sum over those
choices. Its leaf count is the number of copies of the substituted network, and the final tensor
identity remains valid when its ports are attached to the original physical links and pins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing

/-- The actual free ports of a pack, retaining the copy number within each bottom bundle. -/
def PackPorts (P : Type) (b K : ℕ) : ℕ → Type
  | 0 => Fin b × P
  | t + 1 => Fin K × PackPorts P b K t

/-- Each copy retains the width of each of its original ports. -/
def packWidth {P : Type} (bits : P → ℕ) (b K : ℕ) : (t : ℕ) → PackPorts P b K t → ℕ
  | 0, p => bits p.2
  | t + 1, p => packWidth bits b K t p.2

instance {P : Type} [Fintype P] (b K : ℕ) (t : ℕ) : Fintype (PackPorts P b K t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype (Fin b × P))
  | succ t ih => exact inferInstanceAs (Fintype (Fin K × PackPorts P b K t))

/-- There are `b * K^t` original copies in the level-`t` pack. -/
theorem card_packPorts {P : Type} [Fintype P] (b K t : ℕ) :
    Fintype.card (PackPorts P b K t) = b * K^t * Fintype.card P := by
  induction t with
  | zero =>
    change Fintype.card (Fin b × P) = _
    rw [Fintype.card_prod, Fintype.card_fin, pow_zero, mul_one]
  | succ t ih =>
    change Fintype.card (Fin K × PackPorts P b K t) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]; ring

/-- A network together with its actual local entries. -/
abbrev ValuedPack (R : Type*) (D : ℕ) {P : Type} (bits : P → ℕ) :=
  Shortening.Pack D P bits R

/-- Parallel composition of the networks, also combining their local tables. -/
def parallelPacks {R : Type*} {D K : ℕ} {P : Type} {bits : P → ℕ}
    (input : Fin K → ValuedPack R D bits) : ValuedPack R D (fun p : Fin K × P => bits p.2) :=
  ⟨Network.parallel (fun i => (input i).1), Network.parallelTables _ (fun i => (input i).2)⟩

/-- The original batch with every copy kept independent, prior to any shortening. -/
def unshortened {R : Type*} {D : ℕ} {P : Type} {bits : P → ℕ}
    (original : ValuedPack R D bits) (b K : ℕ) : (t : ℕ) → ValuedPack R D (packWidth bits b K t)
  | 0 => parallelPacks (fun _ : Fin b => original)
  | t+1 => parallelPacks (fun _ : Fin K => unshortened original b K t)

/-- Finite summands of a tensor identity, with separate indices retained for equal summands. -/
structure ProfileSum (A : Type*) where
  /-- A valid choice of all profiles producing this summand. -/
  Index : Type
  /-- Enumeration of the valid choices. -/
  finite : Fintype Index
  /-- Publicly selected network, including the boxes it retains. -/
  term : Index → A

attribute [instance] ProfileSum.finite

/-- Choose the children independently, then select a parent profile from the finite set for
those exact child packs. -/
def combineProfiles {A B : Type*} {K : ℕ} (input : Fin K → ProfileSum A)
    (epoch : (Fin K → A) → ProfileSum B) : ProfileSum B where
  Index := Σ c : ∀ i, (input i).Index, (epoch (fun i => (input i).term (c i))).Index
  finite := inferInstance
  term h := (epoch (fun i => (input i).term (h.1 i))).term h.2

/-- Build the dependent history index through every epoch, retaining the final pack at each leaf. -/
def packHistory {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1))) :
    (t : ℕ) → ProfileSum (Pack t)
  | 0 => ⟨PUnit, inferInstance, fun _ => bottom⟩
  | t+1 => combineProfiles (fun _ => packHistory bottom epoch t) (epoch t)

section Contraction

variable {R : Type*} [CommSemiring R] {P : Type} {bits : P → ℕ} {D b K : ℕ}
variable (original : ValuedPack R D bits)
variable (epoch : ∀ t, (Fin K → ValuedPack R D (packWidth bits b K t)) →
  ProfileSum (ValuedPack R D (packWidth bits b K (t+1))))

/-- Pointwise form of the one-epoch identity in Lemma 6.1. The profile enumeration can depend
on the public configuration of the child packs. -/
def ExactEpoch : Prop :=
  ∀ t input (x : Ports (packWidth bits b K (t+1))),
    (parallelPacks input).1.value (parallelPacks input).2 x =
      ∑ j, ((epoch t input).term j).1.value ((epoch t input).term j).2 x

/-- Index the actual outputs of a sequence of cable removals, insertions and grouped profile
replacements, retaining the original multiplicities. -/
noncomputable def replacementProfiles {p : ValuedPack R D bits} (H : Shortening.History p) :
    ProfileSum (ValuedPack R D bits) where
  Index := Fin H.outputs.length
  finite := inferInstance
  term := H.outputs.get

private theorem sumGet {A R : Type*} [AddCommMonoid R] (l : List A) (f : A → R) :
    (l.map f).sum = ∑ j : Fin l.length, f (l.get j) := by
  have h := congrArg (fun xs : List A => (xs.map f).sum) (List.ofFn_get (l := l)).symm
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h

/-- A concrete cable-replacement history at every combined pack satisfies the one-epoch
identity, including cuts of previously introduced selector cables. -/
theorem exactEpoch_of_replacements
    (select : ∀ t (child : Fin K → ValuedPack R D (packWidth bits b K t)),
      Shortening.History (parallelPacks child)) :
    ExactEpoch (fun t child => replacementProfiles (select t child)) := by
  intro t child x
  let H := select t child
  change (parallelPacks child).tensor x = ∑ j : Fin H.outputs.length, (H.outputs.get j).tensor x
  exact (H.sum_outputs x).trans (sumGet H.outputs (fun q : ValuedPack R D (packWidth bits b K (t+1)) => q.tensor x))

/-- Summing over *valid adaptive profile histories* gives the original parallel tensor. -/
theorem value_packHistory (hid : ExactEpoch epoch) (t : ℕ) (x : Ports (packWidth bits b K t)) :
    let H := packHistory (unshortened original b K 0) epoch t
    (unshortened original b K t).1.value (unshortened original b K t).2 x =
      ∑ h, (H.term h).1.value (H.term h).2 x := by
  classical
  dsimp only
  induction t with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (unshortened original b K 0).1.value
      (unshortened original b K 0).2 x)).symm
  | succ t ih =>
    let H := packHistory (unshortened original b K 0) epoch t
    rw [show (unshortened original b K (t+1)).1.value (unshortened original b K (t+1)).2 x =
      ∏ i : Fin K, (unshortened original b K t).1.value (unshortened original b K t).2
        (fun p => x (i,p)) from Network.parallel_value (fun _ : Fin K => (unshortened original b K t).1)
          (fun _ : Fin K => (unshortened original b K t).2) x]
    trans ∏ i : Fin K, ∑ h : H.Index, (H.term h).1.value (H.term h).2 (fun p => x (i,p))
    · exact Finset.prod_congr rfl fun i _ => ih (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ h : Σ c : Fin K → H.Index, (epoch t (fun i => H.term (c i))).Index,
      ((epoch t (fun i => H.term (h.1 i))).term h.2).1.value
        ((epoch t (fun i => H.term (h.1 i))).term h.2).2 x
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).1)
      (fun i => (H.term (c i)).2) x).symm.trans (hid t (fun i => H.term (c i)) x)

/-- The same sum identity holds after sewing on exterior links, pins or polynomial-valued
tables. Each exterior bit is summed only once. -/
theorem value_sew_packHistory [Fintype P] (hid : ExactEpoch epoch) (t : ℕ) {Q : Type*}
    {free : Q → ℕ} (outside : Network D (Q ⊕ PackPorts P b K t)
      (Sum.elim free (packWidth bits b K t))) (outer : outside.Tables R) (x : Ports free) :
    let source := unshortened original b K t
    let H := packHistory (unshortened original b K 0) epoch t
    (outside.sew source.1).value (outside.sewTables source.1 outer source.2) x =
      ∑ h, (outside.sew (H.term h).1).value (outside.sewTables (H.term h).1 outer (H.term h).2) x :=
  Network.value_sew_sum outside outer _ _ _ _ (value_packHistory original epoch hid t) x

end Contraction

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBounds
section
/-! # Resource bounds along a selected profile history

At each node the recorded history chooses one of the actual outputs of Lemma 6.1 after its
`K` input histories have been fixed. The potential and the two local maxima are propagated over
these exact choices. The public work sums over the nodes of this selected tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {Pack : ℕ → Type*} {K : ℕ} (bottom : Pack 0)
    (epoch : ∀ t, (Fin K → Pack t) → ProfileSum (Pack (t + 1)))

/-- Induction over histories permits the next epoch to depend on all the previous profiles. -/
theorem history_induction (P : ∀ t, Pack t → Prop) (h0 : P 0 bottom)
    (hstep : ∀ t child, (∀ i, P t (child i)) → ∀ q, P (t+1) ((epoch t child).term q)) :
    ∀ t (q : (packHistory bottom epoch t).Index), P t ((packHistory bottom epoch t).term q) := by
  intro t
  induction t with
  | zero => exact fun _ => h0
  | succ t ih => exact fun q => hstep t _ (fun i => ih (q.1 i)) q.2

private def childMax {α : Type*} [LinearOrder α] (hK : 0 < K) (x : Fin K → α) : α :=
  univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ x

private theorem childMax_le {α : Type*} [LinearOrder α] (hK : 0 < K) (x : Fin K → α)
    {M : α} (h : ∀ i, x i ≤ M) : childMax hK x ≤ M :=
  sup'_le _ _ fun i _ => h i

/-- Per-tile descriptor and expanded-weight estimates through all selected epochs.
Apply the theorem separately to the two measures, retaining earlier local boxes in each. -/
theorem history_local_bound (hK : 0 < K) (M : ∀ t, Pack t → ℕ) (C : ℕ)
    (step : ∀ t child q, M (t+1) ((epoch t child).term q) + 1 ≤
      C * ((univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => M t (child i))) + 1)) :
    ∀ t (q : (packHistory bottom epoch t).Index),
      M t ((packHistory bottom epoch t).term q) + 1 ≤ C ^ t * (M 0 bottom + 1) := by
  apply history_induction bottom epoch (fun t p => M t p + 1 ≤ C^t * (M 0 bottom + 1)) (by simp)
  intro t child hc q
  have hm' : childMax hK (fun i => M t (child i)) + 1 ≤ C^t * (M 0 bottom + 1) := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => M t (child i))
    rw [childMax, hi]
    exact hc i
  calc
    _ ≤ _ := step t child q
    _ ≤ C * (C^t * (M 0 bottom + 1)) := Nat.mul_le_mul_left C hm'
    _ = _ := by rw [pow_succ']; ring

/-- Normalizing (6.1) by the exact number of copies represented by each selected history
makes the largest input potential decay by a factor of two per epoch. -/
theorem history_potential_bound (hK : 0 < K) {b : ℕ} (hb : 0 < b)
    (I : ∀ t, Pack t → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (step : ∀ t child q, I (t+1) ((epoch t child).term q) / K ≤
      (univ.sup' ⟨⟨0, hK⟩, mem_univ _⟩ (fun i => I t (child i))) / 2 + A) :
    ∀ t (q : (packHistory bottom epoch t).Index),
      I t ((packHistory bottom epoch t).term q) / (b * (K : ℝ)^t) ≤
        (I 0 bottom / b) / 2 ^ t + 2 * A := by
  let f := fun (t : ℕ) => I 0 bottom / b / (2 : ℝ)^t + 2 * A
  let S := fun (t : ℕ) => (b : ℝ) * (K : ℝ)^t
  have hK' : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hS t : 1 ≤ S t := one_le_mul_of_one_le_of_one_le hb' (one_le_pow₀ hK')
  have hS0 t : 0 < S t := zero_lt_one.trans_le (hS t)
  have hK0 := zero_lt_one.trans_le hK'
  have hb0 := zero_lt_one.trans_le hb'
  suffices h : ∀ t (q : (packHistory bottom epoch t).Index),
      I t ((packHistory bottom epoch t).term q) ≤ f t * S t by
    exact fun t q => (div_le_iff₀ (hS0 t)).mpr (h t q)
  apply history_induction bottom epoch (fun t p => I t p ≤ f t * S t)
  · dsimp [f, S]
    simp only [pow_zero, div_one, mul_one]
    rw [add_mul, div_mul_cancel₀ _ hb0.ne']
    exact le_add_of_nonneg_right (by positivity)
  · intro t child hc q
    have hm := childMax_le hK (fun i => I t (child i)) hc
    have hraw : I (t+1) ((epoch t child).term q) ≤ (f t * S t / 2 + A) * K :=
      (div_le_iff₀ hK0).mp ((step t child q).trans (by change childMax hK _ / 2 + A ≤ _; linarith))
    calc
      _ ≤ _ := hraw
      _ ≤ (f t * S t / 2 + A * S t) * K := by
        gcongr; exact le_mul_of_one_le_right hA (hS t)
      _ = _ := by dsimp [f, S]; rw [pow_succ, pow_succ]; ring

/-- Public word operations performed by a single reconstruction, including every visited node. -/
def historyTicks (ticks : ∀ t, Pack t → ℕ) :
    (t : ℕ) → (packHistory bottom epoch t).Index → ℕ
  | 0, _ => ticks 0 bottom
  | t+1, q =>
    (∑ i, historyTicks ticks t (q.1 i)) + ticks (t+1) ((packHistory bottom epoch (t+1)).term q)

/-- With cost at most `M` per pack at every level, reconstruction of a single final history
takes at most `(T+1) K^T M` ticks. No work is charged for unused profile branches. -/
theorem historyTicks_le (hK : 0 < K) (ticks : ∀ t, Pack t → ℕ) (M T : ℕ)
    (hm : ∀ t ≤ T, ∀ q, ticks t ((packHistory bottom epoch t).term q) ≤ M)
    (q : (packHistory bottom epoch T).Index) :
    historyTicks bottom epoch ticks T q ≤ (T + 1) * K^T * M := by
  induction T with
  | zero =>
    change ticks 0 bottom ≤ _
    simpa using (show ticks 0 bottom ≤ M from hm 0 le_rfl q)
  | succ t ih =>
    have hchild (i : Fin K) := ih (fun j hj => hm j (by omega)) (q.1 i)
    have hsum : ∑ i : Fin K, historyTicks bottom epoch ticks t (q.1 i) ≤ K * ((t+1) * K^t * M) := by
      simpa using (sum_le_sum (s := univ) (fun i _ => hchild i))
    have hpos : 1 ≤ K ^ (t+1) := Nat.one_le_pow _ _ hK
    calc
      _ ≤ K * ((t+1) * K^t * M) + M := add_le_add hsum (hm _ le_rfl q)
      _ ≤ K * ((t+1) * K^t * M) + K^(t+1) * M := by
        gcongr; exact Nat.le_mul_of_pos_left M hpos
      _ = _ := by rw [pow_succ]; ring

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAdaptiveTree
section
/-!
# The actual adaptive K-ary history tree inside one shortening epoch

Each node stores its K distinct predecessor histories and its new joint
profile. For an arbitrary tuple of initial packs the histories are finite.
The associated numerical batch is indexed by these same nodes and keeps
the exact predecessor projections used in the tensor expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing Finset
open scoped Classical

universe u

/-- The ordered original leaves of a single depth-n node. -/
def Leaves (k : ℕ) (A : Type u) : ℕ → Type u
  | 0 => A
  | n+1 => Fin k → Leaves k A n

/-- Public free ports after n stages, with each child's indices kept distinct. -/
def Port (k : ℕ) (P : Type) : ℕ → Type
  | 0 => P
  | n+1 => Fin k × Port k P n

/-- The bit width of a free port is inherited from its original leaf. -/
def width {P : Type} (bits : P → ℕ) (k : ℕ) : (n : ℕ) → Port k P n → ℕ
  | 0 => bits
  | n+1 => fun p => width bits k n p.2

/-- The independent tensor product of the given K^n input packs. -/
def parallelLeaves {D k : ℕ} {P : Type} {bits : P → ℕ} {R A : Type*}
    (leaf : A → Pack D P bits R) : (n : ℕ) → Leaves k A n → Pack D (Port k P n) (width bits k n) R
  | 0, x => leaf x
  | n+1, x => parallelPacks (fun i => parallelLeaves leaf n (x i))

/-- One bounded-height family of adaptive profile choices on the actual
child states. No stage is requested beyond the final round. -/
structure System (k b : ℕ) (A : ℕ → Type u) where
  /-- Profile enumeration and output state of a step after its inputs are known. -/
  choose : ∀ n, n < b → (Fin k → A n) → ProfileSum (A (n+1))

/-- A node history names a physical state at its stage. The set of all
possible starting states may be infinite; each fixed input tuple has
only finitely many attainable histories. -/
structure Layer (A : Type u) where
  /-- History and its initial leaf names. -/
  Name : Type u
  /-- The chosen output state. -/
  state : Name → A

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- Nodes store predecessor names and the attained profile of their actual child states. -/
def layer : (j : ℕ) → Layer (A j)
  | 0 => ⟨A 0,id⟩
  | n+1 =>
    let old := layer n
    { Name := Σ c : Fin k → old.Name, Σ h : PLift (n < b), (S.choose n h.down (fun i => old.state (c i))).Index
      state := fun z => (S.choose n z.2.1.down (fun i => old.state (z.1 i))).term z.2.2 }

/-- The true predecessor projections and measured state quantities give
the numerical Batch for the finite-stage recurrence. -/
def batch (W X : ∀ n, A n → ℝ) : Batch k where
  Packs := fun n => (S.layer n).Name
  child := fun p => p.1
  length := fun {n} p => W n ((S.layer n).state p)
  concentration := fun {n} p => X n ((S.layer n).state p)

/-- Lift a fixed parent profile into the global node history above the
specified child histories, retaining all those histories. -/
def nextNames (j : ℕ) (hj : j < b) (c : Fin k → (S.layer j).Name) : ProfileSum (S.layer (j+1)).Name :=
  let p := S.choose j hj (fun i => (S.layer j).state (c i))
  ⟨p.Index,p.finite,fun q => ⟨c,⟨⟨hj⟩,q⟩⟩⟩

/-- All attainable histories above an arbitrary fixed tuple of original
leaf states. Distinct profile choices retain separate summands. -/
def histories : (n : ℕ) → n ≤ b → Leaves k (A 0) n → ProfileSum (S.layer n).Name
  | 0, _, a => ⟨PUnit,inferInstance,fun _ => a⟩
  | n+1, hn, a => combineProfiles (fun i => histories n (by omega) (a i)) (S.nextNames n (by omega))

variable {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
variable (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R)

/-- A pointwise tensor identity on the concrete K child packs for each
attained next-stage profile. -/
def Exact : Prop :=
  ∀ j (hj : j < b) (c : Fin k → A j) (x : Ports (width bits k (j+1))),
    (parallelPacks (fun i => pack j (c i))).tensor x =
      ∑ q, (pack (j+1) ((S.choose j hj c).term q)).tensor x

set_option maxHeartbeats 1200000 in
/-- For every arbitrary input leaf tuple, the sum on the actual dependent
profile histories gives its full independent tensor product. -/
theorem tensor_histories (exact : S.Exact pack) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (x : Ports (width bits k n)) :
    (parallelLeaves (pack 0) n a).tensor x =
      ∑ q, (pack n ((S.layer n).state ((S.histories n hn a).term q))).tensor x := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun _ : PUnit => (pack 0 a).tensor x)).symm
  | succ n ih =>
    let H := fun i : Fin k => S.histories n (by omega) (a i)
    let z := fun (i : Fin k) (t : (H i).Index) => (S.layer n).state ((H i).term t)
    refine (Network.parallel_value (fun i => (parallelLeaves (pack 0) n (a i)).layout)
      (fun i => (parallelLeaves (pack 0) n (a i)).table) x).trans ?_
    trans ∏ i : Fin k, ∑ h : (H i).Index, (pack n (z i h)).tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (a i) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ y : Σ c : ∀ i, (H i).Index, (S.choose n (by omega) (fun i => z i (c i))).Index,
      (pack (n+1) ((S.choose n (by omega) (fun i => z i (y.1 i))).term y.2)).tensor x
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (pack n (z i (c i))).layout)
      (fun i => (pack n (z i (c i))).table) x).symm.trans (exact n (by omega) (fun i => z i (c i)) x)

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAdaptiveInputs
section
/-!
# Restricting the physical batch to its actual input leaves

An upper bound on the cost of the chosen K^b leaves bounds every
history above those leaves. Other admissible starting packs at the
same cover level may have arbitrarily larger cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Packing

universe u

/-- A predicate on every original input in a finite leaf tuple. -/
def allLeaves {k : ℕ} {A : Type u} (test : A → Prop) : (n : ℕ) → Leaves k A n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, allLeaves test n (a i)

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- A history passes the input bound precisely when each of its original
leaf states passes. -/
def fromInputs (test : A 0 → Prop) : (n : ℕ) → (S.layer n).Name → Prop
  | 0, a => test a
  | n+1, z => ∀ i, fromInputs test n (z.1 i)

/-- Every attained histogram history over a given leaf tuple has exactly
that tuple's admissible leaves. -/
theorem fromInputs_histories (test : A 0 → Prop) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (ha : allLeaves test n a) (q : (S.histories n hn a).Index) :
    S.fromInputs test n ((S.histories n hn a).term q) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact fun i => ih (by omega) (a i) (ha i) (q.1 i)

/-- The actual K-ary batch restricted to nodes satisfying the chosen initial predicate. -/
def batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop) : Batch k where
  Packs := fun n => {a : (S.layer n).Name // S.fromInputs test n a}
  child := fun z i => ⟨z.val.1 i,z.property i⟩
  length := fun {n} p => W n ((S.layer n).state p.val)
  concentration := fun {n} p => X n ((S.layer n).state p.val)

/-- Passing to the chosen input leaves preserves both stage bounds. -/
theorem stageBounds_batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop)
    {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : (S.batch W X).StageBounds hk r V C) :
    (S.batchFrom W X test).StageBounds hk r V C := fun i z => rows i z.val

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenAdaptiveFlatten
section
/-!
# Flat port and leaf numbers of a complete shortening tree

The first branch digit is the most significant. A child number `i` and
local copy ordinal `j` have flat index `k^b * i + j`. Every flattened port
keeps its original width and every child pack keeps its own tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

/-- Row-major numbering of the children and their depth-`b` leaves. -/
def copyIndex (k b : ℕ) : Fin k × Fin (k^b) ≃ Fin (k^(b+1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))

/-- The first branch digit strides by the full number of copies beneath that branch. -/
theorem copyIndex_val (k b : ℕ) (i : Fin k) (j : Fin (k^b)) :
    (copyIndex k b (i,j)).val = k^b * i.val + j.val := Nat.add_comm _ _

private def singletonPort (P : Type) : P ≃ Fin 1 × P where
  toFun p := (0,p)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Relabel the free ports by their flat leaf number and their original port. -/
def portEquiv (k : ℕ) (P : Type) : (b : ℕ) → Port k P b ≃ Fin (k^b) × P
  | 0 => singletonPort P
  | b+1 => ((Equiv.refl (Fin k)).prodCongr (portEquiv k P b)).trans
      ((Equiv.prodAssoc (Fin k) (Fin (k^b)) P).symm.trans ((copyIndex k b).prodCongr (Equiv.refl P)))

/-- The child and local ordinal give the row-major flat port exactly. -/
theorem portEquiv_succ (k : ℕ) (P : Type) (b : ℕ) (i : Fin k) (p : Port k P b) :
    portEquiv k P (b+1) (i,p) = (copyIndex k b (i,(portEquiv k P b p).1),(portEquiv k P b p).2) := rfl

/-- The relabelling keeps the original bit width of every external slot. -/
theorem width_portEquiv {P : Type} (bits : P → ℕ) (k : ℕ) (b : ℕ) (p : Port k P b) :
    width bits k b p = bits (portEquiv k P b p).2 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih p.2

/-- A complete tree of arbitrary leaf values is bijective to an arbitrary flat array. -/
def leavesEquiv (k : ℕ) (A : Type*) : (b : ℕ) → (Fin (k^b) → A) ≃ Leaves k A b
  | 0 => Equiv.funUnique (Fin 1) A
  | b+1 => ((copyIndex k b).symm.arrowCongr (Equiv.refl A)).trans
      ((Equiv.curry (Fin k) (Fin (k^b)) A).trans (Equiv.piCongrRight fun _ => leavesEquiv k A b))

/-- A child receives exactly its contiguous row-major block of the input array. -/
theorem leavesEquiv_succ (k : ℕ) (A : Type*) (b : ℕ) (flat : Fin (k^(b+1)) → A) (i : Fin k) :
    leavesEquiv k A (b+1) flat i = leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))) := rfl

/-- Pull a flat external assignment onto the nested free ports. -/
def nestedPorts {P : Type} (bits : P → ℕ) (k b : ℕ)
    (x : Ports (fun p : Fin (k^b) × P => bits p.2)) : Ports (width bits k b) :=
  fun p t => x (portEquiv k P b p) (Fin.cast (width_portEquiv bits k b p) t)

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

/-- A physical output pack presented with one flat leaf number on each free port.
Its internal sites, cables and local tensors are retained. -/
def flattenPack (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R) :
    Pack D (Fin (k^b) × P) (fun q => bits q.2) R where
  layout := { p.layout with attach := fun q => p.layout.attach ((portEquiv k P b).symm q) }
  table v a x := p.table v a (fun q t =>
    x ⟨portEquiv k P b q.val, by
      change p.layout.attach ((portEquiv k P b).symm (portEquiv k P b q.val)) = v
      rw [Equiv.symm_apply_apply]; exact q.property⟩ (Fin.cast (width_portEquiv bits k b q.val) t))

/-- Relabelling free ports commutes with the contraction of the actual output network. -/
theorem tensor_flattenPack [CommSemiring R] (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R)
    (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b p).tensor x = p.tensor (nestedPorts bits k b x) := rfl

private theorem flat_product [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (parallelLeaves leaf b (leavesEquiv k A b flat)).tensor (nestedPorts bits k b x) =
      ∏ i, (leaf (flat i)).tensor (fun p => x (i,p)) := by
  induction b with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => (leaf (flat i)).tensor (fun p => x (i,p)))).symm
  | succ b ih =>
    let N := fun i : Fin k => parallelLeaves leaf b (leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))))
    have hprod := Network.parallel_value (fun i => (N i).layout) (fun i => (N i).table) (nestedPorts bits k (b+1) x)
    refine hprod.trans ?_
    let f (z : Fin (k^(b+1))) := (leaf (flat z)).tensor (fun p => x (z,p))
    have he := (copyIndex k b).prod_comp f
    rw [Fintype.prod_prod_type] at he
    apply Eq.trans _ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => flat (copyIndex k b (i,j)))
      (fun q => x (copyIndex k b (i,q.1),q.2))

/-- For every flat array of arbitrary input packs, nested parallel grouping has the same
tensor as their ordinary flat parallel union, with the exact free-port relabelling. -/
theorem tensor_parallelLeaves [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b (parallelLeaves leaf b (leavesEquiv k A b flat))).tensor x =
      (parallelPacks (fun i => leaf (flat i))).tensor x :=
  (flat_product leaf b flat x).trans (Network.parallel_value (fun i => (leaf (flat i)).layout)
    (fun i => (leaf (flat i)).table) x).symm

/-- The full dependent histogram sum for one inner epoch, exposed on the flat external ports
required by the next placement or sewing operation. -/
theorem System.tensor_flatHistories [CommSemiring R] {b : ℕ} {A : ℕ → Type*} (S : System k b A)
    (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R) (exact : S.Exact pack)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    (parallelPacks (fun i => pack 0 (flat i))).tensor x =
      ∑ q, (flattenPack n (pack n ((S.layer n).state ((S.histories n hn (leavesEquiv k (A 0) n flat)).term q)))).tensor x :=
  (tensor_parallelLeaves (pack 0) n flat x).symm.trans
    (S.tensor_histories pack exact n hn (leavesEquiv k (A 0) n flat) (nestedPorts bits k n x))

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowTree
section
/-! # Fixed numeric names of original ports in a physical row history

A combining node preserves a child's original port row with a fixed offset.
The history may change the physical state and the identities of all newly
allocated rows. The original port row is nevertheless a sum of the offsets
of its public child digits and its bottom row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Shortening Adaptive

variable {k b D : ℕ} {A : ℕ → Type*} {P : Type} {bits : P → ℕ}
    (S : System k b A)
    (layout : ∀ n, A n → Network D (Port k P n) (width bits k n))
    (cap : ℕ → ℕ) (offset : ℕ → Fin k → ℕ)

/-- The actual sparse rows produced by one attained histogram. Original
child ports keep their rows inside the child's public rectangle. -/
structure Step where
  /-- Build the successor embedding from the incoming physical site rows. -/
  emit : ∀ n (hn : n < b) (c : Fin k → A n)
    (_ : ∀ j, (layout n (c j)).Site ↪ Fin (cap n)) (q : (S.choose n hn c).Index),
    (layout (n+1) ((S.choose n hn c).term q)).Site ↪ Fin (cap (n+1))
  /-- Read the numeric row of the physical successor at an original child port. -/
  atPort : ∀ n hn c ids q (j : Fin k) (p : Port k P n),
    (emit n hn c ids q ((layout (n+1) ((S.choose n hn c).term q)).attach (j,p))).val =
      offset n j + (ids j ((layout n (c j)).attach p)).val

/-- The actual physical state at a selected history index. -/
noncomputable def state (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (q : (S.histories n hn a).Index) := (S.layer n).state ((S.histories n hn a).term q)

variable {S layout cap offset}
variable (step : Step S layout cap offset)

/-- Real sparse site rows after a history, starting from the given physical bottom rows. -/
noncomputable def historyRows :
    (n : ℕ) → (hn : n ≤ b) → (flat : Fin (k^n) → A 0) →
    (∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0)) →
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) →
    (layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).Site ↪ Fin (cap n)
  | 0, _, _, bottom, _ => bottom 0
  | n+1, hn, flat, bottom, q => by
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun i => flat (copyIndex k n (j,i))
    let c := fun j : Fin k => state S n hl.le (leavesEquiv k (A 0) n (child j)) (q.1 j)
    exact step.emit n hl c (fun j => historyRows n hl.le (child j)
      (fun i => bottom (copyIndex k n (j,i))) (q.1 j)) q.2

/-- Public offsets of the digits of a leaf number. Only the padded level
capacities and the row-major leaf ordinal enter this function. -/
def flatOffset (offset : ℕ → Fin k → ℕ) : (n : ℕ) → Fin (k^n) → ℕ
  | 0, _ => 0
  | n+1, u =>
    let d := (copyIndex k n).symm u
    offset n d.1 + flatOffset offset n d.2

/-- A leaf address is computed by placing its child rectangle at the public
offset and then applying the same lookup to the remaining digits. -/
theorem flatOffset_succ (offset : ℕ → Fin k → ℕ) (n : ℕ) (j : Fin k) (u : Fin (k^n)) :
    flatOffset offset (n+1) (copyIndex k n (j,u)) = offset n j + flatOffset offset n u := by
  simp only [flatOffset,Equiv.symm_apply_apply]

/-- The stable physical row at every original port is exactly its bottom
site number plus the public digit offsets. This holds for all actual profiles. -/
theorem historyRows_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (bottom : ∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0))
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) (p : Port k P n) :
    let key := portEquiv k P n p
    (historyRows step n hn flat bottom q
      ((layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).attach p)).val =
      flatOffset offset n key.1 + (bottom key.1 ((layout 0 (flat key.1)).attach key.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨j,p⟩
    let hl := Nat.lt_of_succ_le hn
    let child := fun u : Fin k => fun i => flat (copyIndex k n (u,i))
    let c := fun u : Fin k => state S n hl.le (leavesEquiv k (A 0) n (child u)) (q.1 u)
    let ids := fun u : Fin k => historyRows step n hl.le (child u)
      (fun i => bottom (copyIndex k n (u,i))) (q.1 u)
    have hs := step.atPort n hl c ids q.2 j p
    have hc := ih hl.le (child j) (fun i => bottom (copyIndex k n (j,i))) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

/-- Reading a flattened port of the terminal pack uses the fixed arithmetic
lookup of its flat leaf number, followed by the original bottom site row. -/
theorem flat_attach (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (bottom : ∀ i, (layout 0 (flat i)).Site ↪ Fin (cap 0))
    (q : (S.histories n hn (leavesEquiv k (A 0) n flat)).Index) (u : Fin (k^n)) (p : P) :
    (historyRows step n hn flat bottom q
      ((layout n (state S n hn (leavesEquiv k (A 0) n flat) q)).attach ((portEquiv k P n).symm (u,p)))).val =
      flatOffset offset n u + (bottom u ((layout 0 (flat u)).attach p)).val := by
  let name (key : Fin (k^n) × P) :=
    flatOffset offset n key.1 + (bottom key.1 ((layout 0 (flat key.1)).attach key.2)).val
  exact (historyRows_attach step n hn flat bottom q ((portEquiv k P n).symm (u,p))).trans
    (congrArg name ((portEquiv k P n).apply_symm_apply (u,p)))

variable (S) (read : ∀ n, A n → Port k P n → ℕ) (offset)
    (next : ∀ n (hn : n < b) c (q : (S.choose n hn c).Index) j p,
      read (n+1) ((S.choose n hn c).term q) (j,p) = offset n j + read n (c j) p)

include next in
/-- A row read directly from each complete state follows the fixed child
offsets down its attained history. The original leaves may have different
physical layouts and assigned row numbers. -/
theorem assignedRows (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (p : Port k P n) :
    let z := portEquiv k P n p
    read n (state S n hn (leavesEquiv k _ n flat) q) p =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    obtain ⟨j,p⟩ := p
    let hl := Nat.lt_of_succ_le hn
    let child := fun j : Fin k => fun u => flat (copyIndex k n (j,u))
    let c := fun j => state S n hl.le (leavesEquiv k _ n (child j)) (q.1 j)
    have hs := next n hl c q.2 j p
    have hc := ih hl.le (child j) (q.1 j) p
    dsimp only at hc ⊢
    rw [portEquiv_succ,flatOffset_succ]
    exact hs.trans ((congrArg (offset n j + ·) hc).trans (Nat.add_assoc ..).symm)

include next in
/-- The final row in the physical history on the specified flat leaves,
read using the public copy number and original port. -/
theorem assignedRows_flat (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (q : (S.histories n hn (leavesEquiv k _ n flat)).Index) (z : Fin (k^n) × P) :
    read n (state S n hn (leavesEquiv k _ n flat) q) ((portEquiv k P n).symm z) =
      flatOffset offset n z.1 + read 0 (flat z.1) z.2 :=
  (assignedRows S offset read next n hn flat q ((portEquiv k P n).symm z)).trans
    (congrArg (fun y : Fin (k^n) × P => flatOffset offset n y.1 + read 0 (flat y.1) y.2)
      ((portEquiv k P n).apply_symm_apply z))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryBits
section
/-! # Bitwise correspondence for compact private and live demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Every private bit is delivered once in one of the two possible tail pieces. The
source address is the original address in the concatenated reserved tails and the
destination is the proper offset at its assigned bundle/site. -/
theorem Layout.private_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (j : ℕ)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃! k : Fin 2, ∃ delta : ℕ,
      let row := d.privateRow placed j k
      delta < row.width ∧ row.cell = (placed j).1 ∧
        row.slot + delta = (placed j).2 + bit ∧
        (row.team * d.processors + row.processor)*(d.literal/2) +
          (row.offset + delta - (d.literal-d.literal/2)) = j*d.description + bit := by
  let start := j*d.description
  let tail := d.literal/2
  let sl (k : Fin 2) := slice start d.description tail k
  obtain ⟨k,hk,huniq⟩ := short_slice_cover (start := start) ht short bit
  have lower (x : Fin 2) : start ≤ (sl x).1 ∧ (start/tail+x)*tail ≤ (sl x).1 := by
    simp [sl,slice]
  refine ⟨k,⟨start+bit-(sl k).1,?_,rfl,?_,?_⟩,?_⟩
  · change start+bit-(sl k).1 < (sl k).2
    change (sl k).1 ≤ start+bit ∧ start+bit < (sl k).1 + (sl k).2 at hk
    omega
  · change (placed j).2 + ((sl k).1-start) + (start+bit-(sl k).1) = _
    have := (lower k).1
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · let a := start/tail+k.val
    change (a/d.processors*d.processors+a%d.processors)*tail +
      (d.literal-tail+((sl k).1-a*tail)+(start+bit-(sl k).1)-(d.literal-tail)) = start+bit
    rw [Nat.div_add_mod' a d.processors]
    have hlow : a*tail ≤ (sl k).1 := (lower k).2
    change (sl k).1 ≤ start+bit ∧ _ at hk
    omega
  · rintro k' ⟨delta, hd, _, he, _⟩
    apply huniq
    change delta < (sl k').2 at hd
    change (placed j).2 + ((sl k').1-start) + delta = (placed j).2 + bit at he
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1 + (sl k').2
    have := (lower k').1
    omega

/-- Every bit of a literal or extra field is delivered in precisely one site-block
piece. Both offsets are measured in their actual ranges, and the block's placement
selects the receiving cell. -/
theorem Layout.live_bit (d : Layout) (placed : ℕ → ℕ × ℕ) (t p f : ℕ)
    (hb : 0 < d.block) (bit : Fin d.literal) :
    let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
    let pos := start + bit
    let dest := placed (t*d.sites+pos/d.block)
    ∃! k : Fin (d.literal/d.block+2), ∃ delta : ℕ,
      let row := d.liveRow placed t p f k
      delta < row.width ∧ row.offset + delta = bit ∧ row.cell = dest.1 ∧
        row.slot + delta = dest.2 + pos%d.block := by
  dsimp only
  let start := p*d.stride + f*(d.literal+(d.teams-1)*d.link)
  let sl (k : ℕ) := slice start d.literal d.block k
  let pos := start + bit
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb bit
  have h : (sl k).1 ≤ pos ∧ pos < (sl k).1+(sl k).2 := hk
  have hi := (mem_slice_iff ..).mp hk
  have hp : pos / d.block = start/d.block+k.val := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using hi.2.2.2))
    · exact (Nat.le_div_iff_mul_le hb).mpr hi.2.2.1
  have hlo : start ≤ (sl k).1 ∧ (start/d.block+k.val)*d.block ≤ (sl k).1 := by simp [sl,slice]
  refine ⟨k, ⟨pos-(sl k).1,?_,?_,?_,?_⟩,?_⟩
  · change pos-(sl k).1 < (sl k).2
    omega
  · change (sl k).1-start + (pos-(sl k).1) = bit.val
    dsimp [pos] at *
    omega
  · change (placed (t*d.sites + (start/d.block+k.val))).1 = (placed (t*d.sites+pos/d.block)).1
    rw [hp]
  · change (placed (t*d.sites+(start/d.block+k.val))).2 + ((sl k).1-(start/d.block+k.val)*d.block) +
      (pos-(sl k).1) = (placed (t*d.sites+pos/d.block)).2 + pos%d.block
    have hm := Nat.div_add_mod' pos d.block
    rw [hp] at hm ⊢
    omega
  · rintro k' ⟨delta,hd,he,_,_⟩
    apply hu
    change delta < (sl k').2 at hd
    change (sl k').1-start + delta = bit.val at he
    have hlow : start ≤ (sl k').1 := by simp [sl,slice]
    change (sl k').1 ≤ start+bit ∧ start+bit < (sl k').1+(sl k').2
    omega

/-- With the consecutive initial-site slot allocation, all three passes together inspect
at most eight candidates per team and initial site, independently of the bit widths. -/
theorem Layout.candidates_le (d : Layout) (hb : 0 < d.block) (fields : d.fields ≤ 2)
    (room : d.processors*d.literal ≤ d.sites*d.block) (sites : d.processors ≤ d.sites)
    (entries : d.entries ≤ d.teams*d.sites) : d.candidates ≤ 8*(d.teams*d.sites) := by
  have hmul : (d.processors*(d.literal/d.block))*d.block ≤ d.sites*d.block := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans room
  have hpieces : d.processors*(d.literal/d.block+2) ≤ 3*d.sites := by
    have h := Nat.le_of_mul_le_mul_right hmul hb
    rw [Nat.mul_add]
    omega
  calc
    d.candidates = 2*d.entries + (d.teams*d.fields)*(d.processors*(d.literal/d.block+2)) := by
      unfold candidates; ring
    _ ≤ 2*(d.teams*d.sites) + (d.teams*2)*(3*d.sites) := Nat.add_le_add
      (Nat.mul_le_mul_left _ entries) (Nat.mul_le_mul (Nat.mul_le_mul_left _ fields) hpieces)
    _ = _ := by ring

/-- Reading a private source through the concatenated processor tails returns the
original bit in the bundle/site description, with the same row-major offset as the router. -/
theorem Layout.private_storage (d : Layout) (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description) :
    let width : Fin d.entries → ℕ := fun _ => d.description
    let cap : ∑ x, width x ≤ d.teams*d.processors*(d.literal/2) := by simpa [width] using fits
    let a := tailAddress width cap ⟨j,b⟩
    (finProdFinEquiv a).val = j.val*d.description+b.val ∧ storeTails width strings a = strings j b := by
  dsimp only
  refine ⟨?_,read_stored_bit ..⟩
  rw [tailAddress_linear]
  simp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryKeys
section
/-! # Row-major candidate indices in the populated delivery table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Arithmetic index of one private bundle/site and one of its two tail pieces. -/
def privateIndex (j k : ℕ) := 2*j+k

/-- Arithmetic index of a live delivery piece in team, processor, field and site order. -/
def Layout.liveIndex (d : Layout) (t p f k : ℕ) :=
  2*d.entries + (d.literal/d.block+2)*(d.fields*(d.processors*t+p)+f)+k

private theorem pair_index_lt {n m i j : ℕ} (hi : i < n) (hj : j < m) : m*i+j < n*m := by
  have h := Nat.mul_le_mul_left m (show i+1 ≤ n from hi)
  rw [Nat.mul_succ] at h
  rw [Nat.mul_comm n m]
  omega

/-- Every private pair of indices decodes to its actual candidate, in its prefix of
the table. -/
theorem Layout.row_privateIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries) (k : Fin 2) :
    privateIndex j k < d.candidates ∧ d.row pp lp (privateIndex j k) = d.privateRow pp j k := by
  have h := pair_index_lt j.isLt k.isLt
  rw [Nat.mul_comm d.entries 2] at h
  refine ⟨h.trans_le (Nat.le_add_right ..),?_⟩
  simp only [Layout.row,privateIndex,h,ite_true,Nat.mul_add_div (by decide : 0 < 2),
    Nat.div_eq_of_lt k.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt]

/-- Every legal team, processor, field and intersected-site step decodes to that same
live-field candidate in the public directory. -/
theorem Layout.row_liveIndex (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (k : Fin (d.literal/d.block+2)) :
    d.liveIndex t p f k < d.candidates ∧ d.row pp lp (d.liveIndex t p f k) = d.liveRow lp t p f k := by
  have h₁ := pair_index_lt t.isLt p.isLt
  have h₂ := pair_index_lt h₁ f.isLt
  have h₃ := pair_index_lt h₂ k.isLt
  refine ⟨?_,?_⟩
  · unfold liveIndex candidates
    omega
  · have hn : ¬ d.liveIndex t p f k < 2*d.entries := by unfold liveIndex; omega
    rw [Layout.row,ite_eq_right hn]
    simp only [liveIndex,Nat.add_assoc,Nat.add_sub_cancel_left,
      Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt),Nat.mul_add_div (Nat.zero_lt_of_lt f.isLt),
      Nat.mul_add_div (Nat.zero_lt_of_lt p.isLt),Nat.div_eq_of_lt k.isLt,Nat.div_eq_of_lt f.isLt,
      Nat.div_eq_of_lt p.isLt,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt k.isLt,
      Nat.mod_eq_of_lt f.isLt,Nat.mod_eq_of_lt p.isLt]

/-- The compact table contains precisely the nonempty rows at publicly enumerated
candidate positions. -/
theorem Layout.mem_directory_iff (d : Layout) (pp lp : ℕ → ℕ × ℕ) (r : Row) :
    r ∈ d.directory pp lp ↔ ∃ i < d.candidates, d.row pp lp i = r ∧ 0 < r.width := by
  simp only [directory,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  aesop

/-- Every private bit in the concatenation has a populated record carrying it from its
actual reserved processor tail to its receiving slot. -/
theorem Layout.private_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (j : Fin d.entries)
    (ht : 0 < d.literal/2) (hs : d.description ≤ d.literal/2) (bit : Fin d.description) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width,
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+bit ∧
      (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) =
        j.val*d.description+bit := by
  obtain ⟨k,⟨e,he,hc,hd,hsrc⟩,_⟩ := d.private_bit pp j ht hs bit
  obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,hc,hd,hsrc⟩

/-- Every processor pin, including the extra substituted pin field, reaches its original
site-block slot through an actually populated interval. -/
theorem Layout.live_delivered (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams) (p : Fin d.processors)
    (f : Fin d.fields) (hb : 0 < d.block) (bit : Fin d.literal) :
    let pos := p.val*d.stride+f.val*(d.literal+(d.teams-1)*d.link)+bit
    let dest := lp (t.val*d.sites+pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.processor = p.val ∧
      r.field = f.val ∧ r.offset+e = bit.val ∧ r.cell = dest.1 ∧ r.slot+e = dest.2+pos%d.block := by
  obtain ⟨k,⟨e,he,ho,hc,hd⟩,_⟩ := d.live_bit lp t p f hb bit
  obtain ⟨hindex,hrow⟩ := d.row_liveIndex pp lp t p f k
  exact ⟨_,(d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩,e,he,rfl,rfl,rfl,ho,hc,hd⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryInverse
section
/-! # Inverting the source-bit address of a populated delivery interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

private theorem quotient {x i block : ℕ} (hb : 0 < block) (lo : i*block ≤ x)
    (hi : x < i*block+block) : x/block = i :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr
    (by simpa only [Nat.succ_mul] using hi))) ((Nat.le_div_iff_mul_le hb).mpr lo)

private theorem inside {start len block k e : ℕ} (h : e < (slice start len block k).2) :
    let x := (slice start len block k).1+e
    start ≤ x ∧ x < start+len ∧ (start/block+k)*block ≤ x ∧ x < (start/block+k)*block+block :=
  (mem_slice_iff ..).mp ⟨Nat.le_add_right ..,Nat.add_lt_add_left h _⟩

/-- Reconstruct the originating candidate and its local bit offset from a physical
processor and a bit of its private literal tail. -/
def Layout.recoverPrivate (d : Layout) (team proc off : ℕ) : ℕ × ℕ :=
  let tail := d.literal/2
  let procNum := team*d.processors+proc
  let x := procNum*tail+off
  let j := x/d.description
  let k := procNum-(j*d.description/tail)
  (privateIndex j k,x-(slice (j*d.description) d.description tail k).1)

/-- Reconstruct the originating candidate and offset from a processor's literal or
additional pinned field. -/
def Layout.recoverLive (d : Layout) (team proc field off : ℕ) : ℕ × ℕ :=
  let start := proc*d.stride+field*(d.literal+(d.teams-1)*d.link)
  let pos := start+off
  let k := pos/d.block-start/d.block
  (d.liveIndex team proc field k,pos-(slice start d.literal d.block k).1)

/-- A private source bit is inside the reserved tail, and determines its row and
intra-row offset uniquely, even at a boundary between processors. -/
theorem Layout.recover_privateRow (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ) :
    let row := d.privateRow pp j k
    let off := row.offset+e-(d.literal-d.literal/2)
    e < row.width → off < d.literal/2 ∧
      d.recoverPrivate row.team row.processor off = (privateIndex j k,e) := by
  let start := j*d.description
  let tail := d.literal/2
  let num := start/tail+k
  let sl := slice start d.description tail k
  let off := sl.1-num*tail+e
  let pos := sl.1+e
  have hlow : num*tail ≤ sl.1 := le_max_right ..
  have ho : d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) = off := by dsimp [off]; omega
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨hstart,hend,_,hblock⟩ := inside hd
  change start ≤ pos at hstart
  change pos < start+d.description at hend
  change pos < num*tail+tail at hblock
  have hx : num*tail+off = pos := by dsimp only [off,pos]; omega
  have hdiv : pos/d.description = j := quotient (by omega) hstart hend
  change d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail) < tail ∧
    d.recoverPrivate (num/d.processors) (num%d.processors)
      (d.literal-tail+(sl.1-num*tail)+e-(d.literal-tail)) = _
  rw [ho]
  refine ⟨by omega,?_⟩
  simp only [recoverPrivate,Nat.div_add_mod',show num*(d.literal/2)+off = pos from hx,hdiv]
  have hsub : num-j*d.description/(d.literal/2) = k := by dsimp only [num,start,tail]; omega
  rw [hsub]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

/-- A live delivery address lies within the processor field and determines its original
public row and local offset. -/
theorem Layout.recover_liveRow (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (hb : 0 < d.block) :
    let row := d.liveRow lp t p f k
    e < row.width → row.offset+e < d.literal ∧
      d.recoverLive row.team row.processor row.field (row.offset+e) = (d.liveIndex t p f k,e) := by
  let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let sl := slice start d.literal d.block k
  let pos := sl.1+e
  dsimp only
  intro hd
  change e < sl.2 at hd
  obtain ⟨_,hend,hlo,hhi⟩ := inside hd
  change pos < start+d.literal at hend
  have hleft : start ≤ sl.1 := le_max_left ..
  have hx : start+(sl.1-start+e) = pos := by dsimp only [pos]; omega
  have hdiv : pos/d.block = start/d.block+k := quotient hb hlo hhi
  change sl.1-start+e < d.literal ∧ d.recoverLive t p f (sl.1-start+e) = _
  refine ⟨by omega,?_⟩
  change (d.liveIndex t p f ((start+_)/d.block-start/d.block),
    (start+_)-(slice start d.literal d.block ((start+_)/d.block-start/d.block)).1) = _
  rw [hx,hdiv,Nat.add_sub_cancel_left]
  change (_,pos-sl.1) = _
  congr 1
  dsimp only [pos]
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryBudget
section
/-! # Source traffic of the executable Section 7.3 delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Bits of the compact directory classified by their original candidate and source team.
Empty intersections have empty fibers, exactly as in the compacting writer. -/
abbrev SourceBits (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ) :=
  (i : Fin d.candidates) × Fin (if (d.row pp lp i).team = team then (d.row pp lp i).width else 0)

/-- Each private-tail bit may be sourced once in addition to its occurrence among the
ordinary literal pins. Additional-field bits occupy their own addresses. -/
abbrev SourceSlots (d : Layout) :=
  (Fin d.processors × Fin (d.literal/2)) ⊕ (Fin d.processors × Fin d.fields × Fin d.literal)

private def decode (d : Layout) (team : ℕ) : SourceSlots d → ℕ × ℕ
  | .inl (p,a) => d.recoverPrivate team p a
  | .inr (p,f,a) => d.recoverLive team p f a

private theorem liveReencode (d : Layout) (i : ℕ) (hi : 2*d.entries ≤ i) :
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    d.liveIndex (a/d.processors) (a%d.processors) (u%d.fields) (j%k) = i := by
  simp only [Layout.liveIndex,Nat.div_add_mod]
  rw [Nat.add_assoc,Nat.div_add_mod,Nat.add_sub_of_le hi]

private theorem reconstruct (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (b : SourceBits d pp lp team) : ∃ a : SourceSlots d, decode d team a = (b.1.val,b.2.val) := by
  obtain ⟨i,e⟩ := b
  let row := d.row pp lp i
  have he := e.isLt
  change e.val < (if row.team = team then row.width else 0) at he
  by_cases hteam : row.team = team
  · have hwidth : e.val < row.width := he.trans_eq (ite_eq_left hteam)
    by_cases priv : i.val < 2*d.entries
    · let j := i.val/2
      let k := i.val%2
      have er : row = d.privateRow pp j k := by simp only [row,Layout.row,priv,ite_true,j,k]
      have hr : row.processor < d.processors := by
        rw [er]
        exact Nat.mod_lt _ hp
      have hh := d.recover_privateRow pp j k e.val (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      let a : SourceSlots d := .inl (⟨row.processor,hr⟩,⟨row.offset+e-(d.literal-d.literal/2),ht⟩)
      refine ⟨a,?_⟩
      change d.recoverPrivate team row.processor _ = _
      exact ((congrArg (fun t => d.recoverPrivate t row.processor (row.offset+e-(d.literal-d.literal/2))) hteam.symm).trans hback).trans (Prod.ext (Nat.div_add_mod i.val 2) rfl)
    · let j := i.val-2*d.entries
      let k := d.literal/d.block+2
      let u := j/k
      let a := u/d.fields
      let t := a/d.processors
      let p := a%d.processors
      let f := u%d.fields
      let step := j%k
      have er : row = d.liveRow lp t p f step := by simp only [row,Layout.row,priv,ite_false,t,p,f,step,a,u,j,k]
      have hh := d.recover_liveRow lp t p f step e.val hb (er ▸ hwidth)
      rw [← er] at hh
      obtain ⟨ht,hback⟩ := hh
      have hr : row.processor < d.processors := er ▸ Nat.mod_lt _ hp
      have hfield : row.field < d.fields := er ▸ Nat.mod_lt _ hf
      let s : SourceSlots d := .inr (⟨row.processor,hr⟩,⟨row.field,hfield⟩,⟨row.offset+e,ht⟩)
      refine ⟨s,?_⟩
      change d.recoverLive team row.processor row.field (row.offset+e) = _
      exact ((congrArg (fun t => d.recoverLive t row.processor row.field (row.offset+e)) hteam.symm).trans hback).trans (Prod.ext (liveReencode d i.val (by omega)) rfl)
  · exact (Nat.not_lt_zero _ (he.trans_eq (ite_eq_right hteam))).elim

/-- Source bits carried by the actual compact directory inject into the distinct
processor-tail and literal/extra field positions within their source team. -/
theorem Layout.outgoing_bound (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    (∑ i : Fin d.candidates, if (d.row pp lp i).team = team then (d.row pp lp i).width else 0) ≤
      d.processors*(d.literal/2) + d.processors*(d.fields*d.literal) := by
  classical
  let addr (b : SourceBits d pp lp team) := Classical.choose (reconstruct d pp lp team hp hf hb b)
  have inv (b : SourceBits d pp lp team) : decode d team (addr b) = (b.1.val,b.2.val) :=
    Classical.choose_spec (reconstruct d pp lp team hp hf hb b)
  have hinj : Function.Injective addr := by
    rintro ⟨i,e⟩ ⟨j,f⟩ eq
    have h := (inv ⟨i,e⟩).symm.trans ((congrArg (decode d team) eq).trans (inv ⟨j,f⟩))
    have hij : i = j := Fin.ext (congrArg Prod.fst h)
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext (congrArg Prod.snd h))
  simpa only [SourceBits,SourceSlots,Fintype.card_sigma,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_prod] using Fintype.card_le_of_injective addr hinj

/-- The same outgoing bound holds when summed directly over the populated rows read
by the router. This gives at most twice the team's literal width for one source field
and at most three times that width when the additional pinned field is present. -/
theorem Layout.populated_outgoing (d : Layout) (pp lp : ℕ → ℕ × ℕ) (team : ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block) :
    ((d.directory pp lp).map fun r => if r.team = team then r.width else 0).sum ≤
      (d.fields+1)*(d.processors*d.literal) := by
  let cost (r : Row) := if r.team = team then r.width else 0
  have del (xs : List Row) :
      ((xs.filter fun r => 0 < r.width).map cost).sum = (xs.map cost).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : 0 < x.width
      · simp [h,ih]
      · have h0 : x.width = 0 := by omega
        simp [ih,cost,h0]
  have eq : ((d.directory pp lp).map cost).sum =
      ∑ i : Fin d.candidates, cost (d.row pp lp i) := by
    rw [directory,del,List.map_map,Finset.sum_fin_eq_sum_range]
    rw [← List.sum_toFinset (cost ∘ d.row pp lp) List.nodup_range, List.toFinset_range]
    exact Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_range.mp hi])
  change ((d.directory pp lp).map cost).sum ≤ _
  rw [eq]
  calc
    _ ≤ _ := d.outgoing_bound pp lp team hp hf hb
    _ ≤ d.processors*d.literal+d.processors*(d.fields*d.literal) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self ..)) _
    _ = _ := by ring

end Packing.Directory

end BorderVNP
end Computability
end OAI
end
