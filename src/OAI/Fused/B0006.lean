-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.MinMax
import Mathlib.Data.List.OfFn

-- SOURCE OAI.Computability.VPVNP.RAMSortRouting
section
/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  Nat.xor_xor_cancel_right x (2 ^ j)

theorem partner_ne (j x : ℕ) : partner j x ≠ x := by
  intro heq
  have h := congrArg (fun y ↦ x ^^^ y) heq
  simp [partner] at h

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

/-- Stride exponents in phase `a` are `a-1, …, 0`. The ones requiring a whole-block
exchange are exactly those at least `h`. -/
def crossStrides (h a : ℕ) : Finset ℕ := (Finset.range a).filter (h ≤ ·)

@[simp] theorem mem_crossStrides {h a j : ℕ} : j ∈ crossStrides h a ↔ h ≤ j ∧ j < a := by
  simp [crossStrides, and_comm]

@[simp] theorem card_crossStrides (h a : ℕ) : (crossStrides h a).card = a - h := by
  have hIco : crossStrides h a = Finset.Ico h a := Finset.ext fun _ ↦ by simp
  rw [hIco, Nat.card_Ico]

/-- Summing over the phases of a `2^(h+d)` array gives the factor in equation (10.1).
Phase zero is included in the index set and has no comparator layers. -/
theorem total_crossStrides (h d : ℕ) :
    ∑ a ∈ Finset.range (h + d + 1), (crossStrides h a).card = (d + 1).choose 2 := by
  rw [Nat.add_assoc, Finset.sum_range_add]
  have hlocal : ∑ a ∈ Finset.range h, (crossStrides h a).card = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [Nat.sub_eq_zero_of_le (Finset.mem_range.mp ha).le]
  rw [hlocal]
  simp [Finset.sum_range_id, Nat.choose_two_right]

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMLayout
section
/-!
# The communication fields of the RAM transcript

Lemma 10.1 of *VP and VNP differ over every field* uses two successor fields and
two fields for each cross-site sorting layer. We number the layers in phase order,
with decreasing stride within each phase. A field bit has a contiguous local
offset and either a unique matching bit at another site or a prescribed zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

/-- Number of cross-site layers for `2^d` sites. -/
def layerCount (d : ℕ) : ℕ := (d + 1).choose 2

private theorem layerCount_succ (d : ℕ) : layerCount (d + 1) = layerCount d + (d + 1) := by
  rw [layerCount, Nat.choose_succ_succ (d + 1) 1, Nat.choose_one_right, Nat.add_comm]
  rfl

/-- In phase `h + phase + 1` of an array with `2^h` positions per site,
the cross-site strides decrease from `2^(h+phase)` to `2^h`. -/
@[ext] structure Layer (d : ℕ) where
  /-- Zero-based phase of the cross-site sorting network, below the number of site-index bits. -/
  phase : ℕ
  /-- Zero-based step in a sorting phase, ranging from zero through the phase number in
  decreasing stride order. -/
  step : ℕ
  phase_lt : phase < d
  step_le : step ≤ phase
  deriving DecidableEq

variable {d : ℕ}

/-- Site-index bit flipped to find the partner at this layer, equal to the phase number minus
its step. -/
def Layer.siteBit (s : Layer d) : ℕ := s.phase - s.step

theorem Layer.siteBit_lt (s : Layer d) : s.siteBit < d :=
  lt_of_le_of_lt (Nat.sub_le _ _) s.phase_lt

/-- Translate a cross-site layer to its ordinal among all exchanges. -/
def Layer.ordinal (s : Layer d) : Fin (layerCount d) :=
  ⟨layerCount s.phase + s.step, by
    have h := Nat.choose_le_choose 2 (Nat.succ_le_succ s.phase_lt)
    change layerCount (s.phase + 1) ≤ layerCount d at h
    rw [layerCount_succ] at h
    have := s.step_le
    omega⟩

/-- Decode a layer ordinal by comparing against one triangular prefix per phase. -/
def layerAt : (d : ℕ) → Fin (layerCount d) → Layer d
  | 0, i => Fin.elim0 i
  | d + 1, i =>
    if h : i.val < layerCount d then
      let s := layerAt d ⟨i.val, h⟩
      ⟨s.phase, s.step, Nat.lt_succ_of_lt s.phase_lt, s.step_le⟩
    else
      ⟨d, i.val - layerCount d, Nat.lt_succ_self _, by
        have hbound := i.isLt
        have := layerCount_succ d
        omega⟩

private theorem ordinal_layerAt (i : Fin (layerCount d)) : (layerAt d i).ordinal = i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    apply Fin.ext
    simp only [Layer.ordinal, layerAt]
    split
    · exact congrArg Fin.val (ih _)
    · change layerCount d + (i.val - layerCount d) = i.val
      omega

private theorem Layer.ordinal_injective : Function.Injective (Layer.ordinal (d := d)) := by
  intro a b hab
  have hn := congrArg Fin.val hab
  change layerCount a.phase + a.step = layerCount b.phase + b.step at hn
  have upper (s : Layer d) : layerCount s.phase + s.step < layerCount (s.phase + 1) := by
    rw [layerCount_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le s.step_le) _
  have mono : Monotone layerCount := fun _ _ h ↦ Nat.choose_le_choose 2 (Nat.succ_le_succ h)
  have hp : a.phase = b.phase := by
    rcases lt_trichotomy a.phase b.phase with h | h | h
    · have : layerCount (a.phase + 1) ≤ layerCount b.phase := mono h
      have := upper a
      omega
    · exact h
    · have : layerCount (b.phase + 1) ≤ layerCount a.phase := mono h
      have := upper b
      omega
  exact Layer.ext hp (by rw [hp] at hn; omega)

/-- Bijection between physical sorting layers and their consecutive field numbers. -/
def layerEquiv (d : ℕ) : Layer d ≃ Fin (layerCount d) where
  toFun := Layer.ordinal
  invFun := layerAt d
  left_inv s := Layer.ordinal_injective (ordinal_layerAt s.ordinal)
  right_inv := ordinal_layerAt

/-- One block in a sorting direction contains five words per padded record. -/
def blockBits (H w : ℕ) : ℕ := 4 * H * 5 * w

/-- Successor fields carry status, cost, state, and one final five-word record.
The direction is zero for send and one for receive. -/
abbrev Slot (d H w : ℕ) :=
  (Fin 2 × Fin (8 * w)) ⊕ (Layer d × (Fin 2 × Fin (blockBits H w)))

/-- Number of incident bits at one site, counting both successor fields and a send and receive
block at every cross-site sorting layer. -/
def width (d H w : ℕ) : ℕ := 2 * (8 * w) + layerCount d * (2 * blockBits H w)

/-- Equation (10.1), with `d = log₂ S`. Both endpoints reserve both successor fields. -/
theorem width_eq (d H w : ℕ) :
    width d H w = 16 * w + 40 * H * w * (d + 1).choose 2 := by
  unfold width blockBits layerCount
  ring

/-- A uniform constant in the asymptotic estimate of (10.1), with `H = 2^e`
and `S = 2^d`. The sort has `log₂ (4HS)` phases. -/
theorem width_le (d e w : ℕ) :
    width d (2 ^ e) w ≤ 56 * (2 ^ e) * w * ((4 * 2 ^ e * 2 ^ d).log2) ^ 2 := by
  have hlog : (4 * 2 ^ e * 2 ^ d).log2 = 2 + e + d := by
    rw [show 4 * 2 ^ e * 2 ^ d = 2 ^ (2 + e + d) by rw [pow_add, pow_add]; rfl]
    exact Nat.log2_two_pow
  have hcount : (d + 1).choose 2 ≤ (2 + e + d) ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  have hpos := Nat.two_pow_pos e
  have hsquare : 1 ≤ (2 + e + d) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [width_eq, hlog]
  calc
    16 * w + 40 * 2 ^ e * w * (d + 1).choose 2 ≤
        (16 * 2 ^ e * w + 40 * 2 ^ e * w) * (2 + e + d) ^ 2 := by
      rw [Nat.add_mul]
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ hpos)).trans
          (Nat.le_mul_of_pos_right _ hsquare)
      · exact Nat.mul_le_mul_left _ hcount
    _ = _ := by ring

/-- A contiguous, invertible bit address: the two successor fields precede the
send/receive field pair for each sorting layer in chronological order. -/
def offset (d H w : ℕ) : Slot d H w ≃ Fin (width d H w) :=
  (finProdFinEquiv.sumCongr
    (((layerEquiv d).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

variable {H w : ℕ}

theorem offset_successor (dir : Fin 2) (j : Fin (8 * w)) :
    (offset d H w (.inl (dir, j))).val = 8 * w * dir.val + j.val := by
  change j.val + 8 * w * dir.val = _
  omega

theorem offset_sort (s : Layer d) (dir : Fin 2) (j : Fin (blockBits H w)) :
    (offset d H w (.inr (s, dir, j))).val =
      16 * w + s.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val := by
  change 2 * (8 * w) + (j.val + blockBits H w * dir.val + 2 * blockBits H w * s.ordinal.val) = _
  ring

/-- The common partner of all records sent by a site at this layer. -/
def Layer.partner (s : Layer d) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨RAMSort.partner s.siteBit v.val, RAMSort.partner_lt v.isLt s.siteBit_lt⟩

@[simp] theorem Layer.partner_partner (s : Layer d) (v : Fin (2 ^ d)) :
    s.partner (s.partner v) = v :=
  Fin.ext (RAMSort.partner_partner _ _)

theorem Layer.partner_ne (s : Layer d) (v : Fin (2 ^ d)) : s.partner v ≠ v :=
  fun h ↦ RAMSort.partner_ne _ _ (congrArg Fin.val h)

theorem Layer.record_partner (s : Layer d) (v : Fin (2 ^ d)) {h : ℕ} (j : Fin (2 ^ h)) :
    RAMSort.partner (h + s.siteBit) (v.val * 2 ^ h + j.val) =
      (s.partner v).val * 2 ^ h + j.val := by
  simpa [Layer.partner] using RAMSort.partner_cross v.val j.isLt (Nat.le_add_right h s.siteBit)

/-- The missing successor send at the last site and receive at the first site
are represented by `none`. All other bits have one peer with opposite direction. -/
def peer (v : Fin (2 ^ d)) : Slot d H w → Option (Fin (2 ^ d) × Slot d H w)
  | .inl (dir, j) =>
    if dir = 0 then
      if h : v.val + 1 < 2 ^ d then some (⟨v.val + 1, h⟩, .inl (1, j)) else none
    else
      if h : 0 < v.val then some (⟨v.val - 1, by omega⟩, .inl (0, j)) else none
  | .inr (s, dir, j) => some (s.partner v, .inr (s, dir.rev, j))

theorem peer_send_end (v : Fin (2 ^ d)) (h : v.val + 1 = 2 ^ d) (j : Fin (8 * w)) :
    peer (H := H) v (.inl (0, j)) = none := by simp [peer, h]

theorem peer_receive_start (v : Fin (2 ^ d)) (h : v.val = 0) (j : Fin (8 * w)) :
    peer (H := H) v (.inl (1, j)) = none := by simp [peer, h]

/-- Direction of an incident bit, in both parts of the layout. -/
def direction : Slot d H w → Fin 2
  | .inl (dir, _) | .inr (_, dir, _) => dir

private theorem peer_pair {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) ∧ direction q = (direction p).rev := by
  rcases p with ⟨dir, j⟩ | ⟨s, dir, j⟩
  · by_cases hd : dir = 0
    · subst dir
      by_cases h : v.val + 1 < 2 ^ d
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨by simp [peer], rfl⟩
      · simp [peer, h] at hp
    · have hdir : dir = 1 := by
        apply Fin.ext
        have := dir.isLt
        have : dir.val ≠ 0 := fun he ↦ hd (Fin.ext he)
        omega
      subst dir
      by_cases h : 0 < v.val
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have he : v.val - 1 + 1 = v.val := by omega
        exact ⟨by simp [peer, he, v.isLt], rfl⟩
      · simp [peer, h] at hp
  · cases hp
    exact ⟨by simp [peer], rfl⟩

/-- Each actual connection pairs two ports and can be traced from either end. -/
theorem peer_reverse {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) := (peer_pair hp).1

theorem peer_direction {v u : Fin (2 ^ d)} {p q : Slot d H w}
    (hp : peer v p = some (u, q)) : direction q = (direction p).rev := (peer_pair hp).2

private theorem rev_eq_zero_iff (i : Fin 2) : i.rev = 0 ↔ i ≠ 0 := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  change 2 - (i.val + 1) = 0 ↔ i.val ≠ 0
  omega

/-- One incident bit position specified by its site and its local communication slot. -/
abbrev Endpoint (d H w : ℕ) := Fin (2 ^ d) × Slot d H w

/-- Shared assignments carry one bit per existing send. There is no independent
assignment to a clamped field or to the receiving copy of a shared bit. -/
def IsSend (x : Endpoint d H w) : Prop :=
  direction x.2 = 0 ∧ (peer x.1 x.2).isSome

instance (x : Endpoint d H w) : Decidable (IsSend x) := by
  unfold IsSend
  infer_instance

/-- A sending endpoint of an existing link, indexing the one Boolean shared with its matching
receiving endpoint. -/
abbrev SharedBit (d H w : ℕ) := {x : Endpoint d H w // IsSend x}

/-- Locate a port's bit in the array of sends. A missing endpoint is zero. -/
def source (x : Endpoint d H w) : Option (Endpoint d H w) :=
  (peer x.1 x.2).map fun y ↦ if direction x.2 = 0 then x else y

theorem source_shared {x s : Endpoint d H w} (hs : source x = some s) : IsSend s := by
  cases h : peer x.1 x.2 with
  | none => simp [source, h] at hs
  | some y =>
    by_cases hx : direction x.2 = 0
    · simp [source, h, hx] at hs
      subst s
      simp [IsSend, hx, h]
    · simp [source, h, hx] at hs
      subst s
      exact ⟨(peer_direction h).trans ((rev_eq_zero_iff _).2 hx), by simp [peer_reverse h]⟩

private theorem source_send (s : SharedBit d H w) : source s.val = some s.val := by
  have hh := s.property.2
  cases h : peer s.val.1 s.val.2 with
  | none => simp [h] at hh
  | some y => simp [source, h, s.property.1]

theorem source_peer {x y : Endpoint d H w} (h : peer x.1 x.2 = some y) :
    source x = source y := by
  have hr := peer_reverse h
  have hd := peer_direction h
  by_cases hx : direction x.2 = 0
  · have hy : direction y.2 ≠ 0 := by simpa [hd, rev_eq_zero_iff] using hx
    simp [source, h, hr, hx, hy]
  · have hy : direction y.2 = 0 := hd.trans ((rev_eq_zero_iff _).2 hx)
    simp [source, h, hr, hx, hy]

/-- Clamps and pairwise equality are exactly the constraints on incident bit values. -/
def Compatible (b : Endpoint d H w → Bool) : Prop :=
  (∀ x, peer x.1 x.2 = none → b x = false) ∧
  (∀ x y, peer x.1 x.2 = some y → b x = b y)

private def sentValue (b : SharedBit d H w → Bool) (s : Endpoint d H w) : Bool :=
  if h : IsSend s then b ⟨s, h⟩ else false

/-- Shared assignments and compatible incident assignments have equal multiplicities,
including the one-site case where both successor fields are clamped. -/
def assignmentEquiv (d H w : ℕ) :
    (SharedBit d H w → Bool) ≃ {b : Endpoint d H w → Bool // Compatible b} where
  toFun b := ⟨fun x ↦ ((source x).map (sentValue b)).getD false, by
    constructor
    · intro x hx
      simp [source, hx]
    · intro x y hxy
      exact congrArg (fun z ↦ (z.map (sentValue b)).getD false) (source_peer hxy)⟩
  invFun b := fun s ↦ b.val s.val
  left_inv b := funext fun s ↦ by simp [source_send, sentValue, s.property]
  right_inv b := by
    apply Subtype.ext
    funext x
    cases h : peer x.1 x.2 with
    | none => simp [source, h, b.property.1 x h]
    | some y =>
      by_cases hx : direction x.2 = 0
      · have hs : source x = some x := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs]
      · have hs : source x = some y := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs, b.property.2 x y h]

end RAMLayout

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSharedFields
section
/-!
# Indexing shared assignments by physical sends

A shared assignment in Lemma 10.1 consists of one successor message for each
of the first `S-1` sites and one sorting send per layer and site. The final
successor send and the initial successor receive are clamped. The following
equivalences retain exactly the bits of those actual messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

instance (d : ℕ) : Fintype (Layer d) :=
  Fintype.ofEquiv (Fin (layerCount d)) (layerEquiv d).symm

instance (d H w : ℕ) : DecidableEq (SharedBit d H w) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

/-- Index of one transmitted bit, either on an internal successor wire or in a specified site’s
outgoing block for a sorting layer. -/
abbrev SendIndex (d H w : ℕ) :=
  (Fin (2 ^ d - 1) × Fin (8 * w)) ⊕ (Layer d × (Fin (2 ^ d) × Fin (blockBits H w)))

variable {d H w : ℕ}

/-- The physical source endpoint of each indexed send. -/
def sendBit : SendIndex d H w → SharedBit d H w
  | .inl (u, j) =>
    let v : Fin (2 ^ d) := ⟨u.val, by have := u.isLt; omega⟩
    ⟨(v, .inl (0, j)), rfl, by
      have hv : v.val + 1 < 2 ^ d := by have := u.isLt; dsimp [v]; omega
      simp [peer, hv]⟩
  | .inr (s, v, j) => ⟨(v, .inr (s, 0, j)), rfl, by simp [peer]⟩

private theorem existing_successor {v : Fin (2 ^ d)} {j : Fin (8 * w)}
    (h : (peer (H := H) v (.inl (0, j))).isSome) : v.val < 2 ^ d - 1 := by
  by_contra hn
  have hh : ¬ v.val + 1 < 2 ^ d := by omega
  simp [peer, hh] at h

/-- Recover the array indices of an actual sender from its endpoint. -/
def indexOfSend (x : SharedBit d H w) : SendIndex d H w :=
  match h : x.val.2 with
  | .inl (dir, j) =>
    .inl (⟨x.val.1.val, existing_successor (H := H) (j := j) (by
      have hd := x.property.1
      have hp := x.property.2
      rw [h] at hd hp
      change dir = 0 at hd
      simpa [hd] using hp)⟩, j)
  | .inr (s, _, j) => .inr (s, x.val.1, j)

/-- Bijection between successor-or-sorting array indices and their physical shared sender
endpoints. -/
def sendIndexEquiv (d H w : ℕ) : SendIndex d H w ≃ SharedBit d H w where
  toFun := sendBit
  invFun := indexOfSend
  left_inv i := by
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨⟨v, ⟨dir, j⟩ | ⟨s, dir, j⟩⟩, hd, _⟩ <;>
      change dir = 0 at hd <;> subst dir <;> rfl

/-- One successor vector for each internal boundary and one block vector for
each sorting exchange. Each array entry is the vector sent by the named site. -/
abbrev SendArrays (d H w : ℕ) :=
  (Fin (2 ^ d - 1) → Fin (8 * w) → Bool) ×
    (Layer d → Fin (2 ^ d) → Fin (blockBits H w) → Bool)

/-- Reindex an assignment on shared bits as the array of successor messages and the
layer-by-site array of sorting blocks. -/
def sendArraysEquiv (d H w : ℕ) : (SharedBit d H w → Bool) ≃ SendArrays d H w where
  toFun b := (fun v j ↦ b (sendBit (.inl (v, j))),
    fun s v j ↦ b (sendBit (.inr (s, v, j))))
  invFun a x :=
    match indexOfSend x with
    | .inl (v, j) => a.1 v j
    | .inr (s, v, j) => a.2 s v j
  left_inv b := by
    funext x
    obtain ⟨i, rfl⟩ := (sendIndexEquiv d H w).surjective x
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv a := by
    apply Prod.ext
    · funext ⟨v, hv⟩ j
      rfl
    · rfl

/-- Reconstruct compatible incident fields from sender-indexed message arrays. -/
def incidentEquiv (d H w : ℕ) :
    SendArrays d H w ≃ {b : Endpoint d H w → Bool // Compatible b} :=
  (sendArraysEquiv d H w).symm.trans (assignmentEquiv d H w)

/-- Linear local bit address for a site's physical sender arrays. -/
def incidentBits (a : SendArrays d H w) (v : Fin (2 ^ d)) : Fin (width d H w) → Bool :=
  fun i ↦ (incidentEquiv d H w a).val (v, (offset d H w).symm i)

@[simp] theorem incidentBits_offset (a : SendArrays d H w) (v : Fin (2 ^ d)) (p : Slot d H w) :
    incidentBits a v (offset d H w p) = (incidentEquiv d H w a).val (v, p) := by
  simp [incidentBits]

theorem incident_send (a : SendArrays d H w) (i : SendIndex d H w) :
    (incidentEquiv d H w a).val (sendBit i).val =
      match i with
      | .inl (v, j) => a.1 v j
      | .inr (s, v, j) => a.2 s v j := by
  have hinv := (assignmentEquiv d H w).symm_apply_apply ((sendArraysEquiv d H w).symm a)
  have he := congrFun hinv (sendBit i)
  rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> exact he

theorem incident_receive_sort (a : SendArrays d H w) (s : Layer d) (v : Fin (2 ^ d))
    (j : Fin (blockBits H w)) :
    (incidentEquiv d H w a).val (v, .inr (s, 1, j)) = a.2 s (s.partner v) j := by
  have h : peer v (.inr (s, 1, j)) = some (sendBit (.inr (s, s.partner v, j))).val := rfl
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inr (s, s.partner v, j)))

theorem incident_receive_successor (a : SendArrays d H w) (v : Fin (2 ^ d)) (hv : 0 < v.val)
    (j : Fin (8 * w)) :
    (incidentEquiv d H w a).val (v, .inl (1, j)) =
      a.1 ⟨v.val - 1, by have := v.isLt; omega⟩ j := by
  let u : Fin (2 ^ d - 1) := ⟨v.val - 1, by have := v.isLt; omega⟩
  have h : peer (H := H) v (.inl (1, j)) = some (sendBit (.inl (u, j))).val := by
    simp [peer, hv, sendBit, u]
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inl (u, j)))

theorem incident_clamp (a : SendArrays d H w) (x : Endpoint d H w) (h : peer x.1 x.2 = none) :
    (incidentEquiv d H w a).val x = false := (incidentEquiv d H w a).property.1 x h

end RAMLayout

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMTranscript
section
/-!
# Addressing internal transcript bits for the paired-group counter

Section 11 of *VP and VNP differ over every field* chooses each internal
directed-message bit at its sending endpoint. The second pass reads this
bit at either endpoint, while the two absent successor ports return zero.
The scratch location is the sender site and the sender's local input offset.
This address calculation uses only public indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout

variable {d H w : ℕ}

/-- Compute the designated sending endpoint, using only the slot indices. -/
def sourcePort : Endpoint d H w → Option (Endpoint d H w)
  | (v, .inl (dir, j)) =>
    if dir = 0 then
      if v.val + 1 < 2 ^ d then some (v, .inl (0, j)) else none
    else
      if 0 < v.val then some (⟨v.val - 1, by omega⟩, .inl (0, j)) else none
  | (v, .inr (l, dir, j)) =>
    some (if dir = 0 then v else l.partner v, .inr (l, 0, j))

theorem sourcePort_eq_source (x : Endpoint d H w) : sourcePort x = source x := by
  rcases x with ⟨v, ⟨dir, j⟩ | ⟨l, dir, j⟩⟩ <;> fin_cases dir
  · by_cases hv : v.val + 1 < 2 ^ d <;> simp [sourcePort, source, peer, direction, hv]
  · by_cases hv : 0 < v.val <;> simp [sourcePort, source, peer, direction, hv]
  · rfl
  · rfl

/-- The first pass chooses one bit at each actual successor or sorting send. -/
def designated : Endpoint d H w → Bool
  | (v, .inl (dir, _)) => decide (dir = 0 ∧ v.val + 1 < 2 ^ d)
  | (_, .inr (_, dir, _)) => decide (dir = 0)

theorem designated_iff (x : Endpoint d H w) : designated x = true ↔ IsSend x := by
  rcases x with ⟨v, ⟨dir, j⟩ | ⟨l, dir, j⟩⟩ <;> fin_cases dir
  · by_cases hv : v.val + 1 < 2 ^ d <;> simp [designated, IsSend, direction, peer, hv]
  · simp [designated, IsSend, direction]
  · simp [designated, IsSend, direction, peer]
  · simp [designated, IsSend, direction]

/-- The bit-choice domain of the first pass is exactly the primed transcript's
shared-bit domain. -/
def designatedEquiv (d H w : ℕ) : {x : Endpoint d H w // designated x = true} ≃ SharedBit d H w :=
  Equiv.subtypeEquivRight designated_iff

theorem sourcePort_eq_self_iff (x : Endpoint d H w) :
    sourcePort x = some x ↔ designated x = true := by
  rw [sourcePort_eq_source, designated_iff]
  refine ⟨source_shared, ?_⟩
  rintro ⟨hd, hp⟩
  cases h : peer x.1 x.2 with
  | none => simp [h] at hp
  | some y => simp [source, h, hd]

/-- Every lookup that finds a sender terminates there. -/
theorem sourcePort_idempotent {x y : Endpoint d H w} (h : sourcePort x = some y) :
    sourcePort y = some y :=
  (sourcePort_eq_self_iff y).mpr ((designated_iff y).mpr
    (source_shared ((sourcePort_eq_source x).symm.trans h)))

/-- Rectangular scratch coordinates within one of the two groups. -/
abbrev Address (d H w : ℕ) := Fin (2 ^ d) × Fin (width d H w)

/-- Identify a transcript endpoint with its site index and its local bit offset in the
rectangular scratch array. -/
def portAddress (d H w : ℕ) : Endpoint d H w ≃ Address d H w :=
  (Equiv.refl _).prodCongr (offset d H w)

/-- In the first pass only designated cells are assigned a choice bit. -/
def scratchBits (bits : SharedBit d H w → Bool) (a : Address d H w) : Bool :=
  let x := (portAddress d H w).symm a
  if h : designated x = true then bits ((designatedEquiv d H w) ⟨x, h⟩) else false

/-- In the second pass every connected port makes one scratch read.
A missing connection returns zero without reading the scratch array. -/
def readPort (bits : SharedBit d H w → Bool) (x : Endpoint d H w) : Bool :=
  ((sourcePort x).map (fun y ↦ scratchBits bits (portAddress d H w y))).getD false

theorem scratchBits_designated (bits : SharedBit d H w → Bool) (x : SharedBit d H w) :
    scratchBits bits (portAddress d H w x.val) = bits x := by
  simp [scratchBits, (designated_iff x.val).mpr x.property, designatedEquiv]
  rfl

/-- Reading a primed endpoint supplies exactly the bit obtained by identifying
its transcript ports, for every assignment of sends. -/
theorem readPort_eq_assignment (bits : SharedBit d H w → Bool) (x : Endpoint d H w) :
    readPort bits x = ((assignmentEquiv d H w) bits).val x := by
  unfold readPort
  rw [sourcePort_eq_source]
  change _ = ((source x).map _).getD false
  cases h : source x with
  | none => rfl
  | some y =>
    have hy := source_shared h
    exact (scratchBits_designated bits ⟨y, hy⟩).trans (by
      change bits ⟨y, hy⟩ = if h' : IsSend y then bits ⟨y, h'⟩ else false
      rw [dite_eq_left hy])

/-- Correctness at a linear incident-input offset. No message parser
participates in this read. -/
theorem readPort_eq_incident (bits : SharedBit d H w → Bool) (v : Fin (2 ^ d))
    (k : Fin (width d H w)) :
    readPort bits (v, (offset d H w).symm k) =
      incidentBits (sendArraysEquiv d H w bits) v k := by
  rw [readPort_eq_assignment]
  simp [incidentBits, incidentEquiv]

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortNetwork
section
/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

private theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

/-- Equality of blocks can be checked separately on each half. -/
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

/-- Thresholding commutes with every comparator, and hence with a full merge. -/
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

/-- A monotone map can be pushed from the output to the input of the network. -/
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortLayers
section
/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]

@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [ite_eq_left (by have := Nat.two_pow_pos k; omega)]

private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    ite_eq_right (by omega)]

/-- A phase of addressed layers acts on every aligned block exactly as
`merge`, when that block has the indicated common direction. -/
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

/-- Every phase produces a recursively sorted block, ascending for even
block numbers and descending for odd ones. -/
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

/-- Run the network on a specified array width, with the requested direction
for its final merge. Earlier phases use their ordinary alternating directions. -/
def runSort : ℕ → Bool → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | a + 1, up, x => runStrides (a + 1) (fun _ ↦ up) (runPhases a x)

/-- Restricting the globally addressed execution to the first finite block
recovers Batcher's network in either requested direction. -/
theorem block_runSort (a : ℕ) (up : Bool) (x : ℕ → α) :
    block a 0 (runSort a up x) = sort a up (block a 0 x) := by
  cases a with
  | zero => rfl
  | succ a =>
    rw [runSort, block_runStrides _ _ _ _ _ (fun _ _ ↦ rfl), sort]
    congr 1
    apply eq_of_halves <;> simp [block_runPhases]

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortPerm
section
/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- In wire order, joining two contiguous blocks concatenates their record lists. -/
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

/-- A single parallel comparison layer preserves all input records. -/
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

/-- A merge phase preserves the multiset of records of the input block. -/
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

/-- The full network preserves every record and its multiplicity. -/
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortReplay
section
/-!
# Local replay of the distributed sorting layers

A site keeps its current records and reads the matching site's send field
only at a cross-site stride. The local check at every such layer compares
its outgoing field with its own pre-comparison block. For a fixed input all
send fields are uniquely determined by these checks, and the final records
at each site agree with the globally addressed bitonic network.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- One comparator layer in an array with `2^b` positions. -/
@[ext] structure Stage (b : ℕ) where
  /-- Bitonic merge phase exponent, whose bit in the global wire index selects the comparison
  direction. -/
  phase : ℕ
  /-- Bit position toggled in the wire index to find its comparator partner in this layer. -/
  stride : ℕ
  stride_lt : stride < phase
  phase_le : phase ≤ b
  deriving DecidableEq

/-- The last `k` layers of phase `a`, in the order of execution. -/
def strides (b a : ℕ) (ha : a ≤ b) : (k : ℕ) → k ≤ a → List (Stage b)
  | 0, _ => []
  | k + 1, hk => ⟨a, k, hk, ha⟩ :: strides b a ha k (Nat.le_of_succ_le hk)

/-- All layers in phases one through `a` of a fixed-width array. -/
def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b)
  | 0, _ => []
  | a + 1, ha => phases b a (Nat.le_of_succ_le ha) ++ strides b (a+1) ha (a+1) le_rfl

variable {α : Type*}

private def evaluate [LinearOrder α] {b : ℕ} (layers : List (Stage b)) (x : ℕ → α) : ℕ → α :=
  layers.foldl (fun state s ↦ comparatorLayer s.stride (phaseDirection s.phase) state) x

private theorem evaluate_strides [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (x : ℕ → α) :
    evaluate (strides b a ha k hk) x = runStrides k (phaseDirection a) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change evaluate (strides b a ha k _) (comparatorLayer k (phaseDirection a) x) = _
    rw [ih, runStrides]

private theorem evaluate_phases [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (x : ℕ → α) :
    evaluate (phases b a ha) x = runPhases a x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [phases, evaluate, List.foldl_append]
    change evaluate (strides b (a+1) ha _ _) (evaluate (phases b a _) x) = _
    rw [ih, evaluate_strides, runPhases]

variable {h d : ℕ}

/-- Exactly one block is sent by each site on a cross-site layer. A local
layer has a unique empty field since its domain `h ≤ s.stride` is empty. -/
abbrev Sends (h d : ℕ) (s : Stage (h+d)) (α : Type*) :=
  h ≤ s.stride → Fin (2 ^ d) → Wires h α

/-- Chronologically arranged outgoing fields. Each receive is addressed to
the corresponding field of its partner site. -/
def Fields (h d : ℕ) (α : Type*) : List (Stage (h+d)) → Type _
  | [] => PUnit
  | s :: ss => Sends h d s α × Fields h d α ss

/-- Arithmetic address of the unique sender supplying this entire block. -/
def sourceSite (s : Stage (h+d)) (hc : h ≤ s.stride) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨partner (s.stride - h) v, partner_lt v.isLt (by have := s.stride_lt; have := s.phase_le; omega)⟩

variable [LinearOrder α]

/-- Update one site's block. Internal strides read both records locally.
Cross-site strides read the partner's outgoing block at the same offset. -/
def localLayer (s : Stage (h+d)) (send : Sends h d s α) (v : Fin (2 ^ d))
    (current : Wires h α) (i : Fin (2 ^ h)) : α :=
  let g := v.val * 2 ^ h + i.val
  let other := if hc : h ≤ s.stride then send hc (sourceSite s hc v) i
    else current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
  if g < partner s.stride g then lower (phaseDirection s.phase g) (current i) other
  else upper (phaseDirection s.phase g) other (current i)

/-- Sending the actual pre-comparison records produces the same local block
as the XOR comparator layer. -/
theorem localLayer_block (s : Stage (h+d)) (x : ℕ → α) (v : Fin (2 ^ d)) :
    localLayer s (fun _ u ↦ block h u.val x) v (block h v.val x) =
      block h v.val (comparatorLayer s.stride (phaseDirection s.phase) x) := by
  funext i
  by_cases hc : h ≤ s.stride
  · simp only [localLayer, hc, dite_true, block, comparatorLayer, sourceSite,
      partner_cross v.val i.isLt hc]
  · simp only [localLayer, hc, dite_false, block, comparatorLayer,
      partner_local v.val i.isLt (Nat.lt_of_not_ge hc)]

/-- All outgoing fields agree with this site's computed records. -/
def checks (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Prop
  | [], _, _ => True
  | s :: ss, fields, current =>
    (∀ hc, fields.1 hc v = current) ∧ checks v ss fields.2 (localLayer s fields.1 v current)

/-- The site's final records, computed only from its local input and the
cross-site receive fields. -/
def replay (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Wires h α
  | [], _, current => current
  | s :: ss, fields, current => replay v ss fields.2 (localLayer s fields.1 v current)

/-- The actual pre-comparison blocks sent throughout a sequence of layers. -/
def actual : (ss : List (Stage (h+d))) → (ℕ → α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, x => (fun _ v ↦ block h v.val x,
      actual ss (comparatorLayer s.stride (phaseDirection s.phase) x))

theorem checks_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    checks v ss (actual ss x) (block h v.val x) := by
  induction ss generalizing x with
  | nil => trivial
  | cons s ss ih =>
    simp only [checks, actual, localLayer_block]
    exact ⟨fun _ ↦ trivial, ih _⟩

/-- The local send checks determine the entire exchange transcript uniquely. -/
theorem fields_eq_actual (ss : List (Stage (h+d))) (fields : Fields h d α ss) (x : ℕ → α)
    (hc : ∀ v, checks v ss fields (block h v.val x)) : fields = actual ss x := by
  induction ss generalizing x with
  | nil => cases fields; rfl
  | cons s ss ih =>
    rcases fields with ⟨f, fs⟩
    have hhead : f = fun _ v ↦ block h v.val x := funext fun h ↦ funext fun v ↦ (hc v).1 h
    subst f
    simp only [checks, localLayer_block] at hc
    exact Prod.ext rfl (ih fs _ (fun v ↦ (hc v).2))

private theorem replay_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    replay v ss (actual ss x) (block h v.val x) = block h v.val (evaluate ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [replay, actual, localLayer_block]
    exact ih _

/-- A locally accepted exchange reconstructs the correct globally sorted
records at every site. -/
theorem replay_phases (fields : Fields h d α (phases (h+d) (h+d) le_rfl)) (x : ℕ → α)
    (hc : ∀ v, checks v _ fields (block h v.val x)) (v : Fin (2 ^ d)) :
    replay v _ fields (block h v.val x) = block h v.val (runPhases (h+d) x) := by
  rw [fields_eq_actual _ _ x hc, replay_actual, evaluate_phases]

/-- For fixed records there is exactly one assignment of cross-site send fields. -/
theorem existsUnique_fields (ss : List (Stage (h+d))) (x : ℕ → α) :
    ∃! fields : Fields h d α ss, ∀ v, checks v ss fields (block h v.val x) :=
  ⟨actual ss x, checks_actual ss x, fun fields hc ↦ fields_eq_actual ss fields x hc⟩

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortFieldIndex
section
/-!
# Sorting stages and the physical exchange fields

In Lemma 10.1 of *VP and VNP differ over every field*, the stride exponent
determines whether a comparison needs an exchange. Every such stage has its
own field at each site, and its addressed record partner is precisely the
site partner designated by that field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The physical fields index exactly the stages with stride at least the
site block width. Physical steps increase as the stride decreases. -/
def crossStageEquiv (h d : ℕ) : RAMLayout.Layer d ≃ {s : Stage (h + d) // h ≤ s.stride} where
  toFun s :=
    ⟨⟨h + s.phase + 1, h + s.siteBit, by
        unfold RAMLayout.Layer.siteBit
        omega, by have := s.phase_lt; omega⟩, Nat.le_add_right ..⟩
  invFun s :=
    ⟨s.val.phase - h - 1, s.val.phase - s.val.stride - 1,
      by have := s.val.phase_le; have := s.val.stride_lt; have := s.property; omega,
      by have := s.val.stride_lt; have := s.property; omega⟩
  left_inv s := by
    apply RAMLayout.Layer.ext
    · dsimp
      omega
    · dsimp [RAMLayout.Layer.siteBit]
      have := s.step_le
      omega
  right_inv s := by
    rcases s with ⟨⟨a, j, hja, hab⟩, hj⟩
    change h ≤ j at hj
    apply Subtype.ext
    apply Stage.ext <;> dsimp [RAMLayout.Layer.siteBit] <;> omega

/-- The record address in a nonlocal comparator, decoded from its field,
has the same offset at the designated peer site. -/
theorem crossStage_partner {h d : ℕ} (s : {s : Stage (h + d) // h ≤ s.stride})
    (v : Fin (2 ^ d)) (i : Fin (2 ^ h)) :
    partner s.val.stride (v.val * 2 ^ h + i.val) =
      (((crossStageEquiv h d).symm s).partner v).val * 2 ^ h + i.val := by
  obtain ⟨l, rfl⟩ := (crossStageEquiv h d).surjective s
  simp only [Equiv.symm_apply_apply]
  exact l.record_partner v i

/-- The sender read during local replay is the peer specified by the physical field. -/
theorem sourceSite_eq_physical {h d : ℕ} (s : Stage (h + d)) (hc : h ≤ s.stride)
    (v : Fin (2 ^ d)) :
    sourceSite s hc v = ((crossStageEquiv h d).symm ⟨s, hc⟩).partner v := by
  have hs := (crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩
  have hj := congrArg (fun t ↦ t.val.stride) hs
  let l := (crossStageEquiv h d).symm ⟨s, hc⟩
  change h + l.siteBit = s.stride at hj
  apply Fin.ext
  change partner (s.stride - h) v.val = partner l.siteBit v.val
  rw [← hj, Nat.add_sub_cancel_left]

@[simp] theorem mem_strides {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) (s : Stage b) :
    s ∈ strides b a ha k hk ↔ s.phase = a ∧ s.stride < k := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hphase, hstride⟩)
      · exact ⟨rfl, Nat.lt_succ_self k⟩
      · exact ⟨hphase, Nat.lt_succ_of_lt hstride⟩
    · rintro ⟨hphase, hstride⟩
      by_cases h : s.stride = k
      · exact Or.inl (Stage.ext hphase h)
      · exact Or.inr ⟨hphase, by omega⟩

@[simp] theorem mem_phases {b a : ℕ} (ha : a ≤ b) (s : Stage b) :
    s ∈ phases b a ha ↔ s.phase ≤ a := by
  induction a with
  | zero => simp [phases]; have := s.stride_lt; omega
  | succ a ih =>
    rw [phases, List.mem_append, ih, mem_strides]
    have := s.stride_lt
    omega

theorem strides_nodup {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) :
    (strides b a ha k hk).Nodup := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.nodup_cons]
    exact ⟨by simp, ih _⟩

/-- Phases one through `a` visit each of their stages exactly once. -/
theorem phases_nodup {b a : ℕ} (ha : a ≤ b) : (phases b a ha).Nodup := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases, List.nodup_append]
    refine ⟨ih _, strides_nodup _ _, ?_⟩
    intro s hs t ht he
    subst t
    have hprev := (mem_phases _ s).mp hs
    have hnext := ((mem_strides _ _ s).mp ht).1
    omega

/-- The full physical schedule includes every allowed `(phase, stride)`. -/
theorem mem_fullPhases {b : ℕ} (s : Stage b) : s ∈ phases b b le_rfl :=
  (mem_phases _ _).mpr s.phase_le

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMRecordIndex
section
/-!
# Row-major indices for grouped transcript records

The initial record array of Lemma 10.1 has one fixed-width block per group.
Flattening those blocks reads the global array in increasing address order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Reading consecutive aligned blocks enumerates exactly the entries of the large block. -/
theorem flatten_ofFn_blocks (h d : ℕ) (x : ℕ → α) :
    (List.ofFn fun v : Fin (2 ^ d) ↦ List.ofFn (block h v.val x)).flatten =
      List.ofFn (block (h + d) 0 x) := by
  have hs : 2 ^ (h + d) = 2 ^ d * 2 ^ h := by rw [Nat.add_comm, Nat.pow_add]
  rw [List.ofFn_congr hs, List.ofFn_mul]
  simp only [block, Nat.zero_mul, Nat.zero_add]
  rfl

/-- Look up a slot in the flattened array by its group index and within-group offset. -/
theorem getElem?_flatten_rect {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortFieldEquiv
section
/-!
# Identifying distributed sort transcripts with physical send fields

The chronological list of layer checks uses a dependent product of field
assignments. This product indexes exactly the sorting send fields allocated
by the physical layout, once at each cross-site layer and site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {h d : ℕ} {α : Type*}

private def bundle : (ss : List (Stage (h+d))) →
    (∀ s ∈ ss, Sends h d s α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, f => (f s (List.mem_cons_self ..),
      bundle ss (fun t ht ↦ f t (List.mem_cons_of_mem _ ht)))

private def lookup : (ss : List (Stage (h+d))) → Fields h d α ss →
    (∀ s ∈ ss, Sends h d s α)
  | [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | s :: ss, fields, t, ht =>
    if he : s = t then he ▸ fields.1
    else lookup ss fields.2 t ((List.mem_cons.mp ht).resolve_left (Ne.symm he))

private theorem lookup_bundle (ss : List (Stage (h+d)))
    (f : ∀ s ∈ ss, Sends h d s α) : lookup ss (bundle ss f) = f := by
  induction ss with
  | nil => funext s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    funext t ht
    by_cases he : s = t
    · subst t; simp [lookup, bundle]
    · simp only [lookup, bundle, dite_eq_right he]
      rw [ih]

private theorem bundle_lookup (ss : List (Stage (h+d))) (hn : ss.Nodup)
    (fields : Fields h d α ss) : bundle ss (lookup ss fields) = fields := by
  induction ss with
  | nil => cases fields; rfl
  | cons s ss ih =>
    have hs := List.nodup_cons.mp hn
    rcases fields with ⟨f, fs⟩
    apply Prod.ext
    · simp [bundle, lookup]
    · change bundle ss (fun t ht ↦ lookup (s :: ss) (f, fs) t _) = fs
      have he : (fun t ht ↦ lookup (s :: ss) (f, fs) t (List.mem_cons_of_mem s ht)) =
          lookup ss fs := by
        funext t ht
        have hne : s ≠ t := fun e ↦ hs.1 (e ▸ ht)
        simp [lookup, hne]
      rw [he, ih hs.2]

/-- A duplicate-free schedule stores its indexed fields once each. -/
def fieldsOfStages (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    (∀ s ∈ ss, Sends h d s α) ≃ Fields h d α ss where
  toFun := bundle ss
  invFun := lookup ss
  left_inv := lookup_bundle ss
  right_inv := bundle_lookup ss hn

/-- Reindex the sorting fields by their physical layer and source site. -/
private def physicalIndex (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃ (∀ s : Stage (h+d), Sends h d s α) where
  toFun fields s hc := fields ((crossStageEquiv h d).symm ⟨s, hc⟩)
  invFun fields l := fields ((crossStageEquiv h d) l).val ((crossStageEquiv h d) l).property
  left_inv fields := by funext l; simp
  right_inv fields := by
    funext s hc
    exact congrArg (fun z : {s : Stage (h+d) // h ≤ s.stride} ↦ fields z.val z.property)
      ((crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩)

private def restrictIndex (ss : List (Stage (h+d))) (hall : ∀ s, s ∈ ss) :
    (∀ s : Stage (h+d), Sends h d s α) ≃ (∀ s ∈ ss, Sends h d s α) where
  toFun f s _ := f s
  invFun f s := f s (hall s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection with the send blocks allocated in the paper's equation (10.1). -/
def physicalFieldsEquiv (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃
      Fields h d α (phases (h+d) (h+d) le_rfl) :=
  (physicalIndex h d α).trans ((restrictIndex _ mem_fullPhases).trans
    (fieldsOfStages _ (phases_nodup le_rfl)))

/-- Every physical sorting send slot is constrained by the local validator.
For any initial record array exactly one physical send assignment passes. -/
theorem existsUnique_physicalFields [LinearOrder α] (h d : ℕ) (x : ℕ → α) :
    ∃! send : RAMLayout.Layer d → Fin (2 ^ d) → Wires h α, ∀ v,
      checks v _ (physicalFieldsEquiv h d α send) (block h v.val x) := by
  let e := physicalFieldsEquiv h d α
  let ss := phases (h+d) (h+d) le_rfl
  refine ⟨e.symm (actual ss x), ?_, ?_⟩
  · change ∀ v, checks v ss (e (e.symm (actual ss x))) (block h v.val x)
    rw [e.apply_symm_apply]
    exact checks_actual ss x
  · intro send hc
    apply e.injective
    rw [e.apply_symm_apply]
    exact fields_eq_actual ss _ x hc

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCostLayout
section
/-!
# Loop bounds and word addresses for replaying a sorting stage

The validator enumerates the public phase and stride counters. It computes
each partner by a shift and xor, and computes the start of an incident
record field using a triangular layer number and a linear bit offset.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

@[simp] theorem length_strides {b a : ℕ} (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [strides, ih]

/-- Exactly this many comparator layers are visited, regardless of the data. -/
@[simp] theorem length_phases {b : ℕ} (a : ℕ) (ha : a ≤ b) :
    (phases b a ha).length = (a + 1).choose 2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.length_append, ih, length_strides,
      Nat.choose_succ_succ (a + 1) 1, Nat.choose_one_right, Nat.add_comm]

/-- A straight-line calculation of addresses and routing flags. Input
registers and public constants are available before this calculation. -/
inductive IndexExpr
  | arg (x : ℕ)
  | add (a b : IndexExpr)
  | sub (a b : IndexExpr)
  | mul (a b : IndexExpr)
  | div (a b : IndexExpr)
  | mod (a b : IndexExpr)
  | xor (a b : IndexExpr)
  | shl (a b : IndexExpr)
  | shr (a b : IndexExpr)

/-- Evaluate a sorting address or routing expression using natural-number arithmetic, shifts,
and exclusive-or. -/
def IndexExpr.eval : IndexExpr → ℕ
  | .arg x => x
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .div a b => a.eval / b.eval
  | .mod a b => a.eval % b.eval
  | .xor a b => a.eval ^^^ b.eval
  | .shl a b => a.eval <<< b.eval
  | .shr a b => a.eval >>> b.eval

/-- Count one operation for every binary node of the routing expression, treating its given
arguments as available registers. -/
def IndexExpr.work : IndexExpr → ℕ
  | .arg _ => 0
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .xor a b | .shl a b | .shr a b =>
      a.work + b.work + 1

/-- Arithmetic expressions for the current index, its comparator partner,
and the direction bit of the phase. -/
def wireIndex (h site off : ℕ) : IndexExpr := .add (.shl (.arg site) (.arg h)) (.arg off)
/-- Comparator partner index obtained by toggling bit j of the global wire index formed from
the site and offset. -/
def wirePartner (h site off j : ℕ) : IndexExpr := .xor (wireIndex h site off) (.shl (.arg 1) (.arg j))
/-- Extract bit a of the global wire index to determine ascending or descending order in phase
a. -/
def directionBit (h site off a : ℕ) : IndexExpr :=
  .mod (.shr (wireIndex h site off) (.arg a)) (.arg 2)

@[simp] theorem wireIndex_eval (h site off : ℕ) :
    (wireIndex h site off).eval = site * 2 ^ h + off := by
  simp [wireIndex, IndexExpr.eval, Nat.shiftLeft_eq]

@[simp] theorem wirePartner_eval (h site off j : ℕ) :
    (wirePartner h site off j).eval = partner j (site * 2 ^ h + off) := by
  simp [wirePartner, IndexExpr.eval, Nat.shiftLeft_eq, partner]

@[simp] theorem directionBit_eval (h site off a : ℕ) :
    decide ((directionBit h site off a).eval = 0) = phaseDirection a (site * 2 ^ h + off) := by
  simp [directionBit, IndexExpr.eval, Nat.shiftRight_eq_div_pow, phaseDirection]

/-- Linear bit address of the first bit of a single five-word record. The
two direction fields at each cross layer immediately follow the two
eight-word successor fields. -/
def fieldStart (h w a j dir off : ℕ) : IndexExpr :=
  let p := IndexExpr.sub (.sub (.arg a) (.arg h)) (.arg 1)
  let step := IndexExpr.sub (.sub (.arg a) (.arg j)) (.arg 1)
  let ord := IndexExpr.add (.div (.mul p (.add p (.arg 1))) (.arg 2)) step
  let width := IndexExpr.mul (.mul (.shl (.arg 1) (.arg h)) (.arg 5)) (.arg w)
  .add (.add (.mul (.arg 16) (.arg w)) (.mul (.add (.mul ord (.arg 2)) (.arg dir)) width))
    (.mul (.mul (.arg off) (.arg 5)) (.arg w))

theorem fieldStart_eval (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).eval =
      16 * w + ((((a-h-1) * ((a-h-1)+1) / 2 + (a-j-1)) * 2 + dir) *
        (2 ^ h * 5 * w)) + off * 5 * w := by
  simp [fieldStart, IndexExpr.eval, Nat.shiftLeft_eq]

/-- The straight-line address is the address in the allocation of equation
(10.1), including the offset of an individual bit inside its record. -/
theorem fieldStart_physical {h d H w : ℕ} (hw : 2 ^ h = 4 * H)
    (s : Stage (h+d)) (hc : h ≤ s.stride) (dir : Fin 2) (off : Fin (2 ^ h))
    (bit : Fin (5 * w)) :
    (fieldStart h w s.phase s.stride dir.val off.val).eval + bit.val =
      (RAMLayout.offset d H w (.inr (((crossStageEquiv h d).symm ⟨s, hc⟩), dir,
        ⟨off.val * 5 * w + bit.val, by
          have hoff : (off.val + 1) ≤ 4 * H := hw ▸ off.isLt
          have hb := Nat.mul_le_mul_right (5 * w) hoff
          have hbit := bit.isLt
          simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at hb
          unfold RAMLayout.blockBits
          omega⟩))).val := by
  rw [fieldStart_eval, RAMLayout.offset_sort]
  simp only [crossStageEquiv, Equiv.coe_fn_symm_mk, RAMLayout.Layer.ordinal, RAMLayout.layerCount,
    Nat.choose_two_right, Nat.add_sub_cancel, RAMLayout.blockBits, hw]
  rw [Nat.mul_comm (s.phase - h - 1 + 1) (s.phase - h - 1)]
  ring

/-- Two address comparisons after computing all three expressions, even
when the current index is recomputed for each use. -/
theorem wireAddress_work (h site off j a : ℕ) :
    (wireIndex h site off).work + (wirePartner h site off j).work +
      (directionBit h site off a).work + 2 = 12 := rfl

@[simp] theorem fieldStart_work (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).work = 21 := rfl

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMAddresses
section
/-!
# Computing the scratch read from a raw incident bit position

The pair counter in Section 11 enumerates input bits by position. A local
offset in the sorting region determines an exchange number and a direction.
At most `d` triangular-prefix comparisons recover the site's XOR mask.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout RAMSort

private def triangular (k : ℕ) : IndexExpr :=
  .div (.mul (.arg k) (.add (.arg k) (.arg 1))) (.arg 2)

private theorem triangular_eq (k : ℕ) : (triangular k).eval = layerCount k := by
  simp only [triangular, IndexExpr.eval, layerCount, Nat.choose_two_right]
  rw [Nat.add_sub_cancel, Nat.mul_comm k]

/-- Look for the phase containing the given exchange ordinal. Each iteration
evaluates a triangular prefix and compares it with the ordinal. In the
identified phase two subtractions give the XOR bit. -/
def layerBitLoop : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | k + 1, i =>
    let prefixSize := triangular k
    if i < prefixSize.eval then
      let r := layerBitLoop k i
      (r.1, r.2 + prefixSize.work + 1)
    else (k - (i - prefixSize.eval), prefixSize.work + 3)

theorem layerBitLoop_spec {d : ℕ} (i : Fin (layerCount d)) :
    (layerBitLoop d i.val).1 = (layerAt d i).siteBit := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    by_cases h : i.val < layerCount d
    · simpa [layerBitLoop, triangular_eq, layerAt, h, Layer.siteBit] using ih ⟨i.val, h⟩
    · simp [layerBitLoop, triangular_eq, layerAt, h, Layer.siteBit]

theorem layerBitLoop_ordinal {d : ℕ} (l : Layer d) :
    (layerBitLoop d l.ordinal.val).1 = l.siteBit := by
  rw [layerBitLoop_spec]
  exact congrArg Layer.siteBit ((layerEquiv d).left_inv l)

theorem layerBitLoop_work (d i : ℕ) : (layerBitLoop d i).2 ≤ 6 * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [layerBitLoop]
    split <;> simp only [triangular, IndexExpr.work] <;> omega

private def sortWidth (H w : ℕ) : IndexExpr :=
  .mul (.mul (.mul (.arg 4) (.arg H)) (.arg 5)) (.arg w)

private def chunkIndex (H w k : ℕ) : IndexExpr :=
  .div (.sub (.arg k) (.mul (.arg 16) (.arg w))) (sortWidth H w)

/-- Compute a source row and offset from the public site and local position.
The work counter charges arithmetic and comparisons. The final read, when
there is one, is a separate single external probe. -/
def rawSource (d H w v k : ℕ) : Option (ℕ × ℕ) × ℕ :=
  let first := IndexExpr.mul (.arg 8) (.arg w)
  let base := IndexExpr.mul (.arg 16) (.arg w)
  let sites := IndexExpr.shl (.arg 1) (.arg d)
  if k < first.eval then
    (if v + 1 < sites.eval then some (v, k) else none, first.work + sites.work + 3)
  else if k < base.eval then
    (if 0 < v then some (v - 1, k - first.eval) else none, first.work + base.work + 5)
  else
    let q := chunkIndex H w k
    let side := IndexExpr.mod q (.arg 2)
    let comparisons := first.work + base.work + side.work + 3
    if side.eval = 0 then (some (v, k), comparisons)
    else
      let ordinal := IndexExpr.div q (.arg 2)
      let bit := layerBitLoop d ordinal.eval
      let sender := IndexExpr.xor (.arg v) (.shl (.arg 1) (.arg bit.1))
      let sendOffset := IndexExpr.sub (.arg k) (sortWidth H w)
      (some (sender.eval, sendOffset.eval), comparisons + ordinal.work + bit.2 + sender.work + sendOffset.work)

private theorem sortWidth_eval (H w : ℕ) : (sortWidth H w).eval = blockBits H w := rfl

private theorem chunkIndex_offset {d H w : ℕ} (l : Layer d) (dir : Fin 2) (j : Fin (blockBits H w)) :
    (chunkIndex H w (offset d H w (.inr (l, dir, j))).val).eval = 2 * l.ordinal.val + dir.val := by
  have hp : 0 < blockBits H w := Nat.zero_lt_of_lt j.isLt
  rw [offset_sort]
  simp only [chunkIndex, IndexExpr.eval, sortWidth_eval]
  have h : 16 * w + l.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val - 16 * w =
      blockBits H w * (2 * l.ordinal.val + dir.val) + j.val := by
    rw [show 16 * w + l.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val =
      16 * w + (blockBits H w * (2 * l.ordinal.val + dir.val) + j.val) by ring, Nat.add_sub_cancel_left]
  rw [h, Nat.mul_add_div hp, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- At every actual incident port the linear-address algorithm gives the
same source as the typed endpoint calculation, including both end clamps. -/
theorem rawSource_offset {d H w : ℕ} (v : Fin (2 ^ d)) (p : Slot d H w) :
    (rawSource d H w v.val (offset d H w p).val).1 =
      (sourcePort (v, p)).map (fun y ↦ (y.1.val, (offset d H w y.2).val)) := by
  rcases p with ⟨dir, j⟩ | ⟨l, dir, j⟩
  · fin_cases dir
    · have hj := j.isLt
      by_cases hv : v.val + 1 < 2 ^ d <;>
        simp [rawSource, offset_successor, IndexExpr.eval, Nat.shiftLeft_eq, sourcePort, hj, hv]
    · have hj := j.isLt
      have h₁ : ¬ 8 * w + j.val < 8 * w := by omega
      have h₂ : 8 * w + j.val < 16 * w := by omega
      by_cases hv : 0 < v.val <;>
        simp [rawSource, offset_successor, IndexExpr.eval, h₁, h₂, sourcePort, hv]
  · let k := (offset d H w (.inr (l, dir, j))).val
    have hk := offset_sort l dir j (d := d)
    change k = _ at hk
    have h₁ : ¬ k < 8 * w := by omega
    have h₂ : ¬ k < 16 * w := by omega
    have hq : (chunkIndex H w k).eval = 2 * l.ordinal.val + dir.val := chunkIndex_offset l dir j
    change (rawSource d H w v.val k).1 = _
    by_cases hd : dir = 0
    · subst dir
      change (chunkIndex H w k).eval = 2 * l.ordinal.val + 0 at hq
      simp [rawSource, IndexExpr.eval, h₁, h₂, hq, sourcePort]
      rfl
    · have hdir : dir = 1 := by
        apply Fin.ext
        have hn : dir.val ≠ 0 := fun h ↦ hd (Fin.ext h)
        have := dir.isLt
        change dir.val = 1
        omega
      subst dir
      change (chunkIndex H w k).eval = 2 * l.ordinal.val + 1 at hq
      have hdiv : (2 * l.ordinal.val + 1) / 2 = l.ordinal.val := by omega
      have hmod : (2 * l.ordinal.val + 1) % 2 = 1 := by omega
      have hsend : k - blockBits H w = (offset d H w (.inr (l, 0, j))).val := by
        rw [offset_sort]
        simp at hk ⊢
        omega
      simp [rawSource, IndexExpr.eval, h₁, h₂, hq, hmod, hdiv, layerBitLoop_ordinal,
        Nat.shiftLeft_eq, sortWidth_eval, sourcePort, hsend, Layer.partner, partner]

/-- Correctness for an enumerated linear input position, without an input
slot supplied by the caller. -/
theorem rawSource_at {d H w : ℕ} (v : Fin (2 ^ d)) (k : Fin (width d H w)) :
    (rawSource d H w v.val k.val).1 =
      (sourcePort (v, (offset d H w).symm k)).map (fun y ↦ (y.1.val, (offset d H w y.2).val)) := by
  simpa only [Equiv.apply_symm_apply] using rawSource_offset v ((offset d H w).symm k)

/-- The enumerator makes a binary choice precisely when this source lookup
returns the input position itself. -/
theorem rawSource_eq_self_iff {d H w : ℕ} (v : Fin (2 ^ d)) (k : Fin (width d H w)) :
    (rawSource d H w v.val k.val).1 = some (v.val, k.val) ↔
      designated (v, (offset d H w).symm k) = true := by
  let x : Endpoint d H w := (v, (offset d H w).symm k)
  rw [rawSource_at, ← sourcePort_eq_self_iff]
  change (sourcePort x).map _ = some _ ↔ sourcePort x = some x
  cases hs : sourcePort x with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro he
      apply Prod.ext
      · exact Fin.ext (congrArg Prod.fst he)
      · apply (offset d H w).injective
        change offset d H w y.2 = offset d H w ((offset d H w).symm k)
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (congrArg Prod.snd he)
    · rintro rfl
      simp [x]

/-- A raw offset lookup uses at most a linear number of word operations in
the site-address width, irrespective of any scratch or message value. -/
theorem rawSource_work (d H w v k : ℕ) : (rawSource d H w v k).2 ≤ 6 * d + 32 := by
  have hb := layerBitLoop_work d ((chunkIndex H w k).eval / 2)
  by_cases h₁ : k < 8 * w
  · simp only [rawSource, IndexExpr.eval, h₁, ite_true, IndexExpr.work]
    omega
  by_cases h₂ : k < 16 * w
  · simp only [rawSource, IndexExpr.eval, h₁, ite_false, h₂, ite_true, IndexExpr.work]
    omega
  by_cases h₃ : (chunkIndex H w k).eval % 2 = 0
  · simp only [rawSource, IndexExpr.eval, h₁, h₂, ite_false, h₃, ite_true]
    change 12 ≤ _
    omega
  · simp only [rawSource, IndexExpr.eval, h₁, h₂, h₃, ite_false]
    change 12 + 7 + (layerBitLoop d ((chunkIndex H w k).eval / 2)).2 + 2 + 4 ≤ _
    omega

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end
