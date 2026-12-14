-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log

-- SOURCE OAI.Computability.BorderVNP.RoutingLoad
section
/-!
# Round-robin routing on the complete team graph

In §8.3 of *An explicit VNP family requires superpolynomial border circuit size
over every field*, each unordered pair distributes its bits cyclically over
all teams except the two endpoints. Each physical block can be used with either
endpoint acting as a relay. Equation (8.2) bounds the sum of those two loads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Intermediate teams available for a transmission between two endpoints. -/
def pool (u w : Fin R) : Finset (Fin R) := (univ.erase u).erase w

/-- Removing the two distinct endpoints leaves exactly `R - 2` relays. -/
theorem pool_card {u w : Fin R} (h : u ≠ w) :
    (pool u w).card = R - 2 := by
  have hw : w ∈ (univ : Finset (Fin R)).erase u := by simp [h.symm]
  simp only [pool, card_erase_of_mem hw, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  omega

/-- Team used for transmission number `j` in a pair's list, in increasing
team-number order with both endpoints omitted. -/
def relay (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) : Fin R :=
  (pool u w).orderEmbOfFin (pool_card h) ⟨j % (R - 2), Nat.mod_lt _ (by omega)⟩

/-- Both endpoints compute the same relay from their copy of the ordered
transmission list. -/
theorem relay_swap (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j = relay hR h.symm j := by
  have hp : pool u w = pool w u := by
    ext x
    simp [pool, and_comm]
  simp only [relay, orderEmbOfFin_apply]
  congr 1
  rw [hp]

/-- Every routed bit goes through a third team. -/
theorem relay_ne_endpoints (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j ≠ u ∧ relay hR h j ≠ w := by
  have hm : relay hR h j ∈ pool u w := (pool u w).orderEmbOfFin_mem _ _
  simpa [pool, and_comm] using hm

/-- Ordinals of the bits from an endpoint pair passing through relay `v`. -/
def pairBits (hR : 2 < R) (u w v : Fin R) (width : ℕ) : Finset ℕ :=
  if h : u ≠ w then (range width).filter (fun j ↦ relay hR h j = v) else ∅

/-- How many of the bits from a given endpoint pair pass through `v`. -/
def pairLoad (hR : 2 < R) (u w v : Fin R) (width : ℕ) : ℕ :=
  (pairBits hR u w v width).card

/-- Each relay handles at most one bit per full round and one more in the
last, possibly incomplete round. -/
theorem pairLoad_le (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    pairLoad hR u w v width ≤ width / (R - 2) + 1 := by
  by_cases h : u ≠ w
  · rw [pairLoad, pairBits, dite_eq_left h]
    rw [← card_range (width / (R - 2) + 1)]
    apply card_le_card_of_injOn (fun j ↦ j / (R - 2))
    · intro j hj
      have hj' := mem_range.mp (mem_filter.mp hj).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj'.le))
    · intro i hi j hj hij
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hm := congrArg Fin.val (((pool u w).orderEmbOfFin (pool_card h)).injective he)
      change i % (R - 2) = j % (R - 2) at hm
      change i / (R - 2) = j / (R - 2) at hij
      calc
        i = i % (R - 2) + (R - 2) * (i / (R - 2)) := (Nat.mod_add_div ..).symm
        _ = j % (R - 2) + (R - 2) * (j / (R - 2)) := by rw [hm, hij]
        _ = j := Nat.mod_add_div ..
  · simp [pairLoad, pairBits, h]

/-- The width of the unordered demand list, indexed in increasing endpoint
order. Co-located transmissions use no physical link. -/
def demand (width : Fin R → Fin R → ℕ) (u w : Fin R) : ℕ :=
  if u = w then 0 else width (min u w) (max u w)

/-- Load on the block joining `u` and `v` due to transmissions for which `u`
is an endpoint and `v` is the relay. -/
def legLoad (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) : ℕ :=
  ∑ w, pairLoad hR u w v (demand width u w)

/-- In one direction on a block, the endpoint's total demand is divided by
the relay count, with at most one extra bit for each possible partner. -/
theorem legLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    legLoad hR width u v ≤ (∑ w, demand width u w) / (R - 2) + R := by
  have hsum : (∑ w, demand width u w / (R - 2)) ≤ (∑ w, demand width u w) / (R - 2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < R - 2)).2
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ ↦ Nat.div_mul_le_self _ _
  calc
    legLoad hR width u v ≤ ∑ w, (demand width u w / (R - 2) + 1) :=
      sum_le_sum fun w _ ↦ pairLoad_le hR u w v _
    _ = (∑ w, demand width u w / (R - 2)) + R := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right hsum R

/-- Equation (8.2), with integer division and both uses of the same physical
block counted. `X` denotes the exterior communication budget of one team. -/
theorem blockLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (X : ℕ)
    (budget : ∀ u, ∑ w, demand width u w ≤ X / 64) (u v : Fin R) :
    legLoad hR width u v + legLoad hR width v u ≤ 2 * (X / (64 * (R - 2)) + R) := by
  have dir (x y : Fin R) : legLoad hR width x y ≤ X / (64 * (R - 2)) + R := by
    rw [← Nat.div_div_eq_div_mul]
    exact (legLoad_le hR width x y).trans (Nat.add_le_add_right (Nat.div_le_div_right (budget x)) _)
  rw [two_mul]
  exact Nat.add_le_add (dir u v) (dir v u)

end Routing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingMessages
section
/-!
# Broadcast agreement and the multiplicity of routed link assignments

Section 8.3 fixes an epoch path, selectors, all contraction bits, and the
literal sources of deliveries. A physical block carries a common broadcast and
round-robin bits. A chosen endpoint of each demand checks its own copy, so
a literal delivery can originate at either end. The relay compares its two copies. These local tests and the zero
padding force the entire physical assignment, also on the unit branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

variable {R : ℕ}

/-- A physical block joins two distinct teams. -/
abbrev Block (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2}

/-- An endpoint of the given physical block. -/
def Incident (u : Fin R) (b : Block R) : Prop := u = b.val.1 ∨ u = b.val.2

/-- Each team checks equality of the prefixes in all of its incident blocks. -/
def LocalBroadcast {Header : Type*} (broadcast : Block R → Header) : Prop :=
  ∀ (u : Fin R) (b c : Block R), Incident u b → Incident u c → broadcast b = broadcast c

/-- Connectedness of the complete team graph propagates the common broadcast
between any two physical blocks. -/
theorem broadcast_eq {Header : Type*} {broadcast : Block R → Header}
    (h : LocalBroadcast broadcast) (b c : Block R) : broadcast b = broadcast c := by
  rcases lt_trichotomy b.val.1 c.val.1 with hlt | heq | hgt
  · let d : Block R := ⟨(b.val.1, c.val.1), hlt⟩
    exact (h b.val.1 b d (Or.inl rfl) (Or.inl rfl)).trans
      (h c.val.1 d c (Or.inr rfl) (Or.inl rfl))
  · exact h b.val.1 b c (Or.inl rfl) (Or.inl heq)
  · let d : Block R := ⟨(c.val.1, b.val.1), hgt⟩
    exact (h b.val.1 b d (Or.inl rfl) (Or.inr rfl)).trans
      (h c.val.1 d c (Or.inl rfl) (Or.inl rfl))

/-- The ordinal positions in the `u` to `v` block with `u` an endpoint of
the demand and `v` its intermediate team. -/
abbrev Hop (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :=
  (w : Fin R) × ↥(pairBits hR u w v (demand width u w))

/-- The physical indices for both directions occupy exactly the load used in (8.2). -/
theorem card_hop (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    Fintype.card (Hop hR width u v) = legLoad hR width u v := by
  simp [Hop, legLoad, pairLoad]

private theorem pairBits_swap (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u w v : Fin R) :
    pairBits hR u w v (demand width u w) = pairBits hR w u v (demand width w u) := by
  by_cases h : u = w
  · subst w
    rfl
  · rw [pairBits, pairBits, dite_eq_left h, dite_eq_left (Ne.symm h)]
    simp only [demand, ite_eq_right h, ite_eq_right (Ne.symm h), min_comm w u, max_comm w u]
    simp_rw [relay_swap hR h]

/-- The other hop of a transmission, as inspected by its relay `v`. -/
def otherHop (hR : 2 < R) (width : Fin R → Fin R → ℕ) {u v : Fin R}
    (p : Hop hR width u v) : Hop hR width p.1 v :=
  ⟨u, ⟨p.2.val, (pairBits_swap hR width u p.1 v) ▸ p.2.property⟩⟩

variable {Header Pad : Type*}

/-- A physical assignment with one header per unordered block, one bit in
each used hop position, and one bit in each remaining padding position. -/
structure Messages (hR : 2 < R) (width : Fin R → Fin R → ℕ) (Header Pad : Type*) where
  /-- Broadcast prefix on each physical team block. -/
  broadcast : Block R → Header
  /-- One physical value per used leg of a routed transmission. -/
  hop : (u v : Fin R) → Hop hR width u v → Bool
  /-- Remaining physical bits, checked against zero. -/
  padding : Pad → Bool

/-- The source of a bit is specified relative to the increasing order on its
unordered demand pair. Either endpoint can hold a literal to be delivered. -/
def sourceTeam (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) : Fin R :=
  if high (min u w) (max u w) j then max u w else min u w

private theorem source_swap (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) :
    sourceTeam high u w j = sourceTeam high w u j := by simp [sourceTeam, min_comm, max_comm]

private theorem source_endpoint (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) :
    u = sourceTeam high u w j ∨ w = sourceTeam high u w j := by
  rcases le_total u w with h | h <;> unfold sourceTeam <;> split <;> simp [h]

/-- Local validators for a completely assigned contraction term. The argument
`payload lo hi j` is the fixed value of crossing bit or delivery number `j` on
that demand list. The first leg checks it and the relay checks equality. -/
def Checks (hR : 2 < R) (width : Fin R → Fin R → ℕ) (fixedBlock : Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) (m : Messages hR width Header Pad) :
    Prop :=
  LocalBroadcast m.broadcast ∧ m.broadcast fixedBlock = header ∧
  (∀ (u v : Fin R) (p : Hop hR width u v), u = sourceTeam high u p.1 p.2.val →
    m.hop u v p = payload (min u p.1) (max u p.1) p.2.val) ∧
  (∀ (u v : Fin R) (p : Hop hR width u v), m.hop u v p = m.hop p.1 v (otherHop hR width p)) ∧
  (∀ a, m.padding a = false)

/-- Multiplicity one for all physical communications of a fully assigned
expansion term, including deliveries forced by a literal. Taking a constant
zero payload and the unit-branch header gives the unique unit-branch assignment. -/
theorem existsUnique_messages (hR : 2 < R) (width : Fin R → Fin R → ℕ) (fixedBlock : Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) :
    ∃! m : Messages hR width Header Pad, Checks hR width fixedBlock header high payload m := by
  let m : Messages hR width Header Pad := {
    broadcast := fun _ ↦ header
    hop := fun u _ p ↦ payload (min u p.1) (max u p.1) p.2.val
    padding := fun _ ↦ false }
  refine ⟨m, ⟨fun _ _ _ _ _ ↦ rfl, rfl, ?_, ?_, fun _ ↦ rfl⟩, ?_⟩
  · intro u v p _
    rfl
  · intro u v p
    simp [m, otherHop, min_comm, max_comm]
  · intro n hn
    obtain ⟨hb, hf, hs, hr, hp⟩ := hn
    have hprefix : n.broadcast = m.broadcast :=
      funext fun b ↦ (broadcast_eq hb b fixedBlock).trans hf
    have hhop : n.hop = m.hop := by
      funext u v p
      rcases source_endpoint high u p.1 p.2.val with hu | hw
      · exact hs u v p hu
      · have hsource := hw.trans (source_swap high u p.1 p.2.val)
        rw [hr u v p, hs p.1 v (otherHop hR width p) hsource]
        simp [m, otherHop, min_comm, max_comm]
    have hpad : n.padding = m.padding := funext hp
    change Messages.mk n.broadcast n.hop n.padding = Messages.mk m.broadcast m.hop m.padding
    rw [hprefix, hhop, hpad]

end Routing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingSchedule
section
/-!
# Public offsets for the physical round-robin links

The public work in §8.3 must compute the layout from cable lengths without
iterating through all padded wires. A length and a relay's rank determine a
list length by one division. The offset of an individual bit is the sum of
those lengths for earlier partners plus its own quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Number of positions of the form `q * period + start` in `[0, width)`. -/
def strideCount (period start width : ℕ) : ℕ :=
  if width ≤ start then 0 else (width - 1 - start) / period + 1

private theorem lt_strideCount_iff {period start width q : ℕ} (hp : 0 < period) :
    q < strideCount period start width ↔ q * period + start < width := by
  unfold strideCount
  split
  · omega
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
    omega

/-- Increasing index of the intermediate team among the permitted relays. -/
def relayRank {u w v : Fin R} (h : u ≠ w) (hv : v ∈ pool u w) : Fin (R - 2) :=
  ((pool u w).orderIsoOfFin (pool_card h)).symm ⟨v, hv⟩

private theorem relay_eq_iff_rank (hR : 2 < R) {u w v : Fin R} (h : u ≠ w)
    (hv : v ∈ pool u w) (j : ℕ) :
    relay hR h j = v ↔ j % (R - 2) = (relayRank h hv).val := by
  let f := (pool u w).orderIsoOfFin (pool_card h)
  let i : Fin (R - 2) := ⟨j % (R-2), Nat.mod_lt _ (by omega)⟩
  change (f i).val = v ↔ i.val = (f.symm ⟨v,hv⟩).val
  rw [← Fin.ext_iff, OrderIso.eq_symm_apply, Subtype.ext_iff]

/-- Public count of positions, computed from the width, independent of how many
actual bits the list contains. -/
def scheduledLength (u w v : Fin R) (width : ℕ) : ℕ :=
  if h : u ≠ w then
    if hv : v ∈ pool u w then strideCount (R - 2) (relayRank h hv).val width else 0
  else 0

/-- Length of a pair's list and the exact rank of each bit on its assigned
physical leg, both obtained by quotient arithmetic. -/
def ordinalEquiv (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    ↥(pairBits hR u w v width) ≃ Fin (scheduledLength u w v width) := by
  by_cases h : u ≠ w
  · by_cases hv : v ∈ pool u w
    · let t := relayRank h hv
      have hp : 0 < R - 2 := by omega
      have mem (j : ℕ) : j ∈ pairBits hR u w v width ↔ j < width ∧ j % (R-2) = t.val := by
        rw [pairBits, dite_eq_left h, mem_filter, mem_range, relay_eq_iff_rank hR h hv]
      have len : scheduledLength u w v width = strideCount (R-2) t.val width := by
        rw [scheduledLength, dite_eq_left h, dite_eq_left hv]
      refine ⟨fun j ↦ ⟨j.val / (R-2), ?_⟩, fun q ↦ ⟨q.val * (R-2) + t.val, ?_⟩, ?_, ?_⟩
      · obtain ⟨hw, ht⟩ := (mem j.val).1 j.2
        rw [len, lt_strideCount_iff hp, ← ht, Nat.div_add_mod']
        exact hw
      · apply (mem _).2
        refine ⟨(lt_strideCount_iff hp).1 (len ▸ q.isLt), ?_⟩
        simp [Nat.mod_eq_of_lt t.isLt]
      · intro j
        apply Subtype.ext
        change j.val / (R-2) * (R-2) + t.val = j.val
        rw [← ((mem j.val).1 j.2).2, Nat.div_add_mod']
      · intro q
        apply Fin.ext
        change (q.val * (R-2) + t.val) / (R-2) = q.val
        rw [Nat.mul_comm q.val, Nat.mul_add_div hp, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
    · have hempty : pairBits hR u w v width = ∅ := by
        rw [pairBits, dite_eq_left h, filter_eq_empty_iff]
        intro j _ he
        exact hv (he ▸ (pool u w).orderEmbOfFin_mem _ _)
      rw [hempty, scheduledLength, dite_eq_left h, dite_eq_right hv]
      exact Equiv.equivOfIsEmpty _ _
  · rw [pairBits, dite_eq_right h, scheduledLength, dite_eq_right h]
    exact Equiv.equivOfIsEmpty _ _

/-- The scheduled ordinal of a transmitted bit is its quotient by the relay period. -/
theorem ordinalEquiv_val (hR : 2 < R) (u w v : Fin R) (width : ℕ)
    (j : ↥(pairBits hR u w v width)) :
    (ordinalEquiv hR u w v width j).val = j.val / (R - 2) := by
  by_cases h : u ≠ w
  · have he : j.val ∈ pairBits hR u w v width := j.property
    have result (j' : ℕ) (mem : j' ∈ pairBits hR u w v width) : v ∈ pool u w := by
      rw [pairBits, dite_eq_left h] at mem
      exact (mem_filter.mp mem).2 ▸ (pool u w).orderEmbOfFin_mem _ _
    have hm := result j.val he
    simp [ordinalEquiv, h, hm]
  · have he : j.val ∈ pairBits hR u w v width := j.property
    simp [pairBits, h] at he

/-- The width-only public count equals the cardinality of the actual routed bits. -/
theorem scheduledLength_eq (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    scheduledLength u w v width = pairLoad hR u w v width := by
  simpa [pairLoad] using (Fintype.card_congr (ordinalEquiv hR u w v width)).symm

/-- A whole physical leg is indexed by partner prefix sums. The table of list
lengths has just one entry per team. -/
def legEquiv (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    Hop hR width u v ≃ Fin (legLoad hR width u v) :=
  ((Equiv.sigmaCongrRight fun w ↦ ordinalEquiv hR u w v (demand width u w)).trans
    finSigmaFinEquiv).trans (finCongr (Finset.sum_congr rfl fun w _ ↦ scheduledLength_eq hR u w v _))

/-- The team's address calculation scans partner lengths, then adds the bit's
local ordinal. It can compute these lengths without visiting any individual wires. -/
theorem legEquiv_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val =
      (∑ i : Fin p.1.val,
        let w := Fin.castLE p.1.isLt.le i
        scheduledLength u w v (demand width u w)) +
      p.2.val / (R - 2) := by
  rw [← ordinalEquiv_val hR u p.1 v (demand width u p.1) p.2]
  exact finSigmaFinEquiv_apply (n := fun w ↦ scheduledLength u w v (demand width u w))
    ⟨p.1, ordinalEquiv hR u p.1 v _ p.2⟩

end Routing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingOffsets
section
/-!
# Constant-cost queries of the public routing schedule

A relay number is obtained by skipping the two ordered endpoints. Its rank is
obtained by undoing those skips. These formulas use comparisons and unit
increments in place of a search through the relay pool. Prefix sums can be
tabulated in public work; accessing an individual routed bit then needs one
table lookup, one quotient and one addition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Insert one missing team number in an increasing enumeration. -/
def skip (missing i : ℕ) : ℕ := if i < missing then i else i + 1

/-- Inverse ordinal on all teams other than the missing one. -/
def unskip (missing i : ℕ) : ℕ := if i ≤ missing then i else i - 1

private theorem unskip_skip (m i : ℕ) : unskip m (skip m i) = i := by
  unfold skip unskip
  split_ifs <;> omega

private theorem skip_strictMono (m : ℕ) : StrictMono (skip m) := by
  intro a b hab
  unfold skip
  split_ifs <;> omega

/-- Evaluate a relay ordinal without constructing the pool as a list. -/
def skipEnds (u w : Fin R) (i : Fin (R - 2)) : Fin R :=
  ⟨skip (max u w).val (skip (min u w).val i.val), by
    have hi := i.isLt
    unfold skip
    split_ifs <;> omega⟩

private theorem skipEnds_eq {u w : Fin R} (h : u ≠ w) :
    skipEnds u w = (pool u w).orderEmbOfFin (pool_card h) := by
  apply orderEmbOfFin_unique
  · intro i
    have avoid {a b : ℕ} (hab : a < b) (j : ℕ) :
        skip b (skip a j) ≠ a ∧ skip b (skip a j) ≠ b := by
      unfold skip
      split_ifs <;> omega
    have tofin (v : Fin R) : skipEnds u w i ≠ v ↔ (skipEnds u w i).val ≠ v.val :=
      not_congr Fin.ext_iff
    simp only [pool, mem_erase, mem_univ, and_true]
    rw [tofin w, tofin u]
    change skip _ (skip _ _) ≠ w.val ∧ skip _ (skip _ _) ≠ u.val
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact (avoid hlt i.val).symm
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact avoid hgt i.val
  · intro i j hij
    exact skip_strictMono _ (skip_strictMono _ hij)

/-- Only one modulo and two comparisons with the endpoints are needed to
choose the intermediate team of a particular wire bit. -/
theorem relay_formula (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    (relay hR h j).val = skip (max u w).val (skip (min u w).val (j % (R-2))) := by
  unfold relay
  rw [← skipEnds_eq h]
  rfl

/-- The opposite direction for the public schedule uses two comparisons and
at most two subtractions to find the ordinal of a particular relay. -/
theorem relayRank_formula {u w v : Fin R} (h : u ≠ w) (hv : v ∈ pool u w) :
    (relayRank h hv).val = unskip (min u w).val (unskip (max u w).val v.val) := by
  have hx : (pool u w).orderEmbOfFin (pool_card h) (relayRank h hv) = v := by
    change (((pool u w).orderIsoOfFin (pool_card h)) (((pool u w).orderIsoOfFin (pool_card h)).symm
      ⟨v, hv⟩)).val = v
    rw [OrderIso.apply_symm_apply]
  rw [← skipEnds_eq h] at hx
  have he := congrArg Fin.val hx
  change skip _ (skip _ (relayRank h hv).val) = v.val at he
  rw [← he, unskip_skip, unskip_skip]

/-- The public interval length uses a constant number of word operations,
regardless of the number of wires in this pair. -/
theorem scheduledLength_formula (u w v : Fin R) (width : ℕ) :
    scheduledLength u w v width =
      if u ≠ w ∧ v ≠ u ∧ v ≠ w then
        strideCount (R - 2) (unskip (min u w).val (unskip (max u w).val v.val)) width
      else 0 := by
  by_cases h : u ≠ w
  · by_cases hv : v ∈ pool u w
    · have ends : v ≠ u ∧ v ≠ w := by simpa [pool, and_comm] using hv
      rw [scheduledLength, dite_eq_left h, dite_eq_left hv, relayRank_formula h hv,
        ite_eq_left ⟨h, ends⟩]
    · have ends : ¬ (u ≠ w ∧ v ≠ u ∧ v ≠ w) := fun x ↦ hv (by simpa [pool, and_comm] using x.2)
      rw [scheduledLength, dite_eq_left h, dite_eq_right hv, ite_eq_right ends]
  · simp [scheduledLength, h]

/-- The tabulated base of the demand interval for `w` in one direction of a
physical block. There is one table entry per ordered triple of teams. -/
def baseOffset (width : Fin R → Fin R → ℕ) (u v w : Fin R) : ℕ :=
  ∑ i : Fin w.val, let y := Fin.castLE w.isLt.le i
    scheduledLength u y v (demand width u y)

/-- The table is computed successively in partner order. One new length and
one addition produce each next entry; previous entries are reused. -/
theorem baseOffset_next (width : Fin R → Fin R → ℕ) (u v : Fin R) (j : ℕ) (hj : j+1 < R) :
    let w : Fin R := ⟨j, by omega⟩
    baseOffset width u v ⟨j + 1, hj⟩ =
      baseOffset width u v w + scheduledLength u w v (demand width u w) := by
  dsimp only [baseOffset]
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Once the base table is stored, an individual wire does not scan other
wires or other teams to obtain its position. -/
theorem lookup_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val = baseOffset width u v p.1 + p.2.val / (R - 2) :=
  legEquiv_address hR width u v p

/-- A public table with all directions and partners has exactly cubic size. -/
theorem baseTable_size (R : ℕ) : Fintype.card (Fin R × Fin R × Fin R) = R ^ 3 := by
  simp [pow_succ, mul_assoc]

end Routing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochTangent
section
/-!
# Placing tangent-plane configurations in the hyperbolic host

In spatial coordinates on the unit hyperboloid, the map from a Euclidean
plane to the hyperbolic plane is nonexpanding. A point at Euclidean radius
`s` lies at hyperbolic distance `arsinh s` along the prescribed unit-speed
geodesic. The difference is uniformly small relative to `s` at small
scales, and can be charged to the terminal hooks in Section 6.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped UpperHalfPlane Topology
open Real Filter

/-- The time coordinate over a point in the spatial plane of the hyperboloid. -/
noncomputable def timeCoord (v : ℂ) : ℝ := Real.sqrt (1 + v.re ^ 2 + v.im ^ 2)

private theorem timeCoord_sq (v : ℂ) : timeCoord v ^ 2 = 1 + v.re ^ 2 + v.im ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem timeCoord_sub_im_pos (v : ℂ) : 0 < timeCoord v - v.im := by
  have h := timeCoord_sq v
  have ht : 0 ≤ timeCoord v := Real.sqrt_nonneg _
  by_contra! hle
  have hsq := pow_le_pow_left₀ ht (show timeCoord v ≤ v.im by linarith) 2
  nlinarith only [h, hsq, sq_nonneg v.re]

/-- Spatial hyperboloid coordinates, expressed in Mathlib's upper half-plane. -/
noncomputable def tangentChart (v : ℂ) : UpperHalfPlane :=
  ⟨⟨v.re / (timeCoord v - v.im), 1 / (timeCoord v - v.im)⟩,
    one_div_pos.mpr (timeCoord_sub_im_pos v)⟩

/-- Hyperbolic cosine distance in spatial hyperboloid coordinates. -/
theorem cosh_dist_tangentChart (v w : ℂ) :
    cosh (dist (tangentChart v) (tangentChart w)) =
      timeCoord v * timeCoord w - v.re * w.re - v.im * w.im := by
  let p := timeCoord v - v.im
  let q := timeCoord w - w.im
  have hp : p ≠ 0 := (timeCoord_sub_im_pos v).ne'
  have hq : q ≠ 0 := (timeCoord_sub_im_pos w).ne'
  have h1 : v.re ^ 2 + 1 = p * (timeCoord v + v.im) := by
    dsimp [p]; nlinarith only [timeCoord_sq v]
  have h2 : w.re ^ 2 + 1 = q * (timeCoord w + w.im) := by
    dsimp [q]; nlinarith only [timeCoord_sq w]
  rw [UpperHalfPlane.cosh_dist']
  change ((v.re / p - w.re / q)^2 + (1/p)^2 + (1/q)^2) /
      (2 * (1/p) * (1/q)) = _
  field_simp
  calc
    _ = (v.re^2 + 1) * q^2 + (w.re^2 + 1) * p^2 - 2 * v.re * w.re * p * q := by ring
    _ = _ := by rw [h1, h2]; dsimp [p, q]; ring

private theorem one_add_half_sq_le_cosh {s : ℝ} (hs : 0 ≤ s) :
    1 + s ^ 2 / 2 ≤ Real.cosh s := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ s / 2 by positivity)
  have hsinh := pow_le_pow_left₀ (show 0 ≤ s / 2 by positivity) h 2
  rw [show s = 2 * (s / 2) by ring, Real.cosh_two_mul, Real.cosh_sq']
  nlinarith only [hsinh]

/-- Sending any two gadget vertices to their hyperboloid lifts cannot increase
the length of their connecting wire. -/
theorem dist_tangentChart_le (v w : ℂ) : dist (tangentChart v) (tangentChart w) ≤ dist v w := by
  have h1 := one_add_half_sq_le_cosh (dist_nonneg (x := tangentChart v) (y := tangentChart w))
  rw [cosh_dist_tangentChart] at h1
  have h2 : dist v w ^ 2 = (v.re - w.re)^2 + (v.im - w.im)^2 := by
    rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  nlinarith only [h1, h2, timeCoord_sq v, timeCoord_sq w,
    sq_nonneg (timeCoord v - timeCoord w), dist_nonneg (x := v) (y := w),
    dist_nonneg (x := tangentChart v) (y := tangentChart w)]

/-- The geodesic through the center in the spatial direction `u`. -/
noncomputable def tangentLine (u : ℂ) (s : ℝ) : UpperHalfPlane :=
  tangentChart (Real.sinh s • u)

private theorem timeCoord_smul (u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    timeCoord (Real.sinh s • u) = Real.cosh s := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have h := timeCoord_sq (Real.sinh s • u)
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
  have hr : (u.re)^2 + (u.im)^2 = 1 := by nlinarith only [hnorm]
  rw [mul_pow, mul_pow, add_assoc 1, ← mul_add, hr, mul_one] at h
  have hpos : 0 ≤ timeCoord (Real.sinh s • u) := Real.sqrt_nonneg _
  exact (sq_eq_sq₀ hpos (Real.cosh_pos _).le).mp (h.trans (Real.cosh_sq' s).symm)

/-- The whole signed radial line is a unit-speed geodesic for the upper
half-plane metric. Both orientations of a crossing use this same line. -/
theorem dist_tangentLine (u : ℂ) (hu : ‖u‖ = 1) (r s : ℝ) :
    dist (tangentLine u r) (tangentLine u s) = |r - s| := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have hr : u.re^2 + u.im^2 = 1 := by nlinarith only [hnorm]
  have hc : cosh (dist (tangentLine u r) (tangentLine u s)) = cosh (r - s) := by
    rw [tangentLine, tangentLine, cosh_dist_tangentChart, timeCoord_smul u hu,
      timeCoord_smul u hu, Real.cosh_sub]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination -Real.sinh r * Real.sinh s * hr
  apply le_antisymm
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.le
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.ge

/-- A gadget terminal with Euclidean spatial radius `s` and the unit-speed
geodesic terminal of radius `s` are exactly this far apart. -/
theorem tangentChart_hook (u : ℂ) (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist (tangentChart (s • u)) (tangentLine u s) = s - Real.arsinh s := by
  have hle : Real.arsinh s ≤ s := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.mpr hs
  rw [show tangentChart (s • u) = tangentLine u (Real.arsinh s) by simp [tangentLine],
    dist_tangentLine u hu, abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

/-- Any prescribed relative terminal hook allowance works throughout a
sufficiently small ball, independently of the tangent direction. -/
theorem uniform_tangent_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ u : ℂ, ‖u‖ = 1 →
      dist (tangentChart (s • u)) (tangentLine u s) ≤ η * s := by
  have hd : HasDerivAt (fun s : ℝ => s - Real.arsinh s) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).sub (Real.hasDerivAt_arsinh 0)
    simpa [Pi.sub_def] using h
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hev := ht.eventually (gt_mem_nhds hη)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ/2, by positivity, ?_⟩
  intro s hs u hu
  rw [tangentChart_hook u hu hs.1]
  rcases eq_or_lt_of_le hs.1 with h | h
  · simp [← h]
  have hd' : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos h]; linarith [hs.2]
  have he' := he hd' (show s ∈ ({0} : Set ℝ)ᶜ by simpa using h.ne')
  simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using
    (show (s - Real.arsinh s) / s ≤ η by simpa [slope, vsub_eq_sub, smul_eq_mul,
      div_eq_inv_mul] using he'.le) |> (fun hh => (div_le_iff₀ h).mp hh)

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochProduct
section
/-!
# Local crossings in products of hyperbolic planes

The metric is the square root of the sum of squared hyperbolic component
distances. The product chart does not increase any wire cost. At scale
`s` the distance from the image of a terminal to its specified unit-speed
geodesic is at most `η * s` for all directions simultaneously. These facts
let a single sufficiently small radius work for all the direction bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The product of upper half-planes in the paper's Riemannian product metric. -/
abbrev HyperbolicHost (I : Type*) := PiLp 2 fun _ : I => UpperHalfPlane

/-- Spatial tangent coordinates in the product host. -/
noncomputable def productChart (v : PiLp 2 fun _ : I => ℂ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentChart (v i)

/-- Squared product distance is the sum of the squared hyperbolic factor distances. -/
theorem host_dist_sq (v w : HyperbolicHost I) :
    dist v w ^ 2 = ∑ i, dist (v i) (w i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The product chart contracts the lengths of all wires, including internal
control and selector cables of the fixed gadget. -/
theorem productChart_dist_le (v w : PiLp 2 fun _ : I => ℂ) :
    dist (productChart v) (productChart w) ≤ dist v w := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, host_dist_sq, PiLp.dist_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (dist_tangentChart_le (v i) (w i)) 2

/-- The angular direction of a complex vector, with a fixed unit representative at zero. -/
noncomputable def unitDirection (z : ℂ) : ℂ :=
  if z = 0 then 1 else ‖z‖⁻¹ • z

/-- Every angular representative is a unit vector. -/
theorem unitDirection_norm (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · simp [unitDirection, hz]

/-- Restoring the component speed recovers the original tangent vector. -/
theorem norm_smul_unitDirection (z : ℂ) : ‖z‖ • unitDirection z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [unitDirection, hz]

/-- Follow a straight geodesic in each factor at its component speed. -/
noncomputable def productLine (v : PiLp 2 fun _ : I => ℂ) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentLine (unitDirection (v i)) (t * ‖v i‖)

/-- Product geodesic distance is exactly elapsed parameter times tangent speed. -/
theorem dist_productLine (v : PiLp 2 fun _ : I => ℂ) (r s : ℝ) :
    dist (productLine v r) (productLine v s) = |r - s| * ‖v‖ := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [host_dist_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dist (productLine v r i) (productLine v s i) =
      |r * ‖v i‖ - s * ‖v i‖| from dist_tangentLine _ (unitDirection_norm _) _ _,
    ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _), mul_pow]

/-- Uniform terminal hooks for arbitrary unit tangent directions in the full
product, including directions with vanishing components. -/
theorem uniform_product_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ v : PiLp 2 (fun _ : I => ℂ), ‖v‖ ≤ 1 →
      dist (productChart (s • v)) (productLine v s) ≤ η * s := by
  obtain ⟨h, hh, hhook⟩ := uniform_tangent_hooks hη
  refine ⟨h, hh, ?_⟩
  intro s hs v hv
  have hηs := mul_nonneg hη.le hs.1
  rw [← sq_le_sq₀ dist_nonneg hηs, host_dist_sq]
  calc
    _ ≤ ∑ i, ((η*s) * ‖v i‖)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      have hi := (PiLp.norm_apply_le v i).trans hv
      have hrad : s * ‖v i‖ ∈ Set.Icc (0 : ℝ) h :=
        ⟨mul_nonneg hs.1 (norm_nonneg _), (mul_le_of_le_one_right hs.1 hi).trans hs.2⟩
      have hpt : (s * ‖v i‖) • unitDirection (v i) = s • v i := by
        rw [mul_smul, norm_smul_unitDirection]
      change dist (tangentChart (s • v i)) (tangentLine (unitDirection (v i)) (s * ‖v i‖)) ≤ _
      simpa only [hpt, ← mul_assoc] using
        hhook _ hrad _ (unitDirection_norm (v i))
    _ = (η*s)^2 * ‖v‖^2 := by simp_rw [mul_pow, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg (η*s))

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochDirections
section
/-!
# Perpendicular directions in a shortening epoch

The signed coordinate permutations on pages 18–19 of the border-circuit paper act on
the product of real tangent planes indexed by the Boolean cube. The argument works for
any real inner-product space in place of a tangent plane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

noncomputable section

namespace Epoch

/-- Addresses of the `2^D` factors. -/
abbrev Cube (D : ℕ) := Fin D → Bool

/-- Flip one bit of a factor address. -/
def flip {D : ℕ} (i : Fin D) (x : Cube D) : Cube D :=
  fun k => if k = i then !(x k) else x k

@[simp] private theorem flip_twice {D : ℕ} (i : Fin D) (x : Cube D) :
    flip i (flip i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flip, h]

private theorem flip_comm {D : ℕ} (i j : Fin D) (x : Cube D) :
    flip j (flip i x) = flip i (flip j x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

private def flipEquiv {D : ℕ} (i : Fin D) : Equiv.Perm (Cube D) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_twice i
  right_inv := flip_twice i

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The sign is negative precisely when an odd number of earlier bits are set. -/
def prefixSign {D : ℕ} (j : Fin D) (x : Cube D) : ℝ :=
  ∏ k ∈ Finset.Iio j, bitSign (x k)

/-- The accumulated sign squares to one in every component. -/
theorem prefixSign_sq {D : ℕ} (j : Fin D) (x : Cube D) :
    prefixSign j x * prefixSign j x = 1 := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  cases x k <;> simp [bitSign]

private theorem prefixSign_flip {D : ℕ} (i j : Fin D) (x : Cube D) :
    prefixSign j (flip i x) = (if i < j then -1 else 1) * prefixSign j x := by
  unfold prefixSign
  calc
    _ = ∏ k ∈ Finset.Iio j, ((if k = i then -1 else 1) * bitSign (x k)) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        cases hb : x i <;> simp [flip, bitSign, hb]
      · simp [flip, h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

/-- The Euclidean product of all factor spaces. Each factor is a tangent plane in Lemma 6.1. -/
abbrev Direction (D : ℕ) (E : Type*) := PiLp 2 fun _ : Cube D => E

variable {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed permutation `Aᵢ` flips factor bit `i` and multiplies the entire component
by the parity sign of the preceding bits. -/
def signedFlip (i : Fin D) : Direction D E →ₗ[ℝ] Direction D E where
  toFun u := WithLp.toLp 2 fun x => prefixSign i x • u (flip i x)
  map_add' u v := by ext x; simp [smul_add]
  map_smul' r u := by
    ext x
    change prefixSign i x • (r • u (flip i x)) = r • (prefixSign i x • u (flip i x))
    exact smul_comm _ _ _

private theorem signedFlip_apply (i : Fin D) (u : Direction D E) (x : Cube D) :
    signedFlip i u x = prefixSign i x • u (flip i x) := rfl

/-- Each signed coordinate permutation is an involution. -/
theorem signedFlip_involutive (i : Fin D) :
    Function.Involutive (signedFlip i (E := E)) := by
  intro u
  ext x
  simp [signedFlip_apply, prefixSign_flip, smul_smul, prefixSign_sq]

/-- Flipping a bit is self-adjoint for the real product inner product. -/
theorem signedFlip_symmetric (i : Fin D) (u v : Direction D E) :
    inner ℝ (signedFlip i u) v = inner ℝ u (signedFlip i v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [signedFlip_apply, real_inner_smul_left, real_inner_smul_right]
  let f := fun x : Cube D => prefixSign i x * inner ℝ (u x) (v (flip i x))
  calc
    _ = ∑ x, f (flipEquiv i x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [f, flipEquiv, prefixSign_flip]
    _ = _ := Equiv.sum_comp (flipEquiv i) f

/-- Distinct signed flips anticommute. The minus sign arises exactly once,
from the smaller index occurring in the larger index's sign prefix. -/
theorem signedFlip_anticommute {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    signedFlip i (signedFlip j u) = -signedFlip j (signedFlip i u) := by
  ext x
  simp only [signedFlip_apply, PiLp.neg_apply, prefixSign_flip, smul_smul, flip_comm i j x]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt, mul_comm]
  · simp [hgt, not_lt_of_gt hgt, mul_comm]

/-- The images of every direction under distinct signed flips are perpendicular. -/
theorem signedFlip_orthogonal {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    inner ℝ (signedFlip i u) (signedFlip j u) = 0 := by
  have hneg : inner ℝ (signedFlip i u) (signedFlip j u) =
      -inner ℝ (signedFlip i u) (signedFlip j u) := by
    calc
      _ = inner ℝ u (signedFlip i (signedFlip j u)) := signedFlip_symmetric i _ _
      _ = -inner ℝ u (signedFlip j (signedFlip i u)) := by
        rw [signedFlip_anticommute h, inner_neg_right]
      _ = -inner ℝ (signedFlip j u) (signedFlip i u) := by rw [signedFlip_symmetric]
      _ = _ := congrArg Neg.neg (real_inner_comm _ _)
  linarith

/-- A single unit direction supplies all `D` orthonormal directions for the crossing. -/
theorem signedFlip_orthonormal (u : Direction D E) (hu : ‖u‖ = 1) :
    Orthonormal ℝ (fun i : Fin D => signedFlip i u) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, signedFlip_symmetric, signedFlip_involutive i u, real_inner_self_eq_norm_sq, hu]
    norm_num
  · simpa [h] using signedFlip_orthogonal h u

end Epoch

end

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSignedGroup
section
/-!
# The finite group permuting direction bins

A signed coordinate permutation chooses an underlying permutation of factor
addresses and a sign in each factor. These transformations form a finite
group of continuous isometries on the product tangent space, containing
the specific operators `A_j` of the paper.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped Classical

variable {I : Type*} [Fintype I]

private def signed (b : Bool) (z : ℂ) : ℂ := if b then -z else z

private theorem signed_xor (b c : Bool) (z : ℂ) :
    signed b (signed c z) = signed (b ^^ c) z := by cases b <;> cases c <;> simp [signed]

private theorem signed_twice (b : Bool) (z : ℂ) : signed b (signed b z) = z := by
  cases b <;> simp [signed]

/-- Apply a signed permutation to all tangent components. -/
def factorPerm (e : Equiv.Perm I) (s : I → Bool) : Equiv.Perm (PiLp 2 fun _ : I => ℂ) where
  toFun v := WithLp.toLp 2 fun i => signed (s i) (v (e i))
  invFun v := WithLp.toLp 2 fun i => signed (s (e.symm i)) (v (e.symm i))
  left_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]
  right_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]

/-- Permuting factors and negating selected components preserves the product distance. -/
theorem factorPerm_isometry (e : Equiv.Perm I) (s : I → Bool) :
    Isometry (factorPerm e s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  congr 1
  trans ∑ i, dist (x (e i)) (y (e i)) ^ 2
  · apply Finset.sum_congr rfl
    intro i _
    change dist (signed (s i) _) (signed (s i) _) ^ 2 = _
    cases hs : s i <;> simp [signed]
  · exact Equiv.sum_comp e (fun i => dist (x i) (y i)^2)

/-- The subgroup of all signed factor permutations acting on actual tangent
vectors. Identical permutations of the tangent space are identified. -/
def signedFactorGroup (I : Type*) : Subgroup (Equiv.Perm (PiLp 2 fun _ : I => ℂ)) where
  carrier := {f | ∃ e : Equiv.Perm I, ∃ s : I → Bool, f = factorPerm e s}
  one_mem' := ⟨Equiv.refl I, fun _ => false, by ext v i; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e,s,rfl⟩ ⟨f,t,rfl⟩
    refine ⟨e.trans f, fun i => s i ^^ t (e i), ?_⟩
    ext v i
    exact congrArg (fun z : ℂ => z) (signed_xor (s i) (t (e i)) (v (f (e i))))
  inv_mem' := by
    rintro _ ⟨e,s,rfl⟩
    exact ⟨e.symm, fun i => s (e.symm i), Equiv.ext (fun _ => rfl)⟩

/-- The factor group is a finite image of the permutations and Boolean sign lists. -/
instance : Finite (signedFactorGroup I) := by
  let make (es : Equiv.Perm I × (I → Bool)) : signedFactorGroup I :=
    ⟨factorPerm es.1 es.2, ⟨es.1, es.2, rfl⟩⟩
  apply Finite.of_surjective make
  intro g
  obtain ⟨e,s,hs⟩ := g.property
  exact ⟨(e,s), Subtype.ext hs.symm⟩

/-- Every element of the finite factor group acts isometrically. -/
theorem signedFactorGroup_isometry (g : signedFactorGroup I) :
    Isometry (fun x : PiLp 2 (fun _ : I => ℂ) => g • x) := by
  obtain ⟨e,s,hs⟩ := g.property
  change Isometry g.val
  rw [hs]
  exact factorPerm_isometry _ _

instance : ContinuousConstSMul (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ) :=
  ⟨fun g => (signedFactorGroup_isometry g).continuous⟩

/-- Each orthogonalizing operator `A_j` is an element of this finite group. -/
theorem exists_signedFactor_smul {D : ℕ} (j : Fin D) :
    ∃ g : signedFactorGroup (Cube D), ∀ x : Direction D ℂ, g • x = signedFlip j x := by
  classical
  let flipj : Equiv.Perm (Cube D) := {
    toFun := flip j
    invFun := flip j
    left_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h]
    right_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h] }
  let sign (i : Cube D) := decide (prefixSign j i = -1)
  refine ⟨⟨factorPerm flipj sign, ⟨flipj, sign, rfl⟩⟩, ?_⟩
  intro x
  ext1 i
  change signed (sign i) (x (flip j i)) = prefixSign j i • x (flip j i)
  have hsq : (prefixSign j i)^2 = 1 := by
    simpa only [pow_two] using prefixSign_sq j i
  have hor : prefixSign j i = -1 ∨ prefixSign j i = 1 := by
    have hz : (prefixSign j i - 1) * (prefixSign j i + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hz with h | h <;> [right; left] <;> linarith
  rcases hor with h | h <;> norm_num [sign, h, signed]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenCubeEnumeration
section
/-!
# Finite enumeration for product deck samples

The finite-sample theorems for an abstract factor index use classical
decidable equality to enumerate products and permutations. The scope below
selects the same enumeration when specializing those theorems to the actual
Boolean cube. The size of the cube depends on the variable dimension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Cube

/-- Use the equality test of the abstract finite-factor motion theorems when
constructing their product and permutation types over the Boolean cube. -/
@[reducible] noncomputable scoped instance (priority := 2000) classicalDecEq (D : ℕ) : DecidableEq (Cube D) :=
  fun a b => Classical.propDecidable (a = b)

end Epoch.Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochBoundary
section
/-!
# Area of a boundary strip in a hyperbolic polygon

The last motion of Lemma 6.1 rounds each endpoint to its tile site. The
geometric input is that an `r`-neighborhood of finitely many geodesic sides
has area `O(r)`. We bound an actual hyperbolic ball using Mathlib's invariant
area measure `dx dy / y²`, then cover each unit-speed side with balls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Metric MeasureTheory Set
open scoped ENNReal NNReal

private theorem sinh_le_cosh_one_mul {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    sinh r ≤ cosh 1 * r := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Real.sinh) (f' := Real.cosh) (a := 0) (b := 1) (C := cosh 1)
    (fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, abs_of_pos (cosh_pos _)]; exact
      cosh_le_cosh.mpr (by simpa [abs_of_nonneg hx.1] using hx.2.le)) r hr
  simpa [Real.norm_eq_abs, abs_of_nonneg (sinh_nonneg_iff.mpr hr.1)] using h

/-- A uniform quadratic upper bound on the area of an actual hyperbolic ball,
independent of its height in the upper half-plane. -/
theorem hyperbolic_ball_area_le (z : UpperHalfPlane) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    volume (closedBall z r) ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
  let region := ((↑) : UpperHalfPlane → ℂ) '' closedBall z r
  let A := exp 1 / z.im
  have hA : 0 ≤ A := (div_pos (exp_pos _) z.im_pos).le
  have hrad : 0 ≤ z.im * sinh r := mul_nonneg z.im_pos.le (sinh_nonneg_iff.mpr hr.1)
  have hf (x : ℂ) (hx : x ∈ region) :
      (↑((1 / ‖x.im‖₊)^2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (A^2) := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hlog := (UpperHalfPlane.dist_log_im_le w z).trans hw
    rw [Real.dist_eq, abs_le] at hlog
    have hratio : z.im ≤ exp 1 * w.im := by
      rw [← Real.exp_log z.im_pos, ← Real.exp_log w.im_pos, ← exp_add, Real.exp_le_exp]
      linarith [hlog.1, hr.2]
    have hrecip : 1 / w.im ≤ A := (div_le_div_iff₀ w.im_pos z.im_pos).mpr (by simpa using hratio)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change (↑((1 / ‖w.im‖₊)^2 : ℝ≥0) : ℝ) ≤ A^2
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos w.im_pos]
    exact pow_le_pow_left₀ (one_div_nonneg.mpr w.im_pos.le) hrecip 2
  rw [UpperHalfPlane.volume_eq_lintegral]
  calc
    _ ≤ ∫⁻ _ : ℂ in region, ENNReal.ofReal (A^2) :=
      setLIntegral_mono measurable_const hf
    _ = ENNReal.ofReal (A^2) * ENNReal.ofReal (z.im * sinh r)^2 * NNReal.pi := by
      simp [region, UpperHalfPlane.image_coe_closedBall, mul_assoc]
    _ = ENNReal.ofReal ((exp 1 * sinh r)^2 * Real.pi) := by
      rw [← ENNReal.ofReal_pow hrad, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [A]
      rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ z.im_ne_zero]
    _ ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (mul_nonneg (exp_pos 1).le (sinh_nonneg_iff.mpr hr.1))
        (mul_le_mul_of_nonneg_left (sinh_le_cosh_one_mul hr) (exp_pos 1).le) 2
      convert mul_le_mul_of_nonneg_right h Real.pi_pos.le using 1
      ring

/-- Points within distance `r` of some point on a parametrized side. -/
def sideStrip (γ : ℝ → UpperHalfPlane) (L r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ t ∈ Icc (0 : ℝ) L, dist z (γ t) ≤ r}

/-- A side of length `L` needs at most `⌊L/r⌋ + 1` radius-`2r` balls to
cover its radius-`r` strip. The total area is linear in `r`. -/
theorem sideStrip_area_le (γ : ℝ → UpperHalfPlane) (hγ : LipschitzWith 1 γ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (sideStrip γ L r) ≤
      ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L+1) * r) := by
  let K := ⌊L / r⌋₊ + 1
  let ballAt (i : Fin K) := closedBall (γ ((i : ℕ) * r)) (2*r)
  have hc : sideStrip γ L r ⊆ ⋃ i : Fin K, ballAt i := by
    intro z hz
    obtain ⟨t, ht, hd⟩ := hz
    let k := ⌊t / r⌋₊
    have hk : k < K := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hr.le))
    refine mem_iUnion.mpr ⟨⟨k,hk⟩, ?_⟩
    have hlo : (k : ℝ) * r ≤ t :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ht.1 hr.le))
    have hup := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t / r))
    have hdγ := hγ.dist_le_mul t ((k : ℝ) * r)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)] at hdγ
    change dist z (γ ((k : ℝ)*r)) ≤ 2*r
    linarith only [dist_triangle z (γ t) (γ ((k : ℝ)*r)), hd, hdγ, hup]
  let C := (exp 1 * cosh 1)^2 * Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (i : Fin K) : volume (ballAt i) ≤ ENNReal.ofReal (C * (2*r)^2) :=
    hyperbolic_ball_area_le _ ⟨by positivity,hr1⟩
  have hK : (K : ℝ) * r ≤ L + r := by
    have h := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hL hr.le))
    dsimp [K]
    push_cast
    linarith
  calc
    _ ≤ volume (⋃ i : Fin K, ballAt i) := measure_mono hc
    _ ≤ ∑ i, volume (ballAt i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (C * (2*r)^2) := Finset.sum_le_sum fun i _ => hb i
    _ = ENNReal.ofReal ((K : ℝ) * (C * (2*r)^2)) := by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hprod := mul_le_mul_of_nonneg_right (hK.trans (show L+r ≤ L+1 by linarith))
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC) hr.le)
      dsimp [C] at hprod ⊢
      linarith only [hprod]

/-- The full strip around finitely many geodesic sides of a polygon has
the same linear bound, with the sum of the side constants. -/
theorem polygonStrip_area_le {E : Type*} [Fintype E] (γ : E → ℝ → UpperHalfPlane)
    (L : E → ℝ) (hγ : ∀ e, LipschitzWith 1 (γ e)) (hL : ∀ e, 0 ≤ L e)
    {r : ℝ} (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (⋃ e, sideStrip (γ e) (L e) r) ≤
      ENNReal.ofReal ((∑ e, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1)) * r) := by
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ e, ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1) * r) :=
      Finset.sum_le_sum fun e _ => sideStrip_area_le _ (hγ e) (hL e) hr hr1
    _ = _ := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun e _ => by have := hL e; positivity

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochBisectors
section
/-!
# Turning hyperbolic bisectors into finite geodesic sides

A hyperbolic bisector in the half-plane is vertical or a Euclidean
semicircle centered on the real axis. Both have explicit unit-speed
parametrizations. On a compact lifted tile the inverse parameter is
bounded, so only a finite-length portion of each line is needed in
the boundary strip estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Set Metric

private theorem bounded_parameter {K : Set UpperHalfPlane} (hK : IsCompact K)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) :
    ∃ T ≥ 0, ∀ z ∈ K, |t z| ≤ T := by
  obtain ⟨T,hT⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp (hK.image ht).isBounded
  refine ⟨max T 0, le_max_right _ _, ?_⟩
  intro z hz
  have hh := hT (mem_image_of_mem t hz)
  exact (show |t z| ≤ T by simpa [mem_closedBall, Real.dist_eq] using hh).trans (le_max_left _ _)

private theorem bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    {Γ : ℝ → UpperHalfPlane} (hΓ : Isometry Γ)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) (bisector : Set UpperHalfPlane)
    (h : ∀ z ∈ bisector, Γ (t z) = z) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K ∩ bisector, ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  obtain ⟨T,hT,hbound⟩ := bounded_parameter hK t ht
  let γ (s : ℝ) := Γ (s-T)
  refine ⟨2*T, by positivity, γ, Isometry.of_dist_eq (fun x y => ?_), ?_⟩
  · simp only [γ, hΓ.dist_eq, Real.dist_eq]
    congr 1
    ring
  · intro z hz
    obtain ⟨ha,hb⟩ := abs_le.mp (hbound z hz.1)
    exact ⟨t z+T, ⟨by linarith, by linarith⟩, by simp [γ, h z hz.2]⟩

/-- The compact part of any vertical bisector lies on a bounded unit-speed side. -/
theorem vertical_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K) (a : ℝ) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, z.re = a → ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := UpperHalfPlane.mk ⟨a, Real.exp t⟩ (exp_pos t)
  let t (z : UpperHalfPlane) := log z.im
  have hΓ : Isometry Γ := UpperHalfPlane.isometry_vertical_line _
  have ht : Continuous t := UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero)
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | z.re = a}
    (fun z hz => UpperHalfPlane.ext_re_im hz.symm (Real.exp_log z.im_pos))
  exact ⟨L,hL,γ,hi,fun z hz he => h z ⟨hz,he⟩⟩

/-- The spatial x-axis of the hyperboloid maps to the Euclidean unit
semicircle, at unit hyperbolic speed. -/
private theorem unit_semicircle (t : ℝ) :
    (tangentLine 1 t).re = Real.sinh t / Real.cosh t ∧
    (tangentLine 1 t).im = 1 / Real.cosh t := by
  have hv : Real.sinh t • (1 : ℂ) = ((Real.sinh t : ℝ) : ℂ) := by
    rw [Complex.real_smul, mul_one]
  have h : timeCoord (((Real.sinh t : ℝ) : ℂ)) = cosh t := by
    rw [timeCoord, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, add_zero,
      ← Real.cosh_sq', Real.sqrt_sq (cosh_pos _).le]
  change ((Real.sinh t • (1:ℂ)).re / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _) ∧
    (1 / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _)
  rw [hv, h, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  exact ⟨rfl,rfl⟩

/-- The compact part of any Euclidean semicircle centered on the real axis
lies on a bounded unit-speed hyperbolic side. -/
theorem semicircle_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    (a R : ℝ) (hR : 0 < R) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, (z.re-a)^2 + z.im^2 = R^2 →
        ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := a +ᵥ ((⟨R,hR⟩ : {r : ℝ // 0 < r}) • tangentLine 1 t)
  let t (z : UpperHalfPlane) := Real.arsinh ((z.re-a)/z.im)
  have hg : Isometry (tangentLine 1) :=
    Isometry.of_dist_eq fun u v => dist_tangentLine _ (by simp) u v
  have hΓ : Isometry Γ :=
    (UpperHalfPlane.isometry_real_vadd a).comp ((UpperHalfPlane.isometry_pos_mul _).comp hg)
  have ht : Continuous t := Real.continuous_arsinh.comp
    ((UpperHalfPlane.continuous_re.sub continuous_const).div UpperHalfPlane.continuous_im
      (fun z => z.im_ne_zero))
  have he (z : UpperHalfPlane) (hz : (z.re-a)^2 + z.im^2 = R^2) : Γ (t z) = z := by
    have hc : Real.cosh (t z) = R / z.im := by
      dsimp [t]
      rw [cosh_arsinh]
      apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos hR z.im_pos).le).mp
      rw [sq_sqrt (by positivity)]
      field_simp
      linarith only [hz]
    have hs : Real.sinh (t z) = (z.re-a)/z.im := by simp [t]
    apply UpperHalfPlane.ext_re_im
    · simp only [Γ, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re, (unit_semicircle (t z)).1, hc, hs]
      field_simp
      ring
    · simp only [Γ, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im, (unit_semicircle (t z)).2, hc]
      field_simp
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | (z.re-a)^2 + z.im^2 = R^2} he
  exact ⟨L,hL,γ,hi,fun z hz e => h z ⟨hz,e⟩⟩

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochMatching
section
/-!
# Matching direction bins in a shortening epoch

In Lemma 6.1, page 19, the permutations of bin addresses preserve segment length.
At seed `b` we use the smallest width among the bins `A j b`. Integer pooling
divides each count by the number of directions, then groups the resulting pool
into blocks of the given width. The estimates here include both losses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {ι β : Type*} [Fintype ι] [Nonempty ι] [Fintype β]

/-- The smallest count among the directions of one seed bin. -/
noncomputable def leastCount {R : Type*} [LinearOrder R] (f : ι → R) : R :=
  (univ.image f).min' (univ_nonempty.image f)

private theorem leastCount_le {R : Type*} [LinearOrder R] (f : ι → R) (i : ι) :
    leastCount f ≤ f i :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

private theorem leastCount_attained {R : Type*} [LinearOrder R] (f : ι → R) :
    ∃ i, f i = leastCount f := by
  classical
  obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem _ (univ_nonempty.image f))
  exact ⟨i, hi⟩

private theorem leastCount_comp {R S : Type*} [LinearOrder R] [LinearOrder S]
    (f : ι → R) {g : R → S} (hg : Monotone g) :
    leastCount (g ∘ f) = g (leastCount f) := by
  obtain ⟨i, hi⟩ := leastCount_attained f
  obtain ⟨j, hj⟩ := leastCount_attained (g ∘ f)
  apply le_antisymm
  · simpa [Function.comp_apply, hi] using leastCount_le (g ∘ f) i
  · rw [← hj]
    exact hg (leastCount_le f j)

private theorem leastCount_sub_le (x y : ι → ℝ) :
    leastCount x - leastCount y ≤ ∑ i, |x i - y i| := by
  obtain ⟨j, hj⟩ := leastCount_attained y
  calc
    leastCount x - leastCount y ≤ x j - y j := by rw [← hj]; gcongr; exact leastCount_le _ _
    _ ≤ |x j - y j| := le_abs_self _
    _ ≤ ∑ i, |x i - y i| := single_le_sum (fun i _ => abs_nonneg (x i - y i)) (mem_univ j)

/-- The matched length before rounding. Dividing every bin into pools cancels
the number of matched directions at each seed. -/
noncomputable def matchedLength (A : ι → Equiv.Perm β) (length x : β → ℝ) : ℝ :=
  ∑ b, length b * leastCount (fun j => x (A j b))

/-- Dividing the combined counts by the number of packs divides the matched length
by the same factor. -/
theorem matchedLength_div (A : ι → Equiv.Perm β) (length x : β → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    matchedLength A length (fun b => x b / K) = matchedLength A length x / K := by
  unfold matchedLength
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro b _
  rw [mul_div_assoc]
  congr 1
  exact leastCount_comp (fun j => x (A j b)) (g := fun r => r / K)
    (fun _ _ h => div_le_div_of_nonneg_right h hK)

/-- For invariant ideal counts the whole mean length is matched. -/
theorem matchedLength_invariant (A : ι → Equiv.Perm β) (length x : β → ℝ)
    (hx : ∀ j b, x (A j b) = x b) :
    matchedLength A length x = ∑ b, length b * x b := by
  apply sum_congr rfl
  intro b _
  obtain ⟨j, hj⟩ := leastCount_attained (fun j => x (A j b))
  rw [← hj, hx]

/-- The weighted Lipschitz estimate used to pass from ideal to actual motions. -/
theorem matchedLength_lipschitz (A : ι → Equiv.Perm β) (length x y : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b) :
    |matchedLength A length x - matchedLength A length y| ≤
      Fintype.card ι * ∑ b, length b * |x b - y b| := by
  classical
  have hmin (b : β) :
      |leastCount (fun j => x (A j b)) - leastCount (fun j => y (A j b))| ≤
        ∑ j, |x (A j b) - y (A j b)| := by
    rw [abs_le]
    constructor
    · have h := leastCount_sub_le (fun j => y (A j b)) (fun j => x (A j b))
      simp_rw [abs_sub_comm (y _) (x _)] at h
      linarith
    · exact leastCount_sub_le _ _
  unfold matchedLength
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b, |length b * leastCount (fun j => x (A j b)) -
        length b * leastCount (fun j => y (A j b))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, length b * ∑ j, |x (A j b) - y (A j b)| := by
      apply sum_le_sum
      intro b _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hpos b)]
      exact mul_le_mul_of_nonneg_left (hmin b) (hpos b)
    _ = ∑ j, ∑ b, length (A j b) * |x (A j b) - y (A j b)| := by
      simp_rw [mul_sum, hpres]
      rw [sum_comm]
    _ = _ := by
      simp_rw [Equiv.sum_comp (A _) (fun b => length b * |x b - y b|)]
      simp

/-- A half-length lower bound for an actual mean near the invariant ideal mean. -/
theorem half_length_le_matchedLength (A : ι → Equiv.Perm β) (length actual ideal : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b)
    (hinv : ∀ j b, ideal (A j b) = ideal b)
    (herr : Fintype.card ι * ∑ b, length b * |actual b - ideal b| ≤
      (∑ b, length b * ideal b) / 2) :
    (∑ b, length b * ideal b) / 2 ≤ matchedLength A length actual := by
  have h := matchedLength_lipschitz A length actual ideal hpos hpres
  rw [matchedLength_invariant A length ideal hinv, abs_le] at h
  linarith [h.1]

/-- Matched bits at a seed after forming the direction pools and rounding the
common pool down to a whole number of width-`m` blocks. -/
noncomputable def pooledBits (m : ℕ) (x : ι → ℕ) : ℕ :=
  Fintype.card ι * (m * (leastCount (fun j => x j / Fintype.card ι) / m))

/-- The exact loss from pooling and block rounding is a single remainder. -/
theorem pooledBits_add_mod (m : ℕ) (x : ι → ℕ) :
    pooledBits m x + leastCount x % (Fintype.card ι * m) = leastCount x := by
  let d := Fintype.card ι
  have hdiv : leastCount (fun j => x j / d) = leastCount x / d :=
    leastCount_comp x (g := fun n => n / d) (fun _ _ h => Nat.div_le_div_right h)
  change d * (m * (leastCount (fun j => x j / d) / m)) + _ = _
  rw [hdiv, Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_comm, Nat.div_add_mod']

/-- The total weighted loss is at most one `D * m` block per seed address. -/
theorem pooledLength_loss_le (A : ι → Equiv.Perm β) (length : β → ℝ)
    (counts : β → ℕ) {m : ℕ} (hm : 0 < m) (hpos : ∀ b, 0 ≤ length b) :
    matchedLength A length (fun b => counts b) -
        ∑ b, length b * pooledBits m (fun j => counts (A j b)) ≤
      ∑ b, length b * (Fintype.card ι * m : ℕ) := by
  unfold matchedLength
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hpos b)
  let x : ι → ℕ := fun j => counts (A j b)
  have hmin : leastCount (fun j => (x j : ℝ)) = ((leastCount x : ℕ) : ℝ) :=
    leastCount_comp x (g := fun n => (n : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  change leastCount (fun j => (x j : ℝ)) - (pooledBits m x : ℝ) ≤ _
  rw [hmin, sub_le_iff_le_add]
  have h := pooledBits_add_mod m x
  have hr := Nat.mod_lt (leastCount x) (Nat.mul_pos (Fintype.card_pos (α := ι)) hm)
  exact_mod_cast (show leastCount x ≤ Fintype.card ι * m + pooledBits m x by omega)

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochMixingError
section
/-!
# From finite-motion errors on individual segments to matched mean length

The finite motion table approximates the ideal bin law separately for each
original segment. A bin retains that segment's length. Hence the weighted
total variation of the count vector is bounded by the sum of the individual
variation errors times their respective widths and lengths. No independence
among segments within a pack is used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {W B J : Type*} [Fintype W] [Fintype B] [Fintype J] [Nonempty J]

/-- Expected bin counts for a finite set of weighted segments. -/
noncomputable def binCounts (width : W → ℝ) (law : W → B → ℝ) (b : B) : ℝ :=
  ∑ w, width w * law w b

/-- The weighted variation of the whole-pack means is at most the sum of
the single-segment variations. -/
theorem binCounts_variation (width wireLength : W → ℝ) (binLength : B → ℝ)
    (p q : W → B → ℝ) {δ : ℝ} (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w)
    (hb : ∀ b, 0 ≤ binLength b)
    (hsupp : ∀ w b, p w b ≠ q w b → binLength b = wireLength w)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ δ) :
    ∑ b, binLength b * |binCounts width p b - binCounts width q b| ≤
      δ * ∑ w, width w * wireLength w := by
  have hbin (b : B) : |binCounts width p b - binCounts width q b| ≤
      ∑ w, width w * |p w b - q w b| := by
    simp only [binCounts, ← sum_sub_distrib, ← mul_sub]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun w _ => by
      rw [abs_mul, abs_of_nonneg (hw w)]))
  calc
    _ ≤ ∑ b, binLength b * ∑ w, width w * |p w b - q w b| :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbin b) (hb b)
    _ = ∑ w, width w * wireLength w * ∑ b, |p w b - q w b| := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro b _
      by_cases he : p w b = q w b
      · simp [he]
      · rw [hsupp w b he]; ring
    _ ≤ ∑ w, width w * wireLength w * δ := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hclose w) (mul_nonneg (hw w) (hl w))
    _ = _ := by rw [← sum_mul, mul_comm]

/-- Full weighted mean length is preserved when the law for each segment
is supported on bins of its own length. -/
theorem binCounts_length (width wireLength : W → ℝ) (binLength : B → ℝ)
    (q : W → B → ℝ) (hprob : ∀ w, ∑ b, q w b = 1)
    (hsupp : ∀ w b, q w b ≠ 0 → binLength b = wireLength w) :
    ∑ b, binLength b * binCounts width q b = ∑ w, width w * wireLength w := by
  simp_rw [binCounts, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  calc
    _ = ∑ b, (width w * wireLength w) * q w b := by
      apply sum_congr rfl
      intro b _
      by_cases h : q w b = 0
      · simp [h]
      · rw [hsupp w b h]; ring
    _ = _ := by rw [← mul_sum, hprob, mul_one]

/-- If every finite motion law approximates the invariant ideal law to
variation at most `1/(2D)`, at least half the full mean bit length is matched. -/
theorem half_mean_length_of_wire_mixing (A : J → Equiv.Perm B)
    (width wireLength : W → ℝ) (binLength : B → ℝ) (p q : W → B → ℝ)
    (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w) (hb : ∀ b, 0 ≤ binLength b)
    (hlen : ∀ j b, binLength (A j b) = binLength b) (hprob : ∀ w, ∑ b, q w b = 1)
    (hp : ∀ w b, p w b ≠ 0 → binLength b = wireLength w)
    (hq : ∀ w b, q w b ≠ 0 → binLength b = wireLength w)
    (hinv : ∀ w j b, q w (A j b) = q w b)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ 1 / (2 * Fintype.card J)) :
    (∑ w, width w * wireLength w) / 2 ≤ matchedLength A binLength (binCounts width p) := by
  rw [← binCounts_length width wireLength binLength q hprob hq]
  apply half_length_le_matchedLength A binLength _ (binCounts width q) hb hlen
  · intro j b
    simp [binCounts, hinv]
  · have hsupport (w : W) (b : B) (hne : p w b ≠ q w b) : binLength b = wireLength w := by
      by_cases he : p w b = 0
      · exact hq w b (fun h => hne (he.trans h.symm))
      · exact hp w b he
    have hvar := binCounts_variation width wireLength binLength p q hw hl hb hsupport hclose
    have hmul := mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    rw [binCounts_length width wireLength binLength q hprob hq]
    apply hmul.trans_eq
    have hD : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedIntervalsPools
section
/-!
# Consecutive pools and matched prefixes

There is one prefix and one remainder in each pool. The final tail receives
a separate label. Membership is specified by half-open integer intervals,
including when some intervals have zero width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open scoped Classical

variable {D : ℕ}

/-- Prefix and residue labels in the direction pools, with a final unpooled tail. -/
abbrev Band (D : ℕ) := Option (Fin D × Bool)

private def start (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then 0 else take z.1

private def stop (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then take z.1 else p

private def inside (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) (k : ℕ) : Prop :=
  start p take z ≤ k ∧ k < stop p take z

/-- Label the global ordinal by its pool and whether it lies in that pool's matched prefix. -/
noncomputable def poolLabel (p : ℕ) (take : Fin D → ℕ) (k : ℕ) : Band D :=
  if h : ∃ z, inside p take z k then some h.choose else none

private theorem bounds {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) : z.1.val * p ≤ k ∧ k < (z.1.val + 1) * p := by
  rcases z with ⟨i,b⟩
  cases b <;> simp [inside, start, stop, Nat.add_mul] at hz ⊢ <;> grind

private theorem unique {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z y : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) (hy : inside p take y k) : z = y := by
  have ha := bounds h hz
  have hb := bounds h hy
  have hj : z.1 = y.1 := by
    apply Fin.ext
    rcases lt_trichotomy z.1.val y.1.val with hlt | he | hlt
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans hb.1)) ha.2)
    · exact he
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans ha.1)) hb.2)
  rcases z with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  change i = j at hj
  subst j
  cases b <;> cases c <;> simp_all [inside, start, stop] <;> omega

private theorem label_iff {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (z : Fin D × Bool)
    (k : ℕ) : poolLabel p take k = some z ↔ inside p take z k := by
  unfold poolLabel
  split
  next he =>
    simp only [Option.some.injEq]
    constructor
    · intro hz; rw [← hz]; exact he.choose_spec
    · exact fun hz => unique h he.choose_spec hz
  next he =>
    exact iff_of_false (by simp) (fun hz => he ⟨z,hz⟩)

/-- The prefix of direction `i` consists of precisely its first `take i` pooled bits. -/
theorem poolLabel_prefix {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,true) ↔ i.val * p ≤ k ∧ k < i.val * p + take i := by
  simpa [inside, start, stop] using label_iff h (i,true) k

/-- Every part of a pool after its matched prefix belongs to its residual band. -/
theorem poolLabel_residual {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,false) ↔ i.val * p + take i ≤ k ∧
      k < (i.val + 1) * p := by
  simpa [inside, start, stop, Nat.add_mul] using label_iff h (i,false) k

/-- The tail begins just after the last direction pool. -/
theorem poolLabel_tail {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (k : ℕ) :
    poolLabel p take k = none ↔ D * p ≤ k := by
  constructor
  · intro hnone
    by_contra! hlt
    have hp : 0 < p := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hlt
    let i : Fin D := ⟨k / p, (Nat.div_lt_iff_lt_mul hp).mpr hlt⟩
    have hlo : i.val * p ≤ k := Nat.div_mul_le_self k p
    have hhi : k < (i.val + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    by_cases hm : k < i.val * p + take i
    · have := (poolLabel_prefix h i k).mpr ⟨hlo,hm⟩
      simp_all
    · have := (poolLabel_residual h i k).mpr ⟨Nat.le_of_not_gt hm,hhi⟩
      simp_all
  · intro hk
    unfold poolLabel
    rw [dite_eq_right]
    rintro ⟨z,hz⟩
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right p z.1.isLt).trans hk)) (bounds h hz).2

/-- A prefix's ordinal starts at zero and covers its common width exactly once. -/
noncomputable def prefixOrder {p n : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p)
    (hn : D * p ≤ n) (i : Fin D) :
    {k : Fin n // poolLabel p take k.val = some (i,true)} ≃ Fin (take i) where
  toFun k := ⟨k.val.val - i.val * p, by
    have := (poolLabel_prefix h i k.val.val).mp k.property
    omega⟩
  invFun u := ⟨⟨i.val * p + u.val, by
    have he := (Nat.mul_le_mul_right p i.isLt).trans hn
    rw [Nat.succ_mul] at he
    exact (Nat.add_lt_add_left (u.isLt.trans_le (h i)) _).trans_le he⟩, (poolLabel_prefix h i _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((poolLabel_prefix h i _).mp k.property).1
  right_inv u := by apply Fin.ext; exact Nat.add_sub_cancel_left _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedScanSpec
section
/-! # Offsets in a table of wire bundles grouped by key

The inclusive total resets exactly at a change of key. In a sorted table it
sums the widths of the preceding and current records with that key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- Inclusive width of the current contiguous run of equal keys. -/
def segmentTotal (key width : ℕ → ℕ) : ℕ → ℕ
  | 0 => width 0
  | j+1 => width (j+1) + if key (j+1) = key j then segmentTotal key width j else 0

/-- The width of the current row is included in the run total. -/
theorem width_le_total (key width : ℕ → ℕ) (j : ℕ) : width j ≤ segmentTotal key width j := by
  cases j with
  | zero => rfl
  | succ j => exact Nat.le_add_right _ _

/-- A prefix of at most `j+1` records of width at most `M` occupies at most `(j+1)*M` wires. -/
theorem total_le (key width : ℕ → ℕ) (M j : ℕ) (h : ∀ i ≤ j, width i ≤ M) :
    segmentTotal key width j ≤ (j+1)*M := by
  induction j with
  | zero => simpa [segmentTotal] using h 0 le_rfl
  | succ j ih =>
    have hp := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    have hn := h (j+1) le_rfl
    rw [segmentTotal, Nat.succ_mul (j+1)]
    split <;> omega

/-- A sufficient binary working width for all run totals in the table. -/
def sumBits (rows M : ℕ) : ℕ := Nat.log2 (rows*M) + 1

/-- All segment totals fit the stated working width, including the all-zero case. -/
theorem total_fits (key width : ℕ → ℕ) (rows M : ℕ) (h : ∀ i < rows, width i ≤ M)
    (j : Fin rows) : segmentTotal key width j.val < 2 ^ sumBits rows M := by
  have ht := total_le key width M j (fun i hi => h i (lt_of_le_of_lt hi j.isLt))
  have hs : j.val+1 ≤ rows := j.isLt
  exact lt_of_le_of_lt (ht.trans (Nat.mul_le_mul_right M hs)) Nat.lt_log2_self

/-- On sorted keys the run total is the sum over all earlier rows with the current key,
including the current row. Sorting is required only on the prefix being inspected. -/
theorem total_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j = ∑ i ∈ Finset.range (j+1), if key i = key j then width i else 0 := by
  induction j with
  | zero => simp [segmentTotal]
  | succ j ih =>
    rw [segmentTotal, Finset.sum_range_succ, ite_eq_left rfl]
    by_cases he : key (j+1) = key j
    · rw [ite_eq_left he, he, ih (fun i l hil hlj => sorted i l hil (by omega)), Nat.add_comm]
    · rw [ite_eq_right he, Nat.add_zero, Finset.sum_eq_zero, Nat.zero_add]
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs := sorted i j hi' (Nat.le_succ _)
      have ht := sorted j (j+1) (Nat.le_succ _) le_rfl
      exact ite_eq_right (by omega)

/-- Exclusive offset of a row inside the sorted bucket with its key. -/
theorem total_sub_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j - width j = ∑ i ∈ Finset.range j, if key i = key j then width i else 0 := by
  rw [total_eq_sum key width j sorted, Finset.sum_range_succ, ite_eq_left rfl, Nat.add_sub_cancel]

end PackedScan

end BorderVNP
end Computability
end OAI
end
