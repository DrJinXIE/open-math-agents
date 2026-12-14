-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

-- SOURCE OAI.Computability.VPVNP.ExactOneFirst
section
/-!
# Selecting the first satisfied literal

Each literal occurrence is indexed by its position. In a satisfied clause, the
first match is unique even when the same literal occurs at several positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

variable {m : ℕ}

/-- A true bit with no earlier true bit. -/
def firstMatch (f : Fin m → Bool) (i : Fin m) : Bool :=
  decide (f i = true ∧ ∀ j < i, f j = false)

theorem firstMatch_iff (f : Fin m → Bool) (i : Fin m) :
    firstMatch f i = true ↔ f i = true ∧ ∀ j < i, f j = false := by
  simp [firstMatch]

theorem firstMatch_unique (f : Fin m → Bool) {i j : Fin m}
    (hi : firstMatch f i = true) (hj : firstMatch f j = true) : i = j := by
  rw [firstMatch_iff] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (by simpa [hi.1] using hj.2 i h)
  · exact h
  · exact False.elim (by simpa [hj.1] using hi.2 j h)

theorem existsUnique_firstMatch (f : Fin m → Bool) (hf : ∃ i, f i = true) :
    ∃! i, firstMatch f i = true := by
  let s := Finset.univ.filter (fun i => f i = true)
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hf
  let i := s.min' hs
  have hi : firstMatch f i = true := by
    rw [firstMatch_iff]
    refine ⟨by simpa [s] using s.min'_mem hs, fun j hj => ?_⟩
    cases h : f j with
    | false => rfl
    | true => exact (not_le_of_gt hj (s.min'_le j (by simp [s, h]))).elim
  exact ⟨i, hi, fun j hj => firstMatch_unique f hj hi⟩

theorem countP_finRange_eq_one (f : Fin m → Bool) :
    (List.finRange m).countP f = 1 ↔ ∃! i, f i = true := by
  have h := (List.nodup_finRange m).card_eq_countP (P := fun i => f i = true)
  simp only [Bool.decide_eq_true] at h
  rw [← h, Finset.card_eq_one_iff_existsUnique]
  simp

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentRegroup
section
/-!
# Products indexed by the selected ports

Each marked ring row can use one input port. A clause row chooses one occurrence in that
clause. Reindexing these products counts the occupied ports once per gadget.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

variable {U G A : Type*} [Fintype U] [Fintype G] [CommMonoid A]

/-- Reindex a product of optional factors by the occupied ports. -/
theorem prod_optional_ports (pick : U → Option G) (pos : G → U) (active : G → Bool)
    (hf : ∀ u g, pick u = some g ↔ u = pos g ∧ active g = true) (w : G → A) :
    (∏ u, (pick u).elim 1 w) = ∏ g, if active g then w g else 1 := by
  classical
  calc
    _ = ∏ u, ∏ g, if pick u = some g then w g else 1 := by
      apply Finset.prod_congr rfl
      intro u _
      cases h : pick u <;> simp
    _ = ∏ g, ∏ u, if u = pos g ∧ active g = true then w g else 1 := by
      simp_rw [hf]
      exact Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro g _
      cases active g <;> simp

/-- Reindex one selected occurrence per clause by the occurrence set. -/
theorem prod_clause_ports [DecidableEq G] (pick : U → G) (owner : G → U)
    (howner : ∀ u, owner (pick u) = u) (w : G → A) :
    (∏ u, w (pick u)) = ∏ g, if pick (owner g) = g then w g else 1 := by
  classical
  have hport (u : U) (g : G) : some (pick u) = some g ↔ u = owner g ∧ decide (pick (owner g) = g) = true := by
    simp only [Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro rfl
      simp [howner]
    · rintro ⟨rfl, h⟩
      exact h
  simpa using prod_optional_ports (fun u => some (pick u)) owner
    (fun g => decide (pick (owner g) = g)) hport w

end PermanentReduction

end VPVNP
end Computability
end OAI
end
