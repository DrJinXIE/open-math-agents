-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0256

-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFinePack
section
/-! # Returning from grouped external words to the original public bits

A grouped network reads only the lanes assigned to its original ports. Passing its
tables through the fine view therefore recovers their tensor on every setting of
the width-one ports, including layouts with unused lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries

variable {D : ℕ} {P A : Type} (N : Network D P (fun _ => 1)) (width : A → ℕ)
  (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
  (aligned : ∀ p, owner (lane p).1 = N.attach p)

/-- Restricting the zero extension to its named lanes recovers every original bit. -/
theorem readExternal_extend (x : Ports (fun _ : P => 1)) :
    Network.readExternal width lane (extend lane x) = x := by
  funext p i
  obtain rfl := Subsingleton.elim i 0
  exact extend_lane lane x p

/-- Grouping the public ports and exposing their fine lanes again preserves the
original contraction for arbitrary local tables and public inputs. -/
theorem value_after_pack {K : Type*} [CommSemiring K] (table : N.Tables K)
    (x : Ports (fun _ : P => 1)) :
    (layout (N.packExternal width owner) lane).value
      (tables _ lane (N.externalTables width lane owner aligned table)) x = N.value table x := by
  rw [value, Network.value_packExternal, readExternal_extend]

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- The same round trip preserves the polynomial tensor of a tracked term for every
interpretation of the gadgets and every fine input. -/
theorem tracked_tensor_after_pack {K : Type*} [CommSemiring K]
    (t : Tracked Team Param Gadget b N) (values : Gadget → K) (x : Ports (fun _ : P => 1)) :
    ((tracked (N.packExternal width owner) lane (t.packExternal width lane owner aligned)).valued
      values).tensor x = (t.valued values).tensor x := by
  rw [tracked_tensor]
  change (t.valued values).tensor (Network.readExternal width lane (extend lane x)) = _
  rw [readExternal_extend]

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGroupedCopies
section
/-! # Independent private choices inside each repeated input tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing
open scoped Classical BigOperators

variable {D copies exp : ℕ} {Team Param Gadget P A H : Type}
    [Fintype Team] [Fintype Param] [Fintype H]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Install named tables on a public directory proved to be the same network. -/
def castLayout (eqn : N = M) (t : Tracked Team Param Gadget exp N) :
    Tracked Team Param Gadget exp M := eqn ▸ t

/-- Installation through equality of the directory preserves all local reads. -/
theorem castLayout_tensor {E : Type*} [CommSemiring E] (eqn : N = M) (t : Tracked Team Param Gadget exp N)
    (values : Gadget → E) (x : Ports bits) :
    ((t.castLayout eqn).valued values).tensor x = (t.valued values).tensor x := by cases eqn; rfl

variable {N : Network D P (fun _ => 1)} (width : A → ℕ) (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Each bottom copy has its own fine private assignment. The public directory
groups its lanes with all other copies belonging to the same physical tile. -/
noncomputable def groupedCopies (hidden : Fin copies → H) :
    Tracked (Fin copies × Team) Param Gadget exp (N.groupedRepeat width owner copies) :=
  let tags := fun i => (base (hidden i)).tags
  let pack : Tracked (Fin copies × Team) Param Gadget exp (N.repeatGrid copies) :=
    ⟨repeatedTags tags,PowerWords.repeated tags (fun i => (base (hidden i)).words)⟩
  pack.packExternal _ (Network.repeatLane width lane copies) owner (fun p => aligned p.2)

/-- Summation over the independent private bits inside one bundle gives the
product of the original single-copy contractions at the addressed lane words. -/
theorem sum_groupedCopies {E : Type*} [CommSemiring E] (values : Gadget → E)
    (x : Ports (fun a => copies*width a)) :
    (∑ z : Fin copies → H, ((groupedCopies width lane owner aligned base z).valued values).tensor x) =
      ∏ i : Fin copies, ∑ z : H, ((base z).valued values).tensor (fun p _ =>
        let a := Network.repeatLane width lane copies (i,p)
        x a.1 a.2) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact value_repeatedTags (fun i => (base (z i)).tags) values
    (Network.readExternal _ (Network.repeatLane width lane copies) x)

end Diagonal.CellEntries.Tracked

end BorderVNP
end Computability
end OAI
end
