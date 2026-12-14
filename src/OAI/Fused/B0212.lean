-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0197x1
import OAI.Fused.B0032
import OAI.Fused.B0197x0
import OAI.Fused.B0153x2

-- SOURCE OAI.Computability.BorderVNP.CubePhysicalCommon
section
/-! # Removing zero padding from the original cell contraction

The sum with shared antipodal words is the same as the original fine
network's contraction. The correspondence uses the public bit-slot
injection and the private/public partition of the actual network edges.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 512
set_option maxRecDepth 3000

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Param Gadget E : Type*} [CommSemiring E]

private theorem split_sum {A U V R : Type*} [Fintype A] [Fintype U] [Fintype V] [AddCommMonoid R]
    (e : A ≃ U × V) (f : U → V → R) (g : A → R) (he : ∀ x y, f x y = g (e.symm (x,y))) :
    ∑ x, ∑ y, f x y = ∑ a, g a :=
  (Fintype.sum_prod_type (fun v : U × V => f v.1 v.2)).symm.trans
    (Fintype.sum_equiv e.symm _ g fun v => he v.1 v.2)

private theorem same_sum {A R : Type*} [AddCommMonoid R] (i j : Fintype A) (f : A → R) :
    ∑ x ∈ @Finset.univ A i, f x = ∑ x ∈ @Finset.univ A j, f x :=
  congrArg (fun t : Fintype A => ∑ x ∈ @Finset.univ A t, f x) (Subsingleton.elim i j)

private theorem pinned_explicit {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (bi : Fintype (B → Bool)) (ai : Fintype (A → Bool)) (e : A ↪ B) (w : (A → Bool) → R) :
    (∑ x ∈ @Finset.univ (B → Bool) bi, if ∀ j ∉ Set.range e, x j = false then w (x ∘ e) else 0) =
      ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  exact (same_sum bi _ _).trans ((sum_pinned e w).trans (same_sum _ ai w))

private theorem split_pinned {A B U V R : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [AddCommMonoid R] (ai : Fintype (A → Bool)) (e : (B → Bool) ≃ U × V) (slot : A ↪ B)
    (f : U → V → R) (w : (A → Bool) → R)
    (hp : ∀ u v, (∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = w (e.symm (u,v) ∘ slot))
    (hn : ∀ u v, (¬∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = 0) :
    (∑ u, ∑ v, f u v) = ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  let g (x : B → Bool) := if ∀ i ∉ Set.range slot, x i = false then w (x ∘ slot) else 0
  have hg (u v) : f u v = g (e.symm (u,v)) := by
    unfold g
    split
    · exact hp _ _ ‹_›
    · exact hn _ _ ‹_›
  exact (split_sum e f g hg).trans (pinned_explicit inferInstance ai slot w)

/-- Fix the private assignments. The two equal end words of each antipodal
pair and the retained singleton wires are exactly the original exterior bits
after deleting the zero-filled tails. -/
theorem sum_host_common (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) :
    (∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    ∑ y : LiveBit N cell → Bool, interpret values (assignmentEntry N tags
      ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x) := by
  let w (y : LiveBit N cell → Bool) := interpret values (assignmentEntry N tags
    ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x)
  let f (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :=
    interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))
  apply split_pinned inferInstance (commonEquiv n d blocks width) slot f w
  · intro single pairs hp
    unfold f
    rw [host_common, ite_eq_left hp]
    rfl
  · intro single pairs hn
    unfold f
    rw [host_common, ite_eq_right hn, map_zero]

/-- Sum all shared crossing bits and all private cell assignments, counting
each full assignment once and reading the original exterior port values. -/
theorem sum_common_eq_value (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits) :
    (∑ privateBits, ∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    N.value (fun v r p => interpret values (tags v r p)) x := by
  simp_rw [sum_host_common N cell slot tags values x]
  rw [value_eq_tag_sum, Finset.sum_comm]
  let outer : (LiveBit N cell → Bool) ≃ N.CrossingAssignment cell :=
    Equiv.piCurry (fun e : N.CrossingEdge cell => fun _ : Fin (N.width e.val) => Bool)
  let e := (outer.prodCongr (Equiv.refl (∀ c, N.InsideAssignment cell c))).trans
    (N.cellAssignmentEquiv cell).symm
  let f (v : (LiveBit N cell → Bool) × (∀ c, N.InsideAssignment cell c)) :=
    interpret values (assignmentEntry N tags (e v) x)
  exact (Fintype.sum_prod_type f).symm.trans (Fintype.sum_equiv e _ _ fun _ => rfl)

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalContraction
section
/-! # The global tagged cube contraction in Sections 8 and 11

A path guesses private wire words once per cell, singleton bits once globally,
each cube's independent endpoint words and selector, and its shared internal
edge words. The product of the actual local records carries both parameter
exponents and all table-position multiplicities. Zero padding rejects extra
histories. This gives the coefficient identity (11.2) at every external input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open private passed_counters from OAI.Fused.B0153x2
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {Param Gadget E : Type*} [CommRing E]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- One complete path after expanding all ordered label pairs at the
publicly chosen block width. Supply assignments depend on their actual selectors. -/
abbrev Path (n d blocks b h K s : ℕ) :=
  (∀ c, N.InsideAssignment cell c) × (SingleSlot n d blocks (h*b) → Bool) ×
    (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
    ((u : Packet n d blocks → Selector n K h) × (∀ i, (packetNetwork D b s (u i)).Assignment))

/-- Multiply every cell and cube table event for this path. This includes
tagged unary factors and distinguishes a failed check from a zero scalar. -/
noncomputable def pathTag (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (a : Path N cell n d blocks b h K s) : Entry Param Gadget :=
  globalEntry pos D (host N cell slot tags x a.1) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

private theorem sum_two {A R : Type*} [AddCommMonoid R] {l r : Fintype A} {f g : A → R}
    (h : ∀ x, f x = g x) :
    ∑ x ∈ @Finset.univ A l, f x = ∑ x ∈ @Finset.univ A r, g x :=
  Finset.sum_congr (congrArg (@Finset.univ A) (Subsingleton.elim _ _)) (fun x _ => h x)

private theorem packet_explicit {I Sing : Type} [Fintype I] [Fintype Sing]
    (ww : Fintype (Sing → Bool)) (xx : Fintype (I → Ports (fun _ : Ends n => h*b)))
    (uu : Fintype (I → Selector n K h))
    (zz : ∀ u : I → Selector n K h, Fintype (∀ i, (packetNetwork D b s (u i)).Assignment))
    (yy : Fintype (I → Vertex n → Fin (h*b) → Bool))
    (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i))
    (f : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w ∈ @Finset.univ _ ww, ∑ x ∈ @Finset.univ _ xx, ∑ u ∈ @Finset.univ _ uu,
      ∑ z ∈ @Finset.univ _ (zz u), interpret values (globalEntry pos D f w x u z)) =
    ∑ w ∈ @Finset.univ _ ww, ∑ y ∈ @Finset.univ _ yy, interpret values (f w (fun i p => y i p.1)) := by
  refine Eq.trans ?_ ((packet_global_expansion pos values ht D f).trans ?_)
  · exact sum_two fun _ => sum_two fun _ => sum_two fun _ => sum_two fun _ => rfl
  · exact sum_two fun _ => sum_two fun _ => rfl

/-- Summing the actual physical paths over all local selectors recovers the
original tagged cell network as an equality of formal polynomials. -/
theorem value_eq_physical_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a : Path N cell n d blocks b h K s, interpret values (pathTag N cell slot tags x pos a) := by
  rw [← sum_common_eq_value N cell slot tags values x]
  simp only [Path, Fintype.sum_prod_type, Fintype.sum_sigma, pathTag]
  apply Finset.sum_congr rfl
  intro inside _
  exact (packet_explicit inferInstance inferInstance inferInstance (fun _ => inferInstance)
    inferInstance pos values ht (host N cell slot tags x inside)).symm

/-- Equation (11.2) with its literal passing path condition, exponent test
and scalar multiplicity product. A zero-valued selected scalar retains its
own address and count in the path record. -/
theorem coefficient_eq_passing_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0 ∧ (counters (record a)).1 = μ),
        (counters (record a)).2.prod fun g m => values g ^ m := by
  intro tag
  rw [value_eq_physical_paths N cell slot tags x pos values ht, coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  change (interpret values (tag a)).coeff μ = _
  by_cases htag : tag a = 0
  · simp [htag]
  · have eq := congrArg (interpret values) (passed_counters htag)
    rw [← eq, interpret_passed, coeff_monomial]
    simp [htag, eq_comm]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalTally
section
/-! # Team-owned parameter and gadget tallies for an actual cube path

A weighted host site can hold several original parameter occurrences. All
of them are read from the separated end words. The chosen cube entries add
only scalar multiplicities, at the team owning their concrete product-alphabet
label. Reconstructing the team tallies recovers the polynomial weight of
each passing path, including paths with a zero-valued selected table entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
variable (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Independent original host-site cable words read on the path. -/
noncomputable def pathEdges (a : Path N cell n d blocks b h K s) : PowerSites.LocalEdges N :=
  fun v i => siteWord N cell v i a.1 (fun dir bit => readEnd a.2.1 a.2.2.1 dir (slot bit))

/-- The chosen scalar event at one packet and one cube vertex. -/
noncomputable def pathExtra (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : Entry Param Gadget :=
  (packetNetwork D b s (a.2.2.2.1 pv.1)).read
    (packetTables (fun g => gadget (Param := Param) (pos pv.1 g)) D (a.2.2.2.1 pv.1))
    (a.2.2.2.2 pv.1) (a.2.2.1 pv.1) pv.2

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] [Fintype Gadget] in
private theorem pathExtra_scalar (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : (counters (pathExtra (Param := Param) pos a pv)).1 = 0 := rfl

omit [Fintype Param] [Fintype Gadget] in
/-- A passing path has exactly the product of its original cell factors
and the individual selected cube-position tags. -/
theorem pathTag_eq_product (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    pathTag N cell slot tags x pos a =
      (∏ v, tags v (pathEdges slot a v) (fun p => x p.val)) * ∏ pv, pathExtra pos a pv := by
  have eq : ∏ pv, pathExtra (Param := Param) pos a pv =
      ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
        (packetTables (fun g => gadget (Param := Param) (pos i g)) D (a.2.2.2.1 i))
        (a.2.2.2.2 i) (a.2.2.1 i) := Fintype.prod_prod_type _
  rw [eq]
  unfold pathTag globalEntry host at hpass ⊢
  split_ifs at hpass ⊢
  · exact congrArg (· * _) (Fintype.prod_fiberwise cell (fun v => tags v (pathEdges slot a v) (fun p => x p.val)))
  · simp at hpass

/-- Ownership of the actual physical factors for the chosen minimizing
coordinate. Both an original cell site and a cube vertex route by their
symbol in that coordinate. -/
def pathOwner (label : Cell → Label (n+1) d) (team : Fin d → Team)
    (a : Path N cell n d blocks b h K s) : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) → Team :=
  let i := chosen b s a.2.2.2.1
  Sum.elim (fun v => team (label (cell v) i)) (fun pv => team (vertexLabel pv.1 pv.2 i))

variable (words : PowerWords Team Param Gadget B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Team)

/-- Distributed tallies, using precisely one slot for each original weighted
occurrence, even when several occur in the same packed host box. -/
noncomputable def pathTally (a : Path N cell n d blocks b h K s) : Tally Team Param Gadget B :=
  words.localTally (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a) (pathOwner label team a)

/-- Each passing path's polynomial is the monomial reconstructed from its
team-owned multiplicities and original binary power choices. -/
theorem interpret_path_tally (values : Gadget → E) (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    interpret values (pathTag N cell slot tags x pos a) =
      monomial (pathTally slot tags x pos words label team a).exponents
        ((pathTally slot tags x pos words label team a).coefficient values) := by
  have eq := pathTag_eq_product slot tags x pos a hpass
  rw [eq]
  exact words.interpret_local_product (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) values (pathExtra_scalar pos a) (eq ▸ hpass)

/-- The actual polynomial contraction as the passing, team-tallied path sum. -/
theorem value_eq_tallied_paths (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => pathTag N cell slot tags x pos a ≠ 0),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hz : pathTag N cell slot tags x pos a = 0
  · simp [hz]
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x pos words label team values a hz

private theorem filters_same {A : Type*} (p : A → Prop) (d e : DecidablePred p) (i j : Fintype A) :
    @Finset.filter A p d (@Finset.univ A i) = @Finset.filter A p e (@Finset.univ A j) := by
  cases Subsingleton.elim d e
  cases Subsingleton.elim i j
  rfl

/-- The same expansion with the caller's enumeration of physical paths.
Enumerations arising from explicit public row orders and from abstract finite
networks agree on the finite set of accepted paths. -/
theorem value_eq_enumerated_tallies (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i))
    (paths : Fintype (Path N cell n d blocks b h K s))
    (test : DecidablePred (fun a => pathTag N cell slot tags x pos a ≠ 0)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ @Finset.filter _ (fun a => pathTag N cell slot tags x pos a ≠ 0) test (@Finset.univ _ paths),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  refine (value_eq_tallied_paths slot tags x pos words label team values ht).trans ?_
  exact Finset.sum_congr (filters_same _ _ _ _ _) fun _ _ => rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
