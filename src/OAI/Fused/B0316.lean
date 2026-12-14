-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0305x0
import OAI.Fused.B0302
import OAI.Fused.B0288
import OAI.Fused.B0108x0
import OAI.Fused.B0245
import OAI.Fused.B0018
import OAI.Fused.B0106x0
import OAI.Fused.B0022
import OAI.Fused.B0076x4
import OAI.Fused.B0227
import OAI.Fused.B0153x2
import OAI.Fused.B0247
import OAI.Fused.B0256
import OAI.Fused.B0211

-- SOURCE OAI.Computability.BorderVNP.ParseBatchQueries
section
/-! # Lemma 2.3 of the border-circuit paper -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatch ParseBatchTrees
open scoped Classical

/-- Lemma 2.3. One shared degree-three bit network over the integer parameter
polynomial ring computes a batch of coefficient queries. Its only weighted
sites are the fixed `WeightSites`, one per grammar parameter and count bit.
The bound counts vertices, edges, and even the external ports. -/
theorem batched_queries {m g s r : ℕ} (d : Fin m) (h : Fin g) (hm : m = d.val+1)
    (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r) :
    ∃ trees : Frame (BatchPins m g m r d) Unit,
      (∀ x : Fin r → Fin m → Bool, let L := queryLayout d trees
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i)) ∧
      (let L := queryLayout d trees
       Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
         180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ∧
      (∀ v : (queryLayout d trees).Site,
        (Finset.univ.filter (fun e : (queryLayout d trees).Endpoint =>
          (queryLayout d trees).incident e = v)).card ≤ 3) := by
  have hb := histogramBudget_of_replication d hg hr
  have hpos : 0 < r := (Nat.pow_pos (by omega : 0 < m+s+2)).trans_le hr
  obtain ⟨trees, ht, he⟩ := exists_acceptFrame d h hm hpos hb.fieldRange
  refine ⟨trees, queryLayout_value d h trees he, queryLayout_volume d trees hb hpos ht, ?_⟩
  exact BooleanLayout.degree_bound (verifier d trees) (weightedPin (d := d))

/-- In the universal table for size `s`, the tensor entry at a bit address is
precisely the coefficient of the monomial selecting one variable from each pair. -/
theorem universal_table_query (k s : ℕ) (x : Fin (k+1) → Bool) :
    ParseTable.table (Fin (k+1) × Bool) k s
      ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩ =
        labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) x := rfl

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchUniversal
section
/-!
# The canonical simultaneous batch realization of the universal coefficient map

Here the gate-slot count, root slot, positive degree, paired coefficient address
and scalar parameters are those of Lemma 2.2. The unique unary sites and their
bits are the concrete sites and edges in `BooleanLayout.weightSite` and
`BooleanLayout.weightEdge`. All other physical tables have only zero-one entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseBatchTrees ParseBatch
open scoped Classical

/-- Full degree-`m` paired-monomial coefficient address in the ambient space. -/
noncomputable def pairedAddress {m : ℕ} (x : Fin m → Bool) : DegreeMonomial (Fin m × Bool) m :=
  ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩

/-- Lemma 2.3 for the actual universal map of Lemma 2.2. One network serves
every external batch of addresses. Even a complete truth-table row, including
its incident bits, has a logarithmic-size identifier. -/
theorem universal_query_network (k s r : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    let m := k+1
    let g := Fintype.card (Fin m × Bool) + s + 1
    let d := Fin.last k
    ∃ trees : VPVNP.VerifierNetwork.Frame (BatchPins m g m r d) Unit,
      let L := queryLayout d trees
      (∀ x : Fin r → Fin m → Bool,
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) =
        ∏ i, ParseTable.table (Fin m × Bool) k s (pairedAddress (x i))) ∧
      L.network.Trivalent ∧
      L.network.bitVolume ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  dsimp only
  have hg : Fintype.card (Fin (k+1) × Bool) + s + 1 ≤ 2*(k+1)+s+1 := by simp [Nat.mul_comm]
  obtain ⟨trees, hv, hvol, hdeg⟩ := batched_queries (m := k+1) (s := s)
    (g := Fintype.card (Fin (k+1) × Bool) + s + 1) (Fin.last k) 0 rfl hg hr
  refine ⟨trees, ?_, BooleanLayout.trivalent (verifier (Fin.last k) trees) weightedPin, ?_, ?_⟩
  · intro x
    refine (hv x).trans ?_
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro i _
    exact (universal_table_query k s (x i)).symm
  · exact hvol
  · apply entry_encoding (queryLayout (Fin.last k) trees) (k+1) r
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol))
    intro v
    convert hdeg v using 2
    ext e
    simp

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBatch
section
/-! # Placement of the polynomial query batch on the public congruence-cover grid

The ports are numbered in query-major order. The public cell list, neighbor cables,
widths, and port attachments depend on the integers in the batch and the host, while
the realized coefficient-query computation is retained in the private cell tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The same fine tensor in the ambient dimension of the host. Physical cell
coordinates are supplied by the routing construction. -/
abbrev inDimension (D' : ℕ) : Network D' P bits where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := N.attach
  position _ := 0
  in_ball _ := by simp

end Crossing.Network

namespace Packing.DeckGrid

open BorderVNP.Cover BorderVNP.ParseBatch BorderVNP.ParseBatchVerifier
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork MvPolynomial
open scoped Classical

/-- The degree-three network budget from Lemma 2.3. -/
def batchVolume (m r : ℕ) := 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3

private theorem filterCardEq {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (eq : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp (@Finset.univ α f)).card = (@Finset.filter α q dq (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [eq]

/-- Actual public layout for the polynomial batch on the product of congruence covers.
The `r*m` leaf ordinals are consecutive within each query. -/
noncomputable def batchGrid {D : ℕ} (q depth m r : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Crossing.Network D (Fin r × Fin m) (fun _ => 1) :=
  GridPlacement.publicGrid position (step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (batchVolume m r) (q*(1+3*depth^3))

/-- The public grid of Proposition 7.2 computes the actual product of coefficient
queries of Lemma 2.3 over the integer parameter polynomial ring. All public wires use
the uniform width, including channels that carry no private bits. -/
theorem batch_tables {D m g s r : ℕ} (q depth : ℕ) (d : Fin m) (state : Fin g)
    (hm : m = d.val+1) (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    ∃ table : (batchGrid q depth m r order position).Tables
      (MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) m) ℤ),
      ∀ x : Fin r → Fin m → Bool, (batchGrid q depth m r order position).value table
        (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d state (x i) := by
  obtain ⟨trees,ht,hv,hd⟩ := batched_queries d state hm hg hr
  let L := queryLayout d trees
  let N := L.network.inDimension D
  have size : Fintype.card N.Site ≤ batchVolume m r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hv)
  obtain ⟨t,hh⟩ := GridPlacement.public_tables position (step q (depth+2)) finProdFinEquiv
    order N L.distinct_input_leaves (inverse_letter q (depth+2)) size (fun _ => le_rfl)
    (fun v => by
      apply le_trans _ (hd v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filterCardEq _ _ _ _ fun _ => Iff.rfl) (filterCardEq _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filterCardEq _ _ _ _ fun _ => Iff.rfl))))
    (short_words q depth) (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
  exact ⟨t,fun x => (hh (fun ij _ => x ij.1 ij.2)).trans (ht x)⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchInitialTags
section
/-! # Initial power and Boolean events on the physical batched query network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.VerifierNetwork MvPolynomial ParseBatch ParseBatchTrees
open Diagonal.CellEntries
open scoped Classical

variable {m g n r : ℕ} {Gadget E : Type*} [CommRing E]
variable (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)

private abbrev Param (m g n : ℕ) := GrammarLabel (Fin m × Bool) (Fin g) n

/-- The checker sees a single power event at each designated unary vertex, and
a Boolean check at every other vertex. The site and the supplying wire are
the actual incidences of the shared Boolean verifier network. -/
noncomputable def initialLeaf : (queryLayout d trees).network.Tables (Leaf (Param m g n) Gadget) :=
  fun v a x => if hw : ∃ j : WeightSites m g r d,
        BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    have atSite : (queryLayout d trees).network.dst edge = v :=
      (BooleanLayout.weightEdge_dst ..).trans hw.choose_spec
    .power j.1 j.2.val (a ⟨edge, Or.inr atSite⟩ 0)
  else
    .check (decide ((queryLayout d trees).tables
      (BooleanLayout.factor (verifier d trees) unaryWeight) v a x = 1))

/-- At a weight site, the supplied bit selects its parameter and its exponent.
There is no scalar-gadget event in this original, uncompressed batch. -/
theorem initialLeaf_at_weight (j : WeightSites m g r d) (a x) :
    initialLeaf (Gadget := Gadget) d trees
      (BooleanLayout.weightSite (verifier d trees) weightedPin j) a x =
    .power j.1 j.2.val (a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0) := by
  have hw : ∃ t : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin t =
      BooleanLayout.weightSite (verifier d trees) weightedPin j := ⟨j,rfl⟩
  have hj : hw.choose = j := (BooleanLayout.weightSite (verifier d trees) weightedPin).injective hw.choose_spec
  simp only [initialLeaf, dite_eq_left hw, hj]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (BooleanLayout.weightEdge (verifier d trees) weightedPin) hj)

/-- The initial table of multiplicative counter entries. -/
noncomputable def initialTags : (queryLayout d trees).network.Tables (Diagonal.CellEntries.Entry (Param m g n) Gadget) :=
  fun v a x => (initialLeaf d trees v a x).entry

/-- Each tagged local entry interprets as the corresponding integral polynomial
table entry, specialized to any coefficient ring. This also holds at failed checks. -/
theorem interpret_initialTags (val : Gadget → E) (v : (queryLayout d trees).Site) (a x) :
    interpret val (initialTags d trees v a x) =
      map (Int.castRingHom E) ((queryLayout d trees).tables
        (BooleanLayout.factor (verifier d trees) unaryWeight) v a x) := by
  by_cases hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · obtain ⟨j,rfl⟩ := hw
    rw [initialTags, initialLeaf_at_weight, Leaf.entry, interpret_unary, BooleanLayout.weight_table]
    cases a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 <;> simp [unaryWeight]
  · have hbool := BooleanLayout.other_tables_zero_one (verifier d trees) weightedPin
      unaryWeight v (fun j he => hw ⟨j,he.symm⟩) a x
    rcases hbool with h | h <;> simp [initialTags, initialLeaf, hw, h, Leaf.entry]

/-- Interpretation commutes with the whole physical contraction. Every passing
internal assignment contributes its original integral monomial after scalar extension. -/
theorem initialTags_contraction (val : Gadget → E) (x : Fin r → Fin m → Bool) :
    (queryLayout d trees).network.value (fun v a p => interpret val (initialTags d trees v a p))
      (fun ij _ => x ij.1 ij.2) =
    map (Int.castRingHom E) ((queryLayout d trees).network.value
      ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2)) := by
  simp_rw [interpret_initialTags]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchStretchScale
section
/-!
# Instantiating the parse network at the stretch scales of Section 9

The replication exponent of the verified compiler is 24. Its cubic logarithm
costs at most a factor `n^Δ` when the batch exponent is chosen below `Δ/3`.
The estimates use the integer floors in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open Filter Diagonal

/-- Every sufficiently large stretched-exponential batch meets the polynomial
replication requirement in Lemma 2.3, even at the full candidate gate size. -/
theorem eventually_replication {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) :
    ∀ᶠ n : ℕ in atTop, (n + stretch σ n + 2)^24 ≤ stretch ρ n := by
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (3^24) 24, eventually_ge_atTop 1] with n h hn
  have hnM : n + stretch σ n ≤ adviceScale σ ρ n := by unfold adviceScale; omega
  have hM : 1 ≤ adviceScale σ ρ n := by omega
  calc
    _ ≤ (3 * adviceScale σ ρ n)^24 := Nat.pow_le_pow_left (by omega) 24
    _ ≤ _ := by rw [mul_pow]; exact h.le

/-- The exact degree-three query network fits the initial `r*n^(1+Δ)` volume
budget at the chosen stretched-exponential batch size. -/
theorem eventually_parse_volume {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 3*ρ < Δ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch ρ n
      (180000000 * (n*r) * (Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤
        (r : ℝ)*(n : ℝ)^(1+Δ) := by
  have hlog := ((isLittleO_log_rpow_atTop hρ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  filter_upwards [hlog, TeamScales.eventually_rpow_gap hΔ (180000000*343), eventually_ge_atTop 1]
    with n hlog hgap hn
  let r := stretch ρ n
  let x := (n : ℝ)^ρ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hx : 1 ≤ x := Real.one_le_rpow hn' hρ.le
  have hnr : 1 ≤ r := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ x from by simpa only [Nat.cast_one] using Real.one_le_rpow (by norm_num : 1 ≤ (2 : ℝ)) (zero_le_one.trans hx))
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hnr
  have hrp := zero_lt_one.trans_le hr'
  have hl : Real.logb 2 n ≤ x := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [x, Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnp.le ρ), mul_comm] using hlog
  have hrl : Real.logb 2 r ≤ x := (Real.logb_le_iff_le_rpow (by norm_num) hrp).mpr (Nat.floor_le (by positivity))
  have hN : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hN)
  have hcast : (2*(n : ℝ)*r) = ((2*n*r : ℕ) : ℝ) := by push_cast; rfl
  have hceil := Real.natCeil_logb_natCast 2 (2*n*r)
  simp only [Nat.cast_ofNat] at hceil
  rw [hcast, hceil, ← hcast, Real.logb_mul (by positivity) hrp.ne',
    Real.logb_mul (by norm_num) hnp.ne', Real.logb_self_eq_one (by norm_num)] at hlr
  have hb : (Nat.clog 2 (2*n*r) : ℝ)+3 ≤ 7*x := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hb 3
  have hx3 : x^3 = (n : ℝ)^(3*ρ) := by
    rw [← Real.rpow_mul_natCast hnp.le]; congr 1; ring
  have hbudget : 180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3 ≤ (n : ℝ)^Δ := calc
    _ ≤ 180000000 * (7*x)^3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = (180000000*343) * (n : ℝ)^(3*ρ) := by rw [← hx3]; ring
    _ ≤ _ := hgap
  change ((180000000*(n*r)*(Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ _
  push_cast
  rw [Real.rpow_add hnp, Real.rpow_one]
  calc
    _ = ((r : ℝ)*n) * (180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3) := by ring
    _ ≤ ((r : ℝ)*n) * (n : ℝ)^Δ := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by ring

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBooleanGrid
section
/-! # Conditioned public placement of a physical weighted Boolean verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical

private theorem filters_equal {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (i : DecidablePred p) (j : DecidablePred q) (he : ∀ a, p a ↔ q a) :
    (@Finset.filter α p i (@Finset.univ α f)).card = (@Finset.filter α q j (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [he]

/-- Place the *already rewired* verifier, routing its private edges inside
the grid and keeping exactly its public leaf numbering at the boundary. -/
theorem tagged_verifier_bundle {D n s b : ℕ} {X W Param Gadget G J : Type}
    [Fintype X] [Fintype W] [Fintype Param] [Group G] [Fintype G] [Fintype J]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)
    (volume h copies : ℕ) (size : (BooleanLayout.layout c weighted).network.bitVolume ≤ volume)
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
    (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u)
    (input : X ≃ Fin n) (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) :
    let M := (publicGridSlots position step input order (fun _ => 1) slots fit volume h).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Unit) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (x : Fin copies → X → Bool),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) (fun p _ => x p.1 p.2)) =
        ∏ i, MvPolynomial.map (Int.castRingHom E) ((BooleanLayout.layout c weighted).network.value
          ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c BooleanLayout.powerWeight)) (fun p _ => x i p)) := by
  let L := BooleanLayout.layout c weighted
  let N := L.network.inDimension D
  let tags : N.Tables (Entry Param Gadget) := BooleanLayout.powerTags c weighted
  let sites : PowerSites Unit Param Gadget b N tags :=
    ⟨(BooleanLayout.powerSites c weighted).site, (BooleanLayout.powerSites c weighted).named,
      (BooleanLayout.powerSites c weighted).other⟩
  have size' : Fintype.card N.Site ≤ volume :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans size)
  obtain ⟨route⟩ := routed_public_slots step input order N L.distinct_input_leaves slots fit invStep size'
    (fun v => by
      apply le_trans _ (BooleanLayout.degree_bound c weighted v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filters_equal _ _ _ _ fun _ => Iff.rfl) (filters_equal _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filters_equal _ _ _ _ fun _ => Iff.rfl)))) short
  dsimp only
  rw [← grid_eq_public_slots position step input order N L.distinct_input_leaves slots fit]
  obtain ⟨H,inst,term,words,eqv⟩ :=
    exists_privateBundle_terms position route (fun _ => le_rfl) sites copies
  refine ⟨H,inst,term,words,?_⟩
  intro E _ values x
  refine (eqv E values (fun p _ => x p.1 p.2)).trans ?_
  exact Finset.prod_congr rfl fun i _ => BooleanLayout.powerTags_value c weighted values (x i)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridInitialFactors
section
/-! # Boolean and unary rows of the initial polynomial batch

Only the designated unary vertices compare a selected wire to an externally reported
use. At all other sites the one-copy truth table is the actual Boolean constraint of
the query verifier. The factor's response is checked against the manuscript's tagged
leaf at that same site and assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

/-- Acceptance of an initial factor on named lanes and reported unary bits. -/
def Rule.passes {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {v : N.Site} :
    Rule N v → (CellBox.Lane N v → Bool) → (Port → Bool) → Bool
  | .truth f, read, _ => f read
  | .unary l port, read, use => read l == use port

/-- The private box checker evaluates the rule on exactly the lane and report addresses
appearing in its public repeat record. -/
theorem accepts_passes {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) (r : Rule N v.val) :
    accepts N cell c edgeID portID v bank off copy r =
      r.passes (fun l => bank (off+(lane N cell c edgeID portID v l).val))
        (fun p => bank (p.atBit copy 0)) := by cases r <;> rfl

/-- The signed coefficient calculation will tally true reports by their parameter and
power-bit index. Initial Boolean leaves are evaluated directly. -/
def leafPass {A : Type*} (report : A → ℕ → Port) (use : Port → Bool) : Leaf A Empty → Bool
  | .check ok => ok
  | .power p i yes => yes == use (report p i)
  | .scalar g => g.elim

open VPVNP VPVNP.VerifierNetwork ParseBatch ParseBatchTrees ParseBatchVerifier
variable {m g n r : ℕ} (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)
variable (report : GrammarLabel (Fin m × Bool) (Fin g) n → ℕ → Port)

/-- The sparse descriptor for an actual original batch site. Both the unary location
and its selected input lane use the verifier network's specified embeddings. -/
noncomputable def queryRule (v : (queryLayout d trees).Site) : Rule (queryLayout d trees).network v :=
  if hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    let hd := (BooleanLayout.weightEdge_dst (verifier d trees) weightedPin j).trans hw.choose_spec
    .unary (.inl ⟨⟨edge, Or.inr hd⟩,0⟩) (report j.1 j.2.val)
  else
    .truth (fun read => (CellBox.localRow (queryLayout d trees).network
      (initialLeaf (Gadget := Empty) d trees) v read).accepted)

/-- The actual private factor succeeds exactly on passing Boolean rows and correctly
reported selected unary uses, at their original parameter and count-bit indices. -/
theorem queryRule_passes (v : (queryLayout d trees).Site)
    (read : CellBox.Lane (queryLayout d trees).network v → Bool) (use : Port → Bool) :
    (queryRule d trees report v).passes read use =
      leafPass report use (CellBox.localRow (queryLayout d trees).network
        (initialLeaf (Gadget := Empty) d trees) v read) := by
  by_cases h : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · simp only [queryRule,h,dite_true,Rule.passes,CellBox.localRow,initialLeaf,leafPass]
  · simp only [queryRule,h,dite_false,Rule.passes,CellBox.localRow,initialLeaf,leafPass,Leaf.accepted]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridRoutedFactors
section
/-! # Reading the original private rows after equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an original site, find the incident endpoint hop of each original lane. A
loop reads its source hop, as in the physical subdivision table. -/
noncomputable def endpointLane (v : N.Site) :
    CellBox.Lane N v → CellBox.Lane (N.subdivide routes) (.inl v)
  | .inl ⟨e,k⟩ =>
    if h : N.src e.val = v then .inl ⟨⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩,k⟩
    else .inl ⟨⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩,k⟩
  | .inr ⟨p,k⟩ => .inr ⟨⟨p.val, congrArg Sum.inl p.property⟩,k⟩

/-- The unchanged original descriptor follows its endpoint hops. At an inserted site
a truth table compares the two adjacent hop words bit for bit. -/
noncomputable def routedRule (original : ∀ v, Rule N v) :
    ∀ v, Rule (N.subdivide routes) v
  | .inl v =>
    match original v with
    | .truth f => .truth (fun b => f (b ∘ endpointLane N routes v))
    | .unary l report => .unary (endpointLane N routes v l) report
  | .inr j => .truth (fun b => decide (∀ k : Fin (N.width j.1),
      b (.inl ⟨⟨⟨j.1,j.2.castSucc⟩,Or.inr (by simp [Network.subdivide])⟩,k⟩) =
        b (.inl ⟨⟨⟨j.1,j.2.succ⟩,Or.inl (by simp [Network.subdivide])⟩,k⟩)))

variable {R : Type*} [Zero R] [One R]

/-- Turn the private rule's physical Boolean response into a guard over any zero-one
coefficient type. Reports are supplied once from the exterior use-bit directory. -/
noncomputable def guardedTable (original : ∀ v, Rule N v) (use : Port → Bool) : N.Tables R :=
  fun v a x => if (original v).passes (fun
    | .inl ⟨e,i⟩ => a e i
    | .inr ⟨p,i⟩ => x p i) use then 1 else 0

/-- The actual table computed by the routed one-copy descriptors agrees at every
local entry with the paper's equality subdivision of the original guarded rows. -/
theorem guarded_routed (original : ∀ v, Rule N v) (use : Port → Bool) :
    guardedTable (R := R) (N.subdivide routes) (routedRule N routes original) use =
      N.subdivideTables routes (guardedTable N original use) := by
  funext v a x
  cases v with
  | inl v =>
    cases hr : original v with
    | truth f =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables,Function.comp_def]
      apply congrArg (fun b => if f b then (1:R) else 0)
      funext l
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
    | unary l report =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables]
      apply congrArg (fun b => if b == use report then (1:R) else 0)
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
  | inr j =>
    simp only [guardedTable,routedRule,Rule.passes,Network.subdivideTables,decide_eq_true_eq]
    split <;> rename_i he
    · exact (ite_eq_left (funext he)).symm
    · exact (ite_eq_right (fun h => he (congrFun h))).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridVerifierFactors
section
/-! # Initial sparse factors for prewired Boolean verifiers

The verifier already has its interior variables on the hidden side of its input type.
The private descriptor treats its ordinary sites as Boolean tables and checks the use
reported at each designated power site against the bit on its physical incidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BorderVNP.ParseBatch VPVNP.BooleanTranscript
open scoped Classical

variable {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
variable {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W)
variable (weight : J → Bool → R) (report : J → Port)

/-- The descriptor classifies a site of any prewired weighted Boolean verifier. -/
noncomputable def verifierRule (v : (BooleanLayout.layout c weighted).Site) :
    Rule (BooleanLayout.layout c weighted).network v :=
  if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge c weighted j
    .unary (.inl ⟨⟨edge,Or.inr ((BooleanLayout.weightEdge_dst c weighted j).trans hw.choose_spec)⟩,0⟩)
      (report j)
  else
    .truth (fun read => decide (CellBox.localRow (BooleanLayout.layout c weighted).network
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read = 1))

/-- On a true power site the descriptor compares the submitted use for that very index
with the distinguished physical wire. Every declared power source has its own site. -/
theorem verifierRule_at_weight (j : J) (read) (use : Port → Bool) :
    (verifierRule c weighted weight report (BooleanLayout.weightSite c weighted j)).passes read use =
      (read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr (BooleanLayout.weightEdge_dst ..)⟩,0⟩) ==
        use (report j)) := by
  have hw : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
  have he : hw.choose = j := (BooleanLayout.weightSite c weighted).injective hw.choose_spec
  simp only [verifierRule,hw,dite_true,Rule.passes,he]

/-- With correctly supplied uses, successful ordinary factors contribute one, and
the recorded bit of a weight site contributes exactly its specified field or polynomial
entry. Rejected ordinary rows have value zero. -/
theorem verifierRule_value (v : (BooleanLayout.layout c weighted).Site)
    (read : CellBox.Lane (BooleanLayout.layout c weighted).network v → Bool) (use : Port → Bool)
    (correct : ∀ (j : J) (hv : BooleanLayout.weightSite c weighted j = v),
      read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr ((BooleanLayout.weightEdge_dst ..).trans hv)⟩,0⟩) =
        use (report j)) :
    (if (verifierRule c weighted weight report v).passes read use then
      if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then weight hw.choose (use (report hw.choose))
      else 1 else 0) = CellBox.localRow (BooleanLayout.layout c weighted).network
        ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read := by
  by_cases hw : ∃ j, BooleanLayout.weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := hw
    let h : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
    have he : h.choose = j := (BooleanLayout.weightSite c weighted).injective h.choose_spec
    rw [verifierRule_at_weight,dite_eq_left h,he]
    simp [CellBox.localRow,BooleanLayout.weight_table,correct j rfl]
  · have h := BooleanLayout.other_tables_zero_one c weighted weight v
      (fun j h => hw ⟨j,h.symm⟩) (fun e i => read (.inl ⟨e,i⟩)) (fun p i => read (.inr ⟨p,i⟩))
    rcases h with h | h <;> simp [verifierRule,hw,Rule.passes,CellBox.localRow,h]
    exact Eq.symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridLanes
section
/-! # Trivalence and the size of the physical fine tables after routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))

private theorem degree_eq (v : N.Site) : N.bitDegree v =
    (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card +
      (univ.filter fun p => N.attach p = v).card := by
  unfold bitDegree
  simp only [card_eq_sum_ones,sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type_right,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [Nat.add_comm (∑ a : P, _) _, Nat.add_comm (∑ e : N.Edge, _) (∑ e : N.Edge, _)]
  congr 1

private theorem local_records_one (v : N.Site) :
    localRecords N false (fun _ => 0) (fun _ => 0) (· = v) = 1+N.bitDegree v := by
  rw [degree_eq]
  simp only [localRecords,testedWidth,boxCost,recordCost, Bool.false_eq_true, ite_false,
    Nat.add_zero,Nat.zero_add,card_eq_sum_ones,sum_filter]
  simp only [sum_ite_eq',mem_univ,ite_true]
  omega

/-- A loop has two port incidences and only one shared tensor argument. Thus the number
of one-bit input lanes of a table is at most the incidence degree used by Lemma 2.3. -/
theorem lane_count_le (unit : ∀ e, N.width e = 1) (v : N.Site) :
    Fintype.card (CellBox.Lane N v) ≤ N.bitDegree v := by
  rw [degree_eq]
  simp only [CellBox.Lane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,unit,
    sum_const,card_univ,nsmul_eq_mul,Nat.mul_one,Fintype.card_subtype]
  apply Nat.add_le_add_right
  simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hs : N.src e = v <;> by_cases hd : N.dst e = v <;> simp [hs,hd]

/-- Every physical cable of a routed trivalent batch is still a bit cable, and every
equality box has two port incidences. The incidence count of an old site is preserved. -/
theorem trivalent_subdivide (tri : N.Trivalent) (routes : N.WireRoutes) :
    (N.subdivide routes).Trivalent := by
  refine ⟨fun e => tri.1 e.1, fun v => ?_⟩
  have hr := BorderVNP.Cover.subdivision_records_eq N routes false (fun _ => 0)
    (fun _ => 0) (· = v)
  have hs := (N.subdivide routes).local_records_one v
  have hz : (Sum.elim (fun _ : N.Site => 0) (fun _ : (e : N.Edge) × Fin (routes.interior e) => 0)) =
      (fun _ => (0:ℕ)) := by funext i; cases i <;> rfl
  rw [hz] at hr
  replace hr := hs.symm.trans hr
  cases v with
  | inl a =>
    have he : (fun i : N.Site => (Sum.inl i : (N.subdivide routes).Site) = .inl a) = (· = a) := by
      funext i; simp
    erw [he,local_records_one] at hr
    simp only [reduceCtorEq,ite_false,sum_const_zero,Nat.add_zero] at hr
    have hd := tri.2 a
    omega
  | inr p =>
    have hs : localRecords N false (fun _ => 0) (fun _ => 0)
        (fun i => (Sum.inl i : (N.subdivide routes).Site) = .inr p) = 0 := by
      simp [localRecords,testedWidth]
    erw [hs,Nat.zero_add] at hr
    have hh : (∑ q : (e : N.Edge) × Fin (routes.interior e), if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0) = 3 := by
      simp [recordCost]
    let cost (q : (e : N.Edge) × Fin (routes.interior e)) := if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0
    have htot := (Fintype.sum_sigma cost).symm.trans hh
    have h3 : 1 + (N.subdivide routes).bitDegree (.inr p) = 3 := by
      apply hr.trans
      apply Eq.trans _ htot
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro j _
      dsimp only [cost]
      split <;> split <;> simp_all [recordCost]
      exact ‹¬_› rfl
    omega

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridReportedUse
section
/-! # Matching the reported use bit to the verifier's actual power word

At its original site, the selected use is read from the designated physical edge.
The equation holds for an unused exponent position as well as a selected one.
This is the value compared by the one-copy sparse unary descriptor, independently
of the number of other powers later hosted in the same public cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse ParseBatch Diagonal.CellEntries VPVNP.BooleanTranscript
open scoped Classical
variable {X W Param Gadget : Type} [Fintype X] [Fintype W] [Fintype Param]
    {s b : ℕ} (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- The original PowerWords selected bit equals the weight site's actual incident bit
for either value, including zero. -/
theorem power_selected_eq (j : Param × Fin b) (a x) :
    ((BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j)) =
      a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 := by
  have owner : (BooleanLayout.powerSites (Gadget := Gadget) c weighted).site ((),j) =
      BooleanLayout.weightSite c weighted j := rfl
  simp only [PowerSites.toWords,owner,true_and,BooleanLayout.powerTags_at]
  cases hx : a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 with
  | false =>
    have hc : counters (1 : Entry Param Gadget) = (0,0) := rfl
    simp [unary,hc]
  | true =>
    have h : Finsupp.single j.1 (2^j.2.val : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr (Nat.two_pow_pos _).ne'
    simp [unary,h]

/-- A successful one-copy sparse unary guard identifies the reported physical bit with
the actual named use recovered from the tagged source network. -/
theorem reported_selected (report : Param × Fin b → Port) (j : Param × Fin b) (a x) (use : Port → Bool)
    (passing : (verifierRule c weighted BooleanLayout.powerWeight report
      (BooleanLayout.weightSite c weighted j)).passes
        (fun | .inl ⟨e,i⟩ => a e i | .inr ⟨p,i⟩ => x p i) use = true) :
    use (report j) = (BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j) := by
  rw [power_selected_eq]
  rw [verifierRule_at_weight] at passing
  exact (eq_of_beq passing).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSelectedRead
section
/-! # Actual selected bits through conditioned initial grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped Classical
variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- At a surviving physical cell, each selected bit is read from the original fine
owner, on the unpacked public subwords and this exact hidden private assignment. -/
theorem grid_selected_eq (v : Cell) (a x) (slot : PowerSlot Team Param b)
    (hp : conditionedGridTags cell position packing tags hidden v a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected v a x slot =
      unpackFactor packing (words.hosted cell position hidden) v a x slot := by
  have ok : padOK packing v a x := by
    by_contra h
    exact hp (by simp [conditionedGridTags,paddedFactor,h])
  have alive : unpackFactor packing (conditionedCellTags cell position tags hidden) v a x ≠ 0 := by
    simpa only [conditionedGridTags,paddedFactor,ite_eq_left ok] using hp
  unfold gridWords paddedWords
  simp only [ite_eq_left ok]
  unfold unpackFactor at alive ⊢
  simp only [cellWords,ite_eq_left alive]

/-- At its actual fine owner, a surviving public cell reads the individual slot's
selected bit, with no summation over other unary occurrences in the cell. -/
theorem grid_owner_selected (slot : PowerSlot Team Param b)
    (a : {q : Q // src q = cell (words.site slot) ∨ dst q = cell (words.site slot)} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = cell (words.site slot)}, Fin (bits p.val) → Bool)
    (hp : conditionedGridTags cell position packing tags hidden (cell (words.site slot)) a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected (cell (words.site slot)) a x slot =
      fineFactor cell words.selected (cell (words.site slot)) (hidden _) ⟨words.site slot,rfl⟩
        (fun e i => a ⟨packing.channel e.val, e.property.imp
          ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2) x slot := by
  rw [grid_selected_eq words cell position hidden packing _ _ _ _ hp]
  simp only [unpackFactor,hosted,dite_true]

/-- The shared bottom bundle preserves the independently chosen physical word of
each copy, including false uses at a passing site. -/
theorem repeat_selected_eq {copies : ℕ} {tags' : Fin copies → N.Tables (Entry Param Gadget)}
    (parts : ∀ i, PowerWords Team Param Gadget b N (tags' i)) (v : N.Site) (a x)
    (slot : PowerSlot (Fin copies × Team) Param b) (hp : repeatedTags tags' v a x ≠ 0) :
    (repeated tags' parts).selected v a x slot =
      gridSlice slot.1.1 (parts slot.1.1).selected v a x (slot.1.2,slot.2) := by
  simp only [repeated,ite_eq_right hp]

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridRoutedUse
section
/-! # Following a successful original unary report through equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing Diagonal.CellEntries CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an old site the actual routed local tensor reads its original lanes at the
endpoint hops, including self-loops. -/
theorem routed_local_row {R : Type*} [Zero R] [One R] (t : N.Tables R) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) :
    CellBox.localRow (N.subdivide routes) (N.subdivideTables routes t) (.inl v) read =
      CellBox.localRow N t v (read ∘ endpointLane N routes v) := by
  dsimp only [CellBox.localRow,Network.subdivideTables,Function.comp_apply]
  congr 1
  funext e k
  by_cases h : N.src e.val = v <;> simp [endpointLane,h]

/-- An old rule's physical outcome uses precisely the old lane view of the supplied
new words. Only the selected bit is compared at an old unary source. -/
theorem routed_old_pass (r : ∀ v, Rule N v) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) (use : Port → Bool) :
    (routedRule N routes r (.inl v)).passes read use =
      (r v).passes (read ∘ endpointLane N routes v) use := by
  cases hr : r v <;> simp [routedRule,hr,Rule.passes,Function.comp_def]

variable {b : ℕ} {T Param Gadget : Type*} [Fintype T] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites T Param Gadget b N tags)

/-- Equality subdivision preserves the true or false unary bit at each named old
site, for all choices of the incident routed words. -/
theorem routed_old_selected (w : PowerSlot T Param b)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool) :
    CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
        (.inl (sites.site w)) read w =
      CellBox.localRow N sites.toWords.selected (sites.site w)
        (read ∘ endpointLane N routes (sites.site w)) w := by
  let v := sites.site w
  have own : (sites.subdivision routes).site w = .inl v := rfl
  have ht := routed_local_row N routes tags v read
  unfold CellBox.localRow at ht ⊢
  dsimp only [v] at own ht
  simp only [PowerSites.toWords, own, true_and]
  rw [ht]
  exact decide_eq_decide.mpr (and_iff_right rfl)

/-- An original unary report proven correct before routing is correct on the
actual local assignment of every surviving routed occurrence. -/
theorem report_at_routed_source (rules : ∀ v, Rule N v) (w : PowerSlot T Param b)
    (port : Port) (use : Port → Bool)
    (original : ∀ read, (rules (sites.site w)).passes read use = true →
      use port = CellBox.localRow N sites.toWords.selected (sites.site w) read w)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool)
    (ok : (routedRule N routes rules (.inl (sites.site w))).passes read use = true) :
    use port = CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
      (.inl (sites.site w)) read w :=
  (original _ ((routed_old_pass N routes rules _ read use).symm.trans ok)).trans
    (routed_old_selected N routes sites w read).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReports
section
/-! # Staging the use reports of weighted unary sources

An original cell stores its factors once for a whole bottom bundle. Weighted
sources get consecutive private lanes at the end of each copy. A two-input
truth table compares each such lane to the selected wire. A compact list of
strided equalities connects precisely these lanes to the externally guessed
use bits in source-major, copy-minor order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Number of entries with a weighted unary source. -/
def count : List Factor → ℕ
  | [] => 0
  | .unary _ _ :: fs => count fs + 1
  | _ :: fs => count fs

/-- The private equality table checking a selected wire against its staged use. -/
def compareUse (wire staged : ℕ) : Factor := .truth [wire, staged] [true,false,false,true]

/-- The little-endian two-wire row passes exactly when the two bits agree. -/
theorem compareUse_observe (wire staged off copy : ℕ) (bank : ℕ → Bool) :
    (compareUse wire staged).observe bank off copy =
      if bank (off+wire) = bank (off+staged) then some (false,none) else none := by
  cases hw : bank (off+wire) <;> cases hs : bank (off+staged) <;>
    simp [compareUse,Factor.observe,word,hw,hs]

/-- Stored factors with all weighted checks made relative to the current box copy. -/
def stage : ℕ → List Factor → List Factor
  | _, [] => []
  | next, .unary wire _ :: fs => compareUse wire next :: stage (next+1) fs
  | next, f :: fs => f :: stage next fs

/-- The sparse sidecar records the source label and its relative staging address.
The label is the original unary tag and is never used as a bank address here. -/
def sidecar : ℕ → List Factor → List (Port × ℕ)
  | _, [] => []
  | next, .unary _ tag :: fs => (tag,next) :: sidecar (next+1) fs
  | next, _ :: fs => sidecar next fs

/-- The bottom metadata has the same number of factors after staging. -/
@[simp] theorem stage_length (next : ℕ) (fs : List Factor) :
    (stage next fs).length = fs.length := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [stage,ih]

/-- Only the designated weighted entries appear on the sidecar. -/
@[simp] theorem sidecar_length (next : ℕ) (fs : List Factor) :
    (sidecar next fs).length = count fs := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih]

/-- The staged relative lanes occupy exactly one consecutive prefix of the padding. -/
theorem sidecar_ranks (next : ℕ) (fs : List Factor) :
    (sidecar next fs).map Prod.snd = List.range' next (count fs) := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih,List.range'_succ]

/-- The physical stride includes the reserved report region in every copy. -/
def bottomStride (originalStride publicCap : ℕ) := originalStride + publicCap

/-- Relative staged bit of the original box, translated to this cell's local bank. -/
def stagedPort (base stride rel : ℕ) : Port := ⟨base+rel,stride,1⟩

/-- Consecutive compact report bits for the copies of one listed original source. -/
def usePort (cursor : ℕ) : Port := ⟨cursor,1,1⟩

/-- Bind one actual sparse equality record per listed position; advance by copies. -/
def links (base stride copies : ℕ) : ℕ → List (Port × ℕ) → List Record
  | _, [] => []
  | cursor, (_,rel) :: ps =>
      .equal copies 1 (stagedPort base stride rel) (usePort cursor) ::
        links base stride copies (cursor+copies) ps

/-- Pin the entire unused suffix to zero, including in cells with no sources. -/
def padding (base originalStride publicCap copies used : ℕ) : Record :=
  .zero copies (publicCap-used)
    (stagedPort base (bottomStride originalStride publicCap) (originalStride+used))

/-- Binding and zero records for one bottom bundle. -/
def reportRows (base originalStride publicCap copies cursor : ℕ) (fs : List Factor) : List Record :=
  links base (bottomStride originalStride publicCap) copies cursor (sidecar originalStride fs) ++
    [padding base originalStride publicCap copies (count fs)]

/-- Reading a compact use port advances one bit per copy. -/
@[simp] theorem usePort_atBit (cursor copy : ℕ) : (usePort cursor).atBit copy 0 = cursor+copy := by
  simp [usePort,Port.atBit]

/-- The staged port reads the relative lane in the physical copy of its box. -/
@[simp] theorem stagedPort_atBit (base stride rel copy lane : ℕ) :
    (stagedPort base stride rel).atBit copy lane = base+copy*stride+rel+lane := by
  simp [stagedPort,Port.atBit,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- The original private factors with use guesses supplied in compact rank order. -/
def compactReads (bank : ℕ → Bool) (offset copy copies : ℕ) :
    ℕ → List Factor → List (Option (Bool × Option ℕ))
  | _, [] => []
  | cursor, .unary wire _ :: fs =>
      (if bank (offset+wire) = bank (cursor+copy) then some (false,none) else none) ::
        compactReads bank offset copy copies (cursor+copies) fs
  | cursor, f :: fs => f.observe bank offset copy :: compactReads bank offset copy copies cursor fs

/-- After the actual compact equality rows pass, every staged private read is the
original read with the guessed use bit of precisely that source and copy. -/
theorem stage_observe (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies copy : ℕ)
    (hi : copy < copies) (next cursor : ℕ) (fs : List Factor)
    (h : ∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) :
    (stage next fs).map (fun f => f.observe bank (base+copy*stride) copy) =
      compactReads bank (base+copy*stride) copy copies cursor fs := by
  induction fs generalizing next cursor with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp [stage,compactReads,ih next cursor (by simpa [sidecar] using h)]
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp] at h
      have hb := h.1 copy hi 0 (by decide)
      simp only [stagedPort_atBit,usePort_atBit,Nat.add_zero] at hb
      simp [stage,compactReads,compareUse_observe,hb,ih _ _ h.2]

/-- Zero padding and equality links force the assignment of every added bit. -/
def stageValue (use : ℕ → ℕ → Bool) (used copy rank : ℕ) : Bool :=
  if rank < used then use rank copy else false

private theorem links_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies : ℕ)
    (next cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) ↔
      ∀ t < count fs, ∀ i < copies, bank (base+i*stride+next+t) = bank (cursor+t*copies+i) := by
  induction fs generalizing next cursor with
  | nil => simp [sidecar,links,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simpa only [sidecar,count] using ih next cursor
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp,count]
      rw [ih]
      simp only [Record.Valid,equalValid]
      constructor
      · rintro ⟨hhead,htail⟩ t ht i hi
        cases t with
        | zero => simpa using hhead i hi 0 (by decide)
        | succ t =>
          have hh := htail t (by omega) i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
      · intro h
        constructor
        · intro i hi k hk
          have : k = 0 := by omega
          subst k
          simpa using h 0 (by omega) i hi
        · intro t ht i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
            using h (t+1) (by omega) i hi

/-- All the staged lanes of every copy have their unique required values exactly
when the emitted sparse records pass, for arbitrary surrounding bank data. -/
theorem reportRows_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base orig cap copies cursor : ℕ)
    (fs : List Factor) (hcap : count fs ≤ cap) :
    (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      ∀ i < copies, ∀ t < cap, bank (base+i*bottomStride orig cap+orig+t) =
        stageValue (fun u j => bank (cursor+u*copies+j)) (count fs) i t := by
  have splitRows : (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      (∀ r ∈ links base (bottomStride orig cap) copies cursor (sidecar orig fs), r.Valid boxes bank) ∧
      (padding base orig cap copies (count fs)).Valid boxes bank := by
    constructor
    · intro h
      exact ⟨fun r hr => h r (List.mem_append_left _ hr), h _ (List.mem_append_right _ (by simp))⟩
    · intro h r hr
      rcases List.mem_append.mp hr with hl | hr
      · exact h.1 r hl
      · simpa only [List.mem_singleton.mp hr] using h.2
  rw [splitRows,links_valid]
  simp only [padding,Record.Valid,zeroValid,stagedPort_atBit]
  constructor
  · rintro ⟨hused,hzero⟩ i hi t ht
    by_cases h : t < count fs
    · simpa [stageValue,h] using hused t h i hi
    · have hz := hzero i hi (t-count fs) (by omega)
      rw [stageValue,ite_eq_right h]
      convert hz using 2
      omega
  · intro h
    constructor
    · intro t ht i hi
      simpa [stageValue,ht] using h i hi t (lt_of_lt_of_le ht hcap)
    · intro i hi k hk
      have hn : ¬ count fs+k < count fs := by omega
      simpa [stageValue,hn,Nat.add_assoc] using h i hi (count fs+k) (by omega)

/-- Given the compact use bits, the private padding has exactly one possible
extension; false reports and all unused lanes are included in this statement. -/
theorem unique_staged (copies cap used : ℕ) (use : ℕ → ℕ → Bool) :
    ∃! b : Fin copies → Fin cap → Bool,
      (∀ i (t : Fin cap), t.val < used → b i t = use t.val i.val) ∧
      (∀ i (t : Fin cap), used ≤ t.val → b i t = false) := by
  refine ⟨fun i t => stageValue use used i t, ⟨?_,?_⟩,?_⟩
  · intro i t ht
    simp [stageValue,ht]
  · intro i t ht
    simp [stageValue,Nat.not_lt.mpr ht]
  · intro b h
    funext i t
    by_cases ht : t.val < used
    · simpa [stageValue,ht] using h.1 i t ht
    · simpa [stageValue,ht] using h.2 i t (Nat.le_of_not_lt ht)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomGridRepeat
section
/-! # Public strided incidence ties at an original bottom box

Each public cable or grouped external port contributes a single record. That
record routes every copy's complete subword into the copy's padded private box.
The work area can therefore use copy-major order while the public incident
words use cable-major order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- The public bottom network with all internal and grouped external widths repeated. -/
abbrev wide (copies : ℕ) : Network D A (fun p => copies*width p) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := copies*N.width e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A public cable end or a grouped port attached to this site. -/
abbrev Row := Incident N v ⊕ Attached N v

/-- The one-copy width of the physical incidence word. -/
def rowWidth : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun a => width a.val)

/-- Base of the word in a one-copy canonical virtual site. -/
noncomputable def oneStart : Row N v → ℕ :=
  Sum.elim (wireStart N edges ports v) (portStart N edges ports v)

/-- Base in the repeated incidence area immediately following the private work slab. -/
noncomputable def wideStart (copies : ℕ) : Row N v → ℕ :=
  Sum.elim (wireStart (wide N copies) edges ports v) (portStart (wide N copies) edges ports v)

/-- The single public record for all copies and lanes of one physical word. -/
noncomputable def tie (copies capFine stride : ℕ) (r : Row N v) : Record :=
  .equal copies (rowWidth N v r)
    ⟨capFine+oneStart N edges ports v r,stride,1⟩
    ⟨copies*stride+wideStart N edges ports v copies r,rowWidth N v r,1⟩

/-- The public row directory contains exactly one record per physical incidence word. -/
noncomputable def ties (copies capFine stride : ℕ) : List Record :=
  Finset.univ.toList.map (tie N edges ports v copies capFine stride)

/-- The sparse public description is independent of the number of copies and widths. -/
@[simp] theorem ties_length (copies capFine stride : ℕ) :
    (ties N edges ports v copies capFine stride).length = Fintype.card (Row N v) := by
  simp [ties]

/-- The public equality reader fixes each staged word to its copy slice of the
current input, counting loop wires only once. -/
theorem ties_valid (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank) ↔
    ∀ r : Row N v, ∀ i : Fin copies, ∀ k : Fin (rowWidth N v r),
      bank (i.val*stride+capFine+oneStart N edges ports v r+k.val) =
        bank (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) := by
  simp only [ties,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,forall_true_left,
    tie,Record.Valid,equalValid,Port.atBit,Nat.mul_one]
  constructor
  · intro h r i k
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r i.val i.isLt k.val k.isLt
  · intro h r i hi k hk
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r ⟨i,hi⟩ ⟨k,hk⟩

/-- The exact repeated input lane from which the staged one-copy bit is read. -/
def repeatInput (copies : ℕ) (i : Fin copies) : InputLane N v → InputLane (wide N copies) v
  | .inl ⟨e,k⟩ => .inl ⟨e,finProdFinEquiv (i,k)⟩
  | .inr ⟨p,k⟩ => .inr ⟨p,finProdFinEquiv (i,k)⟩

/-- Every one-copy incidence lane, in the virtual-site ordering of the true
allocator, reads the slice for the same physical endpoint and copy. -/
theorem tie_reads (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (h : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank)
    (i : Fin copies) (k : InputLane N v) :
    bank (i.val*stride+capFine+(sourceOrder N edges ports v k).val) =
      bank (copies*stride+
        (sourceOrder (wide N copies) edges ports v (repeatInput N v copies i k)).val) := by
  have pair {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i,j)).val = i.val*b+j.val := by
    change j.val+b*i.val = _
    ac_rfl
  have ht := (ties_valid N edges ports v copies capFine stride boxes bank).mp h
  rcases k with ⟨e,k⟩ | ⟨p,k⟩
  · simpa only [repeatInput,wireOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inl,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inl e) i k
  · simpa only [repeatInput,portOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inr,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inr p) i k

omit [Fintype A] in
/-- Specializing to the grouped physical deck gives exactly the bottom network's
actual copy layout. -/
theorem wide_grouped {P : Type} (G : Network D P (fun _ => 1))
    (owner : A → G.Site) (copies : ℕ) :
    wide (G.packExternal width owner) copies = G.groupedRepeat width owner copies := rfl

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportWindows
section
/-! # Relocating the two address windows of a supplemental report record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The source work and the use suffix can move by independent offsets. A
physical supplemental row still makes exactly the same comparison as the
birth site's private view, including each bit of the unused zero suffix. -/
theorem reportRows_rebase_iff (birth physical : ℕ → Bool) (boxes : List (List Factor))
    (base orig cap copies cursor realCursor : ℕ) (fs : List Factor) (fit : count fs ≤ cap)
    (workAt : ∀ (i : Fin copies) (k : Fin (bottomStride orig cap)),
      physical (base+i.val*bottomStride orig cap+k.val) = birth (i.val*bottomStride orig cap+k.val))
    (use : ∀ (i : Fin copies) (k : Fin (count fs)),
      birth (cursor+k.val*copies+i.val) = physical (realCursor+k.val*copies+i.val)) :
    (∀ r ∈ reportRows 0 orig cap copies cursor fs, r.Valid boxes birth) ↔
      ∀ r ∈ reportRows base orig cap copies realCursor fs, r.Valid boxes physical := by
  rw [reportRows_valid _ _ _ _ _ _ _ _ fit, reportRows_valid _ _ _ _ _ _ _ _ fit]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have src := workAt ⟨i,hi⟩ ⟨orig+k,Nat.add_lt_add_left hk orig⟩
  simp only [Nat.zero_add,Nat.add_assoc] at src ⊢
  rw [src]
  by_cases live : k < count fs
  · have read := use ⟨i,hi⟩ ⟨k,live⟩
    simpa only [stageValue,live,ite_true,Nat.add_assoc] using
      (Iff.of_eq (congrArg (birth (i*bottomStride orig cap+(orig+k)) = ·) read))
  · simp [stageValue,live]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end
