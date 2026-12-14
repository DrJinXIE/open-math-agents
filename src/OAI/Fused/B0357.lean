-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0338
import OAI.Fused.B0342x0
import OAI.Fused.B0339
import OAI.Fused.B0251x0
import OAI.Fused.B0346
import OAI.Fused.B0324
import OAI.Fused.B0208
import OAI.Fused.B0313
import OAI.Fused.B0320x1
import OAI.Fused.B0307x1
import OAI.Fused.B0194x2
import OAI.Fused.B0281x0

-- SOURCE OAI.Computability.BorderVNP.PackedGridWitnessBudget
section
/-! # Public capacities for the fixed private verifier in every actual seed-grid cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- Uniform capacity for old and inserted fine sites, in terms of the public
deck and batch parameters alone. -/
noncomputable def seedSiteCapacity (n r q depth : ℕ) :=
  siteCapacity (Fintype.card (Fin q → Deck (depth+2))) (r*n) (batchVolume n r) (q*(1+3*depth^3))

namespace WiredWitness

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessBudgetDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- All old verifier vertices and all equality hops stored in the named cell fit
in the published one-copy factor capacity. -/
theorem seed_sites_le (c : Fin q → Deck (depth+2)) :
    Fintype.card {v : ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)).Site //
      cell position W.route v = c} ≤ seedSiteCapacity n r q depth :=
  routed_capacity (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

/-- The actual guessed and supplied per-copy bit lanes of the sparse box fit in
three times the same public capacity, independent of private route choices. -/
theorem seed_stride_le (c : Fin q → Deck (depth+2)) :
    GridBoxes.stride ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)) (cell position W.route) c ≤
      3*seedSiteCapacity n r q depth :=
  routed_stride (wiredFine G d D W.trees) finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves
    order (r*n) _ position W.route (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans W.volume)) c

include position in
/-- Distinct live weighted positions in a cell occupy distinct true verifier
vertices even if all their public owner names coincide. -/
theorem seed_report_count (c : Fin q → Deck (depth+2)) :
    Fintype.card {j : WeightSites n g r d // finePlace G d D q depth order W.trees
      (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j) = c} ≤
      seedSiteCapacity n r q depth := by
  let sites := BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)
  let f : {j // finePlace G d D q depth order W.trees (sites j) = c} →
      {v : ((wiredFine G d D W.trees).subdivide (wireRoutes position W.route)).Site // cell position W.route v = c} :=
    fun j => ⟨.inl (sites j.val),j.property⟩
  apply (Fintype.card_le_of_injective f ?_).trans (W.seed_sites_le position c)
  intro a b hab
  apply Subtype.ext
  exact sites.injective (Sum.inl.inj (congrArg Subtype.val hab))

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReconstructionClock
section
/-! # A single public tick budget for geometry and the two delivery scans

The public history interpreter, private-site prefix pass, and seven-word directory
writer traverse their actual sparse capacities. The same bound also pays for the
serialized geometry packet and the broadcast profile reservation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter
open Packing

/-- Combined certified time for placing the original descriptions and emitting all
private, literal and optional extra-pin candidates. The table writer visits empty
candidates as well. -/
def deliveryScanTicks (original teams sites : ℕ) :=
  (RoutingISA.PrivatePlacement.setup.slots+(original*15+1)) +
    (Directory.ISA.setup.slots+(Directory.ISA.candidate.slots+19)*(8*(teams*sites))+8)

private theorem scan_bound (J R V : ℕ) (cap : J ≤ R*V) :
    deliveryScanTicks J R V ≤ (RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+
      8*Directory.ISA.candidate.slots+200)*(R*V+1) := by
  unfold deliveryScanTicks
  nlinarith only [Nat.mul_le_mul_right 15 cap,
    Nat.zero_le (RoutingISA.PrivatePlacement.setup.slots*(R*V)),
    Nat.zero_le (Directory.ISA.setup.slots*(R*V)),Nat.zero_le Directory.ISA.candidate.slots,Nat.zero_le (R*V)]


/-- Full native clock and literal fit for any admitted gate count, including the
public fixed reservation used when the circuit emits its own absolute addresses. -/
theorem eventually_numeric_reconstruction_clock (D E : ℕ) {α τ : ℝ} {K : ℕ} (hα : 0 < α)
    (hsmall : α < 1/1000) (hτ : 0 ≤ τ) (hk : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {g k reserve o b : ℕ} (r W V J : ℕ),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W → k ≤ 4*g →
      ((g+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → J ≤ teams α τ K n * V →
      let bits := packetWords k reserve o b*W
      let scans := deliveryScanTicks J (teams α τ K n) V
      ((ticks k reserve o b W + bits + reserve + scans : ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
        entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
        literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,hω,pay⟩ := eventually_fits_exponent D E (by norm_num : (0:ℝ) ≤ 92/100)
    (by norm_num : (92/100:ℝ) < 925/1000) (by linarith : (925/1000:ℝ)<1-α/3)
  let c : ℕ := RoutingISA.PrivatePlacement.setup.slots+Directory.ISA.setup.slots+8*Directory.ISA.candidate.slots+200
  let γ : ℝ := 2*α+9/10
  have hg : γ < 93/100 := by dsimp [γ]; linarith
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  filter_upwards [pay A B hA hB p args regs, eventually_rpow_gap hg (8*c:ℝ),
    eventually_rpow_gap (by norm_num : (925/1000:ℝ) < 93/100) 8,
    eventually_ge_atTop 1] with n geometry gap small hn
  intro g k reserve o b r W V J hr range hb hw gates size words hV hJ bits scans
  have stage := geometry r g k reserve o b W hr range hb gates size words
  have reserveFit : reserve ≤ bits := by
    have hh : reserve ≤ packetWords k reserve o b := by unfold packetWords; omega
    exact hh.trans (Nat.le_mul_of_pos_right _ hw)
  let R := teams α τ K n
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hR := teams_le hk hn hτ growth
  have prod : (R*V:ℕ) ≤ (r:ℝ)*(n:ℝ)^γ := calc
    ((R*V:ℕ):ℝ) ≤ (n:ℝ)^(2*α)*(r*(n:ℝ)^(9/10:ℝ)) := by push_cast; gcongr
    _ = _ := by rw [Real.rpow_add hn0 (2*α) (9/10)]; ring
  have pos : 1 ≤ (r:ℝ)*(n:ℝ)^γ := one_le_mul_of_one_le_of_one_le hr1
    (Real.one_le_rpow hn1 (by dsimp [γ]; positivity))
  have sr : (scans:ℝ) ≤ 2*r*(c:ℝ)*(n:ℝ)^γ := calc
    _ ≤ (c:ℝ)*((R*V:ℕ)+1) := by exact_mod_cast scan_bound J R V hJ
    _ ≤ (c:ℝ)*(2*(r*(n:ℝ)^γ)) := mul_le_mul_of_nonneg_left (by linarith only [prod,pos]) (Nat.cast_nonneg c)
    _ = _ := by ring
  have times : (ticks k reserve o b W+bits+reserve : ℕ) ≤ 2*(r*width n (925/1000)) := by
    have h := stage.1
    change ticks k reserve o b W + bits ≤ r*width n (925/1000) at h
    omega
  have raw : ((ticks k reserve o b W+bits+reserve : ℕ):ℝ) ≤ 2*r*(n:ℝ)^(925/1000:ℝ) := calc
    _ ≤ (2:ℝ)*(r*width n (925/1000)) := by exact_mod_cast times
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  refine ⟨?_,stage.2⟩
  rw [Nat.cast_add]
  have a := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) r)
  have b' := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) r)
  nlinarith only [a,b',sr,raw,mul_pos (zero_lt_one.trans_le hr1) (Real.rpow_pos_of_pos hn0 (93/100))]

/-- At the scales of Proposition 7.2, one team pays strictly fewer than
`r * n ^ 0.93` ticks for the concrete geometry and delivery programs together.
The count includes the bits of the full geometry packet and the profile reservation.
The payload of a private box enters the data delivery width, while its public prefix
pass makes only one directory visit per original site. -/
theorem eventually_reconstruction_clock (D E : ℕ) {α τ : ℝ} {K : ℕ} (hα : 0 < α)
    (hsmall : α < 1/1000) (hτ : 0 ≤ τ) (hk : 1 ≤ K) (growth : τ*Real.logb 2 K ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S], ∀ {active reserve o b : ℕ} (r W V J : ℕ)
      (history : Frame (X ⊕ Y) (S ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
      (emit : Frame ((X ⊕ Fin reserve) ⊕ S) (Fin o × Fin b)) (x : X → Bool),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W →
      ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → J ≤ teams α τ K n * V →
      let t := geometryTable history order fit emit x
      let bits := packetWords t.size reserve o b*W
      let scans := deliveryScanTicks J (teams α τ K n) V
      ((ticks t.size reserve o b W + bits + reserve + scans : ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) ∧
        entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
        bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
        literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,positive,charge⟩ := eventually_numeric_reconstruction_clock D E hα hsmall hτ hk growth
  refine ⟨ω,positive,fun A B hA hB p args regs => ?_⟩
  filter_upwards [charge A B hA hB p args regs] with n clock
  intro X Y S _ _ _ active reserve o b r W V J hist order fit emit x hr range hb hw size words hV hJ
  exact clock r W V J hr range hb hw (exportRows_size hist order fit emit x) size words hV hJ

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingOutputs
section
/-! # The packed geometry result array consumed by routing

The cable triples come first. The suffix contains the source/destination supplied
offsets, each cell's supplied length, zeroed per-cell private counters, original
site placement pairs, and live grouped-port placement pairs. Any additional
geometry output and the validity flag follow these fixed regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddressCircuit CellAddressViews ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private pad pad_value pad_size from OAI.Fused.B0346
open scoped Classical

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Five successive routing subarrays. The last two carry pairs per original or live site. -/
abbrev Column (m C J A : ℕ) := ((((Fin m × Fin 2) ⊕ Fin C) ⊕ Fin C) ⊕ (Fin J × Fin 2)) ⊕ (Fin A × Fin 2)

/-- Word length after the cable triples and before further geometry results. -/
def count (m C J A : ℕ) := m*2+C+C+J*2+A*2

/-- Public order agrees with the native pointer arithmetic. -/
def order : Column m C J A ≃ Fin (count m C J A) :=
  (((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv).sumCongr finProdFinEquiv |>.trans finSumFinEquiv

private abbrev Work (σ : Type*) (m n C k w : ℕ) :=
  σ ⊕ ((End m n × Fin k) ⊕ (SuppliedOffsets.Result m n C × Fin w))

private noncomputable def prepared : Frame σ (Work σ m n C k w) :=
  (parallelFrame (labels F) (SuppliedOffsets.frame F)).withInput

/-- Choose source on column zero and destination on column one. -/
def endpoint (i : Fin m) (c : Fin 2) : End m n := .inl (if c=0 then .inl i else .inr i)

private def bits (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    Column m C J A → Fin w → Expr (Work σ m n C k w)
  | .inl (.inl (.inl (.inl (i,c)))),j => .input (.inr (.inr (.inl (endpoint i c),j)))
  | .inl (.inl (.inl (.inr c))),j => .input (.inr (.inr (.inr c,j)))
  | .inl (.inl (.inr _)),_ => .const false
  | .inl (.inr (i,c)),j =>
    if c=0 then pad hk (fun u => .input (.inl (F.owner (old i) u))) j else .const false
  | .inr (i,c),j =>
    if c=0 then pad hk (fun u => .input (.inr (.inl (.inr (ports i),u)))) j
    else .input (.inr (.inr (.inl (.inr (ports i)),j)))

/-- Geometric routing suffix, with rows encoded most-significant-bit first. -/
noncomputable def tail (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    Frame σ (Fin (count m C J A) × Fin w) :=
  (prepared F).step fun q => bits F hk old ports (order.symm q.1) q.2

/-- Numerical interpretation of the native routing suffix. -/
noncomputable def entry (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) :
    Column m C J A → ℕ
  | .inl (.inl (.inl (.inl (i,c)))) => value fun j => (SuppliedOffsets.frame F).eval x (.inl (endpoint i c),j)
  | .inl (.inl (.inl (.inr c))) => value fun j => (SuppliedOffsets.frame F).eval x (.inr c,j)
  | .inl (.inl (.inr _)) => 0
  | .inl (.inr (i,c)) => if c=0 then (data F x).owner (old i) else 0
  | .inr (i,c) => if c=0 then (data F x).loc (.inr (ports i))
    else value fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)

private theorem zero_value : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value,zero_value w]

/-- Every routing suffix word decodes to the computed placement or offset, including
the concrete zero-initialization of the private prefix pass. -/
theorem tail_value (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool)
    (i : Column m C J A) :
    value (fun j => (tail F hk old ports).eval x (order i,j)) = entry F old ports x i := by
  simp only [tail,Frame.step_eval,Equiv.symm_apply_apply]
  rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · simp [bits,entry,prepared,StatementCircuit.Expr.eval]
  · exact zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (pad hk _) = _
      rw [pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data,Function.comp_def]
    · simpa only [bits,entry,ite_eq_right h,StatementCircuit.Expr.eval] using zero_value w
  · by_cases h : c=0
    · simp only [bits,entry,h,ite_true]
      change wordValue ((prepared F).eval x) (pad hk _) = _
      rw [pad_value]
      simp [wordValue,prepared,StatementCircuit.Expr.eval,data]
    · simp [bits,entry,h,prepared,StatementCircuit.Expr.eval]

/-- The two arrays run on the same physical input and precede the caller's further
geometry outputs. The caller's validity bit remains the validity bit of the full program. -/
noncomputable def full (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) (rest : Frame σ (Outputs o w)) :
    Frame σ (Outputs (m*3+(count m C J A+o)) w) :=
  GeometryOutput.prepend (CableTriples.frame F hk le_rfl) (GeometryOutput.prepend (tail F hk old ports) rest)

/-- Sharing the two address circuits, the routing suffix uses at most one additional
expression node per result bit. -/
theorem tail_size (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin A → Fin n) :
    (tail F hk old ports).size ≤ (labels F).size+(SuppliedOffsets.frame F).size+(count m C J A)*w := by
  have h (i : Column m C J A) (j : Fin w) : (bits F hk old ports i j).size ≤ 1 := by
    rcases i with ((((⟨i,c⟩ | c) | c) | ⟨i,c⟩) | ⟨i,c⟩)
    all_goals simp only [bits]
    all_goals first | exact le_rfl | (split <;> first | exact le_rfl | exact le_of_eq (pad_size _ _ (fun _ => rfl) _))
  have hh := Frame.step_size_le (prepared F) (fun q : Fin (count m C J A) × Fin w =>
    bits F hk old ports (order.symm q.1) q.2) 1 (fun q => h _ _)
  simpa only [tail,prepared,Frame.withInput_size,parallelFrame_size,Fintype.card_prod,Fintype.card_fin,Nat.mul_one] using hh

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingImage
section
/-! # Physical addressing of all compiled routing subarrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open ParseBatchSort CellAddressCircuit VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {s m n C d k w J A W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Starting addresses for the geometry result ABI at frame words 6, 87, 64 and 65. -/
structure Bases where
  /-- Cable triples. -/
  cables : ℕ
  /-- Source and destination relative offsets. -/
  ends : ℕ
  /-- Canonical supplied sizes. -/
  supplied : ℕ
  /-- Scratch counters initialized to zero. -/
  counters : ℕ
  /-- Private original-site placement pairs. -/
  privatePairs : ℕ
  /-- Live grouped-port placement pairs. -/
  livePairs : ℕ

/-- All addresses are public offsets from the output allocation. -/
def bases (origin m C J : ℕ) : Bases :=
  let ends := origin+m*3
  let sizes := ends+m*2
  let counters := sizes+C
  let pp := counters+C
  ⟨origin,ends,sizes,counters,pp,pp+J*2⟩

/-- Values exported by the complete public geometry program at its actual native addresses. -/
structure Image (old : Fin J → Fin s) (ports : Fin A → Fin n) (x : σ → Bool) (origin : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Original cable order and normalized columns. -/
  cable : ∀ (i : Fin m) (c : Fin 3), mem (origin+i.val*3+c.val) = CableTriples.get (CableTriples.row F x i) c
  /-- The routing suffix's explicit physical word addressing. -/
  columns : ∀ (i : Column m C J A), mem ((bases origin m C J).ends+(order i).val) = entry F old ports x i

variable {F} {old : Fin J → Fin s} {ports : Fin A → Fin n} {x : σ → Bool} {origin : ℕ} {mem : ℕ → ℕ}
    (h : Image F old ports x origin mem)

private def endColumn (i : Fin m) (c : Fin 2) : Column m C J A := .inl (.inl (.inl (.inl (i,c))))
private def sizeColumn (c : Fin C) : Column m C J A := .inl (.inl (.inl (.inr c)))
private def countColumn (c : Fin C) : Column m C J A := .inl (.inl (.inr c))
private def privateColumn (j : Fin J) (c : Fin 2) : Column m C J A := .inl (.inr (j,c))
private def liveColumn (j : Fin A) (c : Fin 2) : Column m C J A := .inr (j,c)

include h

/-- The two source/destination slots for the cell-host scatter are in frame 87. -/
theorem Image.endAt (i : Fin m) (c : Fin 2) :
    mem ((bases origin m C J).ends+i.val*2+c.val) = value fun j =>
      (SuppliedOffsets.frame F).eval x (.inl (endpoint i c),j) := by
  have h' := h.columns (endColumn i c)
  change mem ((bases origin m C J).ends+(c.val+2*i.val)) = _ at h'
  simpa only [endColumn,entry,Nat.add_assoc,Nat.mul_comm i.val 2,Nat.add_comm c.val] using h'

/-- The total words immediately after the endpoint array provide the canonical supplied sizes. -/
theorem Image.suppliedAt (c : Fin C) :
    mem ((bases origin m C J).supplied+c.val) = value fun j => (SuppliedOffsets.frame F).eval x (.inr c,j) := by
  have h' := h.columns (sizeColumn c)
  change mem (origin+m*3+(m*2+c.val)) = _ at h'
  simpa only [sizeColumn,entry,bases,Nat.add_assoc] using h'

/-- The real prefix pass starts with a zero counter in every cell. -/
theorem Image.counterAt (c : Fin C) : mem ((bases origin m C J).counters+c.val) = 0 := by
  have h' := h.columns (countColumn c)
  change mem (origin+m*3+(m*2+C+c.val)) = 0 at h'
  simpa only [bases,Nat.add_assoc] using h'

/-- Initial private rows contain the current owner of each retained original site. -/
theorem Image.privateAt (i : Fin J) :
    Directory.ISA.placement mem (bases origin m C J).privatePairs i = ((data F x).owner (old i),0) := by
  have a := h.columns (privateColumn i 0)
  have b := h.columns (privateColumn i 1)
  change mem (origin+m*3+(m*2+C+C+(0+2*i.val))) = (data F x).owner (old i) at a
  change mem (origin+m*3+(m*2+C+C+(1+2*i.val))) = 0 at b
  exact Prod.ext (by simpa only [bases,Directory.ISA.placement,Nat.zero_add,Nat.mul_comm i.val 2,Nat.add_assoc] using a)
    (by simpa only [bases,Directory.ISA.placement,Nat.mul_comm i.val 2,Nat.add_comm 1,Nat.add_assoc] using b)

/-- A live pair directly addresses its surviving named grouped port in the final cell. -/
theorem Image.liveAt (i : Fin A) :
    Directory.ISA.placement mem (bases origin m C J).livePairs i =
      ((data F x).loc (.inr (ports i)),value fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)) := by
  have a := h.columns (liveColumn i 0)
  have b := h.columns (liveColumn i 1)
  change mem (origin+m*3+(m*2+C+C+J*2+(0+2*i.val))) = (data F x).loc (.inr (ports i)) at a
  change mem (origin+m*3+(m*2+C+C+J*2+(1+2*i.val))) = value (fun j => (SuppliedOffsets.frame F).eval x (.inl (.inr (ports i)),j)) at b
  exact Prod.ext (by simpa only [bases,Directory.ISA.placement,Nat.zero_add,Nat.mul_comm i.val 2,Nat.add_assoc] using a)
    (by simpa only [bases,Directory.ISA.placement,Nat.mul_comm i.val 2,Nat.add_comm 1,Nat.add_assoc] using b)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingHeaders
section
/-! # Frame fields for the routing result arrays

The public initialization table supplies fields 6, 7 and 11. The extended
literal header installs 64, 65 and 87, which point directly into the geometry
result. Other stage-specific fields can be selected independently.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- ABI entries for cable rows, private/live placements, and supplied wire offsets. -/
structure Header (head origin m C J : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Cable triples start at the geometry result. -/
  cables : mem (head+6) = origin
  /-- Sparse edge capacity includes hole slots. -/
  edges : mem (head+7) = m
  /-- Native cell ordinals range up to this count. -/
  cells : mem (head+11) = C
  /-- The private pairs are overwritten in place by the private prefix stage. -/
  privatePairs : mem (head+64) = (bases origin m C J).privatePairs
  /-- Live pairs already carry their final supplied offsets. -/
  livePairs : mem (head+65) = (bases origin m C J).livePairs
  /-- The cable source/destination supplied offsets follow the triples. -/
  ends : mem (head+87) = (bases origin m C J).ends

/-- Native boot copies public argument j+1 into frame slot j. -/
def core {W : ℕ} (other : Arg → Word W) (origin m C : ℕ) (i : Arg) : Word W :=
  match i.val with
  | 7 => word W origin
  | 8 => word W m
  | 12 => word W C
  | _ => other i

/-- The three array pointers carried in the 81-word extended header. -/
def extension {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81) : Word W :=
  let h := bases origin m C J
  match i.val+31 with
  | 64 => word W h.privatePairs
  | 65 => word W h.livePairs
  | 87 => word W h.ends
  | _ => other i

/-- Inputs of the other native stages can be selected independently. -/
theorem extension_other {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81)
    (outside : i.val+31 ∉ [64,65,87]) : extension other origin m C J i = other i := by
  unfold extension
  split <;> simp_all

/-- Read the routing header directly from the physical boot and extended-frame installer images. -/
theorem installed_header {W : ℕ} (pub : Arg → Word W) (ext : Fin 81 → Word W) (before : Memory W)
    (origin m C J : ℕ) (room : (bases origin m C J).livePairs < 2^W) :
    let args := core pub origin m C
    let mem := ExtendedFrame.installed (bootMemory args before 31) (args 0).val (extension ext origin m C J)
    Header (args 0).val origin m C J (readings mem) := by
  intro args mem
  have coreAt (i : Fin 31) : mem ((args 0).val+i.val) = args ⟨i.val+1,by omega⟩ := by
    have outside : (args 0).val+i.val < (args 0).val+31 := by have := i.isLt; omega
    rw [show mem ((args 0).val+i.val) = bootMemory args before 31 ((args 0).val+i.val) from
      ExtendedFrame.installed_outside _ _ _ _ (Or.inl outside)]
    simp [bootMemory,i.isLt]
  have extAt (j : Fin 81) : mem ((args 0).val+31+j.val) = extension ext origin m C J j :=
    ExtendedFrame.installed_at ..
  have v1 := congrArg Fin.val (coreAt 6)
  have v2 := congrArg Fin.val (coreAt 7)
  have v3 := congrArg Fin.val (coreAt 11)
  have v4 := congrArg Fin.val (extAt 33)
  have v5 := congrArg Fin.val (extAt 34)
  have v6 := congrArg Fin.val (extAt 56)
  dsimp only [bases] at room
  constructor
  · exact v1.trans (word_val _ _ (by omega))
  · exact v2.trans (word_val _ _ (by omega))
  · exact v3.trans (word_val _ _ (by omega))
  · simpa only [readings,Nat.add_assoc,show 31+(33 : Fin 81).val = 64 by decide] using v4.trans (word_val _ _ (by dsimp [bases]; omega))
  · simpa only [readings,Nat.add_assoc,show 31+(34 : Fin 81).val = 65 by decide] using v5.trans (word_val _ _ room)
  · simpa only [readings,Nat.add_assoc,show 31+(56 : Fin 81).val = 87 by decide] using v6.trans (word_val _ _ (by dsimp [bases]; omega))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingExport
section
/-! # Native execution exporting the routing and placement arrays

A single return of the geometry decoder supplies all addressed cable, endpoint,
supplied-count, private counter, and placement arrays, in their native word ABI.
The public frame and other inputs preceding the geometry allocation survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open RoutingISA GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort CellAddressCircuit

variable {s m n C d k w J A o u W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- The actual geometry ISA reconstructs all routing outputs and leaves the base/count
frame words below its allocation unchanged. No arrays are supplied by an oracle. -/
theorem export_runs (hk : k ≤ w) (width : w ≤ W) (old : Fin J → Fin s) (ports : Fin A → Fin n)
    (rest : VerifierNetwork.Frame σ (Outputs o w)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (s0 : Bank W) (m0 : Memory W)
    (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (fit : f.Fits W (pub 0).val) (space : st.Fits f W (pub 0).val) :
    let t := compile (full F hk old ports rest) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start st.dense src t → PhysicalInput pub m0 f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s0 m0 es z mz ∧
      traceCost es ≤ GeometryAdvice.cost W u t.size (m*3+(count m C J A+o)) w ∧
      Image F old ports input l.dest (readings mz) ∧
      (∀ i : Fin o, mz (l.dest+m*3+count m C J A+i.val) = word W (value fun j => rest.eval input (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m0 addr := by
  intro t input place physical valid
  let p := CableTriples.frame F hk (le_refl w)
  let e := tail F hk old ports
  let q := GeometryOutput.prepend e rest
  obtain ⟨es,z,mz,run,ct,first,next,preserve⟩ := GeometryOutput.prefix_runs pub mac s0 m0 f st L P l
    base start src p q pins x fit space place physical ((GeometryOutput.prepend_valid e rest input).trans valid)
  have convert (v : Fin w → Bool) : (word W (value v)).val = value v :=
    word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) width))
  refine ⟨es,z,mz,run,ct,⟨?_,?_⟩,?_,preserve⟩
  · intro i c
    have a := first (CableTriples.index i c)
    have hc := (congrArg Fin.val a).trans (convert _)
    rw [CableTriples.index_val] at hc
    exact (by simpa only [readings,Nat.add_assoc] using hc.trans (CableTriples.frame_value F hk le_rfl input i c))
  · intro col
    have a := next ((order col).castAdd o)
    simp only [q,GeometryOutput.prepend_first,Fin.val_castAdd] at a
    exact ((congrArg Fin.val a).trans (convert _)).trans (tail_value F hk old ports input col)
  · intro i
    have a := next (Fin.natAdd (count m C J A) i)
    simpa only [q,GeometryOutput.prepend_rest,Fin.val_natAdd,Nat.add_assoc] using a

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentCables
section
/-! # The actual crossing cables in the public fragment stream

A positive cable triple at a sparse ID is read on each of the two passes.
Its relative address is the start of the corresponding supplied word in
that endpoint's cell. The absolute data address uses the cell-bank base
in the current host memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube RoutingISA ParseBatchSort
open scoped Classical

variable {D C m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (l : HostScatter.Layout) (mem : ℕ → ℕ)

/-- The four words of a real crossing-end descriptor, at the actual native
base for its receiving cell. -/
noncomputable def actualQuad (side : Bool) (e : N.CrossingEdge cell) : Quad :=
  let c := (endpointCell N cell side e).val
  let start := endpointRow N cell edgeID portID side e
  ⟨c,start,mem (l.cells+2*c+1)+start,N.width e.val⟩

/-- Geometry semantics of the two cable passes on a concrete post-write
memory. Every occupied and vacant sparse ordinal is accounted for. -/
structure CableRows : Prop where
  /-- The loops visit the complete sparse geometry rectangle. -/
  count : l.count = m
  /-- Each real crossing end reads its true ordinal, span and bank pointer. -/
  crossing : ∀ side (e : N.CrossingEdge cell), cable l mem side (edgeID e.val).val =
    if 0 < N.width e.val then some (actualQuad N cell edgeID portID l mem side e) else none
  /-- Internal wires and vacant ordinals contribute no fragment. -/
  unused : ∀ side (i : Fin m), i ∉ Set.range (CableTriples.wireOrd N cell edgeID) →
    cable l mem side i.val = none

variable {s d k w J A : ℕ} (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n} {origin : ℕ} {geo : ℕ → ℕ}

private theorem ordinal_val (c : Fin C) (u : Supplied N cell c) (j : Fin (suppliedWidth N cell c u)) :
    (suppliedOrdinal N cell c edgeID portID u j).val =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u + j.val := by
  dsimp only [suppliedOrdinal,CellSlabs.ordinal,Equiv.ofBijective,Equiv.coe_fn_mk,CellSlabs.start]
  apply congrArg (· + j.val)
  exact Finset.sum_congr (Finset.ext fun _ => by simp) (fun _ _ => rfl)

/-- The full typed cable image follows from the exported geometry fields and
preservation of their five cable words per sparse slot through later writes. -/
theorem CableRows.ofImage (rep : Represents N cell aux siteID edgeID portID F x)
    (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (img : Image F old ports x origin geo) (triples : l.cables = origin)
    (ends : l.relative = (bases origin m C J).ends) (count : l.count = m)
    (keep : ∀ a, origin ≤ a → a < origin+5*m → mem a = geo a) :
    CableRows N cell edgeID portID l mem := by
  have col (i : Fin m) (j : Fin 3) :
      mem (l.cables+3*i.val+j.val) = CableTriples.get (CableTriples.row F x i) j := by
    rw [triples,Nat.mul_comm 3,keep _ (by omega) (by have := i.isLt; have := j.isLt; omega)]
    exact img.cable i j
  have off (i : Fin m) (j : Fin 2) :
      mem (l.relative+2*i.val+j.val) =
        value fun b => (SuppliedOffsets.frame F).eval x (.inl (endpoint i j),b) := by
    rw [ends,Nat.mul_comm 2,keep _ (by dsimp [bases]; omega) (by dsimp [bases]; have := i.isLt; have := j.isLt; omega)]
    exact img.endAt i j
  refine ⟨count,?_,?_⟩
  · intro side e
    let i := edgeID e.val
    have raw := CableTriples.row_crossing N cell aux siteID edgeID portID F rep codes e
    change CableTriples.row F x i = _ at raw
    have wid : l.width mem i.val = (CableTriples.row F x i).width := col i 2
    by_cases nz : 0 < N.width e.val
    · rw [ite_eq_left nz]
      rw [ite_eq_right (Nat.ne_of_gt nz)] at raw
      have src : l.cell mem i.val false = (cell (N.src e.val)).val :=
        (col i 0).trans (congrArg (fun z => CableTriples.get z 0) raw)
      have dst : l.cell mem i.val true = (cell (N.dst e.val)).val :=
        (col i 1).trans (congrArg (fun z => CableTriples.get z 1) raw)
      have width : l.width mem i.val = N.width e.val := wid.trans (congrArg Cube.LabelIndex.Cable.width raw)
      have ne : l.cell mem i.val false ≠ l.cell mem i.val true := by
        rw [src,dst]
        exact fun h => e.property (Fin.ext h)
      have atCell : l.cell mem i.val side = (endpointCell N cell side e).val := by cases side; exact src; exact dst
      let z : Fin (N.width e.val) := ⟨0,nz⟩
      have atStart : mem (l.relative+2*i.val+side.toNat) = endpointRow N cell edgeID portID side e := by
        cases side
        · refine (off i 0).trans ?_
          exact Nat.add_right_cancel ((SuppliedOffsets.source_lane N cell aux siteID edgeID portID F rep fit e z).trans
            (ordinal_val N cell edgeID portID _ (.inl ⟨e,.inl rfl⟩) z))
        · refine (off i 1).trans ?_
          exact Nat.add_right_cancel ((SuppliedOffsets.dest_lane N cell aux siteID edgeID portID F rep fit e z).trans
            (ordinal_val N cell edgeID portID _ (.inl ⟨e,.inr rfl⟩) z))
      change cable l mem side i.val = _
      simp only [cable,ne,width,Nat.ne_of_gt nz,false_or,ite_false,HostScatter.Layout.dest,atCell,atStart,actualQuad]
    · have zero : N.width e.val = 0 := Nat.eq_zero_of_not_pos nz
      rw [ite_eq_left zero] at raw
      have h : l.width mem i.val = 0 := wid.trans (congrArg Cube.LabelIndex.Cable.width raw)
      change cable l mem side i.val = _
      simp [cable,h,nz]
  · intro side i empty
    have h := CableTriples.row_unused N cell aux siteID edgeID portID F rep codes i empty
    have zero : l.width mem i.val = 0 := (col i 2).trans (congrArg (fun z => CableTriples.get z 2) h)
    simp [cable,zero]

variable {N cell edgeID portID l mem}
variable (rows : CableRows N cell edgeID portID l mem)

include rows

/-- In the bounded loop a positive fragment is equivalent to one genuine
crossing cable at that sparse ID, with its exact supplied data pointer. -/
theorem cable_some_iff {i : ℕ} (hi : i < l.count) (side : Bool) (q : Quad) :
    cable l mem side i = some q ↔ ∃ e : N.CrossingEdge cell,
      (edgeID e.val).val = i ∧ 0 < N.width e.val ∧ q = actualQuad N cell edgeID portID l mem side e := by
  let j : Fin m := ⟨i,rows.count ▸ hi⟩
  constructor
  · intro found
    by_cases hit : j ∈ Set.range (CableTriples.wireOrd N cell edgeID)
    · obtain ⟨e,he⟩ := hit
      have idEq : (edgeID e.val).val = i := congrArg Fin.val he
      have lookup := rows.crossing side e
      rw [idEq,found] at lookup
      split at lookup <;> rename_i nz
      · exact ⟨e,idEq,nz,Option.some.inj lookup⟩
      · contradiction
    · exact False.elim (by have dead := rows.unused side j hit; change cable l mem side i = none at dead; rw [found] at dead; contradiction)
  · rintro ⟨e,rfl,h,rfl⟩
    rw [rows.crossing,ite_eq_left h]

/-- Every positive physical cable end occurs in its pass, at exactly its
true slab start and current cell-bank base. -/
theorem cablePass_cover (side : Bool) (e : N.CrossingEdge cell) (nz : 0 < N.width e.val) :
    actualQuad N cell edgeID portID l mem side e ∈ (List.range l.count).filterMap (cable l mem side) := by
  apply List.mem_filterMap.mpr
  exact ⟨(edgeID e.val).val,List.mem_range.mpr (rows.count ▸ (edgeID e.val).isLt),
    (rows.crossing side e).trans (ite_eq_left nz)⟩

/-- The selected endpoints are visited in sparse cable order in each pass.
Inside any receiving cell their entire bit intervals are ordered. -/
theorem cablePass_ordered (side : Bool) (c : ℕ) :
    ((List.range l.count).filterMap (cable l mem side)).Pairwise
      (fun a b => a.cell = c → b.cell = c → a.start+a.width ≤ b.start) := by
  apply List.pairwise_filterMap.mpr
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j hi hj lt a ha b hb ac bc
  obtain ⟨e,ei,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hi) side a).mp ha
  obtain ⟨f,fj,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hj) side b).mp hb
  apply endpointRow_le N cell edgeID portID side side e f (Fin.ext (ac.trans bc.symm))
  exact Nat.add_lt_add_left ((ei.trans_lt lt).trans_eq fj.symm) _

/-- Every source fragment precedes every destination fragment that enters
the same receiving cell, independently of their sparse edge IDs. -/
theorem source_dest_ordered (c : ℕ) {a b : Quad}
    (ha : a ∈ (List.range l.count).filterMap (cable l mem false))
    (hb : b ∈ (List.range l.count).filterMap (cable l mem true))
    (ac : a.cell = c) (bc : b.cell = c) : a.start+a.width ≤ b.start := by
  obtain ⟨i,hi,hi'⟩ := List.mem_filterMap.mp ha
  obtain ⟨j,hj,hj'⟩ := List.mem_filterMap.mp hb
  obtain ⟨e,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hi) false a).mp hi'
  obtain ⟨f,_,_,rfl⟩ := (cable_some_iff rows (List.mem_range.mp hj) true b).mp hj'
  exact endpoint_source_before_dest N cell edgeID portID e f (Fin.ext (ac.trans bc.symm))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
section
/-! # The routing image at the issued directory's destination -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit

/-- Use the attained routing image at the issued destination after identifying
it with the report directory's destination. All rows, bits and RAM are retained. -/
theorem Image.atIssuedOrigin {s m n C d k w J A issued report : ℕ}
    {σ : Type*} [Fintype σ] {fields : Fields s m n C d k w σ}
    {old : Fin J → Fin s} {ports : Fin A → Fin n} {bits : σ → Bool} {ram : ℕ → ℕ}
    (image : Image fields old ports bits report ram) (same : issued = report) :
    Image fields old ports bits issued ram := by
  subst issued
  exact image

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingPlaced
section
/-! # The native geometry arrays supply the true cell-bank placement

Old descriptions and grouped ports are resolved by their retained sparse IDs.
The separate private prefix pass then places each description after supplied
words, the reserved report gap, and the earlier descriptions for the same cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open private portKey from OAI.Fused.B0330x0
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The source directory of original sites is read at the current retained vertex.
The count row and the live placement are exact network-supplied positions. -/
theorem Image.placed (original : Fin J → N.Site) (live : Fin A → P) (origin : ℕ) (mem : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin mem) :
    (∀ j : Fin J, Directory.ISA.placement mem (bases origin m C J).privatePairs j =
      ((cell (original j)).val,0)) ∧
    (∀ c : Fin C, mem ((bases origin m C J).supplied+c.val) = suppliedSize N cell c) ∧
    (∀ c : Fin C, mem ((bases origin m C J).counters+c.val) = 0) ∧
    ∀ i : Fin A, let p := live i; let c := cell (N.attach p)
      Directory.ISA.placement mem (bases origin m C J).livePairs i =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩)) := by
  refine ⟨?_,?_,img.counterAt,?_⟩
  · intro j
    exact (img.privateAt j).trans (Prod.ext ((net.owner _).trans (code _)) rfl)
  · intro c
    exact (img.suppliedAt c).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F net fit c)
  · intro i
    exact (img.liveAt i).trans (Prod.ext ((portKey N cell aux siteID edgeID portID F net _).trans (code _))
      (SuppliedOffsets.port_base N cell aux siteID edgeID portID F net fit _))

/-- The layout the fixed private-prefix program reads for these arrays. -/
def privateLayout (head origin m C J desc gap : ℕ) : PrivatePlacement.Layout :=
  ⟨head,(bases origin m C J).privatePairs,J,desc,C,m,(bases origin m C J).ends,gap⟩

/-- Its six public operands and indirect tail capacity are the installed frame fields. -/
theorem privateFields {head origin m C J desc gap : ℕ} {mem : ℕ → ℕ} (h : Header head origin m C J mem)
    (entries : mem (head+66) = J) (width : mem (head+69) = desc) (tail : mem (mem (head+92)+8) = gap) :
    (privateLayout head origin m C J desc gap).Fields mem :=
  ⟨⟨h.privatePairs,entries,width⟩,⟨h.ends,h.cells,h.edges⟩,tail⟩

/-- The computed current owners, counts and live offsets are exactly the inputs of
the proved native bank allocation, in the true team-major grouped-port order. -/
noncomputable def Image.networkPlacement (dir : Directory.Layout) (original : Fin dir.entries → N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (width : ∀ p, bits (live p) = dir.block)
    (head origin gap : ℕ) (before after : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before) {W : ℕ}
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits W before) :=
  let b := bases origin m C dir.entries
  let l := privateLayout head origin m C dir.entries dir.description gap
  let facts := img.placed N cell aux siteID edgeID portID F net code fit original (live ∘ finProdFinEquiv.symm) origin before
  Directory.PrivateBank.networkPlacement N cell edgeID portID dir l before after run room rfl rfl (cell ∘ original)
    (fun i => by
      change before (b.privatePairs+2*i.val) = (cell (original i)).val
      simpa only [Directory.ISA.placement,Nat.mul_comm i.val 2] using congrArg Prod.fst (facts.1 i))
    live width
    (fun c => by simpa only [l,privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c)
    b.livePairs
    (by dsimp only [l,b,privateLayout,bases]; rw [Nat.mul_comm 2 dir.entries])
    (by dsimp only [l,b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
        rw [Nat.mul_comm 2 m]; omega)
    (fun a => by
      let result (p : P) := ( (cell (N.attach p)).val,CellSlabs.start
        (suppliedRow N cell (cell (N.attach p)) edgeID portID) (suppliedWidth N cell (cell (N.attach p)))
        (.inr ⟨p,rfl⟩))
      have hp := facts.2.2.2 (finProdFinEquiv a)
      change Directory.ISA.placement before b.livePairs (finProdFinEquiv a).val =
        result (live (finProdFinEquiv.symm (finProdFinEquiv a))) at hp
      rw [Equiv.symm_apply_apply] at hp
      change Directory.ISA.placement before b.livePairs (a.1.val*dir.sites+a.2.val) = result (live a)
      simpa only [finProdFinEquiv_apply_val,Nat.mul_comm dir.sites,Nat.add_comm a.2.val] using hp)


end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingPrivateViews
section
/-! # The real private assignment extent and original site staging addresses

The caller's remaining output array starts after the live placement pairs.
Its first words can provide the private assignment length per cell, followed
by the staging base of every original box and the internal-wire length per
cell. These references use the same physical address scan as cable offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews CellAddressPhysical Crossing ParseBatchSort
open GeometryFrameEncoding VPVNP.VerifierNetwork

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Stable markers and sites to feed the owned-cell and original-box row producers. -/
noncomputable def privateViews (old : Fin J → Fin s) : Frame σ (Fin (C+(J+C)) × Fin w) :=
  (CellAddressViews.frame F).select fun q =>
    (Fin.addCases (fun c => .inr (.inr (1,c)))
      (Fin.addCases (fun i => .inr (.inl (old i))) (fun c => .inr (.inr (0,c)))) q.1,q.2)

/-- Appending these views leaves the geometry validity check and all subsequent words accessible. -/
noncomputable def withPrivateViews (old : Fin J → Fin s) (rest : Frame σ (Outputs o w)) :
    Frame σ (Outputs ((C+(J+C))+o) w) := GeometryOutput.prepend (privateViews F old) rest

/-- Only references to the address scan are selected. -/
theorem privateViews_size (old : Fin J → Fin s) : (privateViews F old).size = (CellAddressViews.frame F).size := rfl

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+
  CellAddresses.suppliedSize N cell c < 2^w)

include net fit

/-- The first appended array is the full private region length of each true cell,
used by the compact cell-call initializer. -/
theorem privateViews_wires (old : Fin J → Fin s) (c : Fin C) :
    value (fun j => (privateViews F old).eval x (c.castAdd (J+C),j)) =
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux := by
  simpa [privateViews] using marker_value N cell aux siteID edgeID portID F net fit c 1

/-- The second array is the absolute staging base of each retained original box. -/
theorem privateViews_site (old : Fin J → N.Site) (i : Fin J) :
    value (fun j => (privateViews F (siteID ∘ old)).eval x (Fin.natAdd C (i.castAdd C),j)) =
      CellAddresses.siteBase N cell (cell (old i)) siteID aux ⟨old i,rfl⟩ := by
  simpa [privateViews] using site_value N cell aux siteID edgeID portID F net fit (old i)

/-- The final marker array is the start of site staging after the internal cable guesses. -/
theorem privateViews_internal (old : Fin J → Fin s) (c : Fin C) :
    value (fun j => (privateViews F old).eval x (Fin.natAdd C (Fin.natAdd J c),j)) =
      CellAddresses.guessedSize N cell c := by
  simpa [privateViews] using marker_value N cell aux siteID edgeID portID F net fit c 0

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalHostHeaderAtFrameTerm
section
/-! # Using the startup frame address in a returned routing header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Packing.RoutingOutputs
open Lean Meta Elab Term

/-- Register zero contains the startup frame address. A header read using that register
therefore describes the same routing words at the startup frame. -/
theorem hostHeaderAtFrame {readFrame startup origin cables cells entries : ℕ} {memory : ℕ → ℕ}
    (address : readFrame = startup)
    (header : Header readFrame origin cables cells entries memory) :
    Header startup origin cables cells entries memory := by
  cases address
  exact header

private def startupHeader (address header : Expr) : TermElabM Expr := do
  let some equality ← whnfUntil (← inferType address) ``Eq |
    throwError "expected the returned register's frame equality"
  let some record ← whnfUntil (← inferType header) ``Header |
    throwError "expected the observed routing header"
  let fields := record.getAppArgs
  let args := #[fields[0]!, equality.getAppArgs[2]!] ++ fields.extract 1 fields.size
  return mkAppN (mkConst ``hostHeaderAtFrame) (args ++ #[address, header])

/-- Reindex just the observed header by the numerical frame value in its processor. -/
elab (name := headerAtHostFrame) "headerAtHostFrame% " address:term:max source:term:max : term => do
  startupHeader (← elabTerm address none) (← elabTerm source none)

/-- Return the original private-layout bound and the header at the startup frame from the
pointwise publication at the same exterior and team. -/
elab (name := hostSetupAtFrame) "hostSetupAtFrame% " address:term:max publication:term:max : term => do
  let current ← elabTerm publication none
  let fit := mkProj ``And 0 current
  let header ← startupHeader (← elabTerm address none) (mkProj ``And 0 (mkProj ``And 1 current))
  return mkAppN (mkConst ``And.intro) #[← inferType fit, ← inferType header, fit, header]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
section
/-! # Matching a returned header to the operands of a native call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Packing.RoutingOutputs

private theorem onRegisteredWords {h₀ o₀ e₀ c₀ n₀ : ℕ} {m₀ : ℕ → ℕ}
    {h₁ o₁ e₁ c₁ n₁ : ℕ} {m₁ : ℕ → ℕ}
    (head : h₀=h₁) (origin : o₀=o₁) (edges : e₀=e₁) (cells : c₀=c₁)
    (entries : n₀=n₁) (memory : m₀=m₁) (observed : Header h₀ o₀ e₀ c₀ n₀ m₀) :
    Header h₁ o₁ e₁ c₁ n₁ m₁ := by
  cases head; cases origin; cases edges; cases cells; cases entries; cases memory
  exact observed

/-- Use a returned routing header at the six operands requested by its caller.
The frame address, directory origin, two geometry sizes, entry count and memory
are checked separately so the selected calendar remains folded. -/
def routingHeaderOnOperands (receipt requested : Expr) : MetaM Expr := do
  let some returned ← whnfUntil (← inferType receipt) ``Header
    | throwError "expected a routing header from the actual return"
  let some required ← whnfUntil requested ``Header
    | throwError "expected the routing header of the native call"
  let stored := returned.getAppArgs
  let given := required.getAppArgs
  let mut same := #[]
  for left in stored, right in given, index in [:stored.size] do
    unless ← isDefEq left right do
      throwError "the returned routing header differs from its native call at operand {index}"
    same := same.push (← mkEqRefl left)
  return mkAppN (mkConst ``onRegisteredWords) (stored ++ given ++ same ++ #[receipt])

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingPrefix
section
/-! # Executing the private-prefix pass on the emitted geometry words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P)

private theorem prefix_le (owners : ℕ → ℕ) (desc i c : ℕ) : PrivatePlacement.prefixCounts owners desc i c ≤ i*desc := by
  unfold PrivatePlacement.prefixCounts
  calc
    _ ≤ ∑ _j ∈ Finset.range i, desc := Finset.sum_le_sum fun j _ => by split <;> omega
    _ = i*desc := by simp

include net code fit

/-- Numerical address room and the real emitted owners/counts imply every bounded-word
premise of the native placement loop. -/
theorem Image.privateFit {W : ℕ} (head origin desc gap : ℕ) (before : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (headRoom : head+92 < 2^W) (control : before (head+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    (privateLayout head origin m C J desc gap).Fits W before := by
  let b := bases origin m C J
  let l := privateLayout head origin m C J desc gap
  have h := img.placed N cell aux siteID edgeID portID F net code fit original live origin before
  have owner (i : Fin J) : l.owner before i = (cell (original i)).val := by
    simpa only [l,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val] using
      congrArg Prod.fst (h.1 i)
  constructor
  case frame => exact headRoom
  case control => exact control
  case owners => intro i hi; rw [owner ⟨i,hi⟩]; exact Fin.isLt _
  case values =>
    intro i hi
    let p : Fin J := ⟨i,hi⟩
    let c := cell (original p)
    have a := owner p
    have total := h.2.1 c
    have initial : l.supplied = b.supplied := by dsimp [l,b,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have charge := bankRoom c
    have one := prefix_le (l.owner before) desc i c.val
    have bound := Nat.mul_le_mul_right desc (show i+1 ≤ J from hi)
    rw [Nat.add_mul,Nat.one_mul] at bound
    change before (l.supplied+l.owner before i)+gap+PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i) < 2^W ∧
      PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i)+desc < 2^W
    change l.owner before i = c.val at a
    rw [a,initial,total]
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
  all_goals omega

/-- Start at the real reconstructed word memory. The fixed prefix program returns
the true per-cell description placement with its linear tick charge. -/
theorem Image.private_run {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s₀ : Bank W) (mz : Memory W) (origin desc gap : ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mz))
    (header : Header (pub 0).val origin m C J (readings mz))
    (entries : readings mz ((pub 0).val+66) = J) (descField : readings mz ((pub 0).val+69) = desc)
    (gapField : readings mz (readings mz ((pub 0).val+92)+8) = gap)
    (headRoom : (pub 0).val+92 < 2^W) (control : readings mz ((pub 0).val+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    let l := privateLayout (pub 0).val origin m C J desc gap
    BoundedRun pub mac PrivatePlacement.program s₀ mz (PrivatePlacement.setup.slots+(J*15+1))
      (fun z => l.Image (readings mz) J z.mem) := by
  intro l
  apply PrivatePlacement.run_program pub mac l s₀ mz
    (img.privateFit N cell aux siteID edgeID portID F net code fit original live (pub 0).val origin desc gap
      (readings mz) headRoom control arrayRoom bankRoom) rfl (privateFields header entries descField gapField)
  intro c hc
  simpa only [l,privateLayout,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using
    img.counterAt ⟨c,hc⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOpaqueDelivery
section
/-! # The physical read address of an opaque cell-packet box

The private placement pass writes a relative offset for each original row.
Frame 72 supplies its owning cell's receive-bank base, while frame 64
supplies the native row. The received literal occupies that absolute address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing Packing.Directory RoutingISA

/-- Absolute pointer read by the cell geometry for original description row `j`. -/
def opaquePointer (bank supply owners : ℕ → ℕ) (gap description j : ℕ) : ℕ :=
  bank (owners j) + supply (owners j) + gap + PrivatePlacement.prefixCounts owners description j (owners j)

/-- Read the current destination cell and relative placement from frame 64 and
its two-word receive-bank directory from frame 72. -/
def opaqueFrameSlot (mem : ℕ → ℕ) (frame j : ℕ) : ℕ :=
  let p := ISA.placement mem (mem (frame+64)) j
  mem (mem (frame+72)+2*p.1+1) + p.2

/-- The completed native pass writes both coordinates of each real description
row. Its relative offset is the supplied count, report gap, and preceding widths. -/
theorem opaquePlacement (l : PrivatePlacement.Layout) {w : ℕ} {before placed : ℕ → ℕ}
    (image : l.Image before l.entries placed) (fit : l.Fits w before) (j : Fin l.entries) :
    ISA.placement placed l.raw j =
      (l.owner before j, before (l.supplied+l.owner before j)+l.gap+
        PrivatePlacement.prefixCounts (l.owner before) l.desc j (l.owner before j)) := by
  exact Prod.ext (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using image.owner_eq fit j.isLt)
    (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using image.slots j.val j.isLt)

/-- Reading both physical frame pointers agrees with the address computed from
the bank layout and prefix of original rows. Only the two words of this real
placement row and the indicated receive-bank word are used. -/
theorem opaqueFrameSlot_eq (l : PrivatePlacement.Layout) {w : ℕ} (before placed mem : ℕ → ℕ)
    (image : l.Image before l.entries placed) (fit : l.Fits w before)
    (bank supply : ℕ → ℕ) (j : Fin l.entries) (ptr : mem (l.frame+64) = l.raw)
    (row : ISA.placement mem l.raw j = ISA.placement placed l.raw j)
    (recv : mem (mem (l.frame+72)+2*(l.owner before j)+1) = bank (l.owner before j))
    (sup : before (l.supplied+l.owner before j) = supply (l.owner before j)) :
    opaqueFrameSlot mem l.frame j = opaquePointer bank supply (l.owner before) l.gap l.desc j := by
  simp only [opaqueFrameSlot,ptr,row,opaquePlacement l image fit j,recv,sup,opaquePointer]
  ac_rfl

open Crossing Packing.CellAddresses

/-- The same pointer in the compact mathematical cell bank. The ordered
reservation consists of supplied network words, the report gap, and originals. -/
theorem opaquePointer_eq_bank {D C m n entries : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (origin : Fin entries → N.Site) (bank supply owners : ℕ → ℕ) (gap desc : ℕ)
    (names : ∀ j : Fin entries, owners j.val = (cell (origin j)).val)
    (count : ∀ c : Fin C, supply c.val = suppliedSize N cell c) (j : Fin entries) :
    let sc := Sum.elim (fun a : PrivateBank.SuppliedWord N cell => a.1) (id : Fin C → Fin C)
    let sw := Sum.elim (PrivateBank.supplyWidth N cell) (fun _ : Fin C => gap)
    let si := PrivateBank.reserveID (C := C) (PrivateBank.suppliedID N cell edgeID portID)
    opaquePointer bank supply owners gap desc j =
      bank (cell (origin j)).val + DataSlabs.base (Sum.elim sc (cell ∘ origin))
        (PrivateBank.numbered si) (Sum.elim sw (fun _ => desc)) (.inr j) := by
  intro sc sw si
  rw [PrivateBank.base_private sc (cell ∘ origin) si sw desc owners names j]
  rw [PrivateBank.reservedSize,PrivateBank.dataSlabs_size]
  simp only [opaquePointer,names,count,Function.comp_apply,Nat.add_assoc]

end CellPacketGeometry.History

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA CellPacketGeometry.History

variable {D s m n C d k w J A : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin J → N.Site) (live : Fin A → P) (frame origin desc gap : ℕ)
    (before placed mem : ℕ → ℕ)
local notation3 "l" => privateLayout frame origin m C J desc gap

include net code fit in
/-- Readback of the absolute opaque address using the physical network image.
The true owner and the supplied-word count come from the exported address
frame. The only post-placement words used are the row pair and bank pointer. -/
theorem Image.opaqueFrameSlot (geo : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (image : (l).Image before J placed) (room : (l).Fits w before)
    (bank : Fin C → ℕ) (j : Fin J) (ptr : mem (frame+64)=(l).raw)
    (row : Directory.ISA.placement mem (l).raw j = Directory.ISA.placement placed (l).raw j)
    (recv : mem (mem (frame+72)+2*(cell (original j)).val+1) = bank (cell (original j))) :
    CellPacketGeometry.History.opaqueFrameSlot mem frame j =
      bank (cell (original j)) + suppliedSize N cell (cell (original j)) + gap +
        PrivatePlacement.prefixCounts ((l).owner before) desc j (cell (original j)).val := by
  have facts := geo.placed N cell aux siteID edgeID portID F net code fit original live origin before
  have owns : (l).owner before j.val = (cell (original j)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm j.val 2]
      using congrArg Prod.fst (facts.1 j)
  have count : before ((l).supplied+(cell (original j)).val) = suppliedSize N cell (cell (original j)) := by
    simpa only [privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m]
      using facts.2.1 (cell (original j))
  simp only [CellPacketGeometry.History.opaqueFrameSlot,ptr,row,opaquePlacement (l) image room j,owns,count,recv]
  change bank _ + (suppliedSize N cell _ + gap + _) = _
  ac_rfl

end Packing.RoutingOutputs

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (header cap : ℕ) (fs : Fin D.entries → List Factor) (tally : Fin D.entries → List Bool)
variable (fit : Fits P lib r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation3 "strings" => fun j : Fin D.entries => Source.siteWithTally (description := D.description) header cap (fs j) (tally j)
local notation3 "start" => freeStart P lib r w n
local notation3 "wired" => wiring P lib (S.joint D start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable (l : PrivatePlacement.Layout) (before placed : ℕ → ℕ)
local notation3 "pp" => Packing.Directory.ISA.placement placed l.raw

/-- The true joint processor literal, including its separate tally suffix, is
received at exactly the pointer computed by the history geometry. The readback
follows the protected local copy or checked remote relay of the native directory. -/
theorem joint_opaquePointer_delivered (image : l.Image before l.entries placed) (placedFit : l.Fits w before)
    (entries : l.entries = D.entries) (desc : l.desc = D.description)
    (delivery : ReturnedDelivery (wired) pin ext wire D (pp) lp team origin stride H PL)
    (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (volume : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (j : Fin D.entries) (bodyRoom : (Source.boxBody (fs j)).length ≤ cap)
    (tallyRoom : header+cap+(tally j).length ≤ D.description) :
    Source.Delivered (description := D.description) (readings (H (team (l.owner before j))).history.val.2.2)
      (opaquePointer (fun c => origin+c*stride) (fun c => before (l.supplied+c)) (l.owner before)
        l.gap D.description j) header (fs j) := by
  have coords := opaquePlacement l image placedFit (Fin.cast entries.symm j)
  change (pp) j = _ at coords
  apply (Source.siteWithTally_read _ _ header cap (fs j) (tally j) bodyRoom tallyRoom ?_).1
  intro b
  have bit := joint_private_received P lib S D pack boot geom bootBits geomBits strings fit pin ext wire
    (pp) lp team origin stride H ib hb sb delivery room teams tail short volume j b
  have ownerEq : ((pp) j).1 = l.owner before j := congrArg Prod.fst coords
  rw [ownerEq] at bit
  have word := congrArg Fin.val bit
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))] at word
  simpa only [coords,Fin.val_cast,desc,opaquePointer,readings,Nat.add_assoc] using word

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreeCell
section
/-! # Cell-local argument addresses for the delivered grouped free bank

The sparse geometry emitter gives each real grouped port its current
cell and supplied offset. The subsequent private placement pass keeps
these live rows. Therefore the fine box's ordinary cell-macro port
lookup reads precisely that receiver address for every private choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs RoutingISA RoutingISA.Transmission
open VPVNP.BurstRAM
open scoped Classical

variable {D R V g C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- Actual live argument offsets in the compact per-cell supplied block. -/
def LivePlacement (lp : ℕ → ℕ × ℕ) : Prop := ∀ a : FreeBlock R V,
  let c := cell (N.attach a)
  lp (a.1.val*V+a.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
    (suppliedWidth N cell c) (.inr ⟨a,rfl⟩))

variable {s d k w J : ℕ} (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    {σ : Type} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The emitted live offsets and their physical owners still agree with the
same sewn network after the genuine private-placement pass. -/
theorem live_placement_of_image (net : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (old : Fin J → N.Site) (head origin desc gap : ℕ) (before after : ℕ → ℕ)
    (image : Image F (siteID ∘ old) (portID ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J after) :
    LivePlacement N cell edgeID portID (Directory.ISA.placement after (bases origin m C J).livePairs) := by
  let base := (bases origin m C J).livePairs
  let l := privateLayout head origin m C J desc gap
  have keep (addr : ℕ) (ha : base ≤ addr) : after addr = before addr := by
    apply run.outside
    · intro j hj
      dsimp only [base,bases] at ha
      dsimp only [privateLayout,bases]
      omega
    · right
      dsimp only [base,bases] at ha
      dsimp only [PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied,privateLayout,bases]
      omega
  intro a
  let z := a.1.val*V+a.2.val
  have hpos : (finProdFinEquiv a).val = z := by
    dsimp [z,finProdFinEquiv]
    ac_rfl
  have h := (image.placed N cell aux siteID edgeID portID F net code fit old finProdFinEquiv.symm origin before).2.2.2
    (finProdFinEquiv a)
  let result (p : FreeBlock R V) := ((cell (N.attach p)).val,CellSlabs.start
    (suppliedRow N cell (cell (N.attach p)) edgeID portID) (suppliedWidth N cell (cell (N.attach p)))
    (.inr ⟨p,rfl⟩))
  change Directory.ISA.placement before base (finProdFinEquiv a).val =
    result (finProdFinEquiv.symm (finProdFinEquiv a)) at h
  rw [Equiv.symm_apply_apply,hpos] at h
  refine Eq.trans ?_ h
  apply Prod.ext
  · exact keep _ (Nat.le_add_right ..)
  · exact keep _ (by change base ≤ base+z*2+1; omega)

variable {W : ℕ} (H : Fin (R+1) → TeamHistory W) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)

/-- Full supplied vector at the physical RAM base of one receiving cell. -/
def nativeSupplied (c : Fin C) : Fin (suppliedSize N cell c) → Bool :=
  fun j => decide (((H (owner c.val)).history.val.2.2 (origin+c.val*stride+j.val)).val = 1)

private theorem port_start {P U : Type} [Fintype P] {sizes : P → ℕ} (N : Network D P sizes)
    (cell : N.Site → U) (c : U) (ei : N.Edge ↪ Fin m) (pi : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val}) (j : Fin (sizes p.val))
    (f : Fintype (Supplied N cell c)) :
    (port N cell c ei pi v p j).val = @CellSlabs.start _ f (suppliedRow N cell c ei pi)
      (suppliedWidth N cell c) (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩)+j.val := by
  dsimp only [port,suppliedOrdinal,CellSlabs.ordinal,Equiv.ofBijective,Equiv.coe_fn_mk,CellSlabs.start]
  change _ + j.val = _ + j.val
  apply congrArg (· + j.val)
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro a _
  rfl

set_option maxHeartbeats 700000 in
/-- The cell's actual sparse argument lookup agrees with its grouped
receiver buffer for all internal choices, staged box values and lanes. -/
theorem cell_reads_received (lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID portID lp)
    (c : Fin C) (inside : Fin (guessedSize N cell c) → Bool) (stage : Fin (siteSize N cell c aux) → Bool)
    (v : {v : N.Site // cell v = c}) (p : {p : FreeBlock R V // N.attach p = v.val}) (j : Fin g) :
    CellSparse.lookup (bank N cell c aux inside stage (nativeSupplied N cell H owner origin stride c))
        (portBase N cell c edgeID portID aux v p+j.val) = receivedBank lp owner origin stride H p.val j := by
  have placed (a : FreeBlock R V) (c : Fin C) (hc : cell (N.attach a) = c) :
      lp (a.1.val*V+a.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
        (suppliedWidth N cell c) (.inr ⟨a,hc⟩)) := by
    subst c
    exact placement a
  have hc := (congrArg cell p.property).trans v.property
  rw [port_at]
  unfold receivedBank receivedWord nativeSupplied
  rw [placed p.val c hc]
  have hv : (port N cell c edgeID portID v p j).val =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p.val,hc⟩)+j.val := by
    exact port_start N cell c edgeID portID v p j _
  let observe (a : ℕ) := decide (((H (owner c.val)).history.val.2.2 a).val = 1)
  apply congrArg observe
  rw [hv]
  simp only [Nat.add_assoc]

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentLanes
section
/-! # Bit positions of live fragment rows in the final supplied bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.Directory Packing.CellAddresses
open scoped Classical

variable {R r w link V g entries desc : ℕ}

/-- Final cell and supplied-bank displacement of a lane of the original grouped word. -/
def laneAddress (lp : ℕ → ℕ × ℕ) (a : Σ _ : FreeBlock R V, Fin g) : ℕ × ℕ :=
  let place := lp (a.1.1.val*V+a.1.2.val)
  (place.1,place.2+a.2.val)

/-- Every bit in a positive live row is the placed lane of the original processor
and field that the row names. The field bit is exactly the source offset plus the
position within the emitted slice. -/
theorem live_row_lane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (lp : ℕ → ℕ × ℕ) (t : Fin (R+1)) (p : Fin r) (f : Fin 2) (k : ℕ)
    (off : Fin ((freeDirectory R r w link V g entries desc).liveRow lp t p f k).width) :
    let row := (freeDirectory R r w link V g entries desc).liveRow lp t p f k
    ∃ j : Fin w, row.offset+off.val = j.val ∧
      (row.cell,row.slot+off.val) = laneAddress lp (freeLane hg room (fromField t p f j)) := by
  intro row
  let start := p.val*(2*w+R*link)+f.val*(w+R*link)
  let sl := slice start w g k
  let pos := sl.1+off.val
  let d := freeDirectory R r w link V g entries desc
  have hstart : p.val*d.stride + f.val*(d.literal+(d.teams-1)*d.link) = start := by
    simp [d,start,freeDirectory,Layout.stride]
  have hwidth : row.width = sl.2 := by
    change (slice _ w g k).2 = sl.2
    rw [hstart]
  have hl := (mem_slice_iff start w g k pos).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left (off.isLt.trans_eq hwidth) _⟩
  let j : Fin w := ⟨pos-start,by omega⟩
  have hj : freeFieldOrdinal p f j R link = pos := by
    change start+(pos-start) = pos
    exact Nat.add_sub_of_le hl.1
  have hdiv : pos/g = start/g+k :=
    (Nat.div_eq_iff hg).mpr ⟨hl.2.2.1,by have := hl.2.2.2; omega⟩
  have ha := freeLane_field hg room t p f j
  let a := freeLane hg room (fromField t p f j)
  change a.1.1 = t ∧ a.1.2.val = freeFieldOrdinal p f j R link/g ∧
    a.2.val = freeFieldOrdinal p f j R link%g at ha
  rw [hj,hdiv] at ha
  have hmod := Nat.div_add_mod' pos g
  rw [hdiv] at hmod
  have hleft : start ≤ sl.1 := le_max_left ..
  have hblock : (start/g+k)*g ≤ sl.1 := le_max_right ..
  refine ⟨j,?_,?_⟩
  · change (slice _ w g k).1-_+off.val = pos-start
    rw [hstart]
    change sl.1-start+off.val = pos-start
    dsimp only [pos]
    omega
  · change ((lp (t.val*V+(_/g+k))).1,(lp (t.val*V+(_/g+k))).2 +
      ((slice _ w g k).1-(_/g+k)*g) + off.val) =
      ((lp (a.1.1.val*V+a.1.2.val)).1,(lp (a.1.1.val*V+a.1.2.val)).2+a.2.val)
    rw [hstart,ha.1,ha.2.1,ha.2.2]
    change (_, _ + (sl.1-(start/g+k)*g) + off.val) = (_, _ + pos%g)
    congr 1
    dsimp only [pos] at hmod ⊢
    omega

variable {D C m n : ℕ} (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)

/-- The whole grouped word fits before the end of the actual compact supplied bank. -/
theorem live_base_fits {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp)
    (supplied : ℕ → ℕ) (counts : ∀ c : Fin C, supplied c.val = suppliedSize N cell c) (a : FreeBlock R V) :
    let dest := lp (a.1.val*V+a.2.val)
    dest.2+g ≤ supplied dest.1 := by
  intro dest
  have h := place a
  let c := cell (N.attach a)
  change lp _ = (c.val,_) at h
  change (lp _).2+g ≤ supplied (lp _).1
  rw [h,counts]
  apply (CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨a,rfl⟩)).trans_eq
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

/-- Distinct original team/site/lane indices stay distinct in the compact
supplied bank, including co-located words from different teams. -/
theorem laneAddress_injective {lp : ℕ → ℕ × ℕ} (place : LivePlacement N cell edgeID portID lp) :
    Function.Injective (laneAddress (R := R) (V := V) (g := g) lp) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change ((lp (a.1.val*V+a.2.val)).1,(lp (a.1.val*V+a.2.val)).2+i.val) =
    ((lp (b.1.val*V+b.2.val)).1,(lp (b.1.val*V+b.2.val)).2+j.val) at h
  have placed (p : FreeBlock R V) (c : Fin C) (hc : cell (N.attach p) = c) :
      lp (p.1.val*V+p.2.val) = (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID)
        (suppliedWidth N cell c) (.inr ⟨p,hc⟩)) := by
    subst c
    exact place p
  have hh := congrArg Prod.fst h
  rw [place a,place b] at hh
  let c := cell (N.attach a)
  have hc : cell (N.attach b) = c := (Fin.ext hh).symm
  let x : Supplied N cell c := .inr ⟨a,rfl⟩
  let y : Supplied N cell c := .inr ⟨b,hc⟩
  rw [placed a c rfl,placed b c hc] at h
  have hoff := congrArg Prod.snd h
  let ord := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
  have eq : ord ⟨x,i⟩ = ord ⟨y,j⟩ := Fin.ext hoff
  have same := ord.injective eq
  have hw := congrArg Sigma.fst same
  have hab : a = b := congrArg Subtype.val (Sum.inr.inj hw)
  have hij := congrArg (fun z : Σ u, Fin (suppliedWidth N cell c u) => z.2.val) same
  subst b
  exact congrArg (Sigma.mk a) (Fin.ext hij)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end
