-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0348a
import OAI.Fused.B0316
import OAI.Fused.B0176
import OAI.Computability.BorderVNP.DiagonalExternalSewFields

-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRouteRows
section
/-! # Public site-route rows passed between physical epochs

The move field is a finite relative table index. Addresses use actual deck
coordinates at the current level. Each physical cable, including a frozen
or zero-width one, keeps its own public occupancy bit and endpoint pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open Shortening.PublicEndpoints Shortening.PublicSegments VPVNP.VerifierNetwork
open scoped Classical

/-- Per-cable occupancy and one-hot moves, followed by the charge mask, site
address bank, and stable endpoint and width columns. -/
abbrev Pins (Move : Type*) (q l V E w : ℕ) :=
  (Fin E × (Unit ⊕ Move)) ⊕ Raw (ProductSlots q l) V E w w

variable {D q d w : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ} {I : Type*} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A public physical boundary represents the chosen integral motion of each
nonlocal cable and all stable names and pointers of the routed pack. -/
structure Ready (x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool) : Prop where
  /-- Dynamic source, target and width values for all rows, including holes. -/
  names : PublicEndpoints.Represents p.layout row.site row.edge dummy (fun j => x (.inr (.inr j)))
  /-- The old site position supplies the reduced integral origin, in the specified factor order. -/
  origins : ∀ v j, x (.inr (.inr (.inl (row.site v,j)))) =
    productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1))) j
  /-- Every original cable has its public row, including a real wire of width zero. -/
  present : ∀ i, x (.inl (i,.inl ())) = true ↔ i ∈ Set.range row.edge
  /-- The subdivision decision for each real cable is exactly the chosen site routing. -/
  active : ∀ e, x (.inr (.inl (row.edge e))) = r.active e
  /-- A vacant stripe receives no subdivisions. -/
  hole : ∀ i, i ∉ Set.range row.edge → x (.inr (.inl i)) = false
  /-- The finite move selector identifies the exact integral motion on each active cable. -/
  move : ∀ e (he : r.active e) t, x (.inl (row.edge e,.inr t)) = decide (t = r.step e he)

/-- A shared endpoint lookup, together with the original route row inputs. -/
noncomputable def endpoints (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    Frame (Pins Move q d V E w) (Pins Move q d V E w ⊕ ((Fin E × Bool) × ProductSlots q d)) :=
  (((PublicEndpoints.join (ProductSlots q d) w fit).select Sum.inr).subst
    (Frame.initial fun j => .inr (.inr j))).withInput

/-- The product address joined from the source (or target) of a physical cable. -/
theorem endpoints_origin {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w) (e : p.layout.Edge) (side : Bool) (j : ProductSlots q (d+1)) :
    (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x (.inr ((row.edge e,side),j)) =
      productWires (d+1) (fun i => (r.origin (if side then p.layout.src e else p.layout.dst e) (enum i) : Deck (d+1))) j := by
  let vals := fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w => x (.inr (.inr v))
  have hx : (Frame.initial fun v : PublicEndpoints.Inputs (ProductSlots q (d+1)) s.sites s.edges w w =>
      (.inr (.inr v) : Pins (allowedMoves I L) q (d+1) s.sites s.edges w)).eval x = vals := funext fun _ => by simp [vals]
  have he := PublicEndpoints.join_occupied p.layout row.site row.edge dummy fit ready.names e
  simp only [endpoints,Frame.withInput_eval_inr,Frame.subst_eval,Frame.select_eval,hx]
  cases side
  · exact (he.2.1 j).trans (ready.origins _ j)
  · exact (he.1 j).trans (ready.origins _ j)

/-- Only the single sparse batched join is charged for the dynamic endpoint addresses. -/
theorem endpoints_size (q d V E w : ℕ) (Move : Type*) [Fintype Move] (fit : V ≤ 2^w) :
    (endpoints q d V E w Move fit).size ≤
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+Fintype.card (ProductSlots q d)+1)^3 := by
  simpa [endpoints] using PublicEndpoints.join_size (cables := E) (ProductSlots q d) w fit

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicBottomCapacity
section
/-!
# Bottom grid rows and the actual site moves at the start of an epoch

The repeated public grid keeps one site per product tile and one cable per
directed neighbor per tile. Repetition multiplies the cable width, without
adding any cable identifiers. For every nonlocal cable its public direction
gives an explicit allowed integral move with the recorded endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The actual directed-neighbor public rectangle. -/
def gridShape (tiles directions : ℕ) : Shape := ⟨tiles,tiles*directions⟩

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- The public grid used for the repeated polynomial batch, with its literal
neighbor channels and per-channel binary widths. -/
noncomputable abbrev grid :=
  (GridPlacement.publicGrid position (DeckGrid.step q (z+1)) input order bits s hops).repeatGrid copies

/-- The physical bottom rows are identified by the given tile order, followed
by the public direction number within each tile. -/
noncomputable def gridRows : Rows (gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (Direction q)))
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction q))).trans finProdFinEquiv).toEmbedding

/-- The actual batch compiler uses the same stable rows for all copy counts. -/
noncomputable def batchGridRows {D q depth m r : ℕ} (copies : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Rows (gridShape (Fintype.card (Fin q → Deck (depth+2))) (Fintype.card (Direction q)))
      ((DeckGrid.batchGrid q depth m r order position).repeatGrid copies) :=
  gridRows position finProdFinEquiv order

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

/-- The integral lift of a public directed neighbor, in the physical factor ordering. -/
noncomputable def liftDirection (a : Direction q) : I → gamma 1 :=
  fun i => if enum.symm i = a.1 then ⟨a.2.val,routingGenerators_mem _ a.2.property⟩ else 1

omit [Fintype I] in
/-- Each integral letter reduces to its actual deck-grid channel. -/
theorem liftDirection_reduce (a : Direction q) (d : ℕ) (i : I) :
    (liftDirection enum a i : Deck d) = DeckGrid.step q d a (enum.symm i) := by
  by_cases h : enum.symm i = a.1 <;> simp [liftDirection,DeckGrid.step,productStep,h]

/-- All nonlocal public neighbor channels have genuine allowed integral moves.
The tile at their terminal endpoint is obtained by right multiplication. -/
noncomputable def gridRoutes {R : Type*} (table :
    (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R)
    {L : ℝ} (allows : ∀ a : I → gamma 1, a ≠ 1 → (∀ i, a i = 1 ∨ (a i).val ∈ routingGenerators) →
      a ∈ allowedMoves I L) : SiteRoutes (Pack.mk _ table) I z L := by
  let M := grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)
  let origin (v : M.Site) (i : I) := (v (enum.symm i)).out
  let active (e : M.Edge) := decide (DeckGrid.step q (z+1) e.2 ≠ 1)
  have lift (e : M.Edge) (ha : active e = true) : liftDirection enum e.2 ∈ allowedMoves I L := by
    apply allows
    · intro he
      have dne : DeckGrid.step q (z+1) e.2 ≠ 1 := of_decide_eq_true ha
      apply dne
      funext i
      have hi := liftDirection_reduce enum e.2 (z+1) (enum i)
      simpa [he] using hi.symm
    · intro i
      by_cases h : enum.symm i=e.2.1 <;> simp [liftDirection,h,e.2.2.property]
  refine ⟨origin,active,fun e he => ⟨_,lift e he⟩,?_⟩
  intro e he
  funext i
  change (↑(((e.1 * DeckGrid.step q (z+1) e.2) (enum.symm i)).out) : Deck (z+1)) =
    ↑((e.1 (enum.symm i)).out) * ↑(liftDirection enum e.2 i)
  rw [QuotientGroup.out_eq',QuotientGroup.out_eq',liftDirection_reduce]
  rfl

include enum in
/-- One catalog budget supplies these grid routes at every depth and for
arbitrary public widths and private site tables. -/
theorem exists_grid_budget (h : ℝ) : ∃ L > 0, ∀ {R : Type*}
    (table : (grid position input order (bits := bits) (s := s) (hops := hops) (copies := copies)).Tables R),
    ∃ r : SiteRoutes (Pack.mk _ table) I z L, ∀ c, r.active c = decide (DeckGrid.step q (z+1) c.2 ≠ 1) := by
  obtain ⟨L,hL,hgen,_⟩ := exists_move_budget (I := I) h
  exact ⟨L,hL,fun t => ⟨gridRoutes position input order enum t hgen,fun _ => rfl⟩⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicBottomFrame
section
/-!
# Initial public route rows of the repeated physical grid

All geometric coordinates, endpoint pointers, widths and integral neighbor
steps of the bottom public layout are fixed before the profile input. Two
shared Boolean constants supply the literal bits of this routed grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Packing Cover Cover.AddressCircuit Crossing Epoch Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints VPVNP.VerifierNetwork Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D q d w : ℕ} {P K I : Type*} {bits : P → ℕ} [Fintype I] {L : ℝ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L)
    {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)

/-- A routed public layout can be installed at the bottom of the history by
two shared constant gates. All vacant route names stay inactive. -/
theorem ready_constant_frames (σ : Type*) [Fintype σ]
    (fit : s.sites ≤ 2^w) (small : ∀ e, p.layout.width e < 2^w) :
    ∃ f : Frame σ (Pins (allowedMoves I L) q (d+1) s.sites s.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready enum p r row dummy (f.eval x) := by
  let org (v : p.layout.Site) := productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))
  let data := Function.extend row.site org (fun _ _ => false)
  let names := layoutInput p.layout row.site row.edge dummy w w data
  let act := Function.extend row.edge r.active (fun _ => false)
  let chosen (e : p.layout.Edge) (t : allowedMoves I L) :=
    if he : r.active e then decide (t = r.step e he) else false
  let move := Function.extend row.edge chosen (fun _ _ => false)
  let fixed : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool :=
    Sum.elim (fun j => Sum.elim (fun _ => decide (j.1 ∈ Set.range row.edge)) (move j.1) j.2)
      (Sum.elim act names)
  let f := (constants σ).select fun j => Sum.inr (fixed j)
  refine ⟨f,by simpa [f] using constants_size σ,?_⟩
  intro x
  have eq : f.eval x = fixed := by
    funext j
    rw [show f.eval x j = (constants σ).eval x (Sum.inr (fixed j)) from Frame.select_eval _ _ _ _,constants_eval]
    rfl
  rw [eq]
  refine ⟨represents_layoutInput p.layout row.site row.edge dummy data fit small,?_,?_,?_,?_,?_⟩
  · intro v j
    change data (row.site v) j = org v j
    exact congrFun (row.site.injective.extend_apply org (fun _ _ => false) v) j
  · intro i
    change decide (i ∈ Set.range row.edge) = true ↔ i ∈ Set.range row.edge
    simp
  · intro e
    change act (row.edge e) = r.active e
    exact row.edge.injective.extend_apply r.active (fun _ => false) e
  · intro i hi
    change act i = false
    exact Function.extend_apply' r.active (fun _ => false) i hi
  · intro e he t
    change move (row.edge e) t = decide (t = r.step e he)
    exact (congrFun (row.edge.injective.extend_apply chosen (fun _ _ => false) e) t).trans (by simp only [chosen,dite_eq_left he])

variable {J : Type} [Fintype J] (coords : Fin q ≃ J)
variable {z leaves copies lanes hops : ℕ} {Port : Type} {width : Port → ℕ}
    (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (input : Port ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

/-- Bottom of the actual repeated product-cover grid, with its explicit
generator lifts, stable tile/direction names and arbitrary private factors. -/
theorem grid_constant_frames (σ : Type*) [Fintype σ] (table :
    (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).Tables K)
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let route := gridRoutes position input order coords table allows
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ x, Ready coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names route
  exact ready_constant_frames coords (Pack.mk N table) route names (fun _ => (1 : Fin q → Deck (z+1))) σ fit small


/-- The same two-gate initializer works simultaneously for every coefficient
type and private assignment on the given public bottom grid. -/
theorem uniform_grid_constant_frames (σ : Type*) [Fintype σ]
    (allows : ∀ a : J → gamma 1, a ≠ 1 → (∀ i, a i=1 ∨ (a i).val ∈ routingGenerators) → a ∈ allowedMoves J L)
    (fit : Fintype.card (Fin q → Deck (z+1)) ≤ 2^w)
    (small : ∀ e, (grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)).width e < 2^w) :
    let N := grid position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    let shape := gridShape (Fintype.card (Fin q → Deck (z+1))) (Fintype.card (DeckGrid.Direction q))
    let names := gridRows position input order (bits := width) (s := lanes) (hops := hops) (copies := copies)
    ∃ f : Frame σ (Pins (allowedMoves J L) q (z+1) shape.sites shape.edges w),
      f.size ≤ 2 ∧ ∀ (R : Type*) (table : N.Tables R) x,
        Ready coords (Pack.mk N table) (gridRoutes position input order coords table allows)
          names (fun _ => (1 : Fin q → Deck (z+1))) (f.eval x) := by
  intro N shape names
  let zero : N.Tables Unit := default
  obtain ⟨f,cost,ready⟩ := grid_constant_frames coords position input order σ zero allows fit small
  refine ⟨f,cost,?_⟩
  intro R table x
  obtain ⟨ports,orig,present,active,hole,move⟩ := ready x
  exact ⟨ports,orig,present,active,hole,move⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end
