-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0321x0
import OAI.Fused.B0324
import OAI.Fused.B0275
import OAI.Fused.B0327x2
import OAI.Fused.B0316
import OAI.Fused.B0327x0

-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorUnique
section
/-! # Uniqueness of the logical signed input on an occupied physical call row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellSparse CellMacro CellDispatch CompactMachine Evaluator
open private record_unique from OAI.Fused.B0275
open private value value_bits from OAI.Fused.B0247

private theorem natBits_inj {x y : ℕ} (h : x.bits=y.bits) : x=y :=
  (value_bits x).1.symm.trans ((congrArg (fun ds : List Bool => value 0 ds.reverse) h).trans (value_bits y).1)

private theorem words_inj {xs ys : List ℕ}
    (same : Generator.records (xs.map Nat.bits) = Generator.records (ys.map Nat.bits)) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Generator.records]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Generator.records] at same
    | cons y ys =>
      simp only [List.map_cons,Generator.records,List.cons.injEq,true_and] at same
      obtain ⟨front,tail⟩ := record_unique _ _ _ _ same
      exact congrArg₂ List.cons (natBits_inj front) (ih tail)

/-- Two encodings read by the private sparse expander can differ in their
physical source addresses. Equal transmitted bytes recover the same
dense logical wires and the same trailing report. -/
theorem expand_of_encode {width width' p p' : ℕ} {tail tail' : List Bool} (xs ys : List Span)
    (same : encode width tail p xs = encode width' tail' p' ys) :
    expand width tail p xs = expand width' tail' p' ys := by
  induction xs generalizing width width' p p' tail tail' ys with
  | nil =>
    cases ys with
    | cons y ys => simp [encode] at same
    | nil =>
      obtain ⟨size,last⟩ := record_unique _ _ _ _ (List.cons.inj same).2
      exact congrArg₂ List.append (congrArg (fun k => List.replicate k false) (natBits_inj size)) last
  | cons x xs ih =>
    cases ys with
    | nil => simp [encode] at same
    | cons y ys =>
      simp only [encode,List.append_assoc,List.cons.injEq,true_and] at same
      obtain ⟨size,more⟩ := record_unique _ _ _ _ same
      obtain ⟨values,endOfRun⟩ := record_unique _ _ _ _ more
      simp only [expand,natBits_inj size,values,ih ys endOfRun]

private theorem unique_frame (xs ys a b : List Bool)
    (h : FieldDecoder.frame xs++a=FieldDecoder.frame ys++b) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [FieldDecoder.frame]
  | cons x xs ih =>
    cases ys with
    | nil => simp [FieldDecoder.frame] at h
    | cons y ys =>
      simp only [FieldDecoder.frame,List.cons_append,List.cons.injEq,true_and] at h
      exact congrArg₂ List.cons h.1 (ih ys h.2)

private theorem unpack_eq {w : ℕ} (hw : 0<w) {xs ys : List Bool} (h : CompactFrame.pack w xs = CompactFrame.pack w ys) :
    xs=ys := by
  have bits := congrArg TeamPrivateCall.inputBits h
  rw [CompactFrame.inputBits_pack hw,CompactFrame.inputBits_pack hw] at bits
  exact unique_frame xs ys _ _ bits

/-- The self-delimiting packet recovers the true private-wire count, every
original directory operand, and every decoded external bit. -/
theorem logical_input_unique {D D' : Directory} {p p' : ℕ} {u v : Field}
    (same : Packet.input D p u.bytes = Packet.input D' p' v.bytes) :
    (⟨D,p,u.values⟩ : CellInput) = ⟨D',p',v.values⟩ := by
  obtain ⟨front,ext⟩ := record_unique _ _ _ _ same
  have words := words_inj front
  have decoded := congrArg Packet.parse words
  rw [Packet.parse_words,Packet.parse_words] at decoded
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj decoded)
  exact congrArg (fun data => CellInput.mk D p data) (expand_of_encode u.spans v.spans ext)

/-- Choosing a different completing joint tuple for the same local native
prefix leaves the input of each owned cell uniquely determined by the
burst actually fetched from its row. This includes rejected private assignments. -/
theorem owned_input_unique {w n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (A B : Evaluator.GeneratedCells driver n pub m) (i : ℕ)
    (fit : i<(Frame.ofMemory pub m).count) (mine : readings m ((Frame.ofMemory pub m).address i)=(Frame.ofMemory pub m).team)
    {D D' : Directory} {p p' : ℕ} {u v : Field}
    (left : A.payload i = Packet.input D p u.bytes) (right : B.payload i = Packet.input D' p' v.bytes)
    (first : A.cell i = ⟨D,p,u.values⟩) (next : B.cell i = ⟨D',p',v.values⟩) : A.cell i=B.cell i := by
  have h := (A.packed.words i fit mine).symm.trans (B.packed.words i fit mine)
  rw [left,right] at h
  exact first.trans ((logical_input_unique (unpack_eq A.packed.width h)).trans next.symm)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWiredWitness
section
/-! # Named fine verifier and routes of the actual interior-wired bottom grid

The fixed tree checker, rewired gate table, sparse unary positions and ordered
Cayley paths are retained in the witness. The private assignment type and
the table read at a grid box are computed directly from these objects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier ParseBatchTrees Prewire VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge) (d : Fin n)

/-- The exposed Boolean circuit with the team's actual interior references installed. -/
noncomputable abbrev wiredCircuit (trees : Frame (BatchPins n g n r d) Unit) :=
  Prewire.circuit (projection (Function.uncurry (source G))) (verifier d trees)

/-- The same named parse-count wires inside the new joint private input domain. -/
noncomputable abbrev wiredWeight (j : WeightSites n g r d) : Edge ⊕ (RawPin n g r d ⊕ AuxPin n g r d) :=
  .inr (weightedPin j)

/-- The concrete bounded-degree Boolean equality-fanout layout that is routed. -/
noncomputable abbrev wiredLayout (trees : Frame (BatchPins n g n r d) Unit) :=
  BooleanLayout.layout (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)

/-- Fine input network in the dimension of the selected deck embedding. -/
noncomputable abbrev wiredFine (D : ℕ) (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredLayout G d trees).network.inDimension D

omit [Fintype Edge] in
private theorem slotFit : r*publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

variable (D q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The explicitly prescribed cell of a fine site under the full processor-word block stride. -/
noncomputable abbrev finePlace (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredFine G d D trees).slotPlace finProdFinEquiv (wiredLayout G d trees).distinct_input_leaves order (r*n) (slotFit G)

/-- The certified routes, with their public width and deck diameter. -/
def WiredRoutes (trees : Frame (BatchPins n g n r d) Unit) : Type :=
  Routed (wiredFine G d D trees) (finePlace G d D q depth order trees)
    (step q (depth+2)) (inverse_letter q (depth+2))
    (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2)))) (q*(1+3*depth^3))

/-- Exact pre-placement query identity for the named tree verifier. -/
def RawQueries (state : Fin g) (trees : Frame (BatchPins n g n r d) Unit) : Prop :=
  ∀ x : Fin r → Fin n → Bool, (queryLayout d trees).network.value
    ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight)) (fun ij _ => x ij.1 ij.2) =
    ∏ j, labelQuery d state (x j)

/-- Proof witness retaining the actual tree circuit and routes before any
private literal bits are installed. The original checker serves all raw query words. -/
def WiredWitness (state : Fin g) : Type :=
  {p : (trees : Frame (BatchPins n g n r d) Unit) × WiredRoutes G d D q depth order trees //
    RawQueries d state p.1 ∧ (wiredFine G d D p.1).bitVolume ≤ batchVolume n r}

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)

/-- The shared, unmodified tree verifier stored in the witness. -/
def trees : Frame (BatchPins n g n r d) Unit := W.val.1

/-- Its ordered Cayley paths and congestion certificate. -/
def route : WiredRoutes G d D q depth order W.trees := W.val.2

/-- Its raw integral table identity on every input. -/
theorem computes : RawQueries d state W.trees := W.property.1

/-- The volume of its actual internally wired graph. -/
theorem volume : (wiredFine G d D W.trees).bitVolume ≤ batchVolume n r := W.property.2

end WiredWitness

open private degree_eq from OAI.Fused.B0316

private theorem trivalent_degree {P : Type} [Fintype P] {D : ℕ} (N : Network D P (fun _ => 1)) (tri : N.Trivalent)
    (v : N.Site) : (Finset.univ.filter fun e => N.src e = v).card + (Finset.univ.filter fun e => N.dst e = v).card ≤ 3 := by
  apply le_trans _ (tri.2 v)
  rw [degree_eq N v]
  exact Nat.le_add_right _ _

/-- The prewired mathematical template admits the concrete fine checker and
ordered routes with the full literal slot capacity and the certified volume. -/
theorem exists_wiredWitness (state : Fin g) (s : ℕ) (hn : n = d.val+1) (hg : g ≤ 2*n+s+1)
    (hr : (n+s+2)^24 ≤ r) (hedge : Fintype.card Edge ≤ r*inner) :
    Nonempty (WiredWitness G d D q depth order state) := by
  obtain ⟨trees,compute,size,_⟩ := batched_queries d state hn hg hr
  let M := wiredFine G d D trees
  have hvol : M.bitVolume ≤ batchVolume n r :=
    (rewire_volume (Function.uncurry (source G)) (verifier d trees) (weightedPin (d := d))
      (card_public_private_le G hedge)).trans size
  have hs : Fintype.card M.Site ≤ batchVolume n r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol)
  have ht : M.Trivalent := BooleanLayout.trivalent (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)
  obtain ⟨rt⟩ := routed_public_slots (step q (depth+2)) finProdFinEquiv order M
    (wiredLayout G d trees).distinct_input_leaves (r*n) (slotFit G) (inverse_letter q (depth+2))
    hs (trivalent_degree M ht) (short_words q depth)
  exact ⟨⟨⟨trees,rt⟩,compute,hvol⟩⟩

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- The hidden fine bits of this witness, one bundle of private routed wires per cell. -/
abbrev Hidden := PrivateAssignments position W.route

/-- The canonical private unary entries of the named fine verifier. -/
noncomputable abbrev fineTags :
    (wiredFine G d D W.trees).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  BooleanLayout.powerTags (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)

/-- The distinct fine weight vertices, with their true incoming occurrence wire. -/
noncomputable def finePowerSites : PowerSites Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1))
    (wiredFine G d D W.trees) W.fineTags :=
  let p := BooleanLayout.powerSites (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)
  ⟨p.site,p.named,p.other⟩

/-- The actual public grid of the fixed private route. -/
noncomputable abbrev seedGrid :=
  (wiredFine G d D W.trees).cayleyGrid (finePlace G d D q depth order W.trees) position (step q (depth+2))
    (cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2))))
      (q*(1+3*depth^3)))

/-- Its layout equals the public field and cable directory on the fixed full slot stride. -/
theorem seedGrid_eq : W.seedGrid position = wiredGrid G q depth order position :=
  grid_eq_public_slots position (step q (depth+2)) finProdFinEquiv order (wiredFine G d D W.trees)
    (wiredLayout G d W.trees).distinct_input_leaves (r*n) (slotFit G) _ _

/-- At fixed hidden bits, the cell reads precisely the subdivided, conditioned
fine tags on its actual padded crossing channels. -/
noncomputable abbrev seedTags (z : W.Hidden position) :
    (W.seedGrid position).Tables (Diagonal.CellEntries.Entry (GrammarLabel (Fin n × Bool) (Fin g) n) Gadget) :=
  privateGridTags position W.route (fun _ => le_rfl) W.fineTags z

/-- One named exponent occurrence at its actual host cell, read from that cell's
private wires or crossing slices as prescribed by the specific route. -/
noncomputable abbrev seedWords (z : W.Hidden position) :
    PowerWords Unit _ Gadget (Nat.clog 2 (r*(2*d.val+1)+1)) (W.seedGrid position) (W.seedTags position z) :=
  privateGridWords position W.route (fun _ => le_rfl) W.finePowerSites z

/-- Concrete public cell name of the fine unary vertex. Different unary
positions can be stored in the same cell. -/
theorem seedWords_site (z : W.Hidden position)
    (w : Unit × WeightSites n g r d) :
    (W.seedWords (Gadget := Gadget) position z).site w =
      finePlace G d D q depth order W.trees (BooleanLayout.weightSite
        (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) w.2) := rfl

end WiredWitness
end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchWiredWitnessValue
section
/-! # Contractions of the actual routed witness before the literal installation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {D q depth R r t pins link inner n g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {E : Type*} [CommRing E] (values : Gadget → E)

/-- Sum the actual privately conditioned routed terms, in the public graph of
this specific named witness. Only the team's physical interior variables are
summed in the resulting query polynomial. -/
theorem seed_value (y : (Fin r × Fin (publicWidth G)) → Bool) :
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v a x => interpret values (W.seedTags position z v a x)) (fun p _ => y p)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool,
      ∏ j, labelQuery d state (fun l => readInput (Function.uncurry (source G)) y int (j,l))) := by
  have hv := sum_privateGrid_value (tags := W.fineTags) position W.route
    (fun _ => le_rfl) values (fun p _ => y p)
  refine (Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl).trans (hv.trans ?_)
  refine (BooleanLayout.powerTags_value (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) values y).trans ?_
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  let f := Function.uncurry (source G)
  refine (rewire_value f (verifier d W.trees) weightedPin BooleanLayout.powerWeight y).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro h _
  exact W.computes (fun j l => readInput f y h (j,l))

/-- The exact named witness, after plugging in the real per-team fields. -/
theorem seed_value_actual (team : Fin (R+1)) (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :
    (∑ z : W.Hidden position, (W.seedGrid position).value
      (fun v a x => interpret values (W.seedTags position z v a x)) (fun p _ => publicBits G team pin ext p)) =
    MvPolynomial.map (Int.castRingHom E) (∑ int : Edge → Bool, ∏ j, labelQuery d state (G.word pin ext int team j)) :=
  (W.seed_value position values _).trans (congrArg (MvPolynomial.map (Int.castRingHom E))
    (wired_queries_actual G d state team pin ext))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridWitnessUse
section
/-! # Reading a named exponent bit at its actual prewired seed-grid cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}

/-- Read one named local wire or external lane from its actual site incidence. -/
def readLane (v : N.Site) (a : ∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool)
    (x : ∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) : CellBox.Lane N v → Bool
  | .inl ⟨e,k⟩ => a e k
  | .inr ⟨p,k⟩ => x p k

/-- The Boolean table tested by a sparse rule at each fine site. -/
def guard (rules : ∀ v, Rule N v) (use : Port → Bool) : N.Tables Bool :=
  fun v a x => (rules v).passes (readLane v a x) use

/-- Changing embedding dimension preserves every truth table and unary lane. -/
def Rule.inDimension (D' : ℕ) {v : N.Site} : Rule N v → Rule (N.inDimension D') v
  | .truth f => .truth f
  | .unary l p => .unary l p

/-- At the same physical assignment, the dimension change preserves successful checks. -/
theorem Rule.passes_inDimension (D' : ℕ) {v : N.Site} (r : Rule N v) (read use) :
    (r.inDimension D').passes read use = r.passes read use := by cases r <;> rfl

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Read an arbitrary fine table at its true owner, restricting the hidden and
public wires to those incident to that fine site. -/
noncomputable def ownerRead {A : Type*} (table : N.Tables A) (v : N.Site)
    (a : {q : Q // src q = cell v ∨ dst q = cell v} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = cell v}, Fin (bits p.val) → Bool) : A :=
  fineFactor cell table (cell v) (hidden _) ⟨v,rfl⟩
    (fun e i => a ⟨packing.channel e.val, e.property.imp
      ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2) x

variable {b : ℕ} {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)

/-- A passing check on the restricted fine assignment identifies the reported
bit with the public table's selected bit at the corresponding cell. -/
theorem report_at_grid_owner (slot : PowerSlot Team Param b) (check : N.Tables Bool)
    (reported : Bool) (original : ∀ a x, check (words.site slot) a x = true →
      reported = words.selected (words.site slot) a x slot) (a x)
    (hp : conditionedGridTags cell position packing tags hidden (cell (words.site slot)) a x ≠ 0)
    (ok : ownerRead cell position hidden packing check (words.site slot) a x = true) :
    reported = (words.gridWords cell position hidden packing).selected (cell (words.site slot)) a x slot := by
  rw [PowerWords.grid_owner_selected words cell position hidden packing slot a x hp]
  exact original _ _ ok

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessUseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- The sparse rule at an original site of the actual prewired witness. -/
noncomputable def originalRule (v : (wiredFine G d D W.trees).Site) : Rule (wiredFine G d D W.trees) v :=
  (verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report v).inDimension D

/-- Every actual prewired unary report whose fine-site check passes agrees with
the precise selected bit of the chosen private seed term, for both Boolean values. -/
theorem seed_report (z : W.Hidden position) (j : WeightSites n g r d) (use : Port → Bool) (a x)
    (hp : W.seedTags (Gadget := Gadget) position z ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ≠ 0)
    (ok : ownerRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (guard (routedRule (wiredFine G d D W.trees) (wireRoutes position W.route) (W.originalRule report)) use)
      (.inl ((W.finePowerSites (Gadget := Gadget)).site ((),j))) a x = true) :
    use (report j) = (W.seedWords (Gadget := Gadget) position z).selected ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ((),j) := by
  let M := wiredFine G d D W.trees
  let paths := wireRoutes position W.route
  let sites := W.finePowerSites (Gadget := Gadget)
  apply report_at_grid_owner (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
    (sites.subdivision paths).toWords ((),j) _ (use (report j)) _ a x hp ok
  intro wire port passing
  let read : CellBox.Lane (M.subdivide paths) (.inl (sites.site ((),j))) → Bool :=
    readLane _ wire port
  apply report_at_routed_source M paths sites (W.originalRule report) ((),j) (report j) use _ read passing
  intro old good
  let vr := verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report
    (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j)
  have good' : vr.passes old use = true := (Rule.passes_inDimension D vr old use).symm.trans good
  have hn := reported_selected (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) report j
    (fun e k => old (.inl ⟨e,k⟩)) (fun p k => old (.inr ⟨p,k⟩)) use
  apply hn
  change vr.passes _ use = true
  convert! good' using 1
  apply congrArg (fun read => vr.passes read use)
  funext l
  rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridWitnessIDs
section
/-! # Original seed verifier terms carry no replacement gadget identifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical
variable {Param Gadget : Type}

/-- A finite product of entries with empty gadget vectors still has an empty
gadget vector, also when the product rejects. -/
theorem product_no_gadgets {I : Type} [Fintype I] (f : I → Entry Param Gadget)
    (h : ∀ i, (counters (f i)).2 = 0) : (counters (∏ i, f i)).2 = 0 := by
  by_cases hp : ∏ i, f i = 0
  · rw [hp]; rfl
  · rw [counters_prod f (fun i => Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)),counters_passed]
    simp [h]

/-- Every old site of the Boolean verifier is an ordinary check or a parameter
unary. Both have zero replacement gadget count. -/
theorem powerTags_no_gadgets {X W : Type} [Fintype X] [Fintype W] [Fintype Param] {s b : ℕ}
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W) (v a x) :
    (counters (BooleanLayout.powerTags (Gadget := Gadget) c weighted v a x)).2 = 0 := by
  unfold BooleanLayout.powerTags
  split
  · unfold unary
    dsimp only
    split <;> rfl
  · split <;> rfl

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

/-- Subdivision preserves empty gadget counts at every original site and creates
only ordinary equality checks at the inserted vertices. -/
theorem subdivide_no_gadgets (routes : N.WireRoutes) (h : ∀ v a x, (counters (tags v a x)).2 = 0)
    (v a x) : (counters (N.subdivideTables routes tags v a x)).2 = 0 := by
  rcases v with old | eq
  · exact h old _ _
  · dsimp only [Network.subdivideTables]
    split <;> rfl

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Hidden-word conditioning, site multiplication, unpacking and zero padding
preserve the empty gadget vector for every seed cell entry. -/
theorem conditioned_no_gadgets (h : ∀ v a x, (counters (tags v a x)).2 = 0) (v a x) :
    (counters (conditionedGridTags cell position packing tags hidden v a x)).2 = 0 := by
  unfold conditionedGridTags paddedFactor
  split
  · apply product_no_gadgets
    intro fine
    exact h fine.val _ _
  · rfl

/-- Each copy of the initial checker has the same empty gadget-ID list.
Concatenating the physical lanes of the bottom bundle preserves that fact. -/
theorem repeat_no_gadgets {copies : ℕ} (terms : Fin copies → N.Tables (Entry Param Gadget))
    (h : ∀ i v a x, (counters (terms i v a x)).2 = 0) (v a x) :
    (counters (repeatedTags terms v a x)).2 = 0 :=
  product_no_gadgets _ (fun i => h i v _ _)

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessIDsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- Concrete base case of gadget accounting for the actual fixed seed grid. -/
theorem seed_no_gadgets (z : W.Hidden position) (v a x) :
    (counters (W.seedTags (Gadget := Gadget) position z v a x)).2 = 0 :=
  conditioned_no_gadgets (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
    (subdivide_no_gadgets (wireRoutes position W.route)
      (powerTags_no_gadgets (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))) v a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridOwnerBank
section
/-! # Physical private bank addresses of the chosen grid term's fine assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse CellAddresses Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Public supplied cable subwords and external inputs in one actual private cell. -/
noncomputable def publicWords (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) :
    ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool
  | .inl e, i => a ⟨packing.channel e.val, e.property.imp
        ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2
  | .inr p, i => x p i

/-- The actual one-copy storage of the chosen seed term: guessed internal words,
followed by the corresponding actual public boundary subwords. -/
noncomputable def physicalBits (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) : Fin (stride N cell c) → Bool :=
  copyBits N cell c ((guessedWords N cell c edgeID).symm (hidden c))
    ((suppliedWords N cell c edgeID portID).symm (publicWords cell position packing c a x))

/-- Each address read by the actual sparse fine-site descriptor sees precisely
the wire or argument named by the fixed grid term at that vertex. -/
theorem accepts_ownerRead (rules : ∀ v, Rule N v) (v : N.Site) (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ i, bank (off+i.val) = physicalBits cell position hidden packing edgeID portID (cell v) a x i) :
    accepts N cell (cell v) edgeID portID ⟨v,rfl⟩ bank off copy (rules v) =
      ownerRead cell position hidden packing (guard rules (fun p => bank (p.atBit copy 0))) v a x := by
  let c := cell v
  let values := publicWords cell position packing c a x
  let gs := (guessedWords N cell c edgeID).symm (hidden c)
  let xs := (suppliedWords N cell c edgeID portID).symm values
  have gx (e : N.InsideEdge cell c) (k : Fin (N.width e.val)) :
      guessedWords N cell c edgeID gs e k = hidden c e k :=
    congrFun (congrFun ((guessedWords N cell c edgeID).apply_symm_apply (hidden c)) e) k
  have sx (u : Supplied N cell c) (k : Fin (suppliedWidth N cell c u)) :
      xs (suppliedOrdinal N cell c edgeID portID u k) = values u k :=
    congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply values) u) k
  rw [accepts_passes]
  unfold ownerRead fineFactor guard
  apply congrArg (fun read => (rules v).passes read (fun p => bank (p.atBit copy 0)))
  funext l
  rw [aligned]
  rcases l with ⟨e,k⟩ | ⟨p,k⟩
  · simp only [physicalBits,lane,copyBits,Equiv.symm_apply_apply,readLane]
    by_cases h : cell (N.src e.val) = cell (N.dst e.val)
    · simp only [wire,h,dite_true]
      apply gx
    · simp only [wire,h,dite_false,Sum.elim_inr]
      exact sx (.inl _) _
  · simp only [physicalBits,lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr,readLane,port]
    exact sx (.inr _) _

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance ownerBankDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- All true fine verifier sites, including the equality sites on its chosen paths. -/
noncomputable abbrev routedFine := (wiredFine G d D W.trees).subdivide (wireRoutes position W.route)

/-- The named physical weight vertex remains an original site after subdivision. -/
noncomputable abbrev routedPowerSite (j : WeightSites n g r d) : (W.routedFine position).Site :=
  .inl (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j)

/-- The exact sparse Boolean and unary rules on the retained physical fine vertices. -/
noncomputable abbrev routedRules (report : WeightSites n g r d → Port) :=
  routedRule (wiredFine G d D W.trees) (wireRoutes position W.route) (W.originalRule report)

/-- Reading the physical report lane of a passing sparse site gives exactly the
selected bit of the corresponding named seed term. The fine data slab can start
at any offset in the surrounding bank, for any copy. -/
theorem seed_report_bank (z : W.Hidden position) (report : WeightSites n g r d → Port) (j : WeightSites n g r d)
    {m p : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (bank : ℕ → Bool) (off copy : ℕ) (a x)
    (hp : W.seedTags (Gadget := Gadget) position z ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ≠ 0)
    (aligned : ∀ i, bank (off+i.val) = physicalBits (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) edgeID portID (cell position W.route (W.routedPowerSite position j)) a x i)
    (ok : accepts (W.routedFine position) (cell position W.route) (cell position W.route (W.routedPowerSite position j))
      edgeID portID ⟨W.routedPowerSite position j,rfl⟩ bank off copy (W.routedRules position report (W.routedPowerSite position j)) = true) :
    bank ((report j).atBit copy 0) =
      (W.seedWords (Gadget := Gadget) position z).selected ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ((),j) :=
  W.seed_report position report z j (fun p => bank (p.atBit copy 0)) a x hp
    ((accepts_ownerRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      edgeID portID (W.routedRules position report) (W.routedPowerSite position j) a x bank off copy aligned).symm.trans ok)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportInventory
section
/-! # Counting the true weighted source inventory after routing and cell partition

Each original weighted vertex gives one private sidecar position. Subdivision
inserts only ordinary checks, and every fine vertex belongs to one cell. Thus
summing the per-cell private sidecar counts recovers the exact source count,
independently of the private route choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing CellSparse GridBoxes
open scoped Classical

/-- A one-copy source contributes one entry exactly when its original unary factor
carries a named weight. -/
theorem count_eq_sum (fs : List Factor) :
    count fs = (fs.map (fun f => (factorTag f).isSome.toNat)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count,factorTag,ih,Nat.add_comm]

variable {D : ℕ} {P C : Type} [Fintype P] [Fintype C] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → C)
variable {ne np ns : ℕ} (sites : N.Site ↪ Fin ns) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
variable (rules : ∀ w : N.Site, Rule N w)

omit [Fintype C] in
/-- The one-copy sidecar count in a particular cell counts exactly the original
fine sites whose rule carries a unary source label. -/
theorem grid_count (c : C) :
    count (factors N cell c sites edges ports (fun w => rules w.val)) =
      ∑ w : {u : N.Site // cell u = c}, (ruleTag (rules w.val)).isSome.toNat := by
  let V := {u : N.Site // cell u = c}
  have order : ∃ e : Fin (Fintype.card V) ≃ V, siteList N cell c sites = List.ofFn e := by
    unfold siteList
    exact ⟨_,rfl⟩
  obtain ⟨e,he⟩ := order
  rw [count_eq_sum]
  simp only [factors,he,List.map_ofFn,List.sum_ofFn,Function.comp_def,factorTag_rule]
  exact e.sum_comp (fun w : V => (ruleTag (rules w.val)).isSome.toNat)

/-- The real lists across the whole grid contain exactly the number of original
weighted sites; the upper bound is an equality even when many share a cell. -/
theorem total_grid_count {J : Type} [Fintype J] (weight : J ↪ N.Site)
    (named : ∀ w, (ruleTag (rules w)).isSome = true ↔ w ∈ Set.range weight) :
    (∑ c, count (factors N cell c sites edges ports (fun w => rules w.val))) = Fintype.card J := by
  simp_rw [grid_count]
  rw [Fintype.sum_fiberwise cell (fun w => (ruleTag (rules w)).isSome.toNat)]
  have hc : ∀ w, (ruleTag (rules w)).isSome.toNat = if w ∈ Set.range weight then 1 else 0 := by
    intro w
    cases h : (ruleTag (rules w)).isSome
    · have hn : w ∉ Set.range weight := fun hw => by simpa [h] using (named w).mpr hw
      simp [hn]
    · simp [(named w).mp h]
  simp_rw [hc]
  rw [← Finset.card_filter]
  let e := Equiv.ofInjective weight weight.injective
  exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e.symm)

open ParseBatch VPVNP.BooleanTranscript

/-- Rewiring and subdivision create no additional named source positions, for
arbitrary one-copy topology, table choices and report labels. -/
theorem routed_verifier_names {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
    {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W) (value : J → Bool → R)
    (tag : J → Port) (routes : (BooleanLayout.layout c weighted).network.WireRoutes)
    (w : ((BooleanLayout.layout c weighted).network.subdivide routes).Site) :
    (ruleTag (routedRule (BooleanLayout.layout c weighted).network routes (verifierRule c weighted value tag) w)).isSome =
      true ↔ w ∈ Set.range ((BooleanLayout.weightSite c weighted).trans Function.Embedding.inl) := by
  rw [routed_tag]
  cases w with
  | inr w =>
    change false = true ↔ ∃ j, Sum.inl (BooleanLayout.weightSite c weighted j) = Sum.inr w
    simp
  | inl w =>
    change (ruleTag (verifierRule c weighted value tag w)).isSome = true ↔
      ∃ j, (Sum.inl (BooleanLayout.weightSite c weighted j) : (BooleanLayout.layout c weighted).network.Site ⊕ _) =
        Sum.inl w
    by_cases h : ∃ j, BooleanLayout.weightSite c weighted j = w <;> simp [verifierRule,h,ruleTag]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridAlive
section
/-! # Exact survival criterion for private Boolean and unary seed-grid factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries ParseBatch VPVNP.BooleanTranscript
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}

/-- The Boolean gate check of a sparse verifier factor. A polynomial unary
contributes a monomial on either physical bit. -/
def Rule.base {v : N.Site} : Rule N v → (CellBox.Lane N v → Bool) → Bool
  | .truth f, read => f read
  | .unary _ _, _ => true

/-- Report consistency of a sparse factor, separated from the ordinary gate test. -/
def Rule.reportOK {v : N.Site} : Rule N v → (CellBox.Lane N v → Bool) → (Port → Bool) → Bool
  | .truth _, _, _ => true
  | .unary l p, read, use => read l == use p

/-- A physical sparse check passes precisely when the gate and report tests pass. -/
theorem Rule.passes_iff {v : N.Site} (r : Rule N v) (read use) :
    r.passes read use = true ↔ r.base read = true ∧ r.reportOK read use = true := by
  cases r <;> simp [Rule.passes,Rule.base,Rule.reportOK]

/-- The verifier's tagged polynomial entry survives exactly the original Boolean
base test. A selected or unselected parameter unary always survives. -/
theorem verifier_alive {X W Param Gadget : Type} [Fintype X] [Fintype W] [Fintype Param] {s b : ℕ}
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W) (report : Param × Fin b → Port)
    (v : (BooleanLayout.layout c weighted).Site) (read : CellBox.Lane (BooleanLayout.layout c weighted).network v → Bool) :
    CellBox.localRow (BooleanLayout.layout c weighted).network (BooleanLayout.powerTags (Gadget := Gadget) c weighted) v read ≠ 0 ↔
      (verifierRule c weighted BooleanLayout.powerWeight report v).base read = true := by
  by_cases h : ∃ j, BooleanLayout.weightSite c weighted j = v
  · simp only [CellBox.localRow,BooleanLayout.powerTags,verifierRule,h,dite_true,Rule.base]
    unfold unary
    split <;> simp [passed]
  · simp only [CellBox.localRow,BooleanLayout.powerTags,verifierRule,h,dite_false,Rule.base]
    split <;> simp_all

variable {Param Gadget : Type*} (routes : N.WireRoutes)
    (tags : N.Tables (Entry Param Gadget)) (rules : ∀ v, Rule N v)

/-- Replacing each edge by equality hops preserves the base survival test and
gives the physical equality test at every newly inserted vertex. -/
theorem routed_alive (h : ∀ v read, CellBox.localRow N tags v read ≠ 0 ↔ (rules v).base read = true)
    (v : (N.subdivide routes).Site) (read : CellBox.Lane (N.subdivide routes) v → Bool) :
    CellBox.localRow (N.subdivide routes) (N.subdivideTables routes tags) v read ≠ 0 ↔
      (routedRule N routes rules v).base read = true := by
  rcases v with old | hop
  · rw [routed_local_row N routes tags old read,h]
    cases hr : rules old <;> simp [routedRule,hr,Rule.base]
  · dsimp only [CellBox.localRow,Network.subdivideTables,routedRule,Rule.base]
    rw [decide_eq_true_eq,← funext_iff]
    split <;> simp_all <;> assumption

/-- Pointwise truth tables for the gates alone and for their auxiliary report comparisons. -/
def baseTable : N.Tables Bool := fun v a x => (rules v).base (readLane v a x)

/-- Report comparison on the original physically selected bit, independent of the
Boolean part of a verifier site's check. -/
def reportTable (use : Port → Bool) : N.Tables Bool := fun v a x => (rules v).reportOK (readLane v a x) use

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Read a fine factor inside a specified cell of the padded grid, on the chosen
private words and the genuinely supplied external cable subwords. -/
noncomputable def cellRead {A : Type*} (table : N.Tables A) (c : Cell) (v : {v : N.Site // cell v = c})
    (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) : A :=
  fineFactor cell table c (hidden c) v (fun e i => publicWords cell position packing c a x (.inl e) i) x

/-- On a chosen hidden assignment, the grid tag survives exactly when padding is
zero and every Boolean base guard in the cell passes. -/
theorem cell_alive (h : ∀ v read, CellBox.localRow N tags v read ≠ 0 ↔ (rules v).base read = true) (c a x) :
    conditionedGridTags cell position packing tags hidden c a x ≠ 0 ↔
      padOK packing c a x ∧ ∀ v, cellRead cell position hidden packing (baseTable rules) c v a x = true := by
  by_cases hp : padOK packing c a x
  · simp only [conditionedGridTags,paddedFactor,hp,ite_true,true_and,unpackFactor,conditionedCellTags]
    rw [Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ,true_implies]
    apply forall_congr'
    intro v
    exact h v.val (readLane v.val _ _)
  · simp [conditionedGridTags,paddedFactor,hp]

omit [Fintype Q] in
/-- When all live report comparisons agree with their designated unary bit,
the full sparse checks coincide exactly with the gate tests. -/
theorem cell_checks (use : Port → Bool) (c a x)
    (h : ∀ v, cellRead cell position hidden packing (reportTable rules use) c v a x = true) :
    (∀ v, cellRead cell position hidden packing (guard rules use) c v a x = true) ↔
      ∀ v, cellRead cell position hidden packing (baseTable rules) c v a x = true := by
  apply forall_congr'
  intro v
  exact (Rule.passes_iff (rules v.val) _ use).trans (and_iff_left (h v))

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridWitnessAlive
section
/-! # Successful seed terms are precisely the passing physically stored rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)
    {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Every site of a given cell reads the correct sparse descriptor from the same
physical assignment slab. -/
theorem accepts_cellRead (rules : ∀ v, Rule N v) (c : Cell) (v : {v : N.Site // cell v = c})
    (a x) (bank : ℕ → Bool) (off copy : ℕ)
    (aligned : ∀ i, bank (off+i.val) = physicalBits cell position hidden packing edgeID portID c a x i) :
    accepts N cell c edgeID portID v bank off copy (rules v.val) =
      cellRead cell position hidden packing (guard rules (fun p => bank (p.atBit copy 0))) c v a x := by
  rcases v with ⟨v,rfl⟩
  exact accepts_ownerRead cell position hidden packing edgeID portID rules v a x bank off copy aligned

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance aliveDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- Survival of the chosen term of the actual prewired seed grid is equivalent
to zero at every unused cable lane and success of every Boolean base guard. -/
theorem seed_alive (z : W.Hidden position) (c a x) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (baseTable (W.routedRules position report)) c v a x = true := by
  apply cell_alive _ _ _ _ _ _
  apply routed_alive
  intro v read
  have ha := verifier_alive (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) report v read
  unfold originalRule
  cases h : verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report v <;>
    rw [h] at ha <;> exact ha

/-- When the report lanes are assigned to the true unary bits, the seed term
survives exactly when every actual full sparse site check and padding check passes. -/
theorem seed_alive_checked (z : W.Hidden position) (use : Port → Bool) (c a x)
    (correct : ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (reportTable (W.routedRules position report) use) c v a x = true) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (guard (W.routedRules position report) use) c v a x = true := by
  apply (W.seed_alive (Gadget := Gadget) position report z c a x).trans
  exact and_congr_right' (cell_checks (W.routedRules position report) (cell position W.route) position z
    (routedPacking position W.route (fun _ => le_rfl)) use c a x correct).symm

/-- The same exact criterion on the sparse verifier's physical bank, at arbitrary
copy and offset. It applies before any gadget coefficients are specialized. -/
theorem seed_alive_bank (z : W.Hidden position) {m p : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (bank : ℕ → Bool) (off copy : ℕ) (c a x)
    (aligned : ∀ i, bank (off+i.val) = physicalBits (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) edgeID portID c a x i)
    (correct : ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (reportTable (W.routedRules position report) (fun p => bank (p.atBit copy 0))) c v a x = true) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, accepts (W.routedFine position) (cell position W.route) c edgeID portID v bank off copy
        (W.routedRules position report v.val) = true := by
  apply (W.seed_alive_checked (Gadget := Gadget) position report z _ c a x correct).trans
  exact and_congr_right' (forall_congr' fun v => (congrArg (· = true)
    (accepts_cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      edgeID portID (W.routedRules position report) c v a x bank off copy aligned)).symm.to_iff)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridTrueReports
section
/-! # Recovering the unique live seed reports from the actual physical unary wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BottomReports Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} (rules : ∀ v, Rule N v)

/-- Read the underlying selected wire at every unary site, before any claims are supplied. -/
def sourceBit : N.Tables Bool := fun v a x => match rules v with
  | .truth _ => false
  | .unary l _ => readLane v a x l

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- A cell's genuine report assignment reads each claimed source name at its
actual physical vertex. Absent source names are assigned false. -/
noncomputable def trueReports (c : Cell) (a : {q : Q // src q = c ∨ dst q = c} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) (p : Port) : Bool :=
  if hp : ∃ v : {v : N.Site // cell v = c}, ruleTag (rules v.val) = some p then
    cellRead cell position hidden packing (sourceBit rules) c hp.choose a x else false

variable (unique : ∀ v w p, ruleTag (rules v) = some p → ruleTag (rules w) = some p → v = w)
include unique

/-- Each named live factor gets its own actual physical source bit. -/
theorem trueReports_at (c : Cell) (v : {v : N.Site // cell v = c}) (a x p) (hv : ruleTag (rules v.val) = some p) :
    trueReports rules cell position hidden packing c a x p =
      cellRead cell position hidden packing (sourceBit rules) c v a x := by
  have hp : ∃ u : {v : N.Site // cell v = c}, ruleTag (rules u.val) = some p := ⟨v,hv⟩
  have he : hp.choose = v := Subtype.ext (unique _ _ p hp.choose_spec hv)
  rw [trueReports,dite_eq_left hp,he]

/-- The physically recovered report function passes all actual report comparisons
in its cell, even on private assignments that fail ordinary Boolean checks. -/
theorem trueReports_correct (c : Cell) (v : {v : N.Site // cell v = c}) (a x) :
    cellRead cell position hidden packing
      (reportTable rules (trueReports rules cell position hidden packing c a x)) c v a x = true := by
  change (rules v.val).reportOK _ (trueReports rules cell position hidden packing c a x) = true
  cases hv : rules v.val with
  | truth f => rfl
  | unary l p =>
    rw [Rule.reportOK,trueReports_at rules cell position hidden packing unique c v a x p (by rw [hv]; rfl)]
    unfold cellRead fineFactor sourceBit
    rw [hv]
    exact beq_self_eq_true _

/-- Any assignment passing the comparisons agrees with the physically recovered
reports on every genuinely present source label, without a nonzero-tag hypothesis. -/
theorem trueReports_unique (c : Cell) (v : {v : N.Site // cell v = c}) (a x p)
    (hv : ruleTag (rules v.val) = some p) (use : Port → Bool)
    (ok : cellRead cell position hidden packing (reportTable rules use) c v a x = true) :
    use p = trueReports rules cell position hidden packing c a x p := by
  rw [trueReports_at rules cell position hidden packing unique c v a x p hv]
  change (rules v.val).reportOK _ use = true at ok
  cases hr : rules v.val with
  | truth => simp [hr,ruleTag] at hv
  | unary l p' =>
    have he : p' = p := by simpa only [hr,ruleTag,Option.some.injEq] using hv
    subst p
    rw [hr,Rule.reportOK] at ok
    unfold cellRead fineFactor sourceBit
    rw [hr]
    exact (eq_of_beq ok).symm

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance trueReportDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

private theorem original_ruleTag {v : (wiredFine G d D W.trees).Site} {p : Port}
    (h : ruleTag (W.originalRule report v) = some p) :
    ∃ j, BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j = v ∧ report j = p := by
  unfold originalRule verifierRule at h
  split at h
  · rename_i hj
    exact ⟨hj.choose,hj.choose_spec,Option.some.inj h⟩
  · cases h

/-- The named unary slots of the prewired sparse verifier remain unique after
subdivision, with exactly one physical old vertex per published source name. -/
theorem routed_ruleTag_iff (v : (W.routedFine position).Site) (p : Port) :
    ruleTag (W.routedRules position report v) = some p ↔
      ∃ j, W.routedPowerSite position j = v ∧ report j = p := by
  rw [routedRules,routed_tag]
  rcases v with v | hop
  · constructor
    · intro h
      obtain ⟨j,hv,hp⟩ := W.original_ruleTag report h
      exact ⟨j,congrArg Sum.inl hv,hp⟩
    · rintro ⟨j,hv,rfl⟩
      obtain rfl := Sum.inl.inj hv
      have hn : ∃ k, BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) k =
          BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j := ⟨j,rfl⟩
      have he := (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)).injective hn.choose_spec
      simp only [Sum.elim_inl,originalRule,verifierRule,dite_eq_left hn,Rule.inDimension,ruleTag,he]
  · simp [routedPowerSite]

/-- On each hidden and public bit assignment the actual seed's survival is exactly
zero padding and all sparse checks, with the report function computed from its
fine wires and no externally supplied report-correctness hypothesis. -/
theorem seed_alive_trueReports (inject : Function.Injective report) (z : W.Hidden position) (c a x) :
    let uses := trueReports (W.routedRules position report) (cell position W.route) position z
      (routedPacking position W.route (fun _ => le_rfl)) c a x
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔
      padOK (routedPacking position W.route (fun _ => le_rfl)) c a x ∧
      ∀ v, cellRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
        (guard (W.routedRules position report) uses) c v a x = true := by
  intro uses
  apply W.seed_alive_checked position report z uses c a x
  intro v
  apply trueReports_correct
  intro i k p hi hk
  obtain ⟨j,hj,hjp⟩ := (W.routed_ruleTag_iff position report i p).mp hi
  obtain ⟨l,hl,hlp⟩ := (W.routed_ruleTag_iff position report k p).mp hk
  exact hj.symm.trans ((congrArg (W.routedPowerSite position) (inject (hjp.trans hlp.symm))).trans hl)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSidecar
section
/-! # Actual physical sidecar ordinals enumerate the owned exponent slots once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Diagonal.CellEntries TallySidecar

/-- A fixed ordered list with distinct keys and the exact image of a set of
owned source slots indexes those slots bijectively. -/
noncomputable def ordinalEquiv {S K : Type} (ps : List Position) (key : Position → K)
    (name : S ↪ K) (unique : (ps.map key).Nodup)
    (live : ∀ k, k ∈ ps.map key ↔ ∃ s, name s = k) : Fin ps.length ≃ S := by
  have h (i : Fin ps.length) : ∃ s, name s = key (ps.get i) :=
    (live _).mp (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)
  let f (i : Fin ps.length) := (h i).choose
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have hk : key (ps.get i) = key (ps.get j) :=
      (h i).choose_spec.symm.trans ((congrArg name hij).trans (h j).choose_spec)
    have ht : Function.Injective (ps.map key).get := List.nodup_iff_injective_get.mp unique
    have he := ht (a₁ := ⟨i.val,by simp⟩) (a₂ := ⟨j.val,by simp⟩) (by
      simpa only [List.get_eq_getElem,List.getElem_map] using hk)
    exact Fin.ext (congrArg (@Fin.val (ps.map key).length) he)
  · intro s
    obtain ⟨p,hp,hps⟩ := List.mem_map.mp ((live (name s)).mpr ⟨s,rfl⟩)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
    exact ⟨i,name.injective ((h i).choose_spec.trans ((congrArg key hi).trans hps))⟩

/-- Decoding each live row recovers exactly its recorded source key. -/
theorem ordinalEquiv_key {S K : Type} (ps : List Position) (key : Position → K) (name : S ↪ K)
    (unique : (ps.map key).Nodup) (live : ∀ k, k ∈ ps.map key ↔ ∃ s, name s = k) (i : Fin ps.length) :
    name (ordinalEquiv ps key name unique live i) = key (ps.get i) :=
  ((live _).mp (List.mem_map.mpr ⟨_,List.get_mem ps i,rfl⟩)).choose_spec

/-- The staged relative address of position i is its compact ordinal plus the
fixed report suffix start. -/
theorem position_lane (next : ℕ) (fs : List CellSparse.Factor) (i : Fin (positions next fs).length) :
    ((positions next fs).get i).stagedReportRel = next+i.val := by
  have h := congrArg (fun xs : List ℕ => xs[i.val]?) (positions_ranks next fs)
  have h1 : i.val < ((positions next fs).map Position.stagedReportRel).length := by simpa using i.isLt
  have h2 : i.val < (List.range' next (count fs)).length := by simpa using i.isLt
  simpa only [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,List.getElem_map,List.getElem_range',
    Nat.one_mul,Option.some.injEq,List.get_eq_getElem] using h

end Packing.BottomReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The stored source name and exponent bit place, in the same order as the
formal weighted input of the actual parse verifier. -/
def sidecarReport (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) (j : WeightSites n g r d) : Port :=
  sourceTag (code j.1) j.2.val

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (c : Fin q → Deck (depth+2)) (next : ℕ)

/-- Real named exponent slots whose verifier vertices were assigned to this cell. -/
abbrev OwnedSlot := {j : WeightSites n g r d // cell position W.route (W.routedPowerSite position j) = c}

/-- Positions in the actual sidecar emitted from the ordered sparse bottom factors. -/
noncomputable abbrev sidecarPositions :=
  positions next (factors (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => W.routedRules position (sidecarReport code) v.val))

private abbrev labelKey (p : Position) := (p.parameter,p.place)

private def ownedKey : W.OwnedSlot position c ↪ ℕ × ℕ where
  toFun j := (code j.val.1,j.val.2.val)
  inj' := by intro i j he; exact Subtype.ext (Prod.ext (code.injective (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he)))

private theorem sidecarKeys :
    (W.sidecarPositions position code siteID edgeID portID c next).map labelKey =
      (siteList (W.routedFine position) (cell position W.route) c siteID).filterMap
        (fun v => (ruleTag (W.routedRules position (sidecarReport code) v.val)).map (fun p => (p.base,p.copyStride))) :=
  (grid_labels (W.routedFine position) (cell position W.route) c siteID edgeID portID
    (fun v => W.routedRules position (sidecarReport code) v.val) next).trans List.map_filterMap

private theorem rule_key (v : (W.routedFine position).Site) (k : ℕ × ℕ) :
    (ruleTag (W.routedRules position (sidecarReport code) v)).map (fun p => (p.base,p.copyStride)) = some k ↔
      ∃ j, W.routedPowerSite position j = v ∧ (code j.1,j.2.val) = k := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨p,hp,hk⟩
    obtain ⟨j,hv,rfl⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v p).mp hp
    exact ⟨j,hv,hk⟩
  · rintro ⟨j,hv,rfl⟩
    exact ⟨sidecarReport code j,(W.routed_ruleTag_iff position (sidecarReport code) v _).mpr ⟨j,hv,rfl⟩,rfl⟩

private theorem keyProperties :
    ((W.sidecarPositions position code siteID edgeID portID c next).map labelKey).Nodup ∧
      ∀ k, k ∈ (W.sidecarPositions position code siteID edgeID portID c next).map labelKey ↔
        ∃ j : W.OwnedSlot position c, W.ownedKey position code c j = k := by
  rw [sidecarKeys]
  constructor
  · apply List.Nodup.filterMap
    · intro i j key hi hj
      obtain ⟨s,hs,hsk⟩ := (W.rule_key position code i.val key).mp hi
      obtain ⟨u,hu,huk⟩ := (W.rule_key position code j.val key).mp hj
      have eq : s = u := Prod.ext (code.injective (congrArg Prod.fst (hsk.trans huk.symm)))
        (Fin.ext (congrArg Prod.snd (hsk.trans huk.symm)))
      exact Subtype.ext (hs.symm.trans ((congrArg (W.routedPowerSite position) eq).trans hu))
    · unfold siteList
      apply List.nodup_ofFn_ofInjective
      exact Equiv.injective _
  · intro key
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨v,_,hv⟩
      obtain ⟨j,hj,hk⟩ := (W.rule_key position code v.val key).mp hv
      exact ⟨⟨j,(congrArg (cell position W.route) hj).trans v.property⟩,hk⟩
    · rintro ⟨j,hk⟩
      let v := (⟨W.routedPowerSite position j.val,j.property⟩ : {v // cell position W.route v = c})
      exact ⟨v,mem_siteList ..,(W.rule_key position code v.val key).mpr ⟨j.val,rfl,hk⟩⟩

/-- Bijective decoding of the actual one-copy sidecar's ordinal, retaining the
true physical cell and identifying the named formal power slot. -/
noncomputable def sidecarEquiv :
    Fin (W.sidecarPositions position code siteID edgeID portID c next).length ≃ W.OwnedSlot position c :=
  let properties := W.keyProperties position code siteID edgeID portID c next
  ordinalEquiv _ labelKey (W.ownedKey position code c) properties.1 properties.2

/-- Parameter, bit place, and staged report lane of the actual indexed sidecar row. -/
theorem sidecarEquiv_fields (i : Fin (W.sidecarPositions position code siteID edgeID portID c next).length) :
    let j := W.sidecarEquiv position code siteID edgeID portID c next i
    let p := (W.sidecarPositions position code siteID edgeID portID c next).get i
    p.parameter = code j.val.1 ∧ p.place = j.val.2.val ∧ p.stagedReportRel = next+i.val := by
  intro j p
  have hh := ordinalEquiv_key _ labelKey (W.ownedKey position code c)
    (W.keyProperties position code siteID edgeID portID c next).1 (W.keyProperties position code siteID edgeID portID c next).2 i
  exact ⟨(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm,position_lane next _ i⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
