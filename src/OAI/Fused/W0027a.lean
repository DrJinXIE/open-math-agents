-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedInheritedBirthAdjust
import OAI.Fused.B0365
import OAI.Fused.B0348a
import OAI.Computability.BorderVNP.PackedInheritedParallelOrder

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkWords
section
/-! # Arithmetic words for the permanent per-site private areas

Fixed gate frames evaluate one expression per named row from shared input
columns. Birth sites read their accepted multiplicities. Work and current
incidence are kept as distinct fields until the next retention step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows InheritedProfile ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {A B I σ : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype σ] {w : ℕ}

/-- Read a fixed arithmetic expression at each requested source row, sharing
the circuit that produced all the input words. -/
theorem exists_words (source : Frame σ (A × I × Fin w)) (row : B → A) (expr : B → WidthExpr I) :
    ∃ f : Frame σ (B × Fin w), f.size ≤ source.size + 1 + (∑ b, (expr b).nodes) * (100*(w+1)^2) ∧
      ∀ x b, let args := fun i => value (fun j => source.eval x (row b,i,j))
        (expr b).Fits w args → value (fun j => f.eval x (b,j)) = (expr b).eval args := by
  let leaf (b : B) := ((expr b).frame w).subst (Frame.initial (fun i : I × Fin w => (row b,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let pick (i : B × Fin w) : Σ _ : B, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pick).subst source,?_,?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      show (leaf b).size ≤ (expr b).nodes * (100*(w+1)^2) by
        simpa only [leaf,Frame.subst_size,Frame.initial_size,zero_add] using (expr b).frame_size w
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x b args h
    let bits := fun i : I × Fin w => source.eval x (row b,i)
    have hb : (fun j => ((joint.select pick).subst source).eval x (b,j)) = ((expr b).frame w).eval bits := by
      funext j
      simp [pick,he,leaf,bits]
      congr 1
      funext i
      simp
    rw [hb]
    exact (expr b).frame_value w bits h

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- One complete template's arithmetic cost is fixed by the crossing identity. -/
noncomputable def birthNodes := ∑ v : TemplateSite e, (PoolCircuit.scaleExpr (workCount e v) (workScale e v)).nodes

/-- The immutable origin, terminal and paid work fields are computed directly
from the branch's matched count and selected histogram. -/
theorem exists_birth (counts : Frame σ (A × Option (Fin e.count) × Fin w)) :
    ∃ f : Frame σ ((A × TemplateSite e) × Fin w), f.size ≤ counts.size + 1 +
      Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ x a v, let cnt := fun i => value (fun j => counts.eval x (a,i,j))
        intrinsicWork e (cnt none) (cnt ∘ some) v < 2^w →
        value (fun j => f.eval x ((a,v),j)) = intrinsicWork e (cnt none) (cnt ∘ some) v := by
  let expr (z : A × TemplateSite e) := PoolCircuit.scaleExpr (workCount e z.2) (workScale e z.2)
  obtain ⟨f,hs,hf⟩ := exists_words counts Prod.fst expr
  refine ⟨f,?_,?_⟩
  · simpa only [expr,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,birthNodes] using hs
  · intro x a v cnt fit
    have eval : (expr (a,v)).eval cnt = intrinsicWork e (cnt none) (cnt ∘ some) v := by
      simp only [expr,PoolCircuit.scale_eval,intrinsicWork]
      cases workCount e v <;> rfl
    rw [← eval] at fit ⊢
    apply hf x (a,v)
    apply PoolCircuit.scale_fits w cnt (workCount e v) (workScale e v) (value_lt _)
    simpa only [expr,PoolCircuit.scale_eval] using fit

/-- A frame covers a live word in each genuine row and produces zero at
every unused slot of the same fixed rectangle. -/
structure Covers {V : Type*} {s : ℕ} (id : V ↪ Fin s) (n : V → ℕ) (f : Frame σ (Fin s × Fin w))
    (x : σ → Bool) : Prop where
  live : ∀ v, value (fun j => f.eval x (id v,j)) = n v
  hole : ∀ i, i ∉ Set.range id → value (fun j => f.eval x (i,j)) = 0

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkRouting
section
/-! # Routing previous extents and birth words to their permanent site rows

The full old rectangle is reused verbatim. The new part contains one template
per public seed name. Vacant seed slots read a common zero gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero zero_size false_word from OAI.Fused.B0347
open scoped Classical

variable {σ B : Type*} {A : Type} [Fintype σ] [Fintype A] [Fintype B] {s n w : ℕ}

/-- Pad a publicly named source table to its full rectangle. Every missing
row uses the same zero gate, independently of its number of pins. -/
noncomputable def pad (name : A ↪ Fin n) (f : Frame σ (A × B)) : Frame σ (Fin n × B) :=
  (parallelFrame f zero).select fun z =>
    if h : z.1 ∈ Set.range name then .inl (h.choose,z.2) else .inr ()

theorem pad_size (name : A ↪ Fin n) (f : Frame σ (A × B)) : (pad name f).size ≤ f.size+1 := by
  simpa [pad] using Nat.add_le_add_left (zero_size (σ := σ)) f.size

theorem pad_live (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (a : A) (j : B) :
    (pad name f).eval x (name a,j) = f.eval x (a,j) := by
  have h : name a ∈ Set.range name := ⟨a,rfl⟩
  simp only [pad,Frame.select_eval,dite_eq_left h,parallelFrame_eval_inl,name.injective h.choose_spec]

theorem pad_hole (name : A ↪ Fin n) (f : Frame σ (A × B)) (x : σ → Bool) (i : Fin n)
    (hi : i ∉ Set.range name) (j : B) : (pad name f).eval x (i,j) = false := by
  simp only [pad,Frame.select_eval,dite_eq_right hi,parallelFrame_eval_inr,zero,Frame.step_eval,StatementCircuit.Expr.eval]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (seed : A ↪ Fin n) (old : Frame σ (Fin s × Fin w))
variable (birth : Frame σ ((A × TemplateSite e) × Fin w))

private noncomputable def seeded := pad seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))

/-- Concatenate the old extents and the actual birth work in precisely the
same row order as the physical sewn network. -/
noncomputable def route : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (parallelFrame old (seeded e seed birth)).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr r =>
      let h := finProdFinEquiv.symm r
      .inr (h.1,(Fintype.equivFin (TemplateSite e)).symm h.2,z.2)

theorem route_size : (route e seed old birth).size ≤ old.size+birth.size+1 := by
  have h := pad_size seed (birth.select fun z : A × TemplateSite e × Fin w => ((z.1,z.2.1),z.2.2))
  simp only [Frame.select_size] at h
  simp only [route,Frame.select_size,parallelFrame_size,seeded]
  omega

theorem route_old (x : σ → Bool) (v : Fin s) (j : Fin w) :
    (route e seed old birth).eval x (finSumFinEquiv (.inl v),j) = old.eval x (v,j) := by
  simp [route]

theorem route_birth (x : σ → Bool) (a : A) (v : TemplateSite e) (j : Fin w) :
    (route e seed old birth).eval x (siteSlot e s (seed a) v,j) = birth.eval x ((a,v),j) := by
  simp only [route,siteSlot,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,pad_live]

/-- For any sparse set of old sites, the routed words cover the same live
rows as the physical site names. -/
theorem route_covers {P : Type} {bits : P → ℕ} (p : Pack D P bits K) (siteID : p.layout.Site ↪ Fin s)
    (x : σ → Bool) (prev : p.layout.Site → ℕ) (fresh : A → TemplateSite e → ℕ)
    (hp : Covers siteID prev old x)
    (hf : ∀ a v, value (fun j => birth.eval x ((a,v),j)) = fresh a v) :
    Covers (siteRows e p siteID seed) (Sum.elim prev fun z => fresh z.1 z.2) (route e seed old birth) x := by
  constructor
  · rintro (v | ⟨a,v⟩)
    · change value (fun j => (route e seed old birth).eval x (finSumFinEquiv (.inl (siteID v)),j)) = prev v
      simpa only [route_old] using hp.live v
    · change value (fun j => (route e seed old birth).eval x (siteSlot e s (seed a) v,j)) = fresh a v
      simpa only [route_birth] using hf a v
  · intro i hi
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
    cases u with
    | inl i =>
      have hv : i ∉ Set.range siteID := by rintro ⟨v,rfl⟩; exact hi ⟨.inl v,rfl⟩
      simpa only [route_old] using hp.hole i hv
    | inr r =>
      obtain ⟨⟨a,k⟩,rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨v,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective k
      have ha : a ∉ Set.range seed := by rintro ⟨b,rfl⟩; exact hi ⟨.inr ⟨b,v⟩,rfl⟩
      simpa only [route,Frame.select_eval,Equiv.symm_apply_apply,parallelFrame_eval_inr,seeded,
        pad_hole _ _ _ _ ha] using false_word (w := w)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkParallel
section
/-! # Concatenating child work rows at a normalized sewing node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable {fan V : ℕ}

/-- Concatenate the site words at the input of the next normalized stage.
The preceding frame has already shared all child computations. -/
noncomputable def parallelRows (children : Frame σ (Fin fan × Fin V × Fin w)) : Frame σ (Fin (fan*V) × Fin w) :=
  children.select fun z => let i := finProdFinEquiv.symm z.1; (i.1,i.2,z.2)

/-- Holes in the parallel row numbering come from the corresponding child
rectangle. All other entries retain the exact previous extent. -/
theorem parallel_covers {X : Fin fan → Type*} (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (children : Frame σ (Fin fan × Fin V × Fin w)) (x : σ → Bool)
    (h : ∀ i, Covers (names i) (amount i) (children.select fun z => (i,z)) x) :
    Covers (parallelName names) (fun z => amount z.1 z.2) (parallelRows children) x := by
  have atRow (i : Fin fan) (r : Fin V) (j : Fin w) :
      (parallelRows children).eval x (flat i r,j) = children.eval x (i,r,j) := by
    simp only [parallelRows,Frame.select_eval,unflat_flat]
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (parallelRows children).eval x (flat i (names i v),j)) = amount i v
    simpa only [atRow,Frame.select_eval] using (h i).live v
  · intro i hi
    obtain ⟨⟨a,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hr : r ∉ Set.range (names a) := fun he => hi ((parallelName_mem names a r).mpr he)
    change value (fun j => (parallelRows children).eval x (flat a r,j)) = 0
    simpa only [atRow,Frame.select_eval] using (h a).hole r hr

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedExtent
section
/-! # Exact staged site extent from the live endpoints

The virtual scan groups incoming bits by their actual site row and the binary
addition includes its old private work. A hole receives zero from both inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Word
open private virtual_rep from OAI.Fused.B0365
open private literals capacity from OAI.Fused.B0330x1b
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- No live endpoints touch a row outside the image of the physical site table.
The virtual scan returns a zero incidence sum there. -/
theorem incoming_hole {x : σ → Bool} (h : Views.EndpointData N F siteID edgeID portID x)
    (fit : ∀ v, incoming N v < 2^w) (i : Fin s) (hi : i ∉ Set.range siteID) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) = 0 := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (Views.fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) i 2
  have outside (v : N.Site) : siteID v ≠ i := fun he => hi ⟨v,he⟩
  let : IsEmpty (N.InsideEdge siteID i) := ⟨fun z => outside _ z.property.1⟩
  let : IsEmpty (Supplied N siteID i) := ⟨fun z => by
    rcases z with e | p
    · exact e.property.elim (outside _) (outside _)
    · exact outside _ p.property⟩
  simpa [Views.frame,guessedSize,siteSize,suppliedSize] using hv

variable (work : Frame σ (Fin s × Fin w))

private noncomputable def operands : Frame σ (Fin s × Bool × Fin w) :=
  (parallelFrame work (Views.frame F)).select fun z =>
    if z.2.1 then .inr (.inr (.inr (2,z.1)),z.2.2) else .inl (z.1,z.2.2)

/-- Fixed arithmetic circuit producing every work-plus-incoming width at once.
Endpoint pins suffice to determine the incidence area before any staging
columns or owning cells have been assigned. -/
theorem exists_extent : ∃ f : Frame σ (Fin s × Fin w),
    f.size ≤ work.size + (Views.frame F).size + 1 + s*3*(100*(w+1)^2) ∧
    ∀ x i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b := by
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  obtain ⟨f,hs,hf⟩ := exists_words (operands F work) id (fun _ => expr)
  refine ⟨f,?_,?_⟩
  · simpa [operands,expr,WidthExpr.nodes] using hs
  · intro x i a b fit
    let args := fun t => value (fun j => (operands F work).eval x (i,t,j))
    have ha : args false = a := by simp [args,a,operands]
    have hb : args true = b := by simp [args,b,operands]
    have hev : expr.eval args = a+b := by simp [expr,WidthExpr.eval,Op.apply,ha,hb]
    rw [← hev]
    apply hf x i
    exact ⟨value_lt _,value_lt _,(show expr.eval args < 2^w from hev.trans_lt fit)⟩

/-- The incidence scan and extent addition produce a hole-free row image of
the full current site bank, including self-loops and external ports. -/
theorem extent_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Fin w))
    (hf : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b) :
    Covers siteID (fun v => (state v).size) f x := by
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left _ _).trans_lt (room v)
  constructor
  · intro v
    have h := hf (siteID v)
    dsimp only at h
    rw [old.live,Views.input_size N F siteID edgeID portID rep fit,← hin v] at h
    exact h (room v)
  · intro i hi
    have h := hf i
    dsimp only at h
    rw [old.hole i hi,incoming_hole N F siteID edgeID portID rep fit i hi,Nat.zero_add] at h
    exact h (Nat.two_pow_pos _)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedParallelValue
section
/-! # Parallel composition of persistent private site programs

Every site in the disjoint union executes its child's original private
program, including the observations of newly born paid entries. Its table
is the actual parallel tensor table, on every external and internal input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening PublicParallel Parallel

variable {copies D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Fin copies → Network D P bits)
    (rows : ∀ i, (N i).Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (N i).Site)

private abbrev union := Network.parallel N

private theorem wireOrdinal_eq (z : Incident (N i) v) (k : Fin ((N i).width z.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inl ⟨incident N i v z,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inl ⟨z,k⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (union N) _ _ _ (incident N i v z) k).trans
    ((congrArg (· + k.val) (wireStart_eq N rows portID i v z)).trans (wireOrdinal (N i) _ _ _ z k).symm)

private theorem portOrdinal_eq (p : Attached (N i) v) (k : Fin (bits p.val)) :
    sourceOrder (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ (.inr ⟨attached N i v p,k⟩) =
    Fin.cast (incoming_eq N i v).symm (sourceOrder (N i) (rows i) portID v (.inr ⟨p,k⟩)) := by
  apply Fin.ext
  exact (portOrdinal (union N) _ _ _ (attached N i v p) k).trans
    ((congrArg (· + k.val) (portStart_eq N rows portID i v p)).trans (portOrdinal (N i) _ _ _ p k).symm)

/-- At a copy-site, the disjoint union's incoming vector reads exactly the original child's rows. -/
theorem parallel_inputWords
    (z : ∀ c : Incident (union N) ⟨i,v⟩, Fin ((union N).width c.val) → Bool)
    (x : ∀ u : Attached (union N) ⟨i,v⟩, Fin (bits u.val.2) → Bool) (k : Fin (incoming (N i) v)) :
    inputWords (union N) (parallelName rows) (portRows copies portID) ⟨i,v⟩ z x (Fin.cast (incoming_eq N i v).symm k) =
      inputWords (N i) (rows i) portID v (fun c => z (incident N i v c)) (fun u => x (attached N i v u)) k := by
  obtain ⟨t,rfl⟩ := (sourceOrder (N i) (rows i) portID v).surjective k
  rcases t with ⟨c,k⟩ | ⟨u,k⟩
  · rw [←wireOrdinal_eq]
    exact (inputWords_wire (union N) _ _ _ z x (incident N i v c) k).trans (inputWords_wire (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) c k).symm
  · rw [←portOrdinal_eq]
    exact (inputWords_port (union N) _ _ _ z x (attached N i v u) k).trans (inputWords_port (N i) (rows i) portID v (fun t => z (incident N i v t)) (fun t => x (attached N i v t)) u k).symm

/-- The child state models its actual table in the parent parallel pack, for arbitrary observation weights. -/
theorem Site.Models.parallelPacks {R : Type*} [AddCommMonoid R] (p : Fin copies → Pack D P bits R)
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (portID : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site) (hsize : s.incoming = Inherited.incoming (p i).layout v) (weight : List (Bool × Option ℕ) → R)
    (models : s.Models (p i).layout (rows i) portID v hsize weight (p i).table) :
    let L := Packing.parallelPacks p
    s.Models L.layout (parallelName rows) (portRows copies portID) ⟨i,v⟩
      (hsize.trans (incoming_eq (fun j => (p j).layout) i v).symm) weight L.table := by
  dsimp only
  intro z x
  have hbits (k : Fin s.incoming) := parallel_inputWords (fun j => (p j).layout) rows portID i v z x (Fin.cast hsize k)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
