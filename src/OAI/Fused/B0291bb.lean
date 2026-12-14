-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0275
import OAI.Fused.B0285x1
import OAI.Computability.BorderVNP.CoverDescriptorPlacementFrame
import OAI.Fused.B0244

-- SOURCE OAI.Computability.BorderVNP.CoverProductMetadataFrame
section
/-!
# Relative metadata selected by low product-tile addresses

A relative catalog entry is supplied by its one-hot type and the current
product tile by its canonical deck wires. Each coordinate is projected to the
fixed low quotient before a single finite lookup emits all requested
metadata bits. The lookup table can contain segment IDs, bins, or histogram
positions, and its gate bound is uniform in the high cover depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Dynamic relative type and product-address input for a finite metadata table. -/
def metadataInput {T : Type*} [DecidableEq T] {q : ℕ} (l : ℕ) (t : T) (x : Fin q → Deck l) :
    T ⊕ (Fin q × Slots (width l)) → Bool :=
  Sum.elim (fun s => decide (s=t)) (fun p => deckWires l (x p.1) p.2)

private theorem metadataInput_injective {T : Type*} [DecidableEq T] (q k : ℕ) :
    Function.Injective (fun p : T × (Fin q → Deck k) => metadataInput k p.1 p.2) := by
  intro a b h
  apply Prod.ext
  · have he := congrFun h (.inl a.1)
    simpa [metadataInput] using he
  · funext i
    apply deckWires_injective k
    funext j
    exact congrFun h (.inr (i,j))

/-- A polynomial-size frame performs any fixed finite lookup indexed by the
one-hot relative type and all low residues of a `q`-factor tile. All table
entries share the same actual high-to-low quotient computations. -/
theorem productMetadataFrames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I]
    (q k : ℕ) :
    ∃ C e : ℕ, ∀ (l : ℕ) (h : k ≤ l) (table : T → (Fin q → Deck k) → I → Bool),
      ∃ f : Frame (T ⊕ (Fin q × Slots (width l))) I, f.size ≤ C*(l+1)^e ∧
        ∀ (t : T) (x : Fin q → Deck l),
          f.eval (metadataInput l t x) = table t (fun i => deckReduction h (x i)) := by
  obtain ⟨D,e,hD⟩ := deckReduction_frames
  let N := Fintype.card (T × (Fin q → Deck k))
  let L := N*(3*Fintype.card (T ⊕ (Fin q × Slots (width k)))+2) + Fintype.card I*(2*N+1)
  refine ⟨1+q*D+L,e,?_⟩
  intro l h table
  obtain ⟨low,hl,hel⟩ := hD l k h
  let read (i : Fin q) (j : Slots (width l)) : T ⊕ (Fin q × Slots (width l)) := .inr (i,j)
  let factors (i : Fin q) := low.subst (Frame.initial (read i))
  obtain ⟨all,ha,hea⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin q => Slots (width k)) factors
  let joint := Crossing.parallelFrame (Frame.initial Sum.inl)
    (all.select fun z : Fin q × Slots (width k) => ⟨z.1,z.2⟩)
  have hj : joint.size ≤ 1+q*D*(l+1)^e := by
    have hb : all.size ≤ 1+q*low.size := by
      simpa [factors] using ha
    simp only [joint, Crossing.parallelFrame_size, Frame.initial_size, zero_add, Frame.select_size]
    exact hb.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hl) _)
  have hjEval (t : T) (x : Fin q → Deck l) :
      joint.eval (metadataInput l t x) = metadataInput k t (fun i => deckReduction h (x i)) := by
    funext j
    cases j with
    | inl s => simp [joint,metadataInput]
    | inr z =>
      have hr : (Frame.initial (read z.1)).eval (metadataInput l t x) = deckWires l (x z.1) :=
        funext fun i => by simp [read,metadataInput]
      simp only [joint, Crossing.parallelFrame_eval_inr, Frame.select_eval, hea, factors,
        Frame.subst_eval, hr, hel]
      rfl
  let key (p : T × (Fin q → Deck k)) := metadataInput k p.1 p.2
  obtain ⟨pick,hp,hep⟩ := lookupFrame key (metadataInput_injective q k) (fun p => table p.1 p.2)
  refine ⟨pick.subst joint, ?_, ?_⟩
  · change pick.size ≤ L at hp
    rw [Frame.subst_size]
    have hz : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    apply (Nat.add_le_add hj hp).trans
    have hL := Nat.mul_le_mul_left L hz
    simp only [Nat.mul_one] at hL
    nlinarith only [hz,hL]
  · intro t x
    funext i
    rw [Frame.subst_eval,hjEval]
    exact congrFun (hep (t,fun j => deckReduction h (x j))) i

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverPackRowFrame
section
/-! # Exact tile and relative metadata of a moved pack row

The circuit reads a relative catalog index, a tuple of shared posttranslations
and a deep tile address. It emits both the moved tile and all finite metadata
bits in one shared frame. Instantiating the finite tables by geometric carries
and relative-frame predicates computes the actual results on representatives,
including tie-resolved tile boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

/-- Input wires of a single typed pack row, with its common deck translation. -/
def rowInput {T : Type*} [DecidableEq T] {q l z : ℕ} (t : T)
    (shift : Fin q → Deck l) (x : Fin q → Deck z) : T ⊕ (ProductSlots q l ⊕ ProductSlots q z) → Bool :=
  Sum.elim (fun u => decide (u=t)) (Sum.elim (productWires l shift) (productWires z x))

/-- One polynomial bound covers all finite displacement and metadata tables.
The output is the moved tile together with every low-residue metadata bit. -/
theorem packRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (offset : T → Fin q → Deck (1+2*a) → Deck (d+2*a))
      (table : T → (Fin q → Deck (1+2*a)) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t shift x,
      f.eval (rowInput t shift x) =
        Sum.elim (productWires _ (translatedProductPlacement hg hd perm (offset t) shift x))
          (table t (fun i => deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) (x i))) := by
  obtain ⟨P,p,hP⟩ := descriptorPlacement_frames (T := T) hg
  obtain ⟨M,m,hM⟩ := productMetadataFrames (T := T) (I := I) q (1+2*a)
  let zt : TimeBound := TimeBound.variable + .const (2*a+2*a)
  let cost : TimeBound := .const P * TimeBound.variable^p + .const M * zt^m
  obtain ⟨C,e,_,_,hc⟩ := cost.growth
  refine ⟨C,e,?_⟩
  intro d hd perm offset table
  let z := d+2*a+2*a
  have hk : 1+2*a ≤ z := by dsimp [z]; omega
  obtain ⟨place,hp,hep⟩ := hP d hd perm offset
  obtain ⟨lookup,hm,hem⟩ := hM z hk table
  let pick (i : T ⊕ ProductSlots q z) : T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q z) :=
    i.elim Sum.inl (Sum.inr ∘ Sum.inr)
  let get := Frame.initial pick
  refine ⟨Crossing.parallelFrame place (lookup.subst get), ?_, ?_⟩
  · have hz : zt.eval (d+1) = z+1 := by simp [zt,z]; omega
    have h := hc (d+1) (by omega)
    simp only [cost,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_const,hz] at h
    simpa only [Crossing.parallelFrame_size,Frame.subst_size,get,Frame.initial_size,zero_add] using
      (Nat.add_le_add hp hm).trans h
  · intro t shift x
    have hget : get.eval (rowInput t shift x) = metadataInput z t x := by
      funext i
      cases i <;> simp [get,pick,rowInput,metadataInput,productWires]
    funext i
    cases i with
    | inl i => exact (Crossing.parallelFrame_eval_inl ..).trans (congrFun (hep t shift x) i)
    | inr i =>
      rw [Crossing.parallelFrame_eval_inr,Frame.subst_eval,hget,hem]
      rfl

set_option maxHeartbeats 1200000 in
/-- The complete per-row geometric computation. The relative type supplies
the frame in each source factor, and any finite classification of the moved
relative frames (for example the segment or bin) is emitted alongside the
true translated tile. The polynomial bound is uniform in all these tables. -/
theorem geometricPackRow_frames {T I : Type*} [Fintype T] [DecidableEq T] [Fintype I] {q a : ℕ}
    {g : Fin q → Cover.Frame.SL} (hg : ∀ i, Cover.Frame.Clears (g i) a) :
    ∃ C e : ℕ, ∀ (d : ℕ) (_ : 1 ≤ d) (perm : Equiv.Perm (Fin q))
      (relative : T → Fin q → Cover.Frame.SL) (classify : T → (Fin q → Cover.Frame.SL) → I → Bool),
      ∃ f : Frame (T ⊕ (ProductSlots q (d+2*a) ⊕ ProductSlots q (d+2*a+2*a)))
        (ProductSlots q (d+2*a) ⊕ I), f.size ≤ C*(d+1)^e ∧ ∀ t (shift x : Fin q → gamma 1),
        let moved (i : Fin q) := gammaSL 1 (shift i) *
          (g i * (gammaSL 1 (x (perm i)) * relative t (perm i)))
        f.eval (rowInput t (fun i => (shift i : Deck (d+2*a))) (fun i => (x i : Deck (d+2*a+2*a)))) =
          Sum.elim (productWires _ fun i => (Cover.Frame.frameCarry (moved i) : Deck (d+2*a)))
            (classify t fun i => Cover.Frame.relativeFrame (moved i)) := by
  obtain ⟨C,e,hr⟩ := packRow_frames (T := T) (I := I) hg
  refine ⟨C,e,?_⟩
  intro d hd perm relative classify
  let offset (t : T) (i : Fin q) (low : Deck (1+2*a)) : Deck (d+2*a) :=
    (Cover.Frame.frameCarry (Cover.Frame.movedLowFrame (g i) low (relative t (perm i))) : Deck (d+2*a))
  let table (t : T) (low : Fin q → Deck (1+2*a)) := classify t (fun i =>
    Cover.Frame.relativeFrame (Cover.Frame.movedLowFrame (g i) (low (perm i)) (relative t (perm i))))
  obtain ⟨f,hs,he⟩ := hr d hd perm offset table
  refine ⟨f,hs,?_⟩
  intro t shift x
  dsimp only
  rw [he,translatedProductPlacement_geometric hg hd perm (relative t) shift x]
  congr 1
  apply congrArg (classify t)
  funext i
  rw [Cover.Frame.relativeFrame_translate,Cover.Frame.moved_relative_eq (hg i)]
  rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentFrame
section
/-!
# Boolean circuits for recovering segment tags from ordered site rows

The input gives the two site tags in one-hot form and their canonical product
tile words. The circuit extracts a fixed low window in each coordinate, then
reads a finite table on the two tags and two low residues. No circuit evaluates
a distance or a real-coordinate chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog AddressCircuit StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

/-- One endpoint's normalized site index and product deck address. -/
abbrev FieldBit (Site I : Type*) (l : ℕ) := Site ⊕ I × Slots (width l)

/-- Two public endpoint rows in the stable cable orientation. -/
def pairInput {Site I : Type*} [DecidableEq Site] (l : ℕ) (a b : Site) (x y : I → Deck l) :
    Bool × FieldBit Site I l → Bool := fun z =>
  if z.1 then z.2.elim (fun u => decide (u=a)) (fun i => deckWires l (x i.1) i.2)
  else z.2.elim (fun u => decide (u=b)) (fun i => deckWires l (y i.1) i.2)

private def jointTag {Site I : Type*} (l : ℕ) (u : Site × Site) :
    Expr (Bool × FieldBit Site I l) :=
  .and (.input (true,.inl u.1)) (.input (false,.inl u.2))

/-- A depth-polynomial row circuit reads an arbitrary fixed finite table on
the ordered site tags and their relative low deck displacement. -/
theorem pairLookup_frames {Site I Out : Type*} [Fintype Site] [DecidableEq Site]
    [Fintype I] [Fintype Out] (k : ℕ) :
    ∃ C e, ∀ l (hk : k ≤ l) (read : Site → Site → (I → Deck k) → Out → Bool),
      ∃ f : Frame (Bool × FieldBit Site I l) Out, f.size ≤ C*(l+1)^e ∧ ∀ a b x y,
        f.eval (pairInput l a b x y) = read a b fun i => deckReduction hk ((x i)⁻¹ * y i) := by
  let q := Fintype.card (Bool × I)
  let enum : Fin q ≃ Bool × I := (Fintype.equivFin _).symm
  obtain ⟨P,e,hP⟩ := productMetadataFrames (T := Site × Site) (I := Out) q k
  refine ⟨3*Fintype.card (Site × Site)+P,e,?_⟩
  intro l hk read
  let table (v : Site × Site) (s : Fin q → Deck k) :=
    read v.1 v.2 fun i => (s (enum.symm (true,i)))⁻¹ * s (enum.symm (false,i))
  obtain ⟨get,hsize,heval⟩ := hP l hk table
  let tag : Frame (Bool × FieldBit Site I l) (Site × Site) :=
    (Frame.initial id).step (jointTag l)
  let addr : Frame (Bool × FieldBit Site I l) (Fin q × Slots (width l)) :=
    Frame.initial fun i => ((enum i.1).1,.inr ((enum i.1).2,i.2))
  let joint := Crossing.parallelFrame tag addr
  refine ⟨get.subst joint,?_,?_⟩
  · have ht := Frame.step_size_le (Frame.initial id) (jointTag (I := I) (Site := Site) l) 3 fun _ => le_rfl
    have hs : joint.size ≤ 3*Fintype.card (Site × Site) := by
      simpa [joint,tag,addr,mul_comm] using ht
    rw [Frame.subst_size]
    have one : 1 ≤ (l+1)^e := Nat.one_le_pow _ _ (by omega)
    exact (Nat.add_le_add hs hsize).trans (by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (3*Fintype.card (Site × Site)) one) _)
  · intro a b x y
    let s (i : Fin q) := if (enum i).1 then x (enum i).2 else y (enum i).2
    have hj : joint.eval (pairInput l a b x y) = metadataInput l (a,b) s := by
      funext z
      cases z with
      | inl u =>
        simp [joint,tag,Frame.step_eval,jointTag,Expr.eval,pairInput,metadataInput,Prod.ext_iff]
      | inr u =>
        rw [show joint = Crossing.parallelFrame tag addr from rfl,Crossing.parallelFrame_eval_inr]
        change addr.eval (pairInput l a b x y) u = deckWires l (s u.1) u.2
        cases hc : (enum u.1).1 <;> simp [addr,pairInput,s,hc]
    funext j
    rw [Frame.subst_eval,hj,heval]
    simp [table,s]

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Physical site row in the finite catalog and deck-wire representation. -/
noncomputable def siteBits {d : ℕ} (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) :
    FieldBit (↥S) (Cube D) (d+1) → Bool :=
  Sum.elim (fun u => decide (u=(⟨relative d x,hx⟩ : ↥S)))
    (fun z => deckWires (d+1) (productAddress d x z.1) z.2)

/-- Exactly the two wiresets obtained by following an old cable's source and destination IDs. -/
noncomputable def endpointBits {d : ℕ} (x y : SurfaceHost (Cube D) (d+1))
    (hx : relative d x ∈ S) (hy : relative d y ∈ S) : Bool × FieldBit (↥S) (Cube D) (d+1) → Bool :=
  pairInput (d+1) (⟨relative d x,hx⟩ : ↥S) ⟨relative d y,hy⟩ (productAddress d x) (productAddress d y)

/-- The output row has no tag for a coincident cable and has precisely one
distance-realizing catalog tag for every positive-length short cable. -/
def TypeRow (d : ℕ) (f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types) : Prop :=
  (∀ (x : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S),
    f.eval (endpointBits x x hx hx) = fun _ => false) ∧
  ∀ (x y : SurfaceHost (Cube D) (d+1)) (hx : relative d x ∈ S) (hy : relative d y ∈ S),
    x ≠ y → dist x y ≤ 2*h → ∃ t : B.types, Realizes x y t.val.ends ∧
      f.eval (endpointBits x y hx hy) = fun u => decide (u=t)

/-- A shared depth-polynomial circuit reads both endpoint records, including
zero-length cables that must contribute zero to the population. -/
theorem totalTypeRow_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f, f.size ≤ C*(d+2)^e ∧ TypeRow B d f := by
  obtain ⟨k,valid⟩ := exists_total_lookup_level B
  obtain ⟨C,e,frames⟩ := pairLookup_frames (Site := ↥S) (I := Cube D) (Out := ↥B.types) k
  refine ⟨k,C,e,?_⟩
  intro d hk
  let read (a b : ↥S) (disp : Cube D → Deck k) (t : B.types) := decide (lookup B k (a.val,b.val,disp) = some t)
  obtain ⟨f,hs,hf⟩ := frames (d+1) hk read
  refine ⟨f,hs,?_,?_⟩
  · intro x hx
    rw [endpointBits,hf]
    funext u
    change decide (lookup B k (endpointKey hk x x) = some u) = false
    simp [(valid hk).1 x]
  intro x y hx hy hn hxy
  obtain ⟨t,ht,hr⟩ := (valid hk).2 x y hx hy hn hxy
  refine ⟨t,hr,?_⟩
  rw [endpointBits,hf]
  funext u
  change decide (lookup B k (endpointKey hk x y) = some u) = decide (u=t)
  simp [ht,eq_comm]

/-- The tag recovery circuit supplies a genuine catalog realization of every
active ordered cable from the two words obtained by the public endpoint join. -/
theorem geometricLookup_frames :
    ∃ k C e, ∀ d, k ≤ d+1 → ∃ f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types,
      f.size ≤ C*(d+2)^e ∧ ∀ (x y : SurfaceHost (Cube D) (d+1))
      (hx : relative d x ∈ S) (hy : relative d y ∈ S), x ≠ y → dist x y ≤ 2*h →
      ∃ t : B.types, Realizes x y t.val.ends ∧ f.eval (endpointBits x y hx hy) = fun u => decide (u=t) := by
  obtain ⟨k,C,e,frames⟩ := totalTypeRow_frames B
  refine ⟨k,C,e,?_⟩
  intro d hd
  obtain ⟨f,hf,he⟩ := frames d hd
  exact ⟨f,hf,he.2⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSegmentLabels
section
/-!
# Jointly realized geometric labels for the public segment reader

The labels used by the fitted-pack and mean-coverage proofs can be chosen
to agree with the Boolean row circuit simultaneously on all active edges.
The enabled bit is computed from the original charge bit and the presence of
a segment tag, which removes coincident and unused cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Epoch Catalog Crossing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D d : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
variable (catalogued : ∀ i v, relative d (sites i v) ∈ S)

/-- The two canonically encoded site payloads of an actual edge in one of the packs. -/
noncomputable def cableBits (i : Fin copies) (e : (input i).layout.Edge) :=
  endpointBits (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e))
    (catalogued i _) (catalogued i _)

/-- Fitted placement may use the exact type chosen by the circuit on every cable
of every pack. The two endpoints have a common integral lift with unchanged length. -/
theorem labels_of_typeRow {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types}
    (row : TypeRow B d f)
    (positive : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (short : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) :
    ∃ L : Labels B input active sites, ∀ w : Active input active,
      f.eval (cableBits input sites catalogued w.1 w.2.val) = fun u => decide (u=L.kind w) := by
  have edge (w : Active input active) := row.2 _ _ (catalogued w.1 _) (catalogued w.1 _) (positive w) (short w)
  choose kind represented read using edge
  choose lift src dst len using represented
  exact ⟨⟨kind,lift,src,dst,fun w => (len w).symm.trans (kind w).val.dist_ends⟩,read⟩

/-- The enabled wire tests the original charge and the existence of a type bit.
The circuit shares its type outputs with the following motion table. -/
private noncomputable def enabledExpr {T : Type*} [Fintype T] {X : Type*} :
    Expr ((Unit ⊕ X) ⊕ T) :=
  .and (.input (.inl (.inl ()))) (Expr.disjoin (Finset.univ.toList.map fun t : T => .input (.inr t)))

private theorem enabledExpr_size {T X : Type*} [Fintype T] :
    (enabledExpr (T := T) (X := X)).size ≤ 2*Fintype.card T+3 := by
  let xs := Finset.univ.toList.map fun t : T => (Expr.input (.inr t) : Expr ((Unit ⊕ X) ⊕ T))
  have h := Expr.size_disjoin_le xs 1 fun z hz => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    rfl
  change 1+(Expr.disjoin xs).size+1 ≤ _
  dsimp [xs]
  simp [xs] at h
  omega

/-- Forward the type mask and compute one public activity bit from its presence. -/
noncomputable def markRow {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    Frame (Unit ⊕ X) (Unit ⊕ T) :=
  let typed := (f.subst (Frame.initial Sum.inr)).withInput
  let mark := (Frame.initial id).step fun _ : Unit => enabledExpr (T := T) (X := X)
  (parallelFrame mark (Frame.initial Sum.inr)).subst typed

/-- Gate cost of the charge-and-presence computation. -/
theorem markRow_size {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T) :
    (markRow f).size ≤ f.size + 2*Fintype.card T+3 := by
  have h := Frame.step_size_le (Frame.initial id) (fun _ : Unit => enabledExpr (T := T) (X := X))
    _ (fun _ => enabledExpr_size)
  simpa [markRow, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- The forwarded type bits are exactly the outputs of the geometric reader. -/
theorem markRow_tag {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) (t : T) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inr t) = f.eval x t := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.withInput_eval_inr]

/-- The presence bit ignores zero-length or uncharged wires and accepts every
charged wire carrying a catalog tag. -/
theorem markRow_enabled {T X : Type*} [Fintype T] [Fintype X] (f : Frame X T)
    (b : Bool) (x : X → Bool) :
    (markRow f).eval (Sum.elim (fun _ => b) x) (.inl ()) = true ↔ b = true ∧ ∃ t, f.eval x t = true := by
  have get : (Frame.initial (Sum.inr : X → Unit ⊕ X)).eval (Sum.elim (fun _ => b) x) = x :=
    funext fun _ => by simp
  simp [markRow,Frame.subst_eval,get,Frame.step_eval,enabledExpr,Expr.eval,
    Expr.eval_disjoin_true,Frame.withInput_eval_inl,Frame.withInput_eval_inr]

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end
