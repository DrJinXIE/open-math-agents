-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0375x0
import OAI.Fused.B0361ba
import OAI.Fused.B0211
import OAI.Fused.B0349x0
import OAI.Fused.B0226x1
import OAI.Fused.B0194x2

-- SOURCE OAI.Computability.BorderVNP.PackedBottomDynamicGuess
section
/-! # Reindexing original boxes whose report bits depend on their fine wires

A report in an unlinked original site is forced by its selected fine bit.
Thus the complete work-bank bijection must allow the vector of prescribed
report bits to depend on the tuple of free fine guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited BottomRepeat
open scoped Classical
open private bits_left from OAI.Fused.B0349x0
open private work_bit from OAI.Fused.B0375x0

/-- Extract all independent fine guesses from their actual copies of a flat work bank. -/
def Slab.decodeWork (s : Slab) (b : ℕ) (work : Fin (b*s.stride) → Bool) (i : Fin b) : Fin s.guessed → Bool :=
  s.extractGuess (fun j => work (finProdFinEquiv (i,j)))

variable (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool) (x : Fin b → Fin s.incoming → Bool)
variable (uses : (Fin b → Fin s.guessed → Bool) → Fin b → Fin s.used → Bool)

/-- The physical checks with each report taken from the tuple of original wire
guesses decoded at the front of the corresponding private work slabs. -/
def Slab.DynamicChecks (work : Fin (b*s.stride) → Bool) : Prop :=
  WorkChecks s b u x (uses (s.decodeWork b work)) work

/-- Reading the guessed prefixes of a canonical completion recovers exactly its
original fine choices regardless of the prescribed reports. -/
theorem Slab.decode_checked (r : Fin b → Fin s.used → Bool) (g : Fin b → Fin s.guessed → Bool) :
    s.decodeWork b ((s.checkedGuessEquiv b u x r g).val) = g :=
  (s.checkedGuessEquiv b u x r).symm_apply_apply g

/-- Original fine choices biject with the physical work assignments satisfying
all the dependent copy reports, even when some selected bits are false. -/
noncomputable def Slab.dynamicGuessEquiv :
    (Fin b → Fin s.guessed → Bool) ≃ {work : Fin (b*s.stride) → Bool // s.DynamicChecks b u x uses work} where
  toFun g := ⟨(s.checkedGuessEquiv b u x (uses g) g).val,by
    rw [Slab.DynamicChecks,s.decode_checked]
    exact (s.checkedGuessEquiv b u x (uses g) g).property⟩
  invFun w := s.decodeWork b w.val
  left_inv g := s.decode_checked b u x (uses g) g
  right_inv w := by
    apply Subtype.ext
    let r := uses (s.decodeWork b w.val)
    let w' : {work // WorkChecks s b u x r work} := ⟨w.val,w.property⟩
    have eq := congrArg (fun w : {work // WorkChecks s b u x r work} => w.val)
      ((s.checkedGuessEquiv b u x r).apply_symm_apply w')
    exact eq

/-- On the exact fine-wire prefix, the private bank reads its decoded guess or
the corresponding supplied value. This needs only the supplied-lane part of
the copy checks and holds before determining any report bit. -/
theorem Slab.readFine {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool) (i : Fin b)
    (supplied : Fin s.supplied → Bool)
    (hs : ∀ j : Fin s.supplied, bits work input (i.val*s.stride+(s.guessed+j.val)) = supplied j)
    (k : Fin (s.guessed+s.supplied)) :
    bits work input (i.val*s.stride+k.val) =
      (finSumFinEquiv.symm k).elim (s.decodeWork b work i) supplied := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | j
  · simp only [finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,finSumFinEquiv_apply_left,Fin.val_castAdd]
    have hk : a.val < s.stride := by
      have hf := s.fineFits
      have ha := a.isLt
      change a.val < s.capFine+s.incoming+s.capReport
      omega
    exact work_bit work input i ⟨a.val,hk⟩
  · simp only [finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
    exact hs j

/-- The bounded work-bank criteria in the bijection coincide with the original
natural addresses of the private interpreter. -/
theorem Slab.workChecks_bits {d : ℕ} (work : Fin (b*s.stride) → Bool) (input : Fin d → Bool)
    (r : Fin b → Fin s.used → Bool) :
    WorkChecks s b u x r work ↔
      ∀ i : Fin b, s.Checks (fun j => bits work input (i.val*s.stride+j)) (u i) (x i) (r i) := by
  apply forall_congr'
  intro i
  rw [s.checks_iff,s.checks_iff]
  have he : (fun k : Fin s.stride => bits work input (i.val*s.stride+k.val)) =
      fun k : Fin s.stride => if hk : k.val < s.stride then work (finProdFinEquiv (i,⟨k.val,hk⟩)) else false := by
    funext k
    simp only [k.isLt,dite_true,Fin.eta]
    exact work_bit work input i k
  rw [he]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedValue
section
/-! # Retaining the contraction of a nondeterministic private site

A site's value is the sum over its private choices. The new interval rows
determine exactly one copy of its old incident words for each successor
assignment, while the old private choices and their weights are preserved.
The reconstruction is expressed in the physical virtual-cell input order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- Pack the actual old incident words and attached exterior ports in virtual-cell order. -/
noncomputable def inputWords (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) : Bool :=
  ((sourceOrder N edgeID portID v).symm k).elim (fun b => z b.1 b.2) (fun b => x b.1 b.2)

/-- The stored input vector returns the physical cable at its exact source ordinal. -/
theorem inputWords_wire (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (c : Incident N v) (k : Fin (N.width c.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inl ⟨c,k⟩)) = z c k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- The stored input vector returns the external port at its exact source ordinal. -/
theorem inputWords_port (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (u : Attached N v) (k : Fin (bits u.val)) :
    inputWords N edgeID portID v z x (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)) = x u k := by
  rw [inputWords,(sourceOrder N edgeID portID v).symm_apply_apply]; rfl

/-- A private program realizes the physical local table after summing all of its
old work bits for every cable and port input. -/
def Site.Models {R : Type*} [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming N v)
    (weight : List (Bool × Option ℕ) → R) (table : N.Tables R) : Prop :=
  ∀ z x, s.value weight (fun k => inputWords N edgeID portID v z x (Fin.cast hsize k)) = table v z x

variable [NeZero D] {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm)

private noncomputable abbrev out := output e p bin perm positive first q

/-- Once the concrete interval cover reads the physical successor bits, retaining
the older sparse state realizes the actual old-site entry of the sewn pack.
This includes arbitrary multiplicity of successful old private assignments. -/
theorem value_retain_read (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (s : Site) (hsize : s.incoming = incoming p.layout v) (locality : s.Local)
    (weight : List (Bool × Option ℕ) → K) (models : s.Models p.layout oldID portID v hsize weight p.table)
    {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (input : Fin n → Bool) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (hread : ∀ k, input (read k) = inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hsize k)) :
    (s.retain n cuts).value weight input =
      (out e p bin perm positive first q).layout.read (out e p bin perm positive first q).table y x (.inl v) := by
  rw [value_retain s locality cuts read cover,old_table_read]
  exact (congrArg (s.value weight) (funext hread)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeDirectories
section
/-! # Expanding the field-valued host into all actual sparse private work tapes

The independently opened endpoints supply each inherited site's incoming
lanes in the same order as the public geometry. Each site's tensor entry
is the sum of its field-weighted observations over all private work bits.
Distributing these sums retains every successful sign and selected scalar
ID, as well as zero-valued observations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing Packing.Inherited BorderVNP.Cube.Physical
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits} {F : Type*} [Field F]

/-- The inherited sparse directories realizing the actual field table of
one selected packed host. -/
structure FieldSiteDirectory (N : Network D P bits) (T : N.Tables F) where
  /-- Edge directory capacity. -/
  edgeCapacity : ℕ
  /-- External port directory capacity. -/
  portCapacity : ℕ
  /-- The actual numbered edge and port rows. -/
  edgeID : N.Edge ↪ Fin edgeCapacity
  /-- Public row number of each external port. -/
  portID : P ↪ Fin portCapacity
  /-- Sparse field site attached at each original position. -/
  site : N.Site → Inherited.Site
  /-- Every numbered scalar entry has a fixed field value. -/
  values : ℕ → F
  /-- Incident rows supply the precise width recorded at the site. -/
  incoming : ∀ v, (site v).incoming = Inherited.incoming N v
  /-- Field-valued site realizations, propagated through the genuine history. -/
  models : ∀ v, (site v).Models N edgeID portID v (incoming v) (fieldWeight values) T

namespace FieldSiteDirectory

variable {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)

/-- All private work bits of all inherited sparse sites, in their actual local lengths. -/
abbrev Work := ∀ v : N.Site, Fin (S.site v).work → Bool

/-- The incoming lanes, after the two packet endpoints have been opened. -/
noncomputable def input (x : Ports bits) (a : L.Path) (v : N.Site) :
    Fin (S.site v).incoming → Bool :=
  fun k => inputWords N S.edgeID S.portID v
    (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
    (fun p => x p.val) (Fin.cast (S.incoming v) k)

/-- Actual scalar contribution of one site's parsed list of signs and table positions. -/
noncomputable def siteValue (x : Ports bits) (a : L.Path) (v : N.Site)
    (work : Fin (S.site v).work → Bool) : F :=
  ((S.site v).observe (Inherited.bits work (S.input L x a v))).elim 0 (fieldWeight S.values)

/-- The row validity tests and private factors are now all evaluated at
fixed bits, without contracting any hidden original or paid site. -/
noncomputable def hostValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  if ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧ readEnd a.2.1 a.2.2.1 true z = false then
    ∏ v, S.siteValue L x a v (work v)
  else 0

/-- Product of the fully opened host and cube on one complete assignment. -/
noncomputable def pathValue (x : Ports bits) (a : L.Path) (work : S.Work) : F :=
  S.hostValue L x a work * cubeTermWeight L.table (fun _ _ => 1) a.2

/-- Each host entry at independently supplied endpoint words has the full
sum over the real site work bits, including all bottom private choices. -/
theorem host_eq_sum (x : Ports bits) (a : L.Path) :
    L.scalarHost T x a.1 a.2.1 a.2.2.1 = ∑ work : S.Work, S.hostValue L x a work := by
  by_cases hp : ∀ z ∉ Set.range L.slot, readEnd a.2.1 a.2.2.1 false z = false ∧
      readEnd a.2.1 a.2.2.1 true z = false
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_left hp]
    let read (v : N.Site) := T v
      (fun i => siteWord N L.cell v i a.1 (fun dir j => readEnd a.2.1 a.2.2.1 dir (L.slot j)))
      (fun p => x p.val)
    trans ∏ v, read v
    · exact Fintype.prod_fiberwise L.cell read
    · refine (Finset.prod_congr rfl (fun v _ => (S.models v _ _).symm)).trans ?_
      exact Fintype.prod_sum (S.siteValue L x a)
  · simp only [FieldPacketPlan.scalarHost,hostValue,ite_eq_right hp,Finset.sum_const_zero]

/-- At every full cube assignment, the true scalar weight is the sum of
the sparse physical table products on the fine work assignments. -/
theorem weight_eq_sum (x : Ports bits) (a : L.Path) :
    L.weight T x a = ∑ work : S.Work, S.pathValue L x a work := by
  rw [L.weight_eq_cubeTermWeight]
  simp only [pathValue,← Finset.sum_mul]
  simp only [cubeTermWeight,one_mul]
  rw [S.host_eq_sum L x a]

end FieldSiteDirectory
end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerRead
section
/-! # The layer projection reads the exact whole input words of the inherited table

The virtual-site source orders on the two generations enclose the concrete
band/port projection. Applying that projection to the current physical input
vector retrieves precisely the old table's incident cable and exterior words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (G e p bin perm positive first q).Edge ↪ Fin nf) (portID : P ↪ Fin np)

/-- The concrete packed successor inputs at the retained site's current physical
address, using the actual cable assignment and the supplied free port words. -/
noncomputable def successorInput (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    Fin (incoming (G e p bin perm positive first q) (.inl v)) → Bool :=
  inputWords (G e p bin perm positive first q) nextID portID (.inl v) (fun u => y u.val) (fun u => x u.val)

/-- Reassembly of the old site's complete packed input by the actual physical layer map. -/
theorem layerRead_inputs (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    successorInput e p bin perm positive first q v nextID portID y x ∘
      layerRead e p bin perm positive first q v oldID nextID portID =
      inputWords p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) := by
  let G := G e p bin perm positive first q
  let O := sourceOrder p.layout oldID portID v
  let S := sourceOrder G nextID portID (.inl v)
  let z := fun u : Incident G (.inl v) => y u.val
  let t := fun u : Attached G (.inl v) => x u.val
  funext i
  obtain ⟨l,rfl⟩ := O.surjective i
  change inputWords G nextID portID (.inl v) z t
    (S (laneOfOld e p bin perm positive first q v (O.symm (O l)))) = _
  rw [O.symm_apply_apply]
  rcases l with ⟨u,k⟩ | ⟨u,k⟩
  · let b := (p.layout.bandIndex (label p.layout bin perm m) u.val).symm k
    change inputWords G nextID portID (.inl v) z t
      (S (.inl ⟨oldBandWire e p bin perm positive first q v u b.1,
        Fin.cast (oldBandWire_width e p bin perm positive first q v u b.1).symm b.2⟩)) = _
    let edge := oldBandWire e p bin perm positive first q v u b.1
    let index := Fin.cast (oldBandWire_width e p bin perm positive first q v u b.1).symm b.2
    exact (inputWords_wire G nextID portID (.inl v) z t edge index).trans
      ((oldBandWord_read e p bin perm positive first q y v u b.1 b.2).symm.trans
        (inputWords_wire p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) u k).symm)
  · change inputWords G nextID portID (.inl v) z t (S (.inr ⟨portOfOld e p bin perm positive first q v u,k⟩)) = _
    exact (inputWords_port G nextID portID (.inl v) z t (portOfOld e p bin perm positive first q v u) k).trans
      (inputWords_port p.layout oldID portID v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) u k).symm

/-- Transfer a physical cover to a site state with the same certified input extent. -/
theorem Covers.castOld {a b n : ℕ} {cuts : List Slice} {read : Fin b → Fin n} (ha : a = b)
    (cover : Covers b n cuts read) : Covers a n cuts (read ∘ Fin.cast ha) := by
  subst a
  exact cover

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
