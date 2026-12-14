-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0326
import OAI.Fused.B0197x0
import OAI.Fused.B0327x0
import OAI.Fused.B0256
import OAI.Fused.B0211
import OAI.Fused.B0316
import OAI.Fused.B0245
import OAI.Fused.B0327x2
import OAI.Fused.B0249x1
import OAI.Fused.B0268x1
import OAI.Fused.B0287x2
import OAI.Fused.B0300x5
import OAI.Fused.B0076x4
import OAI.Fused.B0321x0
import OAI.Fused.B0324
import OAI.Computability.BorderVNP.FiniteEvaluatorSigned
import OAI.Fused.B0236x0

-- SOURCE OAI.Computability.BorderVNP.PackedGridPadding
section
/-! # Private zero factors for unused directed cable lanes

Padding is stored in the one-copy private site box. Each unused incident lane gets one
Boolean factor, at both endpoints of the public cable. This realizes the actual
`ChannelPacking.ZeroPad` constraint without exposing any private used-width field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)

/-- All local public cable bits, prior to dropping the privately used addresses. -/
abbrev LocalLane := {q : Q // src q = v ∨ dst q = v} × Fin H

/-- A padding test is needed precisely for a lane that carries no fine wire bit. -/
def unused (l : LocalLane (H := H) (src := src) (dst := dst) v) : Prop :=
  (l.1.val,l.2) ∉ Set.range packing.address

/-- Store a unary truth-table guard for the bit zero. -/
def zeroFactor (addr : ℕ) : Factor := .truth [addr] [true,false]

/-- The unary truth-table guard accepts exactly a false bit at its actual address. -/
theorem observe_zero (addr : ℕ) (bank : ℕ → Bool) (off copy : ℕ) :
    (zeroFactor addr).observe bank off copy = if bank (off+addr) then none else some (false,none) := by
  cases h : bank (off+addr) <;> simp [zeroFactor,Factor.observe,word,h]

/-- The privately stored padding portion of a single site's box. Only the bit
addresses, not the original fine wire directory, need to be read by the checker. -/
noncomputable def factors (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) : List Factor :=
  ((Finset.univ.filter (unused packing v)).toList).map (fun l => zeroFactor (addr l))

/-- The concrete list of initial padding factors succeeds exactly when all unused bits
on all incident public cable words are zero. -/
theorem factors_pass (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (bank : ℕ → Bool) (off copy : ℕ)
    (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    ((factors packing v addr).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ q, packing.ZeroPad q.val (a q) := by
  simp only [List.all_eq_true, factors,List.mem_map,forall_exists_index,and_imp,Finset.mem_toList,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h q i hi
    have hh := h _ (q,i) hi rfl
    rw [observe_zero,reads] at hh
    cases hz : a q i <;> simp_all
  · rintro h _ l hu rfl
    rw [observe_zero,reads,h l.1 l.2 hu]
    rfl

/-- A sparse padding list requires at most one factor per local bit; every copy reuses
this list. A loop's two endpoint occurrences may share the same zero condition. -/
theorem factors_length_le (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ) :
    (factors packing v addr).length ≤ Fintype.card {q : Q // src q = v ∨ dst q = v} * H := by
  unfold factors
  rw [List.length_map,Finset.length_toList]
  exact Finset.card_filter_le .. |>.trans_eq (by simp [LocalLane])

/-- The packed grid's local tensor is exactly the result of checking the private
zero factors before reading the original table on its fine subwords. -/
theorem tables_eq {R : Type*} [CommSemiring R] (t : N.Tables R)
    (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)
    (a : {q : Q // src q = v ∨ dst q = v} → Fin H → Bool)
    (x : ∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool)
    (bank : ℕ → Bool) (off copy : ℕ) (reads : ∀ l, bank (off+addr l) = a l.1 l.2) :
    packing.tables t v a x =
      if (factors packing v addr).all (fun f => (f.observe bank off copy).isSome) then
        Diagonal.CellEntries.unpackFactor packing t v a x else 0 := by
  have h := factors_pass packing v addr a bank off copy reads
  by_cases hp : ∀ q, packing.ZeroPad q.val (a q) <;>
    simp [Network.ChannelPacking.tables,Diagonal.CellEntries.unpackFactor,h,hp]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridPaddingBudget
section
/-! # Static charge and sparse packet fields for private neighbor padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPadding

open Crossing CellSparse Finset
open scoped Classical
variable {D H : ℕ} {P Q : Type} {bits : P → ℕ} [Fintype Q] {N : Network D P bits}
variable {src dst : Q → N.Site} (packing : N.ChannelPacking src dst H) (v : N.Site)
variable (addr : LocalLane (H := H) (src := src) (dst := dst) v → ℕ)

/-- Padding uses a single one-bit truth table. Its scalar packet and static comparison
matrix both have length six. -/
theorem zeroFactor_size (i : ℕ) : (Packet.factor (zeroFactor i)).length = 6 ∧
    (zeroFactor i).staticMass = 6 := ⟨rfl,rfl⟩

/-- The only nonconstant raw field of a zero factor is its actual relative lane address. -/
theorem zeroFactor_fields {U i : ℕ} (h2 : 2 ≤ U) (hi : i ≤ U) :
    Packet.FactorFields (zeroFactor i) U := by
  simp [Packet.FactorFields,zeroFactor,Factor.FieldBound,Factor.TableBound,hi,h2]
  omega

/-- Every stored padding factor meets the bound when its privately stored lane address
does. This statement concerns the actual appended factor list. -/
theorem factors_fields {U : ℕ} (h2 : 2 ≤ U) (ha : ∀ l, addr l ≤ U) :
    ∀ f ∈ factors packing v addr, Packet.FactorFields f U := by
  rintro f hf
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
  exact zeroFactor_fields h2 (ha l)

/-- Summing the actual scalar word lengths and static matrix masses over the stored
padding tests gives six times their number in either metric. -/
theorem factors_cost :
    ((factors packing v addr).map (fun f => (Packet.factor f).length)).sum =
        6*(factors packing v addr).length ∧
      ((factors packing v addr).map Factor.staticMass).sum = 6*(factors packing v addr).length := by
  unfold factors
  generalize (univ.filter (unused packing v)).toList = ls
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,(zeroFactor_size _).1,
      (zeroFactor_size _).2,ih.1,ih.2,Nat.mul_succ]
    omega

/-- An actual Cayley cell sees no more than one outgoing and one incoming bit word
per generator. The private padding list costs at most that many full cable widths. -/
theorem cayley_ends {G J : Type} [Group G] [Fintype G] [Fintype J] (step : J → G) (g : G) :
    Fintype.card {q : G × J // q.1 = g ∨ q.1 * step q.2 = g} ≤ 2 * Fintype.card J := by
  simp only [Fintype.card_subtype,card_eq_sum_ones,sum_filter]
  apply le_trans (b := ∑ q : G × J, ((if q.1 = g then 1 else 0)+(if q.1*step q.2 = g then 1 else 0)))
  · apply sum_le_sum
    intro q _
    by_cases h : q.1 = g <;> by_cases h' : q.1*step q.2 = g <;> simp [h,h']
  rw [sum_add_distrib,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  have ht (j : J) : (∑ x : G, if x*step j = g then 1 else 0) = 1 := by
    calc
      _ = ∑ x : G, if x = g then 1 else 0 :=
        Equiv.sum_comp (Equiv.mulRight (step j)) (fun x => if x = g then 1 else 0)
      _ = _ := by simp
  simp [ht, two_mul]

end Packing.GridPadding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomGridBank
section
/-! # The private one-copy wiring of the padded bottom box

The private fine-circuit lanes retain their original order inside a fixed
capacity. The canonical public incidence words occupy the next interval.
Stored two-bit tables tie every fine supplied bit to its actual grouped
exterior lane or to its private lane of a public cable. Private zero tables
fix the unused part of the fine storage and all unused public cable lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- The actual one-copy public host with its grouped exterior intervals. -/
noncomputable abbrev grouped : Network D A width := ((N.cellNetwork cell position).uniformGrid src dst H).packExternal width owner

/-- The actual fine supplied bit and its within-word index. -/
abbrev FineInput := Σ u : Supplied N cell v, Fin (suppliedWidth N cell v u)

/-- Read each fine supplied bit at its true channel lane or external slot. -/
noncomputable def publicLane :
    FineInput N cell v → InputLane (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v
  | ⟨.inl e,k⟩ =>
    .inl ⟨⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩,
      (pack.address ⟨e.val,k⟩).2⟩
  | ⟨.inr p,_⟩ => .inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩

/-- Translate the compact fine supplied order to the actual public grouped order. -/
noncomputable def publicIndex (k : Fin (suppliedSize N cell v)) :
    Fin (incoming (grouped (H := H) (src := src) (dst := dst) N cell position width owner) v) :=
  sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v
    ((CellSlabs.ordinal (suppliedRow N cell v edgeID portID) (suppliedWidth N cell v)).symm k))

/-- At a named fine input, the relocation reads the actual packed lane. -/
theorem publicIndex_supplied (u : Supplied N cell v) (k : Fin (suppliedWidth N cell v u)) :
    publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
      (suppliedOrdinal N cell v edgeID portID u k) =
    sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner) channelID groupID v (publicLane N cell position pack width owner lane aligned v ⟨u,k⟩) := by
  simp only [publicIndex,suppliedOrdinal,Equiv.symm_apply_apply]

/-- Private fine-to-public copies are described only once, independently of the
number of copies in this bottom bundle. -/
noncomputable def fineTies (capFine : ℕ) : List Factor :=
  List.ofFn fun k : Fin (suppliedSize N cell v) =>
    compareUse (guessedSize N cell v+k.val)
      (capFine+(publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).val)

/-- The private address list realizes exactly the pullback from the public grouped
words to the compact fine input, at the current physical copy's offset. -/
theorem fineTies_pass (capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) =
        bank (off+(capFine+(publicIndex N cell position pack width owner lane aligned
          edgeID portID channelID groupID v k).val)) := by
  simp only [fineTies,List.all_eq_true,List.forall_mem_ofFn_iff,
    compareUse_observe]
  constructor
  · intro h k
    by_contra! hn
    simpa [hn] using h k
  · intro h k
    simp [h k]

/-- Private one-bit truth factors for the unused fine-storage suffix. -/
def fineZeros (used capFine : ℕ) : List Factor :=
  (List.range (capFine-used)).map (fun k => GridPadding.zeroFactor (used+k))

/-- A padded fine-storage suffix has exactly one allowed bit at every address. -/
theorem fineZeros_pass (used capFine off copy : ℕ) (bank : ℕ → Bool) :
    ((fineZeros used capFine).all (fun f => (f.observe bank off copy).isSome)) = true ↔
      ∀ k < capFine-used, bank (off+(used+k)) = false := by
  simp only [fineZeros,List.all_eq_true,List.forall_mem_map,List.mem_range,
    GridPadding.observe_zero]
  constructor
  · intro h k hk
    cases he : bank (off+(used+k)) <;> simp_all
  · intro h k hk
    simp [h k hk]

/-- Local cable padding reads the same full grid word as the public repeat ties. -/
noncomputable def channelAddress (capFine : ℕ)
    (z : GridPadding.LocalLane (N := N.cellNetwork cell position) (H := H) (src := src) (dst := dst) v) : ℕ :=
  capFine + (sourceOrder (grouped (H := H) (src := src) (dst := dst) N cell position width owner)
    channelID groupID v (.inl ⟨z.1,z.2⟩)).val

/-- The actual additional private rows: fine-to-public ties, storage zeroes and
unused channel bits. None of these checks receives a weighted source index. -/
noncomputable def wiring (capFine : ℕ) : List Factor :=
  fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine ++
    fineZeros (GridBoxes.stride N cell v) capFine ++
    GridPadding.factors pack v (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)

/-- Staging addresses assigned to weighted sources are independent of all private
copy and zero rows added to realize the physical padded grid. -/
theorem wiring_tags (capFine : ℕ) :
    (wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).filterMap
      factorTag = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro f hf
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩) <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBankWitness
section
/-! # Free original wire choices and forced auxiliary bits at the bottom

Each copy's free private assignment consists precisely of its original
within-cell wires. Once the public incidence words and compact use guesses
are supplied, every other bit of the work slab is determined. The explicit
bijection permits summing the private guesses in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open scoped Classical

/-- Public and private lengths of one bottom copy. -/
structure Slab where
  /-- Actual private fine wire bits. -/
  guessed : ℕ
  /-- Actual fine external bits (crossing edges and live argument bits). -/
  supplied : ℕ
  /-- Public capacity for both of these regions. -/
  capFine : ℕ
  /-- Full public cable and grouped-port incidence bits per copy. -/
  incoming : ℕ
  /-- Number of private weighted sources. -/
  used : ℕ
  /-- Fixed number of report staging lanes per copy. -/
  capReport : ℕ
  /-- The actual private topology fits the common fine-bit reservation. -/
  fineFits : guessed+supplied ≤ capFine
  /-- The immutable sidecar fits the common report reservation. -/
  reportFits : used ≤ capReport

/-- One-copy storage used before the report staging interval. -/
def Slab.orig (s : Slab) := s.capFine+s.incoming

/-- The physical stride for every copy of the original site's immutable private box. -/
def Slab.stride (s : Slab) := bottomStride s.orig s.capReport

/-- Old fine guesses, old supplied values, zero padding, public incidence, and
reported unary uses in the actual order of the padded private work slab. -/
def Slab.complete (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (use : Fin s.used → Bool) (k : Fin s.stride) : Bool :=
  if h : k.val < s.guessed then guess ⟨k,h⟩
  else if h : k.val < s.guessed+s.supplied then supplied ⟨k.val-s.guessed,by omega⟩
  else if h : k.val < s.capFine then false
  else if h : k.val < s.capFine+s.incoming then input ⟨k.val-s.capFine,by omega⟩
  else if h : k.val < s.capFine+s.incoming+s.used then use ⟨k.val-(s.capFine+s.incoming),by omega⟩
  else false

/-- Read an independent fine wire choice directly from its physical copy. -/
def Slab.extractGuess (s : Slab) (bank : Fin s.stride → Bool) (j : Fin s.guessed) : Bool :=
  bank ⟨j.val,by have := s.fineFits; have := j.isLt; simp only [stride,orig,bottomStride]; omega⟩

/-- The forced region begins exactly after the original fine wire guesses. -/
def Slab.Forced (s : Slab) (supplied : Fin s.supplied → Bool) (input : Fin s.incoming → Bool)
    (use : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  ∀ k : Fin s.stride, s.guessed ≤ k.val →
    bank k = s.complete (fun _ => false) supplied input use k

/-- The added forced lanes cannot change any of the free original fine bits. -/
@[simp] theorem Slab.extract_complete (s : Slab) (g : Fin s.guessed → Bool) (u i r) :
    s.extractGuess (s.complete g u i r) = g := by
  funext k
  simp only [extractGuess,complete,k.isLt,dite_true]

/-- The genuine auxiliary assignments form one copy of the original fine guess space. -/
def Slab.guessEquiv (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) : (Fin s.guessed → Bool) ≃ {b : Fin s.stride → Bool // s.Forced u i r b} where
  toFun g := ⟨s.complete g u i r,fun k hk => by simp [complete,Nat.not_lt.mpr hk]⟩
  invFun b := s.extractGuess b.val
  left_inv g := s.extract_complete g u i r
  right_inv b := by
    apply Subtype.ext
    funext k
    by_cases h : k.val < s.guessed
    · simp only [complete,h,dite_true,extractGuess]
    · rw [b.property k (Nat.le_of_not_lt h)]
      simp [complete,h]

/-- The inputs appearing in the physical equalities, separately from all padding. -/
def Slab.Lanes (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  (∀ (k : Fin s.stride) (j : Fin s.supplied), k.val = s.guessed+j.val → bank k = u j) ∧
  (∀ k : Fin s.stride, s.guessed+s.supplied ≤ k.val → k.val < s.capFine → bank k = false) ∧
  (∀ (k : Fin s.stride) (j : Fin s.incoming), k.val = s.capFine+j.val → bank k = i j) ∧
  (∀ (k : Fin s.stride) (j : Fin s.used), k.val = s.orig+j.val → bank k = r j) ∧
  ∀ k : Fin s.stride, s.orig+s.used ≤ k.val → bank k = false

/-- Satisfaction of the actual five address ranges is equivalent to having the
unique extension of one's own free fine-wire guess. -/
theorem Slab.forced_iff_lanes (s : Slab) (u i r) (bank : Fin s.stride → Bool) :
    s.Forced u i r bank ↔ s.Lanes u i r bank := by
  have hfit := s.fineFits
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro k j hk
      have hj := j.isLt
      have hn : ¬ k.val < s.guessed := by omega
      have hy : k.val < s.guessed+s.supplied := by omega
      simp only [h k (by omega),complete,hn,dite_false,hy,dite_true]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hl hr
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),Nat.not_lt.mpr hl,hr]
    · intro k j hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        dite_false,dite_eq_left (by omega : k.val < s.capFine+s.incoming)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k j hk
      dsimp only [orig] at hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),dite_false,
        dite_eq_left (by omega : k.val < s.capFine+s.incoming+s.used)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hk
      dsimp only [orig] at hk
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),Nat.not_lt.mpr hk]
  · rintro ⟨hu,hz,hi,hr,ht⟩ k hk
    unfold complete
    split
    · omega
    split
    · exact hu _ _ (by dsimp only; omega)
    split
    · exact hz _ (by omega) (by assumption)
    split
    · exact hi _ _ (by dsimp only; omega)
    split
    · exact hr _ _ (by dsimp only [orig]; omega)
    · exact ht _ (by dsimp only [orig]; omega)

/-- One free fine guess per copy is equivalent to the physical work slab conditioned
on the exact supplied and reported values. -/
noncomputable def Slab.bundleGuessEquiv (s : Slab) (b : ℕ)
    (u : Fin b → Fin s.supplied → Bool) (i : Fin b → Fin s.incoming → Bool) (r : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Lanes (u c) (i c) (r c)
        (fun j => bank (finProdFinEquiv (c,j)))} where
  toFun g := ⟨fun k => s.complete (g (finProdFinEquiv.symm k).1) (u (finProdFinEquiv.symm k).1)
    (i (finProdFinEquiv.symm k).1) (r (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2,by
    intro c
    simp only [Equiv.symm_apply_apply]
    exact (s.forced_iff_lanes ..).mp ((s.guessEquiv (u c) (i c) (r c)) (g c)).property⟩
  invFun bank c := s.extractGuess (fun j => bank.val (finProdFinEquiv (c,j)))
  left_inv g := by
    funext c
    simp only [Equiv.symm_apply_apply,extract_complete]
  right_inv bank := by
    apply Subtype.ext
    funext k
    obtain ⟨⟨c,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply]
    let row : {z // s.Forced (u c) (i c) (r c) z} :=
      ⟨fun t => bank.val (finProdFinEquiv (c,t)), (s.forced_iff_lanes ..).mpr (bank.property c)⟩
    exact congrFun (congrArg Subtype.val ((s.guessEquiv (u c) (i c) (r c)).apply_symm_apply row)) j

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBankLanes
section
/-! # Physical reading criteria for the forced part of a padded private slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- The actual equalities on a copy's five address intervals. All the bit
addresses are relative to the start of that copy. -/
def Slab.Checks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool)
    (x : Fin s.incoming → Bool) (use : Fin s.used → Bool) : Prop :=
  (∀ k : Fin s.supplied, read (s.guessed+k.val) = u k) ∧
  (∀ k < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+k) = false) ∧
  (∀ k : Fin s.incoming, read (s.capFine+k.val) = x k) ∧
  (∀ k : Fin s.used, read (s.orig+k.val) = use k) ∧
  ∀ k < s.capReport-s.used, read (s.orig+s.used+k) = false

/-- Physical prefix, input and padding checks are equivalent to the typed lane
condition of the complete work-bank bijection, including empty ranges. -/
theorem Slab.checks_iff (s : Slab) (read : ℕ → Bool) (u x use) :
    s.Checks read u x use ↔ s.Lanes u x use (fun k => read k.val) := by
  have hf := s.fineFits
  have hr := s.reportFits
  have he : s.stride = s.orig+s.capReport := rfl
  have ho : s.orig = s.capFine+s.incoming := rfl
  constructor
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨fun k j hk => (congrArg read hk).trans (hu j),?_,fun k j hk => (congrArg read hk).trans (hx j),fun k j hk => (congrArg read hk).trans (hm j),?_⟩
    · intro k h1 h2
      have hz' := hz (k.val-(s.guessed+s.supplied)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hz'
    · intro k h1
      have hk := k.isLt
      have hp' := hp (k.val-(s.orig+s.used)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hp'
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      exact hu ⟨s.guessed+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hz ⟨s.guessed+s.supplied+k,by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · intro j
      exact hx ⟨s.capFine+j.val,by have := j.isLt; omega⟩ j rfl
    · intro j
      exact hm ⟨s.orig+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hp ⟨s.orig+s.used+k,by omega⟩ (by dsimp only; omega)

/-- The genuine initial wire guesses biject with work assignments passing all
physical address constraints. Each represented copy still has independent wires. -/
noncomputable def Slab.checkedGuessEquiv (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Checks
        (fun j => if h : j < s.stride then bank (finProdFinEquiv (c,⟨j,h⟩)) else false) (u c) (x c) (use c)} :=
  (s.bundleGuessEquiv b u x use).trans (Equiv.subtypeEquivRight (fun bank => by
    apply forall_congr'
    intro c
    rw [s.checks_iff]
    simp only [Fin.is_lt,dite_true,Fin.eta]))

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridFineCapacity
section
/-! # Public per-copy capacity for the initial site's private bank

Each guessed internal or supplied crossing wire has at least one real endpoint at
the cell. A supplied external bit has its own attached vertex. Their combined compact
length is at most three times the number of retained trivalent vertices. Public block
capacities and the fixed route congestion bound therefore suffice for every copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))
variable {C : Type} (cell : N.Site → C) (c : C)

private abbrev Endpoint := P ⊕ N.Edge × Bool

private def endpoint : Endpoint N → N.Site :=
  Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1)

private noncomputable def endpointAt :
    N.InsideEdge cell c ⊕ Supplied N cell c → {e : Endpoint N // cell (endpoint N e) = c}
  | .inl e => ⟨.inr (e.val,false),e.property.1⟩
  | .inr (.inl e) =>
    if hs : cell (N.src e.val.val) = c then ⟨.inr (e.val.val,false),hs⟩
    else ⟨.inr (e.val.val,true),e.property.resolve_left hs⟩
  | .inr (.inr p) => ⟨.inl p.val,p.property⟩

omit [Fintype P] in
private theorem endpointAt_inj : Function.Injective (endpointAt N cell c) := by
  let key : Endpoint N → P ⊕ N.Edge := Sum.elim Sum.inl (fun e => Sum.inr e.1)
  have hk (z : N.InsideEdge cell c ⊕ Supplied N cell c) :
      key (endpointAt N cell c z).val = (match z with
        | .inl e => .inr e.val
        | .inr (.inl e) => .inr e.val.val
        | .inr (.inr p) => .inl p.val) := by
    rcases z with z | (z | z)
    · rfl
    · by_cases hs : cell (N.src z.val.val) = c <;> simp [endpointAt,hs,key]
    · rfl
  rintro (a | (a | a)) (b | (b | b)) h <;> have he := congrArg (key ∘ Subtype.val) h <;>
    simp only [Function.comp_apply,hk,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at he ⊢
  · exact Subtype.ext he
  · exact False.elim (b.val.property (he ▸ a.property.1.trans a.property.2.symm))
  · exact False.elim (a.val.property (he.symm ▸ b.property.1.trans b.property.2.symm))
  · exact Subtype.ext (Subtype.ext he)
  · exact Subtype.ext he

/-- The fine cell bank stores each guessed and supplied bit at most once per actual
incident endpoint. Thus every trivalent routed cell fits into three words per fine site. -/
theorem stride_le_sites (tri : N.Trivalent) :
    GridBoxes.stride N cell c ≤ 3 * Fintype.card {v : N.Site // cell v = c} := by
  let S := univ.filter fun v => cell v = c
  have hu (p : Supplied N cell c) : suppliedWidth N cell c p = 1 := by
    rcases p with e | p
    · exact tri.1 _
    · rfl
  have hsize : GridBoxes.stride N cell c = Fintype.card (N.InsideEdge cell c ⊕ Supplied N cell c) := by
    simp only [GridBoxes.stride,guessedSize,suppliedSize,tri.1,hu,sum_const,card_univ,nsmul_eq_mul,
      mul_one,Fintype.card_sum,Nat.cast_id]
  rw [hsize]
  apply (Fintype.card_le_of_injective _ (endpointAt_inj N cell c)).trans
  have hf := sum_card_fiberwise_eq_card_filter (univ : Finset (Endpoint N)) S (endpoint N)
  simp only [S,mem_filter,mem_univ,true_and] at hf
  rw [Fintype.card_subtype,← hf]
  have hdeg (v : N.Site) : (univ.filter fun e => endpoint N e = v).card ≤ 3 := tri.2 v
  calc
    _ ≤ ∑ _v ∈ S, 3 := sum_le_sum fun v _ => hdeg v
    _ = _ := by simp [S,Fintype.card_subtype,Nat.mul_comm]

variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ i, step i = (step j)⁻¹}
    {n : ℕ} (input : P ≃ Fin n) (inject : Function.Injective N.attach)
    (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) {s h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h)

/-- Uniform public upper bound on the number of actual retained vertices, also an
upper bound on the number of named unary positions in this one-copy cell. -/
def siteCapacity (V slots s h : ℕ) := blockWidth slots V + blockWidth s V +
  (8*(endpointBudget slots s V)*(h+1) + Nat.clog 2 V)

omit [Fintype P] in
/-- Ordered initial placement and all private route choices meet the same integral cap. -/
theorem routed_capacity (hv : Fintype.card N.Site ≤ s) (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // GridPlacement.cell position r v = g} ≤
      siteCapacity (Fintype.card G) slots s h := by
  rw [routed_site_count]
  apply Nat.add_le_add (occupancy_slots N input inject order slots fit hv g) (r.visits g)

/-- The complete live per-copy bank fits in this public capacity before private staging
or reported-use suffixes are attached. -/
theorem routed_stride (tri : N.Trivalent) (hv : Fintype.card N.Site ≤ s) (g : G) :
    GridBoxes.stride (N.subdivide (wireRoutes position r)) (GridPlacement.cell position r) g ≤
      3*siteCapacity (Fintype.card G) slots s h :=
  (stride_le_sites _ _ g (N.trivalent_subdivide tri _)).trans (Nat.mul_le_mul_left 3
    (routed_capacity N input inject order slots fit position r hv g))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalGridHosts
section
/-! # Bottom attachment hosts in the actual prewired processor grid

The public input is the processor-major prefix of the full slot envelope.
Its quotient by the grid block width selects the actual deck tile, and
its remainder selects the lane. Bottom copies share that tile but retain
separate lane slices. Different outer groups have separate copies of the tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch.Prewire

/-- Total lookup of an ordinal in the actual tile order. Out-of-range addresses
select the first tile, including for a block with no occupied input slots. -/
def baseHost {S : Type} [Fintype S] [Nonempty S] (order : Fin (Fintype.card S) ≃ S)
    (i : ℕ) : S :=
  if h : i < Fintype.card S then order ⟨i,h⟩ else order ⟨0,Fintype.card_pos⟩

/-- An actual tile number is read directly from the given physical ordering. -/
theorem baseHost_val {S : Type} [Fintype S] [Nonempty S]
    (order : Fin (Fintype.card S) ≃ S) (i : Fin (Fintype.card S)) :
    baseHost order i.val = order i := by simp [baseHost]

variable {R r t pins link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge)

/-- The live processor rows fit inside the full paper slot envelope. -/
theorem publicRoom : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- The processor ordinals fit into the actual rounded number of tile words. -/
theorem gridRoom {V : ℕ} (hV : 0 < V) :
    r * publicWidth G ≤ V * blockWidth (r*n) V :=
  (publicRoom G).trans ((ceilDiv_le_iff_le_mul hV).mp le_rfl)

/-- The exact live-slot embedding of one processor array into the actual grid
words, including all the unused lanes at the end of the full slot envelope. -/
def wiredLane (V : ℕ) (hV : 0 < V) :
    (Fin r × Fin (publicWidth G)) ↪ (Σ _ : Fin V, Fin (blockWidth (r*n) V)) :=
  ((finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (publicRoom G))).trans
    (leafSlot hV (r*n))).trans (Equiv.sigmaEquivProd _ _).symm.toEmbedding

/-- The selected tile and lane are the Euclidean quotient and remainder of
the processor's ordinal, using the full envelope width. -/
theorem wiredLane_coordinates {V : ℕ} (hV : 0 < V) (p : Fin r × Fin (publicWidth G)) :
    let a := wiredLane G V hV p
    a.1.val = (finProdFinEquiv p).val / blockWidth (r*n) V ∧
      a.2.val = (finProdFinEquiv p).val % blockWidth (r*n) V := ⟨rfl,rfl⟩

variable {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The installed input port of the actual wired deck grid is at the tile
containing its live ordinal. -/
theorem wired_attach (p : Fin r × Fin (publicWidth G)) :
    (wiredGrid G q depth order position).attach p =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  (baseHost_val order (wiredLane G _ Fintype.card_pos p).1).symm

/-- The actual owner used when packing the input into one word per deck tile. -/
theorem wired_aligned (p : Fin r × Fin (publicWidth G)) :
    order (wiredLane G _ Fintype.card_pos p).1 = (wiredGrid G q depth order position).attach p := rfl

/-- Every bottom copy uses the same original tile for a processor ordinal. -/
theorem repeat_attach (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) =
      baseHost order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2)))) :=
  wired_attach G q depth order position p

/-- Packing repeated inputs puts each real bit in the corresponding copy slice of its
original tile, exactly as in the forward external packing operation. -/
theorem repeat_lane (copies : ℕ) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let g := blockWidth (r*n) V
    let a := Network.repeatLane (fun _ : Fin V => g) (wiredLane G V Fintype.card_pos) copies (i,p)
    order a.1 = ((wiredGrid G q depth order position).repeatGrid copies).attach (i,p) ∧
      a.2.val = i.val*g + (finProdFinEquiv p).val%g := by
  refine ⟨rfl,?_⟩
  let V := Fintype.card (Fin q → Deck (depth+2))
  change (finProdFinEquiv p).val % blockWidth (r*n) V + blockWidth (r*n) V * i.val =
    i.val * blockWidth (r*n) V + (finProdFinEquiv p).val % blockWidth (r*n) V
  ac_rfl

/-- Split a team into its outer pack and bottom copy in physical row-major order. -/
def teamBlocks (groups copies : ℕ) (h : groups*copies = R+1) :
    Fin (R+1) ≃ Fin groups × Fin copies :=
  (finCongr h.symm).trans finProdFinEquiv.symm

/-- The two public team coordinates are exactly the quotient and remainder. -/
theorem teamBlocks_coordinates (groups copies : ℕ) (h : groups*copies = R+1) (u : Fin (R+1)) :
    ((teamBlocks groups copies h u).1.val, (teamBlocks groups copies h u).2.val) =
      (u.val / copies,u.val % copies) := rfl

/-- In the initial parallel array the team-major index selects one outer grid.
Within that grid the bottom copy has the processor's physical block host. -/
theorem parallel_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (u : Fin (R+1)) (p : Fin r × Fin (publicWidth G)) :
    let M := (wiredGrid G q depth order position).repeatGrid copies
    let z := teamBlocks groups copies h u
    (Network.parallel (fun _ : Fin groups => M)).attach (z.1,(z.2,p)) =
      ⟨z.1,baseHost (S := Fin q → Deck (depth+2)) order ((finProdFinEquiv p).val / blockWidth (r*n) (Fintype.card (Fin q → Deck (depth+2))))⟩ :=
  congrArg (Sigma.mk (teamBlocks groups copies h u).1) (repeat_attach G q depth order position copies _ p)

private def groupAddress (groups V W : ℕ) :
    Fin groups × (Σ _ : Fin V, Fin W) ≃ (Σ _ : Fin groups × Fin V, Fin W) where
  toFun a := ⟨(a.1,a.2.1),a.2.2⟩
  invFun a := (a.1.1,⟨a.1.2,a.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real team, processor and bit input embedded in the public words of
the entire flat array of grouped bottom packs. -/
def groupedLane (V : ℕ) (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1) :
    PublicPort R r (G.program.length+t) link ↪
      (Σ _ : Fin groups × Fin V, Fin (copies * blockWidth (r*n) V)) :=
  let row := Fin r × Fin (publicWidth G)
  let lanes := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies
  ((((teamBlocks groups copies h).prodCongr (Equiv.refl row)).trans
    (Equiv.prodAssoc (Fin groups) (Fin copies) row)).toEmbedding.trans
    ((Function.Embedding.refl _).prodMap lanes)).trans (groupAddress groups V _).toEmbedding

/-- The physical grouped address records the outer team group, the true tile
ordinal and the bottom copy's slice followed by the original lane. -/
theorem groupedLane_coordinates {V : ℕ} (hV : 0 < V) (groups copies : ℕ)
    (h : groups*copies = R+1) (p : PublicPort R r (G.program.length+t) link) :
    let a := groupedLane G V hV groups copies h p
    let g := blockWidth (r*n) V
    a.1.1.val = p.1.val / copies ∧ a.1.2.val = (teamOrdinal p).val / g ∧
      a.2.val = p.1.val % copies * g + (teamOrdinal p).val % g := by
  refine ⟨rfl,rfl,?_⟩
  change (teamOrdinal p).val % blockWidth (r*n) V + blockWidth (r*n) V * (p.1.val % copies) =
    p.1.val % copies * blockWidth (r*n) V + (teamOrdinal p).val % blockWidth (r*n) V
  ac_rfl

/-- The actual parallel grouped networks attach the address of each real
public lane to its outer pack and its original deck tile. -/
theorem grouped_attach (groups copies : ℕ) (h : groups*copies = R+1)
    (p : PublicPort R r (G.program.length+t) link) :
    let V := Fintype.card (Fin q → Deck (depth+2))
    let N := (wiredGrid G q depth order position).groupedRepeat (fun _ : Fin V => blockWidth (r*n) V) order copies
    let a := groupedLane G V Fintype.card_pos groups copies h p
    (Network.parallel (fun _ : Fin groups => N)).attach a.1 =
      ⟨(teamBlocks groups copies h p.1).1,baseHost (S := Fin q → Deck (depth+2)) order
        ((teamOrdinal p).val / blockWidth (r*n) V)⟩ :=
  parallel_attach G q depth order position groups copies h p.1 p.2

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalGridInput
section
/-! # The real input read by each packed bottom copy

A global assignment is extended once to the physical array of grouped tile words.
Selecting an outer pack and a bottom slice recovers the original team's fine input,
including its literal, shared exterior and pin fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction ParseBatch.Prewire

variable {R r t pins link inner n V : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (groups copies : ℕ) (h : groups*copies = R+1)

/-- Encoding an outer group and a bottom copy recovers the very same grouped
word and lane used by the copy's native external reader. -/
theorem groupedLane_copy (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
    groupedLane G V hV groups copies h ((teamBlocks groups copies h).symm (u,i),p) =
      ⟨(u,a.1),a.2⟩ := by
  let e := teamBlocks groups copies h
  let f (t : Fin groups × Fin copies) :=
    let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (t.2,p)
    (⟨(t.1,a.1),a.2⟩ : (Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)))
  exact congrArg f (e.apply_symm_apply (u,i))

/-- Reading any bottom pack after extending the whole physical input recovers
the individual bits assigned to the teams in that pack. -/
theorem grouped_read (x : Ports (fun _ : PublicPort R r (G.program.length+t) link => 1))
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h) x
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = x ((teamBlocks groups copies h).symm (u,i),p) 0 := by
  let a := Network.repeatLane (fun _ : Fin V => blockWidth (r*n) V) (wiredLane G V hV) copies (i,p)
  let z := FineView.extend (groupedLane G V hV groups copies h) x
  let bit (y : Σ _ : Fin groups × Fin V, Fin (copies*blockWidth (r*n) V)) := z y.1 y.2
  change bit ⟨(u,a.1),a.2⟩ = _
  rw [← groupedLane_copy G hV groups copies h u i p]
  exact FineView.extend_lane _ x _

/-- The copy selected by an outer pack and bottom-slice number sees precisely
the true prewired processor bit on the given shared exterior assignment and pin. -/
theorem grouped_publicBits (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (u : Fin groups) (i : Fin copies) (p : Fin r × Fin (publicWidth G)) :
    let g := blockWidth (r*n) V
    let z := FineView.extend (groupedLane G V hV groups copies h)
      (fun p _ => publicBits G p.1 pin ext p.2)
    Network.readExternal (fun _ : Fin V => copies*g)
      (Network.repeatLane (fun _ : Fin V => g) (wiredLane G V hV) copies)
      (fun a => z (u,a)) (i,p) 0 = publicBits G ((teamBlocks groups copies h).symm (u,i)) pin ext p :=
  grouped_read G hV groups copies h _ u i p

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalGridBlockHosts
section
/-! # Sewing the exterior fields at the retained hosts of the real bottom grids

The original host is determined by the team group and the block ordinal in
the public deck order. A shortening history's retained-site map gives the
final attachment of every port, even when several teams share a bottom box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Packing Packing.DeckGrid TeamContraction ParseBatch CellEntries
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (h : groups*copies = R+1)

/-- Number of original tiles in a bottom deck grid. -/
noncomputable abbrev tileCount (q depth : ℕ) := Fintype.card (Fin q → Deck (depth+2))

/-- Original integral processor block width for a bottom grid. -/
noncomputable abbrev inputBlockWidth (r n q depth : ℕ) := blockWidth (r*n) (tileCount q depth)

/-- The actual parallel array of repeated bottom wired grids with one
copy-sliced word per physical tile. -/
noncomputable abbrev groupedBottom :=
  Network.parallel fun _ : Fin groups =>
    (wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (tileCount q depth) => inputBlockWidth r n q depth) order copies

variable (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies * inputBlockWidth r n q depth))
    (retain : Retains (groupedBottom G q depth order position groups copies) L)

/-- The exterior blocks of a compressed grouped pack are hosted at the images
of their actual bottom grid tiles under the history's retained-site map. -/
noncomputable def blockHosts
    (retain : Retains (groupedBottom G q depth order position groups copies) L) :
    BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
      (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth) := by
  refine ⟨fun z => retain.site ⟨(teamBlocks groups copies h z.1).1,
    baseHost (S := Fin q → Deck (depth+2)) order z.2⟩,?_⟩
  intro p
  change L.attach (groupedLane G (tileCount q depth) Fintype.card_pos groups copies h p).1 = _
  rw [retain.attach]
  have hp : rawBlock (w := G.program.length+t) (link := link) (inputBlockWidth r n q depth) p =
      (p.1,(teamOrdinal p).val / inputBlockWidth r n q depth) := by
    rw [teamOrdinal_val]
    rfl
  rw [hp]
  exact congrArg retain.site (grouped_attach G q depth order position groups copies h p)

/-- Sewing the real exterior intervals of the retained network contracts
each global exterior assignment once in the grouped polynomial tensor. -/
theorem compressed_tensor {Team Param Gadget K : Type*} [Fintype Team] [Fintype Param]
    [CommSemiring K] {b : ℕ} (t0 : Tracked Team Param Gadget b L) (values : Gadget → K)
    (pin : Fin pins → Bool) :
    let lane := groupedLane G (tileCount q depth) Fintype.card_pos groups copies h
    let hosts := blockHosts G q depth order position groups copies h L retain
    ((hosts.bundle.tracked (FineView.tracked L lane t0)).valued values).tensor
      (fun p _ => freeBits G pin p) =
      ∑ ext : Exterior R r link → Bool, (t0.valued values).tensor
        (FineView.extend lane (fun p _ => Prewire.publicBits G p.1 pin ext p.2)) := by
  dsimp only
  exact physical_tracked G (blockHosts G q depth order position groups copies h L retain)
    (FineView.tracked L _ t0) values pin

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFactory
section
/-! # Exterior sewing for a physical packing factory

The public factory fixes the exact history index and final layout. Two
properties of its geometry enter this construction: the actual site map
retaining each input attachment, and the sum of its tagged terms over those
same attained histories. Cable order within an epoch can therefore be
chosen by the factory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {K E : Type} [Field K] [Field E] (F : Factory D K)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ} (deep : F.floor+1+F.drop*T ≤ start) (count : F.fan^T*copies = R+1)
    (bottom : F.State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The retained input vertices in each actual flattened output of the public factory. -/
abbrev FactoryHosts :=
  ∀ q : (F.histories deep bottom T).Index,
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout

variable (hosts : FactoryHosts F axes gridDepth deep bottom)
    {Team Owners Param Gadget Hidden : Type}
    [Fintype Team] [Fintype Owners] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (tags : ∀ (q : (F.histories deep bottom T).Index) (_ : Fin (F.fan^T) → Hidden),
      Tracked Owners Param Gadget exp ((F.histories deep bottom T).term q).pack.layout)

/-- The actual grouped network and its private tables for one public history
and one array of private bottom choices. All exterior wires connect the
stored hosts of the original ordered processor fields. -/
noncomputable def factorySewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :=
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
  let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane (tags q z).flat)

/-- The physical processor words of this particular grouped exterior assignment. -/
noncomputable def factoryInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth)
    Fintype.card_pos (F.fan^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- Each bottom copy reads the original team and processor at the actual
grid lane under either physical factory. -/
theorem factoryInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin (F.fan^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let V := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin V => g) (GridHosts.wiredLane G V Fintype.card_pos) copies (c,v)
    factoryInputs F G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks (F.fan^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos (F.fan^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- A factory's own tagged history expansion remains exact after connecting
the physical shared exterior bits and supplying the delivered literals and
pin. Both sides use the original layout and the same public histograms. -/
theorem sum_factory_sewn (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)
    (values : Gadget → E)
    (expansion : ∀ x : Ports (fun _ : Fin (F.fan^T) × Fin (GridHosts.tileCount axes gridDepth) =>
        copies*GridHosts.inputBlockWidth r n axes gridDepth),
      (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
        ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
          ((tags q z).flat.valued values).tensor x)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin (F.fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => factoryInputs F G axes gridDepth count pin ext (i,p))) =
    ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
      ((factorySewnTerm F G axes gridDepth order position deep count bottom installed hosts tags hg q z).valued values).tensor bank := by
  let H := F.histories deep bottom T
  let input := factoryInputs F G axes gridDepth count pin
  let term := fun (q : H.Index) (z : Fin (F.fan^T) → Hidden) (ext : Exterior R r link → Bool) =>
    ((tags q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, term q z ext :=
      Finset.sum_congr rfl fun ext _ => expansion (input ext)
    _ = ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let L := (flattenPack T (H.term q).pack).layout
      let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
      let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
      let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L lane (tags q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewGroupedBudget
section
/-! # Per-cell sewing costs on the actual group of repeated bottom grids -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Shortening Packing Packing.DeckGrid TeamContraction
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies*inputBlockWidth r n q depth))
    (ret : Retains (groupedBottom G q depth order position groups copies) L)

/-- The repeated teams in one bottom bundle use the original grouped
port of that bundle and tile at the true compressed vertex. -/
theorem groupOwner_eq (a : FreeBlock R (tileCount q depth)) :
    (blockHosts G q depth order position groups copies count L ret).groupOwner a =
      L.attach ((teamBlocks groups copies count a.1).1,a.2) := by
  rw [ret.attach]
  change ret.site ⟨_,baseHost (S := Fin q → Deck (depth+2)) order a.2.val⟩ = ret.site ⟨_,order a.2⟩
  rw [baseHost_val]

variable (h : BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
    (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth))
    (owner : ∀ a : FreeBlock R (tileCount q depth),
      h.groupOwner a = L.attach ((teamBlocks groups copies count a.1).1,a.2))

include owner in
private theorem sum_owners (k : ℕ) (test : L.Site → Prop) :
    testedWidth (fun _ : FreeBlock R (tileCount q depth) => k)
      (fun a => test (h.groupOwner a)) =
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => copies*k) (fun a => test (L.attach a)) := by
  let Y := Fin groups × Fin (tileCount q depth)
  let pair := (teamBlocks groups copies count).trans (Equiv.prodComm _ _)
  let eqv : FreeBlock R (tileCount q depth) ≃ Fin copies × Y :=
    (pair.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let f := fun a : Y => if test (L.attach a) then k else 0
  unfold testedWidth
  calc
    _ = ∑ z : Fin copies × Y, f z.2 := by
      apply Fintype.sum_equiv eqv
      intro a
      change (if test (h.groupOwner a) then k else 0) = f (eqv a).2
      rw [owner a]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin copies, ∑ a : Y, f a) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : test (L.attach a) <;> simp [f,hp]

include owner in
/-- On a chosen final cell, charge all exterior cable ends and all literal
and pin groups against the true grouped input ports retained in that cell.
No counted address represents a different original team. -/
theorem grouped_records_of_owner (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test := by
  let g := inputBlockWidth r n q depth
  let room := gridRoom G (V := tileCount q depth) Fintype.card_pos
  have hbound := h.grouped_cell hg small room expanded prior payload test
  refine hbound.trans ?_
  rw [sum_owners G q depth groups copies count L h owner]
  let factor := if expanded then 7 else 5*copies
  have hc : 0 < copies := by
    by_contra! hx
    have : copies = 0 := by omega
    simp [this] at count
  have hf : 1 ≤ factor := by
    cases expanded <;> simp [factor]
    omega
  have hbox : boxCableRecords L expanded prior payload test ≤ factor * boxCableRecords L expanded prior payload test :=
    Nat.le_mul_of_pos_left _ hf
  change boxCableRecords L expanded prior payload test + _ ≤ factor *
    (boxCableRecords L expanded prior payload test +
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => recordCost expanded (copies*g))
        (fun a => test (L.attach a)))
  rw [Nat.mul_add factor (boxCableRecords L expanded prior payload test) _]
  apply Nat.add_le_add hbox
  unfold testedWidth
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (L.attach a)
  · simp only [ite_eq_left ha]
    cases expanded
    · simp [factor,recordCost]
      omega
    · change copies * (5+2*g) ≤ 7*(1+copies*g)
      have hn : copies ≤ copies*g := Nat.le_mul_of_pos_right _ hg
      nlinarith
  · simp [ha]

/-- Specialization to the block hosts retained from the original repeated bottom grids. -/
theorem grouped_records (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    let h := blockHosts G q depth order position groups copies count L ret
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test :=
  grouped_records_of_owner G q depth groups copies count L _ (groupOwner_eq G q depth order position groups copies count L ret)
    hg small expanded prior payload test

/-- Closing the physical exterior links adds at most the total per-team
incidence budget to the intercell width of the actual compressed pack. -/
theorem grouped_intercell_increment_of_hosts {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ := by
  let w := G.program.length+t
  let g := inputBlockWidth r n q depth
  have full : 2*(∑ c : Cables R r w link g, cableWidth c) = (R+1)*(r*R*link) :=
    twice_physical_width (R := R) (r := r) w (2*w+R*link) link g
  have cap := Nat.mul_le_mul_left (R+1) exterior
  have sumBound : (∑ c : Cables R r w link g, cableWidth c) ≤ (R+1)*X₀ := by omega
  exact (h.bundle.intercell_le cell).trans (Nat.add_le_add_left sumBound _)

/-- Width increment for the block hosts retained from the original repeated bottom grids. -/
theorem grouped_intercell_increment {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ :=
  grouped_intercell_increment_of_hosts G q depth groups copies count L _ cell X₀ exterior

/-- The final compact free words use the same original cables and actual
sewn interval edges as the cube input. Every added crossing between cells
is paid for by the physical exterior incidence budget. -/
theorem grouped_intercell {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (inside : intercellWidth L cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ 2*(R+1)*X₀ := by
  let h := blockHosts G q depth order position groups copies count L ret
  exact Bundle.physical_intercell_le (G.program.length+t) (2*(G.program.length+t)+R*link) link
    (inputBlockWidth r n q depth) h.bundle cell X₀ inside exterior

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewResourceScale
section
/-! # Absorbing the post-sew local records in the physical §7.3 budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamScales Packing Filter

/-- Even charging all previous public records once for each copy in the
bottom group fits the required public-record exponent. -/
theorem eventually_public_sewn {α τ C : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ) (hC : 1 ≤ C)
    (growth : τ*Real.logb 2 C ≤ α/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) ≤ width n (1/100) := by
  have goal := eventually_le_rounded_width (show α/10+α+α < 1/100 by linarith)
    (by norm_num) (by norm_num : (0:ℝ) < 1) (5*A)
  filter_upwards [goal,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have he := epoch_growth_le hC hn1 hτ growth
  have hw : (width n α : ℝ) ≤ (n : ℝ)^α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ = (5*A)*(C^(epochs τ n)*(width n α : ℝ)*(width n α : ℝ)) := by ring
    _ ≤ (5*A)*((n : ℝ)^(α/10)*(n : ℝ)^α*(n : ℝ)^α) := by gcongr
    _ = (5*A)*(n : ℝ)^(α/10+α+α) := by rw [Real.rpow_add hn0,Real.rpow_add hn0]
    _ ≤ _ := by simpa only [one_mul] using hn

/-- On the same processor-length regime, the final cost factors for public
and expanded records preserve both rounded thresholds of Proposition 7.2. -/
theorem eventually_sewn_resources {α τ C : ℝ} {K : ℕ} (hα : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (hk : 1 ≤ K) (hteam : τ*Real.logb 2 K ≤ α)
    (hC : 1 ≤ C) (growth : τ*Real.logb 2 C ≤ α/10) (d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ (oldPublic oldExpanded : ℕ),
      (oldPublic : ℝ) ≤ A*C^(epochs τ n)*width n α →
      (oldExpanded : ℝ) ≤ A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
      5*width n α*oldPublic ≤ width n (1/100) ∧ 7*oldExpanded ≤ width n (1/5) := by
  obtain ⟨ω,hω,resource⟩ := eventually_sparse_resources hα hτ ht hk hteam hC growth d
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [resource (7*A) (by positivity),eventually_public_sewn hα hτ.le hC growth A hA] with n hmass hpub
  intro r hr room pub mass hp hm
  constructor
  · exact_mod_cast (calc
      5*(width n α : ℝ)*(pub : ℝ) ≤ 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) := by gcongr
      _ ≤ _ := hpub)
  · exact_mod_cast (calc
      7*(mass : ℝ) ≤ 7*(A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d) := by gcongr
      _ = _ := by ring
      _ ≤ (width n (1/5) : ℝ) := (hmass r hr room).1)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSchedulePrivateBudget
section
/-! # The complete private cell evaluation within the common machine window

The input contains the original table directory and exterior assignment. Its
measured native execution fits the two physical limits and sums to the true
cell weight. The same choice of batch exponent admits the field installations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales CellSparse RoutingISA CompactMachine
open scoped BigOperators
universe u

/-- The complete finite typed cell driver at this batch and processor length,
from original-format and scalar-width bounds on the supplied directory. -/
def PrivateCellBudgetAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
    ∀ c : CellInput, c.external.length ≤ E → c.directory.StaticBounds A M →
    c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
    c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass c.directory ≤ A*(M+1)^2 → Packet.RawFields c.directory c.privateWires U →
    U.size+1 ≤ B*(logWidth r n+1)^j → (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
    (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
    (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) → c.directory.ProfileWidths →
    (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
    TypedBatch.cellClock w c ≤ n^25 ∧
      ∑ o ∈ choices TypedBatch.cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
        o.2.value = c.weight

/-- Choose the batch exponent once for all four machine bounds and the real
signed private cell contraction. Only the fixed input-format constants precede it. -/
theorem exists_machineBudget_with_private {α τ : ℝ} (hα : 0 < α) (ha : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (E d A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ MachineBudget.{u} α τ E d A B j ω ∧
      AdmissibleRange ω (PrivateCellBudgetAt A T B j H R k) := by
  obtain ⟨v,hv,machine⟩ := exists_machineBudget.{u} hα ha hτ ht E d A B j
  obtain ⟨w,hw,privateCell⟩ := TypedBatch.eventually_private_cell A T B j H R k
  have cell : AdmissibleRange w (PrivateCellBudgetAt A T B j H R k) := by
    filter_upwards [privateCell] with n check
    intro r hr room M E' word U hm he hword hlen
    exact check r M E' word U hr room hm he hword hlen
  exact ⟨min v w,lt_min hv hw,machine.shrink (min_le_left ..),cell.shrink (min_le_right ..)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTypedRows
section
/-! # Live typed source rows for the positive private cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube

variable {w n : ℕ}

/-- Actual source at a typed task entry. The physical packet bits and logical cell inputs
are separate, so a private routine can restore the omitted zero exterior lanes. -/
structure TypedRowsAt (gen : Fragment IO) (n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- First word of the seven-word compact owned-task table. -/
  table : ℕ
  /-- Number of occupied rows written for this team. -/
  count : ℕ
  /-- Native source descriptor, destination and call pointer of each owned task. -/
  tasks : ℕ → TypedBatch.Task
  /-- Logical sparse cell statement addressed by each global directory row. -/
  cells : ℕ → CellInput
  /-- Physical argument bits staged for each global directory row. -/
  payload : ℕ → List Bool
  /-- Representable live frame and exact seven-word directory fields. -/
  frame : (pub 0).val+90 < 2^w
  width : (m ((pub 0).val+30)).val=w
  base : (m ((pub 0).val+89)).val=table
  len : (m ((pub 0).val+90)).val=count
  space : table+7*count ≤ 2^w
  /-- Disjoint task and payload regions, with all live words present on the true memory. -/
  allocated : TypedBatch.Allocated w table count tasks
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  control : TypedBatch.ControlLayout pub m tasks count
  directory : let f := Frame.ofMemory pub m
    f.base+3*f.count ≤ 2^w
  /-- The actual compact words and their verified private execution after publication. -/
  packed : PackedRows (Frame.ofMemory pub m) (TypedBatch.written m tasks count) gen n payload
    (fun i => (cells i).stmt.expand [])

variable {gen : Fragment IO} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- Replay the final real entry to identify its exact output, and transfer the packed rows,
owners, frame, and directory extent to that output. -/
theorem TypedRowsAt.returned (rows : TypedRowsAt gen n pub m) (r : Returns TypedBatch.entry pub mac s m) :
    ∃ C : GeneratedCells gen n pub r.val.2.2, C.cell = rows.cells ∧ C.payload = rows.payload ∧
      let f := Frame.ofMemory pub r.val.2.2
      f.base+3*f.count ≤ 2^w := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  have output := (r.property.unique_of_deterministic (by decide) run).2.2
  rw [output]
  refine ⟨⟨rows.cells,rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [rows.control.survives.1]
    exact rows.packed
  · rw [rows.control.survives.1]
    exact rows.directory

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSparseContinuation
section
/-! # The positive native continuation with physical sparse exterior packets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CellSparse CellDispatch

/-- Build the true typed source used by the positive branch from stored seven-word
tasks and the private sparse-exterior routine. Each physical burst contains the
supplied intervals and reports. The semantic cell reads the restored zero-filled
logical coordinates throughout its original signed instruction stream. -/
noncomputable def TypedRowsAt.ofSparseRows {w n table count : ℕ} (pub : Arg → Word w) (m : Memory w)
    (tasks : ℕ → TypedBatch.Task) (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (allocated : TypedBatch.Allocated w table count tasks)
    (stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : TypedBatch.ControlLayout pub m tasks count)
    (directory : let f := Frame.ofMemory pub m
      f.base+3*f.count ≤ 2^w)
    (placed : TypedBatch.PlacedRows pub m tasks count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩))
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (D i).ProfileWidths ∧ SparseExterior.clock w (D i) (privateWires i) (external i) ≤ n^25) :
    TypedRowsAt SparseExterior.driver n pub m where
  table := table
  count := count
  tasks := tasks
  cells i := ⟨D i,privateWires i,(external i).values⟩
  payload i := Packet.input (D i) (privateWires i) (external i).bytes
  frame := frame
  width := width
  base := base
  len := len
  space := space
  allocated := allocated
  stored := stored
  taskRoom := taskRoom
  control := control
  directory := directory
  packed := SparseExterior.packedRows D privateWires external (by
    by_contra! z
    have wz : w=0 := by omega
    have top : 90 < 2^w := by omega
    rw [wz,pow_zero] at top
    omega) placed allocated (fun i hi => (taskRoom i hi).2) control valid

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellWeight
section
/-! # Actual signed-cell and field-scalar weights in the emitted team program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamRAM FieldProcessor FiniteScalarLibrary

variable {w p r k a m g : ℕ} {Q Γ : Type} {F : Type*} [Field F] [Fintype F]

/-- A real private mark was admitted at that exact identifier with the stated old
words, complete private choices and the sign recorded by the RAM. -/
theorem trace_valid {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w} {mac : TeamOpcode.Macros w a}
    {s mem es z mz} (h : NativePrefix (P.fetch pub mac) s mem es z mz) :
    ∀ j e, (some j,e) ∈ trace P pub mac s es → mac j e.old e.choices = some e.sign := by
  induction h with
  | nil => simp [trace]
  | @cons s mem act bs next sg rest z mz action step _ ih =>
    rw [trace,step]
    intro j e he
    rcases List.mem_cons.mp he with he | he
    · obtain ⟨id,rfl⟩ := Prod.mk.inj he
      rw [← TeamOpcode.prepare_action] at step
      cases tag : (TeamOpcode.prepare P pub s).1 with
      | native | sign => rw [tag] at id; contradiction
      | call i addr len pc =>
        rw [tag] at id step
        have e : j=i := Option.some.inj id
        subst j
        simp only [TeamOpcode.Exit.action,Instr.advance] at step
        split at step <;> try contradiction
        obtain ⟨z,hz,heq⟩ := Option.map_eq_some_iff.mp step
        exact hz.trans (congrArg some (congrArg Prod.snd heq))
    · exact ih j e he

/-- On a stage that never fetches the new scalar opcode, the actual combined
processor returns the original signed history interpreted in the finite field. -/
theorem old_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {c s mem es z mz} (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) c s mem es z mz)
    (old : uses 1 c = false) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel c s es = (TeamContraction.pathWeight es : F) := by
  obtain ⟨xs,hx⟩ := spelling run
  have own := hx.linked c (label c) 0 c.slots (selfContains c)
  rw [show label c 0 = 0 by ext; simp [label]] at own
  have prefixRun := DiagonalResidueRAM.at_last run
  have good := trace_valid prefixRun
  have events := trace_events prefixRun
  rw [own] at good events
  rw [weight,trace_value _ _ _ prefixRun,own,← events,TeamContraction.pathWeight,Int.cast_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro ⟨id,e⟩ he
  cases id with
  | none => rfl
  | some j =>
    have hj : j≠1 := by rintro rfl; have := hx.ids 1 e he; rw [old] at this; contradiction
    exact combined_signed lib fuel j hj e (good j e he)

/-- All scalar-stage bursts really fetch slot one and multiply precisely the
reported field return list. The comparison of marked lists includes length-zero
private reads and the deterministic packing and address instructions. -/
theorem scalar_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (old : Returns Q (Option Bool) F m 8) (fuel : ℕ) {s mem es z mz}
    (run : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code s mem es z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts es).map (returned (combine F lib 1) (returns F lib old 1) fuel) = reported.map some)
    (clean : ∀ e ∈ es, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib old) fuel FiniteScalarBatch.code s es = reported.prod := by
  have id : ∀ i, uses i FiniteScalarBatch.code=true → i=1 := by decide
  rw [positive_weight 1 pub _ _ fuel run id clean]
  have flags : (burst (w := w)) = FiniteScalarBatch.isBurst := by
    funext e; rcases e with ⟨act,old,bits,sg⟩; cases act <;> rfl
  rw [flags]
  have factors := congrArg (List.map (fun x : Option F => x.getD 0)) reads
  apply congrArg List.prod
  simp only [FiniteScalarBatch.bursts,List.map_map,Function.comp_def,Option.getD_some] at factors
  exact factors.trans (List.map_id reported)

/-- The concrete validator and scalar stage coexist in the actual literal library.
Every compiled native path has exactly the original signed validator weight
multiplied by the genuine field returns of its own scalar suffix. -/
theorem cells_weight (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) {s mem es t mt fs z mz}
    (validator : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) TypedBatch.runCells s mem es t mt)
    (scalar : Runs pub (TeamSiteEvents.macros (combine F lib) fuel) FiniteScalarBatch.code t mt fs z mz)
    (reported : List F)
    (reads : (FiniteScalarBatch.bursts fs).map (returned (combine F lib 1) (returns F lib (fun _ => signedReturn) 1) fuel) = reported.map some)
    (clean : ∀ e ∈ fs, e.sign=.plus) :
    weight pub (combine F lib) (returns F lib (fun _ => signedReturn)) fuel (.seq TypedBatch.runCells FiniteScalarBatch.code) s (es++fs) =
      (TeamContraction.pathWeight es : F) * reported.prod := by
  rw [weight_seq pub _ _ fuel validator scalar,old_weight pub lib fuel validator (by decide),
    scalar_weight pub lib _ fuel scalar reported reads clean]

/-- Installing the concrete sparse validator in its literal slot zero still
agrees with the combined field library at every runtime identifier. -/
theorem install_combined (F : Type*) [Field F] [Fintype F] (gen : CellMacro.Generator.Fragment CellMacro.Generator.IO) (n : ℕ) :
    let lib := combine F (CompactMachine.siteLibrary gen)
    let mac := TeamSiteEvents.macros (w := w) lib (CompactMachine.nativeClock n)
    CompactMachine.install gen n mac = mac := by
  intro lib mac
  funext j
  by_cases hj : j=0
  · subst j
    rw [CompactMachine.install,Function.update_self]
    funext vs bs
    change _ = (combine F (CompactMachine.siteLibrary gen) 0).eval (CompactMachine.nativeClock n) vs bs
    rw [original_eval _ _ _ (by decide)]
    exact (CompactMachine.siteMacro_eval gen n vs bs).symm
  · rw [CompactMachine.install,Function.update_of_ne hj]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI
end
