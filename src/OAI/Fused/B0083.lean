-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0018
import OAI.Fused.B0022
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Embedding
import OAI.Fused.B0021
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

-- SOURCE OAI.Computability.BorderVNP.CrossingProfileValue
section
/-!
# Local tables and contraction of the physical histogram network

The origin checks the common selector. A terminal reads only its own
selector, its external bundle and its zero-length feeders. Inside a term
bank each site evaluates copies of its original local table on its
incident cable blocks. No internal site reads the selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable {K : Type*}

/-- The center rejects unequal spokes, unused codes and the wrong histogram. -/
def originTest (first : P) (p : Fin A → ℕ) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Prop := ∃ w, readSpokes first s = some w ∧ histogram w = p

/-- A terminal checks its own feeders in the order prescribed by its
selector. The external block for each copy is supplied on exactly one feeder. -/
def terminalTest {b : ℕ} (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j * b) → Bool) : Prop :=
  ∃ (w : Fin j → Fin A) (hp : histogram w = p),
    decode s = some w ∧ ∀ a i, f a i = blocks x (slots w a hp i)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

section Tables

variable [CommMonoidWithZero K]

/-- Local tables of the profile layout. The incidence constraints in
`Network.Tables` enforce the locality of every lookup. -/
noncomputable def tables (j : ℕ) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K) :
    (network N place hball j p).Tables K := by
  classical
  intro site y x
  rcases site with ⟨⟩ | u | ⟨a,v⟩
  · exact if originTest first p (fun u => spokeBlocks (y ⟨.inl u, Or.inl rfl⟩)) then 1 else 0
  · exact if terminalTest p (spokeBlocks (y ⟨.inl u, Or.inr rfl⟩))
      (fun a i => blocks (y ⟨.inr (.inl (a, u)), Or.inl rfl⟩) i) (x ⟨u, rfl⟩) then 1 else 0
  · exact ∏ i : Fin (p a), T a v
      (fun e => blocks (y ⟨.inr (.inr ⟨a, e.val⟩), e.property.imp
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))
        (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))))⟩) i)
      (fun u => blocks (y ⟨.inr (.inl (a, u.val)),
        Or.inr (congrArg (fun z => Sum.inr (Sum.inr (Sigma.mk a z))) u.property)⟩) i)

/-- A multiplicative map preserving zero sends every local profile entry to the profile
entry of the mapped tables. The selectors and their zero-one guards agree on both sides. -/
theorem map_tables {L : Type*} [CommMonoidWithZero L] (j : ℕ) (p : Fin A → ℕ)
    (first : P) (T : ∀ a, (N a).Tables K) (f : K →*₀ L)
    (site : (network N place hball j p).Site) (y x) :
    f (tables N place hball j p first T site y x) =
      tables N place hball j p first (fun a v z e => f (T a v z e)) site y x := by
  classical
  rcases site with ⟨⟩ | u | ⟨a, v⟩ <;> dsimp only [tables]
  · split <;> simp_all
  · split <;> simp_all
  · exact map_prod f _ _

end Tables

variable [CommSemiring K]
variable (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (x : Ports (fun u => j * bits u))

private noncomputable def weight (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Ports bits) (z : ∀ a, Fin (p a) → (N a).Assignment) : K := by
  classical
  exact (if originTest first p s then 1 else 0) *
    ((∏ u, if terminalTest p (s u) (fun a i => f a i u) (x u) then 1 else 0) *
      ∏ a, ∏ i, ∏ v, (N a).read (T a) (z a i) (f a i) v)

private theorem localProduct (y : (network N place hball j p).Assignment) :
    (∏ site, (network N place hball j p).read (tables N place hball j p first T) y x site) =
      let u := assignmentEquiv N place hball j p y
      weight N p first T x u.1 u.2.1 u.2.2 := by
  classical
  let R := network N place hball j p
  let V := fun site : Unit ⊕ P ⊕ (Σ a, (N a).Site) => R.read (tables N place hball j p first T) y x site
  change ∏ site : Unit ⊕ P ⊕ (Σ a, (N a).Site), V site = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
  dsimp only [weight]
  congr 2
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : (N a).Site) (i : Fin (p a)) =>
    (N a).read (T a) ((assignmentEquiv N place hball j p y).2.2 a i)
      ((assignmentEquiv N place hball j p y).2.1 a i) v)]
  rfl

omit [Fintype P] in
private theorem routed_iff (w : Fin j → Fin A) (hw : histogram w = p)
    (f : ∀ a, Fin (p a) → Ports bits) :
    (∀ u, terminalTest p ((broadcast (P := P) w) u) (fun a i => f a i u) (x u)) ↔
      f = fun a i => externalBlock x (slots w a hw i) := by
  constructor
  · intro h
    funext a i u
    obtain ⟨w', hwp, hc, hf⟩ := h u
    have hd := (decode_eq_some_iff ((broadcast (P := P) w) u) w).2 rfl
    have e := Option.some.inj (hc.symm.trans hd)
    subst w'
    exact hf a i
  · rintro rfl u
    exact ⟨w, hw, (decode_eq_some_iff _ _).2 rfl, fun _ _ => rfl⟩

open scoped Classical in
private theorem sum_feeders (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∑ f : ∀ a, Fin (p a) → Ports bits, ∑ z : ∀ a, Fin (p a) → (N a).Assignment,
      weight N p first T x s f z) =
      (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
  classical
  cases hs : readSpokes first s with
  | none =>
    have hn : ¬ originTest first p s := by rintro ⟨w, h, _⟩; simp [hs] at h
    simp [weight, hn]
  | some w =>
    by_cases hw : histogram w = p
    · have ho : originTest first p s := ⟨w, hs, hw⟩
      have hb : s = broadcast w := (readSpokes_eq_some_iff first _ _).1 hs
      subst s
      simp only [weight, ho, ite_true, one_mul, Fintype.prod_ite_zero, Finset.prod_const_one,
        routed_iff p x w hw, Option.elim_some, bankContraction, hw, dite_true]
      simp [ite_mul, Finset.sum_ite_irrel]
    · have hn : ¬ originTest first p s := by
        rintro ⟨w', hd, hwp⟩
        exact hw ((Option.some.inj (hs.symm.trans hd)) ▸ hwp)
      simp [weight, hn, bankContraction, hw]

/-- The physical histogram network computes the sum of the tensor products
of the original network values, over exactly the words of the specified
profile. Both the selector and internal bank assignments are summed in
`Network.value`. -/
theorem network_value :
    (network N place hball j p).value (tables N place hball j p first T) x =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, (N (w i)).value (T (w i)) (externalBlock x i) := by
  classical
  unfold Network.value
  calc
    _ = ∑ y, weight N p first T x y.1 y.2.1 y.2.2 :=
      Fintype.sum_equiv (assignmentEquiv N place hball j p) _ _ (localProduct N place hball p first T x)
    _ = ∑ s, (readSpokes first s).elim 0
        (bankContraction p (externalBlock x) (fun a input z => ∏ v, (N a).read (T a) z input v)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      exact sum_feeders N p first T x s
    _ = _ := profileContraction first p (externalBlock x) _

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfileSize
section
/-!
# Description and expanded size of a profile

A histogram of a `j`-letter word over an `A`-letter alphabet can be sent as
`A * ⌈log₂(j+1)⌉` bits. For a fixed identity, the profile wiring reads
linearly many bit positions and evaluates linearly many of the original local
tables. The constants below count all selector, feeder and internal cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Profiles attainable by the given word length and alphabet. -/
def profiles (A j : ℕ) : Finset (Fin A → ℕ) := Finset.univ.image (@histogram A j)

/-- An attainable histogram has every count in `[0, j]`. -/
def countDigits (p : profiles A j) : Fin A → Fin (j + 1) := fun a => ⟨p.val a, by
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp p.property
  rw [← hw]
  have h : (positions w a).card ≤ j := by simpa using (positions w a).card_le_univ
  exact Nat.lt_succ_of_le h⟩

/-- No two profiles have the same fixed tuple of counts. -/
theorem countDigits_injective : Function.Injective (@countDigits A j) := by
  intro p q h
  exact Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a))

/-- At most polynomially many profiles in `j`, with the identity fixed. -/
theorem profile_count (A j : ℕ) : (profiles A j).card ≤ (j + 1) ^ A := by
  simpa using Fintype.card_le_of_injective (@countDigits A j) countDigits_injective

/-- A single description of the public histogram using `A * clog 2 (j+1)` bits. -/
def profileDescription (p : profiles A j) : Fin (A * Nat.clog 2 (j + 1)) → Bool :=
  spokeBlocks.symm (fun a => encode (countDigits p a))

/-- The histogram description is lossless. -/
theorem profileDescription_injective : Function.Injective (@profileDescription A j) := by
  intro p q h
  apply countDigits_injective
  have he := spokeBlocks.symm.injective h
  funext a
  apply Fin.ext
  simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE] using
    congrArg (fun s => (finFunctionFinEquiv s).val) (congrFun he a)

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Sum of the bit widths of all the selector spokes, zero-length feeders,
and internal term-bank cables. -/
theorem totalWidth (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ e, (network N place hball j p).width e) =
      j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        ∑ a, p a * (∑ e, (N a).width e) := by
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hp]
  simp only [Nat.cast_id]
  ring

/-- Count the external bit positions, both endpoint reads of every cable
position, and every one-copy local table used at the banks. This total is
bounded linearly in `j` by a constant fixed by the finite identity. -/
theorem expanded_reads_le (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (∑ u, j * bits u) + 2 * (∑ e, (network N place hball j p).width e) +
      (∑ a, p a * Fintype.card (N a).Site) ≤
      j * ((∑ u, bits u) + 2 * (Fintype.card P * Nat.clog 2 A + (∑ u, bits u) +
        ∑ a, ∑ e, (N a).width e) + ∑ a, Fintype.card (N a).Site) := by
  have hbound (f : Fin A → ℕ) : ∑ a, p a * f a ≤ j * ∑ a, f a := by
    rw [← hp, Finset.sum_mul]
    gcongr with a
    exact Finset.single_le_sum (fun b _ => Nat.zero_le (f b)) (Finset.mem_univ a)
  rw [← Finset.mul_sum, totalWidth N place hball j p hp]
  calc
    _ ≤ j * (∑ u, bits u) + 2 * (j * (Fintype.card P * Nat.clog 2 A + ∑ u, bits u) +
        j * ∑ a, ∑ e, (N a).width e) + j * ∑ a, Fintype.card (N a).Site := by
      gcongr <;> apply hbound
    _ = _ := by ring

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellBox
section
/-!
# Reading one-copy gadget entries from a repeated private box

At a bank site of the physical profile, the tables read one row per
occurrence. A fixed directory lists the rows once, in little-endian
order. Repetitions of a box need only its starting address, stride and
copy count. The selected position is reported even when its scalar is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped Classical BigOperators
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- All individual input lanes of one local table at a given site. -/
abbrev Lane (N : Network D P bits) (v : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val)) ⊕
  (Σ u : {u : P // N.attach u = v}, Fin (bits u.val))

/-- Recover the two port arguments of a site from its individual lanes. -/
def localRow {Y : Type*} (N : Network D P bits) (id : N.Tables Y) (v : N.Site)
    (bit : Lane N v → Bool) : Y :=
  id v (fun e k => bit (.inl ⟨e,k⟩)) (fun u k => bit (.inr ⟨u,k⟩))

/-- The fixed little-endian row directory for one site. -/
noncomputable def rows {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) : List ℕ :=
  List.ofFn fun k : Fin (2^d) =>
    localRow N id v fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l))

/-- A single sparse gadget factor. The row table and relative bit addresses are
independent of the number of times this one-copy box is invoked. -/
noncomputable def factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) : Factor :=
  .gadget (List.ofFn addr) (rows N id v order)

omit [Fintype P] in
/-- The sparse reader records exactly the position selected by the actual
local table when the advertised addresses hold its lane values. -/
theorem observe_factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) (bank : ℕ → Bool) (offset copy : ℕ) :
    (factor N id v order addr).observe bank offset copy =
      some (false, some (localRow N id v fun l => bank (offset + addr (order l)))) := by
  let f (i : Fin d) := finTwoEquiv.symm (bank (offset + addr i))
  let r : Fin (2 ^ d) := finFunctionFinEquiv f
  have hword : word bank ((List.ofFn addr).map (offset + ·)) = r.val := by
    rw [List.map_ofFn]
    exact word_ofFn _ _
  have he : (rows N id v order)[r.val]? =
      some (localRow N id v fun l => bank (offset + addr (order l))) := by
    rw [List.getElem?_eq_getElem (by simp [rows])]
    simp only [rows, List.getElem_ofFn, Fin.eta, r, Equiv.symm_apply_apply, f, Equiv.apply_symm_apply]
  simp only [factor, Factor.observe, hword, he, Option.map_some]

/-- The lanes used by a bank site are read at its own copy ordinal from the
actual bank cable and the forced terminal feeders. -/
def bankLanes {A j : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ)
    (y : (Profile.network N place hball j p).Assignment) (a : Fin A) (v : (N a).Site)
    (i : Fin (p a)) : Lane (N a) v → Bool
  | .inl ⟨e,k⟩ => Profile.blocks (y (.inr (.inr ⟨a,e.val⟩))) i k
  | .inr ⟨u,k⟩ => Profile.blocks (y (.inr (.inl (a,u.val)))) i k

/-- Repacking a site's lane values uses one consecutive word per occurrence. -/
def packedBank {d copies : ℕ} (b : Fin copies → Fin d → Bool) (k : ℕ) : Bool :=
  if h : k < copies * d then
    let ix := finProdFinEquiv.symm (⟨k,h⟩ : Fin (copies*d))
    b ix.1 ix.2
  else false

/-- The canonical repeated box layout has the advertised stride. -/
theorem packedBank_read {d copies : ℕ} (b : Fin copies → Fin d → Bool)
    (i : Fin copies) (l : Fin d) : packedBank b (i.val*d+l.val) = b i l := by
  have h : i.val*d+l.val = (finProdFinEquiv (i,l)).val := by
    simp [Nat.add_comm, Nat.mul_comm]
  rw [h]
  simp only [packedBank, (finProdFinEquiv (i,l)).isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]

/-- Reading each actual bank row by the same one-copy sparse box reports its
gadget ID. The table is fixed before the copy multiplicity or wire values. -/
theorem observe_bank {A j d : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (p : Fin A → ℕ) (y : (Profile.network N place hball j p).Assignment)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d)
    (id : (N a).Tables ℕ) (i : Fin (p a)) :
    let lanes := bankLanes N place hball p y a v
    let bank := packedBank (fun l k => lanes l (order.symm k))
    (factor (N a) id v order Fin.val).observe bank (i.val*d) i.val =
      some (false, some (localRow (N a) id v (lanes i))) := by
  dsimp only
  rw [observe_factor]
  simp only [packedBank_read, Equiv.symm_apply_apply]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellBoxRecords
section
/-!
# The sparse box record of a bank junction

One directory entry suffices for all copies of a fixed one-copy local tensor.
Its observations give exactly the gadget-position list whose weights multiply
to the local profile table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped BigOperators Classical

/-- The public descriptor and fixed private directory for one repeated box. -/
def directory (f : Factor) (copies stride : ℕ) : Directory :=
  ⟨[[f]], [.box 0 0 copies stride], []⟩

/-- The sparse directory calls the same factor in copy order, with the prescribed stride. -/
theorem directory_occurrences (f : Factor) (copies stride : ℕ) :
    (directory f copies stride).occurrences =
      List.ofFn (fun i : Fin copies => (⟨f,i.val * stride,i.val⟩ : Occurrence)) := by
  simp only [Directory.occurrences, directory, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getD_cons_zero, List.map_cons, List.map_nil, Nat.zero_add]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

private theorem mapM_ofFn {A B : Type} {n : ℕ} (f : A → Option B)
    (a : Fin n → A) (b : Fin n → B) (h : ∀ i, f (a i) = some (b i)) :
    (List.ofFn a).mapM f = some (List.ofFn b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, h,
      ih (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ)]
    rfl

variable {A D j d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
variable (p : Fin A → ℕ) (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d)
variable (id : ∀ t, (N t).Tables ℕ)

/-- Fixed sparse private directory of a bank site, with one repeated descriptor. -/
noncomputable def bankDirectory : Directory :=
  directory (factor (N a) (id a) v order Fin.val) (p a) d

/-- One actual gadget-position observation per copy, even for positions of scalar zero. -/
theorem bankDirectory_observations (y : (Profile.network N place hball j p).Assignment) :
    let lanes := bankLanes N place hball p y a v
    let bank := packedBank (fun i k => lanes i (order.symm k))
    (bankDirectory N p a v order id).observations bank = some (List.ofFn
      fun i => (false, some (localRow (N a) (id a) v (lanes i)))) := by
  dsimp only
  rw [Directory.observations, bankDirectory, directory_occurrences]
  apply mapM_ofFn
  exact fun i => observe_bank N place hball p y a v order (id a) i

/-- Evaluating the listed positions multiplicatively is exactly the field (or tally)
weight read by this bank site of the physical network. -/
theorem bankSite_read {R : Type*} [CommMonoidWithZero R] (weight : ℕ → R) (first : P)
    (y : (Profile.network N place hball j p).Assignment)
    (x : Ports (fun u => j * bits u)) :
    (Profile.network N place hball j p).read
        (Profile.tables N place hball j p first (fun t v c b => weight (id t v c b)))
        y x (.inr (.inr ⟨a,v⟩)) =
      ∏ i : Fin (p a), weight (localRow (N a) (id a) v (bankLanes N place hball p y a v i)) :=
  rfl

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellBoxStaging
section
/-!
# Sparse copies of a local row into a fixed-stride bank

The incident cable lanes of a site can have different copy strides. A
single sparse equality record per fixed one-copy lane gathers them into
rows of a common stride. All temporary bits are forced, so staging neither
changes the path multiplicity nor replicates a box description per copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse

/-- The location of one lane in each consecutive staged row. -/
def stagePort {d : ℕ} (base : ℕ) (k : Fin d) : Port := ⟨base + k.val, d, 1⟩

/-- Copy the lane into every occurrence with one strided equality record. -/
def stageRecords {d : ℕ} (copies base : ℕ) (src : Fin d → Port) : List Record :=
  List.ofFn fun k => .equal copies 1 (src k) (stagePort base k)

/-- The public record count is the fixed one-copy lane count. -/
theorem stageRecords_length {d : ℕ} (copies base : ℕ) (src : Fin d → Port) :
    (stageRecords copies base src).length = d := by simp [stageRecords]

private theorem stagePort_addr {d : ℕ} (base i : ℕ) (k : Fin d) :
    (stagePort base k).atBit i 0 = base + (i*d+k.val) := by
  change base + k.val + i*d + 0*1 = _
  omega

/-- Checking the actual sparse equality records is precisely the assertion
that every staged bit equals its source. -/
theorem stageRecords_valid_iff {d copies : ℕ} (base : ℕ) (src : Fin d → Port)
    (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ stageRecords copies base src, r.Valid boxes bank) ↔
      ∀ (i : Fin copies) (k : Fin d), bank (base + (i.val*d+k.val)) = bank ((src k).atBit i.val 0) := by
  constructor
  · intro h i k
    have hv := h (.equal copies 1 (src k) (stagePort base k)) (List.mem_ofFn.mpr ⟨k,rfl⟩)
    simpa only [stagePort_addr] using (hv i.val i.isLt 0 (by decide)).symm
  · intro h r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    intro i hi l hl
    have hzero : l = 0 := by omega
    subst l
    simpa only [stagePort_addr] using (h ⟨i,hi⟩ k).symm

/-- Adjoin the unique canonical row-major staging bank after the old cell storage. -/
def stageBank {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port) (t : ℕ) : Bool :=
  if t < base then old t else
    packedBank (copies := copies) (fun i k => old ((src k).atBit i.val 0)) (t-base)

/-- The appended bank respects every strided lane equality and preserves the old prefix. -/
theorem stageBank_valid {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (boxes : List (List Factor)) :
    (∀ t < base, stageBank (copies := copies) old base src t = old t) ∧
    ∀ r ∈ stageRecords copies base src, r.Valid boxes (stageBank (copies := copies) old base src) := by
  refine ⟨fun t ht => by simp [stageBank, ht], (stageRecords_valid_iff ..).mpr ?_⟩
  intro i k
  simp [stageBank, hsrc i k, packedBank_read]

/-- The new assignment is uniquely determined throughout the allocated
prefix and all `copies * d` appended bits. -/
theorem stageBank_unique {d copies : ℕ} (old bank : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (hold : ∀ t < base, bank t = old t) (boxes : List (List Factor))
    (hvalid : ∀ r ∈ stageRecords copies base src, r.Valid boxes bank) :
    ∀ t < base + copies*d, bank t = stageBank (copies := copies) old base src t := by
  intro t ht
  by_cases h : t < base
  · simp [stageBank, h, hold t h]
  · let u : Fin (copies*d) := ⟨t-base, by omega⟩
    obtain ⟨⟨i,k⟩, hik⟩ := finProdFinEquiv.surjective u
    have hi : i.val*d+k.val = t-base := by
      simpa [u, Nat.add_comm, Nat.mul_comm] using congrArg Fin.val hik
    have he : t = base + (i.val*d+k.val) := by omega
    have hv := (stageRecords_valid_iff base src boxes bank).mp hvalid i k
    rw [he, hv, hold _ (hsrc i k)]
    simp [stageBank, packedBank_read]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfileScan
section
/-!
# Reading a selector word in order

The occurrence ordinal used by each terminal is the prefix count for
that letter. One scan of the public alphabet counters produces all
ordinals and the final histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ}

/-- Count occurrences of a given term strictly before the scan position. -/
def prefixCount (w : Fin j → Fin A) (n : ℕ) (a : Fin A) : ℕ :=
  ((positions w a).filter (fun k => k.val < n)).card

/-- The histogram counters start at zero. -/
theorem prefixCount_zero (w : Fin j → Fin A) (a : Fin A) : prefixCount w 0 a = 0 := by
  simp [prefixCount]

/-- Reading one letter increments only its own counter. -/
theorem prefixCount_step (w : Fin j → Fin A) (i : Fin j) (a : Fin A) :
    prefixCount w (i.val + 1) a = prefixCount w i.val a + if w i = a then 1 else 0 := by
  by_cases h : w i = a
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        insert i ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hk, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with ht | heq
        · exact Or.inr ⟨hk, ht⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hk, ht⟩)
        · exact ⟨h, Nat.lt_succ_self _⟩
        · exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]
  · have hf : ((positions w a).filter (fun k => k.val < i.val + 1)) =
        ((positions w a).filter (fun k => k.val < i.val)) := by
      ext k
      simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk, hi⟩
        exact ⟨hk, lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
          (fun heq => h ((Fin.ext heq : k = i) ▸ hk))⟩
      · rintro ⟨hk, ht⟩
        exact ⟨hk, Nat.lt_succ_of_lt ht⟩
    unfold prefixCount
    rw [hf]
    simp [h]

/-- The final counters are the exact word histogram. -/
theorem prefixCount_end (w : Fin j → Fin A) (a : Fin A) :
    prefixCount w j a = histogram w a := by
  simp [prefixCount, histogram]

/-- The prefix count at a routed position is the ordinal of that term
copy. A terminal can therefore route the next input directly to its
counter's current position before performing the update. -/
theorem prefixCount_slot (w : Fin j → Fin A) {p : Fin A → ℕ} (hp : histogram w = p)
    (a : Fin A) (l : Fin (p a)) :
    prefixCount w (slots w a hp l).val.val a = l.val := by
  let e := slots w a hp
  let slot (i : Fin (p a)) : Fin j := (e i).val
  have hslot : Function.Injective slot := Subtype.val_injective.comp e.injective
  have himage : (Finset.Iio l).image slot =
      (positions w a).filter (fun i => i.val < (slot l).val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(e k).property, e.strictMono (Finset.mem_Iio.mp hk)⟩
    · intro hi
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hi
      let k := e.symm ⟨i, hmem⟩
      have he : e k = ⟨i, hmem⟩ := e.apply_symm_apply _
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr (e.lt_iff_lt.mp ?_), congrArg Subtype.val he⟩
      rw [he]
      exact hlt
  calc
    _ = ((Finset.Iio l).image slot).card := congrArg Finset.card himage.symm
    _ = (Finset.Iio l).card := Finset.card_image_of_injective _ hslot
    _ = l.val := Fin.card_Iio l

end Crossing.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellProfile
section
/-!
# Reading a profile selector in a private cell

The sparse address map reads consecutive copies and lanes at their declared
strides. Its little-endian label and prefix count agree with the physical
selector decoder and occurrence ordinal for every bank assignment, including
an empty selector when the alphabet has one term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
variable {A j b : ℕ}

private theorem lanes_eq_ofFn (s : Port) (i width : ℕ) :
    s.lanes i width = List.ofFn (fun l : Fin width => s.atBit i l.val) := by
  apply List.ext_getElem
  · simp [Port.lanes]
  · intro n hn hm
    simp [Port.lanes]

/-- The physical selector obtained by reading each advertised cell-bank port. -/
def selector (bank : ℕ → Bool) (s : Port) :
    Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun i l => finTwoEquiv.symm (bank (s.atBit i l))

/-- The sparse label is the unsigned index of the same physical selector code. -/
theorem label_selector (bank : ℕ → Bool) (s : Port) (i : Fin j) :
    label bank s (Nat.clog 2 A) i =
      (finFunctionFinEquiv (selector (A := A) (j := j) bank s i)).val := by
  rw [label, lanes_eq_ofFn, word_ofFn]
  rfl

/-- Decoding a physical word is equivalent to equality of all its sparse numeric labels. -/
theorem decode_selector_iff (bank : ℕ → Bool) (s : Port) (w : Fin j → Fin A) :
    decode (selector bank s) = some w ↔
      ∀ i : Fin j, label bank s (Nat.clog 2 A) i = (w i).val := by
  rw [decode_eq_some_iff]
  constructor
  · intro h i
    rw [label_selector, congrFun h i]
    simp [encode]
  · intro h
    funext i
    apply finFunctionFinEquiv.injective
    apply Fin.ext
    simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE, label_selector] using h i

/-- The ordinal computed by scanning the record equals the physical prefix
histogram on every prefix of a decoded word. -/
theorem earlier_eq_prefixCount (bank : ℕ → Bool) (s : Port) {w : Fin j → Fin A}
    (hw : decode (selector bank s) = some w) (a : Fin A) {n : ℕ} (hn : n ≤ j) :
    earlier bank s (Nat.clog 2 A) a.val n = prefixCount w n a := by
  induction n with
  | zero => simp [earlier, prefixCount_zero]
  | succ n ih =>
    let i : Fin j := ⟨n, hn⟩
    have he := (decode_selector_iff bank s w).mp hw i
    have hr := prefixCount_step w i a
    change prefixCount w (n + 1) a = _ at hr
    rw [hr, ← ih (by omega)]
    simp only [earlier, List.range_succ, List.map_append, List.map_singleton, List.count_append]
    rw [show label bank s (Nat.clog 2 A) n = (w i).val from he]
    simp [List.count_cons, Fin.ext_iff]

/-- The sparse header accepts exactly the physical words with the advertised histogram. -/
theorem header_iff (bank : ℕ → Bool) (s : Port) (p : Fin A → ℕ) :
    ((∀ i < j, label bank s (Nat.clog 2 A) i < A) ∧
      ∀ a : Fin A, earlier bank s (Nat.clog 2 A) a.val j = p a) ↔
    ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  constructor
  · rintro ⟨hlabel, hhist⟩
    let w (i : Fin j) : Fin A := ⟨label bank s (Nat.clog 2 A) i, hlabel i i.isLt⟩
    have hw := (decode_selector_iff bank s w).mpr (fun _ => rfl)
    refine ⟨w, hw, funext fun a => ?_⟩
    rw [← prefixCount_end w a, ← earlier_eq_prefixCount bank s hw a le_rfl]
    exact hhist a
  · rintro ⟨w, hw, hp⟩
    refine ⟨fun i hi => ?_, fun a => ?_⟩
    · rw [show label bank s (Nat.clog 2 A) i = (w ⟨i, hi⟩).val from
        (decode_selector_iff bank s w).mp hw ⟨i, hi⟩]
      exact (w ⟨i, hi⟩).isLt
    · rw [earlier_eq_prefixCount bank s hw a le_rfl, prefixCount_end, hp]

/-- Feeders in the cell's assignment bank, ordered by each term's occurrences. -/
def feeders (p : Fin A → ℕ) (bank : ℕ → Bool) (ports : Fin A → Port) :
    ∀ a, Fin (p a) → Fin b → Bool := fun a i l => bank ((ports a).atBit i l)

/-- The bundle of original external copy slots read from the cell bank. -/
def external (bank : ℕ → Bool) (original : Port) : Fin (j * b) → Bool :=
  blocks.symm fun i l => bank (original.atBit i l)

/-- One sparse ordinal-routing rule per term, using the same source bundle. -/
def routes (A b : ℕ) (original : Port) (compact : Fin A → Port) : List Route :=
  List.ofFn fun a => ⟨a.val, b, original, compact a⟩

/-- After decoding the header, all sparse lane comparisons are exactly the
physical terminal's one-copy block comparisons. -/
private theorem routes_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    {w : Fin j → Fin A} {p : Fin A → ℕ} (hd : decode (selector bank s) = some w)
    (hp : histogram w = p) :
    (∀ r ∈ routes A b original compact, r.term < A ∧
      ∀ i < j, label bank s (Nat.clog 2 A) i = r.term →
        ∀ l < r.lanes, bank (r.original.atBit i l) =
          bank (r.compact.atBit (earlier bank s (Nat.clog 2 A) r.term i) l)) ↔
    ∀ a i, feeders (b := b) p bank compact a i =
      blocks (external (j := j) bank original) (slots w a hp i) := by
  simp only [routes, List.forall_mem_ofFn_iff, Fin.isLt, true_and, external, Equiv.apply_symm_apply]
  constructor
  · intro h a i
    let k := (slots w a hp i).val
    have hsel : w k = a := (Finset.mem_filter.mp (slots w a hp i).property).2
    have hlabel : label bank s (Nat.clog 2 A) k = a.val :=
      ((decode_selector_iff bank s w).mp hd k).trans (congrArg Fin.val hsel)
    have hord : earlier bank s (Nat.clog 2 A) a.val k = i.val := by
      rw [earlier_eq_prefixCount bank s hd a k.isLt.le]
      exact prefixCount_slot w hp a i
    funext l
    simpa only [hord, feeders] using (h a k k.isLt hlabel l l.isLt).symm
  · intro h a n hn hl l hlt
    let k : Fin j := ⟨n, hn⟩
    have hsel : w k = a := Fin.ext (((decode_selector_iff bank s w).mp hd k).symm.trans hl)
    let v : positions w a := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsel⟩⟩
    let i := (slots w a hp).symm v
    have hk : (slots w a hp i).val = k := congrArg Subtype.val ((slots w a hp).apply_symm_apply v)
    have hord : earlier bank s (Nat.clog 2 A) a.val n = i.val := by
      rw [earlier_eq_prefixCount bank s hd a hn.le]
      change prefixCount w k.val a = i.val
      rw [← hk]
      exact prefixCount_slot w hp a i
    rw [hord]
    simpa only [feeders, hk] using (congrFun (h a i) (⟨l, hlt⟩ : Fin b)).symm

/-- Reading a row of the explicit public histogram gives its actual multiplicity. -/
theorem histRow_iff (f : ℕ → ℕ) (p : Fin A → ℕ) :
    (∀ a : Fin (List.ofFn p).length, f a.val = (List.ofFn p)[a.val]) ↔
      ∀ a : Fin A, f a.val = p a := by
  constructor
  · intro h a
    let a' : Fin (List.ofFn p).length := ⟨a.val, by simp⟩
    simpa [a'] using h a'
  · intro h a
    let a' : Fin A := ⟨a.val, by simpa using a.isLt⟩
    simpa [a'] using h a'

/-- The sparse terminal record has precisely the acceptance predicate of
the physical terminal table for the explicit selector, feeder and input ports. -/
theorem terminal_record_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    (j b : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact) ↔
      terminalTest p (selector bank s) (feeders p bank compact) (external (j := j) (b := b) bank original) := by
  simp only [profileValid, List.length_ofFn]
  have hhrow := histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p
  constructor
  · rintro ⟨hl, hh, hr⟩
    obtain ⟨w, hd, hp⟩ := (header_iff bank s p).mp ⟨hl, hhrow.mp hh⟩
    exact ⟨w, hp, hd, (routes_iff bank s original compact hd hp).mp hr⟩
  · rintro ⟨w, hp, hd, hr⟩
    have h := (header_iff bank s p).mpr ⟨w, hd, hp⟩
    exact ⟨h.1, hhrow.mpr h.2, (routes_iff bank s original compact hd hp).mpr hr⟩

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellProfileRecords
section
/-!
# Sparse records for the profile origin and its terminals

Each terminal needs one profile record. The origin reads a route-free profile
on its reference spoke and compares all selector spokes with that spoke.
The resulting record predicates equal the local physical network tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- One private cell record at a terminal, with one compact feeder for each term. -/
def terminalRecord (j b : ℕ) (p : Fin A → ℕ) (s original : Port) (compact : Fin A → Port) :
    Record :=
  .profile j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact)

/-- One reference header and one whole-selector equality per terminal spoke. -/
noncomputable def originRecords (j : ℕ) (p : Fin A → ℕ) (first : P) (spokes : P → Port) :
    List Record :=
  .profile j (spokes first) (Nat.clog 2 A) (List.ofFn p) [] ::
    List.ofFn fun i : Fin (Fintype.card P) =>
      .equal j (Nat.clog 2 A) (spokes ((Fintype.equivFin P).symm i)) (spokes first)

/-- Equality of all addressed binary lanes is exactly equality of the physical selector blocks. -/
theorem equalValid_selector (bank : ℕ → Bool) (s t : Port) (j A : ℕ) :
    equalValid bank j (Nat.clog 2 A) s t ↔
      selector (A := A) (j := j) bank s = selector bank t := by
  constructor
  · intro h
    funext i l
    exact congrArg finTwoEquiv.symm (h i i.isLt l l.isLt)
  · intro h i hi l hl
    exact finTwoEquiv.symm.injective (congrFun (congrFun h (⟨i, hi⟩ : Fin j))
      (⟨l, hl⟩ : Fin (Nat.clog 2 A)))

/-- The route-free reference record checks exactly the common selector's codes and counts. -/
theorem reference_record_iff (bank : ℕ → Bool) (s : Port) (j : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) [] ↔
      ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  simp only [profileValid, List.length_ofFn, List.not_mem_nil, false_implies, implies_true, and_true]
  exact (and_congr_right fun _ => histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p).trans
    (header_iff bank s p)

/-- Simultaneous validity of the origin's sparse records is exactly the origin table predicate. -/
theorem origin_records_iff (bank : ℕ → Bool) (j : ℕ) (p : Fin A → ℕ) (first : P)
    (spokes : P → Port) (boxes : List (List Factor)) :
    (∀ r ∈ originRecords j p first spokes, r.Valid boxes bank) ↔
      originTest (j := j) first p (fun u => selector bank (spokes u)) := by
  simp only [originRecords, List.forall_mem_cons, Record.Valid, List.forall_mem_ofFn_iff,
    reference_record_iff, equalValid_selector]
  constructor
  · rintro ⟨⟨w, hd, hp⟩, hs⟩
    have he (u : P) : selector (A := A) (j := j) bank (spokes u) = selector bank (spokes first) := by
      simpa using hs (Fintype.equivFin P u)
    refine ⟨w, ?_, hp⟩
    rw [readSpokes, ite_eq_left he]
    exact hd
  · rintro ⟨w, hd, hp⟩
    have hb := (readSpokes_eq_some_iff first _ w).1 hd
    refine ⟨⟨w, (decode_eq_some_iff _ w).2 (congrFun hb first), hp⟩, fun i => ?_⟩
    exact (congrFun hb _).trans (congrFun hb first).symm

variable (N : Fin A → Network D P bits) (place : P → EuclideanSpace ℝ (Fin D))
variable (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (y : (network N place hball j p).Assignment) (x : Ports (fun u => j * bits u))

/-- Evaluating the actual terminal table agrees with the sparse record whenever
its selector, external bundle and compact feeders address those physical ports. -/
theorem terminal_read_record (u : P) (bank : ℕ → Bool) (s original : Port)
    (compact : Fin A → Port) (boxes : List (List Factor))
    (hs : selector bank s = (assignmentEquiv N place hball j p y).1 u)
    (hf : feeders p bank compact = fun a i => (assignmentEquiv N place hball j p y).2.1 a i u)
    (hx : external (j := j) (b := bits u) bank original = x u) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inr (.inl u)) =
      if (terminalRecord j (bits u) p s original compact).Valid boxes bank then 1 else 0 := by
  change (if terminalTest p ((assignmentEquiv N place hball j p y).1 u)
      (fun a i => (assignmentEquiv N place hball j p y).2.1 a i u) (x u) then 1 else 0) = _
  rw [← hs, ← hf, ← hx]
  rw [terminalRecord, Record.Valid, terminal_record_iff]

/-- Evaluating the actual origin table agrees with its sparse row list when
the origin reads the same selector bundles at its physical spokes. -/
theorem origin_read_records (bank : ℕ → Bool) (spokes : P → Port) (boxes : List (List Factor))
    (hs : (fun u => selector bank (spokes u)) = (assignmentEquiv N place hball j p y).1) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inl ()) =
      if ∀ r ∈ originRecords j p first spokes, r.Valid boxes bank then 1 else 0 := by
  change (if originTest first p (assignmentEquiv N place hball j p y).1 then 1 else 0) = _
  rw [← hs]
  have h := origin_records_iff bank j p first spokes boxes
  by_cases ho : originTest (j := j) first p (fun u => selector bank (spokes u))
  · rw [ite_eq_left ho, ite_eq_left (h.mpr ho)]
  · rw [ite_eq_right ho, ite_eq_right (mt h.mp ho)]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketOrder
section
/-!
# Stable addresses for sparse fragment records

The count pass allocates one contiguous interval per cell. The scatter pass appends each
input record at the current cursor of its cell. The resulting order is exactly the
original input order restricted to that cell, including when some or all cells are empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open Crossing.Profile

variable {n cells : ℕ} (w : Fin n → Fin cells)

/-- Number of records assigned to a cell. -/
abbrev count := histogram w

/-- Number of records assigned to a cell among inputs strictly before position `t`. -/
abbrev prior := prefixCount w

/-- Exclusive prefix sum of the cell counts. -/
def start (k : ℕ) : ℕ :=
  ∑ c ∈ Finset.range k, if h : c < cells then count w ⟨c,h⟩ else 0

/-- The prefix scan starts at address zero. -/
theorem start_zero : start w 0 = 0 := by simp [start]

/-- Advancing to the next cell adds the complete width of the current cell. -/
theorem start_step (c : Fin cells) : start w (c.val+1) = start w c.val + count w c := by
  simp [start, Finset.sum_range_succ, c.isLt]

/-- Every input record contributes one to the sum of the cell counts. -/
theorem sum_count : ∑ c, count w c = n := by
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.cast_id] using (cableWidth w rfl (fun _ => 1)).symm

/-- The exclusive prefix just past the last cell is the number of records. -/
theorem start_end : start w cells = n := (Finset.sum_fin_eq_sum_range (count w)).symm.trans (sum_count w)

/-- All cell-local write cursors start at zero. -/
theorem prior_zero (c : Fin cells) : prior w 0 c = 0 := prefixCount_zero w c

/-- Reading one record increments precisely the cursor of its own cell. -/
theorem prior_step (i : Fin n) (c : Fin cells) :
    prior w (i.val+1) c = prior w i.val c + if w i = c then 1 else 0 :=
  prefixCount_step w i c

/-- When the scatter finishes, each cell has received its entire allocated count. -/
theorem prior_end (c : Fin cells) : prior w n c = count w c := prefixCount_end w c

private def inputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun c => (slots w c rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i => by simp [positions] : positions w c ≃ {i // w i = c})).trans
    (Equiv.sigmaFiberEquiv w)

private def outputSlot : (Σ c, Fin (count w c)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr (sum_count w))

/-- The flattened address of a particular entry of the contiguous cell block. -/
def cellPos (c : Fin cells) (k : Fin (count w c)) : Fin n := outputSlot w ⟨c,k⟩

/-- Block address as computed by the exclusive prefix scan. -/
theorem cellPos_val (c : Fin cells) (k : Fin (count w c)) :
    (cellPos w c k).val = start w c.val + k.val := by
  change (finSigmaFinEquiv (n := count w) ⟨c,k⟩).val = _
  rw [finSigmaFinEquiv_apply, start, Finset.sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [dite_eq_left (a.isLt.trans c.isLt)]
  rfl

/-- Stable scatter, as a bijection from input row IDs onto the allocated output addresses. -/
def dest : Fin n ≃ Fin n := (inputSlot w).symm.trans (outputSlot w)

/-- The native destination is the cell base plus its cursor before the current record. -/
theorem dest_val (i : Fin n) : (dest w i).val = start w (w i).val + prior w i.val (w i) := by
  obtain ⟨⟨c,k⟩,rfl⟩ := (inputSlot w).surjective i
  have own : w (inputSlot w ⟨c,k⟩) = c := by
    exact (Finset.mem_filter.mp (slots w c rfl k).property).2
  have offset : prior w (inputSlot w ⟨c,k⟩).val c = k.val := prefixCount_slot w rfl c k
  rw [own, offset]
  simpa only [dest, cellPos, Equiv.trans_apply, Equiv.symm_apply_apply] using cellPos_val w c k

private theorem read_cell (c : Fin cells) (k : Fin (count w c)) :
    (dest w).symm (cellPos w c k) = (positions w c).orderEmbOfFin (rfl : _ = count w c) k := by
  change (inputSlot w) ((outputSlot w).symm ((outputSlot w) ⟨c,k⟩)) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sorted_positions (c : Fin cells) :
    (positions w c).sort = (List.finRange n).filter fun i => w i = c := by
  let ids := (List.finRange n).filter fun i => w i = c
  have positions_eq : positions w c = ids.toFinset := by
    ext i
    simp [positions, ids]
  rw [positions_eq]
  apply (List.toFinset_sort (· ≤ ·) ((List.nodup_finRange _).filter _)).mpr
  apply List.Pairwise.filter
  rw [← Fin.sort_univ]
  exact Finset.pairwise_sort _ _

/-- Reading the scattered records across a cell gives exactly the original rows filtered
to this cell, in their original order. Payloads can be arbitrary, including repeated records. -/
theorem stable_cell {A : Type*} (value : Fin n → A) (c : Fin cells) :
    (List.finRange (count w c)).map (fun k => value ((dest w).symm (cellPos w c k))) =
      ((List.finRange n).filter fun i => w i = c).map value := by
  simp_rw [read_cell]
  have ids := (Finset.listMap_orderEmbOfFin_finRange (positions w c) (rfl : _ = count w c)).trans
    (sorted_positions w c)
  simpa only [List.map_map, Function.comp_def] using congrArg (List.map value) ids

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingCellProfileBank
section
/-!
# Concrete assignment banks for physical profile sites

For the local comparison a bank can be laid out as a finite collection of
fixed-stride rows. Each row stores its blocks consecutively. Padding has the
unique default value false. This realizes the sparse records for every actual
assignment, including zero-width bundles and terms of multiplicity zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {R : Type*} [Fintype R]

/-- Rectangular slices addressed by sparse ports. -/
structure BankLayout (R : Type*) where
  /-- Number of blocks on each slice. -/
  copies : R → ℕ
  /-- Number of bits in each block. -/
  lanes : R → ℕ

/-- A fixed row stride containing every slice of the bank. -/
def BankLayout.stride (L : BankLayout R) := ∑ r, L.copies r * L.lanes r

/-- Explicit strided port for one slice. -/
noncomputable def BankLayout.port (L : BankLayout R) (r : R) : Port :=
  ⟨(Fintype.equivFin R r).val * L.stride, L.lanes r, 1⟩

/-- The physical block data stored at the addresses in a layout. -/
abbrev BankLayout.Data (L : BankLayout R) := ∀ r, Fin (L.copies r) → Fin (L.lanes r) → Bool

private theorem fits (L : BankLayout R) (r : R) : L.copies r * L.lanes r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

private noncomputable def bitIndex (L : BankLayout R)
    (z : Σ r, Fin (L.copies r) × Fin (L.lanes r)) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R z.1, (finProdFinEquiv z.2).castLE (fits L z.1))

private theorem bitIndex_injective (L : BankLayout R) : Function.Injective (bitIndex L) := by
  rintro ⟨r, a⟩ ⟨s, b⟩ h
  have he := finProdFinEquiv.injective h
  have hrs : r = s := (Fintype.equivFin R).injective (congrArg Prod.fst he)
  subst s
  have hab : a = b := finProdFinEquiv.injective (Fin.ext (congrArg (fun z => z.2.val) he))
  subst b
  rfl

private theorem bitIndex_val (L : BankLayout R) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (bitIndex L ⟨r, (i, k)⟩).val = (L.port r).atBit i k := by
  change k.val + L.lanes r * i.val + L.stride * (Fintype.equivFin R r).val =
    (Fintype.equivFin R r).val * L.stride + i.val * L.lanes r + k.val * 1
  ring

/-- Every active sparse address is in the allocated finite row bank. -/
theorem BankLayout.atBit_lt (L : BankLayout R) (r : R) (i : Fin (L.copies r))
    (k : Fin (L.lanes r)) : (L.port r).atBit i k < Fintype.card R * L.stride := by
  rw [← bitIndex_val L r i k]
  exact (bitIndex L ⟨r, (i,k)⟩).isLt

/-- Store all the slices and fill every unused bank address with zero. -/
noncomputable def BankLayout.bank (L : BankLayout R) (y : L.Data) : ℕ → Bool :=
  Function.extend (fun z => (bitIndex L z).val) (fun z => y z.1 z.2.1 z.2.2) (fun _ => false)

/-- Reading any lane at its sparse address returns the corresponding physical bit. -/
theorem BankLayout.bank_atBit (L : BankLayout R) (y : L.Data) (r : R)
    (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    L.bank y ((L.port r).atBit i k) = y r i k := by
  rw [← bitIndex_val L r i k]
  exact (Fin.val_injective.comp (bitIndex_injective L)).extend_apply _ _ ⟨r, (i,k)⟩

variable {A j b : ℕ}

/-- Terminal rows for the selector, original input, and each compact feeder, respectively. -/
def terminalLayout (j b : ℕ) (p : Fin A → ℕ) : BankLayout (Unit ⊕ Unit ⊕ Fin A) where
  copies := Sum.elim (fun _ => j) (Sum.elim (fun _ => j) p)
  lanes := Sum.elim (fun _ => Nat.clog 2 A) (fun _ => b)

/-- With a genuine histogram the allocated row stride is linear in multiplicity.
It includes the selector, all original slots, and all compact term slots. -/
theorem terminalStride (j b : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (terminalLayout j b p).stride = j * (Nat.clog 2 A + 2 * b) := by
  unfold BankLayout.stride
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  change j * Nat.clog 2 A + (j * b + ∑ a, p a * b) = _
  rw [← Finset.sum_mul, hp]
  ring

/-- A terminal's three kinds of physical bit bundles in its sparse layout. -/
def terminalData (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j*b) → Bool) : (terminalLayout j b p).Data
  | .inl () => fun i k => finTwoEquiv (s i k)
  | .inr (.inl ()) => blocks x
  | .inr (.inr a) => f a

/-- The terminal descriptor expressed entirely in this layout's bit addresses. -/
noncomputable def canonicalTerminalRecord (j b : ℕ) (p : Fin A → ℕ) : Record :=
  let L := terminalLayout j b p
  terminalRecord j b p (L.port (.inl ())) (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))

/-- The canonical terminal bank realizes the physical predicate with no address-agreement premise. -/
theorem canonical_terminal_iff (boxes : List (List Factor)) (p : Fin A → ℕ)
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    (canonicalTerminalRecord j b p).Valid boxes ((terminalLayout j b p).bank (terminalData p s f x)) ↔
      terminalTest p s f x := by
  let L := terminalLayout j b p
  let y := terminalData p s f x
  have hs : selector (A := A) (j := j) (L.bank y) (L.port (.inl ())) = s := by
    funext i k
    exact congrArg finTwoEquiv.symm (L.bank_atBit y (.inl ()) i k) |>.trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p (L.bank y) (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact L.bank_atBit y (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) (L.bank y) (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external, Equiv.apply_symm_apply]
    exact L.bank_atBit y (.inr (.inl ())) i k
  change profileValid (L.bank y) j _ _ _ _ ↔ _
  rw [terminal_record_iff, hs, hf, hx]

variable {P : Type} [Fintype P]

/-- The origin has one row of selector blocks per spoke. -/
def originLayout (P : Type) (j A : ℕ) : BankLayout P where
  copies := fun _ => j
  lanes := fun _ => Nat.clog 2 A

/-- Only the fixed number of terminal selector bundles enters the origin stride. -/
theorem originStride (j A : ℕ) : (originLayout P j A).stride =
    Fintype.card P * (j * Nat.clog 2 A) := by
  simp [originLayout, BankLayout.stride]

/-- The canonical origin bank realizes the physical predicate for every spoke assignment. -/
theorem canonical_origin_iff (boxes : List (List Factor)) (p : Fin A → ℕ) (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∀ r ∈ originRecords j p first (originLayout P j A).port,
      r.Valid boxes ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k)))) ↔
      originTest first p s := by
  rw [origin_records_iff]
  have hs : (fun u => selector (j := j) (A := A)
      ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k))) ((originLayout P j A).port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm ((originLayout P j A).bank_atBit _ u i k) |>.trans
      (finTwoEquiv.symm_apply_apply _)
  rw [hs]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPadding
section
/-! # Canonical zero padding of sparse profile banks

The fixed-stride profile layout reserves one row for each bundle. A single
zero record constrains the whole unused suffix of each row. Consequently
padding cannot increase the number of admissible private assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Occupied prefix of a row of the profile layout. -/
def active (r : R) : ℕ := L.copies r * L.lanes r

/-- Linear bit position in a reserved row. -/
noncomputable def address (r : R) (k : ℕ) : ℕ := (Fintype.equivFin R r).val * L.stride + k

/-- The one suffix descriptor required for this row, including empty suffixes. -/
noncomputable def padding (r : R) : Record :=
  .zero 1 (L.stride - active L r) ⟨address L r (active L r),0,1⟩

/-- Checking the suffix descriptor forces precisely the reserved but unused slots. -/
theorem padding_valid (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (padding L r).Valid boxes bank ↔
      ∀ k, active L r ≤ k → k < L.stride → bank (address L r k) = false := by
  constructor
  · intro h k hlo hhi
    have hz := h 0 (by decide) (k-active L r) (by omega)
    simpa only [Port.atBit,zero_mul,add_zero,mul_one,address,Nat.add_assoc,Nat.add_sub_of_le hlo] using hz
  · intro h i hi k hk
    have hzero : i = 0 := by omega
    subst i
    have hv := h (active L r+k) (Nat.le_add_right _ _) (by omega)
    simpa [Port.atBit,address,Nat.add_assoc] using hv

private theorem active_le (r : R) : active L r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

private noncomputable def rowSlot (r : R) (k : Fin L.stride) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R r,k)

private theorem rowSlot_val (r : R) (k : Fin L.stride) : (rowSlot L r k).val = address L r k.val := by
  simp [rowSlot,address,Nat.mul_comm,Nat.add_comm]

private noncomputable def slotData (y : L.Data) (r : R) (k : Fin L.stride) : Bool :=
  if h : k.val < active L r then
    let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    y r b.1 b.2
  else false

private noncomputable def packed (y : L.Data) (z : Fin (Fintype.card R * L.stride)) : Bool :=
  let a := finProdFinEquiv.symm z
  slotData L y ((Fintype.equivFin R).symm a.1) a.2

/-- Store the actual finite physical data and zero all unused bits. -/
noncomputable def paddedBank (y : L.Data) (t : ℕ) : Bool :=
  if h : t < Fintype.card R * L.stride then packed L y ⟨t,h⟩ else false

private theorem padded_address (y : L.Data) (r : R) (k : Fin L.stride) :
    paddedBank L y (address L r k.val) =
      if h : k.val < active L r then
        let b := finProdFinEquiv.symm (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
        y r b.1 b.2 else false := by
  rw [← rowSlot_val L r k]
  rw [paddedBank,dite_eq_left (rowSlot L r k).isLt]
  change packed L y (rowSlot L r k) = _
  simp only [packed,rowSlot,Equiv.symm_apply_apply]
  rfl

/-- The exact finite assignment satisfies each of the padding records. -/
theorem padded_valid (y : L.Data) (boxes : List (List Factor)) (r : R) :
    (padding L r).Valid boxes (paddedBank L y) := by
  rw [padding_valid]
  intro k hlo hhi
  rw [padded_address L y r ⟨k,hhi⟩, dite_eq_right (Nat.not_lt.mpr hlo)]

private theorem lane_address (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (L.port r).atBit i k = address L r (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,address,Nat.add_assoc,Nat.mul_comm,Nat.add_comm]

/-- Every occupied bit reads exactly the old physical bundle bit. -/
theorem padded_read (y : L.Data) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    paddedBank L y ((L.port r).atBit i k) = y r i k := by
  let u := finProdFinEquiv (i,k)
  let k' : Fin L.stride := ⟨u.val,u.isLt.trans_le (active_le L r)⟩
  have hu : k'.val < active L r := u.isLt
  rw [lane_address]
  change paddedBank L y (address L r k'.val) = _
  rw [padded_address L y r k', dite_eq_left hu]
  change y r (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 = _
  simp [u]

/-- The physical data and the suffix checks uniquely determine the entire allocated bank. -/
theorem padded_unique (y : L.Data) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (hpad : ∀ r, (padding L r).Valid boxes bank)
    (hread : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), bank ((L.port r).atBit i k) = y r i k)
    {t : ℕ} (ht : t < Fintype.card R * L.stride) : bank t = paddedBank L y t := by
  obtain ⟨⟨a,k⟩,ha⟩ := finProdFinEquiv.surjective (⟨t,ht⟩ : Fin (Fintype.card R * L.stride))
  let r := (Fintype.equivFin R).symm a
  have hr : address L r k.val = t := by
    rw [← rowSlot_val]
    simpa [rowSlot,r] using congrArg Fin.val ha
  rw [← hr]
  by_cases h : k.val < active L r
  · obtain ⟨⟨i,v⟩,hv⟩ := finProdFinEquiv.surjective (⟨k.val,h⟩ : Fin (L.copies r * L.lanes r))
    have hpos : (L.port r).atBit i v = address L r k.val := by rw [lane_address,hv]
    rw [← hpos, hread, padded_read]
  · have hlow := Nat.le_of_not_gt h
    exact ((padding_valid L r boxes bank).mp (hpad r) k hlow k.isLt).trans
      (((padding_valid L r boxes _).mp (padded_valid L y boxes r) k hlow k.isLt).symm)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGrid
section
/-! # Uniform directed neighbor cables in Proposition 7.2

On each allowed directed neighbor pair a single public cable carries a word of width
`H`. The local tables read the private subwords and pin every unused bit to zero at
both endpoints. Thus the directory and the public cable widths depend only on the host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Q : Type} [Fintype Q] (source target : Q → N.Site) (H : ℕ)

/-- The public directory has one equal-width cable for each directed host channel.
External ports and site positions keep the numbering of the cell network. -/
abbrev uniformGrid : Network D P bits where
  Site := N.Site
  Edge := Q
  finiteSite := N.finiteSite
  finiteEdge := inferInstance
  src := source
  dst := target
  width := fun _ => H
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A private assignment of fine wires to public channels. Each fine wire uses a
channel with precisely its endpoints, and the full bit load fits on the public cable. -/
structure ChannelPacking where
  /-- Which public cable carries a fine wire. -/
  channel : N.Edge → Q
  /-- The fine source is the initial public endpoint. -/
  src_eq : ∀ e, source (channel e) = N.src e
  /-- The fine target is the terminal public endpoint. -/
  dst_eq : ∀ e, target (channel e) = N.dst e
  /-- A channel can accommodate all its bits, counting every wire at its own width. -/
  load_le : ∀ q, (∑ e : {e : N.Edge // channel e = q}, N.width e.val) ≤ H

variable {N source target H}

namespace ChannelPacking

variable (c : N.ChannelPacking source target H)

private abbrev WireBit := (e : N.Edge) × Fin (N.width e)
private abbrev FiberBit (q : Q) := {p : WireBit (N := N) // c.channel p.1 = q}

private def bitsEquiv (q : Q) : c.FiberBit q ≃
    ((e : {e : N.Edge // c.channel e = q}) × Fin (N.width e.val)) where
  toFun p := ⟨⟨p.val.1, p.property⟩, p.val.2⟩
  invFun p := ⟨⟨p.1.val, p.2⟩, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def slot (q : Q) : c.FiberBit q ↪ Fin H :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    rw [Fintype.card_congr (c.bitsEquiv q), Fintype.card_sigma]
    simpa using c.load_le q))

/-- Each original bit receives a distinct public address on its own directed channel. -/
noncomputable def address : ((e : N.Edge) × Fin (N.width e)) ↪ Q × Fin H :=
  ((Equiv.sigmaFiberEquiv (fun p : WireBit (N := N) => c.channel p.1)).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl Q) c.slot)).trans
      (Equiv.sigmaEquivProd Q (Fin H)).toEmbedding

/-- Fill used addresses from the private assignment, and all other addresses with zero. -/
noncomputable def pack (a : N.Assignment) : (N.uniformGrid source target H).Assignment :=
  fun q i => Function.extend c.address (fun p => a p.1 p.2) (fun _ => false) (q,i)

/-- Read every private wire word at its address on the assigned public cable. -/
noncomputable def unpack (z : (N.uniformGrid source target H).Assignment) : N.Assignment :=
  fun e i => z (c.channel e) (c.address ⟨e,i⟩).2

/-- Packing and then reading a private wire recovers its entire word. -/
theorem unpack_pack (a : N.Assignment) : c.unpack (c.pack a) = a := by
  funext e i
  exact c.address.injective.extend_apply (fun p => a p.1 p.2) (fun _ => false) ⟨e,i⟩

/-- The unused positions of this channel must carry zero. -/
def ZeroPad (q : Q) (word : Fin H → Bool) : Prop :=
  ∀ i, (q,i) ∉ Set.range c.address → word i = false

/-- A padded global assignment is precisely the packed version of its private words. -/
theorem zeroPad_iff (z : (N.uniformGrid source target H).Assignment) :
    (∀ q, c.ZeroPad q (z q)) ↔ z = c.pack (c.unpack z) := by
  constructor
  · intro hz
    funext q i
    by_cases h : (q,i) ∈ Set.range c.address
    · obtain ⟨p, hp⟩ := h
      change Function.uncurry z (q,i) = Function.extend c.address _ _ (q,i)
      rw [← hp, c.address.injective.extend_apply]
      rfl
    · exact (hz q i h).trans (Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) h).symm
  · intro hz q i hi
    rw [show z q i = c.pack (c.unpack z) q i from congrFun (congrFun hz q) i]
    exact Function.extend_apply' (f := c.address) (fun p => c.unpack z p.1 p.2) (fun _ => false) (q,i) hi

variable {R : Type*} [CommSemiring R]

/-- At a cell each incident cable is checked for zero padding. The cell then evaluates
its original table on its incident subwords and its own external ports. -/
noncomputable def tables (table : N.Tables R) : (N.uniformGrid source target H).Tables R :=
  fun v a x =>
    if ∀ q : {q : Q // source q = v ∨ target q = v}, c.ZeroPad q.val (a q) then
      table v (fun e i => a ⟨c.channel e.val,
        e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x
    else 0

private theorem prod_tables (table : N.Tables R) (z : (N.uniformGrid source target H).Assignment)
    (x : Ports bits) :
    (∏ v, (N.uniformGrid source target H).read (c.tables table) z x v) =
      if ∀ q, c.ZeroPad q (z q) then ∏ v, N.read table (c.unpack z) x v else 0 := by
  classical
  by_cases h : ∀ q, c.ZeroPad q (z q)
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro v _
    exact ite_eq_left (fun q : {q : Q // source q = v ∨ target q = v} => h q.val)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨q,hq⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (source q))
    exact ite_eq_right (fun hall => hq (hall ⟨q, Or.inl rfl⟩))

/-- Bundling parallel fine wires into one padded cable per allowed directed neighbor
preserves every tensor entry, in particular over any polynomial semiring of private entries. -/
theorem value_uniformGrid (table : N.Tables R) (x : Ports bits) :
    (N.uniformGrid source target H).value (c.tables table) x = N.value table x := by
  classical
  unfold value
  simp_rw [c.prod_tables]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun z => ∀ q, c.ZeroPad q (z q)) =
      Finset.univ.image c.pack := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨c.unpack z, ((c.zeroPad_iff z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact (c.zeroPad_iff _).mpr (congrArg c.pack (c.unpack_pack a).symm)
  have inj : Function.Injective c.pack := fun a b hab =>
    (c.unpack_pack a).symm.trans ((congrArg c.unpack hab).trans (c.unpack_pack b))
  rw [himg, Finset.sum_image inj.injOn]
  simp_rw [c.unpack_pack]

end ChannelPacking

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramSum
section
/-! # Weighted requests in a sorted key table

Source rows sort before every query row of their key. Query rows have weight
zero, so the run total at each query equals the entire fiber sum, even when
several queries read the same key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Sum of every input record at one dynamic address. -/
def bucket {N : ℕ} (key weight : Fin N → ℕ) (address : ℕ) : ℕ :=
  ∑ u : Fin N, if key u = address then weight u else 0

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkCut
section
/-!
# Cutting charged cables and inserting profile networks

A selected cable gives two new slots, one at each of its old endpoint sites.
Imposing equality on the slots recovers the original contraction. Consequently
a sum that realizes the joint wire equality may be inserted even when the
selected cables previously carried selector bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Each selected cable has one exposed source slot and one exposed destination slot. -/
abbrev CutPorts (S : Finset N.Edge) := ↥S ⊕ ↥S

/-- Both exposed slots have the original cable's full bit width. -/
abbrev cutWidths (S : Finset N.Edge) : N.CutPorts S → ℕ :=
  Sum.elim (fun e => N.width e.val) (fun e => N.width e.val)

/-- The exterior of the selected cables. It keeps every old site, other
cable, external port, and location. -/
noncomputable def cut (S : Finset N.Edge) :
    Network D (P ⊕ N.CutPorts S) (Sum.elim bits (N.cutWidths S)) where
  Site := N.Site
  Edge := {e : N.Edge // e ∉ S}
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.val
  dst e := N.dst e.val
  width e := N.width e.val
  attach := Sum.elim N.attach (Sum.elim (fun e => N.src e.val) (fun e => N.dst e.val))
  position := N.position
  in_ball := N.in_ball

variable {R : Type*} [CommSemiring R]

/-- The local tables in the exterior. At a loop, the old table reads one
index; the equality of the two new slots enforces their common value. -/
noncomputable def cutTables (S : Finset N.Edge) (table : N.Tables R) : (N.cut S).Tables R :=
  fun v a x => table v (fun e =>
    if h : e.val ∈ S then
      if hs : N.src e.val = v then x ⟨.inr (.inl ⟨e.val, h⟩), hs⟩
      else x ⟨.inr (.inr ⟨e.val, h⟩), e.property.resolve_left hs⟩
    else a ⟨⟨e.val, h⟩, e.property⟩) (fun p => x ⟨.inl p.val, p.property⟩)

/-- The joint equality tensor on the cut ends, including the empty cut. -/
noncomputable def cutEquality (S : Finset N.Edge) (s : Ports (N.cutWidths S)) : R :=
  if (fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e)) then 1 else 0

private def doubled (S : Finset N.Edge) (a : ∀ e : ↥S, Fin (N.width e.val) → Bool) :
    Ports (N.cutWidths S) := joinedPorts a a

private theorem sum_cutEquality (S : Finset N.Edge) (f : Ports (N.cutWidths S) → R) :
    (∑ s, f s * N.cutEquality S s) = ∑ a, f (N.doubled S a) := by
  let half := (e : ↥S) → Fin (N.width e.val) → Bool
  let split : Ports (N.cutWidths S) ≃ half × half :=
    Equiv.sumPiEquivProdPi (fun i : N.CutPorts S => Fin (N.cutWidths S i) → Bool)
  calc
    _ = ∑ q, f (split.symm q) * (if q.1 = q.2 then 1 else 0) :=
      Fintype.sum_equiv split _ _ fun s => by
        rw [split.symm_apply_apply]
        have hcond : ((fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e))) ↔
            (split s).1 = (split s).2 := Iff.rfl
        by_cases h : (split s).1 = (split s).2
        · simp only [cutEquality, ite_eq_left h, ite_eq_left (hcond.mpr h)]
        · simp only [cutEquality, ite_eq_right h, ite_eq_right (fun he => h (hcond.mp he))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
        apply congrArg f
        funext i
        cases i <;> rfl
      · intro b _ hne
        simp [Ne.symm hne]
      · simp

/-- Equality on all selected cable ends contracts to exactly one shared
assignment per cable in the original graph. -/
theorem value_cut (S : Finset N.Edge) (table : N.Tables R) (x : Ports bits) :
    N.value table x =
      ∑ s, (N.cut S).value (N.cutTables S table) (joinedPorts x s) * N.cutEquality S s := by
  rw [N.sum_cutEquality S]
  let split : N.Assignment ≃ (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment :=
    Equiv.piEquivPiSubtypeProd (fun e : N.Edge => e ∈ S) (fun e => Fin (N.width e) → Bool)
  let weight := fun (a : (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment) =>
    ∏ v, (N.cut S).read (N.cutTables S table) a.2 (joinedPorts x (N.doubled S a.1)) v
  calc
    _ = ∑ a, weight a := by
      unfold Network.value
      refine Fintype.sum_equiv split _ weight ?_
      intro a
      apply Finset.prod_congr rfl
      intro v _
      change table v _ _ = table v _ _
      congr 1
      funext e
      by_cases he : e.val ∈ S
      · by_cases hs : N.src e.val = v <;> simp [he, hs, joinedPorts, doubled, split] <;> rfl
      · simp [he, split]; rfl
    _ = _ := Fintype.sum_prod_type weight

/-- Replacing any finite set of cables of a finite pack by a joint profile
identity preserves its full tensor on every old external assignment. -/
theorem value_replace {J : Type*} [Fintype J] (S : Finset N.Edge) (table : N.Tables R)
    (profile : J → Network D (N.CutPorts S) (N.cutWidths S))
    (entry : ∀ j, (profile j).Tables R)
    (identity : ∀ s, N.cutEquality S s = ∑ j, (profile j).value (entry j) s)
    (x : Ports bits) :
    N.value table x = ∑ j, ((N.cut S).sew (profile j)).value
      ((N.cut S).sewTables (profile j) (N.cutTables S table) (entry j)) x := by
  rw [N.value_cut S table]
  simp only [identity, value_sew, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkHistory
section
/-!
# Adaptive profile choices

An epoch may choose different charged cables, placements and profiles after
each previous choice. A path records public profiles, while the sums over
private wires stay inside the concrete networks at the leaves.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

/-- A placed pack with its local coefficient tables and specified free ports. -/
structure Pack (D : ℕ) (P : Type*) (bits : P → ℕ) (R : Type*) where
  /-- The sites, cables and attachments in this pack. -/
  layout : Network D P bits
  /-- Local factors read their incident indices. -/
  table : layout.Tables R

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R : Type*} [CommSemiring R]

/-- Tensor on the surviving external connections. -/
noncomputable def Pack.tensor (p : Pack D P bits R) := p.layout.value p.table

/-- Local data supplied by a grouped shortening at a particular pack. -/
structure Replacement (p : Pack D P bits R) where
  /-- Cables selected by public geometry and previous choices. -/
  cables : Finset p.layout.Edge
  /-- Number of joint profiles of the matched bundles. -/
  count : ℕ
  /-- Wiring of each profile between the retained endpoint slots. -/
  profile : Fin count → Network D (p.layout.CutPorts cables) (p.layout.cutWidths cables)
  /-- Local tables in the profile wiring, including selector constraints. -/
  entry : ∀ i, (profile i).Tables R
  /-- The grouped identity on all exposed strings before attaching exterior factors. -/
  joint : ∀ s, p.layout.cutEquality cables s = ∑ i, (profile i).value (entry i) s

/-- The pack obtained by actual cable removal and insertion of a profile network. -/
noncomputable def Replacement.branch {p : Pack D P bits R} (r : Replacement p)
    (i : Fin r.count) : Pack D P bits R where
  layout := (p.layout.cut r.cables).sew (r.profile i)
  table := (p.layout.cut r.cables).sewTables (r.profile i)
    (p.layout.cutTables r.cables p.table) (r.entry i)

/-- A replacement preserves the tensor as an ordinary finite sum. -/
theorem Replacement.sum_branches {p : Pack D P bits R} (r : Replacement p) (x : Ports bits) :
    p.tensor x = ∑ i, (r.branch i).tensor x :=
  p.layout.value_replace r.cables p.table r.profile r.entry r.joint x

/-- A finite tree of adaptive replacements, indexed by the current pack.
Each successor's wiring can depend on the complete profile path leading to it. -/
inductive History : Pack D P bits R → Type _ where
  /-- Stop with the current concrete network. -/
  | stop (p : Pack D P bits R) : History p
  /-- Apply an exact change of representation, such as splitting a cable into
  ordered intervals, without adding a choice to the public path. -/
  | refinePack {p q : Pack D P bits R} (eq : ∀ x, p.tensor x = q.tensor x)
      (next : History q) : History p
  /-- Perform a replacement and continue independently along every profile branch. -/
  | step {p : Pack D P bits R} (r : Replacement p)
      (next : ∀ i : Fin r.count, History (r.branch i)) : History p

/-- One output network per full profile path, retaining multiplicities. -/
noncomputable def History.outputs {p : Pack D P bits R} : History p → List (Pack D P bits R)
  | .stop q => [q]
  | .refinePack _ next => next.outputs
  | .step r next => (List.ofFn (fun i : Fin r.count => (next i).outputs)).flatten

/-- The tensor of a finite pack equals the ordinary sum of the tensors of
its output packs, even when the replacement at a successor cuts selector
cables introduced along its own profile path. -/
theorem History.sum_outputs {p : Pack D P bits R} (history : History p) (x : Ports bits) :
    p.tensor x = (history.outputs.map (fun q => q.tensor x)).sum := by
  induction history with
  | stop q => simp [outputs]
  | refinePack eq _ ih => exact (eq x).trans ih
  | step r next ih =>
    rw [r.sum_branches x]
    simp only [outputs, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => ih i

end Shortening

end BorderVNP
end Computability
end OAI
end
