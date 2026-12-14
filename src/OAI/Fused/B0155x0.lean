-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0131x3
import OAI.Fused.B0135
import OAI.Fused.B0130x5
import OAI.Fused.B0022
import OAI.Computability.BorderVNP.BranchSpecializationClosure
import OAI.Fused.B0129x6
import OAI.Computability.BorderVNP.BranchNonsingularFiber
import OAI.Computability.BorderVNP.BranchPoleEliminant
import OAI.Fused.B0032
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.Fused.B0060x3
import OAI.Computability.BorderVNP.BranchCurveParameterCoefficients

-- SOURCE OAI.Computability.BorderVNP.PackedBankBox
section
/-! # Sparse records for the repeated paid-term tensor

Every junction of a fixed paid term has one private directory entry. The local
public list stages each incident lane with one strided equality and invokes the
directory entry at all occurrences with a single box record. The reported
positions are addresses of the actual table entries of the shortening identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse
open scoped Classical

variable {D m j : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Canonical enumeration of the distinct local addresses, including zero-valued rows. -/
noncomputable def entryID (t : e.Entry) : Fin (Fintype.card e.Entry) := Fintype.equivFin e.Entry t

/-- Tag an actual table read with its position in the full gadget directory. -/
def ids (position : e.Entry → ℕ) (a : Fin e.count) : (e.net a).Tables ℕ :=
  fun v z x => position ⟨a,v,z,x⟩

variable (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- The number of one-copy lanes at this site. -/
noncomputable abbrev arity := ∑ r, widths (e.net a) v r

/-- One-copy private factor with a fixed position ID for every possible bit row. -/
noncomputable def tableFactor : Factor :=
  factor (e.net a) (ids e position a) v (laneOrder (e.net a) v) Fin.val

/-- All public rows of one repeated internal site, followed by its one private box invocation. -/
noncomputable def siteDirectory (copies : ℕ) : Directory :=
  let d := arity e a v
  let b := copies*d
  ⟨[[tableFactor e position a v]],
    stageRecords copies b (src (widths (e.net a) v) copies) ++ [.box 0 b copies d], []⟩

/-- A fixed number of records, independently of the histogram count. -/
theorem recordCount (copies : ℕ) :
    (siteDirectory e position a v copies).records.length = arity e a v + 1 := by
  simp [siteDirectory,stageRecords_length]

private theorem records_valid_iff (copies : ℕ) (bank : ℕ → Bool) :
    (∀ r ∈ (siteDirectory e position a v copies).records,
      r.Valid (siteDirectory e position a v copies).boxes bank) ↔
    ∀ r ∈ stageRecords copies (copies*arity e a v) (src (widths (e.net a) v) copies),
      r.Valid (siteDirectory e position a v copies).boxes bank := by
  simp only [siteDirectory,List.mem_append,List.mem_singleton]
  constructor
  · exact fun h r hr => h r (Or.inl hr)
  · intro h r hr
    rcases hr with hr | rfl
    · exact h r hr
    · simp [Record.Valid]

private theorem terminalBound (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by
  obtain ⟨i,b⟩ := u
  cases b <;> simp [antipodalPosition]

/-- Actual incident bits at this site in the physical paid profile's cable assignment. -/
noncomputable def data (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    Fin (p a) → Fin (arity e a v) → Bool :=
  fun i k => bankLanes e.net antipodalPosition terminalBound p y a v i
    ((laneOrder (e.net a) v).symm k)

/-- The two consecutive regions of the canonical assignment, one cable-major and one copy-major. -/
noncomputable def siteBank (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) : ℕ → Bool :=
  let w := widths (e.net a) v
  stageBank (copies := p a) (inputBank w (data e a v p y)) (p a*arity e a v) (src w (p a))

/-- The physical incident data have exactly one extension across the two allocated regions. -/
theorem valid_unique (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    let dir := siteDirectory e position a v (p a)
    let w := widths (e.net a) v
    (∀ r ∈ dir.records, r.Valid dir.boxes (siteBank e a v p y)) ∧
    ∀ bank, (∀ (i : Fin (p a)) (k : Fin (arity e a v)),
        bank ((src w (p a) k).atBit i.val 0) = data e a v p y i k) →
      (∀ r ∈ dir.records, r.Valid dir.boxes bank) →
      ∀ t < (p a*arity e a v) + (p a*arity e a v), bank t = siteBank e a v p y t := by
  dsimp only
  let w := widths (e.net a) v
  let old := inputBank w (data e a v p y)
  let base := p a * arity e a v
  let dir := siteDirectory e position a v (p a)
  have hs := stageBank_valid old base (src w (p a)) (fun i k => src_lt w i k) dir.boxes
  refine ⟨(records_valid_iff e position a v (p a) _).2 hs.2, fun bank hbits hrows => ?_⟩
  apply stageBank_unique old bank base (src w (p a)) (fun i k => src_lt w i k) _ dir.boxes
  · exact (records_valid_iff e position a v (p a) _).1 hrows
  · intro t ht
    obtain ⟨i,k,rfl⟩ := src_cover w ht
    exact (hbits i k).trans (inputBank_read w _ i k).symm

private theorem visits (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences =
      List.ofFn (fun i : Fin copies => (⟨tableFactor e position a v,
        copies * arity e a v + i.val * arity e a v,i.val⟩ : Occurrence)) := by
  simp only [Directory.occurrences, siteDirectory, List.flatMap_append]
  rw [show (stageRecords copies (copies * arity e a v) (src (widths (e.net a) v) copies)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.getD_cons_zero,
    List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The selected actual table address for one occurrence of the internal site. -/
noncomputable def selectedEntry (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment)
    (i : Fin (p a)) : e.Entry :=
  let lanes := bankLanes e.net antipodalPosition terminalBound p y a v i
  ⟨a,v,(fun u l => lanes (.inl ⟨u,l⟩)),(fun u l => lanes (.inr ⟨u,l⟩))⟩

/-- All observations of the staged directory are exactly the selected shortening-table IDs. -/
theorem observations (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    (siteDirectory e position a v (p a)).observations (siteBank e a v p y) =
      some (List.ofFn fun i => (false,some (position (selectedEntry e a v p y i)))) := by
  rw [Directory.observations,visits,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  let result (i : Fin (p a)) := (false,some (position (selectedEntry e a v p y i)))
  have h (i : Fin (p a)) : (tableFactor e position a v).observe (siteBank e a v p y)
        (p a * arity e a v + i.val * arity e a v) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    change stageBank (copies := p a) _ _ _
      (p a * arity e a v + i.val * arity e a v + ((laneOrder (e.net a) v) l).val) = _
    rw [Nat.add_assoc]
    simp only [stageBank, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left, packedBank_read,inputBank_read,data,Equiv.symm_apply_apply]
  change (List.finRange (p a)).mapM (fun i => (tableFactor e position a v).observe
    (siteBank e a v p y) (p a * arity e a v + i.val * arity e a v) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

/-- Evaluating those entry IDs gives the exact field-valued physical junction table. -/
theorem profile_read (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).read (e.profileTables j p first) y x (.inr (.inr ⟨a,v⟩)) =
      ∏ i : Fin (p a), e.entry (selectedEntry e a v p y i) := rfl

/-- Per-site allocated bit count and privately expanded box visits, with no replication
of one-copy metadata. -/
theorem expandedCount (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences.length +
      ((copies*arity e a v) + (copies*arity e a v)) = copies * (1 + 2*arity e a v) := by
  rw [visits,List.length_ofFn]
  ring

end Packing.PaidBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchCheckPacked
section
/-! # Executable packed parse-block validation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {m g n : ℕ}

/-- Decode each fixed-width record and reject the entire block on a range or padding failure. -/
def unpackRows (m g n : ℕ) : List Fields → Option (List (GrammarLabel (Fin m × Bool) (Fin g) n))
  | [] => some []
  | a :: as => match unpack m g n a, unpackRows m g n as with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- A decoded block recovers exactly the raw records, including every unused field. -/
theorem unpackRows_eq_some_iff {raw : List Fields}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    unpackRows m g n raw = some rs ↔ raw = rs.map pack := by
  induction raw generalizing rs with
  | nil => cases rs <;> simp [unpackRows]
  | cons a as ih =>
    cases h : unpack m g n a with
    | none =>
      cases rs with
      | nil => simp [unpackRows, h]
      | cons t ts =>
        have ne : a ≠ pack t := fun he => by rw [he, unpack_pack] at h; contradiction
        simp [unpackRows, h, ne]
    | some t =>
      have ha := (unpack_eq_some_iff.mp h).symm
      cases ht : unpackRows m g n as with
      | none =>
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          have ne : as ≠ vs.map pack := fun he => by rw [ih.mpr he] at ht; contradiction
          simp [unpackRows, h, ht, ne]
      | some ts =>
        have he := (ih.mp ht).symm
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          simp only [unpackRows, h, ht, List.map_cons,
            Option.some.injEq, List.cons.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨ha.symm, he.symm⟩
          · rintro ⟨hav, has⟩
            exact ⟨Option.some.inj (h.symm.trans (unpack_eq_some_iff.mpr hav)),
              Option.some.inj (ht.symm.trans (ih.mpr has))⟩

/-- Validate a guessed block, with all field, interval, address and root checks. -/
def checkPacked (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) : Bool :=
  (unpackRows m g n raw).any (check d h)

/-- Acceptance is exactly the existence of a valid parse block with these raw records. -/
theorem checkPacked_iff (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) :
    checkPacked m d h raw = true ↔
      ∃ rs : List (GrammarLabel (Fin m × Bool) (Fin g) n), raw = rs.map pack ∧ Valid d h rs := by
  rw [checkPacked, Option.any_eq_true]
  simp only [unpackRows_eq_some_iff, check_iff_valid]

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchChildValidity
section
/-! # Finite-index interface for the batched child lookups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n J : ℕ}

/-- An addressed read of a finite table succeeds precisely when a physical row with the
given index and label exists. This includes rejection beyond the last row. -/
theorem rootAt_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u k : ℕ) (h : H) :
    RootAt (List.ofFn rs) u k h ↔
      ∃ t : Fin J, t.val = u ∧ depth (rs t) = k ∧ state (rs t) = h := by
  constructor
  · rintro ⟨a, ha, hd, hs⟩
    obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp ha
    let t : Fin J := ⟨u, by simpa using hu⟩
    have he' : rs t = a := by simpa only [List.getElem_ofFn] using he
    exact ⟨t, rfl, he' ▸ hd, he' ▸ hs⟩
  · rintro ⟨t, rfl, hd, hs⟩
    refine ⟨rs t, ?_, hd, hs⟩
    exact List.getElem?_eq_some_iff.mpr ⟨by simp, by simp⟩

private theorem local_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u : Fin J) :
    Local (List.ofFn rs) u.val (rs u) ↔ u.val+2*depth (rs u) < J ∧
      ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin J, t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  rcases hr : rs u with v | ⟨d,h,b,i,j⟩ <;>
    simp only [Local, List.length_ofFn, childRequests, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, and_true, forall_eq_or_imp, forall_eq, rootAt_ofFn_iff]
  simp

/-- The abstract preorder verifier on a fixed-length physical block is equivalent to the
pointwise format/interval/root checks and the batched lookup relation. -/
theorem valid_ofFn_iff (d : Fin n) (h : H) (rs : Fin (2*d.val+1) → GrammarLabel V H n) :
    Valid d h (List.ofFn rs) ↔
      (∀ u : Fin (2*d.val+1), u.val + 2*depth (rs u) < 2*d.val+1 ∧
        (u.val = 0 → depth (rs u) = d.val ∧ state (rs u) = h)) ∧
      ∀ u : Fin (2*d.val+1), ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin (2*d.val+1), t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  have hlocal : (∀ u r, (List.ofFn rs)[u]? = some r → Local (List.ofFn rs) u r) ↔
      ∀ u : Fin (2*d.val+1), Local (List.ofFn rs) u.val (rs u) := by
    constructor
    · intro all u
      exact all _ _ (List.getElem?_eq_some_iff.mpr
        ⟨by simpa only [List.length_ofFn] using u.isLt, by simp only [List.getElem_ofFn]⟩)
    · intro all u r hr
      obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp hr
      let i : Fin (2*d.val+1) := ⟨u, by simpa using hu⟩
      have hi : rs i = r := by simpa only [List.getElem_ofFn] using he
      exact hi ▸ all i
  simp only [Valid, List.length_ofFn, true_and, hlocal, rootAt_ofFn_iff, local_ofFn_iff]
  constructor
  · rintro ⟨⟨root, hroot, hd, hs⟩, all⟩
    refine ⟨fun u => ⟨(all u).1, fun hu => ?_⟩, fun u => (all u).2⟩
    have he : u = root := Fin.ext (hu.trans hroot.symm)
    exact he ▸ ⟨hd, hs⟩
  · rintro ⟨rows, children⟩
    let z : Fin (2*d.val+1) := ⟨0, Nat.succ_pos _⟩
    exact ⟨⟨z, rfl, (rows z).2 rfl⟩, fun u => ⟨(rows u).1, children u⟩⟩

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchBitsQuery
section
/-! # Bijection of bit assignments with the parses counted by a coefficient query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {m g n : ℕ}

/-- Decode each fixed-size record in a guessed list. A malformed record rejects the entire
list. -/
def readBlock (m g n : ℕ) (bs : List (BitSlot (recordWidth m g n) → Bool)) :
    Option (List (GrammarLabel (Fin m × Bool) (Fin g) n)) :=
  bs.mapM (fun b => unpack m g n (fieldsOfBits b))

/-- Successful word decoding permits precisely the canonical bit encodings, slot by slot. -/
theorem readBlock_eq_some_iff {bs : List (BitSlot (recordWidth m g n) → Bool)}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    readBlock m g n bs = some rs ↔ bs = rs.map packBits := by
  induction bs generalizing rs with
  | nil => cases rs <;> simp [readBlock]
  | cons b bs ih =>
    rw [readBlock, List.mapM_cons]
    change ((unpack m g n (fieldsOfBits b)).bind (fun t =>
      (readBlock m g n bs).bind (fun ts => some (t :: ts)))) = some rs ↔ _
    simp only [Option.bind_eq_some_iff, unpack_bits_iff, ih, Option.some.injEq]
    constructor
    · rintro ⟨t, rfl, ts, rfl, rfl⟩
      rfl
    · cases rs with
      | nil => simp
      | cons t ts =>
        rintro he
        obtain ⟨hb, hbs⟩ := List.cons.inj he
        exact ⟨t, hb, ts, hbs, rfl⟩

/-- The complete test on a fixed-length block of bit guesses. The same dummy-padded
multiset comparison is used for all tree shapes. -/
def CheckedBits (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) : Prop :=
  ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
    Matches d (fun i => (i,x i)) rs

/-- The raw bits in the physical slot of an ordered tree. -/
def treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool :=
  fun i => packBits ((encode d h p)[i.val]'((encode_length d h p).symm ▸ i.isLt))

/-- As a list the guessed block has exactly the bits of the preorder records. -/
theorem ofFn_treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    List.ofFn (treeBits d h p) = (encode d h p).map packBits := by
  apply List.ext_getElem
  · simp [encode_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, treeBits]

/-- Guessing all `(2d−1)(2+6w)` node bits and enforcing the local and padded-leaf checks
counts each parse choice exactly once, including in positive characteristic. Here the
degree is one more than the layer `d.val`. -/
noncomputable def queryBitsEquiv (d : Fin n) (h : Fin g) (x : Fin m → Bool) :
    ParseChoice (Fin g) d x ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} := by
  classical
  let f (a : ParseChoice (Fin g) d x) :
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} :=
    ⟨treeBits d h a.1, encode d h a.1, readBlock_eq_some_iff.mpr (ofFn_treeBits d h a.1),
      (queryEquiv d h x a).property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    apply (queryEquiv d h x).injective
    apply Subtype.ext
    have he : treeBits d h a.1 = treeBits d h b.1 := congrArg Subtype.val e
    have hl : List.ofFn (treeBits d h a.1) = List.ofFn (treeBits d h b.1) := congrArg _ he
    rw [ofFn_treeBits, ofFn_treeBits] at hl
    exact Option.some.inj ((readBlock_eq_some_iff.mpr rfl).symm.trans (readBlock_eq_some_iff.mpr hl))
  · rintro ⟨bs, rs, hread, hvalid, hmatch⟩
    obtain ⟨a, ha⟩ := (queryEquiv d h x).surjective ⟨rs, hvalid, hmatch⟩
    have he : encode d h a.1 = rs := congrArg Subtype.val ha
    refine ⟨a, Subtype.ext ?_⟩
    apply List.ofFn_injective
    change List.ofFn (treeBits d h a.1) = List.ofFn bs
    rw [ofFn_treeBits, he, readBlock_eq_some_iff.mp hread]

/-- The forward map in the bit-level bijection is the preorder bit array. -/
theorem queryBitsEquiv_apply (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (p : ParseChoice (Fin g) d x) : (queryBitsEquiv d h x p).val = treeBits d h p.1 := rfl

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchBitSum
section
/-! # Lemma 2.3's weighted contraction over the actual guessed record bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords
open scoped Classical

variable {m g n r : ℕ}

/-- The bit-guess domain for `r` fixed-size blocks, before imposing any range, child,
or leaf constraints. -/
abbrev Guess (m g n r : ℕ) (d : Fin n) :=
  Fin r → Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool

/-- All the range, structure, and leaf conditions at once. -/
def Accepted (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) (bs : Guess m g n r d) : Prop :=
  ∀ i, CheckedBits d h (x i) (bs i)

/-- Count uses of one parameter by comparing its canonical record bits with the guessed
record at every slot. Sorting the same keys and counting each run yields this count. -/
noncomputable def uses (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) : ℕ :=
  ∑ i, (List.ofFn (bs i)).count (packBits t)

private theorem count_packed (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n))
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    (rs.map packBits).count (packBits t) = (rs.map (fun z => Finsupp.single z (1 : ℕ))).sum t := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
      List.count_cons, beq_iff_eq, packBits_injective.eq_iff]
    omega

/-- The count obtained from the raw record bits agrees with the grammar's occurrence
histogram for every tuple of accepted parses. -/
theorem uses_treeBits (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice (Fin g) d (x i)) (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d (fun i => treeBits d h (p i).1) t = counts d h x p t := by
  rw [uses, counts, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofFn_treeBits, count_packed, encode_histogram]

/-- A guessed batch is weighted by at most one unary polynomial factor for every
parameter and bit position in its total occurrence count. -/
noncomputable def bitWeight (d : Fin n) (bs : Guess m g n r d) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r*(2*d.val+1)+1)),
    if (uses d bs t).testBit j.val then X t ^ (2^j.val) else 1

/-- Contracting all raw record bits, rejecting malformed guesses and applying the unary
count-bit factors, gives exactly the product of the queried coefficients over the integers. -/
theorem product_eq_bit_sum (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
  let e : (∀ i, ParseChoice (Fin g) d (x i)) ≃ {bs // Accepted d h x bs} :=
    (Equiv.piCongrRight fun i => queryBitsEquiv d h (x i)).trans Equiv.subtypePiEquivPi.symm
  rw [product_eq_binary_weights]
  calc
    _ = ∑ p, bitWeight d (e p).val := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change _ = bitWeight d (fun i => treeBits d h (p i).1)
      simp only [bitWeight, uses_treeBits d h x p]
    _ = ∑ bs : {bs // Accepted d h x bs}, bitWeight d bs.val :=
      e.sum_comp (fun bs => bitWeight d bs.val)
    _ = ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp

end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchBitCounts
section
/-! # Identifying the sorted-key counts with the raw bit contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchCounts
open scoped Classical

variable {m g n r k : ℕ}

private theorem count_ofFn_sum {A : Type*} [DecidableEq A] {N : ℕ} (v : Fin N → A) (a : A) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- Flattening all the block and slot addresses gives precisely the multiplicity used
by the end-marker count. The sort key may use any injective numbering of the table labels. -/
theorem uses_eq_useCount (d : Fin n) (bs : Guess m g n r d)
    (records : Fin r × Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hbits : ∀ i j, bs i j = packBits (records (i,j)))
    (key : GrammarLabel (Fin m × Bool) (Fin g) n ↪ Fin k)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d bs t = useCount (key ∘ records) (key t) := by
  simp only [uses, useCount, Finset.card_filter, Fintype.sum_prod_type, count_ofFn_sum,
    hbits, packBits_injective.eq_iff, Function.comp_apply, key.injective.eq_iff]

end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationParse
section
/-!
# Specialization of the actual universal parse table

A border circuit for an integral input polynomial puts its entire degree-component
vector in the closure of the table image over the algebraic closure of the ground
field. The degrees and binary coefficient heights needed in Section 9 come from
the integral parse counts of Section 2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP BranchSpecialization

/-- Polynomial bound on the binary logarithm of the integral coordinate norm in
the table of degree `k + 1`, with `v` variables and gate budget `s`. -/
def tableHeightExponent (v k s : ℕ) : ℕ :=
  2 * k + (v + s + 1) * (2 * k) + v * (k + 1)

/-- Every entry of the universal coefficient map has parameter degree at most
twice the output degree minus one. -/
theorem table_degree_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    (table V k s e).totalDegree ≤ 2 * k + 1 :=
  coordinate_degree (Fin.last k) (0 : State V s) e.val

/-- The binary coefficient height bound follows from counting all ordered parses,
including the terms of the table for monomials with repeated variables. -/
theorem table_norm_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    coefficientNorm (table V k s e) ≤ 2 ^ tableHeightExponent (Fintype.card V) k s := by
  have h := coordinate_norm_le (Fin.last k) (0 : State V s) e.val
  rw [← intCast_coefficientNorm] at h
  have h' : coefficientNorm (table V k s e) ≤
      4 ^ k * (Fintype.card V + s + 1) ^ (2 * k) * Fintype.card V ^ (k + 1) := by
    simpa only [table, State, Fintype.card_fin, Fin.val_last] using Int.ofNat_le.mp h
  calc
    _ ≤ _ := h'
    _ ≤ 4 ^ k * (2 ^ (Fintype.card V + s + 1)) ^ (2 * k) *
          (2 ^ Fintype.card V) ^ (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _))
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
    _ = _ := by simp only [tableHeightExponent, pow_add, pow_mul]; norm_num

/-- A geometric border circuit over any ground field gives the image-closure
hypothesis of Section 9 with the integral coefficient vector of the input. -/
theorem tableClosure_of_borderApprox_int {F V : Type*} [Field F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s : ℕ)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k + 1) p ∈ imageClosure
      (polynomialImage (fun i => map (Int.castRingHom (AlgebraicClosure F)) (table V k s i))) := by
  have hc : (algebraMap F (AlgebraicClosure F)).comp (Int.castRingHom F) =
      Int.castRingHom (AlgebraicClosure F) := Subsingleton.elim _ _
  rw [BorderApprox, map_map, hc] at hp
  have h := geometricApprox_mem_tableClosure V hp
  simpa only [polynomialImage, coeffVector_map, eval_map] using h

/-- Explicit binary exponent for a prime preserving the universal table closure,
including an exclusion integer with `e`-bit absolute value. -/
noncomputable def tablePrimeExponent (V : Type*) [Fintype V] (k s e : ℕ) : ℕ :=
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  let d := 2 * k + 1
  primeExponent h d (separatingDegree h d) (tableHeightExponent (Fintype.card V) k s) e

/-- With a characteristic-zero border circuit, the entire reduced degree-component
vector lies in the image closure of the universal table at a prime avoiding the
fixed bad denominators. The same prime works for every infinite extension. -/
theorem exists_prime_preserving_tableClosure {F V : Type*} [Field F] [CharZero F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s e : ℕ) (z : ℤ) (hz : z ≠ 0) (he : z.natAbs ≤ 2 ^ e)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    ∃ t : ℕ, t.Prime ∧ t ≤ 2 ^ tablePrimeExponent V k s e ∧ ¬ (t : ℤ) ∣ z ∧
      ∀ (K : Type*) [Field K] [CharP K t] [Infinite K],
        Int.castRingHom K ∘ coeffVector (k + 1) p ∈ imageClosure (polynomialImage
          (fun i => map (Int.castRingHom K) (table V k s i))) :=
  exists_prime_preserving_imageClosure (E := AlgebraicClosure F) (table V k s)
    (coeffVector (k + 1) p) _ _ e z hz he (table_degree_le V k s) (table_norm_le V k s)
    (tableClosure_of_borderApprox_int p k s hp)

/-- The prime has polynomial bit length in the Section 9 parameter whenever
the number of variables, output degree, gate budget and exclusion bit length
are polynomially bounded in that parameter. -/
theorem polynomiallyBounded_tablePrimeExponent {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {k s e : ℕ → ℕ} (hv : PolynomiallyBounded fun n => Fintype.card (V n))
    (hk : PolynomiallyBounded k) (hs : PolynomiallyBounded s) (he : PolynomiallyBounded e) :
    PolynomiallyBounded fun n => tablePrimeExponent (V n) (k n) (s n) (e n) := by
  have ht := (hv.add hs).add (.const 1)
  have hh := ((ht.mul hv).add (((hk.add (.const 1)).pow 2).mul (ht.pow 3))).of_le
    (fun n => parameter_count_le (V n) (k n) (s n))
  have h2 := (PolynomiallyBounded.const 2).mul hk
  have hd := h2.add (.const 1)
  have hb := (h2.add (ht.mul h2)).add (hv.mul (hk.add (.const 1)))
  exact polynomiallyBounded_perron_primeExponent hh hd.clog hb.clog he.clog

/-- A single polynomial bounds the prime bit length for all parse tables whose
individual numeric parameters are at most `M`. The table may be chosen
nonuniformly, and the sizes `M` need not run through all natural numbers. -/
theorem exists_uniform_tablePrimeExponent_bound :
    ∃ A C : ℕ, ∀ (V : Type*) [Fintype V] (k s e M : ℕ),
      Fintype.card V ≤ M → k ≤ M → s ≤ M → e ≤ M → tablePrimeExponent V k s e ≤ A * (M + 1) ^ C := by
  let states (M : ℕ) := M + M + 1
  let count (M : ℕ) := states M * M + (M + 1) ^ 2 * states M ^ 3
  let degree (M : ℕ) := 2 * M + 1
  let cost (M : ℕ) := primeExponent (count M) (degree M) (separatingDegree (count M) (degree M))
    (tableHeightExponent M M M) M
  have hi := PolynomiallyBounded.id
  have hs := (hi.add hi).add (.const 1)
  have hh := (hs.mul hi).add (((hi.add (.const 1)).pow 2).mul (hs.pow 3))
  have ht := (PolynomiallyBounded.const 2).mul hi
  have hcost : PolynomiallyBounded cost := polynomiallyBounded_perron_primeExponent hh
    (ht.add (.const 1)).clog ((ht.add (hs.mul ht)).add (hi.mul (hi.add (.const 1)))).clog hi.clog
  obtain ⟨A, C, hAC⟩ := hcost.exists_global_bound
  refine ⟨A, C, fun V _ k s e M hv hk hs he => LE.le.trans ?_ (hAC M)⟩
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  have hcard : h ≤ count M := (parameter_count_le V k s).trans (by dsimp [count, states]; gcongr)
  have hdeg : 2 * k + 1 ≤ degree M := by dsimp [degree]; omega
  have hsep : separatingDegree h (2 * k + 1) ≤ separatingDegree (count M) (degree M) := by
    dsimp [separatingDegree, RadicalCertificate.perronSimplexBound, RadicalCertificate.perronRadius]
    gcongr
    omega
  have hheight : tableHeightExponent (Fintype.card V) k s ≤ tableHeightExponent M M M := by
    dsimp [tableHeightExponent]
    gcongr
  change primeExponent h (2 * k + 1) (separatingDegree h (2 * k + 1)) _ _ ≤ _
  dsimp only [cost, primeExponent]
  gcongr

end ParseTable

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleRatioEliminant
section
/-! # A bounded eliminant for a rational function on a finite parameter fiber

Apply the Macaulay minor to the equations obtained by adjoining the inverse of
the denominator. The bidegree bound is uniform in the number of fiber equations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem defined_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  obtain ⟨Q, hQ, hW, ht, he⟩ := generic_fiber_eliminant φ (ratioSystem g A B) (by omega : 3 ≤ d+1)
    (ratioSystem_totalDegree_le g A B hg hA hB) (ratioSystem_Wdegree_le g A B)
    (ratioSystem_tdegree_le g A B hgt hAt hBt) (finite_ratioSystem_parameters_of_domain φ g A B hfin)
  refine ⟨Q, hQ, hW, ht, fun x hx hden => ?_⟩
  obtain ⟨y, hy⟩ := (ratioSystem_solution_iff φ _ g A B).2 ⟨x, hx, hden, rfl⟩
  exact he _ y hy

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem finite_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  exact defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
    (hfin.subset fun _ h => h.1)

/-- A bounded eliminant when every point where the ratio is defined is a simple root.
Singular components of the cleared equations can have arbitrary dimension. -/
theorem nonsingular_fiber_ratio_eliminant {K L : Type*} [Field K] [Field L] [IsAlgClosed L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
      (Matrix.of fun i j => eval₂ φ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  apply defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
  apply (finite_nonsingular_roots (fun i => map φ (g i))).subset
  intro x hx
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [← eval₂_eq_eval_map] using hx.1 i
  · simpa only [pderiv_map, ← eval₂_eq_eval_map] using hsimple x hx.1 hx.2

/-- The equation produced over the geometric fiber holds in the arithmetic function
field itself, by injectivity of its embedding in the algebraic closure. -/
theorem nonsingular_fiber_ratio_eliminant_over_field {K L : Type*} [Field K] [Field L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
      ∀ x : Fin h → AlgebraicClosure L, (∀ i, eval₂ ψ x (g i) = 0) → eval₂ ψ x B ≠ 0 →
        (Matrix.of fun i j => eval₂ ψ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  let incl := algebraMap L (AlgebraicClosure L)
  obtain ⟨Q, hQ, hW, ht, hr⟩ := nonsingular_fiber_ratio_eliminant (incl.comp φ)
    g A B hd hg hA hB hgt hAt hBt hsimple
  refine ⟨Q, hQ, hW, ht, fun x hx hb => incl.injective ?_⟩
  have he (p : MvPolynomial (Fin h) (Polynomial K)) :
      eval₂ (incl.comp φ) (incl ∘ x) p = incl (eval₂ φ x p) :=
    (eval₂_comp_left incl φ x p).symm
  have hr' := hr (incl ∘ x) (fun i => (he _).trans ((congrArg incl (hx i)).trans (map_zero _)))
    (by rw [he]; exact (map_ne_zero_iff _ incl.injective).2 hb)
  rwa [Polynomial.hom_eval₂, map_div₀, ← he, ← he, map_zero]

/-- A polynomial exponent bounds the value-degree cutoff when the input degree has
at most `b+1` bits. The extra variable is the inverse of the denominator. -/
theorem ratioEliminant_width_le {h d b : ℕ} (hd : d ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) ≤ 2 ^ (((b+2) * (4*(h+3)) + 2) * (h+1)) := by
  let k := 4 * (h+3)
  have h₁ : d+1 ≤ 2 ^ (b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  have h₂ : 2*(d+1) ≤ 2 ^ (b+2) := by rw [pow_succ' 2 (b+1)]; omega
  have hm : (2*(d+1))^k ≤ 2 ^ ((b+2)*k) := by
    rw [pow_mul 2 (b+2) k]
    exact Nat.pow_le_pow_left h₂ _
  have hn : d+1 ≤ 2 ^ ((b+2)*k) := by
    have hpos : 1 ≤ k := by dsimp [k]; omega
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hpos]))
  have hbase : (2*(d+1))^k + (d+1) + 1 ≤ 2 ^ ((b+2)*k + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos ((b+2)*k)
    omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left hbase _

/-- The parameter-degree cutoff also has polynomial bit length, including the input
parameter degree factor in the Macaulay determinant. -/
theorem ratioEliminant_parameterDegree_le {h d e b : ℕ} (hd : d ≤ 2 ^ b) (he : e ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) * e ≤ 2 ^ ((((b+2) * (4*(h+3)) + 2) * (h+1)) + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul (ratioEliminant_width_le hd) he

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchCurveBoxEliminants
section
/-! # Bounded eliminants for all the coordinate functions and box tests

The denominator always contains the Jacobian. Its nonvanishing removes the
singular components before elimination. Coordinate eliminants use `xᵢJ/J`,
and box eliminants use the explicitly cleared `tʲxᵅ/J`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E L : Type*} [Field E] [Field L] {h : ℕ}

private theorem chart_ratio_eliminant (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (A U : MvPolynomial (Option (Fin h)) E)
    (d : ℕ) (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : (U * boxJacobian g).totalDegree ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hden : eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (U * boxJacobian g) ≠ 0) :
    let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x)
    ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (v A / v (U * boxJacobian g)) = 0 := by
  let T := optionEquivRight E (Fin h)
  let B := U * boxJacobian g
  let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
  have simple (y : Fin h → AlgebraicClosure L) (hy : eval₂ ψ y (T B) ≠ 0) :
      (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))).det ≠ 0 := by
    let v := eval₂Hom (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y)
    have hden' : v (U * boxJacobian g) ≠ 0 :=
      fun hz => hy ((eval_parameter_coefficients ψ y B).trans hz)
    rw [map_mul, eval_boxJacobian] at hden'
    have e : (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))) =
        chartJacobian (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y) g := by
      ext i j
      rw [Matrix.of_apply, parameter_pderiv, eval_parameter_coefficients]
      rfl
    rw [e]
    exact right_ne_zero_of_mul hden'
  obtain ⟨Q, hQ, hW, hD, ha⟩ := nonsingular_fiber_ratio_eliminant_over_field φ (fun i => T (g i))
    (T A) (T B) hd (fun i => (parameter_totalDegree_le _).trans (hg i))
    ((parameter_totalDegree_le A).trans hA) ((parameter_totalDegree_le B).trans hB)
    (fun i m => (parameter_coeff_natDegree_le _ m).trans (hg i))
    (fun m => (parameter_coeff_natDegree_le A m).trans hA)
    (fun m => (parameter_coeff_natDegree_le B m).trans hB) (fun y _ => simple y)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  have hAx := ha x (fun i => (eval_parameter_coefficients φ x (g i)).trans (hx i))
    (fun e => hden ((eval_parameter_coefficients φ x B).symm.trans e))
  rwa [eval_parameter_coefficients φ x A, eval_parameter_coefficients φ x B] at hAx

/-- The affine coordinates of a nonsingular solution satisfy bivariate
eliminants with bounded degrees in both the coordinate and the parameter. -/
theorem chart_coordinate_eliminants (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (d : ℕ) (hd : 2 ≤ d)
    (hS : (∑ j, (g j).totalDegree) + 1 ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hJ : eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (boxJacobian g) ≠ 0) :
    ∀ i : Fin h, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (x i) = 0 := by
  intro i
  let A := X (some i) * boxJacobian g
  have hg (j) : (g j).totalDegree ≤ d := (Finset.single_le_sum
    (fun l _ => Nat.zero_le (g l).totalDegree) (Finset.mem_univ j)).trans (Nat.le_succ _ |>.trans hS)
  have hA : A.totalDegree ≤ d := (totalDegree_mul ..).trans (by
    rw [totalDegree_X, Nat.add_comm]
    exact (Nat.add_le_add_right (boxJacobian_degree g) 1).trans hS)
  have hB : (1 * boxJacobian g).totalDegree ≤ d := by
    simpa using (boxJacobian_degree g).trans (Nat.le_succ _ |>.trans hS)
  obtain ⟨Q, hQ, hW, hD, hr⟩ := chart_ratio_eliminant φ g A 1 d hd hg hA hB x hx (by simpa using hJ)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  rwa [one_mul, show A = X (some i) * boxJacobian g from rfl, map_mul, eval₂Hom_X',
    Option.elim_some, mul_div_cancel_right₀ _ hJ] at hr

/-- A uniform degree bound for the cleared coordinate and box quotients. -/
def boxEliminantInputDegree (h H S : ℕ) : ℕ := 2 + H + h * H + S

/-- Coordinate and ratio eliminants at one actual simple root, over the coefficient
field of the equations. Both degree bounds are independent of the chosen root. -/
theorem chart_box_eliminants (φ : Polynomial E →+* L) (t : Lˣ) (ht : φ Polynomial.X = t)
    (x : Fin h → L) (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det ≠ 0) :
    let S := ∑ i, (g i).totalDegree
    let d := boxEliminantInputDegree h H S
    let C := eliminantWidth (h+1) (d+1)
    let J := (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det
    (∀ i : Fin h, ∃ R : Polynomial (Polynomial E), R ≠ 0 ∧ R.natDegree ≤ C ∧ R.eval₂ φ (x i) = 0) ∧
    (∀ e : {a : Exponent (Fin h) // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ C*d) ∧
      Q.eval₂ φ ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) / J) = 0) := by
  let S := ∑ i, (g i).totalDegree
  let d := boxEliminantInputDegree h H S
  let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x)
  have hd : 2 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hS : S + 1 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hg (i) : (g i).totalDegree ≤ d := (Finset.single_le_sum
    (fun j _ => Nat.zero_le (g j).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ S |>.trans hS)
  have hx' : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0 :=
    ht ▸ hx
  have hjv : v (boxJacobian g) ≠ 0 := by
    change eval₂Hom _ _ (boxJacobian g) ≠ 0
    rw [eval_boxJacobian]
    exact hJ
  dsimp only
  constructor
  · intro i
    obtain ⟨Q, hQ, hW, _, hr⟩ := chart_coordinate_eliminants φ g d hd hS x hx' (ht ▸ hjv) i
    exact ⟨Q, hQ, hW, hr⟩
  · intro e
    let U : MvPolynomial (Option (Fin h)) E := X none ^ (-(e.val none)).toNat
    have hA : (boxNumerator (E := E) e.val).totalDegree ≤ d :=
      (boxNumerator_degree _ e.property).trans (by simp only [Fintype.card_fin]; dsimp [d, boxEliminantInputDegree]; omega)
    have hB : (U * boxJacobian g).totalDegree ≤ d := (boxDenominator_degree _ _ e.property).trans (by
      dsimp [d, boxEliminantInputDegree, S]; omega)
    obtain ⟨Q, hQ, _, hD, hr⟩ := chart_ratio_eliminant φ g (boxNumerator e.val) U d hd hg hA hB x hx'
      (by rw [ht, map_mul]; apply mul_ne_zero _ hjv; simp [U])
    refine ⟨Q, hQ, fun k _ => hD k, ?_⟩
    rw [ht] at hr
    exact (eval_boxRatio (φ.comp Polynomial.C) (t : L) x g e.val) ▸ hr

end Branch

end BorderVNP
end Computability
end OAI
end
