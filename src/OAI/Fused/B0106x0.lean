-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0016
import OAI.Fused.B0080x4
import OAI.Fused.B0071x5a
import OAI.Fused.B0022
import OAI.Fused.B0061x1
import OAI.Fused.B0083

-- SOURCE OAI.Computability.BorderVNP.DiagonalPins
section
/-!
# Binary pin fields and padded residue indices

A pin stores one finite-field basis coordinate followed by the Laurent
exponents, all in fixed-width binary fields. Adding the box radius encodes
signed exponents. Extra binary words are rejected by coordinate range tests,
so a program never indexes an array by the entire matrix index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueBox VPVNP.RAMSerialization VPVNP.BurstRAM
open scoped Classical

/-- One binary field encoding each allowed index exactly once. -/
structure PinCodec (I : Type*) (d : ℕ) where
  /-- Canonical pin bits for the index. -/
  encode : I → Fin d → Bool
  /-- Range-check all fields and recover the index, or reject the word. -/
  decode : (Fin d → Bool) → Option I
  /-- Successful words have exactly one canonical representation. -/
  decode_eq_some : ∀ b i, decode b = some i ↔ b = encode i

variable {h β H w : ℕ}

/-- The basis address, shifted time exponent and shifted parameter exponents, in field order. -/
def pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    Fin (h+2) → Word w :=
  let x (k : Option (Fin h)) : Word w :=
    ⟨(i.2.val k + H).toNat, by
      have bound : i.2.val k ≤ H := by cases k with
        | none => exact i.2.property.1.2
        | some j => exact (i.2.property.2 j).2
      omega⟩
  Fin.cons (i.1.castLE hβ) (Fin.cons (x none) fun j => x (some j))

/-- Admissible binary fields for a pin, with nonnegative parameter exponents. -/
def within (β H : ℕ) (a : Fin (h+2) → Word w) : Prop :=
  (a 0).val < β ∧ (a 1).val ≤ 2*H ∧
    ∀ j : Fin h, H ≤ (a j.succ.succ).val ∧ (a j.succ.succ).val ≤ 2*H

private def wordsIndex (a : Fin (h+2) → Word w) (ha : within β H a) : Index (Fin β) (Fin h) H :=
  (⟨(a 0).val, ha.1⟩, ⟨fun k => match k with
    | none => ((a 1).val : ℤ) - H
    | some j => ((a j.succ.succ).val : ℤ) - H, by
      refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
      · change - (H : ℤ) ≤ ((a 1).val : ℤ) - H
        omega
      · change ((a 1).val : ℤ) - H ≤ H
        have := ha.2.1; omega
      · change 0 ≤ ((a j.succ.succ).val : ℤ) - H
        have := (ha.2.2 j).1; omega
      · change ((a j.succ.succ).val : ℤ) - H ≤ H
        have := (ha.2.2 j).2; omega⟩)

private theorem pinWords_valid (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (i : Index (Fin β) (Fin h) H) :
    within β H (pinWords hβ hH i) := by
  refine ⟨by simp [pinWords], ?_, fun j => ?_⟩
  · change (i.2.val none + H).toNat ≤ 2*H
    have := i.2.property.1.2; omega
  · change H ≤ (i.2.val (some j) + H).toNat ∧ (i.2.val (some j) + H).toNat ≤ 2*H
    have := i.2.property.2 j; omega

private theorem wordsIndex_pinWords (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) : wordsIndex (pinWords hβ hH i) (pinWords_valid ..) = i := by
  apply Prod.ext
  · apply Fin.ext; rfl
  · apply Subtype.ext; funext k
    cases k with
    | none =>
      change (((i.2.val none + H).toNat : ℕ) : ℤ) - H = i.2.val none
      have := i.2.property.1.1; omega
    | some j =>
      change (((i.2.val (some j) + H).toNat : ℕ) : ℤ) - H = i.2.val (some j)
      have := (i.2.property.2 j).1; omega

private theorem pinWords_wordsIndex (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (a : Fin (h+2) → Word w) (ha : within β H a) : pinWords hβ hH (wordsIndex a ha) = a := by
  funext j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) j
  · apply Fin.ext; rfl
  · apply Fin.ext; change (((a 1).val : ℤ) - H + H).toNat = (a 1).val; simp
  · apply Fin.ext
    change (((a i.succ.succ).val : ℤ) - H + H).toNat = (a i.succ.succ).val
    simp

/-- Explicit coding used by the live and substituted pins of a numbered
residue chart. Only individual `w`-bit words are decoded. -/
noncomputable def boxPinCodec (h : ℕ) (hβ : β ≤ 2^w) (hH : 2*H < 2^w) :
    PinCodec (Index (Fin β) (Fin h) H) ((h+2)*w) where
  encode i := arrayBits _ _ (pinWords hβ hH i)
  decode b :=
    let a := (arrayBits _ _).symm b
    if ha : within β H a then some (wordsIndex a ha) else none
  decode_eq_some b i := by
    let a := (arrayBits _ _).symm b
    change (if ha : within β H a then some (wordsIndex a ha) else none) = some i ↔ _
    constructor
    · split_ifs with ha
      · intro he
        obtain rfl := Option.some.inj he
        rw [pinWords_wordsIndex]
        exact ((arrayBits _ _).apply_symm_apply _).symm
      · simp
    · rintro rfl
      have he : a = pinWords hβ hH i := (arrayBits _ _).symm_apply_apply _
      have ha : within β H a := he ▸ pinWords_valid hβ hH i
      rw [dite_eq_left ha]
      congr 1
      simpa only [he] using wordsIndex_pinWords hβ hH i

/-- The box codec accepts exactly when its decoded words pass the component range checks. -/
theorem boxPinCodec_decode_isSome_iff (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (b : Fin ((h+2)*w) → Bool) :
    ((boxPinCodec h hβ hH).decode b).isSome = true ↔ within β H ((arrayBits (h+2) w).symm b) := by
  simp only [boxPinCodec]
  split_ifs <;> simp_all

/-- A chosen bit of a chosen pin field is an actual little-endian array bit. -/
theorem boxPinCodec_encode_word_get (hβ : β ≤ 2^w) (hH : 2*H < 2^w)
    (i : Index (Fin β) (Fin h) H) (f : Fin (h+2)) (j : Fin w) :
    (boxPinCodec h hβ hH).encode i (finProdFinEquiv (f,j)) =
      VPVNP.RAMSerialization.wordBits w (pinWords hβ hH i f) j := arrayBits_at ..

/-- Extending a contribution by zero on all rejected binary indices preserves
its finite sum. This includes all extra rows of the padded matrix. -/
theorem PinCodec.sum_decode {I A : Type*} [Fintype I] [AddCommMonoid A] {d : ℕ}
    (codec : PinCodec I d) (f : I → A) :
    ∑ b, (codec.decode b).elim 0 f = ∑ i, f i := by
  have henc (i) := (codec.decode_eq_some (codec.encode i) i).mpr rfl
  let inc : I ↪ (Fin d → Bool) := ⟨codec.encode, fun i j he =>
    Option.some.inj ((henc i).symm.trans (he ▸ henc j))⟩
  calc
    _ = ∑ b ∈ Finset.univ.map inc, (codec.decode b).elim 0 f := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro b _ hb
      cases h : codec.decode b with
      | none => rfl
      | some i =>
        exact (hb (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ((codec.decode_eq_some _ _).mp h).symm⟩)).elim
    _ = _ := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (codec.decode (codec.encode i)).elim 0 f = _
      rw [henc]
      rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEvaluator
section
/-!
# The evaluator with independent substituted and live indices

Section 11 first guesses the substituted index and one assigned network term.
Only after aggregating the team's gadget and parameter counts does it read
one Fourier matrix entry. This module computes the integer path sum of these
choices and proves its reduction is the corresponding column of the matrix.
Unassigned binary index codes contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueFourier Module
open scoped BigOperators Classical

variable {σ β ι Team Gadget E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Fintype Team] [Fintype Gadget] [Field E] [Field K] [Fintype K]
    {p H q b pinBits : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A fully assigned term supplies each individual unary use bit and each
team's count of every fixed gadget position. -/
structure Tally (Team Param Gadget : Type*) (b : ℕ) where
  /-- Selected parameter powers, separated by substituted batch. -/
  powers : Team → Param → Fin b → Bool
  /-- Occurrence counts for gadget entries, including zero-valued entries. -/
  counts : Team → Gadget → ℕ

/-- Sum the parameter exponents across the teams exactly once. -/
noncomputable def Tally.exponents (t : Tally Team σ Gadget b) : σ →₀ ℕ :=
  ∑ team, batchExponent (t.powers team)

/-- Reconstruct the coefficient of a fully assigned term from the scalar subtotals. -/
noncomputable def Tally.coefficient (values : Gadget → E) (t : Tally Team σ Gadget b) : E :=
  ∏ g, values g ^ (∑ team, t.counts team g)

/-- The finite integer evaluation mode for a supplied live pin. Its physical
branches choose the row, assigned term, interpolation grid, and threshold. -/
noncomputable def evaluationMode (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (projection : β → K →ₗ[ZMod p] ZMod p)
    (g : ι → MvPolynomial (Option σ) E) (values : Gadget → E)
    {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (q : ℕ)
    (codec : PinCodec (Index β σ H) pinBits) (h : Index β σ H) : ℤ :=
  ∑ bin, (codec.decode bin).elim 0 (fun i => ∑ path, ∑ guess : EntryChoices σ K p,
    let t := assigned i path
    entryBranch B φ enc projection q g (t.coefficient values) t.exponents i h guess)

/-- For every live pin, reduction of the full evaluation mode is the sum
of the selected entries of the actual substituted row polynomials. The
coordinate advice is independent of all expansion and pin guesses. -/
theorem evaluationMode_reduction (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (g : ι → MvPolynomial (Option σ) E)
    (hq : 0 < q) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
    (values : Gadget → E) {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (codec : PinCodec (Index β σ H) pinBits) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p, ∀ h,
      (evaluationMode B φ enc projection g values assigned q codec h : ZMod p) =
        ∑ i, pinEntry (entryWeight p B H q hq g) i h
          (∑ path, MvPolynomial.monomial (assigned i path).exponents
            ((assigned i path).coefficient values)) := by
  obtain ⟨projection, _, correct⟩ := exists_entry_reader (σ := σ) (ι := ι) B φ enc
  refine ⟨projection, fun h => ?_⟩
  rw [evaluationMode, codec.sum_decode]
  simp only [map_sum, pinEntry_monomial, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun path _ => ?_
  simpa only [Int.cast_sum] using
    (correct H q hq g hwidth ((assigned i path).coefficient values)
      (assigned i path).exponents i h).symm

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCellLeaves
section
/-! # Reading the expanded factors in one private cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing

/-- The three events recorded by the bit checker after it reads the private
assignment and routes any selector subsequence. -/
inductive Leaf (Param Gadget : Type*)
  | check (accepted : Bool)
  | scalar (position : Gadget)
  | power (parameter : Param) (place : ℕ) (selected : Bool)
  deriving DecidableEq

variable {Param Gadget E : Type*}

/-- A scalar entry is counted independently of its value. Only a failed
Boolean gate, equality, histogram or pin test rejects the assignment. -/
def Leaf.accepted : Leaf Param Gadget → Bool
  | .check ok => ok
  | .scalar .. | .power .. => true

/-- A surviving unary factor supplies its parameter and the binary power
that it contributed. -/
def Leaf.powerEvent : Leaf Param Gadget → Option (Param × ℕ)
  | .power p j true => some (p, 2 ^ j)
  | _ => none

/-- A lookup of a fixed table records its exact position. -/
def Leaf.scalarEvent : Leaf Param Gadget → Option Gadget
  | .scalar g => some g
  | _ => none

/-- Mathematical tagged value of one expanded local observation. -/
noncomputable def Leaf.entry : Leaf Param Gadget → Entry Param Gadget
  | .check b => if b then 1 else 0
  | .scalar g => gadget g
  | .power p j b => unary p j b

/-- Accumulate the actual selected powers in a polynomial exponent. -/
noncomputable def powerCounts (ls : List (Leaf Param Gadget)) : Param →₀ ℕ :=
  ((ls.filterMap Leaf.powerEvent).map (fun z => Finsupp.single z.1 z.2)).sum

/-- Accumulate each occurrence of a gadget position, including repetitions. -/
noncomputable def scalarCounts (ls : List (Leaf Param Gadget)) : Gadget →₀ ℕ :=
  ((ls.filterMap Leaf.scalarEvent).map (fun g => Finsupp.single g 1)).sum

private theorem passed_mul (x y : Param →₀ ℕ) (a b : Gadget →₀ ℕ) :
    passed x a * passed y b = passed (x+y) (a+b) := rfl

/-- A private scan's Boolean flag and counter arrays recover the same
tagged product as multiplying every expanded local factor separately. -/
theorem list_entries (ls : List (Leaf Param Gadget)) :
    (ls.map Leaf.entry).prod =
      if ls.all Leaf.accepted then passed (powerCounts ls) (scalarCounts ls) else 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases h : ls.all Leaf.accepted <;> cases l with
    | check b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | scalar g =>
      simp [ih, h, Leaf.entry, Leaf.accepted, gadget, passed_mul, powerCounts, scalarCounts,
        List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]
    | power p j b =>
      cases b <;> simp [ih, h, Leaf.entry, Leaf.accepted, unary, passed_mul, powerCounts,
        scalarCounts, List.filterMap_cons, Leaf.powerEvent, Leaf.scalarEvent]

/-- The local check on a passing assignment forces *both* tallies to their
unique values. Passing a zero gadget scalar cannot change these tallies. -/
theorem claimed_iff (ls : List (Leaf Param Gadget)) (μ : Param →₀ ℕ) (δ : Gadget →₀ ℕ) :
    (ls.map Leaf.entry).prod = passed μ δ ↔
      ls.all Leaf.accepted = true ∧ powerCounts ls = μ ∧ scalarCounts ls = δ := by
  rw [list_entries]
  cases h : ls.all Leaf.accepted <;> simp [passed]

variable {A D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} [CommSemiring E]

/-- The existing physical profile tables can be run directly on counter
records. At their origin and terminals the tests are Boolean, and inside
the term bank they multiply the records of the chosen one-copy table. -/
theorem interpret_profile (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (j : ℕ) (p : Fin A → ℕ) (first : P) (tags : ∀ a, (N a).Tables (Entry Param Gadget))
    (values : Gadget → E) (site : (Profile.network N place hball j p).Site) (y x) :
    interpret values (Profile.tables N place hball j p first tags site y x) =
      Profile.tables N place hball j p first (fun a v z e => interpret values (tags a v z e))
        site y x :=
  Profile.map_tables N place hball j p first tags (interpret values) site y x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI
end
