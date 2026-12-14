-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0012
import OAI.Computability.RationalHitting.SignedArithmetic
import OAI.Fused.B0103x4
import OAI.Computability.BorderVNP.CoverLorentzPlaneTile
import OAI.Fused.B0084x4
import OAI.Fused.B0103x2
import OAI.Fused.B0071x5a
import OAI.Computability.BorderVNP.CoverDeckTower
import OAI.Computability.BorderVNP.CoverFramePositionLaw
import Mathlib.MeasureTheory.Constructions.Pi
import OAI.Fused.B0136
import OAI.Computability.BorderVNP.CoverDeckProductRoute
import OAI.Fused.B0153x2
import OAI.Fused.B0176

-- SOURCE OAI.Computability.BorderVNP.CoverDeckBitArithmetic
section
/-!
# Bit cost of modular tile-address multiplication

The word-operation count of Lemma 5.1 is output-linear up to a polynomial in
the cover depth. Each modular quaternion multiplication can be carried out by
one fixed binary stack program in polynomially many bit steps. Its inputs
are the positive modulus and the eight residue coordinates in binary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open RationalHitting RationalHitting.StackLanguage Function

private def remainderRoutine : Program (Fin 10) :=
  .seq divide (.seq (clear 7) (clear 5))

private theorem eval_remainder (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval remainderRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 0 (a%m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 7 []
  have hc := Eval.seq he (Eval.seq (eval_clear 7 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 0 (a%m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.div_le_self a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division on the existing stack machine computes the canonical
remainder with a quadratic bit-step bound. -/
theorem modularRemainder_poly : Poly (fun p : ℕ × {n : ℕ // 0 < n} => p.1 % p.2.val) := by
  refine ⟨Procedure.fromBinary remainderRoutine 0 5 0 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval remainderRoutine (both 0 5 a.bits b.val.bits) (single 0 (a%b.val).bits) t
    exact eval_remainder a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.mod_le a b.val)
    change (a%b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

attribute [local fun_prop] modularRemainder_poly

/-- Four natural coordinates in the binary residue representation. -/
abbrev BinaryCoords := ℕ × ℕ × ℕ × ℕ

/-- Inputs to one uniform modular quaternion product. -/
abbrev ProductInput := {n : ℕ // 0 < n} × BinaryCoords × BinaryCoords

private def negDigit (m b : ℕ) := ((m : ℤ) - (b : ℤ)).natAbs

@[local fun_prop] private theorem negDigit_poly : Poly (fun t : ℕ × ℕ => negDigit t.1 t.2) :=
  Poly.natDifferenceAbs

/-- Multiply modular quaternion coordinates by natural additions and
multiplications, using the additive inverse of a reduced second-operand
coordinate for each negative term. -/
def binaryProduct (p : ProductInput) : BinaryCoords :=
  let m := p.1
  let x := p.2.1
  let y := p.2.2
  let nz := negDigit m.val
  ((x.1*y.1 + 2*x.2.1*y.2.1 + 3*x.2.2.1*y.2.2.1 + 6*x.2.2.2*nz y.2.2.2) % m.val,
   (x.1*y.2.1 + x.2.1*y.1 + 3*x.2.2.1*nz y.2.2.2 + 3*x.2.2.2*y.2.2.1) % m.val,
   (x.1*y.2.2.1 + 2*x.2.1*y.2.2.2 + x.2.2.1*y.1 + 2*x.2.2.2*nz y.2.1) % m.val,
   (x.1*y.2.2.2 + x.2.1*y.2.2.1 + x.2.2.1*nz y.2.1 + x.2.2.2*y.1) % m.val)

/-- A single bit-stack program computes the modular product, with a
polynomial bound uniform in the modulus and its binary operands. -/
theorem binaryProduct_poly : Poly binaryProduct := by
  have rem {f : ProductInput → ℕ} (hf : Poly f) :
      Poly (fun p => f p % p.1.val) := modularRemainder_poly.comp (hf.pair Poly.fst)
  unfold binaryProduct
  exact Poly.pair (rem (by fun_prop))
    (Poly.pair (rem (by fun_prop)) (Poly.pair (rem (by fun_prop))
      (rem (by fun_prop))))

/-- Extract the four natural representatives of a modular address. -/
def binaryCoords (l : ℕ) (x : Address l) : BinaryCoords :=
  (x.re.val,x.imI.val,x.imJ.val,x.imK.val)

/-- The stack program's output is exactly the canonical four-residue encoding
of the quaternion product used by the enumerator. -/
theorem binaryProduct_correct (l : ℕ) (x y : Address l) :
    binaryProduct (⟨7^l, by positivity⟩,binaryCoords l x,binaryCoords l y) =
      binaryCoords l (x*y) := by
  let n := 7^l
  have hn : 0 < n := by dsimp [n]; positivity
  let : NeZero n := ⟨hn.ne'⟩
  have minus (v : ZMod (7^l)) : (negDigit (7^l) v.val : ZMod (7^l)) = -v := by
    have hv := ZMod.val_lt v
    have hi : 0 ≤ (n : ℤ) - (v.val : ℤ) := by omega
    have hcast : (((n : ℤ) - (v.val : ℤ)).natAbs : ℤ) = (n : ℤ) - (v.val : ℤ) := by
      rw [Int.natCast_natAbs,abs_of_nonneg hi]
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) hcast
    change (((n : ℤ) - (v.val : ℤ)).natAbs : ZMod n) = -v
    simpa only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val] using hh
  have hc (a : ℕ) (z : ZMod n) (h : (a : ZMod n) = z) : a % n = z.val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  apply Prod.ext
  · apply hc
    simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
    ring
  · apply Prod.ext
    · apply hc
      simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
      ring
    · apply Prod.ext
      all_goals
        apply hc
        simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
          ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
        ring

/-- The canonical binary product input has length linear in the cover depth. -/
theorem binaryProduct_input_length (l : ℕ) (x y : Address l) :
    (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y) : ProductInput)).length
      + 1 ≤ 80*(l+1) := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound l z
  have bm : (7^l).bits.length ≤ 3*l+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
    have hh := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
    rw [← pow_mul] at hh
    have hp : 0 < 2^(3*l) := by positivity
    omega
  simp only [binaryCoords,prod_code_length,nat_code_length]
  change 2 * (7^l).bits.length + 1 + _ + 1 ≤ _
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  have b5 := bits y.re
  have b6 := bits y.imI
  have b7 := bits y.imJ
  have b8 := bits y.imK
  omega

/-- One fixed finite stack program realizes every modular multiplication in
the listing algorithm, with a polynomial bit-step bound in the cover depth.
The output is the exact coordinate encoding of the product. -/
theorem binaryProduct_bit_steps :
    ∃ p : Procedure code code binaryProduct,
      ∀ (l : ℕ) (x y : Address l), ∃ t ≤ p.bound.eval (80*(l+1)),
        Eval p.program
          (single p.input (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
            : ProductInput)))
          (single p.output (code (binaryCoords l (x*y)))) t := by
  obtain ⟨p⟩ := binaryProduct_poly
  refine ⟨p,?_⟩
  intro l x y
  obtain ⟨t,ht,he⟩ := p.correct (⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
  rw [binaryProduct_correct] at he
  exact ⟨t, ht.trans (p.bound.monotone (binaryProduct_input_length l x y)), he⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionNumerator
section
/-!
# Exact integral numerator of a deck correction

For the finite-table formula on p. 16, clearing the denominator in both the
motion and its inverse leaves a factor of `7^(2*a)`. Dividing the canonical
residue of that numerator by this factor recovers the canonical output
residue, even if an underlying integral coefficient is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The quaternion inverse representative stored for a fixed low tile. -/
noncomputable def inverseRepresentative (a : ℕ) (t : Deck (1+2*a)) : Order :=
  ((baseFrame.symm ((deckTileEquiv (1+2*a) t).out)).val⁻¹ : Orderˣ).val

/-- The integral representative of the matrix correction in the base group. -/
noncomputable def correctedUnit {g : SL} {a : ℕ} (hg : Clears g a) (x : gamma 1) : gamma 1 :=
  baseFrame.symm (correction hg (baseFrame x))

/-- The numerator formula before reduction to a finite address. Both cleared
quaternions belong to a fixed motion table. -/
theorem cleared_numerator {g : SL} {a : ℕ} (hg : Clears g a) (u v : Order)
    (hu : (7:ℝ)^a • (g : Mat) = split u) (hv : (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split v)
    (x : gamma 1) :
    u * x.val.val * inverseRepresentative a (x : Deck (1+2*a)) * v =
      (7:ℤ)^(2*a) • (correctedUnit hg x).val.val := by
  let y : gamma 1 := baseFrame.symm (lowRepresentative a (baseFrame x))
  let z := correctedUnit hg x
  have he : baseFrame y = lowRepresentative a (baseFrame x) := baseFrame.apply_symm_apply _
  have hy : split ((y.val⁻¹ : Orderˣ).val) = (((lowRepresentative a (baseFrame x))⁻¹ : lattice 1) : Mat) := by
    change ((baseFrame y⁻¹ : lattice 1) : Mat) = _
    rw [map_inv,he]
  have hz : split z.val.val = ((correction hg (baseFrame x) : lattice 1) : Mat) := by
    change ((baseFrame z : lattice 1) : Mat) = _
    rw [show baseFrame z = correction hg (baseFrame x) from baseFrame.apply_symm_apply _]
  apply split_injective
  change split (u*x.val.val*(y.val⁻¹ : Orderˣ).val*v) = split ((7:ℤ)^(2*a) • z.val.val)
  rw [map_mul,map_mul,map_mul,← hu,← hv,hy,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,hz]
  change (((7:ℝ)^a • (g:Mat)) * split x.val.val * _ * ((7:ℝ)^a • ((g⁻¹:SL):Mat))) =
    (((7:ℤ)^(2*a) : ℤ) : ℝ) • ((g:Mat)*(split x.val.val * _)*((g⁻¹:SL):Mat))
  push_cast
  rw [two_mul,pow_add,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  simp only [mul_assoc]

/-- Recover a signed integral coefficient at the smaller modulus by division
of the nonnegative canonical representative at the larger modulus. -/
theorem divide_scaled_residue (d e : ℕ) (z : ℤ) :
    (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val / 7^e = (z : ZMod (7^d)).val := by
  have h : (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val = 7^e*(z : ZMod (7^d)).val := by
    apply Int.ofNat_inj.mp
    rw [ZMod.val_intCast,Int.natCast_mul,ZMod.val_intCast]
    push_cast
    rw [pow_add,mul_comm ((7:ℤ)^d) _,Int.mul_emod_mul_of_pos _ _ (by positivity)]
  rw [h,Nat.mul_div_cancel_left _ (by positivity)]

/-- Divide each of the four canonical numerator residues by the known
positive denominator. -/
def divideCoords (k : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1/k,z.2.1/k,z.2.2.1/k,z.2.2.2/k)

/-- The computed output consists of the exact four coordinates of the
geometric correction at level `d`. -/
theorem divided_numerator {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (u v : Order) (hu : (7:ℝ)^a • (g : Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL) : Mat) = split v) (x : gamma 1) :
    let l := d+2*a
    divideCoords (7^(2*a)) (binaryCoords l
      (reduce l u * coordinates l x.val * reduce l (inverseRepresentative a (x : Deck (1+2*a))) *
        reduce l v)) = binaryCoords d (coordinates d (correctedUnit hg x).val) := by
  dsimp only
  change divideCoords _ (binaryCoords _ (reduce _ _ * reduce _ _ * reduce _ _ * reduce _ _)) = _
  rw [← map_mul,← map_mul,← map_mul]
  change divideCoords _ (binaryCoords _ (reduce _
    (u*x.val.val*inverseRepresentative a (x : Deck (1+2*a))*v))) = _
  rw [cleared_numerator hg u v hu hv x]
  unfold divideCoords binaryCoords
  exact Prod.ext (divide_scaled_residue ..)
    (Prod.ext (divide_scaled_residue ..) (Prod.ext (divide_scaled_residue ..) (divide_scaled_residue ..)))

/-- Reading the correction coordinates gives the same label as the geometric
motion table, for every valid input tile. -/
theorem correctedUnit_address {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    motionDeck hg hd (x : Deck (d+2*a)) = ((correctedUnit hg x) : Deck d) := by
  apply (deckTileEquiv d).injective
  rw [motionDeck_rep,deckTileEquiv_rep]
  exact congrArg (tile d) (baseFrame.apply_symm_apply _).symm

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionTable
section
/-!
# Executable residue-table correction for a quaternion frame motion

The two cleared motion quaternions and the inverse low representatives form
fixed finite data. Given only the high-level modular address, the correction
uses a table lookup, three modular quaternion products, and exact division of
the four output coefficients. The table has no dependence on the high level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- Canonical nonnegative residue of a signed fixed-table entry. -/
def storedInt (m : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then (m - z.natAbs % m) % m else z.natAbs % m

private theorem storedInt_correct (m : ℕ) (hm : 0 < m) (z : ℤ) :
    storedInt m z = (z : ZMod m).val := by
  let : NeZero m := ⟨hm.ne'⟩
  cases z with
  | ofNat n =>
    simp [storedInt,ZMod.val_natCast]
  | negSucc n =>
    have hh := Nat.mod_lt (n+1) hm
    have hneg : (Int.negSucc n : ℤ) < 0 := by omega
    simp only [storedInt,hneg,↓reduceIte,Int.natAbs_negSucc,Int.cast_negSucc]
    rw [← ZMod.val_natCast,Nat.cast_sub hh.le,ZMod.natCast_self,zero_sub,ZMod.natCast_mod]

/-- Canonical binary encoding of a fixed signed quaternion at the modulus
specified by the running instance. -/
def storedCoords (m : ℕ) (z : Order) : BinaryCoords :=
  (storedInt m z.re, storedInt m z.imI, storedInt m z.imJ, storedInt m z.imK)

/-- Stored constants reduce to the genuine quaternion residue coordinates. -/
theorem storedCoords_correct (l : ℕ) (z : Order) :
    storedCoords (7^l) z = binaryCoords l (reduce l z) := by
  simp only [storedCoords,storedInt_correct _ (show 0 < 7^l by positivity),binaryCoords,reduce,
    RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]

/-- Restrict a four-residue address to a lower modulus. -/
def lowCoords (m : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1%m,z.2.1%m,z.2.2.1%m,z.2.2.2%m)

private theorem low_word {l k : ℕ} (hk : k ≤ l) (z : ℤ) :
    (z : ZMod (7^l)).val % 7^k = (z : ZMod (7^k)).val := by
  let f := ZMod.castHom (Nat.pow_dvd_pow 7 hk) (ZMod (7^k))
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  calc
    _ = f (((z : ZMod (7^l)).val : ℕ) : ZMod (7^l)) := (map_natCast f _).symm
    _ = _ := by rw [ZMod.natCast_zmod_val,map_intCast]

/-- Reducing the four modular coordinates recovers the coordinates at every shallower level. -/
theorem lowCoords_correct {k l : ℕ} (hk : k ≤ l) (x : Order) :
    lowCoords (7^k) (binaryCoords l (reduce l x)) = binaryCoords k (reduce k x) :=
  Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (low_word hk _)))

private def key (l : ℕ) (v : Deck l) : BinaryCoords := binaryCoords l (deckAddress l v).val

private theorem key_injective (l : ℕ) : Function.Injective (key l) := by
  intro x y h
  apply deckAddress_injective l
  apply Units.ext
  apply QuaternionAlgebra.ext
  · exact ZMod.val_injective _ (congrArg Prod.fst h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.2) h)

/-- The complete fixed inverse-representative table for one denominator
exponent. Its keys are canonical four-coordinate low addresses. -/
noncomputable def inverseTable (a : ℕ) : List (BinaryCoords × Order) :=
  (Finset.univ : Finset (Deck (1+2*a))).toList.map
    (fun v => (key (1+2*a) v, inverseRepresentative a v))

/-- Scan the fixed table. The fallback makes the operation total on malformed
addresses as well as on the valid quaternion tiles. -/
def lookupInverse (k : BinaryCoords) : List (BinaryCoords × Order) → Order
  | [] => 1
  | (v,g) :: tail => if k = v then g else lookupInverse k tail

private theorem lookup_map {S : Type*} (idx : S → BinaryCoords) (hidx : Function.Injective idx)
    (value : S → Order) (xs : List S) {x : S} (hx : x ∈ xs) :
    lookupInverse (idx x) (xs.map fun s => (idx s,value s)) = value x := by
  induction xs with
  | nil => simp at hx
  | cons s xs ih =>
    simp only [List.map_cons,lookupInverse]
    by_cases h : x = s
    · simp [h]
    · have hn : idx x ≠ idx s := fun he => h (hidx he)
      simpa only [hn,↓reduceIte] using ih ((List.mem_cons.mp hx).resolve_left h)

/-- Every valid tile retrieves its assigned integral low representative. -/
theorem lookupInverse_correct (a : ℕ) (v : Deck (1+2*a)) :
    lookupInverse (key (1+2*a) v) (inverseTable a) = inverseRepresentative a v :=
  lookup_map _ (key_injective _) _ _ (by simp)

/-- The four-coordinate procedure. The table and the two signed quaternions
are fixed for each motion. The varying inputs are the modulus and address. -/
def tableCorrection (a : ℕ) (u v : Order) (table : List (BinaryCoords × Order))
    (m : {n : ℕ // 0 < n}) (x : BinaryCoords) : BinaryCoords :=
  let δ := lookupInverse (lowCoords (7^(1+2*a)) x) table
  let t := binaryProduct (m, storedCoords m.val u, x)
  let r := binaryProduct (m, t, storedCoords m.val δ)
  divideCoords (7^(2*a)) (binaryProduct (m, r, storedCoords m.val v))

/-- The table calculation agrees with the matrix action for every valid input
tile and every output level of positive depth. -/
theorem tableCorrection_exact {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (u v : Order) (hu : (7:ℝ)^a • (g:Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL):Mat) = split v) (input : Deck (d+2*a)) :
    tableCorrection a u v (inverseTable a) ⟨7^(d+2*a), by positivity⟩
      (binaryCoords _ (deckAddress _ input).val) =
      binaryCoords d (deckAddress d (motionDeck hg hd input)).val := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2*a)).subgroupOf (gamma 1)) input
  change _ = binaryCoords d (deckAddress d (motionDeck hg hd (x : Deck (d+2*a)))).val
  rw [correctedUnit_address hg hd x]
  change tableCorrection _ _ _ _ _ (binaryCoords _ (reduce _ x.val.val)) =
    binaryCoords d (coordinates d (correctedUnit hg x).val)
  unfold tableCorrection
  rw [lowCoords_correct (show 1+2*a ≤ d+2*a by omega) x.val.val]
  change divideCoords _ (binaryProduct (_, binaryProduct (_, binaryProduct
    (_, storedCoords _ u, binaryCoords _ (reduce _ x.val.val)),
    storedCoords _ (lookupInverse (key _ (x : Deck (1+2*a))) (inverseTable a))), storedCoords _ v)) = _
  rw [lookupInverse_correct,storedCoords_correct,storedCoords_correct,storedCoords_correct,
    binaryProduct_correct,binaryProduct_correct,binaryProduct_correct]
  exact divided_numerator hg d u v hu hv x

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionFibers
section
/-!
# Bounded preimages of a finite-tile placement

The locality estimate in §6 can be expressed directly in tile addresses. Fix
one relative source segment. Its output tile is the motion correction times
a displacement depending only on the fixed low residue. For the same low
residue the displacement cancels. Conjugating back by the inverse motion
then bounds the number of possible input tiles by a fixed congruence index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

private theorem lift_card (d k l : ℕ) (hl : l = d+k) (hd : 2 ≤ d) (t : Deck d) :
    (CoverDeck.fiber (deckReduction (show d ≤ l by omega)) t).card = (7^3)^k := by
  subst l
  let π := deckReduction (show d ≤ d+k by omega)
  have hs := deckReduction_surjective (show d ≤ d+k by omega)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ v, (CoverDeck.fiber π v).card at hsum
  simp_rw [CoverDeck.fiber_card_eq_kernel π hs] at hsum
  simp only [Finset.card_univ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] at hsum
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hd
  have hg : tileCount (d+k) = (7^3)^k * tileCount d := by
    rw [show d+k = (n+k)+2 by omega,show d=n+2 by omega,tileCount_eq (n+k),tileCount_eq n,pow_add]
    ring
  have hp : 0 < tileCount d := by
    rw [show d=n+2 by omega,tileCount_eq n]
    exact Nat.mul_pos (by positivity) tileCount_two_bounds.1
  rw [hg] at hsum
  rw [CoverDeck.fiber_card_eq_kernel π hs t]
  exact Nat.mul_right_cancel hp ((mul_comm _ _).trans hsum.symm)

/-- Two representatives with the same low table entry and the same output
correction at depth `d+2*a` have the same input tile at depth `d`. -/
theorem same_depth_of_same_correction {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : lattice 1) (hl : tile (1+2*a) x = tile (1+2*a) y)
    (ho : tile (d+2*a) (correction hg x) = tile (d+2*a) (correction hg y)) :
    tile d x = tile d y := by
  have hr : lowRepresentative a x = lowRepresentative a y := congrArg Quotient.out hl
  have h := conjugate_lattice hg.inv d ((tile_eq_iff _ _ _).mp ho)
  apply (tile_eq_iff _ _ _).mpr
  change g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ ∈ lattice d at h
  rw [hr] at h
  simpa only [show g⁻¹*((g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
    (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹)*g⁻¹⁻¹ = (y:SL)*(x:SL)⁻¹ by group] using h

/-- Output tile of one fixed relative pattern. The fixed table determines
the displacement from the correction tile. -/
noncomputable def placedTile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x : Deck (d+2*a+2*a)) : Deck (d+2*a) :=
  motionDeck hg (show 1 ≤ d+2*a by omega) x *
    offset (deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x)

private theorem coarse_of_same_placement {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (x y : Deck (d+2*a+2*a))
    (hl : deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) x =
      deckReduction (show 1+2*a ≤ d+2*a+2*a by omega) y)
    (ho : placedTile hg hd offset x = placedTile hg hd offset y) :
    deckReduction (show d ≤ d+2*a+2*a by omega) x =
      deckReduction (show d ≤ d+2*a+2*a by omega) y := by
  unfold placedTile at ho
  rw [hl] at ho
  have he := mul_right_cancel ho
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) x
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma _).subgroupOf (gamma 1)) y
  have hl' := congrArg (deckTileEquiv (1+2*a)) hl
  change tile _ (baseFrame u) = tile _ (baseFrame v) at hl'
  have ho' := congrArg (deckTileEquiv (d+2*a)) he
  change deckTileEquiv _ (motionDeck hg _ (u : Deck (d+2*a+2*a))) =
    deckTileEquiv _ (motionDeck hg _ (v : Deck (d+2*a+2*a))) at ho'
  rw [motionDeck_rep,motionDeck_rep] at ho'
  exact (deckTileEquiv d).injective (same_depth_of_same_correction hg d _ _ hl' ho')

/-- The inverse-image multiplicity of a relative segment's output tile is
bounded independently of the output level. The factor `tileCount (1+2*a)`
counts low table keys, and `343^(4*a)` counts all high lifts after the
inverse-conjugation calculation. -/
theorem placedTile_fiber_bound {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 2 ≤ d)
    (offset : Deck (1+2*a) → Deck (d+2*a)) (t : Deck (d+2*a)) :
    (CoverDeck.fiber (placedTile hg (by omega) offset) t).card ≤
      tileCount (1+2*a) * (7^3)^(4*a) := by
  let P := placedTile hg (show 1 ≤ d by omega) offset
  let L := deckReduction (show 1+2*a ≤ d+2*a+2*a by omega)
  let Q := deckReduction (show d ≤ d+2*a+2*a by omega)
  let S := CoverDeck.fiber P t
  have hh (v : Deck (1+2*a)) : (S.filter (fun x => L x = v)).card ≤ (7^3)^(4*a) := by
    by_cases h : (S.filter (fun x => L x = v)).Nonempty
    · obtain ⟨x,hx⟩ := h
      have sub : S.filter (fun y => L y = v) ⊆ CoverDeck.fiber Q (Q x) := by
        intro y hy
        obtain ⟨sy,ly⟩ := Finset.mem_filter.mp hy
        obtain ⟨sx,lx⟩ := Finset.mem_filter.mp hx
        have he := coarse_of_same_placement hg (by omega) offset y x (ly.trans lx.symm)
          ((Finset.mem_filter.mp sy).2.trans (Finset.mem_filter.mp sx).2.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      refine (Finset.card_le_card sub).trans_eq ?_
      exact lift_card d (4*a) (d+2*a+2*a) (by omega) hd (Q x)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hs := Finset.card_eq_sum_card_fiberwise (f := L) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  change S.card ≤ _
  rw [hs]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    ← Nat.card_eq_fintype_card (α := Deck _),deck_card] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ => hh v)

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionProgram
section
/-!
# Bit implementation of the finite quaternion motion table

A fixed positive denominator and a finite table of signed integral entries
are compiled into one stack program. On input the cover depth and four binary
address fields, the program evaluates the exact correction using polynomially
many bit steps in the depth. The output fields are canonical residues.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open RationalHitting RationalHitting.StackLanguage Function

private abbrev Modulus := {n : ℕ // 0 < n}

private def quotientRoutine : Program (Fin 10) := .seq divide (.seq (clear 0) (clear 5))

private theorem eval_quotient (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval quotientRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 7 (a/m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 0 []
  have hc := Eval.seq he (Eval.seq (eval_clear 0 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 7 (a/m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.mod_le a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division by a positive denominator is polynomial-time on the stack machine. -/
theorem quotient_poly : Poly (fun p : ℕ × Modulus => p.1/p.2.val) := by
  refine ⟨Procedure.fromBinary quotientRoutine 0 5 7 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval quotientRoutine (both 0 5 a.bits b.val.bits) (single 7 (a/b.val).bits) t
    exact eval_quotient a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.div_le_self a b.val)
    change (a/b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

private theorem positive_remainder {A : Type} [Coding A] {f : A → ℕ} {m : A → Modulus}
    (hf : Poly f) (hm : Poly m) : Poly (fun a => f a % (m a).val) :=
  modularRemainder_poly.comp (hf.pair hm)

private theorem storedInt_poly (z : ℤ) : Poly (fun m : Modulus => storedInt m.val z) := by
  have hr : Poly (fun m : Modulus => z.natAbs%m.val) :=
    positive_remainder (StackLanguage.Poly.const _) Poly.id
  by_cases hz : z < 0
  · have hd := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _).pair hr)
    have hs : Poly (fun m : Modulus => m.val - z.natAbs%m.val) := hd.of_eq (by
      intro m
      have h := Nat.mod_lt z.natAbs m.2
      have he : ((m.val - z.natAbs%m.val : ℕ) : ℤ) = (m.val:ℤ) - (z.natAbs%m.val:ℕ) :=
        Nat.cast_sub h.le
      rw [← he,Int.natAbs_natCast])
    simpa only [storedInt,hz,↓reduceIte] using positive_remainder hs Poly.id
  · simpa only [storedInt,hz,↓reduceIte] using hr

private theorem storedCoords_poly (z : Order) : Poly (fun m : Modulus => storedCoords m.val z) :=
  (storedInt_poly _).pair ((storedInt_poly _).pair ((storedInt_poly _).pair (storedInt_poly _)))

private theorem lowCoords_poly (m : Modulus) : Poly (lowCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z % m.val) :=
    positive_remainder hf (StackLanguage.Poly.const m)
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

private theorem coord_eq_poly (v : BinaryCoords) : Poly (fun z : BinaryCoords => decide (z = v)) := by
  have bit {f : BinaryCoords → ℕ} (hf : Poly f) (n : ℕ) : Poly (fun z => decide (f z = n)) :=
    (Poly.natZero.comp (Poly.natDifferenceAbs.comp (hf.pair (StackLanguage.Poly.const n)))).of_eq (by intro z; simp [sub_eq_zero])
  have conj {f g : BinaryCoords → Bool} (hf : Poly f) (hg : Poly g) :
      Poly (fun x => f x && g x) := Poly.boolAnd.comp (hf.pair hg)
  have h := conj (bit Poly.fst v.1) (conj (bit (f := fun x => x.2.1) (by fun_prop) v.2.1)
    (conj (bit (f := fun x => x.2.2.1) (by fun_prop) v.2.2.1)
      (bit (f := fun x => x.2.2.2) (by fun_prop) v.2.2.2)))
  apply h.of_eq
  rintro ⟨a,b,c,d⟩
  rcases v with ⟨u,v,w,z⟩
  by_cases ha : a=u <;> by_cases hb : b=v <;> by_cases hc : c=w <;> by_cases hd : d=z <;> simp [ha,hb,hc,hd]

private theorem lookup_poly (table : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => storedCoords p.1.val (lookupInverse p.2 table)) := by
  induction table with
  | nil => exact (storedCoords_poly 1).comp Poly.fst
  | cons e t ih =>
    apply (Poly.cond ((coord_eq_poly e.1).comp Poly.snd) ((storedCoords_poly e.2).comp Poly.fst)
      ih).of_eq
    intro p
    by_cases h : p.2 = e.1 <;> simp [lookupInverse,h]

private theorem divideCoords_poly (m : Modulus) : Poly (divideCoords m.val) := by
  have cut {f : BinaryCoords → ℕ} (hf : Poly f) : Poly (fun z => f z / m.val) :=
    quotient_poly.comp (hf.pair (StackLanguage.Poly.const m))
  exact (cut Poly.fst).pair ((cut (by fun_prop)).pair ((cut (by fun_prop)).pair (cut (by fun_prop))))

/-- A binary polynomial-time stack procedure evaluates the entire fixed table,
including signed constant reduction, lookup, multiplication and division. -/
theorem tableCorrection_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (fun p : Modulus × BinaryCoords => tableCorrection a u v t p.1 p.2) := by
  have prod {f h : Modulus × BinaryCoords → BinaryCoords} (hf : Poly f) (hh : Poly h) :
      Poly (fun p => binaryProduct (p.1, f p, h p)) :=
    binaryProduct_poly.comp (Poly.fst.pair (hf.pair hh))
  have hi := (lookup_poly t).comp (Poly.fst.pair ((lowCoords_poly ⟨7^(1+2*a),by positivity⟩).comp Poly.snd))
  exact (divideCoords_poly ⟨7^(2*a),by positivity⟩).comp
    (prod (prod (prod ((storedCoords_poly u).comp Poly.fst) Poly.snd) hi)
      ((storedCoords_poly v).comp Poly.fst))

private theorem high_modulus_poly (a : ℕ) :
    Poly (fun d : Unary => (⟨7^(d.val+2*a), by positivity⟩ : Modulus)) := by
  have hp : Poly (fun d : Unary => (7:ℤ)^d.val) := Poly.intPow.comp ((StackLanguage.Poly.const 7).pair Poly.id)
  have hn : Poly (fun d : Unary => (7:ℕ)^d.val) :=
    (Poly.intAbs.comp hp).of_eq (by intro d; simp)
  have h := Poly.natMul.comp (hn.pair (StackLanguage.Poly.const (7^(2*a))))
  exact (h.of_eq (by intro d; exact (pow_add 7 d.val (2*a)).symm)).subtypeMk
    (fun _ => by positivity)

/-- Input to the running machine consists solely of the output depth and the
four binary coordinates of the input tile. -/
def correctionAt (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order))
    (input : Unary × BinaryCoords) : BinaryCoords :=
  tableCorrection a u v t ⟨7^(input.1.val+2*a), by positivity⟩ input.2

private theorem correctionAt_poly (a : ℕ) (u v : Order) (t : List (BinaryCoords × Order)) :
    Poly (correctionAt a u v t) := by
  let next (i : Unary × BinaryCoords) : Modulus × BinaryCoords :=
    (⟨7^(i.1.val+2*a),by positivity⟩,i.2)
  have step : Poly next := Poly.pair ((high_modulus_poly a).comp Poly.fst) Poly.snd
  have h := (tableCorrection_poly a u v t).comp step
  exact h.of_eq (fun _ => rfl)

/-- The unary depth and the four modular coordinates fit in the linear motion-input budget. -/
theorem motionDeck_input_length (d a : ℕ) (x : Address (d+2*a)) :
    (code ((⟨d⟩,binaryCoords (d+2*a) x) : Unary × BinaryCoords)).length+1 ≤
      30*(d+2*a+1) := by
  have bits (z : ZMod (7^(d+2*a))) : z.val.bits.length ≤ 3*(d+2*a) := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound _ z
  simp only [binaryCoords,prod_code_length,unary_code_length,nat_code_length]
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  omega

/-- For a fixed finite motion, one finite stack program computes the exact
deck correction from the varying depth and modular input address in a
polynomial number of bit steps. -/
theorem motionDeck_bit_steps {g : SL} {a : ℕ} (hg : Clears g a) :
    ∃ (u v : Order) (p : Procedure code code (correctionAt a u v (inverseTable a))),
      ∀ (d : ℕ) (hd : 1 ≤ d) (x : Deck (d+2*a)), ∃ n ≤ p.bound.eval (30*(d+2*a+1)),
        Eval p.program
          (single p.input (code ((⟨d⟩,binaryCoords _ (deckAddress _ x).val) : Unary × BinaryCoords)))
          (single p.output (code (binaryCoords d (deckAddress d (motionDeck hg hd x)).val))) n := by
  obtain ⟨u,hu⟩ := hg.1
  obtain ⟨v,hv⟩ := hg.2
  obtain ⟨p⟩ := correctionAt_poly a u v (inverseTable a)
  refine ⟨u,v,p,?_⟩
  intro d hd x
  obtain ⟨n,hn,he⟩ := p.correct (⟨d⟩,binaryCoords _ (deckAddress _ x).val)
  rw [show correctionAt a u v (inverseTable a) (⟨d⟩,binaryCoords _ (deckAddress _ x).val) =
    binaryCoords _ (deckAddress _ (motionDeck hg hd x)).val from
      tableCorrection_exact hg hd u v hu hv x] at he
  exact ⟨n,hn.trans (p.bound.monotone (motionDeck_input_length d a _)),he⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverRelativePlacement
section
/-!
# Relative position tables for moving whole networks

Normalize the position of a frame into the tie-resolved base tile, retaining
its direction. One finite table, indexed by the low residue and relative
segment type, gives the new relative frame and an integral tile carry. The
modular correction supplies the other factor of the output tile address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set BorderVNP.Hecke

/-- Unique quaternion moving a position into the tie-resolved base tile. -/
noncomputable def toBaseTile (z : UpperHalfPlane) : gamma 1 :=
  (existsUnique_mem_planeTile 0 z).exists.choose

/-- The chosen quaternion puts the position in the exact tile. -/
theorem toBaseTile_mem (z : UpperHalfPlane) : gammaSL 1 (toBaseTile z) • z ∈ planeTile 0 :=
  (existsUnique_mem_planeTile 0 z).exists.choose_spec

/-- Multiplying a position by a lattice element changes its normalization by the inverse element. -/
theorem toBaseTile_smul (b : gamma 1) (z : UpperHalfPlane) :
    toBaseTile (gammaSL 1 b • z) = toBaseTile z * b⁻¹ := by
  apply (existsUnique_mem_planeTile 0 (gammaSL 1 b • z)).unique (toBaseTile_mem _)
  rw [map_mul, map_inv, mul_smul, inv_smul_smul]
  exact toBaseTile_mem z

/-- Representative retaining the actual direction after translating the position into the base tile. -/
noncomputable def relativeFrame (x : SL) : SL := gammaSL 1 (toBaseTile (x • I)) * x

/-- Integral tile carry of a frame. -/
noncomputable def frameCarry (x : SL) : gamma 1 := (toBaseTile (x • I))⁻¹

/-- Recover the exact frame from the carry and its representative, including on seams. -/
theorem carry_mul_relative (x : SL) : gammaSL 1 (frameCarry x) * relativeFrame x = x := by
  simp [frameCarry, relativeFrame]

/-- The relative frame lies over the position tile. -/
theorem relativeFrame_mem (x : SL) : relativeFrame x • I ∈ planeTile 0 := by
  rw [relativeFrame,mul_smul]
  exact toBaseTile_mem _

/-- An integral deck translation changes only the tile address. -/
theorem relativeFrame_translate (b : gamma 1) (x : SL) :
    relativeFrame (gammaSL 1 b * x) = relativeFrame x := by
  simp [relativeFrame, mul_smul, toBaseTile_smul, mul_assoc]

/-- Carries transform by the same integral translation as the full frame. -/
theorem frameCarry_translate (b : gamma 1) (x : SL) :
    frameCarry (gammaSL 1 b * x) = b * frameCarry x := by
  simp [frameCarry, mul_smul, toBaseTile_smul]

/-- Low-key table for a fixed relative type. Its frame data are independent of the depth. -/
noncomputable def movedLowFrame (g : SL) {a : ℕ} (low : Deck (1+2*a)) (frame : SL) : SL :=
  g * ((deckTileEquiv (1+2*a) low).out : SL) * frame

private theorem moved_low_factor {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) : g * (gammaSL 1 b * frame) = gammaSL 1 (baseFrame.symm (correction hg (baseFrame b))) *
      movedLowFrame g (b : Deck (1+2*a)) frame := by
    change g * (gammaSL 1 b * frame) = (baseFrame (baseFrame.symm (correction hg (baseFrame b))) : SL) *
      (g * (lowRepresentative a (baseFrame b) : SL) * frame)
    rw [baseFrame.apply_symm_apply, ← mul_assoc (correction hg (baseFrame b) : SL), correction_formula, mul_assoc]
    rfl

/-- The relative frame after motion is exactly the low-table representative. -/
theorem moved_relative_eq {g : SL} {a : ℕ} (hg : Clears g a) (b : gamma 1) (frame : SL) :
    relativeFrame (g * (gammaSL 1 b * frame)) =
      relativeFrame (movedLowFrame g (b : Deck (1+2*a)) frame) := by
  rw [moved_low_factor hg b frame, relativeFrame_translate]

/-- The low table supplies a finite displacement; the modular correction accounts for
the remaining high digits. Together they give the actual output tile of every frame. -/
theorem moved_carry_eq {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (b : gamma 1) (frame : SL) :
    (frameCarry (g * (gammaSL 1 b * frame)) : Deck (d+2*a)) =
      placedTile hg hd (fun low => (frameCarry (movedLowFrame g low frame) : Deck (d+2*a)))
        (b : Deck (d+2*a+2*a)) := by
  rw [moved_low_factor hg b frame, frameCarry_translate, QuotientGroup.mk_mul, placedTile]
  congr 1

/-- Finite relative-type catalogs are closed under a fixed finite motion list,
uniformly over all deep levels and all tile addresses. -/
theorem finite_relative_catalog {a : ℕ} {M T : Type*} [Finite M] [Finite T]
    (motion : M → SL) (hg : ∀ i, Clears (motion i) a) (typeFrame : T → SL) :
    ∃ S : Set SL, S.Finite ∧ ∀ i t (b : gamma 1),
      relativeFrame (motion i * (gammaSL 1 b * typeFrame t)) ∈ S := by
  let f (v : M × Deck (1+2*a) × T) := relativeFrame (movedLowFrame (motion v.1) v.2.1 (typeFrame v.2.2))
  refine ⟨range f,finite_range f,?_⟩
  intro i t b
  exact ⟨(i,(b : Deck (1+2*a)),t),(moved_relative_eq (hg i) b (typeFrame t)).symm⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverRelativeChart
section
/-!
# Recovering the actual relative frame from the quotient

The chosen representative lies over the exact position tile. On the image of
the tile interior the choice is locally continuous. This open set has full
quotient Haar mass, and its representative coordinates have the required
product law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open UpperHalfPlane Set MeasureTheory Filter Hecke
open scoped Topology

/-- The tie-resolved representative of a frame coset. -/
noncomputable def quotientRepresentative : Cosets (lattice 1) → SL :=
  Quotient.lift relativeFrame fun x y h => by
    obtain ⟨b,hb⟩ := QuotientGroup.rightRel_apply.mp h
    have he : y = gammaSL 1 b * x := by rw [hb]; group
    rw [he,relativeFrame_translate]

/-- A representative already over the chosen base tile is fixed by normalization. -/
theorem relativeFrame_fixed {x : SL} (hx : x • I ∈ planeTile 0) : relativeFrame x = x := by
  have h1 : toBaseTile (x • I) = 1 := (existsUnique_mem_planeTile 0 _).unique
    (toBaseTile_mem _) (by simpa using hx)
  simp [relativeFrame,h1]

/-- The representative is Borel on the whole quotient, including the tie choices. -/
theorem quotientRepresentative_measurable : Measurable quotientRepresentative := by
  apply measurable_from_quotient.mpr
  change Measurable relativeFrame
  apply Measurable.mul _ measurable_id
  let A (b : gamma 1) := {x : SL | gammaSL 1 b • (x • I) ∈ planeTile 0}
  have hA (b : gamma 1) : MeasurableSet (A b) := (planeTile_measurable 0).preimage
    (show Continuous (fun x : SL => gammaSL 1 b • (x • I)) by fun_prop).measurable
  intro S hS
  have h : (fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S =
      ⋃ b : {b : gamma 1 // gammaSL 1 b ∈ S}, A b := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨toBaseTile (x • I),hx⟩,toBaseTile_mem _⟩
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      have he := (existsUnique_mem_planeTile 0 _).unique (toBaseTile_mem _) hb
      change gammaSL 1 (toBaseTile (x • I)) ∈ S
      rw [he]
      exact b.property
  change MeasurableSet ((fun x : SL => gammaSL 1 (toBaseTile (x • I))) ⁻¹' S)
  rw [h]
  exact MeasurableSet.iUnion fun b => hA b

/-- Representative coordinates vary continuously at every frame over the tile interior. -/
theorem quotientRepresentative_continuousAt {x : SL} (hx : x • I ∈ interior (planeTile 0)) :
    ContinuousAt quotientRepresentative (coset (lattice 1) x) := by
  apply (coset_openQuotient (lattice 1)).continuousAt_comp_iff.mp
  apply continuousAt_id.congr
  filter_upwards [(show Continuous (fun x : SL => x • I) by fun_prop).continuousAt
    (isOpen_interior.mem_nhds hx)] with y hy
  exact (relativeFrame_fixed (interior_subset hy)).symm

/-- The normalized quotient law over the base position tile. -/
noncomputable def baseHaar : Measure (Cosets (lattice 1)) :=
  tileHaar (lattice 1) (((volume : Measure UpperHalfPlane) (planeTile 0))⁻¹ • frameVolume)
    (positionFrameTile 0)

instance baseHaar_probability : IsProbabilityMeasure baseHaar :=
  tileHaar_probability 1 _ (positionFrameTile_mass 0)

instance baseHaar_openPos : baseHaar.IsOpenPosMeasure := by
  have hn := Measure.IsHaarMeasure.smul frameVolume
    (ENNReal.inv_ne_zero.mpr (planeTile_volume_ne_top 0))
    (ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0))
  exact tileHaar_openPos 1 _ (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2

private theorem positionLaw_ae_interior : ∀ᵐ p ∂positionLaw 0, p ∈ interior (planeTile 0) := by
  have hmem : ∀ᵐ p ∂positionLaw 0, p ∈ planeTile 0 :=
    Measure.ae_smul_measure (ae_restrict_mem (planeTile_measurable 0)) _
  have hnull : positionLaw 0 (frontier (planeTile 0)) = 0 := by
    apply le_antisymm _ bot_le
    apply (positionLaw_le 0 _).trans
    simp [Measure.smul_apply,Epoch.planeTile_frontier_null]
  filter_upwards [hmem,measure_eq_zero_iff_ae_notMem.mp hnull] with p hp hn
  exact (mem_interior_iff_notMem_frontier hp).mpr hn

/-- Normalization is continuous almost everywhere for the actual invariant quotient measure. -/
theorem quotientRepresentative_ae_continuous : ∀ᵐ x ∂baseHaar, ContinuousAt quotientRepresentative x := by
  let U := coset (lattice 1) '' (fun x : SL => x • I) ⁻¹' interior (planeTile 0)
  have hu : IsOpen U := (coset_openQuotient (lattice 1)).isOpenMap _
    (isOpen_interior.preimage (by fun_prop))
  have h : ∀ᵐ x ∂baseHaar, x ∈ U := by
    rw [baseHaar,quotient_frame_disintegration]
    apply (ae_map_iff ((coset_openQuotient (lattice 1)).continuous.comp frameCoordinates.symm.continuous).measurable.aemeasurable (p := fun q => q ∈ U) hu.measurableSet).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    refine ⟨frameCoordinates.symm p,?_,rfl⟩
    change (p.1.toSL2R * spin p.2) • I ∈ interior (planeTile 0)
    simpa [mul_smul,spin_fixes_I] using hp
  filter_upwards [h] with q hq
  obtain ⟨x,hx,rfl⟩ := hq
  exact quotientRepresentative_continuousAt hx

/-- Recovering position and rotation from a random quotient frame gives exactly
the independent normalized position and angular Haar laws. -/
theorem quotient_coordinates_preserving :
    MeasurePreserving (frameCoordinates ∘ quotientRepresentative) baseHaar
      ((positionLaw 0).prod Epoch.angularHaar) := by
  refine ⟨frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable,?_⟩
  rw [baseHaar,quotient_frame_disintegration,Measure.map_map
    (frameCoordinates.continuous.measurable.comp quotientRepresentative_measurable)
    ((coset_openQuotient _).continuous.comp frameCoordinates.symm.continuous).measurable]
  have he : (frameCoordinates ∘ quotientRepresentative) ∘ (coset (lattice 1) ∘ frameCoordinates.symm)
      =ᵐ[(positionLaw 0).prod Epoch.angularHaar] id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae positionLaw_ae_interior] with p hp
    change frameCoordinates (relativeFrame (frameCoordinates.symm p)) = p
    rw [relativeFrame_fixed, frameCoordinates.apply_symm_apply]
    change (p.1.toSL2R * spin p.2) • I ∈ planeTile 0
    simpa [mul_smul,spin_fixes_I] using interior_subset hp
  rw [Measure.map_congr he, Measure.map_id]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRounding
section
/-!
# Rounding endpoints to sites of the congruence quotient

The chosen Borel base tile resolves seams before passing to finite covers.
Each point has an equivariant integral address and a position relative to
its tile. If the sites of two nearby points differ, a closest lift of the
second point, translated by the address of the first, leaves the base tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane MeasureTheory
open scoped ENNReal

private def includeLevel (d : ℕ) : gamma (d+1) →* gamma 1 :=
  Subgroup.inclusion (gamma_le_one d)

private theorem project_includeLevel (d : ℕ) (a : gamma (d+1)) :
    ((includeLevel d a : gamma 1) : Deck (d+1)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr a.property

/-- The deck address of the tile containing the point of the level-`d+1` surface. -/
noncomputable def surfaceAddress (d : ℕ) : Surface (d+1) → Deck (d+1) :=
  Quotient.lift (fun z => ((Frame.toBaseTile z)⁻¹ : gamma 1)) (by
    rintro x _ ⟨a,rfl⟩
    change ((Frame.toBaseTile x)⁻¹ : Deck (d+1)) =
      (((Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x))⁻¹ : gamma 1) : Deck (d+1))
    rw [Frame.toBaseTile_smul,_root_.mul_inv_rev,inv_inv]
    simp only [QuotientGroup.mk_mul, project_includeLevel, one_mul, QuotientGroup.mk_inv])

/-- The position in the base tile relative to the deck address. -/
noncomputable def relativePosition (d : ℕ) : Surface (d+1) → ℍ :=
  Quotient.lift (fun z => gammaSL 1 (Frame.toBaseTile z) • z) (by
    rintro x _ ⟨a,rfl⟩
    change _ = gammaSL 1 (Frame.toBaseTile (gammaSL 1 (includeLevel d a) • x)) •
      (gammaSL 1 (includeLevel d a) • x)
    rw [Frame.toBaseTile_smul,map_mul,map_inv,mul_smul,inv_smul_smul])

/-- The chosen representative for any point of the quotient lies in the canonical tile. -/
theorem relativePosition_mem (d : ℕ) (x : Surface (d+1)) : relativePosition d x ∈ planeTile 0 := by
  rcases x with ⟨x⟩
  exact Frame.toBaseTile_mem x

/-- The site belonging to a given deck address. -/
noncomputable def deckSite (d : ℕ) : Deck (d+1) → Surface (d+1) :=
  Quotient.lift (fun a : gamma 1 => projectPoint (d+1) (gammaSL 1 a • I)) (by
    intro a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    have h'' : b.val * a.val⁻¹ ∈ gamma (d+1) := (gammaNormal _).mem_comm h'
    let c : gamma (d+1) := ⟨_, h''⟩
    apply Quotient.sound
    refine ⟨c,?_⟩
    change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • I) = _
    simp [mul_smul])

/-- Round a surface endpoint to its tile's distinguished site. -/
noncomputable def roundedSite (d : ℕ) (x : Surface (d+1)) : Surface (d+1) :=
  deckSite d (surfaceAddress d x)

/-- Distinct endpoint sites force a point outside the canonical tile at distance no
greater than the segment length from the first endpoint's relative position. -/
theorem exists_outside_of_rounding {d : ℕ} {x y : Surface (d+1)} {r : ℝ}
    (hr : dist x y ≤ r) (hne : roundedSite d x ≠ roundedSite d y) :
    ∃ v : ℍ, v ∉ planeTile 0 ∧ dist (relativePosition d x) v ≤ r := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  obtain ⟨a,ha⟩ := orbitDistance_attained (d+1) x y
  let w := gammaSL (d+1) a • y
  let u := Frame.toBaseTile x
  refine ⟨gammaSL 1 u • w, ?_, ?_⟩
  · intro hw
    have hu : Frame.toBaseTile w = u :=
      (existsUnique_mem_planeTile 0 w).unique (Frame.toBaseTile_mem w) hw
    have he : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨a,rfl⟩
    apply hne
    change roundedSite d (projectPoint (d+1) x) = roundedSite d (projectPoint (d+1) y)
    rw [he]
    change deckSite d (((Frame.toBaseTile x)⁻¹ : gamma 1) : Deck (d+1)) =
      deckSite d (((Frame.toBaseTile w)⁻¹ : gamma 1) : Deck (d+1))
    rw [hu]
  · change dist (gammaSL 1 u • x) (gammaSL 1 u • w) ≤ r
    rw [dist_smul, ← ha]
    exact hr

/-- A single measurable test for a given radius covers every distinct-site rounding
event, simultaneously for all congruence levels. Its area grows at most linearly. -/
theorem surface_rounding_test : ∃ C ≥ (0 : ℝ), ∀ r > (0 : ℝ), 4*r ≤ 1 →
    ∃ S : Set ℍ, IsOpen S ∧ volume (frontier S) = 0 ∧ volume S ≤ ENNReal.ofReal (C*r) ∧
      ∀ d (x y : Surface (d+1)), dist x y ≤ r → roundedSite d x ≠ roundedSite d y →
        relativePosition d x ∈ S := by
  obtain ⟨C,hC,hs⟩ := Epoch.exists_planeTile_rounding_test 0
  refine ⟨C,hC,?_⟩
  intro r hr hr'
  obtain ⟨S,ho,hn,hm,hcover⟩ := hs r hr hr'
  refine ⟨S,ho,hn,hm,?_⟩
  intro d x y hxy hne
  obtain ⟨v,hv,hd⟩ := exists_outside_of_rounding hxy hne
  exact hcover _ (relativePosition_mem _ _) v (fun h => hv (interior_subset h)) hd

/-- There is one finite list of allowed site moves for every cover level. It covers
rounding of all pairs at distance at most a fixed radius. -/
theorem finite_rounding_moves (h : ℝ) : ∃ (R : ℝ) (M : Finset (gamma 1)), 0 ≤ R ∧
    (∀ a ∈ M, dist I (gammaSL 1 a • I) ≤ 2*R+h) ∧
    ∀ d (x y : Surface (d+1)), dist x y ≤ h →
      ∃ a ∈ M, surfaceAddress d y = surfaceAddress d x * (a : Deck (d+1)) := by
  classical
  obtain ⟨R,hR,hbound⟩ := dirichlet_bounded 1
  let B := Metric.closedBall I (2*R+h)
  let hm := finite_sites 1 (ProperSpace.isCompact_closedBall I (2*R+h))
  refine ⟨R,hm.toFinset,hR,?_,?_⟩
  · intro a ha
    rw [dist_comm]
    exact hm.mem_toFinset.mp ha
  · rintro d ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+1) x y
    let w := gammaSL (d+1) u • y
    let b := Frame.toBaseTile x
    let c := Frame.toBaseTile w
    have hw : projectPoint (d+1) y = projectPoint (d+1) w := Quotient.sound ⟨u,rfl⟩
    have hb : dist (gammaSL 1 b • x) I ≤ R := hbound (Frame.toBaseTile_mem x).1
    have hc : dist (gammaSL 1 c • w) I ≤ R := hbound (Frame.toBaseTile_mem w).1
    have he : dist (gammaSL 1 b • w) (gammaSL 1 b • x) ≤ h := by
      rw [dist_smul,dist_comm]
      exact hu ▸ hxy
    refine ⟨b*c⁻¹,hm.mem_toFinset.mpr ?_,?_⟩
    · change dist (gammaSL 1 (b*c⁻¹) • I) I ≤ 2*R+h
      have e : dist (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) ≤ R := by
        rw [map_mul,map_inv,mul_smul,dist_smul,← dist_smul (gammaSL 1 c),smul_inv_smul,dist_comm]
        exact hc
      linarith [dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • w) (gammaSL 1 b • x),
        dist_triangle (gammaSL 1 (b*c⁻¹) • I) (gammaSL 1 b • x) I]
    · change surfaceAddress d (projectPoint (d+1) y) = _
      rw [hw]
      change ((c⁻¹ : gamma 1) : Deck (d+1)) =
        ((b⁻¹ : gamma 1) : Deck (d+1)) * ((b*c⁻¹ : gamma 1) : Deck (d+1))
      rw [← QuotientGroup.mk_mul]; simp

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingLaw
section
/-!
# Ideal position probabilities for site rounding

Take the normalized hyperbolic area of the canonical base tile in every
coordinate. One open null-boundary test contains all failures of simultaneous
site rounding and has probability at most a constant times the segment length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Finset MeasureTheory UpperHalfPlane
open scoped ENNReal

/-- The ideal position marginal in the product host, after returning each coordinate
to the base tile by its integral address. -/
noncomputable def productPositionLaw (q : ℕ) : Measure (Fin q → ℍ) :=
  Measure.pi fun _ => Frame.positionLaw 0

/-- A common linear probability estimate for every quotient level and every endpoint
pair in the product. The number of surface factors enters only by the union bound. -/
theorem product_rounding_test : ∃ C ≥ (0 : ℝ), ∀ (q : ℕ) (r : ℝ), 0 < r → 4*r ≤ 1 →
    ∃ T : Set (Fin q → ℍ), IsOpen T ∧ productPositionLaw q (frontier T) = 0 ∧
      productPositionLaw q T ≤ ENNReal.ofReal (q*C*r) ∧
      ∀ d (x y : Fin q → Surface (d+1)), (∀ i, dist (x i) (y i) ≤ r) →
        (fun i => roundedSite d (x i)) ≠ (fun i => roundedSite d (y i)) →
        (fun i => relativePosition d (x i)) ∈ T := by
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let m := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hm : m ≠ ∞ := ENNReal.inv_ne_top.mpr (Frame.planeTile_volume_ne_zero 0)
  refine ⟨m.toReal*K,by positivity,?_⟩
  intro q r hr hr'
  obtain ⟨S,ho,hn,hp,hc⟩ := hT r hr hr'
  let E (i : Fin q) := (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' S
  let T := ⋃ i, E i
  have he (i : Fin q) : MeasurePreserving (Function.eval i) (productPositionLaw q) (Frame.positionLaw 0) :=
    measurePreserving_eval (fun _ => Frame.positionLaw 0) i
  have hnull : Frame.positionLaw 0 (frontier S) = 0 := by
    apply le_zero_iff.mp
    exact (Frame.positionLaw_le 0 _).trans (by simp [hn])
  have hmass : Frame.positionLaw 0 S ≤ ENNReal.ofReal (m.toReal*K*r) := by
    calc
      Frame.positionLaw 0 S ≤ m * volume S := Frame.positionLaw_le 0 S
      _ ≤ m * ENNReal.ofReal (K*r) := by gcongr
      _ = ENNReal.ofReal (m.toReal*K*r) := by
        rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm]
  refine ⟨T,isOpen_iUnion (fun i => ho.preimage (continuous_apply i)),?_,?_,?_⟩
  · have hsub : frontier T ⊆ ⋃ i, frontier (E i) := by
      simpa [T] using (Finset.univ : Finset (Fin q)).frontier_biUnion_subset E
    apply measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    have hfront : frontier (E i) ⊆ (Function.eval i : (Fin q → ℍ) → ℍ) ⁻¹' frontier S :=
      (show Continuous (Function.eval i : (Fin q → ℍ) → ℍ) from continuous_apply i).frontier_preimage_subset S
    apply measure_mono_null hfront
    rw [(he i).measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet, hnull]
  · calc
      _ ≤ ∑ i : Fin q, productPositionLaw q (E i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin q, ENNReal.ofReal (m.toReal*K*r) := Finset.sum_le_sum fun i _ => by
        rw [(he i).measure_preimage ho.measurableSet.nullMeasurableSet]; exact hmass
      _ = _ := by simp [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  · intro d x y hxy hne
    obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! h
      exact hne (funext h)
    exact mem_iUnion.mpr ⟨i,hc d _ _ (hxy i) hi⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteMotionNeighbors
section
/-!
# Uniform fan-in and fan-out at the final site rounding

Fix a segment radius and a denominator. The source point determines one source
site, and the motion sends its neighborhood into a bounded neighborhood of
the image of that site. Conversely, every destination site has a fixed finite
number of inverse images. Lifting its neighborhood to those points bounds
the number of possible source tiles independently of the level and pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped Classical

/-- The surface address at any specified positive level, including noncanonical sums
of depths. -/
noncomputable def addressAt : (d : ℕ) → 0 < d → Surface d → Deck d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => surfaceAddress d

/-- The surface site of an address at any positive level. -/
noncomputable def siteAt : (d : ℕ) → 0 < d → Deck d → Surface d
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | d+1, _ => deckSite d

/-- Every endpoint is within a fixed distance of its own site, uniformly in the depth. -/
theorem uniform_site_distance : ∃ R ≥ (0:ℝ), ∀ d (x : Surface (d+1)), dist x (roundedSite d x) ≤ R := by
  obtain ⟨R,hR,hb⟩ := dirichlet_bounded 1
  refine ⟨R,hR,?_⟩
  rintro d ⟨x⟩
  let u := Frame.toBaseTile x
  change dist (projectPoint _ x) (projectPoint _ (gammaSL 1 u⁻¹ • I)) ≤ R
  apply (dist_projectPoint_le _ _ _).trans
  rw [← dist_smul (gammaSL 1 u),map_inv,smul_inv_smul]
  exact hb (toBaseTile_mem x).1

private theorem site_distance_all : ∃ R ≥ (0:ℝ), ∀ l (hl : 0 < l) (x : Surface l),
    dist x (siteAt l hl (addressAt l hl x)) ≤ R := by
  obtain ⟨R,hR,h⟩ := uniform_site_distance
  refine ⟨R,hR,?_⟩
  rintro (_|l) hl x
  · omega
  · exact h l x

private theorem rounding_moves_all (r : ℝ) : ∃ M : Finset (gamma 1), ∀ l (hl : 0 < l)
    (x y : Surface l), dist x y ≤ r → ∃ m ∈ M,
      addressAt l hl y = addressAt l hl x * (m : Deck l) := by
  obtain ⟨_,M,_,_,h⟩ := finite_rounding_moves r
  refine ⟨M,?_⟩
  rintro (_|l) hl x y hxy
  · omega
  · exact h l x y hxy

/-- Uniform forward and inverse tile neighborhoods for moving all points within `ρ`
of a source point. The choices cover every possible source and endpoint at once. -/
theorem single_motion_neighbors (ρ : ℝ) (a : ℕ) : ∃ N : ℕ, ∀ d {g : SL} (hg : Clears g a),
    ∃ (forward : Deck (d+2+2*a) → Finset (Deck (d+2)))
      (backward : Deck (d+2) → Finset (Deck (d+2+2*a))),
      (∀ s, (forward s).card ≤ N) ∧ (∀ t, (backward t).card ≤ N) ∧
      ∀ x y : Surface (d+2+2*a), dist x y ≤ ρ →
        let s := addressAt (d+2+2*a) (by omega) x
        let t := addressAt (d+2) (by omega) (surfaceMotion hg (d+2) y)
        t ∈ forward s ∧ s ∈ backward t := by
  classical
  obtain ⟨R,_,hR⟩ := site_distance_all
  obtain ⟨M,hM⟩ := rounding_moves_all (R+ρ)
  let D : ℕ := (7^3)^(2*a)
  refine ⟨D*M.card,?_⟩
  intro d g hg
  let inLevel := d+2+2*a
  let outLevel := d+2
  let f := surfaceMotion hg (d+2)
  let X (t : Deck (d+2)) := {z : Surface (d+2+2*a) // f z = siteAt outLevel (by dsimp [outLevel]; omega) t}
  have hx (t : Deck (d+2)) : Nat.card (X t) = D := surfaceMotion_card hg d _
  let finX (t : Deck (d+2)) : Fintype (X t) := by
    have : Finite (X t) := Nat.finite_of_card_ne_zero ((hx t).trans_ne (by dsimp [D]; positivity))
    exact Fintype.ofFinite _
  let forward (s : Deck (d+2+2*a)) := M.image (fun m : gamma 1 =>
    addressAt outLevel (by dsimp [outLevel]; omega) (f (siteAt inLevel (by dsimp [inLevel]; omega) s)) * (m : Deck (d+2)))
  let backward (t : Deck (d+2)) := (Finset.univ : Finset (X t × ↥M)).image
    (fun p => addressAt inLevel (by dsimp [inLevel]; omega) p.1.val * (p.2.val : Deck (d+2+2*a)))
  refine ⟨forward,backward,?_,?_,?_⟩
  · intro s
    exact card_image_le.trans (Nat.le_mul_of_pos_left _ (by dsimp [D]; positivity))
  · intro t
    have hc : Fintype.card (X t) = D := (Nat.card_eq_fintype_card.symm).trans (hx t)
    exact card_image_le.trans (by simp [hc])
  · intro x y hxy
    dsimp only
    let z := f y
    let S := addressAt inLevel (by dsimp [inLevel]; omega) x
    let T := addressAt outLevel (by dsimp [outLevel]; omega) z
    have hforward : dist (f (siteAt inLevel (by dsimp [inLevel]; omega) S)) z ≤ R+ρ := by
      apply (surfaceMotion_dist_le hg _ _ _).trans
      have hxR := hR inLevel (by dsimp [inLevel]; omega) x
      rw [dist_comm] at hxR
      exact (dist_triangle _ x y).trans (add_le_add hxR hxy)
    obtain ⟨m,hm,e⟩ := hM outLevel (by dsimp [outLevel]; omega) _ _ hforward
    have hback : siteAt outLevel (by dsimp [outLevel]; omega) T ∈ Metric.closedBall (f x) (R+ρ) := by
      have hzR := hR outLevel (by dsimp [outLevel]; omega) z
      rw [dist_comm] at hzR
      have hzX : dist z (f x) ≤ ρ := by
        rw [dist_comm]; exact (surfaceMotion_dist_le hg _ _ _).trans hxy
      exact (dist_triangle _ z _).trans (add_le_add hzR hzX)
    rw [← surfaceMotion_closedBall hg (d+2) x] at hback
    obtain ⟨w,hw,hwf⟩ := hback
    obtain ⟨v,hv,ev⟩ := hM inLevel (by dsimp [inLevel]; omega) w x hw
    exact ⟨mem_image.mpr ⟨m,hm,e.symm⟩,
      mem_image.mpr ⟨(⟨w,hwf⟩,⟨v,hv⟩),mem_univ _,ev.symm⟩⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
private theorem product_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] [DecidableEq I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) := by
  classical
  obtain ⟨B,hB⟩ := single_motion_neighbors ρ a
  refine ⟨B^(Fintype.card I),?_⟩
  intro d g hg
  choose f b hf hb hr using fun k => hB d (hg k)
  let src (t : I → Deck (d+2)) := (Fintype.piFinset (fun k => b k (t k))).filter
    fun s => ∀ k, t k ∈ f k (s k)
  refine ⟨src,?_,?_,?_⟩
  · intro t
    apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
    exact prod_le_prod fun k _ => hb k _
  · intro s
    apply (card_le_card (t := Fintype.piFinset (fun k => f k (s k))) ?_).trans
    · rw [Fintype.card_piFinset,← Finset.card_univ,← Finset.prod_const]
      exact prod_le_prod fun k _ => hf k _
    · intro t ht
      exact Fintype.mem_piFinset.mpr (mem_filter.mp (mem_filter.mp ht).2).2
  · intro x y hxy
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun k => (hr k _ _ (hxy k)).2),
      fun k => (hr k _ _ (hxy k)).1⟩

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem finite_product_motion_neighbors (ρ : ℝ) (a : ℕ) (I : Type*) [Fintype I] : ∃ N : ℕ,
    ∀ d (g : I → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (I → Deck (d+2)) → Finset (I → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : I → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a I

/-- The same relation simultaneously controls all coordinates of the product host. -/
theorem product_motion_neighbors (ρ : ℝ) (a q : ℕ) : ∃ N : ℕ,
    ∀ d (g : Fin q → SL) (hg : ∀ k, Clears (g k) a),
      ∃ sources : (Fin q → Deck (d+2)) → Finset (Fin q → Deck (d+2+2*a)),
        (∀ t, (sources t).card ≤ N) ∧
        (∀ s, (Finset.univ.filter fun t => s ∈ sources t).card ≤ N) ∧
        ∀ x y : Fin q → Surface (d+2+2*a), (∀ k, dist (x k) (y k) ≤ ρ) →
          (fun k => addressAt (d+2+2*a) (by omega) (x k)) ∈
            sources (fun k => addressAt (d+2) (by omega) (surfaceMotion (hg k) (d+2) (y k))) :=
  product_neighbors ρ a (Fin q)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzMoves
section
/-!
# Allowed site moves in the actual product cover

A site has one congruence address in each surface factor. All nonidentity site
moves with displacement at most a fixed constant form a finite set, independent
of the level. The constant can be chosen to include both routing generators and
all outcomes of rounding a sufficiently short segment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane Set Matrix BorderVNP.Epoch

variable {I : Type*} [Fintype I]

/-- The base site in the product universal cover. -/
def productOrigin (I : Type*) : HyperbolicHost I := WithLp.toLp 2 (fun _ => UpperHalfPlane.I)

/-- An integral site translation moves every coordinate by its own quaternion. -/
noncomputable def translatePoint (s : I → gamma 1) (x : HyperbolicHost I) : HyperbolicHost I :=
  WithLp.toLp 2 (fun i => gammaSL 1 (s i) • x i)

/-- The distance between product points is invariant under the integral translation. -/
theorem translatePoint_isometry (s : I → gamma 1) : Isometry (translatePoint s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, host_dist_sq,host_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (dist_smul (gammaSL 1 (s i)) (x i) (y i)))

/-- Displacement of a site move upstairs, before passing to any particular quotient. -/
noncomputable def moveLength (s : I → gamma 1) : ℝ :=
  dist (productOrigin I) (translatePoint s (productOrigin I))

/-- Freeness identifies exactly the moves of positive length. -/
theorem moveLength_pos {s : I → gamma 1} : 0 < moveLength s ↔ s ≠ 1 := by
  rw [moveLength,dist_pos]
  constructor
  · intro h he
    apply h
    subst s
    apply PiLp.ext
    intro i
    change UpperHalfPlane.I = gammaSL 1 1 • UpperHalfPlane.I
    simp
  · intro h he
    apply h
    funext i
    exact eq_one_of_fix (s i) UpperHalfPlane.I (congrArg (fun x : HyperbolicHost I => x i) he.symm)

private theorem finite_choices {G : Type*} {s : Set G} (h : s.Finite) :
    (Set.pi univ (fun _ : I => s)).Finite := by
  classical
  have := h.fintype
  apply (finite_range (fun a : I → s => fun i => (a i).val)).subset
  intro a ha
  exact ⟨fun i => ⟨a i,ha i (mem_univ i)⟩,rfl⟩

/-- All bounded-displacement integral product moves form a finite catalog. -/
theorem finite_bounded_moves (L : ℝ) : {s : I → gamma 1 | moveLength s ≤ L}.Finite := by
  have h := finite_sites 1 (ProperSpace.isCompact_closedBall UpperHalfPlane.I L)
  apply (finite_choices (I := I) h).subset
  intro s hs i _
  change dist (gammaSL 1 (s i) • UpperHalfPlane.I) UpperHalfPlane.I ≤ L
  rw [dist_comm]
  exact (PiLp.dist_apply_le (productOrigin I) (translatePoint s (productOrigin I)) i).trans hs

/-- Positive-length allowed moves at a prescribed displacement budget. -/
noncomputable def allowedMoves (I : Type*) [Fintype I] (L : ℝ) : Finset (I → gamma 1) := by
  classical
  exact (finite_bounded_moves (I := I) L).toFinset.erase 1

/-- The catalog admits every nontrivial displacement up to and including its budget. -/
theorem mem_allowedMoves {L : ℝ} {s : I → gamma 1} :
    s ∈ allowedMoves I L ↔ s ≠ 1 ∧ moveLength s ≤ L := by
  classical
  rw [allowedMoves,Finset.mem_erase,(finite_bounded_moves _).mem_toFinset]; rfl

/-- Rounding each factor produces the product tile address of an endpoint. -/
noncomputable def productAddress (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- Reduction of an integral product move to any cover level. -/
def reduceMove (d : ℕ) (s : I → gamma 1) : I → Deck (d+1) := fun i => (s i : Deck (d+1))

/-- At one level-independent budget, all routing generators and all nonlocal outcomes of
rounding a segment of length at most `h` belong to the same allowed-move catalog. -/
theorem exists_move_budget (h : ℝ) : ∃ L : ℝ, 0 < L ∧
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ d (x y : SurfaceHost I (d+1)), dist x y ≤ h → productAddress d x ≠ productAddress d y →
      ∃ s ∈ allowedMoves I L, productAddress d y = productAddress d x * reduceMove d s := by
  classical
  obtain ⟨_,M,_,_,hM⟩ := finite_rounding_moves h
  let G := {u : gamma 1 | u = 1 ∨ u.val ∈ routingGenerators}
  have hG : G.Finite := (Set.finite_singleton 1).union
    (routingGenerators.finite_toSet.preimage Subtype.val_injective.injOn)
  let T := Set.pi univ (fun _ : I => G ∪ (M : Set (gamma 1)))
  have hT : T.Finite := finite_choices (I := I) (hG.union M.finite_toSet)
  obtain ⟨b,hb⟩ := (hT.image (moveLength (I := I))).bddAbove
  let L := max b 0 + 1
  have bound (s : I → gamma 1) (hs : s ∈ T) : moveLength s ≤ L :=
    (hb ⟨s,hs,rfl⟩).trans ((le_max_left b 0).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨L,by dsimp [L]; positivity,?_,?_⟩
  · intro s hs hg
    exact mem_allowedMoves.mpr ⟨hs,bound _ (fun i _ => Or.inl (hg i))⟩
  · intro d x y hxy hne
    choose s hs he using (fun i => hM d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy))
    have heq : productAddress d y = productAddress d x * reduceMove d s := funext he
    have hn : s ≠ 1 := by
      intro h
      apply hne
      rw [heq,h]
      funext i
      change surfaceAddress d (x i) = surfaceAddress d (x i) * ((1 : gamma 1) : Deck (d+1))
      simp
    exact ⟨s,mem_allowedMoves.mpr ⟨hn,bound _ (fun i _ => Or.inr (hs i))⟩,heq⟩

/-- Uniformly at every sufficiently deep level, the product site wire has exactly its
catalogued length, whatever its initial address. -/
theorem eventually_move_length (L : ℝ) : ∃ l, ∀ d ≥ l, ∀ a : I → gamma 1,
    ∀ s ∈ allowedMoves I L,
      dist (productProjection d (translatePoint a (productOrigin I)))
        (productProjection d (translatePoint a (translatePoint s (productOrigin I)))) = moveLength s := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) L
  refine ⟨l,?_⟩
  intro d hd a s hs
  let x := translatePoint a (productOrigin I)
  let y := translatePoint a (translatePoint s (productOrigin I))
  have hlen : dist x y = moveLength s := (translatePoint_isometry a).dist_eq _ _
  have hL : 0 ≤ L := (dist_nonneg.trans hlen.le).trans (mem_allowedMoves.mp hs).2
  have hy : y ∈ Metric.closedBall x L := by rw [Metric.mem_closedBall,dist_comm,hlen]; exact (mem_allowedMoves.mp hs).2
  exact ((hl d hd x).dist_eq ⟨x,Metric.mem_closedBall_self hL⟩ ⟨y,hy⟩).trans hlen

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochNeighbors
section
/-!
# Uniformly bounded neighborhoods for the concrete output midpoints

The same finite list of relative deck moves works on every sufficiently deep
level. A source and destination within a fixed radius have tile addresses
related by one such move per surface factor. In particular, expanding a seed
into its actual paid profile changes the tile concentration by a bounded
factor independent of the number of tiles and of the wire widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover Shortening Crossing Finset
open scoped Classical

variable {I T B : Type*} [Fintype I] [Group T] [Fintype T] [Fintype B]

/-- Donor addresses for an output tile: all relative bins of any tile that can
reach the output by one of the finite list of local moves. -/
noncomputable def donorNeighbors (moves : Finset T) (o : T) : Finset (T × B) :=
  (moves.image (fun m => o*m⁻¹)) ×ˢ Finset.univ

omit [Fintype T] in
/-- The number of eligible donor addresses is uniform in the output tile. -/
theorem donorNeighbors_card (moves : Finset T) (o : T) :
    (donorNeighbors (B := B) moves o).card ≤ moves.card * Fintype.card B := by
  rw [donorNeighbors, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

omit [Fintype T] in
/-- A local move puts the donor in the destination's bounded list. -/
theorem mem_donorNeighbors (moves : Finset T) {m : T} (hm : m ∈ moves) {a : T × B} {o : T}
    (ho : o = a.1*m) : a ∈ donorNeighbors moves o :=
  mem_product.mpr ⟨mem_image.mpr ⟨m,hm,by rw [ho,mul_inv_cancel_right]⟩,mem_univ _⟩

/-- Each donor can enter at most one output tile per move. -/
theorem donorNeighbors_fanOut (moves : Finset T) (a : T × B) :
    (univ.filter fun o => a ∈ donorNeighbors moves o).card ≤ moves.card := by
  apply (card_le_card (t := moves.image (fun m => a.1*m)) ?_).trans card_image_le
  intro o ho
  obtain ⟨m,hm,ha⟩ := mem_image.mp (mem_product.mp (mem_filter.mp ho).2).1
  exact mem_image.mpr ⟨m,hm,by rw [← ha,inv_mul_cancel_right]⟩

variable {d : ℕ}

/-- The tile name of a position in the product quotient. -/
noncomputable def productTileName (d : ℕ) (x : SurfaceHost I (d+1)) : I → Deck (d+1) :=
  fun i => surfaceAddress d (x i)

/-- A single multiplicity bound works for the tile names of all nearby point
pairs in every cover, including product directions with zero components. -/
theorem exists_local_deck_moves (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ moves : Finset (I → Deck (d+1)), moves.card ≤ M ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
        ∃ m ∈ moves, productTileName d y = productTileName d x * m := by
  classical
  obtain ⟨_,base,_,_,h⟩ := finite_rounding_moves ρ
  refine ⟨base.card ^ Fintype.card I, ?_⟩
  intro d
  let project (f : I → ↥base) (i : I) : Deck (d+1) := ((f i).val : Deck (d+1))
  let moves := univ.image project
  refine ⟨moves,?_,?_⟩
  · exact card_image_le.trans (by simp)
  · intro x y hxy
    choose m hm he using fun i => h d (x i) (y i) ((PiLp.dist_apply_le x y i).trans hxy)
    let f (i : I) : ↥base := ⟨m i,hm i⟩
    exact ⟨project f,mem_image_of_mem _ (mem_univ f),funext he⟩

variable {D : ℕ}

/-- Every inserted site, including local selector boxes, lies within one
radius of the representative crossing center in the lifted hyperbolic host. -/
theorem SeedChart.dist_atSite_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) : dist (c.atSite z) c.center ≤ c.radius := by
  rw [show c.center = shiftTo c.center (productChart 0) from (shiftTo_chart_zero _).symm]
  change dist (shiftTo c.center (productChart (c.radius • c.axes z)))
    (shiftTo c.center (productChart 0)) ≤ _
  rw [(shiftTo_isometry _).dist_eq]
  apply (productChart_dist_le _ _).trans
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,c.axes.norm_map]
  exact mul_le_of_le_one_right hr hz

/-- The intended geodesic terminal is exactly one radius from the seed center. -/
theorem SeedChart.dist_atTerminal_center (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (p : Fin D × Bool) : dist (c.atTerminal p) c.center = c.radius := by
  have h0 (u : PiLp 2 (fun _ : I => ℂ)) : productLine u 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (u i)) (0 * ‖u i‖) = tangentChart 0
    simp [tangentLine]
  let v := c.axes (antipodalPosition p)
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖antipodalPosition p‖ from c.axes.norm_map _]
    rcases p with ⟨i,b⟩; cases b <;> simp [antipodalPosition]
  calc
    _ = dist (shiftTo c.center (productLine v c.radius)) (shiftTo c.center (productLine v 0)) := by
      rw [h0,shiftTo_chart_zero]; rfl
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,sub_zero,abs_of_nonneg hr,hv,mul_one]

/-- A midpoint of a new quotient cable stays within a bounded neighborhood
when both endpoints are near the representative. This needs only the two
actual endpoint distances; the network may have cycles winding in the quotient. -/
theorem midpoint_near_center {Q : Type*} [PseudoMetricSpace Q] {a b o mid : Q}
    {r err : ℝ} (ha : dist a o ≤ r) (hb : dist b o ≤ r+err)
    (hm : dist mid a ≤ dist a b / 2) :
    dist mid o ≤ 2*r + err/2 := by
  have htriangle := dist_triangle a o b
  rw [dist_comm o b] at htriangle
  linarith only [dist_triangle mid a o, htriangle,ha,hb,hm]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSewnLocality
section
/-!
# Midpoint locality for the quotient profile

No common lift of the pack is required. The seed's inserted sites share
one local chart, and each old endpoint has its own close lift. The quotient
projection contracts distances. These facts place each new midpoint in the
bounded deck neighborhood of the seed's donor tile, independently of the
profile and of the number of slots in the old cable interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Epoch Cover Crossing Finset
open scoped Classical

variable {I B : Type} [Fintype I] [Fintype B] {D : ℕ} {d : ℕ}

/-- Any internal profile cable, including selector and feeder cables,
has its quotient midpoint within twice the radius of the projected center. -/
theorem SeedChart.internal_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v w : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π (c.atSite w)) / 2) :
    dist mid (π c.center) ≤ 2*c.radius := by
  have h1 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)
  have h2 := (hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr w hw)
  simpa using midpoint_near_center (err := 0) h1 (by simpa using h2) hm

/-- A hook joins an inserted site to the projection of a separately lifted
old endpoint. Its midpoint is in the same bounded deck neighborhood. -/
theorem SeedChart.hook_midpoint_distance (c : SeedChart I D) (hr : 0 ≤ c.radius)
    (π : HyperbolicHost I → SurfaceHost I (d+1)) (hπ : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (v : EuclideanSpace ℝ (Fin D)) (hv : ‖v‖ ≤ 1) (terminal : Fin D × Bool)
    (lift : HyperbolicHost I) {err : ℝ} (hclose : dist lift (c.atTerminal terminal) ≤ err)
    {mid : SurfaceHost I (d+1)} (hm : dist mid (π (c.atSite v)) ≤
      dist (π (c.atSite v)) (π lift) / 2) :
    dist mid (π c.center) ≤ 2*c.radius + err/2 := by
  apply midpoint_near_center ((hπ _ _).trans (Epoch.SeedChart.dist_atSite_center c hr v hv)) _ hm
  apply (hπ _ _).trans
  have h := dist_triangle lift (c.atTerminal terminal) c.center
  rw [Epoch.SeedChart.dist_atTerminal_center c hr] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- For a fixed locality radius, both the degree of the tile-address relation
and its reverse degree have uniform bounds at all quotient levels. Any chosen
pair of points in this radius automatically meets the membership requirement
of the sewn-profile concentration theorem. -/
theorem quotient_seed_neighbors (ρ : ℝ) :
    ∃ M : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1)) × B),
      (∀ o, (near o).card ≤ M * Fintype.card B) ∧
      (∀ a, (univ.filter fun o => a ∈ near o).card ≤ M) ∧
      ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ → ∀ b : B,
        (productTileName d x,b) ∈ near (productTileName d y) := by
  obtain ⟨M,hM⟩ := exists_local_deck_moves (I := I) ρ
  refine ⟨M,?_⟩
  intro d
  obtain ⟨moves,hcard,h⟩ := hM d
  refine ⟨donorNeighbors moves,fun o => (donorNeighbors_card moves o).trans
    (Nat.mul_le_mul_right _ hcard),?_,?_⟩
  · intro a
    convert! (donorNeighbors_fanOut moves a).trans hcard using 2
    ext o
    simp
  · intro x y hxy b
    obtain ⟨m,hm,he⟩ := h x y hxy
    exact mem_donorNeighbors moves hm he

end Shortening

end BorderVNP
end Computability
end OAI
end
