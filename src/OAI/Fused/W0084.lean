-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0066
import OAI.Fused.W0061
import OAI.Fused.W0048
import OAI.Fused.B0299x2
import OAI.Fused.W0046
import OAI.Fused.W0072a
import OAI.Fused.W0059
import OAI.Fused.W0038
import OAI.Fused.W0026b
import OAI.Fused.B0375x0

-- SOURCE OAI.Computability.BorderVNP.DiagonalExteriorParsedPrefixes
section
/-! # Parsing physical exterior and substituted-index fields before the private validation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "X" => {ext : Exterior R r link → Bool // PositiveExterior G args live w ext}
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (S x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- Actual per-team native preparations at one specified substituted raw
word. The prepared local pins are numbered in the physically booted width. -/
abbrev pinnedPreps (id : TableEntry axes box lanes selectors symbols → ℕ) (x : X) (i : Fin d → Bool) :=
  (u : Fin (R+1)) → SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins
    ((Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool)) ((G.jointGuess ib hb sb).symm i u))

/-- Recover one substituted raw word and one full parsed public header from every
joint pre-call history. Its other external bits and every native preparation are retained. -/
noncomputable def parsedPrefixEquiv :
    ((x : X) × ((u : Fin (R+1)) → (S x u).Prefix id)) ≃
      Σ i : Fin d → Bool, Σ p : Fields, Σ ext : HeaderExterior L p.bits,
        pinnedPreps G args live S ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i := by
  let E := headers
  let split (i : Fin d → Bool) :=
    (Equiv.sigmaCongrLeft' (β:=fun x : X => pinnedPreps G args live S ib hb sb pinWidth id x i) E).trans
      (Equiv.sigmaAssoc fun p ext => pinnedPreps G args live S ib hb sb pinWidth id (E.symm ⟨p,ext⟩) i)
  let sectionMap (x : X) := G.jointPrefixes ib hb sb fun u digits =>
    SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins
      ((Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool)) digits)
  let retitle (x : X) := Equiv.piCongrRight fun u => (Equiv.sigmaCongrLeft
    (β:=SignedPreps id (S x u).pub (S x u).routines gen n (S x u).bank (S x u).memory (S x u).pins)
    (Equiv.arrowCongr (finCongr (pinWidth x u).symm) (Equiv.refl Bool))).symm
  let swap : (Σ x : X, Σ i : Fin d → Bool, pinnedPreps G args live S ib hb sb pinWidth id x i) ≃
      (Σ i : Fin d → Bool, Σ x : X, pinnedPreps G args live S ib hb sb pinWidth id x i) :=
    ⟨fun a => ⟨a.2.1,a.1,a.2.2⟩,fun a => ⟨a.2.1,a.1,a.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact ((Equiv.sigmaCongrRight fun x => (retitle x).trans (sectionMap x)).trans swap).trans (Equiv.sigmaCongrRight split)

end TeamContraction

namespace TeamContraction.JointHeader.PositiveFields

open Cube.Physical
variable {reserve axes groups cap teams dim tally : ℕ} {Hist : Type}
    (code : Hist ↪ (Fin reserve → Bool))
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally
local notation "Cube" => Broadcast axes groups cap
local notation "Claim" => (Fin (teams*dim*tally) → Bool)

/-- A successful physical preparation fixes its genuine geometry history;
the cube declaration and subtotal digits are retained verbatim. -/
noncomputable def historyFieldsEquiv (F : Fields → Type) (recognized : ∀ p, F p → ∃ q, code q=p.profile) :
    (Σ p : Fields, F p) ≃ (Σ q : Hist, Σ cube : Cube, Σ claim : Claim, F ⟨code q,cube,claim⟩) := by
  let source := Σ q : Hist, Σ cube : Cube, Σ claim : Claim, F ⟨code q,cube,claim⟩
  let restore (a : source) : Σ p : Fields, F p := ⟨⟨code a.1,a.2.1,a.2.2.1⟩,a.2.2.2⟩
  refine (Equiv.ofBijective restore ⟨?_,?_⟩).symm
  · rintro ⟨q,c,d,x⟩ ⟨q',c',d',y⟩ same
    obtain ⟨fields,vals⟩ := Sigma.mk.inj same
    obtain rfl : q=q' := code.injective (congrArg PositiveFields.profile fields)
    obtain rfl : c=c' := congrArg PositiveFields.cube fields
    obtain rfl : d=d' := congrArg PositiveFields.subtotals fields
    obtain rfl := eq_of_heq vals
    rfl
  · rintro ⟨⟨p,c,d⟩,x⟩
    obtain ⟨q,eq⟩ := recognized ⟨p,c,d⟩ x
    change code q=p at eq
    subst p
    exact ⟨⟨q,c,d,x⟩,rfl⟩

end TeamContraction.JointHeader.PositiveFields

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (S x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

local notation3 (prettyPrint := false) "runs(" i "," p ")" => ((ext : HeaderExterior L (PositiveFields.bits p)) ×
  pinnedPreps G args live S ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i)

private def swapFields {A B : Type} (F : A → B → Type) :
    (Σ a : A, Σ b : B,F a b) ≃ (Σ b : B, Σ a : A,F a b) :=
  ⟨fun x => ⟨x.2.1,x.1,x.2.2⟩,fun x => ⟨x.2.1,x.1,x.2.2⟩,fun _ => rfl,fun _ => rfl⟩

/-- Compose the actual substituted pin and parsed exterior with the genuine
profile checker and the pre-call route/report reconstruction at each fixed
profile and subtotal bank. All candidate subtotal words remain in this
unfiltered prefix domain. -/
noncomputable def jointPreparedFields {Hist : Type} {Route : Hist → Type}
    {Report : (i : Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ i (p : Fields), runs(i,p) → ∃ q, code q=p.profile)
    (routed : ∀ i q (claim : Claim), (Σ c : Cube,runs(i,(⟨code q,c,claim⟩ : Fields))) ≃
      Σ v : Route q,Report i q v) :
    ((x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext}) × ((u : Fin (R+1)) → (S x u).Prefix id)) ≃ PreparedFields (Fin d → Bool) Hist Claim Route Report := by
  let parse := parsedPrefixEquiv (id:=id) G args live L fixed hw size base fit width S ib hb sb pinWidth
  refine parse.trans (Equiv.sigmaCongrRight fun i => ?_)
  let profile := PositiveFields.historyFieldsEquiv code (fun p : Fields => runs(i,p)) (valid i)
  refine profile.trans (Equiv.sigmaCongrRight fun q => ?_)
  let swap := swapFields (fun (c : Cube) (claim : Claim) => runs(i,(⟨code q,c,claim⟩ : Fields)))
  exact ((swap.trans (Equiv.sigmaCongrRight (routed i q))).trans (swapFields (fun (_ : Claim) v => Report i q v))).trans
    (Equiv.sigmaCongrRight fun v => Equiv.sigmaEquivProd Claim (Report i q v))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedParsedFields
section
/-! # Recovering the actual header and pin on joint pre-call support -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube

variable {X : Type} {R n w axes box lanes selectors symbols : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {positive support : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)
    (prepared : ∀ x : {x // positive x}, support x.val ↔ jointSupport id (U x))
    (T : {x // positive x ∧ support x} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

/-- The pre-call domain used by the signed contraction is restricted to
shared wires at which every team can return. Removing that restriction after
choosing the whole tuple of returns preserves the wires and every return. -/
noncomputable def positivePrefixes :
    JointBeforeCells T ≃ ((x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id)) := by
  let e : {x // positive x ∧ support x} ≃ {x : {x // positive x} // jointSupport id (U x)} :=
    ⟨fun x => ⟨⟨x.val,x.property.1⟩,(prepared _).1 x.property.2⟩,
     fun x => ⟨x.val.val,x.val.property,(prepared x.val).2 x.property⟩,fun _ => rfl,fun _ => rfl⟩
  let retitle := Equiv.sigmaCongrLeft' (β:=fun x => (u : Fin (R+1)) → (T x u).Prefix) e
  exact retitle.trans (supportedPrefixes U (fun x => T (e.symm x)) fun x u => same (e.symm x) u)

/-- Every physical exterior bit survives the inverse reindexing. -/
theorem positivePrefixes_symm_wire (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id)) :
    ((positivePrefixes U prepared T same).symm a).1.val = a.1.val := rfl

private theorem castPrefixReturn {A B : PinStart gen n w} (eqn : A=B) (v : A.Prefix id) :
    ((Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) eqn) v).2.val) = v.2.val := by
  subst B
  rfl

private theorem castPrefixDigits {A B : PinStart gen n w} (eqn : A=B) (v : A.Prefix id) :
    List.ofFn ((Equiv.cast (congrArg (fun z : PinStart gen n w => z.Prefix id) eqn) v).1) = List.ofFn v.1 := by
  subst B
  rfl

/-- Support proofs leave the actual returned chronological trace and memory intact. -/
theorem positivePrefixes_symm_return (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) : (((positivePrefixes U prepared T same).symm a).2 u).2.val = (a.2 u).2.val := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefixReturn (same x u).symm (a.2 u)

/-- Every actual pin guess retains its original physical digit order. -/
theorem positivePrefixes_symm_digits (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) : List.ofFn (((positivePrefixes U prepared T same).symm a).2 u).1 = List.ofFn (a.2 u).1 := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefixDigits (same x u).symm (a.2 u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

/-- The entire remaining physical exterior and its actual returning
preparations at a specified raw pin and parsed positive header. -/
abbrev ParsedPreCall (id : TableEntry axes box lanes selectors symbols → ℕ)
    (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally) :=
  (ext : HeaderExterior L p.bits) × pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p,ext⟩) i

variable {Hist : Type} {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally),
      ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i p → ∃ q, code q=p.profile)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i ⟨code q,c,claim⟩) ≃
      Σ v : Route q,Report i q v)

local notation3 (prettyPrint := false) "prep" => jointPreparedFields (id := id) (gen := gen) G args live L fixed hw size base fit width U ib hb sb
  pinWidth code valid routed

/-- Inverse decoding restores the entire physical exterior supplied by the
routing inverse, including every relay bit and every unused packet position. -/
theorem jointPreparedFields_symm_wire (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) :
    ((prep).symm ⟨i,q,v,c,a⟩).1.val = ((routed i q c).symm ⟨v,a⟩).2.1.val := rfl

/-- The receiver sees this same published profile, cube declaration and
subtotal bank on each participating link of a restored shared history. -/
theorem jointPreparedFields_symm_header (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (block : Block (R+1)) :
    observed L ((prep).symm ⟨i,q,v,c,a⟩).1.val block =
      ((⟨code q,((routed i q c).symm ⟨v,a⟩).1,c⟩ : Fields)).bits := by
  rw [jointPreparedFields_symm_wire]
  exact ((routed i q c).symm ⟨v,a⟩).2.1.property block

/-- The restored preparation uses precisely this raw substituted index at
the lead team; all other teams use the unique empty guess. -/
theorem jointPreparedFields_symm_pin (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (prep).symm ⟨i,q,v,c,a⟩
    (z.2 u).1 = (Equiv.arrowCongr (finCongr (pinWidth z.1 u).symm) (Equiv.refl Bool))
      ((G.jointGuess ib hb sb).symm i u) := rfl

/-- The returned trace, registers and RAM are those reconstructed by the
routing inverse. In particular this reindexing adds no private decisions. -/
theorem jointPreparedFields_symm_return (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (prep).symm ⟨i,q,v,c,a⟩
    (z.2 u).2.val = (((routed i q c).symm ⟨v,a⟩).2.2 u).val := rfl

variable {support : (Exterior R r link → Bool) → Prop}
    (prepared : ∀ x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext},
      support x.val ↔ PinStart.jointSupport id (U x))
    (T : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext ∧ support ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

/-- The joint pre-call histories used by the actual clocked bodies, including
the physical-support restriction in the positive sum. The inverse supplies a
genuine reaching preparation for each team at its actual substituted pin. -/
noncomputable def supportedPreparedFields :
    JointBeforeCells T ≃ PreparedFields (Fin d → Bool) Hist Claim Route Report :=
  (PinStart.positivePrefixes U prepared T same).trans prep

local notation3 (prettyPrint := false) "decoded" => supportedPreparedFields G args live L fixed hw size base fit width
  U ib hb sb pinWidth code valid routed prepared T same

/-- On supported physical teams, inverse decoding gives the exact original
complete exterior, including all the unobserved routing and padding positions. -/
theorem supportedPreparedFields_symm_wire (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) :
    ((decoded).symm ⟨i,q,v,c,a⟩).1.val = ((routed i q c).symm ⟨v,a⟩).2.1.val := rfl

/-- The real supported team path has the very trace, register file and memory
reconstructed by the routed return for this pin, history and proposed subtotal. -/
theorem supportedPreparedFields_symm_return (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    (z.2 u).2.val = (((routed i q c).symm ⟨v,a⟩).2.2 u).val :=
  PinStart.positivePrefixes_symm_return U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u

private theorem ofFn_digits_cast {d e : ℕ} (h : d=e) (f : Fin d → Bool) :
    List.ofFn ((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)) f) = List.ofFn f := by
  subst e
  rfl

/-- The exact pin guessed on the supported team in the inverse image of a
substituted row, with the authentic empty pin stream away from team zero. -/
theorem supportedPreparedFields_symm_digits (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    List.ofFn (z.2 u).1 = List.ofFn ((G.jointGuess ib hb sb).symm i u) := by
  exact (PinStart.positivePrefixes_symm_digits U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u).trans
    (ofFn_digits_cast (pinWidth _ u).symm _)

/-- Reading the decoder in the forward direction identifies all physical
exterior bits and the exact original preparation on every supported team,
including histories whose later contraction weight vanishes. -/
theorem supportedPreparedFields_read (z : JointBeforeCells T) :
    let out := decoded z
    let seen := (routed out.1 out.2.1 out.2.2.2.1).symm ⟨out.2.2.1,out.2.2.2.2⟩
    z.1.val=seen.2.1.val ∧ ∀ u : Fin (R+1),
      (z.2 u).2.val=(seen.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm out.1 u) := by
  obtain ⟨⟨i,q,v,c,a⟩,rfl⟩ := (decoded).symm.surjective z
  dsimp only
  rw [(decoded).apply_symm_apply ⟨i,q,v,c,a⟩]
  exact ⟨supportedPreparedFields_symm_wire G args live L fixed hw size base fit width U ib hb sb pinWidth code
    valid routed prepared T same i q v c a,fun u => ⟨supportedPreparedFields_symm_return G args live L fixed hw size
    base fit width U ib hb sb pinWidth code valid routed prepared T same i q v c a u,
    supportedPreparedFields_symm_digits G args live L fixed hw size base fit width U ib hb sb pinWidth code
      valid routed prepared T same i q v c a u⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeJoinedRows
section
/-! # Joining the real owned call rows of every completed positive team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open scoped Classical

variable {dim box lanes selectors symbols w n teams C : ℕ}
    {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (S : Fin teams → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)

/-- The row owners in global cell order, extended beyond the occupied rows for
the natural-number-indexed native memory. -/
def ownerWord (owner : Fin C → Fin teams) (i : ℕ) :=
  if h : i < C then (owner ⟨i,h⟩).val else 0

/-- The real dispatched cell at its owning team's prefix. In particular, different
teams' bottom report choices are never identified by this construction. -/
noncomputable abbrev cellOfOwner (owner : Fin C → Fin teams) (c : Fin C) :=
  ((S (owner c)).generated (p (owner c))).cell c.val

/-- Recover the true post-serialization roster from the native typed entry that
ends this positive team's actual preparation. -/
theorem ownerTable_at_prefix (u : Fin teams) (f : Frame) (owner : ℕ → ℕ) :
    let T := S u
    let a := p u
    let mac := install gen n T.routines
    let v := (SignedPrep.visitsEquiv id T.pub mac (T.pins a.1).val.2.1 (T.pins a.1).val.2.2).symm a.2
    let cut := SignedPrep.typedParts id T.pub mac v
    ∀ _ : TypedRowsAt gen n T.pub cut.1.val.2.2,
      OwnerTable T.pub cut.1.val.2.2 f owner → OwnerTable T.pub (T.postMemory a) f owner := by
  intro T a mac v cut rows table
  have kept := table.typed rows cut.2
  have state := SignedPrep.typedParts_state id T.pub mac v
  rw [show SignedPrep.visitsEquiv id T.pub mac (T.pins a.1).val.2.1 (T.pins a.1).val.2.2 v = a.2 from
    Equiv.apply_symm_apply _ _] at state
  change OwnerTable T.pub a.2.val.2.2 f owner
  rw [← congrArg Prod.snd state]
  exact kept

/-- A tuple of actual positive preparations enumerates the same finite cells by
physical ordinal. Each cell's logical input is read on its sole owning team.
This applies to every report assignment before the private calls or tally checks. -/
noncomputable def joinOwnedRows (owner : Fin C → Fin teams) (base : Fin teams → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner)) :
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) p where
  Cell := Fin C
  order u := finCongr (congrArg Frame.count (table u).frame)
  owner := owner
  cells := cellOfOwner S p owner
  teamAt u := congrArg Frame.team (table u).frame
  ownerAt u i := by
    have bound : i.val < C := i.isLt.trans_eq (congrArg Frame.count (table u).frame)
    have word := (table u).atRow i.val bound
    rw [ownerWord,dite_eq_left bound] at word
    change readings _ ((Frame.ofMemory _ _).address i.val) = _
    rw [congrArg (fun f : Frame => f.address i.val) (table u).frame]
    exact word
  cellAt u i own := by
    change ((S u).generated (p u)).cell i.val =
      ((S (owner ((finCongr (congrArg Frame.count (table u).frame)) i))).generated
        (p (owner ((finCongr (congrArg Frame.count (table u).frame)) i)))).cell i.val
    rw [own]

/-- The directory and private/end/report bits on the joined cell are precisely
those of its owning team's native generated row at the original ordinal. -/
theorem joined_owned_input (owner : Fin C → Fin teams) (base : Fin teams → ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (ownerWord owner))
    (c : Fin C) : (joinOwnedRows S p owner base table).cells c = ((S (owner c)).generated (p (owner c))).cell c.val :=
  rfl

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSelectorRoster
section
/-! # The selector-dependent physical owner of each joined signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM BorderVNP.Cube Physical Evaluator.PositiveTeam

variable {dim blocks b h K s w : ℕ} {A : Type*} [Fintype A]
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {banks : CellBanks.Layout}
    {orig scheduled : ℕ → ℕ} {decl : LengthDeclaration dim g.groups}
    (select : Packet dim g.groups blocks → Selector dim K h) (pass : passesLengths b s select decl)
    (label : Fin g.cells → Label (dim+1) g.groups) (recv : A → Fin g.cells) (dataWidth : A → ℕ)
    (layout : CellBanks.ScheduleLayout banks g teams) (res : GroupWeights.ScheduleResult g teams orig scheduled)
    (image : GroupWeights.PhysicalImage g orig blocks b K h decl label recv dataWidth)

include pass layout res image

/-- The installed owner column of the cell bank selects the group named by the
passing selector declaration, then reads that group's true greedy team. -/
theorem selected_cell_owner (c : Fin g.cells) :
    banks.written scheduled banks.cells (banks.dest+2*c.val) =
      (greedyOwner teams.r b s label recv dataWidth select (label c (chosen b s select))).val := by
  have axis := congrArg Prod.fst ((passesLengths_iff b s select decl).mp pass)
  change decl.1=chosen b s select at axis
  have stored := (banks.written_at scheduled (show c.val < banks.cells from layout.cells.symm ▸ c.isLt)).1
  have actual := layout.cell_owner res image c
  have group := res.owners _ (label c decl.1).isLt
  have greedy := greedyOwner_stored res select pass label recv dataWidth image (label c decl.1)
  rw [←axis]
  exact stored.trans (actual.trans (group.symm.trans greedy))

/-- A genuine native task roster reading the installed bank has the actual selected
owner at every global ordinal. This uses only the ownership words in the two-word
bank array before the task builder, so arbitrary bottom report bits are permitted. -/
theorem OwnerTable.from_selected_bank {pub : Arg → Word w} {m : Memory w} (l : TypedTaskBuilder.Layout)
    (src : ℕ → ℕ) (team base : ℕ) (id : l.team=team) (baseEq : l.calls=base) (count : l.cells=g.cells)
    (bankBase : l.banks=banks.dest)
    (kept : ∀ c : Fin g.cells, src (banks.dest+2*c.val)=banks.written scheduled banks.cells (banks.dest+2*c.val))
    (old : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src)) :
    OwnerTable pub m ⟨team,base,g.cells⟩
      (ownerWord (fun c => greedyOwner teams.r b s label recv dataWidth select (label c (chosen b s select)))) := by
  refine ⟨old.frame.trans (by rw [id,baseEq,count]),?_⟩
  intro i hi
  let c : Fin g.cells := ⟨i,hi⟩
  have word := old.atRow i (show i < l.cells by rw [count]; exact hi)
  change readings m (i*3+l.calls)=src (l.banks+2*i) at word
  change readings m (i*3+base)=_
  rw [←baseEq,word,bankBase,kept c,ownerWord,dite_eq_left hi]
  exact selected_cell_owner select pass label recv dataWidth layout res image c

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeBirthInputs
section
/-! # The physical birth input at a retained site

The private program consumes incidence words in its actual sorted order.
A site that survives parallel composition, a cable sort and a selected crossing
reads the same original input lanes as the inverse transport of its local table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening DirectoryCircuit Diagonal.CellEntries Site.Programs
open scoped Classical

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (v : N.Site)
  (s : Lineage (Inherited.incoming N v))

/-- The exact word delivered to the immutable birth site, extended by zero
beyond its true input extent so that transport never depends on a width cast. -/
noncomputable def birthInput (x : PowerInput N) : ℕ → Bool :=
  extendWork (s.retention.readInput (inputWords N edges ports v (fun i => x.edges i.val) (fun p => x.ports p.val) ∘ Fin.cast s.size))

/-- Sorting physical cables reuses the old birth checker on the same input vector. -/
theorem birthInput_dense (x : PowerInput (Names.denseLayout N edges)) :
    birthInput (Names.denseLayout N edges) (CutCircuit.denseRows N edges) ports v
      (s.castWidth (dense_incoming N edges v).symm) x =
    birthInput N edges ports v s ((Storage.dense N edges).powerInput x) := by
  apply congrArg (fun a => extendWork (s.retention.readInput a))
  funext j
  exact dense_inputWords N edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast s.size j)

/-- The selected child's raw edge and port words retain their ordinals
inside the disjoint union. -/
theorem birthInput_parallel {k : ℕ} (child : Fin k → Network D P bits) (rows : ∀ i, (child i).Edge ↪ Fin ne)
    (i : Fin k) (a : (child i).Site) (p : Lineage (Inherited.incoming (child i) a))
    (x : PowerInput (Network.parallel child)) :
    birthInput (Network.parallel child) (PublicParallel.parallelName rows) (Parallel.portRows k ports) ⟨i,a⟩
      (p.castWidth (Parallel.incoming_eq child i a).symm) x =
    birthInput (child i) (rows i) ports a p ⟨fun c => x.edges ⟨i,c⟩,fun b => x.ports (i,b)⟩ := by
  apply congrArg (fun z => extendWork (p.retention.readInput z))
  funext j
  exact parallel_inputWords child rows ports i a (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast p.size j)

/-- Renumbering through equal numerical rows preserves every physical birth lane. -/
theorem birthInput_numbered {ne' : ℕ} (edges' : N.Edge ↪ Fin ne') (cap : ne'=ne)
    (num : ∀ c, (edges' c).val = (edges c).val) (x : PowerInput N) :
    birthInput N edges' ports v s x = birthInput N edges ports v s x := by
  subst ne'
  obtain rfl : edges' = edges := DFunLike.ext _ _ fun c => Fin.ext (num c)
  rfl

section Layer

open Shortening.CombiningStep
open private extendWires from OAI.Computability.BorderVNP.PackedInheritedRoundValue
variable {m next : ℕ} [NeZero D] {K : Type} [Field K]
    (e : PaidIdentity K D m) (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (name : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (b : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)
    (prior : Lineage (Inherited.incoming p.layout b))

/-- A physically retained checker reads each old cable band at the selected
successor hook and each external bit at its original port. -/
theorem birthInput_orderedLayer (x : PowerInput (output e p bin perm positive first q).layout) :
    birthInput (output e p bin perm positive first q).layout nextID ports (.inl b)
      (orderedLayer e p bin perm name positive first q b oldID nextID ports prior) x =
    birthInput p.layout oldID ports b prior
      ⟨extendWires p.layout b (oldWireWords e p bin perm positive first q x.edges b),x.ports⟩ := by
  let z := oldWireWords e p bin perm positive first q x.edges b
  have hz : (fun c : Incident p.layout b => extendWires p.layout b z c.val) = z := by
    funext c j
    exact dite_eq_left c.property
  have lanes := layerRead_inputs e p bin perm positive first q b oldID nextID ports x.edges x.ports
  let staged := successorInput e p bin perm positive first q b nextID ports x.edges x.ports
  let sourceLane := layerRead e p bin perm positive first q b oldID nextID ports
  change extendWork (prior.retention.readInput ((staged ∘ sourceLane) ∘ Fin.cast prior.size)) =
    extendWork (prior.retention.readInput ((inputWords p.layout oldID ports b
      (fun c => extendWires p.layout b z c.val) (oldPortWords p x.ports b)) ∘ Fin.cast prior.size))
  rw [hz]
  exact congrArg (fun a => extendWork (prior.retention.readInput (a ∘ Fin.cast prior.size))) lanes

end Layer

end Packing.Inherited.Site.Lineage

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew Site.Programs Site.Lineage
open private extendWires from OAI.Computability.BorderVNP.PackedInheritedRoundValue
open scoped Classical
set_option maxHeartbeats 1800000

variable {D m k d next : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B next child) (e : PaidIdentity K D m) (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np cap : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (seed : ((I → Deck (next+1)) × B) → ℕ) (position : e.Entry → ℕ) (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin cap)
    (hcap : s.rowCount=k*cap) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)

include hcap hslot in
/-- On the chosen actual histogram, the bank's retained input agrees with
the endpoint and band words reconstructed by the selected mathematical site. -/
theorem stage_birthInput (v : (raw child).layout.Site) (x : PowerInput (s.result e q).pack.layout) :
    let progs := s.privatePrograms e q old siteID edgeID (Parallel.portRows k port) seed position
    birthInput (s.result e q).pack.layout edgeID (Parallel.portRows k port) (.inl v) (progs (.inl v)) x =
      birthInput (child v.1).pack.layout (rows v.1) port v.2 (old v.1 v.2) (childPowerInput s e q v x) := by
  intro progs
  let p := old v.1 v.2
  let ports := Parallel.portRows k port
  let before := CutCircuit.denseRows (raw child).layout s.slot
  let parallel := p.castWidth (Parallel.incoming_eq (fun j => (child j).pack.layout) v.1 v.2).symm
  let atInput := p.castWidth (s.input_incoming v.1 v.2).symm
  let y := cutPowerInput s e q v x
  have h := birthInput_orderedLayer ports e s.input s.label s.perm seed s.orient (0,false) q v before edgeID atInput x
  let rawInput := (Storage.dense (raw child).layout s.slot).powerInput y
  exact h.trans ((birthInput_dense (raw child).layout s.slot ports v parallel y).trans
    ((birthInput_numbered (raw child).layout (parallelName rows) ports v parallel s.slot hcap hslot rawInput).trans
      (birthInput_parallel port (fun j => (child j).pack.layout) rows v.1 v.2 p rawInput)))

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSavedBirthInputs
section
/-! # The original input word after the real second cable sort -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs Site.Lineage
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Equality of actual complete input lanes after the public state has sorted
its cables and carried the inherited bank to the saved state. -/
theorem carryPrivatePrograms_birthInput {D d ne nf np : ℕ} {K Q I : Type} [Fintype I]
    {fin fin' : Fintype Q} {bits : Q → ℕ} (p saved : PlacedPack D Q bits K I d)
    (edge : p.pack.layout.Edge ↪ Fin ne) (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout) (dest : saved.pack.layout.Edge ↪ Fin nf)
    (cap : nf = ne) (names : HEq dest (CutCircuit.denseRows p.pack.layout edge))
    (v : p.pack.layout.Site) (x : PowerInput saved.pack.layout) :
    let storage := privateStorage p saved edge stored
    let next := carryPrivatePrograms p saved edge stored (fin' := fin') old
    @birthInput D nf np Q fin' bits saved.pack.layout dest port (storage.site v) (next (storage.site v)) x =
      @birthInput D ne np Q fin bits p.pack.layout edge port v (old v) (storage.powerInput x) := by
  subst saved
  subst nf
  have enum : fin' = fin := Subsingleton.elim _ _
  subst fin'
  obtain rfl := eq_of_heq names
  let _ := fin
  exact birthInput_dense p.pack.layout edge port v (old v) x

namespace Program

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ)

/-- The actual old host's immutable birth input agrees before and after a whole
normalized stage, on the physically reassembled cable/hook/port words. -/
theorem savePrivatePrograms_birthInput (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (v : (raw (fun j => view i.val (c j))).layout.Site)
    (x : PowerInput (view (i.val+1) (F.advance i c q)).pack.layout) :
    let s := F.stage i c
    let state := F.advance i c q
    let save := namesStorage F store
    let host := ((normalizedStage e s q).trans (Retains.store (save i c q))).site v
    birthInput (view (i.val+1) state).pack.layout (layout.edges (i.val+1) state) (rows.ports (i.val+1))
      host (F.savePrivatePrograms store rows number i c q old host) x =
    birthInput (view i.val (c v.1)).pack.layout (layout.edges i.val (c v.1)) (rows.ports i.val) v.2 (old v.1 v.2)
      (DenseReplay.childPowerInput s e q v ((save i c q).powerInput x)) := by
  intro s state save host
  let edge := store.number i c q
  let outPort := rows.ports (i.val+1)
  let fresh := s.privatePrograms e q old (rows.sites i c q) edge outPort (rows.seeds i) number
  let oldInput := (save i c q).powerInput x
  have ports {nf : ℕ} (dest : (Fin k × Port k P i.val) ↪ Fin nf)
      (cap : nf = k*rows.nPort i.val)
      (ids : ∀ u, (dest u).val = (Parallel.portRows k (rows.ports i.val) u).val) :
      birthInput (s.result e q).pack.layout edge dest (.inl v)
          (s.privatePrograms e q old (rows.sites i c q) edge dest (rows.seeds i) number (.inl v)) oldInput =
      birthInput (view i.val (c v.1)).pack.layout (layout.edges i.val (c v.1)) (rows.ports i.val) v.2 (old v.1 v.2)
        (DenseReplay.childPowerInput s e q v oldInput) := by
    subst nf
    obtain rfl : dest = Parallel.portRows k (rows.ports i.val) := DFunLike.ext _ _ fun u => Fin.ext (ids u)
    exact DenseReplay.stage_birthInput s e q old (rows.sites i c q) edge (rows.ports i.val) (rows.seeds i) number
      (fun j => layout.edges i.val (c j)) (layout.inputCap i c) (layout.inputRows i c) v oldInput
  have saved := carryPrivatePrograms_birthInput (fin' := portFintype (k := k) (P := P) (b := i.val+1))
    (s.result e q) (view (i.val+1) state) edge outPort (store.stored i c q) fresh (layout.edges _ state)
    (layout.savedCap i c q) (layout.savedRows i c q) (.inl v) x
  exact saved.trans (ports outPort (layout.portCap i) (layout.portRows i))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFlatBirthInput
section
/-! # Exact physical birth input under the final flat port numbering -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Shortening.Adaptive Diagonal.CellEntries Site.Programs

variable {k D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {R : Type*} (b : ℕ)
    [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R)
    (edges : p.layout.Edge ↪ Fin ne) (ports : Port k P b ↪ Fin np) (v : p.layout.Site)
    (s : Lineage (Inherited.incoming p.layout v))

/-- Flattening the public exterior rows retains the original site checker and
its complete input vector on the true inverse row-major port labeling. -/
theorem birthInput_flat (x : PowerInput (flattenPack b p).layout) :
    birthInput (flattenPack b p).layout edges (Flat.portRows b ports) v
      (s.castWidth (Flat.incoming_eq b p v).symm) x =
      birthInput p.layout edges ports v s ⟨x.edges,nestedPorts bits k b x.ports⟩ := by
  apply congrArg (fun a => extendWork (s.retention.readInput a))
  funext j
  exact flat_inputWords b p edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) (Fin.cast s.size j)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomSeedPhysicalBits
section
/-! # Exact fine prefix of a physically passing bottom-site occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries Site.Programs
open private bits_right from OAI.Fused.B0349x0

/-- A retained checker presents the original public input immediately after
the original work. Each valid address reads the corresponding actual birth lane. -/
theorem birthBank_input {D ne np : ℕ} {P : Type} [Fintype P] {bitsP : P → ℕ}
    (N : Network D P bitsP) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np) (v : N.Site)
    (p : Lineage (Inherited.incoming N v)) (x : PowerInput N) (work : Fin p.birth.work → Bool) (j : Fin p.birth.incoming) :
    let current := inputWords N edges ports v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast p.size
    bits work (p.retention.readInput current) (p.birth.work+j.val) = birthInput N edges ports v p x j.val := by
  intro current
  refine (bits_right work (p.retention.readInput current) j).trans ?_
  simp only [birthInput,extendWork,dite_eq_left j.isLt,current]

end Packing.Inherited.Site.Lineage

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- Equality of deck tiles in the named native fine slab. -/
noncomputable local instance birthBitEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (birthBank bank : ℕ → Bool) (base : ℕ) (i : Fin copies) (z : W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "idx₀" => publicIndex net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position) edges ports channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))

/-- A real checked copy's original fine bits consist of its free hidden choices
and the physically tied inputs of that same copy. Here the full restored input
may depend on the retained site and on the particular cube path. -/
theorem seedCopyInput_physicalBits
    (suffix : ∀ j : Fin (incoming wide₀ c), birthBank (copies*(slab).stride+j.val) = input₀ j)
    (window : ∀ j : Fin (slab).stride, bank (base+i.val*(slab).stride+j.val) = birthBank (i.val*(slab).stride+j.val))
    (guesses : ∀ j : Fin (slab).guessed, birthBank (i.val*(slab).stride+j.val) = ((guessedWords net₀ owner₀ c edges).symm (z c)) j)
    (reported : Fin (slab).used → Bool)
    (checks : (slab).Checks (fun j => birthBank (i.val*(slab).stride+j))
      (fun j => slice₀ copies (slab).stride birthBank i (idx₀ j)) (slice₀ copies (slab).stride birthBank i) reported)
    (j : Fin (stride net₀ owner₀ c)) :
    bank (base+i.val*(slab).stride+j.val) = physicalBits owner₀ position z packing₀ edges ports c
      (fun u => (W.seedCopyInput position a i).edges u.val) (fun u => (W.seedCopyInput position a i).ports u.val) j := by
  have boundary (k : Fin (slab).supplied) : slice₀ copies (slab).stride birthBank i (idx₀ k) =
      scalarFine net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
        edges ports channels groups c copies input₀ i k := suffix _
  have fine := W.seedCopyInput_fine position a i edges ports channels groups c
  refine (window ⟨j.val,(slab).fine_room j⟩).trans ?_
  obtain ⟨g,rfl⟩ := (finSumFinEquiv (m := guessedSize net₀ owner₀ c) (n := suppliedSize net₀ owner₀ c)).surjective j
  rcases g with k | k
  · simpa only [physicalBits,copyBits,finSumFinEquiv_symm_apply_castAdd,Sum.elim_inl,finSumFinEquiv_apply_left,Fin.val_castAdd] using guesses k
  · simp only [physicalBits,copyBits,finSumFinEquiv_apply_right,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inr,Fin.val_natAdd]
    exact (checks.1 k).trans ((boundary k).trans (congrFun fine k))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInnerBirthInputs
section
/-! # Private birth inputs at the tracked power slots of a normalized epoch

Following one physical site through the saved histogram tree recovers the input
of its original program on the same edge and port words as the tracked table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Adaptive Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Lineage
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

private theorem birthInput_cast {D ne np : ℕ} {Q : Type} {bits : Q → ℕ} {f g : Fintype Q}
    (N : Network D Q bits) (edge : N.Edge ↪ Fin ne) (port : Q ↪ Fin np) (v : N.Site)
    (p : Site.Lineage (@Inherited.incoming D Q f bits N v)) (x : PowerInput N) :
    @birthInput D ne np Q g bits N edge port v (p.castWidth (incoming_instances N v)) x =
      @birthInput D ne np Q f bits N edge port v p x := by
  obtain rfl : g = f := Subsingleton.elim _ _
  rfl

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)

local notation3 "leaf₀" => (fun a => (view 0 a).pack)
local notation3 "net₀" => (fun n a => (view n a).pack.layout)
local notation3 "save₀" => namesStorage F store
local notation3 "move₀" => DenseReplay.move (Team := Team) (Param := Param) (exp := exp) F y hy pos save₀

/-- Every lane of the private birth input at the tracked owner agrees with its
original leaf's input on the words reconstructed through the selected inner history. -/
theorem replayPrivatePrograms_birthInput (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index)
    (w : PowerSlot (Port k Team n) Param exp)
    (x : PowerInput (net₀ n (RowTrace.state F.system n hn (leavesEquiv k _ n flat) q))) :
    let a := leavesEquiv k _ n flat
    let state := RowTrace.state F.system n hn a q
    let tracked := Replay.publicReplay F.system net₀ move₀ n hn a (Replay.flatInputs (net₀ 0) n flat input) q
    let v := let : Fintype (Port k Team n) := Replay.batchFinite k Team n; tracked.words.site w
    let bank := F.replayPrivatePrograms store rows number n hn a (nestedPrivatePrograms leaf₀ n flat initial) q
    let idx := portEquiv k Team n w.1
    let u := (input idx.1).words.site (idx.2,w.2)
    birthInput (net₀ n state) (layout.edges n state) (rows.ports n) v (bank v) x =
      birthInput (net₀ 0 (flat idx.1)) (layout.edges 0 (flat idx.1)) (rows.ports 0) u (initial idx.1 u)
        (DenseReplay.replayPowerInput F y hy pos save₀ n hn flat input q w x) := by
  induction n with
  | zero =>
    let v := (input 0).words.site w
    exact birthInput_cast (g := portFintype (k := k) (P := P) (b := 0))
      (net₀ 0 (flat 0)) (layout.edges 0 (flat 0)) (rows.ports 0) v (initial 0 v) x
  | succ n ih =>
    let h := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,h⟩
    let a := leavesEquiv k _ (n+1) flat
    let sub (j : Fin k) (l : Fin (k^n)) := flat (copyIndex k n (j,l))
    let lower (j : Fin k) (l : Fin (k^n)) := input (copyIndex k n (j,l))
    let c (j : Fin k) := RowTrace.state F.system n h.le (a j) (q.1 j)
    let tag (j : Fin k) := Replay.publicReplay F.system net₀ move₀ n h.le (a j)
      (Replay.flatInputs (net₀ 0) n (sub j) (lower j)) (q.1 j)
    let bank := nestedPrivatePrograms leaf₀ (n+1) flat initial
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n h.le (a j)
      (subInitial (view := view) n a bank j) (q.1 j)
    let child := w.1.1
    let u := let : Fintype (Port k Team n) := Replay.batchFinite k Team n; (tag child).words.site (w.1.2,w.2)
    let v : (raw (fun j => view n (c j))).layout.Site := ⟨child,u⟩
    let pre := DenseReplay.childPowerInput (F.stage i c) e q.2 v ((save₀ i c q.2).powerInput x)
    have step := F.savePrivatePrograms_birthInput store rows layout number i c q.2 old v x
    exact step.trans (ih h.le (sub child) (fun l => initial (copyIndex k n (child,l)))
      (lower child) (q.1 child) (w.1.2,w.2) pre)

/-- On the flat terminal, the checker at the selected power slot reads the entire
original birth input on the inverse row-major edge and port assignment. -/
theorem flatPrivatePrograms_birthInput (flat : Fin (k^b) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (q : F.Hist flat) (w : PowerSlot (Fin (k^b) × Team) Param exp)
    (x : PowerInput (flattenPack b (F.terminal flat q).pack).layout) :
    let state := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let tracked := Replay.publicFlat F.system net₀ move₀ b le_rfl flat input q
    let v := tracked.words.site w
    let u := (input w.1.1).words.site (w.1.2,w.2)
    birthInput (flattenPack b (F.terminal flat q).pack).layout (layout.edges b state) (Flat.portRows b (rows.ports b))
      v (F.flatPrivatePrograms store rows number flat initial q v) x =
      birthInput (net₀ 0 (flat w.1.1)) (layout.edges 0 (flat w.1.1)) (rows.ports 0) u (initial w.1.1 u)
        (DenseReplay.flatPowerInput F y hy pos save₀ flat input q w x) := by
  let a := leavesEquiv k _ b flat
  let state := RowTrace.state F.system b le_rfl a q
  let prior := F.replayPrivatePrograms store rows number b le_rfl a (nestedPrivatePrograms leaf₀ b flat initial) q
  let tracked := Replay.publicReplay F.system net₀ move₀ b le_rfl a (Replay.flatInputs (net₀ 0) b flat input) q
  let idx := portEquiv k Team b
  let w' := (idx.symm w.1,w.2)
  let v := let : Fintype (Port k Team b) := Replay.batchFinite k Team b; tracked.words.site w'
  let z : PowerInput (net₀ b state) := ⟨x.edges,nestedPorts bits k b x.ports⟩
  have flatRead := birthInput_flat b (F.terminal flat q).pack (layout.edges b state) (rows.ports b) v (prior v) x
  have hist := F.replayPrivatePrograms_birthInput store rows layout number y hy pos b le_rfl flat initial input q w' z
  let val (j : Fin (k^b) × Team) (r : PowerInput (net₀ 0 (flat j.1))) :=
    let u := (input j.1).words.site (j.2,w.2)
    birthInput (net₀ 0 (flat j.1)) (layout.edges 0 (flat j.1)) (rows.ports 0) u (initial j.1 u) r
  have castRead {j j' : Fin (k^b) × Team} (h : j=j') (r : PowerInput (net₀ 0 (flat j.1))) :
      val j r = val j' (Eq.mp (congrArg (fun l : Fin (k^b) × Team => PowerInput (net₀ 0 (flat l.1))) h) r) := by
    subst j'
    rfl
  exact flatRead.trans (hist.trans (castRead (idx.apply_symm_apply w.1) _))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPassingSeedCopy
section
/-! # Recovering the fine seed bits from a passing original site's report

The birth checker and the physical row suffix together supply the original
copy's forced operands and its surviving fine tag. The original incidence
suffix is stated separately so that it can be obtained along the attained
history and exterior path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- The native bottom grid uses decidable equality of its physical deck vertices. -/
noncomputable local instance passingSeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (physicalBank : ℕ → Bool) (slot base : ℕ) (z : Fin copies → W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "idx₀" => publicIndex net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position) edges ports channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))


local notation "fs" => W.nativeFactors position code sites edges ports c
local notation "pr" => W.seedBorn position code sites edges ports channels groups c
local notation "cap₀" => seedSiteCapacity n r q depth

/-- Concrete checked birth and cell-report data for one original routed site. -/
structure SeedSourceReceipt (copies base : ℕ) (layout : Slab) (birth : Site) (factors : List Factor)
    (bundle : ReportBundle) (physicalBank : ℕ → Bool) (guess : Fin copies → Fin layout.guessed → Bool)
    (l : ReportLayout) where
  /-- Birth work followed by the site's reconstructed incidence suffix and reports. -/
  birthBank : ℕ → Bool
  /-- Original report-start address in the birth view. -/
  cursor : ℕ
  /-- Actual local box rows on which the supplemental validity check runs. -/
  boxes : List (List Factor)
  /-- Physical cell report containing this original bundle. -/
  out : ReportCell l
  /-- Other bundles preceding this original bundle in the actual cell. -/
  before : List ReportBundle
  /-- Other bundles following this original bundle in the actual cell. -/
  after : List ReportBundle
  /-- The reported cell carries the exact source and both chronological neighbors. -/
  sequence : out.bundles = before ++ bundle :: after
  /-- All physically emitted suffix bits occupy their reported address. -/
  tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false
  /-- The source's actual work window is the offset-zero birth region for each copy. -/
  window : ∀ (i : Fin copies) (j : Fin layout.stride), physicalBank (base+i.val*layout.stride+j.val) = birthBank (i.val*layout.stride+j.val)
  /-- Each marked report read uses its own rank and copy in the final cell suffix. -/
  use : ∀ (i : Fin copies) (rank : Fin (count factors)), birthBank (cursor+rank.val*copies+i.val) =
    physicalBank (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum+rank.val*copies+i.val)
  /-- The original guessed words encode the chosen hidden assignment. -/
  guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), birthBank (i.val*layout.stride+j.val) =
    guess i j
  /-- The actual original birth observations pass. -/
  seen : (birth.observe birthBank).isSome = true
  /-- All rebased marked operand rows agree with their checked physical box entries. -/
  rows : ∀ row ∈ reportRows base layout.orig layout.capReport copies
    (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum) factors,
    row.Valid boxes physicalBank

/-- The report receipt at the actual wired seed program, grammar marks and
original hidden fine assignment of this physical source. -/
noncomputable abbrev PassingSeedSource (l : ReportLayout) :=
  SeedSourceReceipt copies base (slab) (pr copies) fs
    (W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank)
    physicalBank (fun i => (guessedWords net₀ owner₀ c edges).symm (z i c)) l

/-- Actual reported work lanes and the passing fine verifier are recovered
simultaneously on every copy of this original host. -/
theorem seedPassingCopy {Gadget : Type} {l : ReportLayout}
    (source : W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l)
    (suffix : ∀ j : Fin (incoming wide₀ c), source.birthBank (copies*(slab).stride+j.val) = input₀ j)
    (i : Fin copies) :
    (∀ j : Fin (stride net₀ owner₀ c), physicalBank (base+i.val*(slab).stride+j.val) =
      physicalBits owner₀ position (z i) packing₀ edges ports c
        (fun e => (W.seedCopyInput position a i).edges e.val) (fun p => (W.seedCopyInput position a i).ports p.val) j) ∧
    (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z i)) (W.seedCopyInput position a i).edges
      (W.seedCopyInput position a i).ports c ≠ 0 := by
  obtain ⟨forced,pass⟩ := (W.seed_physical_iff (Gadget := Gadget) position code sites edges ports channels groups c
    slot base copies source.cursor source.birthBank physicalBank source.boxes source.out source.before source.after z
    source.sequence source.tape source.window source.use source.guesses).mp ⟨source.seen,source.rows⟩
  refine ⟨W.seedCopyInput_physicalBits position code sites edges ports channels groups c a source.birthBank physicalBank base
    i (z i) suffix (source.window i) (source.guesses i) (fun k => source.birthBank (source.cursor+k.val*copies+i.val)) (forced i),?_⟩
  obtain ⟨he,hp⟩ := W.seedCopyInput_checkerWords position code sites edges ports channels groups c a source.birthBank i suffix
  intro zero
  exact pass i ((congrArg₂ (W.seedTags (Gadget := Gadget) position (z i) c) he hp).trans zero)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPassingSeedSource
section
/-! # The reported suffix after an original birth bank

An original site's private work and incidence words occupy its full intrinsic
extent. The operand scan reads the separately emitted report suffix after that
extent. Appending those report reads preserves the original site's observations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

/-- Read the original private and incidence words up to the site's intrinsic
extent, then read the physical report tape starting at its actual address. -/
def birthReportBank (extent report : ℕ) (original physical : ℕ → Bool) (k : ℕ) : Bool :=
  if k < extent then original k else physical (report+(k-extent))

/-- Every real original work and incidence position is kept verbatim. -/
theorem birthReportBank_before {extent k : ℕ} (report : ℕ) (original physical : ℕ → Bool) (hk : k<extent) :
    birthReportBank extent report original physical k = original k := ite_eq_left hk

/-- Every true supplemental position reads its offset in the final physical report. -/
theorem birthReportBank_after (extent report : ℕ) (original physical : ℕ → Bool) (k : ℕ) :
    birthReportBank extent report original physical (extent+k) = physical (report+k) := by
  simp only [birthReportBank,not_lt_of_ge (Nat.le_add_right extent k),ite_false,Nat.add_sub_cancel_left]

end Packing.DeckGrid.WiredWitness

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- The native bottom grid uses decidable equality of its physical deck vertices. -/
noncomputable local instance overlaySeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ}
    (physicalBank : ℕ → Bool) (slot base : ℕ) (z : Fin copies → W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "fs" => W.nativeFactors position code sites edges ports c
local notation "pr" => W.seedBorn position code sites edges ports channels groups c
local notation "cap₀" => seedSiteCapacity n r q depth


variable {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (boxes : List (List Factor)) (original : ℕ → Bool)

private abbrev realCursor {l : ReportLayout} (out : ReportCell l) (before : List ReportBundle) :=
  out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum

/-- Construct the complete reported seed source from its actual original local
bank and the physical cell tape. The native birth test runs before the report
region and the report offsets are supplied by the cell's preceding bundles. -/
noncomputable def PassingSeedSource.ofBirth
    (sequence : out.bundles = before ++ W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank :: after)
    (tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false)
    (window : ∀ (i : Fin copies) (j : Fin (slab).stride), physicalBank (base+i.val*(slab).stride+j.val) = original (i.val*(slab).stride+j.val))
    (guesses : ∀ (i : Fin copies) (j : Fin (slab).guessed), original (i.val*(slab).stride+j.val) =
      ((guessedWords net₀ owner₀ c edges).symm (z i c)) j)
    (seen : ((pr copies).observe original).isSome = true)
    (valid : ∀ row ∈ reportRows base (slab).orig cap₀ copies (realCursor out before) fs, row.Valid boxes physicalBank) :
    W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l := by
  let site := pr copies
  let report := realCursor out before
  let bank := birthReportBank site.size report original physicalBank
  have localSite : site.Local := BottomGridBank.born_local net₀ owner₀ position packing₀ width₀ order lane₀
    (W.seedLane_aligned position) sites edges ports channels groups c
    (fun v => W.routedRules position (sidecarReport code) v.val) (3*cap₀) cap₀ copies
    (W.seed_stride_le position c) ((slab).reportFits)
  have hw : site.work = copies*(slab).stride := rfl
  have workBound (i : Fin copies) (j : Fin (slab).stride) : i.val*(slab).stride+j.val < site.size := by
    have h := Nat.add_lt_add_left j.isLt (i.val*(slab).stride)
    have next := Nat.mul_le_mul_right (slab).stride i.isLt
    rw [Nat.succ_mul] at next
    exact (h.trans_le (next.trans hw.symm.le)).trans_le (Nat.le_add_right site.work site.incoming)
  refine ⟨bank,site.size,boxes,out,before,after,sequence,tape,?_,?_,?_,?_,valid⟩
  · intro i j
    exact (window i j).trans (birthReportBank_before report original physicalBank (workBound i j)).symm
  · intro i j
    change birthReportBank site.size report original physicalBank (site.size+j.val*copies+i.val) =
      physicalBank (report+j.val*copies+i.val)
    simpa only [Nat.add_assoc] using birthReportBank_after site.size report original physicalBank (j.val*copies+i.val)
  · intro i j
    have within : j.val < (slab).stride := by
      have fit := (slab).fineFits
      have bound := j.isLt
      simp only [Slab.stride,Slab.orig,bottomStride]
      omega
    exact (birthReportBank_before report original physicalBank (workBound i ⟨j.val,within⟩)).trans (guesses i j)
  · have same : site.observe bank = site.observe original :=
      localSite _ _ fun j hj => birthReportBank_before report original physicalBank hj
    exact (congrArg Option.isSome same).trans seen

/-- Each original incidence suffix position in the spliced bank still gives the
true original read, even when the adjacent report has arbitrary Boolean values. -/
theorem birthReportBank_input (report : ℕ) (original physical : ℕ → Bool)
    (j : Fin (incoming wide₀ c)) :
    birthReportBank (pr copies).size report original physical (copies*(slab).stride+j.val) =
      original (copies*(slab).stride+j.val) :=
  birthReportBank_before report original physical (Nat.add_lt_add_left j.isLt _)

/-- Passing observations and row checks on the original local bank, before the
physical cell's report suffix is attached. -/
structure SeedBirthReceipt (copies base : ℕ) (layout : Slab) (birth : Site) (factors : List Factor)
    (bundle : ReportBundle) (physicalBank : ℕ → Bool) (guess : Fin copies → Fin layout.guessed → Bool)
    (l : ReportLayout) (original : ℕ → Bool) where
  /-- Actual local box rows on which the supplemental validity check runs. -/
  boxes : List (List Factor)
  /-- Physical cell report containing this original bundle. -/
  out : ReportCell l
  /-- Other bundles preceding this original bundle in the actual cell. -/
  before : List ReportBundle
  /-- Other bundles following this original bundle in the actual cell. -/
  after : List ReportBundle
  /-- The reported cell carries the exact source and both chronological neighbors. -/
  sequence : out.bundles = before ++ bundle :: after
  /-- All physically emitted suffix bits occupy their reported address. -/
  tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false
  /-- The source's actual work window is the offset-zero birth region for each copy. -/
  window : ∀ (i : Fin copies) (j : Fin layout.stride), physicalBank (base+i.val*layout.stride+j.val) = original (i.val*layout.stride+j.val)
  /-- The original guessed words encode the chosen hidden assignment. -/
  guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), original (i.val*layout.stride+j.val) =
    guess i j
  /-- The actual original birth observations pass. -/
  seen : (birth.observe original).isSome = true
  /-- All rebased marked operand rows agree with their checked physical box entries. -/
  rows : ∀ row ∈ reportRows base layout.orig layout.capReport copies
    (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum) factors,
    row.Valid boxes physicalBank

/-- The concrete physical checks for this named wired site, indexed by its
actual original work and incidence bank. -/
noncomputable abbrev CheckedBirthData (l : ReportLayout) (original : ℕ → Bool) :=
  SeedBirthReceipt copies base (slab) (pr copies) fs
    (W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank)
    physicalBank (fun i => (guessedWords net₀ owner₀ c edges).symm (z i c)) l original

namespace CheckedBirthData

variable {W position code sites edges ports channels groups c physicalBank slot base z original}
variable (data : W.CheckedBirthData position code sites edges ports channels groups c physicalBank slot base z l original)

/-- Append the actual physical report words to these already checked original
birth inputs and retain the observed physical row sequence. -/
noncomputable def passingSource : W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l :=
  PassingSeedSource.ofBirth W position code sites edges ports channels groups c physicalBank slot base z
    data.out data.before data.after data.boxes original data.sequence data.tape data.window data.guesses data.seen data.rows

/-- The source produced from the physical receipt preserves every original
typed incidence coordinate. -/
theorem passingSource_input (j : Fin (incoming wide₀ c)) :
    data.passingSource.birthBank (copies*(slab).stride+j.val) = original (copies*(slab).stride+j.val) :=
  birthReportBank_input W position code sites edges ports channels groups c (realCursor data.out data.before) original physicalBank j

end CheckedBirthData

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
