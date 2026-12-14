-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0284x2
import OAI.Fused.B0193x0
import OAI.Fused.B0095
import OAI.Fused.B0267
import OAI.Fused.B0207x0
import OAI.Fused.B0022
import OAI.Fused.B0285x0
import OAI.Fused.B0247
import OAI.Fused.B0234
import OAI.Fused.B0285x1
import OAI.Computability.BorderVNP.CellPacketInputSize
import OAI.Fused.B0278x0
import OAI.Fused.B0278x1

-- SOURCE OAI.Computability.BorderVNP.CellProfileEmitRows
section
/-! # Private serializers for selector, histogram, and route checks

These procedures build the original compact command descriptors, including the
lexical copy/candidate/lane addresses. Binary copy counts and route widths are
stored as loop bounds in the generated program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Compute the size of all profile flag tables from binary copy and term counts. -/
noncomputable def profileAux {c n : α → ℕ} (hc : Procedure ea Nat.bits c) (hn : Procedure ea Nat.bits n) :
    Procedure ea Nat.bits (fun x => Profile.auxSize (c x) (n x)) :=
  Procedure.binaryMul.comp (hn.pair (Procedure.binaryMul.comp ((prefixSucc hc).pair (prefixSucc hc))))

/-- Compute the physical first slot of the table for one selected term. -/
noncomputable def profileTermBase {base c t : α → ℕ}
    (hb : Procedure ea Nat.bits base) (hc : Procedure ea Nat.bits c) (ht : Procedure ea Nat.bits t) :
    Procedure ea Nat.bits (fun x => Profile.termBase (base x) (c x) (t x)) :=
  Procedure.binaryAdd.comp (hb.pair (profileAux hc ht))

/-- Print the comparison between a dynamically supplied term and all selector bits of one copy. -/
noncomputable def profileSelect {off w t : α → ℕ} {p : α → Port} {i : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hi : Address ea i) :
    Boolean ea (fun x => Profile.selectTerm (off x) (p x) (w x) (t x) (i x)) := by
  let pull := Procedure.first ea Nat.bits
  exact wordIsRange (a := fun x k => Profile.portExpr (off x) (p x) (i x) (.lit k)) hw ht
    (shiftedPortAddr (ho.comp pull) (hp.comp pull) (preAddr hi pull) (litAddr (Procedure.second ea Nat.bits)))

/-- Serialize the single bounded-loop body checking each copy's selector range. -/
noncomputable def profileRange {off c w n : α → ℕ} {p : α → Port}
    (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p)
    (hw : Procedure ea unaryCode w) (hn : Procedure ea unaryCode n) :
    Statement ea (fun x => Profile.rangeGen (off x) (c x) (p x) (w x) (n x)) := by
  let pull := Procedure.first ea Nat.bits
  let ht := Procedure.second ea Nat.bits
  let body := profileSelect (ho.comp pull) (hp.comp pull) (hw.comp pull) ht (constAddr (prodCode ea Nat.bits) (.index 0))
  exact loopStmt (litAddr hc) (guardBool (anyRange (t := fun x t => Profile.selectTerm (off x) (p x) (w x) t (.index 0)) hn body))

/-- Generate one term's prefix table and its final advertised-count check, including
the failing branch for an advertised count larger than the number of copies. -/
noncomputable def profileTerm {base off c w t adv : α → ℕ} {p : α → Port}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (ht : Procedure ea Nat.bits t) (hadv : Procedure ea Nat.bits adv) :
    Statement ea (fun x => Profile.termGen (base x) (off x) (c x) (p x) (w x) (t x) (adv x)) := by
  let origin := profileTermBase hb hc ht
  let matched := profileSelect ho hp hw ht (constAddr ea (.index 1))
  have hm : Boolean ea (fun x => (Profile.selectTerm (off x) (p x) (w x) (t x) (.index 0)).weaken) :=
    matched.congrFun (fun x => congrArg (fun a : Term => CellMacro.Generator.serialized 8 (a.emit x.2))
      (Profile.weaken_selectTerm (off x.1) (p x.1) (w x.1) (t x.1) (.index 0)).symm)
  let table := prefixGenerator (m := fun x => Profile.selectTerm (off x) (p x) (w x) (t x)) origin hc hc hm
  let test := Procedure.binaryLe.comp (hadv.pair hc)
  let yes := guardBool (prefixFlag origin hc (litAddr hc) (litAddr hadv))
  let no := constStmt ea (Term.lit false).guard
  let finish := Procedure.conditional test yes no
  apply seqStmt table
  apply finish.congrFun
  intro x
  by_cases h : adv x ≤ c x <;> simp [h]

/-- Emit the triple-loop routing check for one supplied destination, preserving
the rank from the strictly earlier prefix and both original port strides. -/
noncomputable def profileRoute {base off c w n : α → ℕ} {p : α → Port} {r : α → Route}
    (hb : Procedure ea Nat.bits base) (ho : Procedure ea Nat.bits off) (hc : Procedure ea Nat.bits c)
    (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hn : Procedure ea Nat.bits n) (hr : Procedure ea Typed.route r) :
    Statement ea (fun x => Profile.routeGen (base x) (off x) (c x) (p x) (w x) (n x) (r x)) := by
  let fields := ProfileData.routeFields.comp hr
  let term := (Procedure.first ..).comp fields
  let rest := (Procedure.second ..).comp fields
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let original := (Procedure.first ..).comp ports
  let compact := (Procedure.second ..).comp ports
  let i := constAddr ea (.index 2)
  let k := constAddr ea (.index 1)
  let lane := constAddr ea (.index 0)
  let enabled := andBool (profileSelect ho hp hw term i) (prefixFlag (profileTermBase hb hc term) hc i k)
  let same := equalBool (wireBool (shiftedPortAddr ho original i lane)) (wireBool (shiftedPortAddr ho compact k lane))
  let oneLane := guardBool (orBool (notBool enabled) same)
  let range := guardBool (literalBool (Procedure.binaryLt.comp (term.pair hn)))
  exact seqStmt range (loopStmt (litAddr hc) (loopStmt (litAddr (prefixSucc hc)) (loopStmt (litAddr lanes) oneLane)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileEmit
section
/-! # Complete native profile-record descriptor emission

The public record is represented by the five typed fields after its three tag
bits. Each static histogram entry and route is visited exactly once while
constructing the compact private generator input. Iterations over copies,
candidate counts and lanes belong to the emitted commands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Emit the complete locally scoped profile checker from its dynamic physical fields. -/
noncomputable def profileProgram {c w : α → ℕ} {p : α → Port} {h : α → List ℕ} {rs : α → List Route}
    (hc : Procedure ea Nat.bits c) (hp : Procedure ea Typed.port p) (hw : Procedure ea unaryCode w)
    (hh : Procedure ea Typed.naturals h) (hr : Procedure ea (listCode Typed.route) rs) :
    Statement ea (fun x => profileRow (c x) (p x) (w x) (h x) (rs x)) := by
  let n := (NativeAIG.Emission.listUnaryLength Nat.bits 0).comp hh
  let nbin := Procedure.unaryToBits.comp n
  let size := profileAux hc nbin
  let range := profileRange size hc hp hw n
  let zero := Procedure.constant ea Nat.bits 0
  let ctx := Procedure.first ea (prodCode Nat.bits Nat.bits)
  let pair := Procedure.second ea (prodCode Nat.bits Nat.bits)
  let idx := (Procedure.first ..).comp pair
  let adv := (Procedure.second ..).comp pair
  let term := profileTerm (zero.comp ctx) (size.comp ctx) (hc.comp ctx) (hp.comp ctx) (hw.comp ctx) idx adv
  let terms := sequenceMapIdx (f := fun x t a => Profile.termGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) t a) 0 hh term
  let ctx' := Procedure.first ea Typed.route
  let route := profileRoute (zero.comp ctx') (size.comp ctx') (hc.comp ctx') (hp.comp ctx')
    (hw.comp ctx') (nbin.comp ctx') (Procedure.second ea Typed.route)
  let routes := sequenceMap (f := fun x r => Profile.routeGen 0 (Profile.auxSize (c x) (h x).length)
    (c x) (p x) (w x) (h x).length r) (⟨0,0,⟨0,0,0⟩,⟨0,0,0⟩⟩ : Route) hr route
  exact scopedFlags size (seqStmt range (seqStmt terms routes))

/-- On the ordinary binary packet encoding the emitted width is clipped to the available
histogram length; all genuine crossing profiles satisfy this bound. -/
noncomputable def profilePacket : Statement ProfileData.code (fun x =>
    profileRow x.1 x.2.1 (min x.2.2.2.1.length x.2.2.1) x.2.2.2.1 x.2.2.2.2) := by
  let p := Procedure.identity ProfileData.code
  exact profileProgram (ProfileData.copies p) (ProfileData.selector p) (ProfileData.clippedWidth p)
    (ProfileData.histogram p) (ProfileData.routes p)

/-- For all well-formed source widths, the output is the exact serialization of the
original public profile record guard. No further public padding bits are required. -/
noncomputable def profileRecord {d : α → ProfileData.Data} (hd : Procedure ea ProfileData.code d)
    (boxes : α → List (List Factor)) (hw : ∀ x, (d x).2.2.1 ≤ (d x).2.2.2.1.length) :
    Statement ea (fun x => recordGuard (boxes x)
      (.profile (d x).1 (d x).2.1 (d x).2.2.1 (d x).2.2.2.1 (d x).2.2.2.2)) :=
  (profilePacket.comp hd).congrFun (fun x => by
    change CellMacro.Generator.serialized 8 (profileRow _ _ (min _ _) _ _) = _
    rw [min_eq_right (hw x)]
    rfl)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordEmit
section
/-! # The complete native serializer of public cell wiring guards

The public directory supplies four tagged record payloads. Box references compare
their ID with the real number of stored private box descriptions. Profiles use
their finite histogram to bound the iteration needed to print selector tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

/-- Source encoding for zero pinning. -/
abbrev zeroCode := prodCode Nat.bits (prodCode Nat.bits Typed.port)

/-- Source encoding for range equality. -/
abbrev equalCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))

private noncomputable def zeroPayload : Statement zeroCode (fun x => zeroRow x.1 x.2.1 x.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits Typed.port)
  let rest := Procedure.second Nat.bits (prodCode Nat.bits Typed.port)
  let lanes := (Procedure.first ..).comp rest
  let port := (Procedure.second ..).comp rest
  let addr := portAddr port (constAddr zeroCode (.index 1)) (constAddr zeroCode (.index 0))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) (guardBool (notBool (wireBool addr))))

private noncomputable def equalPayload : Statement equalCode (fun x => equalRow x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let copies := Procedure.first Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let rest := Procedure.second Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let lanes := (Procedure.first ..).comp rest
  let ports := (Procedure.second ..).comp rest
  let a := (Procedure.first ..).comp ports
  let b := (Procedure.second ..).comp ports
  let i := constAddr equalCode (.index 1)
  let k := constAddr equalCode (.index 0)
  let guard := guardBool (equalBool (wireBool (portAddr a i k)) (wireBool (portAddr b i k)))
  exact loopStmt (litAddr copies) (loopStmt (litAddr lanes) guard)

private def isBox : Record → Bool
  | .box .. => true
  | _ => false

private def boxId : Record → ℕ
  | .box i .. => i
  | _ => 0

private noncomputable def getIsBox : Procedure Typed.record boolCode isBox := by
  let tag := Procedure.casesSum (Procedure.constant zeroCode boolCode false)
    (Procedure.casesSum (Procedure.constant equalCode boolCode false)
      (Procedure.casesSum (Procedure.constant refCode boolCode true) (Procedure.constant ProfileData.code boolCode false)))
  exact (tag.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

private noncomputable def getBoxId : Procedure Typed.record Nat.bits boxId := by
  let get := Procedure.casesSum (Procedure.constant zeroCode Nat.bits 0) (Procedure.casesSum
    (Procedure.constant equalCode Nat.bits 0) (Procedure.casesSum (Procedure.first Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits)))
      (Procedure.constant ProfileData.code Nat.bits 0)))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

private def fieldGuard (r : Record) : Stmt :=
  match r with
  | .box .. => .nil
  | _ => recordGuard [] r.clipProfile

private noncomputable def fieldGuardP : Statement Typed.record fieldGuard := by
  let select := Procedure.casesSum zeroPayload (Procedure.casesSum equalPayload
    (Procedure.casesSum (constStmt refCode .nil) profilePacket))
  exact (select.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- The guard of one record needs only the scalar number of available boxes. -/
def countedGuard (n : ℕ) (r : Record) : Stmt :=
  match r with
  | .box i .. => (Term.lit (decide (i<n))).guard
  | _ => fieldGuard r

/-- The leaf serializer receives only a box count and one physical record. -/
noncomputable def smallGuard : Statement (prodCode Nat.bits Typed.record) (fun x => countedGuard x.1 x.2) := by
  let n := Procedure.first Nat.bits Typed.record
  let row := Procedure.second Nat.bits Typed.record
  let box := guardBool (literalBool (Procedure.binaryLt.comp ((getBoxId.comp row).pair n)))
  let fields := fieldGuardP.comp row
  let pick := Procedure.conditional (getIsBox.comp row) box fields
  exact pick.congrFun (by intro ⟨i,r⟩; cases r <;> rfl)

/-- The isolated leaf uses exactly the same box-presence condition as the original checker. -/
theorem countedGuard_eq (boxes : List (List Factor)) (r : Record) :
    countedGuard boxes.length r = recordGuard boxes r.clipProfile := by cases r <;> rfl

/-- Count the actual stored boxes once before traversing any public record. -/
noncomputable def getBoxCount : Procedure Typed.directory Nat.bits (fun d => d.boxes.length) :=
  (Procedure.listLength (listCode Typed.factor) []).comp getBoxes

/-- Print one physical wiring guard, looking up the directory extent for the box-ID case. -/
noncomputable def getRecordGuard : Statement (prodCode Typed.directory Typed.record)
    (fun x => recordGuard x.1.boxes x.2.clipProfile) :=
  (smallGuard.comp ((getBoxCount.comp (Procedure.first Typed.directory Typed.record)).pair
    (Procedure.second Typed.directory Typed.record))).congrFun (fun x => congrArg (CellMacro.Generator.serialized 8)
      (countedGuard_eq x.1.boxes x.2))

/-- The fixed, deterministic record translator traverses the public list in its
actual order. It forwards one binary scalar and the current record to each leaf. -/
noncomputable def getRecordGuards : Statement Typed.directory (fun D => D.clipProfiles.recordGuards) := by
  let gather := getBoxCount.pair getRecords
  let rows := (Procedure.listMapWith (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r))
    (.box 0 0 0 0) [] smallGuard).comp gather
  exact (Procedure.listJoinWords.comp rows).congrFun (fun x => by
    change (x.records.map (fun r => CellMacro.Generator.serialized 8 (countedGuard x.boxes.length r))).flatten = _
    simp only [countedGuard_eq,Directory.recordGuards,Directory.clipProfiles,serialized_sequence_list,
      List.flatMap_def,List.map_map]
    rfl)

/-- On directories whose profiles come from the crossing construction, the emitted word
is exactly the serialization of the original unmodified record sequence. -/
noncomputable def getValidRecordGuards : Statement (fun D : {d : Directory // d.ProfileWidths} => Typed.directory D.val)
    (fun D => D.val.recordGuards) :=
  (getRecordGuards.precompose Subtype.val).congrFun (fun x => by
    change CellMacro.Generator.serialized 8 x.val.clipProfiles.recordGuards = _
    rw [x.val.clipProfiles_eq x.property])

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordEmitCost
section
/-! # Actual native cost of constructing every public wiring descriptor

The native compiler counts stored boxes once. Its common mapping environment
is this one scalar, so the possibly high-degree profile procedure only sees
one fixed-dictionary record with binary addresses. The degree in the length
of the complete directory is at most ten.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The emitted leaf's input consists of one count followed by one actual record. -/
def RowInputs (D : Directory) (H : ℕ) : Prop :=
  ∀ r ∈ D.records, (prodCode Nat.bits Typed.record (D.boxes.length,r)).length ≤ H

/-- A raw per-record field count and the maximum binary integer width control
the small words submitted to the isolated compiler. -/
theorem rowInputs_of_fields (D : Directory) (p : ℕ) {U B : ℕ} (h : RawFields D p U)
    (hrows : ∀ r ∈ D.records, (Packet.record r).length ≤ B) :
    RowInputs D ((64*B+3)*(U.size+1)) := by
  intro r hr
  have := typed_record_length_of_field_count D p h hrows r hr
  have := Nat.size_le_size h.lengths.1
  simp only [prodCode,pairBits_length,Nat.size_eq_bits_len]
  rw [Nat.add_mul]
  omega

/-- The pointwise clock uses the input length for one record separately from
the encoded size of the complete directory. -/
noncomputable def recordScale (D : Directory) (H : ℕ) :=
  (Typed.directory D).length + H + smallGuard.bound.eval H + 4

private theorem directory_lengths (D : Directory) :
    (boxesCode D.boxes).length + (recordsCode D.records).length ≤ (Typed.directory D).length := by
  simp only [Typed.directory,prodCode,pairBits_length,boxesCode,recordsCode]
  omega

private theorem map_envelope (X : ℕ) (hx : 1 ≤ X) :
    X*(X+(4*X)^9+(6*X^2)^2+1) ≤ 300000*X^10 := by
  have h2 := Nat.pow_le_pow_right (show 0<X by omega) (show 2 ≤ 10 by decide)
  have h5 := Nat.pow_le_pow_right (show 0<X by omega) (show 5 ≤ 10 by decide)
  have h1 := Nat.pow_le_pow_right (show 0<X by omega) (show 1 ≤ 10 by decide)
  nlinarith only [h2,h5,h1,Nat.zero_le (X^10)]

/-- Actual runtime of the complete fixed public-record serializer at its real directory
and bounded per-record inputs, with a degree-ten dependence on total metadata length. -/
theorem getRecordGuards_cost : ∃ K : ℕ, ∀ D H, RowInputs D H →
    getRecordGuards.cost D ≤ K*(recordScale D H)^10 := by
  let mapper := Procedure.listMapWith (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r))
    (.box 0 0 0 0) [] smallGuard
  let gather := getBoxCount.pair getRecords
  let J := Procedure.listJoinWords.bound.eval 1
  let G := gather.bound.eval 1
  obtain ⟨K,hK⟩ := Procedure.cost_listMapWith Nat.bits Typed.record id (.box 0 0 0 0) []
  refine ⟨300000*K+16*J+G+40, fun D H hrow => ?_⟩
  let X := recordScale D H
  let C := smallGuard.bound.eval H
  let L := H+C
  let data := (D.boxes.length,D.records)
  let frames := D.records.map fun r => CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r)
  have hsize : (Typed.directory D).length + L + 4 = X := by simp [L,C,X,recordScale,Nat.add_assoc]
  have hx : 1 ≤ X := by omega
  have hd := directory_lengths D
  have hbl := list_length_le_code (listCode Typed.factor) D.boxes
  have hrl := list_length_le_code Typed.record D.records
  have hbits : D.boxes.length.bits.length ≤ D.boxes.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  change D.boxes.length ≤ (boxesCode D.boxes).length at hbl
  change D.records.length ≤ (recordsCode D.records).length at hrl
  have hdlen : (prodCode Nat.bits (listCode Typed.record) data).length+1 ≤ 4*X := by
    simp only [data,prodCode,pairBits_length]
    change 2*D.boxes.length.bits.length+(recordsCode D.records).length+1+1 ≤ _
    omega
  have hrows : D.records.length+1 ≤ X := by omega
  have hout (r : Record) (hr : r ∈ D.records) :
      (CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r)).length ≤ L := by
    apply (smallGuard.output_length_le (D.boxes.length,r)).trans
    exact Nat.add_le_add (hrow _ hr) (Procedure.eval_nat_mono _ (hrow _ hr))
  have hcost (r : Record) (hr : r ∈ D.records) : smallGuard.cost (D.boxes.length,r) ≤ C :=
    (smallGuard.cost_le_bound _).trans (Procedure.eval_nat_mono _ (hrow _ hr))
  have hs : Procedure.tabSpan (prodCode Nat.bits (listCode Typed.record)) D.records.length data L ≤ 6*X^2 := by
    unfold Procedure.tabSpan
    have hh : (D.records.length+1)*(L+1) ≤ X*X := Nat.mul_le_mul hrows (by omega)
    have hp : X ≤ X^2 := Nat.le_self_pow (by decide) _
    rw [pow_two] at hp ⊢
    omega
  have hm := hK (f := fun n r => CellMacro.Generator.serialized 8 (countedGuard n r)) smallGuard data (L := L) (C := C) hout hcost
  change mapper.cost data ≤ K*(D.records.length+1)*(C+_+_+1) at hm
  have hm' : mapper.cost data ≤ (300000*K)*X^10 := by
    apply hm.trans
    calc _ ≤ K*X*(X+(4*X)^9+(6*X^2)^2+1) := by gcongr; dsimp [L] at hsize; omega
         _ = K*(X*(X+(4*X)^9+(6*X^2)^2+1)) := Nat.mul_assoc ..
         _ ≤ K*(300000*X^10) := Nat.mul_le_mul_left _ (map_envelope X hx)
         _ = _ := by ring
  have hf := listCode_length_map_bound id (fun r => CellMacro.Generator.serialized 8 (countedGuard D.boxes.length r))
    D.records L hout
  change (listCode id frames).length ≤ D.records.length*(2*L+2)+1 at hf
  have hf' : (listCode id frames).length+1 ≤ 4*X^2 := by
    have hh := Nat.mul_le_mul (show D.records.length ≤ X by omega) (show 2*L+2 ≤ 2*X by omega)
    rw [Nat.mul_left_comm X 2 X,← pow_two] at hh
    have hp := Nat.one_le_pow 2 X hx
    omega
  have hpow (k : ℕ) (hk : k ≤ 10) : X^k ≤ X^10 := Nat.pow_le_pow_right (by omega) hk
  have hj : Procedure.listJoinWords.cost frames ≤ (16*J)*X^10 := by
    apply (Procedure.cost_listJoinWords frames).trans
    calc _ ≤ J*(4*X^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf' 2)
         _ = (16*J)*X^4 := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ (by decide))
  have hg := gather.cost_pow D (d := 4) (by dsimp [gather]; cqf_degree)
  have hg' := hg.trans (Nat.mul_le_mul_left G ((Nat.pow_le_pow_left (show (Typed.directory D).length+1 ≤ X by omega) 4).trans (hpow _ (by decide))))
  have hh := Procedure.cost_comp mapper gather D
  change (mapper.comp gather).cost D ≤ mapper.cost data + (4*(prodCode Nat.bits (listCode Typed.record) data).length+2) + gather.cost D at hh
  have hj' := Procedure.cost_comp Procedure.listJoinWords (mapper.comp gather) D
  change (Procedure.listJoinWords.comp (mapper.comp gather)).cost D ≤ Procedure.listJoinWords.cost frames + (4*(listCode id frames).length+2) + (mapper.comp gather).cost D at hj'
  unfold getRecordGuards
  rw [Procedure.cost_congrFun]
  change (Procedure.listJoinWords.comp (mapper.comp gather)).cost D ≤ (300000*K+16*J+G+40)*X^10
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  have hp₁ : X ≤ X^10 := by simpa using hpow 1 (by decide)
  have hp₂ := hpow 2 (by decide)
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketPhysical
section
/-! # The private tape clock with the original cell packet and boundary bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

/-- Translation and boundary injection add an exact term to the private validation work. -/
theorem packet_work (d : Directory) (p t : ℕ) (ext : List Bool) :
    let s := d.program p
    let metadata := Packet.bits d p
    let ops := (CompactMachine.withExternal ext s).expand []
    generationCost 8 metadata ext s t + (2*(stream ops).length+1) + budget ops =
      generatedWork s + (t+14*metadata.length+12*ext.length+22) := by
  dsimp only
  obtain ⟨hs,hb⟩ := CompactMachine.byteCosts_withExternal ext (d.program p) []
  rw [hs,hb]
  unfold generationCost generatedWork work
  omega

private theorem packet_envelope {X L M E m : ℕ} (hX : X = M+E+1) (hL : 1 ≤ L)
    (hm : m ≤ E) : m ≤ X^96*L ∧ (M+1)^2+E+1 ≤ 3*X^96 := by
  have hx : 1 ≤ X := by omega
  have hx1 : X ≤ X^96 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 96 by decide)
  have hx2 := Nat.pow_le_pow_right hx (show 2 ≤ 96 by decide)
  have hm2 := (Nat.pow_le_pow_left (show M+1 ≤ X by omega) 2).trans hx2
  have hmul := Nat.le_mul_of_pos_right (X^96) hL
  omega

private theorem packet_reorder (a b c : ℕ) : a*(3*b*c) = 3*a*(b*c) := by ring

/-- Both private-machine resource limits for an original sparse packet. The count and
width assumptions describe its transported data, and the translation parameter is the
actual time of the typed packet reader. -/
theorem eventually_typed_clock (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p t : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p (B*(n+2)^j) →
      t ≤ B*(M+E+1)^96*(n.size+1)^j →
      (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
      let s := D.program p
      let ops := (CompactMachine.withExternal ext s).expand []
      2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
        generationCost 8 (Packet.bits D p) ext s t + (2*(stream ops).length+1) + budget ops) ≤ n^25 := by
  let P := 4*(8*A+4)*((B+3).size+j+1)
  let C := B+42*(P+2)+34
  obtain ⟨ω,hω,room⟩ := eventually_compiled_load A C (max j 1)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room] with n hn
  intro r M E w p t hr hrω hM hE hw hwn D ext hExt st hf hc hg hstore hraw ht
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := (n.size+1)^(max j 1)
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hL₁ : n.size+1 ≤ L := by
    simpa only [pow_one] using Nat.pow_le_pow_right
      (show 1 ≤ n.size+1 by omega) (le_max_right j 1)
  have hLj : (n.size+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  have hlen := Packet.input_length_le D p ext st hstore hraw le_rfl
  change (Packet.input D p ext).length ≤ P*(M+1)^2*(n.size+1)+1+ext.length at hlen
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hYext : 1+ext.length ≤ Y := by dsimp [Y]; omega
  have hYL := Nat.le_mul_of_pos_right Y hL
  have hp1 : P*(M+1)^2*(n.size+1) ≤ P*(Y*L) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hL₁
  have hbytes : (Packet.input D p ext).length ≤ (P+2)*(Y*L) := by rw [Nat.add_mul]; omega
  have hmeta : (Packet.bits D p).length ≤ (Packet.input D p ext).length := by
    simp [Packet.input,codeWord_length]; omega
  obtain ⟨hext,hY96⟩ := packet_envelope (X := X) rfl hL hExt
  let T := X^96*L
  have hdata : (Packet.bits D p).length ≤ 3*(P+2)*T := by
    apply hmeta.trans (hbytes.trans ?_)
    calc (P+2)*(Y*L) ≤ (P+2)*((3*X^96)*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hY96)
         _ = _ := packet_reorder (P+2) (X^96) L
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ X (by dsimp [X]; omega)) hL
  have htime : t ≤ B*T := by rw [show B*T = B*X^96*L from (Nat.mul_assoc ..).symm]; exact ht.trans (Nat.mul_le_mul_left _ hLj)
  have hextra : t+14*(Packet.bits D p).length+12*ext.length+22 ≤ C*X^96*L := by
    rw [show C*X^96*L = C*T from Nat.mul_assoc ..]
    dsimp only [C]; simp only [Nat.add_mul,Nat.mul_assoc] at hdata ⊢
    change ext.length ≤ T at hext
    omega
  have hpre := hbytes.trans (Nat.mul_le_mul_right (Y*L) (show P+2 ≤ C by dsimp [C]; omega))
  rw [← Nat.mul_assoc] at hpre
  obtain ⟨hq,hclock⟩ := hn r M E w p hr hrω hM hE hw hwn D st hf hc hg _ _ hpre hextra
  refine ⟨hq,?_⟩
  dsimp only
  have h := packet_work D p t ext
  dsimp only at h
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGlobalClock
section
/-! # Transporting global binary identifiers in the physical private-cell call

A global row identifier or pointer may have magnitude polynomial in the batch size.
Only its binary width enters this estimate. Locally expanded wire addresses and repetition
counts retain the separate per-cell numeric bounds used by the validator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- A scalar transported in a machine word has at most the word's width in digits.
The fixed packet tags require two digits even at a smaller machine width. -/
theorem words_width (D : Directory) (p w : ℕ) (h : RawFields D p (2^w-1)) :
    ∀ v ∈ words D p, v.size ≤ max w 2 := by
  intro v hv
  rw [Nat.size_le]
  apply (words_bounded D p h _ hv).trans_lt
  apply max_lt_iff.mpr
  have hw := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_max_left w 2)
  have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_max_right w 2)
  have hp := pow_pos (show 0 < (2:ℕ) by decide) w
  norm_num at h2
  omega

end CellSparse.Packet

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

private theorem regroup (a x l : ℕ) : a*(3*x*l) = 3*a*(x*l) := by ring

/-- The word and step allowances with arbitrary global scalars in the packed input.
Their binary widths, and the measured original-packet translation time, may grow with
the batch word width. -/
theorem eventually_global_clock (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p t : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ (D : Directory) (ext : List Bool), ext.length ≤ E →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → (∀ v ∈ Packet.words D p, v.size ≤ B*(logWidth r n+1)^j) →
      t ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input D p ext)).length ≤ width n (1/2) ∧
      let s := D.program p
      let ops := (CompactMachine.withExternal ext s).expand []
      2*(3*((CompactFrame.pack w (Packet.input D p ext)).length*w)+
        generationCost 8 (Packet.bits D p) ext s t + (2*(stream ops).length+1) + budget ops) ≤ n^25 := by
  let P := (8*A+4)*(4*B+4)+1
  let C := B+42*P+34
  obtain ⟨ω,hω,room⟩ := eventually_compiled_load_log A C j
  refine ⟨ω,hω,?_⟩
  filter_upwards [room] with n hn
  intro r M E w p t hr hrω hM hE hw hwn D ext he st hf hc hg hstore hwidth ht
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := (logWidth r n+1)^j
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have hY : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have hExt : 1+ext.length ≤ Y*L := (show 1+ext.length ≤ Y by dsimp [Y]; omega).trans
    (Nat.le_mul_of_pos_right _ hL)
  have hbits := Packet.input_length_from_static D p ext st hstore hwidth
  have hwide : 4*(B*L)+4 ≤ (4*B+4)*L := by rw [Nat.add_mul,Nat.mul_assoc]; omega
  have hproduct : (8*A+4)*(M+1)^2*(4*(B*L)+4) ≤ ((8*A+4)*(4*B+4))*(Y*L) := by
    calc _ ≤ (8*A+4)*Y*((4*B+4)*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hwide
         _ = _ := by rw [Nat.mul_mul_mul_comm]
  have hpay : (Packet.input D p ext).length ≤ P*(Y*L) := by
    rw [show P*(Y*L) = ((8*A+4)*(4*B+4))*(Y*L)+Y*L from Nat.succ_mul ..]
    change _ ≤ (8*A+4)*(M+1)^2*(4*(B*L)+4)+1+ext.length at hbits
    omega
  have metaLen : (Packet.bits D p).length ≤ (Packet.input D p ext).length := by
    simp [Packet.input,codeWord_length]; omega
  let T := X^96*L
  have hx : 1 ≤ X := by dsimp [X]; omega
  have hx96 : X ≤ X^96 := by simpa only [pow_one] using Nat.pow_le_pow_right hx (show 1 ≤ 96 by decide)
  have hs96 := (Nat.pow_le_pow_left (show M+1 ≤ X by dsimp [X]; omega) 2).trans
    (Nat.pow_le_pow_right hx (show 2 ≤ 96 by decide))
  have hY96 : Y ≤ 3*X^96 := by
    dsimp only [Y]
    have : E ≤ X := by dsimp [X]; omega
    omega
  have hmeta : (Packet.bits D p).length ≤ 3*P*T :=
    (metaLen.trans hpay).trans ((Nat.mul_le_mul_left P (Nat.mul_le_mul_right L hY96)).trans_eq (regroup P (X^96) L))
  have hxT := hx96.trans (Nat.le_mul_of_pos_right _ hL)
  have heT : ext.length ≤ T := he.trans ((show E ≤ X by dsimp [X]; omega).trans hxT)
  have hT : 1 ≤ T := hx.trans hxT
  have htime : t ≤ B*T := by simpa only [T,Nat.mul_assoc] using ht
  have extra : t+14*(Packet.bits D p).length+12*ext.length+22 ≤ C*X^96*L := by
    rw [show C*X^96*L = C*T from Nat.mul_assoc ..]
    dsimp only [C]; simp only [Nat.add_mul,Nat.mul_assoc] at hmeta ⊢; omega
  have hlen := hpay.trans (Nat.mul_le_mul_right (Y*L) (show P ≤ C by dsimp [C]; omega))
  rw [← Nat.mul_assoc] at hlen
  obtain ⟨hq,hclock⟩ := hn r M E w p hr hrω hM hE hw hwn D st hf hc hg _ _ hlen extra
  refine ⟨hq,?_⟩
  have h := packet_work D p t ext
  dsimp only at h ⊢
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlRows
section
/-! # Native cell headers for the weighted sidecar scan and supplemental descriptor writer

The six-word sidecar header is available before any private report multiplicity
is read. Its two range ends refer to the true sorted original-bundle array.
The companion four-word row names the supplemental stream, counters and merged
record count. Both arrays use exactly the task builder's global ownership order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder Packing.Directory.ISA VPVNP.BurstRAM

/-- Fixed scalar header fields, supplementing the base task-builder allocation. -/
structure Layout extends TypedTaskBuilder.Layout where
  /-- Number of grouped live port rows before the per-cell private end column. -/
  ports : ℕ
  /-- Pointer in frame word 65 to those two-word live port rows. -/
  live : ℕ
  /-- Compact four-word supplemental control table. -/
  four : ℕ
  /-- Per-cell supplemental stream arena. -/
  supplemental : ℕ
  /-- Reserved supplemental stream words per cell. -/
  stride : ℕ
  /-- Two actual counters per cell, record count followed by encoded word count. -/
  counters : ℕ
  /-- One scratch word per cell for the merged count. -/
  merged : ℕ
  /-- Actual length of the uniform public list of gadget subtotal address vectors. -/
  reportWords : ℕ
  /-- Compact six-word original-site sidecar header table. -/
  six : ℕ
  /-- True first and past bundle ordinals per global cell from the public geometry sort. -/
  ranges : ℕ

/-- Four operands for the sparse typed packet supplemental writer. -/
def Layout.rowFour (l : Layout) (c : ℕ) : List ℕ :=
  [l.supplemental+l.stride*c,l.counters+2*c,l.merged+c,l.reportWords]

/-- Six operands for the actual owned-cell original-bundle scan. -/
def Layout.rowSix (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  [c,mem (l.banks+2*c+1),mem (l.offsets+2*l.cables+c),mem (l.live+2*l.ports+c),
    mem (l.ranges+2*c),mem (l.ranges+2*c+1)]

/-- Public outer and indirect fields read by the fused producer. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Ownership, real cell directory, and placement array pointers. -/
  frame : mem l.frame=l.team ∧ mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧
    mem (l.frame+87)=l.offsets ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+65)=l.live ∧
    mem (l.frame+1)*mem (l.frame+67)=l.ports ∧ mem (l.frame+92)=l.control
  /-- Frame-92 header words 11 through 18. -/
  control : mem (l.control+11)=l.four ∧ mem (l.control+12)=l.supplemental ∧
    mem (l.control+13)=l.stride ∧ mem (l.control+14)=l.counters ∧ mem (l.control+15)=l.merged ∧
    mem (l.control+16)=l.reportWords ∧ mem (l.control+17)=l.six ∧ mem (l.control+18)=l.ranges

/-- Physical input words consulted during one global-cell iteration. -/
def Layout.inputs (l : Layout) (c a : ℕ) : Prop :=
  a=l.banks+2*c ∨ a=l.banks+2*c+1 ∨ a=l.offsets+2*l.cables+c ∨ a=l.live+2*l.ports+c ∨
    a=l.ranges+2*c ∨ a=l.ranges+2*c+1

/-- Address spans written by the two compact control tables or their common count. -/
def Layout.outputs (l : Layout) (a : ℕ) : Prop :=
  (l.four ≤ a ∧ a < l.four+4*l.cells) ∨ (l.six ≤ a ∧ a < l.six+6*l.cells) ∨ a=l.frame+90

/-- Word bounds and disjoint live memory ranges. -/
structure Layout.Room (l : Layout) (w : ℕ) : Prop where
  /-- The two true scalar headers. -/
  frame : l.frame+112 < 2^w ∧ l.control+19 < 2^w
  /-- End of the four live input arrays. -/
  input : l.banks+2*l.cells < 2^w ∧ l.offsets+2*l.cables+l.cells < 2^w ∧
    l.live+2*l.ports+l.cells < 2^w ∧ l.ranges+2*l.cells < 2^w
  /-- End of the two returned tables. -/
  result : l.four+4*l.cells < 2^w ∧ l.six+6*l.cells < 2^w
  /-- Reserved supplement, counter, and merged-count addresses. -/
  fields : l.supplemental+l.stride*l.cells < 2^w ∧ l.counters+2*l.cells < 2^w ∧ l.merged+l.cells < 2^w
  /-- Reads of live control data never alias the two populated output arrays. -/
  inputApart : ∀ c < l.cells, ∀ a, l.inputs c a → ¬l.outputs a
  /-- Compact tables are disjoint and lie after the frame. -/
  outputApart : (l.four+4*l.cells ≤ l.six ∨ l.six+6*l.cells ≤ l.four) ∧ l.frame+112 ≤ l.four ∧ l.frame+112 ≤ l.six

/-- Memory after processing the cells before the cursor. -/
def Layout.image (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => mem
  | c+1 =>
    if l.owner mem c=l.team then
      let j := l.before mem c
      let z := putNat (l.image mem c) (l.six+6*j) (l.rowSix mem c)
      putNat z (l.four+4*j) (l.rowFour c)
    else l.image mem c

/-- The common populated count is written into frame word 90. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

private def indirect (r : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 61 63,.load r 62]

/-- Fetch the shared bases and initialize the global and compact ordinals. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 4,.constant 4 6,
  readFrame 5 62 63 0,readFrame 6 62 63 15,readFrame 7 62 63 72,
  readFrame 8 62 63 87,readFrame 60 62 63 7,.binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 9 62 63 65,readFrame 59 62 63 1,readFrame 60 62 63 67,.binary .mul 60 59 60,
  .binary .mul 60 2 60,.binary .add 9 9 60,
  readFrame 61 62 63 92,indirect 10 18,indirect 11 11,indirect 12 12,indirect 13 13,
  indirect 14 14,indirect 15 15,indirect 16 16,indirect 17 17,.copy 18 0,.copy 19 0]

/-- Read the real cell, its range of original bundles, and the four fixed supplemental operands. -/
def gather : Code := .block [
  .copy 22 18,.binary .mul 32 2 18,.binary .add 33 7 32,.load 21 33,
  .binary .add 33 33 1,.load 23 33,.binary .add 33 8 18,.load 24 33,.binary .add 33 9 18,.load 25 33,
  .binary .add 33 10 32,.load 26 33,.binary .add 33 33 1,.load 27 33,
  .binary .mul 28 13 18,.binary .add 28 12 28,.binary .add 29 14 32,.binary .add 30 15 18,.copy 31 16]

/-- Set the current compact output cursor and copy one fixed group of fields. -/
def pushAt (stride base : Reg) (rs : List Reg) : Code :=
  .seq (.block [.binary .mul 20 stride 19,.binary .add 20 base 20]) (pushWords rs)

/-- Write both compact owned rows, advancing the local cursor once. -/
def emit : Code :=
  .seq (pushAt 4 17 [22,23,24,25,26,27]) (.seq (pushAt 3 11 [28,29,30,31]) (.binary .add 19 19 1))

/-- One iteration always advances its public cell cursor. -/
def commit : Code := .seq (.ifEq 21 5 emit .nop) (.binary .add 18 18 1)

/-- One gather followed by the ownership branch. -/
def body : Code := .seq gather commit

/-- Return the actual compact owned-cell count to the shared frame. -/
def finish : Code := .block [.publicWord 62 0,.constant 63 90,.binary .add 62 62 63,.store 62 19]

/-- Complete deterministic pre-sidecar producer. -/
def program : Code := .seq setup (.seq (.whileLt 18 6 body) finish)

/-- The nineteen controls and the compact row count in the twenty low registers. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [0,1,2,4,6,l.team,l.cells,l.banks,l.offsets+2*l.cables,l.live+2*l.ports,l.ranges,
    l.four,l.supplemental,l.stride,l.counters,l.merged,l.reportWords,l.six,i,j].getD r.val 0

/-- Low registers at a global-cell boundary. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r=l.regValue i j r

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlMemory
section
/-! # Physical contents of the compact six- and four-word tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder VPVNP.BurstRAM CellPacket

variable (l : Layout) (mem : ℕ → ℕ)

private theorem lenSix (i : ℕ) : (l.rowSix mem i).length=6 := rfl
private theorem lenFour (i : ℕ) : (l.rowFour i).length=4 := rfl

/-- Physical input data survive all the compact header stores. -/
theorem image_outside {i a : ℕ} (hi : i ≤ l.cells) (ha : ¬l.outputs a) : l.image mem i a=mem a := by
  induction i with
  | zero => rfl
  | succ c ih =>
    have idx := l.before_le mem c
    have hc : c < l.cells := by omega
    have f : a < l.four ∨ l.four+4*l.cells ≤ a := by by_contra! hn; exact ha (.inl hn)
    have s : a < l.six ∨ l.six+6*l.cells ≤ a := by by_contra! hn; exact ha (.inr (.inl hn))
    rw [Layout.image]; split
    · rw [putNat_outside _ _ _ _ (by rw [lenFour]; omega),putNat_outside _ _ _ _ (by rw [lenSix]; omega)]
      exact ih (by omega)
    · exact ih (by omega)

variable {w : ℕ} (fit : l.Room w)
include fit

/-- Both compact records of a processed cell remain at their true owned ordinal. -/
theorem image_rows {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) (own : l.owner mem c=l.team) :
    WordsAt (l.image mem i) (l.six+6*l.before mem c) (l.rowSix mem c) ∧
    WordsAt (l.image mem i) (l.four+4*l.before mem c) (l.rowFour c) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have ci := l.before_le mem c
    have ii := l.before_le mem i
    have sep6 (k : Fin (l.rowSix mem c).length) :
        l.six+6*l.before mem c+k.val < l.four+4*l.before mem i ∨
        l.four+4*l.before mem i+(l.rowFour i).length ≤ l.six+6*l.before mem c+k.val := by
      have lim : k.val < 6 := k.isLt
      rw [lenFour]
      rcases fit.outputApart.1 with hh|hh <;> omega
    have sep4 (k : Fin (l.rowFour c).length) :
        l.four+4*l.before mem c+k.val < l.six+6*l.before mem i ∨
        l.six+6*l.before mem i+(l.rowSix mem i).length ≤ l.four+4*l.before mem c+k.val := by
      have lim : k.val < 4 := k.isLt
      rw [lenSix]
      rcases fit.outputApart.1 with hh|hh <;> omega
    by_cases same : c=i
    · subst i
      rw [Layout.image,ite_eq_left own]
      constructor
      · intro k
        rw [putNat_outside _ _ _ _ (sep6 k)]
        exact putNat_read _ _ _ k
      · exact fun k => putNat_read _ _ _ k
    · have lower := l.before_strict mem (show c < i by omega) own
      have ⟨sx,fx⟩ := ih (by omega) (by omega)
      rw [Layout.image]
      split
      · constructor
        · intro k
          have lim : k.val < 6 := k.isLt
          rw [putNat_outside _ _ _ _ (sep6 k),putNat_outside _ _ _ _ (Or.inl (by omega))]
          exact sx k
        · intro k
          have lim : k.val < 4 := k.isLt
          rw [putNat_outside _ _ _ _ (Or.inl (by omega)),putNat_outside _ _ _ _ (sep4 k)]
          exact fx k
      · exact ⟨sx,fx⟩

/-- The published local count addresses exactly both streams, with genuine global ownership.
This includes owned cells whose original-bundle interval is empty. -/
theorem published_rows {j : ℕ} (hj : j < l.before mem l.cells) :
    let c := globalCell l.toLayout mem j
    WordsAt (l.published mem) (l.six+6*j) (l.rowSix mem c) ∧
    WordsAt (l.published mem) (l.four+4*j) (l.rowFour c) := by
  intro c
  obtain ⟨hc,own,rk⟩ := global_spec l.toLayout mem hj
  have ⟨sx,fx⟩ := image_rows l mem fit hc le_rfl own
  change l.before mem c=j at rk
  constructor
  · intro k
    have hh : l.six+6*j+k.val ≠ l.frame+90 := by have := fit.outputApart.2.2; omega
    rw [Layout.published,Function.update_of_ne hh,← rk]
    exact sx k
  · intro k
    have hh : l.four+4*j+k.val ≠ l.frame+90 := by have := fit.outputApart.2.1; omega
    rw [Layout.published,Function.update_of_ne hh,← rk]
    exact fx k

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlGather
section
/-! # Exact row fields for the pre-sidecar native scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM TypedTaskBuilder

/-- Physical register values produced at the current global cell. -/
structure Layout.Gathered (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The low immutable registers and cursors. -/
  ready : l.Ready i j z
  /-- Team owning the actual cell. -/
  owner : z.reg 21=l.owner mem i
  /-- Live original-bundle scan row. -/
  six : [22,23,24,25,26,27].map z.reg=l.rowSix mem i
  /-- Supplemental packet writer row. -/
  four : [28,29,30,31].map z.reg=l.rowFour i

set_option maxHeartbeats 1200000 in
/-- Each physical field comes from the declared memory or its fixed scalar offset. -/
theorem gather_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (mem : ℕ → ℕ) (fit : l.Room w) (i j : ℕ) (hi : i < l.cells)
    (ready : l.Ready i j (.ofWords s m)) (read : ∀ a, l.inputs i a → readings m a=mem a) :
    BoundedRun pub mac gather s m gather.slots (fun z => l.Gathered mem i j z ∧ z.mem=readings m) := by
  let z := NatState.ofWords s m
  have hr := ready
  unfold Layout.Ready at hr
  have safe : gather.fixedSafe w (readings pub) z := by
    change gather.fixedSafe w (readings pub) (.ofWords s m)
    simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue]
    have := fit.fields; have := fit.input
    have := Nat.mul_le_mul_left l.stride hi.le
    omega
  apply (gather.runFixed pub mac s m safe).mono le_rfl
  rintro t rfl
  have regs (r : Reg) (h : r.val < 20) : readings s r=l.regValue i j r := ready r h
  have h1 := read _ (.inl rfl)
  have h2 := read _ (.inr (.inl rfl))
  have h3 := read _ (.inr (.inr (.inl rfl)))
  have h4 := read _ (.inr (.inr (.inr (.inl rfl))))
  have h5 := read _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have h6 := read _ (.inr (.inr (.inr (.inr (.inr rfl)))))
  refine ⟨⟨fun r h => (Code.fixedEval_protected gather (readings pub) z (by decide) r h).trans (ready r h),?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    regs,Layout.regValue,Layout.rowSix,Layout.rowFour,TypedTaskBuilder.Layout.owner,NatState.ofWords,h1,h2,h3,h4,h5,h6]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end
