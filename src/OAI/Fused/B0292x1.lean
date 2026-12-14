-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0292x0
import OAI.Fused.B0247
import OAI.Computability.BorderVNP.CellPacketInputSize
import OAI.Fused.B0285x1
import OAI.Fused.B0234
import OAI.Fused.B0285x0
import OAI.Fused.B0207x0

-- SOURCE OAI.Computability.BorderVNP.CellLocalSweep
section
/-! # Preparing short per-factor packets during the private site scan

The sweep parameters are computed before its box traversal. Each box materializes its
start, base, stride, factor count and copy count, and retains its one-copy factor list.
A factor invocation then receives only the block header, its own ordinal and its own table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open private sweep_eq_sequence from OAI.Fused.B0292x0

/-- Sweep parameters, starting occurrence and a single resolved box. -/
abbrev BlockArg := Params × ℕ × BoxBlock

/-- Materialized block header, copy count and its one-copy list of factors. -/
abbrev BlockData := (Params × BlockFields) × (ℕ × List Factor)

/-- Encode the sweep parameters, starting occurrence and box for a single visit. -/
abbrev blockArgCode := prodCode paramsCode (prodCode Nat.bits blockCode)
/-- Encode the parameters and materialized block fields together with the copy count and
the factor list for one copy. -/
abbrev blockDataCode := prodCode (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))

/-- Compute the fields shared across the factors of one repeated box. -/
def prepare (b : BlockArg) : BlockData :=
  ((b.1,b.2.1,b.2.2.base,b.2.2.stride,b.2.2.factors.length),b.2.2.copies,b.2.2.factors)

/-- Actual procedure reading a box and computing its factor count once before the factor loop. -/
noncomputable def prepareBlock : Procedure blockArgCode blockDataCode prepare := by
  let p := Procedure.first paramsCode (prodCode Nat.bits blockCode)
  let tail := Procedure.second paramsCode (prodCode Nat.bits blockCode)
  let start := (Procedure.first Nat.bits blockCode).comp tail
  let box := (Procedure.second Nat.bits blockCode).comp tail
  let fs := blockFactors.comp box
  let count := (Procedure.listLength Typed.factor (.truth [] [])).comp fs
  let fields := start.pair ((blockBase.comp box).pair ((blockStride.comp box).pair count))
  exact (p.pair fields).pair ((blockCopies.comp box).pair fs)

/-- Project one short factor packet from an indexed traversal of the stored one-copy list. -/
noncomputable def itemPacket : Procedure (prodCode blockDataCode (prodCode Nat.bits Typed.factor)) code
    (fun x => (x.1.1,x.2)) := by
  let owner := Procedure.first blockDataCode (prodCode Nat.bits Typed.factor)
  let ctx := (Procedure.first (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))).comp owner
  exact ctx.pair (Procedure.second blockDataCode (prodCode Nat.bits Typed.factor))

/-- The precise command tree printed from prepared scalar fields and the list of factors. -/
def blockTree (mode : Pass) (b : BlockData) : Stmt :=
  .loop (.lit b.2.1) (sequence (b.2.2.zipIdx.map (fun fj =>
    body mode b.1.1 fj.1 (index (b.1,fj.2,fj.1) 0) (offset (b.1,fj.2,fj.1) 0) (.index 0))))

/-- Print one loop header and each stored factor's one-copy body. -/
noncomputable def blockPrinter (mode : Pass) : Statement blockDataCode (blockTree mode) := by
  let t := Procedure.second (prodCode paramsCode fieldsCode) (prodCode Nat.bits (listCode Typed.factor))
  let copies := (Procedure.first Nat.bits (listCode Typed.factor)).comp t
  let fs := (Procedure.second Nat.bits (listCode Typed.factor)).comp t
  let row := (printer mode).comp itemPacket
  let cmds := sequenceMapIdx (f := fun (b : BlockData) j f => body mode b.1.1 f
    (index (b.1,j,f) 0) (offset (b.1,j,f) 0) (.index 0)) (.truth [] []) fs row
  exact loopStmt (litAddr copies) cmds

/-- The prepared box printer emits precisely its original sparse fragment. -/
noncomputable def fragment (mode : Pass) : Statement blockArgCode (fun b =>
    b.2.2.fragment b.2.1 (body mode b.1)) := by
  have eq (b : BlockArg) : blockTree mode (prepare b) = b.2.2.fragment b.2.1 (body mode b.1) := rfl
  exact ((blockPrinter mode).comp prepareBlock).congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (eq x))

/-- Native box visit input. Its first part is the already prepared sweep parameter tuple. -/
abbrev SweepInput := Params × Directory

/-- Encode the fixed sweep parameters and the directory to traverse. -/
abbrev sweepCode := prodCode paramsCode Typed.directory
/-- Extend a sweep input with the index and contents of the box being visited. -/
abbrev visitCode := prodCode sweepCode (prodCode Nat.bits blockCode)

/-- Find the globally correct start of this particular block and transfer its local tuple. -/
noncomputable def visitPacket : Procedure visitCode blockArgCode (fun x =>
    (x.1.1,(((x.1.2.blocks).take x.2.1).map fun b => b.copies*b.factors.length).sum,x.2.2)) := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  let start := getBlockStart.comp (d.pair i)
  exact p.pair (start.pair b)

/-- Mathematical visit addressed by an indexed box row. -/
def visitTree (mode : Pass) (x : SweepInput) (j : ℕ) (b : BoxBlock) : Stmt :=
  b.fragment (((x.2.blocks.take j).map fun t => t.copies*t.factors.length).sum) (body mode x.1)

/-- Prepare and run this particular visited box. -/
noncomputable def visitStmt (mode : Pass) : Statement visitCode (fun x => visitTree mode x.1 x.2.1 x.2.2) :=
  ((fragment mode).comp visitPacket).congrFun (fun _ => rfl)

private theorem visit_sequence (mode : Pass) (x : SweepInput) :
    sequence (x.2.blocks.zipIdx.map (fun bj => visitTree mode x bj.2 bj.1)) =
      sweep (body mode x.1) x.2.blocks 0 := by
  rw [sweep_eq_sequence,List.mapIdx_eq_zipIdx_map]
  simp only [Nat.zero_add,visitTree]

/-- Sweep the boxes in public order, with fixed precomputed sweep parameters. -/
noncomputable def sweepPrinter (mode : Pass) : Statement sweepCode (fun x => sweep (body mode x.1) x.2.blocks 0) := by
  let blocks := getBlocks.comp (Procedure.second paramsCode Typed.directory)
  let out := sequenceMapIdx (f := visitTree mode) (⟨0,0,0,[]⟩ : BoxBlock) blocks (visitStmt mode)
  exact out.congrFun (fun x => congrArg (CellMacro.Generator.serialized 8) (visit_sequence mode x))

/-- Prepare parameters once from the caller and run the fixed local-packet sweep. -/
noncomputable def sweepStmt {α : Type} {ea : α → List Bool} {dir : α → Directory} {ps : α → Params}
    (mode : Pass) (hd : Procedure ea Typed.directory dir) (hp : Procedure ea paramsCode ps) :
    Statement ea (fun x => sweep (body mode (ps x)) (dir x).blocks 0) :=
  (sweepPrinter mode).comp (hp.pair hd)

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTypedDirectorySize
section
/-! # Physical size of the private compiler's typed directory

Each nested list quotes its elements and contributes one empty-list tag.
The scalar transport has one count field per list. Charging those tags against
the transported fields controls the real compiler input even for empty boxes
and empty reported words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem list_charge {α : Type} (raw : α → List ℕ) (enc : α → List Bool) (xs : List α)
    {C W : ℕ} (hW : 0 < W) (hr : ∀ x ∈ xs, 0 < (raw x).length)
    (he : ∀ x ∈ xs, (enc x).length ≤ C*(raw x).length*W) :
    (listCode enc xs).length ≤ (2*C+2)*(fieldList raw xs).length*W := by
  induction xs with
  | nil =>
    change 1 ≤ (2*C+2)*1*W
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have hpos := hr x List.mem_cons_self
    have htail := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => he z (.tail _ hz))
    have hlen : (fieldList raw (x::xs)).length = (raw x).length + (fieldList raw xs).length := by
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_assoc]
    rw [listCode_length_cons,hlen,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ htail
    calc 2*(enc x).length+2 ≤ 2*(C*(raw x).length*W)+2*((raw x).length*W) := by
           have h := Nat.mul_pos hpos hW
           omega
         _ = _ := by ring

private theorem typed_vector (bs : List ℕ) {U : ℕ} (h : ∀ i ∈ bs, i ≤ U) :
    (Typed.naturals bs).length ≤ 4*(vector bs).length*(U.size+1) := by
  have hh := list_charge (fun i : ℕ => [i]) Nat.bits bs (C := 1) (W := U.size+1)
    (by omega) (fun _ _ => by simp)
    (fun i hi => by simp only [List.length_singleton,Nat.size_eq_bits_len,Nat.one_mul]; have := Nat.size_le_size (h i hi); omega)
  have hv : fieldList (fun i : ℕ => [i]) bs = vector bs := by simp [fieldList,vector]
  simpa only [hv] using hh

/-- The complete typed CQF directory has length linear in its scalar count and largest
field width. Every stored factor is charged, including factors in unreferenced boxes. -/
theorem typed_directory_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.directory D).length ≤ 300*(words D p).length*(U.size+1) := by
  let W := U.size+1
  have hW : 0 < W := by dsimp [W]; omega
  have hf (f : Factor) : 0 < (factor f).length := by cases f <;> simp [factor,port,vector]
  have hr (r : Record) : 0 < (record r).length := by cases r <;> simp [record,port,vector,fieldList]
  have hbox (fs : List Factor) (hm : fs ∈ D.boxes) :
      (listCode Typed.factor fs).length ≤ 66*(fieldList factor fs).length*W :=
    list_charge factor Typed.factor fs (C := 32) hW (fun f _ => hf f)
      (fun f hf' => typed_factor_length f ((h.boxes fs hm).2 f hf'))
  have hb := list_charge (fieldList factor) (listCode Typed.factor) D.boxes (C := 66) hW
    (fun fs _ => by simp [fieldList]) hbox
  have hrec := list_charge record Typed.record D.records (C := 64) hW (fun r _ => hr r)
    (fun r hm => typed_record_length r (h.records r hm))
  have hrep := list_charge vector Typed.naturals D.reportedCounts (C := 4) hW
    (fun bs _ => by simp [vector]) (fun bs hm => typed_vector bs ((h.reports bs hm).2))
  simp only [Typed.directory,prodCode,pairBits_length,words,List.length_append,List.length_singleton]
  change _ ≤ 300*(1+_+_+_)*W
  rw [show 300*(1+(fieldList (fieldList factor) D.boxes).length+(fieldList record D.records).length+
      (fieldList vector D.reportedCounts).length)*W =
      300*W+300*((fieldList (fieldList factor) D.boxes).length*W)+300*((fieldList record D.records).length*W)+
      300*((fieldList vector D.reportedCounts).length*W) by ring]
  rw [Nat.mul_assoc] at hb hrec hrep
  omega

/-- The private-wire count precedes the directory as one canonical quoted scalar. -/
theorem typed_input_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.input (p,D)).length ≤ 320*(words D p).length*(U.size+1) := by
  have hd := typed_directory_length D p h
  have hp := Nat.size_le_size h.privateWires
  have hw : 0 < (words D p).length := by simp [words]
  have hW := Nat.le_mul_of_pos_left (U.size+1) hw
  simp only [Typed.input,prodCode,pairBits_length,Nat.size_eq_bits_len]
  rw [Nat.mul_assoc] at hd ⊢
  omega

private theorem static_size (D : Directory) (p : ℕ) {A M U B j n C T : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (hu : U ≤ B*(n+2)^j)
    (hT : T ≤ C*(words D p).length*(U.size+1)) :
    T ≤ C*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  have h₁ := words_length_from_static D p hs hstore
  have h₂ := CellMacro.Generator.size_of_polynomial_field hu
  have hw : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  calc T ≤ C*(words D p).length*(U.size+1) := hT
       _ ≤ C*((8*A+4)*(M+1)^2)*((B.size+j+1)*(n.size+1)) :=
         Nat.mul_le_mul (Nat.mul_le_mul_left C h₁) hw
       _ = _ := by ring

/-- The complete typed directory occupies quadratic local-load space times one binary-width factor. -/
theorem typed_directory_length_static (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    (Typed.directory D).length ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) :=
  static_size D p hs hstore hu (typed_directory_length D p h)

/-- The same static scale bounds the complete typed input to the finite compiler. -/
theorem typed_input_length_static (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    (Typed.input (p,D)).length ≤ 320*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) :=
  static_size D p hs hstore hu (typed_input_length D p h)

end CellSparse.Packet

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTypedBlockSize
section
/-! # Bit length of the resolved one-copy block directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Field widths of resolved references are inherited from the original public records
and the actual referenced private tables. A missing private table has no factors. -/
theorem resolved_fields (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧
      ∀ f ∈ b.factors, FactorFields f U := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    obtain ⟨_,_,hbase,hc,hs⟩ := h.records (.box id base c stride) hr
    refine ⟨hbase,hc,hs,?_⟩
    intro f hf
    by_cases hi : id < D.boxes.length
    · exact (h.boxes D.boxes[id] (List.getElem_mem hi)).2 f
        (by simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hf)
    · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,List.not_mem_nil] at hf

private def factorMass (fs : List Factor) := (fs.map fun f => 10000*f.staticMass).sum

private theorem factor_list_length (fs : List Factor) {U : ℕ}
    (h : ∀ f ∈ fs, FactorFields f U) :
    (listCode Typed.factor fs).length ≤ 2*(fs.length+factorMass fs)*(U.size+1)+1 := by
  induction fs with
  | nil => simp [listCode,factorMass]
  | cons f fs ih =>
    have hx := typed_factor_length_of_mass f (h f List.mem_cons_self)
    have hi := ih (fun x hx => h x (.tail _ hx))
    simp only [factorMass,List.map_cons,List.sum_cons,List.length_cons,listCode_length_cons] at hi ⊢
    nlinarith only [hx,hi,Nat.zero_le (f.staticMass*(U.size+1)),Nat.zero_le U.size]

private theorem block_entry_length (b : BoxBlock) {U : ℕ}
    (h : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧ ∀ f ∈ b.factors, FactorFields f U) :
    2*(blockCode b).length+2 ≤
      8*(4+b.factors.length+factorMass b.factors)*(U.size+1) := by
  have hl := factor_list_length b.factors h.2.2.2
  have hb := Nat.size_le_size h.1
  have hc := Nat.size_le_size h.2.1
  have hs := Nat.size_le_size h.2.2.1
  simp only [blockCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [hl,hb,hc,hs,Nat.zero_le (b.factors.length*(U.size+1)),
    Nat.zero_le (factorMass b.factors*(U.size+1)),Nat.zero_le U.size]

/-- Resolving repeated private references increases stored data only according to the
actual one-copy sweep mass and the widths of the original scalar fields. -/
theorem resolved_length_le (D : Directory) {p U : ℕ} (h : RawFields D p U) :
    (listCode blockCode D.blocks).length ≤ 8*D.boxMass*(U.size+1) := by
  have gen (bs : List BoxBlock) (hh : ∀ b ∈ bs, b ∈ D.blocks) :
      (listCode blockCode bs).length ≤
        8*((bs.map fun b => 4+b.factors.length+factorMass b.factors).sum+1)*(U.size+1) := by
    induction bs with
    | nil => simp [listCode]; omega
    | cons b bs ih =>
      have hi := ih (fun z hz => hh z (.tail _ hz))
      have hx := block_entry_length b (resolved_fields D h b (hh b List.mem_cons_self))
      simp only [listCode_length_cons,List.map_cons,List.sum_cons]
      nlinarith only [hi,hx]
  exact gen D.blocks (fun _ hx => hx)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalVisitMeter
section
/-! # Preparing a resolved box with its original global ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
open private sum_length from OAI.Fused.B0285x0
open private weights_le from OAI.Fused.B0285x1

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Physical size of the prepared sweep parameters and its compact directory. -/
def sweepSpan (x : SweepInput) := (paramsCode x.1).length+blockSpan x.2

/-- The additional input of a particular indexed visit contains one ordinal and block. -/
def visitSpan (x : SweepInput × ℕ × BoxBlock) :=
  sweepSpan x.1+x.2.1.bits.length+(blockCode x.2.2).length

/-- The actual local packet used by the indexed visit. -/
def visit (x : SweepInput) (i : ℕ) (b : BoxBlock) : BlockArg :=
  (x.1,((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum,b)

private theorem visit_code_size (x : SweepInput × ℕ × BoxBlock) :
    (visitCode x).length+1 ≤ 8*(visitSpan x+1) := by
  have hd : (Typed.directory x.1.2).length ≤ blockSpan x.1.2 := Nat.le_add_right ..
  change (prodCode (prodCode paramsCode Typed.directory) (prodCode Nat.bits blockCode) x).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visitSpan,sweepSpan]
  omega

/-- The binary starting ordinal has length bounded by the encoded list of compact
block multiplicities, including when a block's repeat count is extremely large. -/
theorem start_bits_le (D : Directory) (i : ℕ) :
    ((D.blocks.take i).map fun b : BoxBlock => b.copies*b.factors.length).sum.bits.length ≤ blockSpan D := by
  let ws := D.blocks.map fun b => b.copies*b.factors.length
  have h := sum_length (ws.take i) 0
  have hc := (listCode_length_take_le Nat.bits i ws).trans (weights_le D.blocks)
  rw [List.map_take]
  change (ws.take i).sum.bits.length ≤ blockSpan D
  change ((ws.take i).sum+0).bits.length ≤ (listCode Nat.bits (ws.take i)).length+0 at h
  simp only [blockSpan,Nat.add_zero] at h ⊢
  omega

/-- The visited local argument contains no copy of the full private directory. -/
theorem visit_arg_size (x : SweepInput) (i : ℕ) (b : BoxBlock) (hb : b ∈ x.2.blocks) :
    (blockArgCode (visit x i b)).length+1 ≤ 5*(sweepSpan x+1) := by
  have h := start_bits_le x.2 i
  have hh := code_le_of_mem blockCode hb
  have hw : (listCode blockCode x.2.blocks).length ≤ blockSpan x.2 := Nat.le_add_left ..
  change (prodCode paramsCode (prodCode Nat.bits blockCode) (visit x i b)).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visit,sweepSpan]
  omega

/-- Project the sweep directory once and recover the resolved one-copy list. -/
theorem measured_sweepBlocks : Procedure.Measured sweepSpan 30
    (getBlocks.comp (Procedure.second paramsCode Typed.directory)) id := by
  apply Procedure.Measured.comp
  · apply Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H:=3)
    intro x
    simp only [id_eq,prodCode,pairBits_length,sweepSpan,blockSpan]
    omega
  · apply Procedure.Measured.reparam measured_getBlocks _ (H:=1)
    simp [sweepSpan]

/-- The physical subroutine computing the globally correct block start costs at most
degree thirty in the true directory, sweep parameters, block and index. -/
theorem measured_visitPacket : Procedure.Measured visitSpan 30 visitPacket id := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  have hp : Procedure.Measured visitSpan 30 p id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hd : Procedure.Measured visitSpan 30 d id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hi : Procedure.Measured visitSpan 30 i id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hb : Procedure.Measured visitSpan 30 b id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  unfold visitPacket
  apply Procedure.Measured.pair _ _ _ hp
  apply Procedure.Measured.pair _ _ _ _ hb
  apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hd hi)
  apply Procedure.Measured.reparam measured_getBlockStart _ (H:=1)
  intro x
  simp only [visitSpan,sweepSpan,Nat.one_mul,id_eq,Function.comp_apply]
  omega

/-- An actual visit to an indexed block fits the entire sweep size within a fixed factor. -/
theorem visitSpan_le (x : SweepInput) (i : Fin x.2.blocks.length) :
    visitSpan (x,i.val,x.2.blocks[i])+1 ≤ 3*(sweepSpan x+1) := by
  have hi : i.val.bits.length ≤ i.val := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code blockCode x.2.blocks
  have hb := code_le_of_mem blockCode (List.getElem_mem i.isLt)
  change (blockCode x.2.blocks[i]).length ≤ _ at hb
  have hh := i.isLt
  simp only [visitSpan,sweepSpan,blockSpan]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalPrepareCost
section
/-! # Actual cost of preparing a block and extracting its short per-factor packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Computing the factor-list length is the only counting operation in block preparation.
The concrete projection, pairing, and length programs have a fourth-degree clock here. -/
theorem prepareBlock_measured : Procedure.Measured (fun x => (blockArgCode x).length) 4 prepareBlock id :=
  Procedure.Measured.of_degree _ 4 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

/-- Projecting a single precomputed header and a single table is a linear cost, independent
of the subsequent local table-printing time. -/
theorem itemPacket_measured :
    Procedure.Measured (fun x => (prodCode blockDataCode (prodCode Nat.bits Typed.factor) x).length) 1 itemPacket id :=
  Procedure.Measured.of_degree _ 1 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

/-- Materializing the block header retains one copy of the factor list. The binary factor
count consumes at most the length of that list's encoding. -/
theorem prepare_length (b : BlockArg) :
    (blockDataCode (prepare b)).length+1 ≤ 8*((blockArgCode b).length+1) := by
  have h : b.2.2.factors.length.bits.length ≤ b.2.2.factors.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have count := h.trans (list_length_le_code Typed.factor b.2.2.factors)
  simp only [blockDataCode,blockArgCode,prepare,fieldsCode,blockCode,prodCode,pairBits_length]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellBoxSpanStatic
section
/-! # Static bound for source and resolved box words

Resolving a reference may repeat a one-copy table. Its output length is charged
to the directory's resolved box mass. Together with the complete typed input
this controls the actual cost of reference resolution and the visit counter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Static size of the source and resolved one-copy block tables combined. -/
theorem blockSpan_static_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (hraw : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    blockSpan D ≤ (300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  have hs₁ := typed_directory_length_static D p hs hstore hraw hu
  have hs₂ := resolved_length_le D hraw
  have hb := CellMacro.Generator.size_of_polynomial_field hu
  have hwidth : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  have hm : M+1 ≤ (M+1)^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ M+1) (by decide : 1 ≤ 2)
  have hbox := hs.boxes.trans (Nat.mul_le_mul_left A hm)
  unfold blockSpan
  calc _ ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1)+8*D.boxMass*(U.size+1) :=
           Nat.add_le_add hs₁ hs₂
       _ ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1)+8*(A*(M+1)^2)*((B.size+j+1)*(n.size+1)) :=
           Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hbox) hwidth) _
       _ = _ := by ring

/-- A fixed clock of degree `d` on the actual combined table lengths incurs degree
`2*d` in the local load and degree `d` in the global binary width. -/
theorem meter_static_of_blockSpan {β : Type} {eb : β → List Bool} {f : Directory → β}
    {d : ℕ} {prog : Procedure Typed.directory eb f} (hp : Procedure.Measured blockSpan d prog id)
    (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      prog.meter D ≤ C*(M+1)^(2*d)*(n.size+1)^d := by
  obtain ⟨K,hK⟩ := hp
  let T := (300*(8*A+4)+8*A)*(B.size+j+1)
  refine ⟨(K+1)*(T+1)^d,by positivity,?_⟩
  intro D p M U n hs hstore hraw hu
  have hb := blockSpan_static_le D p hs hstore hraw hu
  let L := (M+1)^2*(n.size+1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hspan : blockSpan D+1 ≤ (T+1)*L := by
    change blockSpan D ≤ T*(M+1)^2*(n.size+1) at hb
    rw [Nat.mul_assoc] at hb
    change blockSpan D ≤ T*L at hb
    rw [Nat.add_mul,Nat.one_mul]
    omega
  calc prog.meter D ≤ K*(blockSpan D+1)^d := hK D
       _ ≤ (K+1)*((T+1)*L)^d := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hspan d)
       _ = (K+1)*(T+1)^d*(M+1)^(2*d)*(n.size+1)^d := by
          simp only [L,Nat.mul_pow,← pow_mul,Nat.mul_assoc]

/-- Clock for the physical visit-count subroutine, with one coefficient valid for all
directories, private-wire counts and local loads at these fixed scale parameters. -/
theorem getVisitCount_meter_static (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      getVisitCount.meter D ≤ C*(M+1)^60*(n.size+1)^30 :=
  meter_static_of_blockSpan measured_getVisitCount A B j

/-- The physical reference-resolution procedure has the same clock exponents. -/
theorem getBlocks_meter_static (A B j : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : Directory) (p M U n : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
      getBlocks.meter D ≤ C*(M+1)^60*(n.size+1)^30 :=
  meter_static_of_blockSpan measured_getBlocks A B j

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetEmit
section
/-! # Compiling all reported gadget subtotals on the private bit stacks

Each report visits all box factors in their physical order, checks the resulting
prefix-count rectangle, and consumes the rectangle before the next report.
The finite compiler only materializes a single body per repeated copy loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}
variable {dir : α → Directory} {label : α → ℕ} {bits : α → List ℕ}

/-- Fixed binary scalar procedure for the local prefix rectangle size. -/
noncomputable def gadgetRectangle : Procedure Nat.bits Nat.bits (fun n => (n+1)*(n+1)) :=
  Procedure.binaryMul.comp ((prefixSucc (Procedure.identity Nat.bits)).pair
    (prefixSucc (Procedure.identity Nat.bits)))

/-- Fixed initialization printer on the binary cap alone. -/
noncomputable def gadgetInit : Statement Nat.bits (fun n => Prefix.initGen 0 n) :=
  prefixInit (Procedure.constant Nat.bits Nat.bits 0) (Procedure.identity Nat.bits)

private noncomputable def rectangle {cap : α → ℕ} (hc : Procedure ea Nat.bits cap) :
    Procedure ea Nat.bits (fun x => (cap x+1)*(cap x+1)) :=
  gadgetRectangle.comp hc

/-- Emit the initialization, all globally indexed transitions, and the terminal
candidate test for one original reported subtotal. -/
noncomputable def gadgetCheckerStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.checker (dir x) (label x) (bits x)) := by
  let cap := getVisitCount.comp hd
  let aux := rectangle cap
  let zero := Procedure.constant ea Nat.bits 0
  let sweep := Local.sweepStmt .gadget hd (cap.pair (aux.pair hi))
  exact seqStmt (gadgetInit.comp cap) (seqStmt sweep (Finish.localStmt zero aux cap hs))

/-- Emit one subtotal check inside its unique local flag rectangle. -/
noncomputable def gadgetRowStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.row (dir x) (label x) (bits x)) :=
  scopedFlags (rectangle (getVisitCount.comp hd)) (gadgetCheckerStmt hd hi hs)

/-- Emit each report in the original list order, using its zero-based position
as the gadget identifier and its actual binary count wires. -/
noncomputable def subtotalGuardsStmt (hd : Procedure ea Typed.directory dir) :
    Statement ea (fun x => (dir x).subtotalGuards) := by
  let env := Procedure.first ea (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second ea (prodCode Nat.bits Typed.naturals)
  let i := (Procedure.first Nat.bits Typed.naturals).comp entry
  let wires := (Procedure.second Nat.bits Typed.naturals).comp entry
  let row := gadgetRowStmt (hd.comp env) i wires
  exact sequenceMapIdx (f := fun x i bs => Gadget.row (dir x) i bs) [] (getReports.comp hd) row

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalSweepFields
section
/-! # Scalar fields on the actual resolved box visits

Resolution chooses an original stored factor list or the empty default.
Its prefix ordinal is bounded by the number of records times the largest
copy count times the largest stored factor count. The three independently
computed sweep parameters may be larger than any raw directory field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

/-- A resolved box contains an original stored factor list, or the default empty list. -/
theorem resolved_factors_source (D : Directory) (b : BoxBlock) (hb : b ∈ D.blocks) :
    b.factors = [] ∨ b.factors ∈ D.boxes := by
  obtain ⟨r,_,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    by_cases hi : id < D.boxes.length
    · right
      simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using List.getElem_mem hi
    · left
      simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]

/-- Fixed dimensions of all stored factor tables transfer to every actual private visit. -/
theorem resolved_tableBound (D : Directory) {T : ℕ}
    (ht : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) (b : BoxBlock) (hb : b ∈ D.blocks)
    (f : Factor) (hf : f ∈ b.factors) : f.TableBound T := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he] at hf
  · exact ht _ hs _ hf

/-- Every resolved one-copy list retains its bounded original count. -/
theorem resolved_factor_count (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.factors.length ≤ U := by
  rcases resolved_factors_source D b hb with he|hs
  · simp [he]
  · exact (h.boxes _ hs).1

/-- The cumulative start of any prefix uses at most the cube of the raw scalar bound. -/
theorem resolved_prefix_le (D : Directory) {p U : ℕ} (h : RawFields D p U) (i : ℕ) :
    ((D.blocks.take i).map fun b => b.copies*b.factors.length).sum ≤ U^3 := by
  have len : (D.blocks.take i).length ≤ U := calc
    _ ≤ D.blocks.length := by simp only [List.length_take]; exact min_le_right ..
    _ ≤ D.records.length := List.length_filterMap_le ..
    _ ≤ U := h.lengths.2.1
  have hsum := List.sum_le_sum (l := D.blocks.take i) (g := Function.const _ (U*U)) (fun b hb =>
    Nat.mul_le_mul (resolved_fields D h b (List.mem_of_mem_take hb)).2.1
      (resolved_factor_count D h b (List.mem_of_mem_take hb)))
  simp only [List.map_const,List.sum_replicate,nsmul_eq_mul] at hsum
  exact hsum.trans ((Nat.mul_le_mul_right (U*U) len).trans_eq (by ring))

private theorem factorFields_mono {f : Factor} {U V : ℕ} (h : FactorFields f U) (hu : U ≤ V) : FactorFields f V := by
  cases f with
  | truth ws rs | sign ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,_⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,trivial⟩
  | gadget ws rs =>
    obtain ⟨⟨⟨hw,hr⟩,ha⟩,hi⟩ := h
    exact ⟨⟨⟨hw.trans hu,hr.trans hu⟩,fun w hm => (ha w hm).trans hu⟩,fun r hm => (hi r hm).trans hu⟩
  | unary w q =>
    obtain ⟨⟨_,hw,hb,hc,hl⟩,_⟩ := h
    exact ⟨⟨trivial,hw.trans hu,hb.trans hu,hc.trans hu,hl.trans hu⟩,trivial⟩

namespace Local

/-- Numeric bounds for the three precomputed arguments of a sweep. -/
def ParamsBound (x : Params) (V : ℕ) : Prop := x.1 ≤ V ∧ x.2.1 ≤ V ∧ x.2.2 ≤ V

/-- Scalar and table fields of each actual local row. The raw fields and computed
sweep parameters share a polynomial upper bound `V`, but can have different maxima. -/
theorem visit_fields (D : Directory) (params : Params) {p U V : ℕ} (h : RawFields D p U)
    (hu : U ≤ V) (hp : ParamsBound params V) (i : Fin D.blocks.length)
    (k : Fin D.blocks[i].factors.length) :
    let b := visit (params,D) i D.blocks[i]
    let x : Input := ((prepare b).1,k.val,D.blocks[i].factors[k])
    ScalarFields x ((V+1)^3) ∧ FactorFields x.2.2 ((V+1)^3) := by
  have hb : D.blocks[i] ∈ D.blocks := List.getElem_mem ..
  have hw := resolved_fields D h D.blocks[i] hb
  have hn := resolved_factor_count D h D.blocks[i] hb
  have hstart := (resolved_prefix_le D h i).trans (Nat.pow_le_pow_left (hu.trans (Nat.le_succ _)) 3)
  have hV : V ≤ (V+1)^3 := (Nat.le_succ V).trans (Nat.le_self_pow (by decide) _)
  have hU := hu.trans hV
  obtain ⟨h₁,h₂,h₃⟩ := hp
  exact ⟨⟨h₁.trans hV,h₂.trans hV,h₃.trans hV,hstart,hw.1.trans hU,hw.2.2.1.trans hU,
      hn.trans hU,k.isLt.le.trans (hn.trans hU)⟩,
    factorFields_mono (hw.2.2.2 _ (List.getElem_mem ..)) hU⟩

/-- Three scalar parameters add one binary-width term to the combined box span. -/
theorem sweepSpan_static_le (D : Directory) (p : ℕ) (params : Params) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) (hp : ParamsBound params (B*(n+2)^j)) :
    sweepSpan (params,D)+1 ≤ (300*(8*A+4)+8*A+8)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := hp
  let V := (B.size+j+1)*(n.size+1)
  have bound (x : ℕ) (hx : x ≤ B*(n+2)^j) : x.size+1 ≤ V := by
    have hb := CellMacro.Generator.size_of_polynomial_field hx
    dsimp [V]
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  have hP : (paramsCode params).length+1 ≤ 8*V := by
    have ha := bound _ h₁
    have hb := bound _ h₂
    have hc := bound _ h₃
    simp only [paramsCode,ExactQuantumFactoring.BitStackProgram.prodCode,
      ExactQuantumFactoring.BitStackProgram.pairBits_length,Nat.size_eq_bits_len]
    omega
  have hspan := blockSpan_static_le D p hs hstore h hu
  have hv : V ≤ V*(M+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  change (paramsCode params).length+blockSpan D+1 ≤ _
  calc _ ≤ 8*V+(300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by omega
       _ ≤ 8*(V*(M+1)^2)+(300*(8*A+4)+8*A)*(B.size+j+1)*(M+1)^2*(n.size+1) := by gcongr
       _ = _ := by dsimp [V]; ring

end Local
end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellLocalSweepMeter
section
/-! # Operational clock for traversing resolved private boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

/-- One actual box traversal, including index preparation, global prefix computation,
the chosen fragment printer, storage of compact output prefixes and concatenation.
A degree-fourteen per-fragment charge is sufficient, even when used as the bound
on the emitted fragment's own bit length. -/
theorem sweepPrinter_meter (mode : Pass) :
    ∃ K : ℕ, ∀ (x : SweepInput) (P : ℕ),
      (∀ i : Fin x.2.blocks.length, (fragment mode).meter (visit x i x.2.blocks[i]) ≤
        P*(sweepSpan x+1)^14) →
      (sweepPrinter mode).meter x ≤ K*(P+1)^2*(sweepSpan x+1)^31 := by
  let dir := Procedure.second paramsCode Typed.directory
  let rows := getBlocks.comp dir
  let step := (fragment mode).comp visitPacket
  let emit := fun (x : SweepInput) (i : ℕ) (b : BoxBlock) =>
    b.fragment (((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum) (body mode x.1)
  obtain ⟨G,hG⟩ := measured_sweepBlocks
  obtain ⟨V,hV⟩ := measured_visitPacket
  obtain ⟨Q,hQ⟩ := meter_sequenceMapIdx sweepCode blockCode (⟨0,0,0,[]⟩ : BoxBlock)
  let J := 6*(V*3^30+1)
  refine ⟨Q*(G+J+4^9+64+1),?_⟩
  intro x P hP
  let t := sweepSpan x+1
  let n := x.2.blocks.length
  let a := (prodCode sweepCode (listCode blockCode) (x,x.2.blocks)).length
  let z := (P+1)^2*t^30
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hm (i j : ℕ) (h : i ≤ j) : t^i ≤ t^j := Nat.pow_le_pow_right ht h
  have hz : t^30 ≤ z := by
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hpt : P*t^14 ≤ z := Nat.mul_le_mul (by nlinarith only [Nat.zero_le (P*P)]) (hm 14 30 (by decide))
  have hn : n+1 ≤ t := by
    have h := list_length_le_code blockCode x.2.blocks
    dsimp only [n,t,sweepSpan,blockSpan]
    omega
  have ha : a+1 ≤ 4*t := by
    change (prodCode (prodCode paramsCode Typed.directory) (listCode blockCode) (x,x.2.blocks)).length+1 ≤ _
    rw [prodCode,pairBits_length,prodCode,pairBits_length]
    dsimp only [t,sweepSpan,blockSpan]
    omega
  have hstep (i : Fin x.2.blocks.length) : step.cost (x,i.val,(x.2.blocks[i.val]'i.isLt)) ≤ J*z := by
    let arg := (x,i.val,(x.2.blocks[i.val]'i.isLt))
    have h₁ := Procedure.meter_comp (fragment mode) visitPacket arg
    have hv := (hV arg).trans (Nat.mul_le_mul_left V (Nat.pow_le_pow_left (visitSpan_le x i) 30))
    rw [Nat.mul_pow,←Nat.mul_assoc] at hv
    change visitPacket.meter arg ≤ V*3^30*t^30 at hv
    have hv' := hv.trans (Nat.mul_le_mul_left (V*3^30) hz)
    have hf := (hP i).trans hpt
    change (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) ≤ z at hf
    change step.meter arg ≤ 6*(visitPacket.meter arg+(fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt))) at h₁
    exact (Procedure.cost_le_meter step arg).trans (h₁.trans (by
      change _ ≤ 6*(V*3^30+1)*z
      rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add hv' hf)))
  have hword (i : Fin x.2.blocks.length) :
      (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤ P*t^14 := by
    have h := (fragment mode).words_le_meter (visit x i (x.2.blocks[i.val]'i.isLt))
    have hf := hP i
    change _+(CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length+1 ≤ _ at h
    exact (show (CellMacro.Generator.serialized 8 (emit x i (x.2.blocks[i.val]'i.isLt))).length ≤
      (fragment mode).meter (visit x i (x.2.blocks[i.val]'i.isLt)) by omega).trans hf
  have hseq := hQ (f:=emit) rows step x hword hstep
  let span := Procedure.tabSpan (prodCode sweepCode (listCode blockCode)) n (x,x.2.blocks) (P*t^14)
  have ht₁ : t ≤ t^15 := by simpa only [pow_one] using hm 1 15 (by decide)
  have hspan : span ≤ 8*(P+1)*t^15 := by
    change a+n+(n+1)*(P*t^14+1)+1 ≤ _
    calc
      _ ≤ 4*t+t+t*(P*t^14+1)+1 := by
        have hp := Nat.mul_le_mul_right (P*t^14+1) hn
        omega
      _ = 6*t+P*t^15+1 := by ring
      _ ≤ 7*t^15+P*t^15 := by omega
      _ ≤ 8*(P+1)*t^15 := by nlinarith only [Nat.zero_le (P*t^15),Nat.zero_le (t^15)]
  have hspan₂ := Nat.pow_le_pow_left hspan 2
  rw [show (8*(P+1)*t^15)^2 = 64*z by dsimp [z]; ring] at hspan₂
  have ha₉ := Nat.pow_le_pow_left ha 9
  rw [Nat.mul_pow] at ha₉
  have ha' := ha₉.trans (Nat.mul_le_mul_left (4^9) ((hm 9 30 (by decide)).trans hz))
  have hone : 1 ≤ z := (Nat.one_le_pow _ _ ht).trans hz
  have hrow := (hG x).trans (Nat.mul_le_mul_left G hz)
  change rows.meter x ≤ G*z at hrow
  have hwork : J*z+(a+1)^9+span^2+1 ≤ (J+4^9+64+1)*z := by
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have hscaled := Nat.mul_le_mul hn hwork
  have hbase := Nat.le_mul_of_pos_left z (show 0 < t from ht)
  have htotal : rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1) ≤
      (G+J+4^9+64+1)*(t*z) := by
    have hR := hrow.trans (Nat.mul_le_mul_left G hbase)
    rw [Nat.mul_left_comm t (J+4^9+64+1)] at hscaled
    rw [show G+J+4^9+64+1=G+(J+4^9+64+1) by omega,Nat.add_mul G]
    exact Nat.add_le_add hR hscaled
  unfold sweepPrinter
  rw [Procedure.meter_congrFun]
  apply hseq.trans
  change Q*(rows.meter x+(n+1)*(J*z+(a+1)^9+span^2+1)) ≤ Q*(G+J+4^9+64+1)*(P+1)^2*t^31
  rw [← show Q*((G+J+4^9+64+1)*(t*z)) = Q*(G+J+4^9+64+1)*(P+1)^2*t^31 by dsimp only [z]; ring]
  exact Nat.mul_le_mul_left Q htotal

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI
end
