-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0298x0
import OAI.Fused.B0265
import OAI.Computability.BorderVNP.DiagonalTallyCellReports
import OAI.Fused.B0282x1b
import OAI.Computability.BorderVNP.DiagonalTallyCellOperands

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandWriter
section
/-! # Writing native operand and reference arrays for each compact report block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

/-- Read the actual marked count for a unary bundle or the two fixed count dimensions,
and install the first of the two array loops. -/
def start (k : Kind) : Code := .seq (match k with
  | .count => .block [.copy 14 10,.binary .mul 13 10 11]
  | .unary => .block [.load 14 20,.binary .mul 14 14 21,.copy 13 14])
  (.block [.constant 40 0,.copy 41 13,.copy 42 31,.constant 43 1])

/-- Each row occupies five words in the operand array. -/
def next : Code := .block [.constant 40 0,.constant 46 5,.binary .mul 41 46 14,.copy 42 30,.constant 43 1]

/-- Advance the four cursors for the following cell or bundle. -/
def finish : Code := .block [.constant 46 5,.binary .mul 46 46 14,.binary .add 30 30 46,
  .binary .add 31 31 13,.binary .add 32 32 14,.binary .add 22 22 13]

/-- The two arrays are generated through scalar stores at the owner's current cursors. -/
def writer (k : Kind) : Code := .block [start k,array (refExpr k),next,array (fieldExpr k),finish]

/-- Physical state after the reference words followed by all five-word descriptors. -/
def Frame.image (f : Frame) (k : Kind) (m : ℕ → ℕ) : ℕ → ℕ :=
  written f.descriptors (f.field k) (written f.refs (f.refValue k) m (f.nrefs k)) (5*f.nrows k)

/-- Only a unary block consumes the dynamically decoded mark count. -/
def Frame.countAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop :=
  match k with | .count => True | .unary => m f.side=f.marked

/-- Native upper bound, including every expression and all loop guard ticks. -/
def Frame.cost (f : Frame) (k : Kind) : ℕ := (start k).slots+
  (f.nrefs k*((refExpr k).slots+save.slots+1)+1)+next.slots+
  (5*f.nrows k*((fieldExpr k).slots+save.slots+1)+1)+finish.slots

private theorem loaded_congr (f : Frame) (r t : Reg → ℕ) (h : f.Loaded r)
    (eq : ∀ j : Reg, j.val<40 → j≠13 → j≠14 → t j=r j) : f.Loaded t := by
  obtain ⟨a,b,c,d,e,g,i,l,n,p⟩ := h
  constructor <;> first | exact (eq _ (by decide) (by decide) (by decide)).trans a
                        | exact (eq _ (by decide) (by decide) (by decide)).trans b
                        | exact (eq _ (by decide) (by decide) (by decide)).trans c
                        | exact (eq _ (by decide) (by decide) (by decide)).trans d
                        | exact (eq _ (by decide) (by decide) (by decide)).trans e
                        | exact (eq _ (by decide) (by decide) (by decide)).trans g
                        | exact (eq _ (by decide) (by decide) (by decide)).trans i
                        | exact (eq _ (by decide) (by decide) (by decide)).trans l
                        | exact (eq _ (by decide) (by decide) (by decide)).trans n
                        | exact (eq _ (by decide) (by decide) (by decide)).trans p

private def ready (r : Reg → ℕ) (dst len : ℕ) : Prop := r 40=0 ∧ r 41=len ∧ r 42=dst ∧ r 43=1

private theorem start_ok (f : Frame) (k : Kind) (w : ℕ) (fit : f.Fits k w)
    (pub : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (h : f.Loaded r) (header : f.countAt k m) :
    (start k).safeReadOnly w pub m r ∧
      let t := (start k).evalNat pub m r
      ready t f.refs (f.nrefs k) ∧ t 13=f.nrefs k ∧ t 14=f.nrows k := by
  obtain ⟨_,g,width,_,side,b,_,_,refs,_⟩ := h
  have small := fit.small
  have hw : w≠0 := by rintro rfl; simp at small
  have re := fit.refsEnd
  cases k <;> simp_all [start,ready,Frame.nrefs,Frame.nrows,Frame.countAt,Code.block,Code.safeReadOnly,
    Code.evalNat,Function.update,addressOpFits,addressOp] <;> omega

/-- Both count and unary loops operate on the actual dynamic marked count and write
the exact numerical pointer tables subsequently consumed by materialization. -/
theorem writer_runs {w : ℕ} (f : Frame) (k : Kind) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h : f.Loaded (readings s)) (fit : f.Fits k w)
    (header : f.countAt k (readings m)) :
    ∃ es t mt, Runs pub mac (writer k) s m es t mt ∧ traceCost es ≤ f.cost k ∧
      readings mt=f.image k (readings m) ∧
      (t 22).val=f.external+f.nrefs k ∧ (t 30).val=f.descriptors+5*f.nrows k ∧
      (t 31).val=f.refs+f.nrefs k ∧ (t 32).val=f.prior+f.nrows k := by
  obtain ⟨safe,st⟩ := start_ok f k w fit (readings pub) (readings m) (readings s) h header
  obtain ⟨a,t₁,r₁,c₁,e₁⟩ := (start k).runReadOnly pub mac m s safe
  rw [← e₁] at st
  obtain ⟨⟨i₁,n₁,d₁,u₁⟩,x₁,y₁⟩ := st
  have l₁ := loaded_congr f _ _ h (fun j hj hn ho => congrArg Fin.val (r₁.keepsReg (by
    have keep : ∀ mode : Kind, ∀ q : Reg, q.val<40 → q≠13 → q≠14 → (start mode).keeps q=true := by intro mode; cases mode <;> decide
    exact keep k j hj hn ho)))
  obtain ⟨b,t₂,m₂,r₂,c₂,e₂,low₂⟩ := array_runs pub mac t₁ m (refExpr k) (f.refValue k)
    f.refs (f.nrefs k) (by cases k <;> decide) i₁ n₁ d₁ u₁ fit.refsEnd (fun i hi z lo idx unit =>
      refExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₁ fun j hj _ _ => lo j hj) idx unit)
  have l₂ := loaded_congr f _ _ l₁ (fun j hj _ _ => congrArg Fin.val (low₂ j hj))
  have x₂ := (congrArg Fin.val (low₂ 13 (by decide))).trans x₁
  have y₂ := (congrArg Fin.val (low₂ 14 (by decide))).trans y₁
  have hsmall := fit.small
  have hw : w≠0 := by rintro rfl; simp at hsmall
  have dr := fit.descEnd
  have safe₃ : next.safeReadOnly w (readings pub) (readings m₂) (readings t₂) := by
    simp [next,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,readings,hw,y₂]
    omega
  obtain ⟨c,t₃,r₃,c₃,e₃⟩ := next.runReadOnly pub mac m₂ t₂ safe₃
  have d₂ := l₂.descriptors
  have st₃ : ready (readings t₃) f.descriptors (5*f.nrows k) := by
    rw [e₃]
    simp [next,ready,Code.block,Code.evalNat,Function.update,addressOp,d₂,y₂,readings] at *
  have l₃ := loaded_congr f _ _ l₂ (fun j hj _ _ => congrArg Fin.val (r₃.keepsReg (by
    have keep : ∀ q : Reg, q.val<40 → next.keeps q=true := by decide
    exact keep j hj)))
  obtain ⟨i₃,n₃,d₃,u₃⟩ := st₃
  obtain ⟨e,t₄,m₄,r₄,c₄,e₄,low₄⟩ := array_runs pub mac t₃ m₂ (fieldExpr k) (f.field k)
    f.descriptors (5*f.nrows k) (by cases k <;> decide) i₃ n₃ d₃ u₃ fit.descEnd (fun i hi z lo idx unit =>
      fieldExpr_correct f k fit _ z i hi (loaded_congr f _ _ l₃ fun j hj _ _ => lo j hj) idx unit)
  have l₄ := loaded_congr f _ _ l₃ (fun j hj _ _ => congrArg Fin.val (low₄ j hj))
  have x₄ : (t₄ 13).val=f.nrefs k := (congrArg Fin.val ((low₄ 13 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans x₂
  have y₄ : (t₄ 14).val=f.nrows k := (congrArg Fin.val ((low₄ 14 (by decide)).trans
    (r₃.keepsReg (by decide)))).trans y₂
  obtain ⟨_,_,_,_,_,_,ext₄,desc₄,refs₄,prior₄⟩ := l₄
  change (t₄ 22).val=f.external at ext₄
  change (t₄ 30).val=f.descriptors at desc₄
  change (t₄ 31).val=f.refs at refs₄
  change (t₄ 32).val=f.prior at prior₄
  have safe₅ : finish.safeReadOnly w (readings pub) (readings m₄) (readings t₄) := by
    have ext := fit.externalEnd
    have ref := fit.refsEnd
    have count := fit.countEnd
    simp [finish,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,addressOpFits,addressOp,
      readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]
    omega
  obtain ⟨g,t,r₅,c₅,e₅⟩ := finish.runReadOnly pub mac m₄ t₄ safe₅
  refine ⟨_,t,m₄,r₁.seq (r₂.seq (r₃.seq (r₄.seq r₅))),?_,?_,?_⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+(traceCost e+traceCost g))) ≤ _
    unfold Frame.cost
    omega
  · rw [e₄,e₂,Frame.image]
  · change readings t 22=_ ∧ readings t 30=_ ∧ readings t 31=_ ∧ readings t 32=_
    rw [e₅]
    simp [finish,Code.block,Code.evalNat,Function.update,addressOp,readings,x₄,y₄,ext₄,desc₄,refs₄,prior₄]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyOperandRead
section
/-! # Reading physically relocated cell report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalTallyPacketEmit
open DiagonalTallyMaterialize DiagonalTallyGather
open private refsAt_of_index from OAI.Fused.B0298x0

/-- Every output field and physical bit reference of one completed writer block. -/
structure Frame.ArraysAt (f : Frame) (k : Kind) (m : ℕ → ℕ) : Prop where
  /-- The five consecutive fields for each native operand. -/
  descriptor : ∀ i < 5*f.nrows k, m (f.descriptors+i)=f.field k i
  /-- The absolute addresses read later by the gather operation. -/
  reference : ∀ i < f.nrefs k, m (f.refs+i)=f.refValue k i

/-- On disjoint reference and descriptor intervals the actual writer image supplies both. -/
theorem Frame.arraysAt_image (f : Frame) (k : Kind) (m : ℕ → ℕ)
    (apart : f.refs+f.nrefs k ≤ f.descriptors ∨ f.descriptors+5*f.nrows k ≤ f.refs) :
    f.ArraysAt k (f.image k m) := by
  constructor
  · exact fun _ hi => written_at _ _ _ hi
  · intro i hi
    unfold Frame.image
    have outside : ¬(f.descriptors ≤ f.refs+i ∧ f.refs+i-f.descriptors<5*f.nrows k) := by omega
    rw [written,ite_eq_right outside,written_at _ _ _ hi]

/-- Count bits are gathered most-significant first from their real external addresses. -/
def Frame.countDigits (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : List (ℕ × Bool) :=
  (List.ofFn fun j => (f.external+g.val*f.width+j.val,bits j)).reverse

/-- Unlike private bit-bank indices, these count operands name absolute shared memory. -/
def Frame.countRow (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) : Operand :=
  ⟨f.parameters+g.val,f.zeroAddr,0,f.refs+g.val*f.width,f.countDigits g bits,f.zeroAddr,0⟩

/-- Address relocation preserves the reported value and its gadget coordinate. -/
theorem Frame.count_pair (f : Frame) (g : Fin f.gadgets) (bits : Fin f.width → Bool) :
    (f.countRow g bits).pair=(f.parameters+g.val,value (List.ofFn bits)) := by
  simp [countRow,countDigits,Operand.pair,List.map_ofFn,Function.comp_def,readDigits_reverse]

private theorem rows (f : Frame) (k : Kind) (m : ℕ → ℕ) (a : f.ArraysAt k m)
    {i j : ℕ} (hi : i<f.nrows k) (hj : j<5) :
    m (f.descriptors+5*i+j)=f.field k (5*i+j) := by
  rw [Nat.add_assoc,a.descriptor _ (by omega)]

/-- The actual allocated five-word count record dereferences the whole canonical count field,
including its little-endian bit order, with no dependence on private-bank offsets. -/
theorem Frame.count_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .count (readings m))
    (zero : (m f.zeroAddr).val=0) (g : Fin f.gadgets) (bits : Fin f.width → Bool)
    (data : ∀ j : Fin f.width, (m (f.external+g.val*f.width+j.val)).val=(bits j).toNat) :
    (f.countRow g bits).resident m (f.descriptors+5*g.val) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .count (readings m) a (i := g.val) g.isLt hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  have hlen : (f.countDigits g bits).length=f.width := by simp [countDigits]
  refine ⟨r0,r1,zero,r2,?_,r4,zero,?_⟩
  · simpa only [countRow,hlen] using r3
  · apply refsAt_of_index
    intro j hj
    change j<(f.countDigits g bits).length at hj
    rw [hlen] at hj
    let t : Fin f.width := ⟨f.width-1-j,by omega⟩
    have rd : (f.countDigits g bits)[j]'(by rwa [hlen])=(f.external+g.val*f.width+t.val,bits t) := by
      simp [countDigits,List.getElem_reverse,t]
    change (m (f.refs+g.val*f.width+j)).val=(f.countDigits g bits)[j].1 ∧
      (m (f.countDigits g bits)[j].1).val=(f.countDigits g bits)[j].2.toNat
    rw [rd]
    have he := Nat.mul_le_mul_right f.width g.isLt
    rw [Nat.succ_mul] at he
    have ref := a.reference (g.val*f.width+j) (by change _<f.gadgets*f.width; omega)
    simp only [readings,refValue,Nat.mul_add_mod_of_lt hj] at ref
    simp only [t]
    exact ⟨by simpa [Nat.add_assoc] using ref,data t⟩

/-- Each actual marked copy names the decoded one-copy parameter and place,
and exactly one bit in the owner's compact use bank. -/
theorem Frame.unary_resident {w : ℕ} (f : Frame) (m : Memory w) (a : f.ArraysAt .unary (readings m))
    (i : ℕ) (hi : i<f.marked*f.copies) (param place : ℕ) (b : Bool)
    (paramAt : (m (f.side+3*(i/f.copies)+1)).val=param)
    (placeAt : (m (f.side+3*(i/f.copies)+1+1)).val=place)
    (bitAt : (m (f.external+i)).val=b.toNat) :
    (unaryOperand (f.side+3*(i/f.copies)+1) (f.side+3*(i/f.copies)+1+1) (f.refs+i)
      (f.external+i) param place b).resident m (f.descriptors+5*i) := by
  have hrow (j : ℕ) (hj : j<5) := rows f .unary (readings m) a (i := i) hi hj
  have r0 := hrow 0 (by decide)
  have r1 := hrow 1 (by decide)
  have r2 := hrow 2 (by decide)
  have r3 := hrow 3 (by decide)
  have r4 := hrow 4 (by decide)
  simp [field,Nat.mul_add_div (by decide : 0<5),readings] at r0 r1 r2 r3 r4
  exact ⟨by rw [r0]; rfl,r1,paramAt,r2,r3,r4,placeAt,a.reference i hi,bitAt,trivial⟩

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCountChecked
section
/-! # Reindexing an accepted private count into the absolute external report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.TapeWord CellSparse DiagonalTallyCellReports

private theorem word_eq_value (bank : ℕ → Bool) (xs : List ℕ) :
    CellSparse.word bank xs=value (xs.map bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : bank a <;> simp [CellSparse.word,value,e,ih]

/-- The native count operand of a passing cell counts the corresponding observed
ID at its absolute external addresses. The cell check itself uses private-bank indices. -/
theorem Frame.count_pair_checked (f : Frame) (g : Fin f.gadgets) (base : ℕ) (bank : ℕ → Bool)
    (D : Directory) (fields : D.reportedCounts=countFields base f.gadgets f.width)
    (obs : List (Bool × Option ℕ)) (valid : countsValid bank D.reportedCounts obs) :
    (f.countRow g (fun j => bank (base+g.val*f.width+j.val))).pair =
      (f.parameters+g.val,(obs.filterMap Prod.snd).count g.val) := by
  rw [fields] at valid
  let a : Fin (countFields base f.gadgets f.width).length := ⟨g.val,by simp⟩
  have hg := valid.2 a
  simp [a,word_eq_value,countFields,List.map_ofFn,Function.comp_def] at hg
  rw [f.count_pair,hg]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCubeSuffix
section
/-! # Building cube tally operands from the chosen ID array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyPacketEmit (written written_before written_at written_step)

/-- Dimensions and physical addresses of the append operation. -/
structure Frame where
  /-- Number of existing private-cell operands. -/
  prior : ℕ
  /-- Number of actual owned cube vertices. -/
  count : ℕ
  /-- Beginning of the five-word operand table. -/
  descriptors : ℕ
  /-- Actual output of the selected cube ID reader. -/
  ids : ℕ
  /-- Source word holding zero. -/
  zeroAddr : ℕ
  /-- Number of parameter coordinates before the gadget bank. -/
  parameters : ℕ

/-- Actual frame seeds supplied by the cell pass and packet-vertex pass. -/
def Frame.resident (f : Frame) (d : ℕ) (m : ℕ → ℕ) : Prop :=
  m (d+35)=f.prior ∧ m (d+46)=f.count ∧ m (d+44)=f.descriptors ∧
    m (d+71)=f.ids ∧ m (d+81)=f.zeroAddr ∧ m (d+95)=f.parameters

/-- Start of the cube suffix following all previously checked cell summaries. -/
def Frame.start (f : Frame) : ℕ := f.descriptors+5*f.prior

/-- Runtime descriptor fields. The frame word at slot 82 already contains the address
of a true literal word and is therefore a one-element reference vector. -/
def Frame.field (f : Frame) (d i : ℕ) : ℕ :=
  let k := i%5
  if k=0 then f.parameters else if k=1 then f.ids+i/5 else if k=2 then d+82 else if k=3 then d+83 else f.zeroAddr

/-- Complete suffix writes and final update of the dynamic operand count. -/
def Frame.image (f : Frame) (d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (written f.start (f.field d) m (5*f.count)) (d+35) (f.prior+f.count)

/-- Read the old count and public addresses, prepare the suffix cursor and directory
addresses, and compute the final count. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 5,
  readFrame 5 62 63 35,readFrame 6 62 63 46,readFrame 7 62 63 44,readFrame 8 62 63 71,
  readFrame 9 62 63 81,readFrame 10 62 63 95,.publicWord 11 0,.constant 12 82,
  .binary .add 11 11 12,.binary .add 12 11 1,.binary .mul 13 4 5,.binary .add 13 7 13,
  .copy 14 6,.binary .add 15 5 6,.copy 16 0]

/-- Write the five words for a single vertex, including a dynamic ID pointer and
the directory word serving as a one-element vector of literal-bit addresses. -/
def step : Code := .block [.binary .mul 19 4 16,.binary .add 20 13 19,.binary .add 18 8 16,
  .store 20 10,.binary .add 20 20 1,.store 20 18,.binary .add 20 20 1,.store 20 11,
  .binary .add 20 20 1,.store 20 12,.binary .add 20 20 1,.store 20 9,.binary .add 16 16 1]

/-- Write every cube operand and install the total cell-plus-cube record count. -/
def appendCubeOperands : Code := .block [setup,.whileLt 16 14 step,writeFrame 15 62 63 35]

private structure State (f : Frame) (d i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  z0 : z.reg 0=0
  z1 : z.reg 1=1
  z2 : z.reg 2=2
  z3 : z.reg 3=3
  z4 : z.reg 4=5
  ids : z.reg 8=f.ids
  zeroAddr : z.reg 9=f.zeroAddr
  parameters : z.reg 10=f.parameters
  oneRef : z.reg 11=d+82
  oneEnd : z.reg 12=d+83
  start : z.reg 13=f.start
  count : z.reg 14=f.count
  total : z.reg 15=f.prior+f.count
  cursor : z.reg 16=i
  mem : z.mem=written f.start (f.field d) orig (5*i)

variable {w : ℕ}

private theorem step_runs (f : Frame) (d : ℕ) (orig : ℕ → ℕ) (i : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hi : i<f.count) (hroom : f.start+5*f.count<2^w) (hid : f.ids+f.count<2^w)
    (hs : State f d i orig (.ofWords s m)) :
    BoundedRun pub mac step s m step.slots (State f d (i+1) orig) := by
  let z := NatState.ofWords s m
  change State f d i orig z at hs
  have init := hs
  obtain ⟨z0,z1,z2,z3,z4,idb,zAddr,par,oRef,oEnd,start,count,total,cursor,mem⟩ := hs
  have safe : step.fixedSafe w (readings pub) z := by
    simp [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,addressOp,z1,z4,idb,start,cursor]
    omega
  apply (step.runFixed pub mac s m safe).mono le_rfl
  intro z' eq
  rw [eq]
  change State f d (i+1) orig (step.fixedEval (readings pub) z)
  constructor
  case cursor => simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,cursor,z1]
  case mem =>
    simp [step,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,z1,z4,idb,zAddr,par,
      oRef,oEnd,start,cursor,mem]
    rw [show 5*(i+1) = 5*i+1+1+1+1+1 by omega]
    conv_rhs => rw [← written_step,← written_step,← written_step,← written_step,← written_step]
    simp [Frame.field,Nat.mul_add_div (by decide : 0<5),Nat.add_assoc]
  all_goals
    rwa [Code.fixedEval_protected step _ z (show step.protects 16 = true by decide) _ (by decide)]

/-- Exact native assembly of the cube suffix. The preceding cell descriptors survive
when the frame and operand banks occupy disjoint intervals. -/
theorem appendCubeOperands_runs (f : Frame) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hr : f.resident (pub 0).val (readings m))
    (hdir : (pub 0).val+95<2^w) (hspace : f.start+5*f.count<2^w)
    (hids : f.ids+f.count<2^w) :
    ∃ es t mt, Runs pub mac appendCubeOperands s m es t mt ∧
      traceCost es ≤ setup.slots+f.count*(step.slots+1)+1+(writeFrame 15 62 63 35).slots ∧
      readings mt=f.image (pub 0).val (readings m) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  obtain ⟨prior,count,desc,ids,zeroAddr,param⟩ := hr
  simp only [readings] at prior count desc ids zeroAddr param
  change f.descriptors+5*f.prior+5*f.count<2^w at hspace
  have hw : w≠0 := by rintro rfl; simp at hdir
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      readings,Function.update,addressOpFits,addressOp,hw,prior,count,desc] at ⊢
    omega
  obtain ⟨a,t,ra,ha,ht⟩ := setup.runReadOnly pub mac m s safe
  have init : State f (pub 0).val 0 (readings m) (.ofWords t m) := by
    constructor
    case mem => funext j; simp [written,NatState.ofWords]
    all_goals
      change readings t _ = _
      rw [ht]
      simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,readings,Function.update,addressOp,
        prior,count,desc,ids,zeroAddr,param,Frame.start]
  obtain ⟨b,u,mu,rb,hb,hu⟩ := run_counted_loop pub mac 16 14 step f.count step.slots
    (fun i => State f (pub 0).val i (readings m)) (fun _ _ h => ⟨h.cursor,h.count⟩)
    (fun i hi su mu h => step_runs f _ _ i pub mac su mu hi hspace hids h) 0 (by omega) t m init
  let z := NatState.ofWords u mu
  have endSafe : (writeFrame 15 62 63 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings]; omega
  obtain ⟨c,y,my,rc,hc,hy⟩ := (writeFrame 15 62 63 35).runFixed pub mac u mu endSafe
  have run := ra.seq (rb.seq rc)
  refine ⟨_,_,_,run,?_,?_,DiagonalTallyRAM.ordinary_run (show DiagonalTallyRAM.ordinary appendCubeOperands = true by decide) run⟩
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost c) ≤ _
    simp only [Nat.sub_zero] at hb
    omega
  · have h := congrArg NatState.mem hy
    change readings my=((writeFrame 15 62 63 35).fixedEval (readings pub) z).mem at h
    rw [h]
    change State f (pub 0).val f.count (readings m) z at hu
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,Frame.image,
      hu.total,hu.mem,readings]

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyCubeSuffixRead
section
/-! # Reading the physically assembled cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCubeSuffix

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit DiagonalTallyMaterialize

/-- All source words and earlier cell descriptors outside the count update survive. -/
theorem Frame.image_before (f : Frame) (d : ℕ) (m : ℕ → ℕ) {a : ℕ}
    (ha : a<f.start) (hn : a≠d+35) : f.image d m a=m a := by
  rw [Frame.image,Function.update_of_ne hn,written_before _ _ _ ha]

/-- The actual five-word write for each vertex is readable in native memory. -/
theorem Frame.image_field (f : Frame) (d : ℕ) (m : ℕ → ℕ) (hdis : d+35<f.start)
    {i k : ℕ} (hi : i<f.count) (hk : k<5) :
    f.image d m (f.start+5*i+k) = f.field d (5*i+k) := by
  rw [Frame.image,Function.update_of_ne (by omega),Nat.add_assoc,written_at _ _ _ (by omega)]

/-- The compiled suffix reaches the genuine chosen ID and the designated true and
zero literal words at each owned vertex. -/
theorem Frame.packetOperand_resident {w : ℕ} (f : Frame) (d : ℕ) (m mt : Memory w)
    (out : readings mt=f.image d (readings m)) (i : ℕ) (hi : i<f.count)
    (hdir : d+95<f.start) (hids : f.ids+f.count≤f.start) (hz : f.zeroAddr<f.start)
    (trueAddr : ℕ) (ht : trueAddr<f.start)
    (hidframe : f.ids+i≠d+35) (hzframe : f.zeroAddr≠d+35) (htframe : trueAddr≠d+35)
    (hptr : (m (d+82)).val=trueAddr) (hzero : (m f.zeroAddr).val=0)
    (hone : (m trueAddr).val=1) :
    (packetOperand f.parameters (f.ids+i) f.zeroAddr (d+82) trueAddr (m (f.ids+i)).val).resident
      mt (f.start+5*i) := by
  have load (a : ℕ) (ha : a<f.start) (hn : a≠d+35) : (mt a).val=(m a).val := by
    change readings mt a=readings m a
    rw [out,f.image_before _ _ ha hn]
  have row (k : ℕ) (hk : k<5) :
      (mt (f.start+5*i+k)).val = f.field d (5*i+k) := by
    change readings mt (f.start+5*i+k) = _
    rw [out,f.image_field _ _ (by omega) hi hk]
  have hdr := row 0 (by decide)
  have a := row 1 (by decide)
  have b := row 2 (by decide)
  have c := row 3 (by decide)
  have e := row 4 (by decide)
  simp [Frame.field,Nat.mul_add_div (by decide : 0<5)] at hdr a b c e
  change (mt (f.start+5*i)).val=f.parameters ∧ (mt (f.start+5*i+1)).val=f.ids+i ∧
    (mt (f.ids+i)).val=(m (f.ids+i)).val ∧ (mt (f.start+5*i+2)).val=d+82 ∧
    (mt (f.start+5*i+3)).val=d+82+1 ∧ (mt (f.start+5*i+4)).val=f.zeroAddr ∧
    (mt f.zeroAddr).val=0 ∧ (mt (d+82)).val=trueAddr ∧ (mt trueAddr).val=1 ∧ True
  exact ⟨hdr,a,load (f.ids+i) (by omega) hidframe,b,c,e,(load _ hz hzframe).trans hzero,
    (load (d+82) (by omega) (by omega)).trans hptr,(load _ ht htframe).trans hone,trivial⟩

end DiagonalTallyCubeSuffix

end BorderVNP
end Computability
end OAI
end
