-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0321x0
import OAI.Fused.B0263x1
import OAI.Fused.B0301x2
import OAI.Fused.B0312

-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorBudget
section
/-! # Valid sparse exterior bursts obey the original native square-root and tape budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open Filter TeamScales CellMacro CellMacro.Generator CellSparse
open private compact_digits small_width from OAI.Fused.B0321x0

/-- Word count and true transition cutoff for each physical compressed external burst. -/
def PrivateCallsAt (A T B j H R k n r : ℕ) : Prop :=
  ∀ M E w p U : ℕ, M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
    ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
    (∀ z ∈ f.spans, 0<z.bits.length) →
    D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
    D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
    Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
    (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
    (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
    (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25

private theorem spans_size (ss : List Span) (width pos : ℕ) (ordered : Ordered width pos ss) :
    pos+(ss.map (fun s => s.bits.length)).sum ≤ width := by
  induction ss generalizing pos with
  | nil => simpa [Ordered] using ordered
  | cons s ss ih =>
    have h := ih s.stop ordered.2
    have start := ordered.1
    simp only [List.map_cons,List.sum_cons,Span.stop] at h ⊢
    omega

private theorem span_count (ss : List Span) (positive : ∀ s ∈ ss, 0<s.bits.length) :
    ss.length ≤ (ss.map fun s => s.bits.length).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have a := positive s List.mem_cons_self
    have b := ih (fun x hx => positive _ (List.mem_cons_of_mem _ hx))
    simp; omega

/-- Per-cell compact payload, using the binary width of actual gaps and avoiding
an extra factor of the external RAM word width on the square-root probe bound. -/
theorem Field.bytes_le (e : Field) {E L : ℕ} (bound : e.width+e.tail.length ≤ E) (digits : e.width.size ≤ L)
    (ordered : Ordered e.width 0 e.spans) (positive : ∀ s ∈ e.spans, 0<s.bits.length) :
    e.bytes.length ≤ 8*(E+1)*(L+1) := by
  have length := encode_length e.tail e.spans ordered (Nat.lt_size_self e.width)
  have total := spans_size e.spans e.width 0 ordered
  have count := (span_count e.spans positive).trans (by simpa only [Nat.zero_add] using total)
  have product := Nat.mul_le_mul (show 2*e.width.size+4 ≤ 4*(L+1) by omega)
    (show e.spans.length+1 ≤ E+1 by omega)
  have paid : E ≤ (E+1)*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  change (encode e.width e.tail 0 e.spans).length ≤ _
  rw [show 4*(L+1)*(E+1)=4*((E+1)*(L+1)) by ring] at product
  rw [Nat.mul_assoc]
  omega

/-- With the genuine typed-directory compiler and RLE restorer installed,
the same uniform `n^(1/2)` word and `n^25` transition bounds follow from the
local expanded dimensions. This covers arbitrary gap positions and report bits. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p U : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      M ≤ width n (1/5) → E ≤ width n (1/4) → 0<w → w≤n →
      ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
      (∀ s ∈ f.spans, 0<s.bits.length) →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ width n (1/2) ∧ clock w D p f ≤ n^25 := by
  obtain ⟨K,g,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let e := max 1 (max j g)
  let W := B+2
  let P := (8*A+4)*(4*W+4)+9
  let C := K+42*P+140
  obtain ⟨ω,hω,physical⟩ := eventually_compiled_load_log A C e
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n budget hn
  intro r M E w p U hr batch hM hE hw hwn D f he order positive static compact rec report mass raw rawDigits fmt tabs widths
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := logWidth r n+1
  have x1 : 1≤X := by dsimp [X]; omega
  have l1 : 1≤L := by dsimp [L]; omega
  have y1 : 1≤Y := by dsimp [Y]; omega
  have pow1 : 1 ≤ L^e := Nat.one_le_pow _ _ l1
  have powL : L ≤ L^e := by simpa using Nat.pow_le_pow_right l1 (le_max_left 1 (max j g))
  have hJ := Nat.pow_le_pow_right l1 ((le_max_left j g).trans (le_max_right 1 _))
  have hG : L^g ≤ L^e := Nat.pow_le_pow_right l1 ((le_max_right j g).trans (le_max_right 1 _))
  have mn := hM.trans (small_width hn _ (by norm_num))
  have en := hE.trans (small_width hn _ (by norm_num))
  have cubic := compact_digits hr mn en
  have work := compile D p M E U (4*X^3) L l1 static mass raw rawDigits compact (by simpa only [pow_one,X,L] using cubic) fmt tabs widths
  have tr := work.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_right x1 (show 63≤96 by decide))) hG)
  have scalar (v : ℕ) (hv : v ∈ Packet.words D p) : v.size ≤ W*L^e := by
    have lim := Packet.words_bounded _ _ raw v hv
    rcases max_choice 3 U with h|h
    · rw [h] at lim
      have b : (3:ℕ).size ≤ W := by change 2≤B+2; omega
      exact (Nat.size_le_size lim).trans (b.trans (Nat.le_mul_of_pos_right _ pow1))
    · rw [h] at lim
      exact (Nat.size_le_size lim).trans ((Nat.le_succ _).trans (rawDigits.trans (Nat.mul_le_mul (Nat.le_add_right ..) hJ)))
  have pay := Packet.input_length_from_static D p f.bytes static mass scalar
  have digits : f.width.size ≤ logWidth r n := (Nat.size_le_size ((Nat.le_add_right ..).trans (he.trans en))).trans (size_le_logWidth n r hr)
  have ext := f.bytes_le he digits order positive
  change f.bytes.length ≤ 8*(E+1)*L at ext
  have large : E+1 ≤ Y := by dsimp [Y]; omega
  have pp : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have p1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 large) powL
  have pf : 4*(W*L^e)+4 ≤ (4*W+4)*L^e := by rw [Nat.add_mul (4*W) 4, Nat.mul_assoc 4 W]; omega
  have mp := Nat.mul_le_mul (Nat.mul_le_mul_left (8*A+4) pp) pf
  have yz : 1 ≤ Y*L^e := y1.trans (Nat.le_mul_of_pos_right _ pow1)
  have hpay : (Packet.input D p f.bytes).length ≤ P*(Y*L^e) := by
    change _ ≤ (8*A+4)*(M+1)^2*(4*(W*L^e)+4)+1+f.bytes.length at pay
    rw [show (8*A+4)*Y*((4*W+4)*L^e)=(8*A+4)*(4*W+4)*(Y*L^e) by ring] at mp
    have exBound := ext.trans p1
    rw [Nat.mul_assoc 8] at exBound
    dsimp only [P]; rw [Nat.add_mul]; omega
  have sc := Private.restore_cost_le f.width 0 f.tail f.spans order positive
  change f.restoreCost ≤ _ at sc
  have xp := Nat.pow_le_pow_right x1 (show 3≤96 by decide)
  have root : f.width+f.tail.length+1 ≤ X := by dsimp [X]; omega
  have re := sc.trans (Nat.mul_le_mul_left 100 ((Nat.pow_le_pow_left root 3).trans xp))
  have scale := Nat.le_mul_of_pos_right (X^96) pow1
  have yx := (Nat.pow_le_pow_left (show M+1≤X by dsimp [X]; omega) 2).trans (Nat.pow_le_pow_right x1 (by decide : 2≤96))
  have lin : X ≤ X^96 := by simpa using Nat.pow_le_pow_right x1 (by decide : 1≤96)
  have ex : E ≤ X := by dsimp [X]; omega
  have scale1 := x1.trans (lin.trans scale)
  have yg : Y ≤ 3*X^96 := by dsimp [Y]; omega
  have metaBound : (Packet.bits D p).length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input,RationalHitting.StackLanguage.codeWord_length]; omega
  have mt := metaBound.trans (hpay.trans (Nat.mul_le_mul_left P (Nat.mul_le_mul_right (L^e) yg)))
  have length := expand_length f.tail f.spans order
  have dense : f.values.length ≤ E := by change (expand _ _ _ _).length ≤ _; omega
  have paid : f.restoreCost+CellPrivate.translateClock D p+14*(Packet.bits D p).length+12*f.values.length+22 ≤ C*X^96*L^e := by
    have regroup (p x l : ℕ) : p*(3*x*l)=3*(p*(x*l)) := by ring
    rw [regroup] at mt
    rw [Nat.mul_assoc K] at tr
    have combine (k p x l : ℕ) : (k+42*p+140)*x*l=k*(x*l)+42*(p*(x*l))+140*(x*l) := by ring
    rw [show C=K+42*P+140 from rfl,combine]
    omega
  obtain ⟨q,h⟩ := budget r M E w p hr batch hM hE hw hwn D static compact rec report _ _
    (by simpa only [Nat.mul_assoc,L,Y] using hpay.trans (Nat.mul_le_mul_right _ (show P≤C by dsimp [C]; omega))) paid
  refine ⟨q,?_⟩
  dsimp only [clock]
  have eq := CompactPacket.packet_work D p (f.restoreCost+CellPrivate.translateClock D p) f.values
  dsimp only at eq
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCellCodec
section
/-! # Physical and logical cell arguments for the finite-field evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Cells

open VPVNP.BurstRAM RoutingISA TypedBatch CellDispatch CompactMachine CellMacro.Generator CellSparse

/-- The library has a fixed decoder for its argument representation. For
sparse inputs, the per-cell fields describe the real bytes and the logical
values in the proof of that fixed decoder's execution. -/
inductive Codec where
  /-- Input bytes are exactly the supplied logical values. -/
  | dense
  /-- The logical values are restored from true intervals and the raw report suffix. -/
  | sparse (fields : ℕ → SparseExterior.Field)

/-- The decoder is fixed for each physical input format. -/
noncomputable def Codec.driver : Codec → Fragment IO
  | .dense => cellDriver
  | .sparse _ => SparseExterior.driver

/-- Original directory with the exterior bytes actually present in the fetched argument. -/
def Codec.physical : Codec → (ℕ → CellInput) → ℕ → CellInput
  | .dense, cells => cells
  | .sparse fields, cells => fun i => {cells i with external := (fields i).bytes}

/-- The private clock and the identification of the logical assignment on a real owned row. -/
def Codec.Valid (codec : Codec) (w n : ℕ) (c : CellInput) (i : ℕ) : Prop :=
  c.directory.ProfileWidths ∧ match codec with
  | .dense => cellClock w c ≤ n^25
  | .sparse fields => SparseExterior.clock w c.directory c.privateWires (fields i) ≤ n^25 ∧ (fields i).values=c.external

/-- Executed bytecode, using the field restored by the chosen native decoder. -/
private noncomputable def Codec.ops : Codec → CellInput → ℕ → List CellMacro.Op
  | .dense, c, _ => c.stmt.expand []
  | .sparse fields, c, i => (withExternal (fields i).values (c.directory.program c.privateWires)).expand []

private theorem Codec.packed {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} (codec : Codec) (cells : ℕ → CellInput) (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n (codec.physical cells)) (alloc : Allocated w table count tasks)
    (room : ∀ i < count, (tasks i).cell.Room w) (ctrl : ControlLayout pub m tasks count)
    (valid : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    PackedRows (Frame.ofMemory pub m) (written m tasks count) codec.driver n
      (fun i => Packet.input (cells i).directory (cells i).privateWires ((codec.physical cells i).external))
      (fun i => codec.ops (cells i) i) := by
  cases codec with
  | dense => exact concretePackedRows hw placed alloc room ctrl valid
  | sparse fields =>
    exact SparseExterior.packedRows (fun i => (cells i).directory) (fun i => (cells i).privateWires) fields
      hw placed alloc room ctrl (fun i hi own => ⟨(valid i hi own).1,(valid i hi own).2.1⟩)

private theorem Codec.logical {w n : ℕ} (codec : Codec) (c : CellInput) (i : ℕ) (valid : codec.Valid w n c i) :
    CellMacro.value (codec.ops c i) ⟨true,false⟩ [] = c.weight := by
  cases codec with
  | dense => exact value_external_directory ..
  | sparse fields =>
    change CellMacro.value ((withExternal (fields i).values (c.directory.program c.privateWires)).expand []) _ [] = _
    rw [valid.2.2]
    exact value_external_directory ..

/-- True paths and clock of the finite team's physical packet preparation and
signed private calls, with values taken on the restored logical exterior. -/
theorem Codec.team_value (codec : Codec) {w table count n : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n (codec.physical cells))
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (privateData : ∀ i < (Frame.ofMemory pub m).count,
      (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      codec.Valid w n (cells i) i) :
    let mac := install codec.driver n routines
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∃ pre t, Runs pub mac entry s m pre t mt ∧
      traceCost pre ≤ loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub mt (choices codec.driver n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      (∀ es ∈ paths, TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mac f mt
  obtain ⟨pre,t,prep,cost,_⟩ := entry_run pub mac s m tasks frame width base len space layout source room
  obtain ⟨ff,owners⟩ := control.survives
  change Frame.ofMemory pub mt=f at ff
  change ∀ i < f.count, mt (f.address i)=m (f.address i) at owners
  have hw : 0<w := by cases w with
    | zero => simp at frame
    | succ => omega
  have packed := codec.packed cells hw placed layout (fun i hi => (room i hi).2) control privateData
  refine ⟨pre,t,prep,cost,?_,prepared_within codec.driver routines placed layout (fun i hi => (room i hi).2) control prep,?_⟩
  · intro bits es
    have endRoom : (Frame.ofMemory pub mt).base + 3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ directory
    rw [←ff]
    exact CompactBatch.mem_prepared_iff_of (by decide : entry.deterministic=true)
      (by decide : entry.withoutAccept=true) prep (mem_choices codec.driver n routines) (by omega) endRoom
  · rw [CompactBatch.sum_prepared_of (by decide : entry.unsigned=true) prep,CompactMachine.sum_directory pub _ n packed]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      rw [owners i (by simpa using hi)]
    rw [same]
    congr 1
    apply List.map_congr_left
    intro i hi
    have mem := List.mem_filter.mp hi
    exact codec.logical (cells i) i (privateData i (by simpa using mem.1) (of_decide_eq_true mem.2))

end FiniteEvaluator.Cells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorBatchRow
section
/-! # Physical operands and publication for one genuine owned RLE task row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The three frame operands and seven indirect controls read by the native entry. -/
structure Layout.Loaded (l : Layout) (m : ℕ → ℕ) : Prop where
  count : m (l.frame+90)=l.count
  tasks : m (l.frame+89)=l.tasks
  control : m (l.frame+92)=l.control
  six : m (l.control+17)=l.six
  pairs : m (l.control+31)=l.pairs
  triples : m (l.control+32)=l.triples
  compact : m (l.control+34)=l.compact
  stride : m (l.control+35)=l.stride
  counts : m (l.control+36)=l.counts

open private controlWord from OAI.Fused.B0321x0

set_option maxRecDepth 6000 in
/-- Load the installed public controls, including the actual returned owned count. -/
theorem setup_run (s : Bank w) (m : Memory w) (l : Layout) (fp : (pub 0).val=l.frame)
    (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ l.Ready 0 (readings t) := by
  obtain ⟨count,table,ctl,six,pairs,triples,compressed,stride,counts⟩ := loaded
  change readings pub 0=l.frame at fp
  have positive : w≠0 := by rintro rfl; simp at frame
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,controlWord,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,fp,ctl,positive]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Layout.Ready,regs,setup,controlWord,readFrame,Code.block,Code.evalNat,
    addressOp,fp,ctl,count,table,six,pairs,triples,compressed,stride,counts]

set_option maxRecDepth 6000 in
/-- Read the global cell ID, true pair-directory endpoints, dense supplied extent
and report tail from the two physical source tables. -/
theorem readOwned_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (input : o.Stored l i (readings m)) (room : o.Fits l i w) :
    ∃ es t, Runs pub mac readOwned s m es t m ∧ traceCost es ≤ readOwned.slots ∧ o.Ready l i (readings t) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,cursor,one⟩ := ready
  obtain ⟨number,width,base,size,start,spans⟩ := input
  obtain ⟨constants,header,task,pair,ends,tail,output,counter,advance⟩ := room
  unfold Owned.dest at output
  have endEq : l.triples+o.first*3+o.field.spans.length*3=l.triples+3*(o.first+o.field.spans.length) := by ring
  have safe : readOwned.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readOwned,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
      number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
      Nat.mul_comm o.field.spans.length 3]
    omega
  obtain ⟨es,t,run,hc,regs⟩ := readOwned.runReadOnly pub mac m s safe
  refine ⟨_,_,run,hc,?_⟩
  simp (config := {decide := true}) [Owned.Ready,Layout.Ready,Owned.dest,regs,readOwned,Code.block,Code.evalNat,addressOp,
    count,tasks,six,pairs,triples,compact,stride,counts,cursor,one,Nat.mul_comm i 6,Nat.mul_comm i 7,
    number,width,base,size,start,spans,Nat.mul_comm o.global 2,Nat.mul_comm o.first 3,
    Nat.mul_comm o.field.spans.length 3,Nat.mul_add]
  omega

set_option maxRecDepth 6000 in
/-- Both compact task fields and the true encoded count are published. -/
theorem publish_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (task : readings s 49=l.tasks+7*i+2)
    (dest : readings s 51=o.dest l) (counter : readings s 52=l.counts+o.global)
    (cursor : readings s 20=o.dest l+o.field.bytes.length) (room : o.Fits l i w) :
    BoundedRun pub mac publish s m publish.slots (fun z =>
      l.Ready (i+1) z.reg ∧ z.mem=Function.update (Function.update (Function.update (readings m)
        (l.tasks+7*i+2) (o.dest l)) (l.tasks+7*i+3) o.field.bytes.length) (l.counts+o.global) o.field.bytes.length) := by
  obtain ⟨count,tasks,six,pairs,triples,compact,stride,counts,index,one⟩ := ready
  have taskFit := room.task
  have inc := room.advance
  have safe : publish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [publish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      NatState.ofWords,addressOp,addressOpFits,task,cursor,dest,index,one]
    omega
  apply (publish.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  simp (config := {decide := true}) [Layout.Ready,publish,Code.block,Code.fixedEval,Code.evalNat,
    NatState.ofWords,addressOp,count,tasks,six,pairs,triples,compact,stride,counts,index,one,task,cursor,dest,counter]

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorBatchRun
section
/-! # Execution of the full owned sparse external input preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Physical state after precisely the first `i` compact task rows have been encoded. -/
def written (l : Layout) (owned : ℕ → Owned) (initial : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => initial
  | i+1 => (owned i).image l i (written l owned initial i)

/-- All operands read by one native iteration, including the addressed interval
data and the raw count-and-use suffix in the original dense physical bank. -/
def Owned.Source (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  a ∈ o.addresses l i ∨
    (l.triples+3*o.first ≤ a ∧ a < l.triples+3*(o.first+o.field.spans.length)) ∨
    (o.dense+o.field.width ≤ a ∧ a < o.dense+o.field.width+o.field.tail.length) ∨
    ∃ r ∈ o.field.spans, r.source ≤ a ∧ a < r.source+r.bits.length

/-- An address not mutated by this iteration's encoded bits or three publications. -/
def Owned.Outside (o : Owned) (l : Layout) (i a : ℕ) : Prop :=
  (a<o.dest l ∨ o.dest l+o.field.bytes.length ≤ a) ∧
  a≠l.tasks+7*i+2 ∧ a≠l.tasks+7*i+3 ∧ a≠l.counts+o.global

/-- Exact entry-level row, original physical live inputs and every word-fit test. -/
structure Owned.Initial (o : Owned) (l : Layout) (i : ℕ) (m : Memory w) : Prop where
  row : o.Stored l i (readings m)
  inputs : Native.Stored m (l.triples+3*o.first) (o.dense+o.field.width) o.field.spans o.field.tail
  fits : o.Fits l i w
  ordered : Ordered o.field.width 0 o.field.spans
  room : Native.Room w (l.triples+3*o.first) (o.dense+o.field.width) (o.dest l) o.field.bytes.length o.field.spans o.field.tail

/-- Any live address outside earlier result regions has its exact original value. -/
theorem written_preserve (l : Layout) (owned : ℕ → Owned) (m : ℕ → ℕ) {i j : ℕ} (ij : i ≤ j)
    (a : ℕ) (safe : ∀ k, i ≤ k → k < j → (owned k).Outside l k a) :
    written l owned m j a=written l owned m i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i=j+1
    · rw [last]
    · obtain ⟨outside,t₁,t₂,ct⟩ := safe j (by omega) (by omega)
      rw [written,Owned.image,Function.update_of_ne ct,Function.update_of_ne t₂,
        Function.update_of_ne t₁,putDigits_outside _ _ _ _ outside]
      exact ih (by omega) fun k hk hk' => safe k hk (by omega)

/-- Transport an original row's verified data through preceding disjoint cell writes. -/
theorem Owned.Initial.congr {l : Layout} {o : Owned} {i : ℕ} {m mt : Memory w} (h : o.Initial l i m)
    (same : ∀ a, o.Source l i a → readings mt a=readings m a) : o.Initial l i mt := by
  have scalar (a : ℕ) (ha : a ∈ o.addresses l i) := same a (.inl ha)
  have hdr := h.row
  have row : o.Stored l i (readings mt) := by
    constructor <;> apply Eq.trans (scalar _ (by simp [Owned.addresses]))
    all_goals first | exact hdr.number | exact hdr.width | exact hdr.base | exact hdr.size | exact hdr.start | exact hdr.length
  refine ⟨row,⟨?_,?_,?_⟩,h.fits,h.ordered,h.room⟩
  · intro j
    have old := h.inputs.rows j
    have atRow (k : ℕ) (hk : k<3) :
        readings mt (l.triples+3*o.first+3*j.val+k) = readings m (l.triples+3*o.first+3*j.val+k) := by
      apply same _ (.inr (.inl ?_))
      have := j.isLt
      omega
    exact ⟨(atRow 0 (by decide)).trans old.logical,(atRow 1 (by decide)).trans old.physical,(atRow 2 (by decide)).trans old.length⟩
  · intro r hr k hk
    exact (same (r.source+k) (.inr (.inr (.inr ⟨r,hr,by omega,by omega⟩)))).trans (h.inputs.sources r hr k hk)
  · intro k hk
    exact (same (o.dense+o.field.width+k) (.inr (.inr (.inl ⟨by omega,by omega⟩)))).trans (h.inputs.reports k hk)

/-- Total per-row allowance, including the counted-loop guard. -/
def Owned.charge (o : Owned) (w : ℕ) := 1+readOwned.slots+(4+Native.ticks w o.field.spans o.field.tail)+publish.slots

private theorem step_run (s : Bank w) (m : Memory w) (l : Layout) (o : Owned) (i : ℕ)
    (ready : l.Ready i (readings s)) (initial : o.Initial l i m) :
    ∃ es t mt, Runs pub mac step s m es t mt ∧ traceCost es+1 ≤ o.charge w ∧
      l.Ready (i+1) (readings t) ∧ readings mt=o.image l i (readings m) := by
  obtain ⟨a,u,read,ha,caller,ptr,past,logical,tail,num,dst,task,dest,counter⟩ :=
    readOwned_run (pub:=pub) (mac:=mac) s m l o i ready initial.row initial.fits
  have endEq : readings u 22=(l.triples+3*o.first)+3*o.field.spans.length := by rw [past]; ring
  obtain ⟨b,v,mv,write,hb,out⟩ := Native.write_run (pub:=pub) (mac:=mac) u m (l.triples+3*o.first)
    o.field.width (o.dense+o.field.width) o.field.spans o.field.tail (by have := initial.fits.constants; omega)
    ptr endEq logical tail num initial.ordered initial.inputs (dst ▸ initial.room)
  have held (j : Reg) (hj : 40 ≤ j.val) : readings v j=readings u j := congrArg Fin.val (write.keepsReg (Native.keeps_high j hj))
  have keep : l.Ready i (readings v) := by
    simp only [Layout.Ready,held 40 (by decide),held 41 (by decide),held 42 (by decide),held 43 (by decide),
      held 44 (by decide),held 45 (by decide),held 46 (by decide),held 47 (by decide),held 48 (by decide),held 53 (by decide)]
    exact caller
  obtain ⟨c,z,mz,pubRun,hc,done,mem⟩ := publish_run (pub:=pub) (mac:=mac) v mv l o i keep
    ((held 49 (by decide)).trans task) ((held 51 (by decide)).trans dest) ((held 52 (by decide)).trans counter)
    (out.cursor.trans (congrArg (·+o.field.bytes.length) dst)) initial.fits
  have effect : readings mv=putDigits (readings m) (o.dest l) o.field.bytes := out.memory.trans (congrArg (fun d => putDigits _ d _) dst)
  refine ⟨_,_,_,read.seq (write.seq pubRun),?_,done,?_⟩
  · rw [show traceCost (a++(b++c))=traceCost a+(traceCost b+traceCost c) from by simp [traceCost,VPVNP.RAMBuckets.cost_append]]
    dsimp only [Owned.charge]
    omega
  · change readings mz=_ at mem
    rw [mem,effect]; rfl

private theorem loop_run (l : Layout) (owned : ℕ → Owned) (m : Memory w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (i : ℕ) (hi : i ≤ l.count) (s : Bank w) (mi : Memory w)
    (ready : l.Ready i (readings s)) (current : readings mi=written l owned (readings m) i) :
    ∃ es t mt, Runs pub mac (.whileLt 48 40 step) s mi es t mt ∧
      traceCost es ≤ (∑ j ∈ Ico i l.count, (owned j).charge w)+1 ∧ readings mt=written l owned (readings m) l.count := by
  have cursor := ready.2.2.2.2.2.2.2.2.1
  by_cases last : i=l.count
  · have guard : ¬s 48 < s 40 := show ¬readings s 48<readings s 40 by rw [cursor,ready.1,last]; omega
    exact ⟨_,s,mi,.whileDone guard,by change 1≤_; omega,current.trans (congrArg (written l owned (readings m)) last)⟩
  · have lt : i<l.count := by omega
    have guard : s 48<s 40 := show readings s 48<readings s 40 by rwa [cursor,ready.1]
    have input := (initial i lt).congr (mt:=mi) fun a h => by
      rw [current]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le i) a (fun k _ hk => safe i lt k hk a h)
    obtain ⟨x,u,mu,run,hx,ready',img⟩ := step_run (pub:=pub) (mac:=mac) s mi l (owned i) i ready input
    have next : readings mu=written l owned (readings m) (i+1) := by rw [img,current,written]
    obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run l owned m initial safe (i+1) lt u mu ready' next
    refine ⟨_,_,_,.whileStep guard run tail,?_,hm⟩
    change 1+traceCost (x++y) ≤ _
    rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..,sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by l.count-i

/-- The actual frame-driven owned scan, including every write of the compressed
external arguments and their pointers, at a linear cost in the true per-row data. -/
theorem prepare_run (s : Bank w) (m : Memory w) (l : Layout) (owned : ℕ → Owned)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) :
    ∃ es t mt, Runs pub mac prepare s m es t mt ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1 ∧
      readings mt=written l owned (readings m) l.count ∧ (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) := by
  obtain ⟨x,u,head,hx,ready⟩ := setup_run (pub:=pub) (mac:=mac) s m l fp loaded frame header
  obtain ⟨y,t,mt,tail,hy,hm⟩ := loop_run (pub:=pub) (mac:=mac) l owned m initial safe 0 (Nat.zero_le _) u m ready rfl
  have all := head.seq tail
  refine ⟨_,_,_,all,?_,hm,all.unsigned_events (by decide)⟩
  rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hy
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorTyped
section
/-! # Binding the actual sparse preparation postimage to the typed task initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellPacketEncode

/-- The original descriptor stream, scratch arena, burst and call row are used by
the same initializer. Its two external operands now refer to the actual encoded buffer. -/
def Owned.typed (o : Owned) (l : Layout) (original : TypedBatch.Task) : TypedBatch.Task :=
  { original with cell := { original.cell with externalBase := o.dest l, external := o.field.bytes } }

/-- Every source of the true typed initializer except the separately produced
RLE external array. Includes the actual opaque original-site data. -/
def TypedSources (t : TypedBatch.Task) (a : ℕ) :=
  (t.cell.descriptorBase ≤ a ∧ a<t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a<c.endSource

/-- Numerically distinct result rows and compact intervals preserve every already
published field and every future initializer read. -/
structure Protected (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task) : Prop where
  scalar : ∀ i < l.count, ∀ j < l.count, ∀ k ∈ [0,1,4,5,6], (owned j).Outside l j (l.tasks+7*i+k)
  bytes : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, ∀ j < l.count, j ≠ i → (owned j).Outside l j ((owned i).dest l+k)
  self : ∀ i < l.count, ∀ k < (owned i).field.bytes.length, let a := (owned i).dest l+k
    a ≠ l.tasks+7*i+2 ∧ a ≠ l.tasks+7*i+3 ∧ a ≠ l.counts+(owned i).global
  counter : ∀ i < l.count, l.counts+(owned i).global ≠ l.tasks+7*i+2 ∧ l.counts+(owned i).global ≠ l.tasks+7*i+3
  row : ∀ i < l.count, ∀ j < l.count, j ≠ i → ∀ k ∈ [2,3], (owned j).Outside l j (l.tasks+7*i+k)
  original : ∀ i < l.count, ∀ a, TypedSources (original i) a → ∀ j < l.count, (owned j).Outside l j a

variable {w : ℕ}

/-- Every initializer reads exactly its patched row and the physically staged
compact external data. The original geometrical descriptors and their opaque
body sources stay valid through the complete owning-team scan. -/
theorem stored_after (l : Layout) (owned : ℕ → Owned) (original : ℕ → TypedBatch.Task)
    (m mt : Memory w) (post : readings mt=written l owned (readings m) l.count) (safe : Protected l owned original)
    (i : ℕ) (hi : i<l.count) (row : (original i).Stored m l.tasks i)
    (desc : WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks))
    (chunks : ∀ c ∈ (original i).cell.chunks, c.Stored (readings m)) :
    ((owned i).typed l (original i)).Stored mt l.tasks i ∧ ((owned i).typed l (original i)).cell.Stored mt := by
  let o := owned i
  let t := original i
  have keep (a : ℕ) (h : ∀ j < l.count, (owned j).Outside l j a) : readings mt a = readings m a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have scalar (k : ℕ) (hk : k ∈ [0,1,4,5,6]) : readings mt (l.tasks+7*i+k) = readings m (l.tasks+7*i+k) :=
    keep _ (fun j hj => safe.scalar i hi j hj k hk)
  have later (a : ℕ) (h : ∀ j, i<j → j<l.count → (owned j).Outside l j a) :
      readings mt a = o.image l i (written l owned (readings m) i) a := by
    rw [post]; exact written_preserve l owned (readings m) (i:=i+1) hi a (fun j hj hlt => h j hj hlt)
  have newRow (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj hlt => safe.row i hi j hlt hj.ne' k hk)
  have off := safe.counter i hi
  have ptr : readings mt (l.tasks+7*i+2) = o.dest l := by
    rw [newRow 2 (by decide),Owned.image,Function.update_of_ne off.1.symm,Function.update_of_ne (by omega),Function.update_self]
  have num : readings mt (l.tasks+7*i+3) = o.field.bytes.length := by
    rw [newRow 3 (by decide),Owned.image,Function.update_of_ne off.2.symm,Function.update_self]
  have source (a : ℕ) (h : TypedSources t a) := keep a (safe.original i hi a h)
  obtain ⟨a,b,_,_,d,e,f⟩ := row
  refine ⟨⟨(scalar 0 (by decide)).trans a,(scalar 1 (by decide)).trans b,ptr,num,
    (scalar 4 (by decide)).trans d,(scalar 5 (by decide)).trans e,(scalar 6 (by decide)).trans f⟩,
    ⟨?_,?_,?_⟩⟩
  · intro j
    change readings mt (t.cell.descriptorBase+j.val)=_
    have lt := j.isLt.trans_eq (descriptors_length t.cell.chunks)
    rw [source _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left lt _⟩)]
    exact desc j
  · intro c hc
    exact (chunks c hc).congr (fun a h₁ h₂ => source a (.inr ⟨c,hc,h₁,h₂⟩))
  · intro k hk
    have last := later (o.dest l+k) (fun j hj hlt => safe.bytes i hi k hk j hlt hj.ne')
    obtain ⟨d₁,d₂,d₃⟩ := safe.self i hi k hk
    change readings mt (o.dest l+k) = o.field.bytes[k].toNat
    rw [last,Owned.image,Function.update_of_ne d₃,Function.update_of_ne d₂,Function.update_of_ne d₁]
    exact putDigits_read _ _ _ ⟨k,hk⟩

/-- Replacing the two exterior operands supplies the same original private
directory and exactly the encoded suffix specified by the physical driver. -/
theorem Owned.typed_payload (o : Owned) (l : Layout) (t : TypedBatch.Task) (D : CellSparse.Directory) (p : ℕ)
    (packet : t.cell.packet=CellSparse.Packet.bits D p) :
    (o.typed l t).cell.payload = CellSparse.Packet.input D p o.field.bytes := by
  change envelope t.cell.packet o.field.bytes = _
  rw [packet]; rfl

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockTypedInput
section
/-! # Physical typed directory sources after sparse exterior encoding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode

/-- The live frame, seven-word sources and argument allocation at the typed
initializer. The stored cell input here uses the physical exterior encoding. -/
structure TypedDirectoryInput {w : ℕ} (pub : Arg → Word w) (m : Memory w) (table count n : ℕ)
    (tasks : ℕ → TypedBatch.Task) (cells : ℕ → CellInput) : Prop where
  /-- The last frame operand fits in a word. -/
  frame : (pub 0).val+90 < 2^w
  /-- The published width is this machine's word width. -/
  width : (m ((pub 0).val+30)).val=w
  /-- The native task table starts at the specified base. -/
  base : (m ((pub 0).val+89)).val=table
  /-- The native table contains exactly the specified owned rows. -/
  length : (m ((pub 0).val+90)).val=count
  /-- Each of the seven source words of each task is addressable. -/
  space : table+7*count ≤ 2^w
  /-- Every typed task has disjoint argument and publication regions. -/
  allocated : TypedBatch.Allocated w table count tasks
  /-- Both its header and its variable argument sections occur at the input addresses. -/
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  /-- The call and compact data addresses fit. -/
  room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  /-- Each selected row names its actual physical payload and fits the burst cap. -/
  placed : TypedBatch.PlacedRows pub m tasks count n cells
  /-- Owner words and directory frame survive typed publication. -/
  control : TypedBatch.ControlLayout pub m tasks count

/-- The actual sparse writer image supplies each rewritten typed row and its
encoded payload. The root frame and original owner words survive, so the
same compact row witnesses apply at the private call directory. -/
theorem typedDirectory_of_sparseImage {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task)
    (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w)
    (post : readings mt=SparseExterior.written l owned (readings m) l.count)
    (clearRows : SparseExterior.Protected l owned original) (width : readings m (l.frame+30)=w)
    (prior : ∀ i < l.count, (original i).Stored m l.tasks i ∧
      WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings m))
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < (Frame.ofMemory pub m).count, (owned i).Outside l i ((Frame.ofMemory pub m).address j)) :
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub m
    l.tasks+7*l.count ≤ 2^w → TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub m tasks l.count →
    (∀ i < f.count, readings m (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (privateWires i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) →
    TypedDirectoryInput pub mt l.tasks l.count n tasks (fun i => ⟨D i,privateWires i,(external i).bytes⟩) ∧
      Frame.ofMemory pub mt=f ∧ (∀ i < f.count, mt (f.address i)=m (f.address i)) := by
  intro tasks f space allocation room control ordinals cap
  have unchanged (a : ℕ) (clear : ∀ i < l.count, (owned i).Outside l i a) : mt a=m a := by
    apply Fin.ext
    change readings mt a = readings m a
    rw [post]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a (fun j _ hj => clear j hj)
  have fld (k : ℕ) (hk : k ∈ [0,14,15,30,89,90]) : mt ((pub 0).val+k)=m ((pub 0).val+k) :=
    unchanged _ (fun i hi => fp ▸ registers i hi k hk)
  have ff : Frame.ofMemory pub mt=f := by
    simp only [f,Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fld 0 (by decide),fld 14 (by decide),fld 15 (by decide)]
  have own (i : ℕ) (hi : i < f.count) : mt (f.address i)=m (f.address i) :=
    unchanged _ fun j hj => owners j hj i hi
  have live : ∀ i < l.count, (tasks i).Stored mt l.tasks i ∧ (tasks i).cell.Stored mt := by
    intro i hi
    obtain ⟨row,desc,chunks⟩ := prior i hi
    exact SparseExterior.stored_after l owned original m mt post clearRows i hi row desc chunks
  have ctl : TypedBatch.ControlLayout pub mt tasks l.count := ⟨control.frame,fun j hj i hi => by
    rw [ff] at hi ⊢; exact control.owners j hj i hi⟩
  have placed : TypedBatch.PlacedRows pub mt tasks l.count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩) := by
    refine ⟨?_,cap⟩
    intro i hi belongs
    rw [ff] at hi belongs ⊢
    rw [own i hi] at belongs
    obtain ⟨j,hj,address,packet,field⟩ := ordinals i hi belongs
    refine ⟨j,hj,address,?_⟩
    rw [←field]
    exact (owned j).typed_payload l (original j) (D i) (privateWires i) packet
  refine ⟨⟨by rw [fp]; omega,?_,?_,?_,space,allocation,live,room,placed,ctl⟩,ff,own⟩
  · rw [fld 30 (by decide),fp]; exact width
  · rw [fld 89 (by decide),fp]; exact loaded.tasks
  · rw [fld 90 (by decide),fp]; exact loaded.count

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStride
section
/-! # Length-only scratch and burst reservations for genuine signed cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales VPVNP.BurstRAM CellMacro CellSparse
open private small_width from OAI.Fused.B0321x0
open private frame_length from OAI.Fused.B0224x1

/-- Each unpacked private argument has its own address window. The bound is
independent of its actual source directories and guessed report bits. -/
def scratchWindow (n : ℕ) := (n+1)^2

/-- A packed private call uses no more than the physical square-root probe
bound, hence fits this integral length-only window. -/
def burstWindow (n : ℕ) := n+1

/-- The true framed burst occupies enough physical bits to recover its payload. -/
theorem packed_payload_room {w : ℕ} (hw : 0<w) (payload : List Bool) :
    payload.length ≤ w*(CompactFrame.pack w payload).length := by
  have h := TeamPrivateCall.inputBits_length (CompactFrame.pack w payload)
  rw [CompactFrame.inputBits_pack hw,List.length_append,List.length_replicate,frame_length] at h
  rw [Nat.mul_comm]; omega

/-- The actual private burst's certified probe bound covers all three
reservations: raw compact exterior bytes, unpacked scratch and packed words. -/
theorem windows_of_packet {w n p : ℕ} (D : Directory) (f : SparseExterior.Field)
    (hn : 1≤n) (hw : 0<w) (width : w≤n)
    (packed : (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2)) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n := by
  have count := packed.trans (small_width hn (1/2) (by norm_num))
  have digits := (packed_payload_room hw (Packet.input D p f.bytes)).trans (Nat.mul_le_mul width count)
  have sq : n*n ≤ scratchWindow n := by unfold scratchWindow; nlinarith
  have src : f.bytes.length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input]
  exact ⟨src.trans (digits.trans sq),digits.trans sq,count.trans (Nat.le_succ _)⟩

/-- Apply the selected schedule's authentic private interpreter receipt to
a sorted sparse cell. No separate bound on its encoded payload is required. -/
theorem windows_from_private {A T B j H R k n r : ℕ} (receipt : SparseExterior.PrivateCallsAt A T B j H R k n r)
    (hn : 1≤n) (M E w p U : ℕ) (hM : M≤width n (1/5)) (hE : E≤width n (1/4)) (hw : 0<w) (hW : w≤n)
    (D : Directory) (f : SparseExterior.Field) (size : f.width+f.tail.length≤E)
    (order : SparseExterior.Ordered f.width 0 f.spans) (positive : ∀ z ∈ f.spans, 0<z.bits.length)
    (static : D.StaticBounds A M) (compact : D.CompactFields p (4*(M+E+1)^3))
    (records : D.records.length≤4*(M+E+1)^3) (reports : D.reportedCounts.length≤4*(M+E+1)^3)
    (mass : Packet.storedMass D≤A*(M+1)^2) (raw : Packet.RawFields D p U) (digits : U.size+1≤B*(logWidth r n+1)^j)
    (shapes : ∀ row ∈ D.records, (Packet.record row).length≤H)
    (tables : ∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T)
    (counts : ∀ bs ∈ D.reportedCounts, bs.length≤R*(logWidth r n+1)^k) :
    f.bytes.length ≤ scratchWindow n ∧ (Packet.input D p f.bytes).length ≤ scratchWindow n ∧
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ burstWindow n :=
  windows_of_packet D f hn hw hW (receipt M E w p U hM hE hw hW D f size order positive static compact
    records reports mass raw digits shapes tables counts).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
