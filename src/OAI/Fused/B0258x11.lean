-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0243x0
import OAI.Computability.BorderVNP.FiniteProcessorWeightEvents
import OAI.Fused.B0224x1
import OAI.Fused.B0221
import OAI.Fused.B0104
import OAI.Computability.BorderVNP.FiniteScalarBurst

-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTraceBurst
section
/-! # A one-tape private field multiplier for the bit-major report burst

Each subtotal bit row visits the finite scalar table in order. A set bit multiplies
the current accumulator by the corresponding base. Between bit rows every base
is squared. The complete scan is finite control, including the accumulator ID.
The input is the ordinary terminated, padded compact RAM burst.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace.Burst

open VPVNP.RAMTape VPVNP.BurstRAM CellMacro.StackTape TeamPrivateTape RoutingISA

/-- Finite control of a framed, one-input-stack scanner. -/
inductive State (k f : ℕ) where
  | tag (next : Fin (k+1)) (powers : Fin k → Fin f) (acc : Fin f)
  | bit (next : Fin k) (powers : Fin k → Fin f) (acc : Fin f)
  | done (acc : Fin f)
  | reject
  deriving Fintype

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The finite field IDs used by the scanner. -/
noncomputable abbrev idOf := Fintype.equivFin F

/-- Code scanning one framed subtotal bit at a time. Arithmetic takes place in the
finite transition table; no field operand is stored in an unbounded register. -/
noncomputable def code (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    StackCode (Fin 1) (State k (Fintype.card F))
  | .tag j powers acc =>
    if h : j.val < k then .pop 0 fun b => match b with
      | some true => .bit ⟨j.val,h⟩ powers acc
      | some false => .done acc
      | none => .reject
    else .goto (.tag 0 (fun i => idOf ((idOf.symm (powers i))^2)) acc)
  | .bit j powers acc => .pop 0 fun b => match b with
    | some set => .tag j.succ powers (if set then idOf (idOf.symm acc * idOf.symm (powers j)) else acc)
    | none => .reject
  | .done _ => .halt true
  | .reject => .halt false

/-- Field output attached to the one real successful terminal. -/
noncomputable def result : State k (Fintype.card F) → F
  | .done acc => idOf.symm acc
  | _ => 0

private abbrev store (xs : List Bool) : Stacks (Fin 1) := fun _ => xs

private theorem updateStore (xs ys : List Bool) : Function.update (store xs) 0 ys = store ys := by
  funext i
  exact Subsingleton.elim i 0 ▸ Function.update_self ..

private def framed (xs : List Bool) := xs.flatMap fun b => [true,b]

private theorem fieldFrame (xs tail : List Bool) :
    CompactFrame.frameBits xs ++ tail = framed xs ++ false :: tail := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simpa only [CompactFrame.frameBits,CellMacro.FieldDecoder.frame,List.cons_append,
      framed,List.flatMap_cons,List.cons_append,List.nil_append] using congrArg (true :: b :: ·) ih

private theorem readOne (j : Fin k) (v : Fin k → F) (acc : F) (b : Bool) (tail : List Bool) :
    StackRuns (code F k) 2 (.tag j.castSucc (fun i => idOf (v i)) (idOf acc)) (store (true :: b :: tail))
      (.tag j.succ (fun i => idOf (v i)) (idOf (acc * (if b then v j else 1)))) (store tail) := by
  refine .cons (.pop (by simp only [code,Fin.val_castSucc,dite_eq_left j.isLt]; rfl)) ?_
  simp only [store,List.head?_cons,List.tail_cons,updateStore]
  refine .cons (.pop rfl) ?_
  cases b <;> simp [List.head?_cons,List.tail_cons,Equiv.symm_apply_apply,updateStore,store]
  all_goals exact .nil ..

private theorem readPrefix (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (j : ℕ) (hj : j ≤ k)
    (tail : List Bool) :
    StackRuns (code F k) (2*j) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn fun i : Fin j => bits (i.castLE hj)) ++ tail))
      (.tag ⟨j,by omega⟩ (fun i => idOf (v i)) (idOf (acc * ∏ i : Fin j, if bits (i.castLE hj) then v (i.castLE hj) else 1)))
      (store tail) := by
  induction j generalizing tail with
  | zero => simp [framed]; exact .nil ..
  | succ j ih =>
    let p : Fin k := ⟨j,by omega⟩
    have h := ih (by omega : j ≤ k) (true :: bits p :: tail)
    have := h.trans (readOne p v _ (bits p) tail)
    have hsmall (i : Fin j) : i.castSucc.castLE hj = i.castLE (by omega : j ≤ k) := rfl
    have hlast : (Fin.last j).castLE hj = p := rfl
    have hs : p.succ = (⟨j+1,by omega⟩ : Fin (k+1)) := rfl
    simpa only [List.ofFn_succ_last,framed,hsmall,hlast,hs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_assoc,List.cons_append,List.nil_append,Fin.prod_univ_castSucc,Nat.mul_succ,mul_assoc]
      using this

private theorem readRow (v : Fin k → F) (acc : F) (bits : Fin k → Bool) (tail : List Bool) :
    StackRuns (code F k) (2*k+1) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (List.ofFn bits) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf (acc * ∏ i, if bits i then v i else 1))) (store tail) := by
  let p := acc * ∏ i, if bits i then v i else 1
  have r := readPrefix v acc bits k (le_refl k) tail
  have last : StackRuns (code F k) 1 (.tag (Fin.last k) (fun i => idOf (v i)) (idOf p)) (store tail)
      (.tag 0 (fun i => idOf ((v i)^2)) (idOf p)) (store tail) :=
    .cons (.goto (by simp [code])) (.nil ..)
  exact r.trans last

/-- Bit-major report payload: every bit column visits all scalar IDs before the next column. -/
def payload {width : ℕ} (c : Fin width → Fin k → Bool) : List Bool :=
  (List.ofFn fun a => List.ofFn (c a)).flatten

private theorem readRows (v : Fin k → F) (acc : F) {width : ℕ} (c : Fin width → Fin k → Bool)
    (tail : List Bool) :
    StackRuns (code F k) ((2*k+1)*width) (.tag 0 (fun i => idOf (v i)) (idOf acc))
      (store (framed (payload c) ++ tail))
      (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf (acc * ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i))))
      (store tail) := by
  induction width generalizing v acc with
  | zero => simp [payload,framed,FieldPowers.digits]; exact .nil ..
  | succ width ih =>
    let cv := fun i => if c 0 i then v i else 1
    have r := readRow v acc (c 0) (framed (payload (c ∘ Fin.succ)) ++ tail)
    have s := ih (fun i => (v i)^2) (acc * ∏ i, cv i) (c ∘ Fin.succ)
    have exp (i : Fin k) : (v i)^FieldPowers.digits (List.ofFn fun a => c a i) =
        cv i * ((v i)^2)^FieldPowers.digits (List.ofFn fun a : Fin width => c a.succ i) := by
      rw [List.ofFn_succ, FieldPowers.digits, pow_add, pow_mul]
      cases h : c 0 i <;> simp [cv,h]
    simp only [exp,Finset.prod_mul_distrib,← mul_assoc]
    simpa only [payload,List.ofFn_succ,List.flatten_cons,framed,List.flatMap_append,List.append_assoc,
      Function.comp_apply,pow_succ',pow_mul,Nat.mul_succ,Nat.add_comm] using r.trans s

/-- The finite table, input tape, symbol alphabet and initial scalar for the physical macro. -/
noncomputable def macroFor (v : Fin k → F) : TeamSite.Macro (Control (State k (Fintype.card F)) 1)
    (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth where
  alphabet := CellDispatch.PrivateCell.alphabet
  digit := some
  inputTape := 0
  table := table (Equiv.refl (Fin 1)) (code F k) (fun _ => false)
  start := .ready (.tag 0 (fun i => idOf (v i)) (idOf 1))

/-- On a canonically packed count burst, the actual private call returns precisely one
terminal outcome, on the empty private tape. Its value is the product of all reported
powers, including when that scalar is zero. -/
theorem native_burst_return (hk : 0 < k) {w width : ℕ} (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (extra : ℕ) (choices : List Bool) (z : F) :
    let M := macroFor v
    let burst := CompactFrame.pack w (payload c)
    let ticks := extra + ((2*k+1)*width + 2)
    FieldSelect.nativeReturn M.table M.alphabet.blank (terminalOutput result) (2*ticks) M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits burst)) choices = some z ↔
      choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  intro M burst ticks
  change FieldSelect.nativeReturn (table (Equiv.refl (Fin 1)) (code F k) _) none
    (terminalOutput result) _ (.ready _) (input none some _ _) _ = _ ↔ _
  rw [nativeReturn_iff]
  have hinput := CellMacro.StackTape.values_input (Equiv.refl (Fin 1)) (0 : Fin 1) (TeamPrivateCall.inputBits burst)
  change values (Equiv.refl (Fin 1)) (input none some M.inputTape (TeamPrivateCall.inputBits burst)) =
    Function.update (store []) 0 (TeamPrivateCall.inputBits burst) at hinput
  rw [hinput,updateStore,show burst = CompactFrame.pack w (payload c) from rfl,CompactFrame.inputBits_pack hw,fieldFrame]
  let prod := ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i)
  let pad := List.replicate (CompactFrame.padding w (payload c)) false
  have r := readRows v 1 c (false :: pad)
  have hterm : StackRuns (code F k) 1 (.tag 0 (fun i => idOf ((v i)^(2^width))) (idOf prod))
      (store (false :: pad)) (.done (idOf prod)) (store pad) := by
    refine .cons (.pop (by rw [code, dite_eq_left (show (0 : Fin (k+1)).val < k from hk)])) ?_
    simp only [store,List.head?_cons,List.tail_cons,updateStore]
    exact .nil ..
  rw [one_mul] at r
  have finished := r.trans hterm
  rw [show ticks = (extra+1) + ((2*k+1)*width+1) by dsimp [ticks]; omega,
    FieldSelect.leaves_segment finished]
  simp [FieldReplay.leaves,code,result,prod]

end FiniteDiagonal.CellTrace.Burst

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTrace
section
/-! # Native field factors of fully assigned sparse cells

A repeated site box has one physical subtotal report. On its unique passing
bit pattern, the fixed one-tape private scanner returns the actual product of
the selected fine-table entries. Its fetched event contributes that terminal
scalar to the physical program-counter-dependent path product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open Crossing VPVNP RAMTape BurstRAM FieldDirectory TeamPrivateTape FieldProcessor RoutingISA
open private prod_counted from OAI.Fused.B0194x2

private theorem return_mono {Q Γ : Type} {V : Type*} {m : ℕ} (P : TapeTable Q Γ m) (blank : Γ)
    (weight : FieldSelect.Return Q Γ V m) {small big : ℕ} {q : Q} {s : Fin m → SymbolTape Γ}
    {bs : List Bool} {z : V} (h : FieldSelect.nativeReturn P blank weight small q s bs = some z)
    (hle : small ≤ big) : FieldSelect.nativeReturn P blank weight big q s bs = some z := by
  induction small generalizing big q s bs with
  | zero => simp [FieldSelect.nativeReturn] at h
  | succ t ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : big ≠ 0)
    cases hp : P q (fun i => (s i).head) with
    | halt => simpa only [FieldSelect.nativeReturn,hp] using h
    | one => simp only [FieldSelect.nativeReturn,hp] at h ⊢; exact ih h (by omega)
    | two =>
      cases bs with
      | nil => simp [FieldSelect.nativeReturn,hp] at h
      | cons b bs =>
        simp only [FieldSelect.nativeReturn,hp] at h ⊢
        exact ih h (by omega)

variable {F : Type*} [Field F] [Fintype F] {k width w : ℕ}

/-- The actual scalar return from a packed RAM event, with any legal larger clock,
requires no private guesses and equals the field product of its count bits. -/
theorem returned_count_burst (hk : 0 < k) (hw : 0 < w) (v : Fin k → F)
    (c : Fin width → Fin k → Bool) (ev : TeamRAM.Event w) (fuel : ℕ)
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c)) (z : F) :
    FieldProcessor.returned (Burst.macroFor v) (terminalOutput Burst.result) fuel ev = some z ↔
      ev.choices = [] ∧ z = ∏ i, (v i)^FieldPowers.digits (List.ofFn fun a => c a i) := by
  rw [FieldProcessor.returned,old]
  constructor
  · intro h
    apply (Burst.native_burst_return hk hw v c fuel ev.choices z).mp
    exact return_mono _ _ _ h (by omega)
  · intro h
    apply return_mono _ _ _ ((Burst.native_burst_return hk hw v c 0 ev.choices z).mpr h)
    simpa using clock

private theorem bitDigits {n : ℕ} (a : Fin n → Bool) :
    FieldPowers.digits (List.ofFn a) = ((RAMSerialization.wordBits n).symm a).val := by
  let x := (RAMSerialization.wordBits n).symm a
  have eq : List.ofFn a = BurstRAM.wordBits x :=
    congrArg List.ofFn ((RAMSerialization.wordBits n).apply_symm_apply a).symm
  rw [eq]
  have digits (xs : List Bool) : FieldPowers.digits xs = TapeWord.value xs := by
    induction xs <;> simp [FieldPowers.digits,TapeWord.value, *]
  rw [digits,TapeWord.value_wordBits]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {copies : ℕ} (sites : List N.Site) (tbl : N.Tables F) (a : Fin copies → N.Assignment)
  (x : Fin copies → Ports bits)

omit [Fintype P] in
/-- The report's exact IDs and multiplicities give the local entry product in copy and site order. -/
theorem counted_burst_product (c : Fin (Fintype.card F) → Fin width → Bool)
    (valid : ∀ j, (Copies.ids N sites tbl a x).count j.val = ((RAMSerialization.wordBits width).symm (c j)).val) :
    (∏ j, ((Fintype.equivFin F).symm j)^FieldPowers.digits (List.ofFn (c j))) =
      (Copies.entries N sites tbl a x).prod := by
  simp only [bitDigits,← valid]
  have inRange (i : ℕ) (hi : i ∈ Copies.ids N sites tbl a x) : i < Fintype.card F := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hi
    exact Fin.isLt _
  rw [← prod_counted (Fintype.equivFin F).symm _ inRange]
  have he (z : F) : FieldPowers.entry (Fintype.equivFin F).symm (Fintype.equivFin F z).val = z := by
    simp [FieldPowers.entry]
  simp [Copies.ids,List.map_map,Function.comp_def,he]

/-- At every fixed set of internal cable words and external ports, precisely one
sparse count report passes. Its actual native burst execution contributes the
correct field product and consumes the empty private tape. -/
theorem unique_report_native (hw : 0 < w) (fit : copies*sites.length < 2^width) :
    ∃! c : Fin (Fintype.card F) → Fin width → Bool,
      CellSparse.countsValid (Copies.bank N a x (Copies.claimBits width c))
        (Copies.directory N sites tbl copies width).reportedCounts
        ((Copies.ids N sites tbl a x).map fun i => (false,some i)) ∧
      ∀ (ev : TeamRAM.Event w) fuel, 2*((2*Fintype.card F+1)*width+2) ≤ fuel →
        ev.old = CompactFrame.pack w (Burst.payload fun i j => c j i) →
        ∀ z : F, FieldProcessor.returned (Burst.macroFor (Fintype.equivFin F).symm)
          (terminalOutput Burst.result) fuel ev = some z ↔
          ev.choices = [] ∧ z = ∏ i : Fin copies, (sites.map (N.read tbl (a i) (x i))).prod := by
  obtain ⟨c,hc,unique⟩ := Copies.unique_claims N sites tbl width fit a x
  refine ⟨c,⟨hc,?_⟩,fun other ho => unique other ho.1⟩
  intro ev fuel clock old z
  rw [returned_count_burst Fintype.card_pos hw _ _ ev fuel clock old z]
  rw [counted_burst_product N sites tbl a x c ((Copies.counts_iff ..).mp hc), Copies.entries_prod]

/-- The fetched private invocation multiplies the remaining architectural path by the
selected scalar product. All register choices and reads in the continuation are retained. -/
theorem pathProduct_count_call {pc reg arg routines : ℕ}
    (v : Fin k → F) (hk : 0 < k) (hw : 0 < w) (c : Fin width → Fin k → Bool)
    (M : TeamOpcode.Program pc reg arg routines) (pub : Fin arg → Word w)
    (lib : Fin routines → TeamSite.Macro (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1)
      (Option Bool) 1 CellDispatch.PrivateCell.symbolWidth)
    (ret : FieldProcessor.Returns (CellMacro.StackTape.Control (Burst.State k (Fintype.card F)) 1) (Option Bool) F 1 routines)
    (fuel : ℕ) (s next : TeamOpcode.State w pc reg) (ev : TeamRAM.Event w) (es : List (TeamRAM.Event w))
    (routine : Fin routines) (addr len target) (tag : (TeamOpcode.prepare M pub s).1 = .call routine addr len target)
    (installed : lib routine = Burst.macroFor v) (out : ret routine = terminalOutput Burst.result)
    (adv : (M.fetch pub (TeamSiteEvents.macros lib fuel) s).advance ev.choices ev.old = some (next,ev.sign))
    (clock : 2*((2*k+1)*width+2) ≤ fuel) (old : ev.old = CompactFrame.pack w (Burst.payload c))
    (tape : ev.choices = []) :
    pathProduct M pub lib ret fuel s (ev::es) =
      (∏ i, (v i)^FieldPowers.digits (List.ofFn fun j => c j i)) * pathProduct M pub lib ret fuel next es := by
  have got := (returned_count_burst hk hw v c ev fuel clock old _).mpr ⟨tape,rfl⟩
  simp only [pathProduct,foldEvents,adv,tag,eventWeight,installed,out,got,Option.getD_some]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteScalarCell
section
/-! # Reconstructing a checked cell weight at a fetched private opcode

The actual scalar-returning private call receives the same binary reports that
the sparse cell directory checked. For each physical assignment this recovers
the product of its field entries. Summing the joint reports gives each repeated
box its true contraction factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldScalar

open Crossing CellSparse FieldDirectory.Copies
open scoped BigOperators Classical
open private bank_claim from OAI.Fused.B0243x0

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F] {copies w d : ℕ}

/-- The exact field multiplier of the validated count bits of a repeated cell. -/
theorem checked_product (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Index F → Fin d → Bool) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (List.ofFn (c i))) =
      scan N sites table d a x c := by
  intro B z
  rw [scan,FieldPowers.evaluate]
  apply congrArg ((B.weight z : F) * ·)
  let eqn : Index F ≃ Fin B.reportedCounts.length := finCongr (by simp [B,directory])
  rw [← eqn.prod_comp (fun i => scalar N sites table copies d i ^ FieldPowers.digits (B.reportedCounts[i].map z))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv : scalar N sites table copies d (eqn i) = (Fintype.equivFin F).symm i := by
    unfold scalar
    exact congrArg (Fintype.equivFin F).symm (Fin.ext rfl)
  rw [hv]
  have he : (B.reportedCounts[eqn i]).map z = List.ofFn (c i) := by
    change ((List.ofFn fun v : Index F => List.ofFn (claimAddress N copies d v))[eqn i]).map z = _
    simp only [Fin.getElem_fin,List.getElem_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    change bank N a x (claimBits d c) (claimAddress N copies d i j) = c i j
    exact bank_claim ..
  rw [he]

/-- At any setting of the count bits, evaluating the concrete field return
on the actual RAM words gives the same multiplier as the cell's power scanner. -/
theorem event_cell (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Index F → Fin d → Bool) (hw : 0<w) (e : TeamRAM.Event w) (fuel : ℕ)
    (words : e.old = burst F w (fun i => List.ofFn (c i))) (choices : e.choices = [])
    (fits : Fintype.card F*(2*d+1)+Fintype.card F < fuel) :
    let B := directory N sites table copies d
    let z := bank N a x (claimBits d c)
    (B.weight z : F) * (FieldProcessor.returned (routine F) (output F) fuel e).getD 0 =
      scan N sites table d a x c := by
  intro B z
  let counts := fun i : Index F => List.ofFn (c i)
  have hl := packet_length F counts d (by simp [counts]) (Fintype.card F) le_rfl
  rw [event_value F hw counts fuel e words (hl ▸ fits), choices]
  change (B.weight z : F) * (∏ i, (Fintype.equivFin F).symm i ^ FieldPowers.digits (counts i)) = _
  exact checked_product N sites table a x c

/-- The two actual callback factors, the signed directory acceptance and the
field-valued private return, recover all repeated local site entries once. -/
theorem sum_events (sites : List N.Site) (table : N.Tables F) (hw : 0<w)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (fuel : ℕ) :
    let d := Nat.clog 2 (copies*sites.length+1)
    ∀ e : (Index F → Fin d → Bool) → TeamRAM.Event w,
      (∀ c, (e c).old = burst F w (fun i => List.ofFn (c i)) ∧ (e c).choices = []) →
      Fintype.card F*(2*d+1)+Fintype.card F < fuel →
      (∑ c, ((directory N sites table copies d).weight (bank N a x (claimBits d c)) : F) *
        (FieldProcessor.returned (routine F) (output F) fuel (e c)).getD 0) =
      ∏ i, (sites.map (N.read table (a i) (x i))).prod := by
  intro d e he hf
  have each c := event_cell N sites table a x c hw (e c) fuel (he c).1 (he c).2 hf
  exact (Finset.sum_congr rfl fun c _ => each c).trans (sum_scan N sites table a x)

end FieldScalar

end BorderVNP
end Computability
end OAI
end
