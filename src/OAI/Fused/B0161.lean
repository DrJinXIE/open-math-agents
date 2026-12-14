-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0138
import OAI.Fused.B0128x5
import OAI.Fused.B0137
import OAI.Computability.VPVNP.RAMTapeAddressLogStore
import OAI.Computability.VPVNP.PrimedInputRAMCopy
import OAI.Fused.B0006
import OAI.Fused.B0075x2
import Mathlib.Data.ZMod.Defs
import OAI.Fused.B0128x3
import OAI.Computability.VPVNP.SpectralSectorDistance
import OAI.Fused.B0128x0
import OAI.Fused.B0109
import OAI.Fused.B0024x0
import OAI.Fused.B0134
import OAI.Fused.B0077x1
import OAI.Fused.B0015x1

-- SOURCE OAI.Computability.VPVNP.RAMTapeAddressLogLoad
section
/-!
# Private log lookup on a fixed finite bit-stack machine

The scan compares each full address against the query, starting at the newest
write. The first hit supplies the output. Exhaustion supplies a width-matched
zero. Rewinding the consumed prefixes restores every occupied entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Split after the first matching entry, or after the entire log on a miss. -/
def scanSplit (a : Word w) : WriteLog w → WriteLog w × WriteLog w
  | [] => ([], [])
  | (k, v) :: tail =>
    if a = k then ([(k, v)], tail)
    else let cut := scanSplit a tail; ((k, v) :: cut.1, cut.2)

theorem scanSplit_append (a : Word w) (log : WriteLog w) :
    (scanSplit a log).1 ++ (scanSplit a log).2 = log := by
  induction log with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k, v⟩ := e
    by_cases h : a = k <;> simp [scanSplit, h, ih]

/-- Cost up to the rewind of the key stream. An unsuccessful final empty
test includes making the zero result and restoring the query. -/
def seekCost (a : Word w) : WriteLog w → ℕ
  | [] => 5 * w + 3
  | (k, _) :: tail => if a = k then 9 * w + 4 else 8 * w + 4 + seekCost a tail

private def start (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  {s with
    q := wordBits a, ks := keys log, vs := values log, marks := List.replicate log.length true,
    sq := [], so := []}

private def finish (a : Word w) (log : WriteLog w) (s : Bank) : Bank :=
  let cut := scanSplit a log
  {s with
    q := wordBits a, ks := keys cut.2, vs := values cut.2, marks := List.replicate cut.2.length true,
    sq := [], so := (wordBits (WriteLog.memory log a)).reverse,
    sk := (keys cut.1).reverse ++ s.sk, sv := (values cut.1).reverse ++ s.sv,
    sm := List.replicate cut.1.length true ++ s.sm}

private theorem bit_comparison (a k : Word w) :
    (wordBits a == wordBits k) = decide (a = k) := by
  by_cases h : a = k
  · simp [h]
  · have hn : wordBits a ≠ wordBits k := fun eq => h ((RAMSerialization.wordBits w).injective
      (List.ofFn_injective eq))
    simp [h, hn]

private theorem zero_bits : wordBits (0 : Word w) = List.replicate w false := by
  rw [wordBits, ← List.ofFn_const]
  exact congrArg List.ofFn (funext RAMSerialization.wordBits_zero)

private def advanced (s : Bank) (k v : Word w) : Bank :=
  {s with sk := (wordBits k).reverse ++ s.sk, sv := (wordBits v).reverse ++ s.sv, sm := true :: s.sm}

private def afterEntry (a k v : Word w) (tail : WriteLog w) (s : Bank) : Bank :=
  {start a tail (advanced s k v) with so := if a = k then (wordBits v).reverse else []}

/-- One occupancy pop and push, one width-driven comparison, and one value scan. -/
private theorem entryRun (a k v : Word w) (tail : WriteLog w) (s : Bank) :
    StackRuns loadCode (if a = k then 9 * w + 4 else 8 * w + 4)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks := by
  let st : Bank := {start a tail s with sm := true :: s.sm, vs := wordBits v ++ values tail}
  have key := keyRuns true (wordBits a) (wordBits k) (keys tail) st (by simp)
  simp only [length_wordBits, Bool.true_and, bit_comparison, st, start, List.append_nil] at key
  let mid : Bank := {st with q := [], ks := keys tail, sk := (wordBits k).reverse ++ s.sk}
  have val := valueRuns (decide (a = k)) (wordBits a).reverse (wordBits v) (values tail) mid (by simp)
  simp only [List.length_reverse, length_wordBits, List.reverse_reverse, mid, st, start, List.append_nil,
    decide_eq_true_eq] at val
  have pair := key.trans val
  have full : StackRuns loadCode ((4 * w + 1 + ((if a = k then 5 else 4) * w + 1)) + 1 + 1)
      .record (start a ((k,v) :: tail) s).stacks
      (if a = k then .rewind .keys else .record) (afterEntry a k v tail s).stacks :=
    .cons (stepPop _ (show loadCode .record = _ from rfl))
      (.cons (stepPush _ (show loadCode .saveMark = _ from rfl)) pair)
  convert full using 1
  split <;> omega

private theorem seekRun (a : Word w) (log : WriteLog w) (s : Bank) :
    StackRuns loadCode (seekCost a log) .record (start a log s).stacks
      (.rewind .keys) (finish a log s).stacks := by
  induction log generalizing s with
  | nil =>
    let st := start a [] s
    have z := zeroRuns (wordBits a) st
    simp only [st, start, length_wordBits, List.append_nil] at z
    let mid : Bank := {st with q := [], sq := (wordBits a).reverse, so := List.replicate w false}
    have restore := rewindRuns .query mid
    change StackRuns loadCode (2 * (wordBits a).reverse.length + 1) (.rewind .query) mid.stacks
      (.rewind .keys) ({mid with sq := [], q := (wordBits a).reverse.reverse ++ []} : Bank).stacks at restore
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse, length_wordBits] at restore
    have run : StackRuns loadCode ((3 * w + 1 + (2 * w + 1)) + 1) .record st.stacks
        (.rewind .keys) ({mid with sq := [], q := wordBits a} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .record = _ from rfl)) (z.trans restore)
    rw [show 3 * w + 1 + (2 * w + 1) + 1 = 5 * w + 3 by omega] at run
    simpa [st, mid, start, finish, scanSplit, keys, values, zero_bits, seekCost] using run
  | cons e tail ih =>
    obtain ⟨k,v⟩ := e
    have one := entryRun a k v tail s
    by_cases hit : a = k
    · simp only [hit, ↓reduceIte] at one
      simpa [hit, finish, scanSplit, seekCost, afterEntry, start, advanced, keys, values,
        WriteLog.memory_cons] using one
    · simp only [hit, ↓reduceIte, afterEntry] at one
      have run := one.trans (ih (advanced s k v))
      simp only [finish, scanSplit, hit, ↓reduceIte, WriteLog.memory_cons,
        Function.update_of_ne hit, keys, values, List.flatMap_cons, List.reverse_append,
        List.append_assoc, advanced, List.length_cons, List.replicate_succ', List.singleton_append,
        seekCost] at run ⊢
      exact run

/-- The load includes rewinding the visited keys, values, occupancy marks and output. -/
def loadCost (a : Word w) (log : WriteLog w) : ℕ :=
  let n := (scanSplit a log).1.length
  seekCost a log + (2 * (n * w + n * w + n + w) + 4)

private theorem length_keys (log : WriteLog w) : (keys log).length = log.length * w := by
  induction log with
  | nil => simp [keys]
  | cons e log ih => simp [keys, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

private theorem length_values (log : WriteLog w) : (values log).length = log.length * w := by
  induction log with
  | nil => simp [values]
  | cons e log ih => simp [values, List.length_flatMap, Nat.succ_mul] at ih ⊢; omega

/-- A lookup preserves the query and the full log, clears its work stacks,
and prepends the encoded result to the output port. -/
theorem load_run (a : Word w) (out : List Bool) (log : WriteLog w) :
    StackRuns loadCode (loadCost a log) .record (bank a out log).stacks
      .done (bank a (wordBits (WriteLog.memory log a) ++ out) log).stacks := by
  let s := bank a out log
  have seek := seekRun a log s
  have restore := restoreRuns (finish a log s)
  have hkeys := congrArg keys (scanSplit_append a log)
  have hvalues := congrArg values (scanSplit_append a log)
  have hlen := congrArg List.length (scanSplit_append a log)
  simp only [keys, List.flatMap_append] at hkeys
  simp only [values, List.flatMap_append] at hvalues
  simp only [List.length_append] at hlen
  have run := seek.trans restore
  simp only [s, bank, start, finish, loadCost, List.append_nil, List.length_reverse,
    List.length_replicate, length_wordBits, length_keys, length_values, List.reverse_reverse,
    List.reverse_replicate, ← List.replicate_add, hlen] at run ⊢
  simpa only [keys, values, hkeys, hvalues] using run

private theorem seekCost_le (a : Word w) (log : WriteLog w) :
    seekCost a log ≤ (9 * w + 4) * log.length + (5 * w + 3) := by
  induction log with
  | nil => simp [seekCost]
  | cons e log ih =>
    obtain ⟨k,v⟩ := e
    by_cases hit : a = k <;> simp [hit, seekCost, Nat.mul_succ] <;> omega

/-- The time bound is linear in the length of the encoded log. -/
theorem loadCost_le (a : Word w) (log : WriteLog w) :
    loadCost a log ≤ (13 * w + 6) * log.length + (7 * w + 7) := by
  have hs := seekCost_le a log
  have he := congrArg List.length (scanSplit_append a log)
  simp only [List.length_append] at he
  have hn : (scanSplit a log).1.length ≤ log.length := by omega
  have hw := Nat.mul_le_mul_right w hn
  dsimp [loadCost]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm w log.length] at hs ⊢
  omega

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISAKernels
section
/-!
# Private load and store kernels in the RAM instruction bank

The log's ten native ports are installed in the architectural bank. A normal
completion returns directly to the caller with the two operand ports staged.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Scan the private log for a staged address. -/
def logLoad : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.loadCode Port.logPort .record (fun q => decide (q = .done))

/-- Add the staged address and value to the head of the private log. -/
def logStore : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.storeCode Port.logPort .readKey (fun q => decide (q = .done))

theorem logLoad_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a : Word w) :
    logLoad.Runs (AddressLog.loadCost a log) (stagedBank pub s reg log (wordBits a) [])
      (stagedBank pub s reg log (wordBits a) (wordBits (WriteLog.memory log a))) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.State => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.load_run a [] log)
  simpa only [logLoad, install_logBank, List.append_nil] using run

theorem logStore_run (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w) (log : WriteLog w)
    (a v : Word w) :
    logStore.Runs (10 * w + 3) (stagedBank pub s reg log (wordBits a) (wordBits v))
      (stagedBank pub s reg ((a, v) :: log) (wordBits a) (wordBits v)) := by
  have run := FiniteRoutine.runs_ofStackCode logPort_injective
    (normal := fun q : AddressLog.StoreState => decide (q = .done)) rfl rfl
    (fun q h => by obtain rfl := of_decide_eq_true h; rfl) (bank pub s reg log)
    (AddressLog.store_run a v log)
  simpa only [logStore, install_logBank] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISALoad
section
/-!
# Lowering the private-load opcode to finite stack control

The first copy stages the complete address before the destination register is
overwritten. This also implements loads whose address and destination are the
same register. The write log is restored by its kernel and the two staging
ports are emptied before returning to the instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

/-- Stage the address before overwriting the destination, look it up in the private write log,
copy the result to the destination, and clear both staging stacks. -/
def loadPrivate (dst addr : Fin r) : FiniteRoutine (Port r k) :=
  (((loadOperand (.reg addr) (.logPort .query)).followedBy logLoad).followedBy
    (loadOperand (.logPort .out) (.reg dst))).followedBy
      ((clearPort (.logPort .query)).followedBy (clearPort (.logPort .out)))

theorem loadPrivate_run (dst addr : Fin r) (pub : Fin k → Word w) (s : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (reg addr) log)
      (bank pub s reg log) (bank pub s (Function.update reg dst (WriteLog.memory log (reg addr))) log) := by
  let a := reg addr
  let v := WriteLog.memory log a
  let reg' := Function.update reg dst v
  let stage := stagedBank pub s reg log
  let post := stagedBank pub s reg' log
  have address : (loadOperand (.reg addr) (.logPort .query)).Runs (7*w+3)
      (stage [] []) (stage (wordBits a) []) := by
    have h := loadOperand_runs (src := .reg addr) (dst := .logPort .query)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage [] []) rfl rfl
    change (loadOperand _ _).Runs (0 + 7*(wordBits a).length + 3) _
      (Function.update (stagedBank pub s reg log [] []) (.logPort .query) (wordBits a)) at h
    simpa only [Nat.zero_add, length_wordBits, stagedBank_update_query] using h
  have readValue : logLoad.Runs (AddressLog.loadCost a log) (stage (wordBits a) [])
      (stage (wordBits a) (wordBits v)) := logLoad_run pub s reg log a
  have writeReg : (loadOperand (.logPort .out) (.reg dst)).Runs (8*w+3)
      (stage (wordBits a) (wordBits v)) (post (wordBits a) (wordBits v)) := by
    have h := loadOperand_runs (src := .logPort .out) (dst := .reg dst)
      (by simp) (by simp [copySafe]) (by simp [copySafe]) (stage (wordBits a) (wordBits v)) rfl rfl
    change (loadOperand _ _).Runs ((wordBits (reg dst)).length + 7*(wordBits v).length + 3) _
      (Function.update (stagedBank pub s reg log (wordBits a) (wordBits v)) (.reg dst) (wordBits v)) at h
    rw [stagedBank_update_reg, length_wordBits, length_wordBits] at h
    exact (show w + 7*w + 3 = 8*w + 3 by omega) ▸ h
  have clearAddress : (clearPort (.logPort .query)).Runs (w+1)
      (post (wordBits a) (wordBits v)) (post [] (wordBits v)) := by
    have h := clearPort_runs (.logPort .query) (post (wordBits a) (wordBits v))
    change (clearPort _).Runs ((wordBits a).length + 1) _
      (Function.update (stagedBank pub s reg' log (wordBits a) (wordBits v)) (.logPort .query) []) at h
    simpa only [length_wordBits, stagedBank_update_query] using h
  have clearValue : (clearPort (.logPort .out)).Runs (w+1) (post [] (wordBits v)) (post [] []) := by
    have h := clearPort_runs (.logPort .out) (post [] (wordBits v))
    change (clearPort _).Runs ((wordBits v).length + 1) _
      (Function.update (stagedBank pub s reg' log [] (wordBits v)) (.logPort .out) []) at h
    simpa only [length_wordBits, stagedBank_update_out] using h
  have h := ((address.followedBy readValue).followedBy writeReg).followedBy (clearAddress.followedBy clearValue)
  rw [show (7*w+3+AddressLog.loadCost a log+(8*w+3))+(w+1+(w+1)) =
    17*w+8+AddressLog.loadCost a log by omega] at h
  simpa only [loadPrivate, stage, post, reg', a, v, stagedBank_empty] using h

/-- For an arbitrary private configuration the physical load realizes the
exact private continuation of the opcode. -/
theorem loadPrivate_config_run (dst addr : Fin r) (next : Fin p) (pub : Fin k → Word w)
    (c : LogConfig w p r) :
    ∃ c' : LogConfig w p r,
      (Instr.loadPrivate dst addr next).runLogged pub c = .localStep c' ∧
      (loadPrivate dst addr).Runs (17*w + 8 + AddressLog.loadCost (c.reg addr) c.writes)
        (configBank pub c) (configBank pub c') := by
  refine ⟨{c with pc := next, reg := Function.update c.reg dst (WriteLog.memory c.writes (c.reg addr))}, rfl, ?_⟩
  exact loadPrivate_run dst addr pub c.persistent c.reg c.writes

/-- Uniform bound in the width and number of writes. No step loops over the
numeric value of the address. -/
theorem loadPrivate_cost_le (a : Word w) (log : WriteLog w) :
    17*w + 8 + AddressLog.loadCost a log ≤ (13*w+6)*log.length + 24*w + 15 := by
  have h := AddressLog.loadCost_le a log
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISAStore
section
/-!
# A private store on the architectural stack bank

The instruction copies the address and the value from the architectural
registers, prepends their bits to the private log, and clears the two staging
ports. Since each operand copy restores its source, one register may supply
both operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Execute the private store with its two source registers fixed by the
instruction table. -/
def storePrivate (addr src : Fin r) : FiniteRoutine (Port r k) :=
  (loadOperand (.reg addr) (.logPort .query)).followedBy <|
    (loadOperand (.reg src) (.logPort .out)).followedBy <|
      logStore.followedBy <|
        (clearPort (.logPort .query)).followedBy (clearPort (.logPort .out))

/-- The newest write extends the private log and the instruction returns
with an empty workspace. The instruction count is independent of the old
log length and of the address stored in the register. -/
theorem storePrivate_run (addr src : Fin r) (pub : Fin k → Word w) (persistent : Word w)
    (reg : Fin r → Word w) (log : WriteLog w) :
    (storePrivate (k := k) addr src).Runs (26 * w + 11)
      (bank pub persistent reg log)
      (bank pub persistent reg ((reg addr, reg src) :: log)) := by
  let a := reg addr
  let v := reg src
  let after := (a, v) :: log
  let staged := stagedBank pub persistent reg
  have h₁ := loadOperand_runs (src := Port.reg addr) (dst := .logPort .query)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log [] []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits a).length + 3) (staged log [] [])
    (Function.update (staged log [] []) (.logPort .query) (wordBits a)) at h₁
  simp only [staged, stagedBank_update_query, Nat.zero_add, length_wordBits] at h₁
  have h₂ := loadOperand_runs (src := Port.reg src) (dst := .logPort .out)
    (by simp) (by simp [copySafe]) (by simp [copySafe]) (staged log (wordBits a) []) rfl rfl
  change (loadOperand _ _).Runs (0 + 7 * (wordBits v).length + 3) (staged log (wordBits a) [])
    (Function.update (staged log (wordBits a) []) (.logPort .out) (wordBits v)) at h₂
  simp only [staged, stagedBank_update_out, Nat.zero_add, length_wordBits] at h₂
  have h₃ := logStore_run pub persistent reg log a v
  have h₄ := clearPort_runs (Port.logPort .query) (staged after (wordBits a) (wordBits v))
  change (clearPort _).Runs ((wordBits a).length + 1) _
    (Function.update (staged after (wordBits a) (wordBits v)) (.logPort .query) []) at h₄
  simp only [staged, stagedBank_update_query, length_wordBits] at h₄
  have h₅ := clearPort_runs (Port.logPort .out) (staged after [] (wordBits v))
  change (clearPort _).Runs ((wordBits v).length + 1) _
    (Function.update (staged after [] (wordBits v)) (.logPort .out) []) at h₅
  simp only [staged, stagedBank_update_out, length_wordBits] at h₅
  have run := h₁.followedBy (h₂.followedBy (h₃.followedBy (h₄.followedBy h₅)))
  rw [show 7 * w + 3 + (7 * w + 3 + (10 * w + 3 + (w + 1 + (w + 1)))) = 26 * w + 11 by omega] at run
  simpa only [stagedBank_empty, storePrivate] using run

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAM
section
/-!
# Two-pass assembly of the inputs to the primed coefficient counter

The first pass branches at every internal bit's designated physical cell.
The second pass reads one fixed header or scratch address when needed,
then writes the resulting bit to a separate rectangular input array. The
proof identifies the result, at every parse leaf, with the full primed
coefficient-machine input. No validator is called on any shared bit string.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

/-- Number of input cells in one rectangular pass, with n bits per site in each of two groups
of 2^r sites. -/
abbrev positions (n r : ℕ) := (2 * 2^r) * n

/-- The two rectangular arrays are placed after the auxiliary headers.
The three supplied cut lengths have addresses 0, 1, 2. The histogram
may occupy reserved addresses beyond the bit arrays before `scratchBase`. -/
structure Layout (L : Lengths) (n r H w : ℕ) where
  /-- Universal-machine program whose literal prefix is embedded in every assembled processor
  input. -/
  program : UniversalMachine.Program
  fits : ProcessorInput.Fits program n r H w
  middleFits : L.middleCut ≤ 2^r
  /-- Beginning of the first-pass choice rectangle in external memory. -/
  scratchBase : ℕ
  headersFit : Header.count L ≤ scratchBase
  addressesFit : scratchBase + positions n r + positions n r ≤ 2^w

variable {L : Lengths} {n r H w : ℕ}

namespace Layout

variable (Q : Layout L n r H w)

/-- The loop counters range over row-major cells of the `2R` full tapes. -/
def coordinates :
    (Site r × RowField Q.program n r H w) ≃ Fin (positions n r) :=
  (finProdFinEquiv.prodCongr (rowIndex Q.program Q.fits)).trans finProdFinEquiv

/-- Whether this rectangular position is the designated location that chooses a shared internal
bit. -/
def owns (i : Fin (positions n r)) : Bool := cellOwner L (Q.coordinates.symm i)

/-- Exact equivalence between internal summation indices and branch cells
of the actual flattened first-pass loop. -/
def internalOwner : Internal L r H w ≃ {i : Fin (positions n r) // Q.owns i = true} :=
  (ownerEquiv _ _ Q.middleFits).trans (Q.coordinates.subtypeEquiv (by
    intro c; simp [owns]))

/-- Injective word address of a first-pass scratch cell, obtained by offsetting its rectangular
index from the scratch base. -/
def bitAddress : Fin (positions n r) ↪ Word w :=
  scratchAddress Q.scratchBase (by have := Q.addressesFit; omega)

/-- Injective word address in the second-pass output rectangle immediately following first-pass
scratch. -/
def outputAddress : Fin (positions n r) ↪ Word w :=
  scratchAddress (Q.scratchBase + positions n r) Q.addressesFit

/-- Word address of the specified header field below the scratch rectangle. -/
def readHeader (j : Header L) : Word w :=
  ⟨j.address.val, j.address.isLt.trans_le (Q.headersFit.trans (by have := Q.addressesFit; omega))⟩

/-- Inverse of the chosen-address map for the branch stream. -/
def assignment (bits : Internal L r H w → Bool) : Assignment Q.owns :=
  bits ∘ Q.internalOwner.symm

/-- All admissible branch streams, including those encoding inconsistent
primed messages, are enumerated exactly once. -/
def streamEquiv (bitWord : Bool → Word w) (initial : Memory w) :
    {bs : List Bool // (firstPass Q.owns Q.bitAddress bitWord bs initial).isSome = true} ≃
      (Internal L r H w → Bool) :=
  (admissibleEquiv Q.owns Q.bitAddress bitWord initial).trans
    (Q.internalOwner.symm.arrowCongr (Equiv.refl _))

private def reference (i : Fin (positions n r)) : Ref L r H w :=
  cellRef L (UniversalMachine.programPrefix Q.program).get (Q.coordinates.symm i)

/-- Resolve a literal, header reference or shared internal bit to the immediate word or RAM
address used by the copy pass. -/
def refSource (bitWord : Bool → Word w) : Ref L r H w → CopySource w
  | .literal b => .literal (bitWord b)
  | .header j => .fetch (Q.readHeader j)
  | .shared b => .fetch (Q.bitAddress (Q.internalOwner b).val)

/-- Source of the second-pass copy for this rectangular input position. -/
def source (bitWord : Bool → Word w) (i : Fin (positions n r)) : CopySource w :=
  Q.refSource bitWord (Q.reference i)

private theorem separated (bitWord : Bool → Word w) :
    CopySeparated Q.outputAddress (Q.source bitWord) := by
  intro i j a h
  unfold source at h
  cases hr : Q.reference i with
  | literal b => simp [hr, refSource] at h
  | header k =>
    simp [hr, refSource] at h
    subst a
    intro he
    have hh := congrArg Fin.val he
    change k.address.val = Q.scratchBase + positions n r + j.val at hh
    have := k.address.isLt
    have := Q.headersFit
    omega
  | shared b =>
    simp [hr, refSource] at h
    subst a
    intro he
    have hh := congrArg Fin.val he
    change Q.scratchBase + (Q.internalOwner b).val.val = Q.scratchBase + positions n r + j.val at hh
    have := (Q.internalOwner b).val.isLt
    omega

/-- Store the chosen bits and perform all deterministic copies. -/
def assemble (bitWord : Bool → Word w) (bs : List Bool) (initial : Memory w) : Option (Memory w) :=
  (firstPass Q.owns Q.bitAddress bitWord bs initial).map
    (secondPass Q.outputAddress (Q.source bitWord))

/-- Final RAM after storing the given internal bit assignment at its owners and copying every
processor-input cell. -/
def assembled (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (initial : Memory w) : Memory w :=
  secondPass Q.outputAddress (Q.source bitWord)
    (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)

theorem assemble_branches (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (initial : Memory w) :
    Q.assemble bitWord (branches (Q.assignment bits)) initial = some (Q.assembled bitWord bits initial) := by
  simp only [assemble, firstPass_branches, Option.map_some, assembled]

private theorem read_ref (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (hdr : Header L → Bool) (initial : Memory w)
    (hi : ∀ j, initial j.address.val = bitWord (hdr j)) (ref : Ref L r H w) :
    CopySource.get (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)
      (Q.refSource bitWord ref) = bitWord (ref.value hdr bits) := by
  cases ref with
  | literal b => rfl
  | header j =>
    change store _ _ _ initial j.address.val = bitWord (hdr j)
    rw [bitAddress, store_header _ _ _ _ initial (j.address.isLt.trans_le Q.headersFit), hi]
  | shared b =>
    have hb := (Q.internalOwner b).property
    change store _ _ _ initial (Q.bitAddress (Q.internalOwner b).val).val = bitWord (bits b)
    rw [store_at _ _ _ _ ((mem_owners _ _).mpr hb)]
    simp [bitAt, hb, assignment]

/-- After the two passes, the grammar parser can fetch the selected leaf bit
in a single word read. This holds for every internal assignment. -/
theorem assembled_input (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (hdr : Header L → Bool) (initial : Memory w)
    (hi : ∀ j, initial j.address.val = bitWord (hdr j)) (u : Site r) (j : Fin n) :
    Q.assembled bitWord bits initial (Q.outputAddress (finProdFinEquiv (finProdFinEquiv u,j))).val =
      bitWord (input Q.program Q.fits hdr bits u j) := by
  obtain ⟨f,rfl⟩ := (rowIndex Q.program Q.fits).surjective j
  change Q.assembled bitWord bits initial (Q.outputAddress (Q.coordinates (u,f))).val = _
  rw [assembled, secondPass_at _ _ _ (Q.separated bitWord), source, read_ref _ _ _ _ _ hi,
    reference, Equiv.symm_apply_apply, input_at]

/-- Number of calls plus probes of the two passes. The first pass makes at
most one write per cell. The second makes at most one read and one write. -/
theorem twoPass_cost (bitWord : Bool → Word w) (bits : Internal L r H w → Bool)
    (next₁ next₂ : Fin (positions n r) → Word w) (initial : Memory w) :
    let cells := List.finRange (positions n r)
    let f := bitAt (Q.assignment bits)
    let m := store Q.bitAddress (bitWord ∘ f) (owners Q.owns) initial
    RAMBuckets.cost Report.probes (reports Q.owns Q.bitAddress next₁ bitWord f cells) +
      RAMBuckets.cost Report.probes (copyReports Q.outputAddress (Q.source bitWord) next₂ cells m) ≤
      5 * positions n r := by
  dsimp only
  rw [reports_cost, List.length_finRange]
  have h1 := owners_length_le Q.owns
  have h2 := copyReports_cost_le Q.outputAddress (Q.source bitWord) next₂ (List.finRange _)
    (store Q.bitAddress (bitWord ∘ bitAt (Q.assignment bits)) (owners Q.owns) initial)
  rw [List.length_finRange] at h2
  change (List.filter Q.owns (List.finRange (positions n r))).length ≤ _ at h1
  omega

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMHeaders
section
/-!
# Prescribed headers for the auxiliary RAM

The pair's cut lengths occupy words 0, 1 and 2. After them come the two
fixed-width group index fields, the advice field, and two equal-capacity
exterior fields. Each bit occupies one word. The nominated histogram
follows these fields, and all unused header positions are zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {w : ℕ}

/-- Represent a Boolean header or shared bit by a zero or one RAM word. -/
def encodeBit (w : ℕ) (b : Bool) : Word w := if b then 1 else 0

@[simp] theorem encodeBit_eq_one (hw : 0 < w) (b : Bool) :
    encodeBit w b = 1 ↔ b = true := by
  cases b
  · have h : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
    simp [encodeBit, Fin.ext_iff, Nat.mod_eq_of_lt h]
  · simp [encodeBit]

/-- The left, middle or right cut length stored in the corresponding one of the first three
header words. -/
def cutLength (L : Lengths) (i : Fin 3) : ℕ :=
  if i = 0 then L.leftCut else if i = 1 then L.middleCut else L.rightCut

/-- Lay out the three cut lengths, group indices, advice, exterior bits and nominated histogram
in external memory, padding the unused cells with zero. -/
def headerMemory (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w)) (a : ℕ) : Word w :=
  if h : a < 3 then Fin.ofNat _ (cutLength L ⟨a,h⟩) else
  if h : a < 3 + L.index then encodeBit w (hdr (.group 0 ⟨a-3, by omega⟩)) else
  if h : a < 3 + 2*L.index then encodeBit w (hdr (.group 1 ⟨a-3-L.index, by omega⟩)) else
  if h : a < 3 + 2*L.index + L.advice then
    encodeBit w (hdr (.advice ⟨a-(3+2*L.index), by omega⟩)) else
  let base := 3 + 2*L.index + L.advice
  if h : a < base + L.leftCut then encodeBit w (hdr (.leftCut ⟨a-base, by omega⟩)) else
  if hcut : a < base + L.cutCapacity then 0 else
  if h : a < base + L.cutCapacity + L.rightCut then
    encodeBit w (hdr (.rightCut ⟨a-(base+L.cutCapacity), by omega⟩)) else
  if a < Header.count L then 0 else hist[a-Header.count L]?.getD 0

@[simp] theorem headerMemory_length (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w))
    (j : Fin 3) :
    headerMemory L hdr hist j.val = Fin.ofNat _ (cutLength L j) := by
  simp [headerMemory, j.isLt]

@[simp] theorem headerMemory_bits (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w))
    (j : Header L) : headerMemory L hdr hist j.address.val = encodeBit w (hdr j) := by
  cases j with
  | group g i =>
    have hg : g.val = 0 ∨ g.val = 1 := by have := g.isLt; omega
    rcases hg with hg | hg
    · obtain rfl : g = 0 := Fin.ext hg
      simp [Header.address, headerMemory, i.isLt]
    · obtain rfl : g = 1 := Fin.ext hg
      have hi := i.isLt
      simp only [Header.address, Fin.val_one, headerMemory]
      simp only [Nat.one_mul]
      split_ifs <;> first | rfl | omega | (congr 4; omega)
  | advice i =>
    have hi := i.isLt
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  | leftCut i =>
    have hi := i.isLt
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega
  | rightCut i =>
    have hi := i.isLt
    have hc := L.leftFit
    simp only [Header.address, headerMemory]
    simp only [Nat.add_sub_cancel_left]
    split_ifs <;> first | rfl | omega

/-- Read the supplied word for one histogram entry, or zero if it lies beyond the end. -/
theorem headerMemory_hist (L : Lengths) (hdr : Header L → Bool) (hist : List (Word w)) (j : ℕ) :
    headerMemory L hdr hist (Header.count L+j) = hist[j]?.getD 0 := by
  have := L.leftFit
  have := L.rightFit
  unfold headerMemory Header.count
  dsimp only
  split_ifs <;> first | omega | simp

variable {L : Lengths} {n r H : ℕ}

namespace Layout

/-- The stream obtained from the inverse path-counting equivalence consists
of exactly the bits consumed by the first pass, in physical order. -/
theorem streamEquiv_symm (Q : Layout L n r H w) (bitWord : Bool → Word w) (initial : Memory w)
    (bits : Internal L r H w → Bool) :
    ((Q.streamEquiv bitWord initial).symm bits).val = branches (Q.assignment bits) := rfl

/-- A parser can read each output bit directly from RAM following any admissible
first-pass branch sequence. The three cut lengths and the actual bit-valued
words in the initialization are fixed by the header format above. -/
theorem assemble_stream (Q : Layout L n r H w) (hdr : Header L → Bool) (hist : List (Word w))
    (bs : {bs : List Bool //
      (firstPass Q.owns Q.bitAddress (encodeBit w) bs (headerMemory L hdr hist)).isSome = true}) :
    let init := headerMemory L hdr hist
    let bits := Q.streamEquiv (encodeBit w) init bs
    ∃ final, Q.assemble (encodeBit w) bs.val init = some final ∧
      ∀ u : Site r, ∀ j : Fin n,
        final (Q.outputAddress (finProdFinEquiv (finProdFinEquiv u,j))).val =
          encodeBit w (input Q.program Q.fits hdr bits u j) := by
  let init := headerMemory L hdr hist
  let bits := Q.streamEquiv (encodeBit w) init bs
  have hb : branches (Q.assignment bits) = bs.val :=
    congrArg Subtype.val ((Q.streamEquiv (encodeBit w) init).symm_apply_apply bs)
  refine ⟨Q.assembled (encodeBit w) bits init, ?_, ?_⟩
  · rw [← hb]
    exact Q.assemble_branches ..
  · exact Q.assembled_input _ _ _ _ (fun j ↦ headerMemory_bits L hdr hist j)

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMDispatch
section
/-!
# Arithmetic dispatch for each position in the pair counter

The two passes of Section 11 enumerate the rectangular input positions in
row-major order. Division and remainder identify the group, site, and tape
offset. Comparisons with the public field boundaries decide whether the bit
is literal, comes from a header word, or must be read at a designated
scratch address. The same computation marks the first-pass branch sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM RAMLayout RAMSerialization

/-- Raw addresses precede conversion to the bounded address word. -/
inductive RawCopy where
  | literal (value : Bool)
  | fetch (address : ℕ)

/-- The group, site and tape bit designate a row-major scratch word. -/
def rectangleAddress (base n r g v j : ℕ) : ℕ :=
  base + (2 ^ r * g + v) * n + j

private abbrev Decision := RawCopy × Bool

private def zero : Decision := (.literal false, false)

/-- Decide which of the header and path bits to fetch. The middle cut
always resides in the outgoing cut slot of group zero. -/
def dispatchHeader (L : Lengths) (base n r P g v j : ℕ) : Decision :=
  let middle := RawCopy.fetch (rectangleAddress base n r 0 v (P + r + 3))
  match j with
  | 0 => if v < L.index then (.fetch (3 + g * L.index + v), false) else zero
  | 1 => if v < L.advice then (.fetch (3 + 2 * L.index + v), false) else zero
  | 2 =>
    if g = 0 then
      if v < L.leftCut then (.fetch (3 + 2 * L.index + L.advice + v), false) else zero
    else if v < L.middleCut then (middle, false) else zero
  | _ =>
    if g = 0 then
      if v < L.middleCut then (middle, true) else zero
    else if v < L.rightCut then (.fetch (3 + 2 * L.index + L.advice + L.cutCapacity + v), false)
    else zero

/-- Resolve the transcript part of the row. No parsing is applied to
the data at the designated location. -/
def dispatchPort (base n r H w P g v k : ℕ) : Decision × ℕ :=
  let sender := rawSource r H w v k
  match sender.1 with
  | none => (zero, sender.2 + 1)
  | some (u, t) =>
    ((.fetch (rectangleAddress base n r g u (P + r + 4 + t)), decide (u = v ∧ t = k)),
      sender.2 + 14)

/-- Dispatch within one row. The prefix is a private public-data array, and
the field lengths and widths are public registers. Charges cover boundary
arithmetic, comparisons, branching, and the calculation of the result. -/
def dispatchRow (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (g v j : ℕ) :
    Decision × ℕ :=
  if j < P then ((.literal (prefixAt j), false), 3)
  else if j < P + r then ((.literal (v.testBit (j - P)), false), 8)
  else if j < P + r + 4 then (dispatchHeader L base n r P g v (j - (P + r)), 26)
  else if j < P + r + 4 + width r H w then
    let result := dispatchPort base n r H w P g v (j - (P + r + 4))
    (result.1, result.2 + 12)
  else (zero, 12)

/-- Scalar program, with group, site and within-row bit extracted from the
enumeration counter. The four quotient/remainder operations and the shift
constructing `2^r` cost five word steps. -/
def dispatch (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (i : ℕ) :
    Decision × ℕ :=
  let row := i / n
  let result := dispatchRow L n r H w base P prefixAt (row / 2 ^ r) (row % 2 ^ r) (i % n)
  (result.1, result.2 + 5)

theorem dispatch_work (L : Lengths) (n r H w base P : ℕ) (prefixAt : ℕ → Bool) (i : ℕ) :
    (dispatch L n r H w base P prefixAt i).2 ≤ 6 * r + 63 := by
  simp only [dispatch, dispatchRow]
  split_ifs <;> try omega
  rename_i hj
  have h := rawSource_work r H w (i / n % 2 ^ r) (i % n - (P + r + 4))
  simp only [dispatchPort]
  split <;> omega

variable {L : Lengths} {n r H w : ℕ}

namespace Layout

variable (Q : Layout L n r H w)

private abbrev P := (UniversalMachine.programPrefix Q.program).length

/-- The prefix table is indexed in private storage and padded by zero. -/
def prefixAt (j : ℕ) : Bool := (UniversalMachine.programPrefix Q.program)[j]?.getD false

private def rawRef : Ref L r H w → RawCopy
  | .literal b => .literal b
  | .header j => .fetch j.address.val
  | .shared b => .fetch (Q.bitAddress (Q.internalOwner b).val).val

private theorem middle_raw (v : Fin L.middleCut) :
    Q.rawRef (.shared (.inl v)) =
      .fetch (rectangleAddress Q.scratchBase n r 0 v.val (Q.P + r + 3)) := by
  unfold rawRef
  apply congrArg RawCopy.fetch
  change Q.scratchBase + (Q.P + (r + 3) + n * (v.val + 2 ^ r * 0)) = _
  simp [rectangleAddress, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem port_raw (g : Fin 2) (p : SharedBit r H w) :
    Q.rawRef (.shared (.inr (g, p))) = .fetch (rectangleAddress Q.scratchBase n r g.val p.val.1.val
      (Q.P + r + 4 + (offset r H w p.val.2).val)) := by
  unfold rawRef
  apply congrArg RawCopy.fetch
  change Q.scratchBase + (Q.P + (r + (4 + (offset r H w p.val.2).val)) +
    n * (p.val.1.val + 2 ^ r * g.val)) = _
  simp [rectangleAddress, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem dispatchHeader_eq (g : Fin 2) (v : Fin (2 ^ r)) (j : Fin 4) :
    dispatchHeader L Q.scratchBase n r Q.P g.val v.val j.val =
      (Q.rawRef (headerRef L g v j), decide (j = 3 ∧ g = 0 ∧ v.val < L.middleCut)) := by
  fin_cases j <;> fin_cases g <;>
    simp [dispatchHeader, headerRef, zero] <;>
    split_ifs <;> (try simp only [middle_raw]) <;> simp_all [rawRef, Header.address, rectangleAddress]

private theorem dispatchPort_eq (g : Fin 2) (v : Fin (2 ^ r)) (p : Slot r H w) :
    (dispatchPort Q.scratchBase n r H w Q.P g.val v.val (offset r H w p).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get
        ((g,v), (.inr (.inr (.inr (.inl p))) : RowField Q.program n r H w))), decide (IsSend (v,p))) := by
  simp only [cellRef]
  split
  · rename_i hs
    have hd : ¬ IsSend (v, p) := by
      intro h
      have he := (sourcePort_eq_self_iff _).mpr ((designated_iff _).mpr h)
      rw [sourcePort_eq_source, hs] at he
      contradiction
    simp [dispatchPort, rawSource_offset, sourcePort_eq_source, hs, zero, rawRef, hd]
  · rename_i y hs
    simp only [dispatchPort, rawSource_offset, sourcePort_eq_source, hs, Option.map_some]
    rw [port_raw]
    have he : y.1.val = v.val ∧ (offset r H w y.2).val = (offset r H w p).val ↔ IsSend (v, p) := by
      rw [← designated_iff, ← sourcePort_eq_self_iff, sourcePort_eq_source, hs, Option.some.injEq]
      constructor
      · rintro ⟨ha,hb⟩
        exact Prod.ext (Fin.ext ha) ((offset r H w).injective (Fin.ext hb))
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [decide_eq_decide.mpr he]

private theorem testBit_wordBits (v : Word r) (a : Fin r) : v.val.testBit a.val = wordBits r v a := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (v.val / 2 ^ a.val % 2 = 1) = (finFunctionFinEquiv.symm v a == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

private theorem dispatchRow_eq (g : Fin 2) (v : Fin (2 ^ r)) (f : RowField Q.program n r H w) :
    (dispatchRow L n r H w Q.scratchBase Q.P Q.prefixAt g.val v.val (rowIndex Q.program Q.fits f).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f)),
        cellOwner L ((g,v), f)) := by
  rcases f with p | (a | (t | (port | pad)))
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ p.val).1 = (.literal _, false)
    have hp : p.val < Q.P := p.isLt
    simp [dispatchRow, hp, prefixAt]
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + a.val)).1 = (.literal (wordBits r v a), false)
    have ha := a.isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      testBit_wordBits]
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + t.val))).1 = _
    have ht := t.isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [show Q.P + (r + t.val) - (Q.P + r) = t.val by omega]
    exact Q.dispatchHeader_eq g v t
  · let k := (offset r H w port).val
    change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + (4 + k)))).1 = _
    have hk : k < width r H w := (offset r H w port).isLt
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    rw [show Q.P + (r + (4 + k)) - (Q.P + r + 4) = k by omega]
    exact Q.dispatchPort_eq g v port
  · change (dispatchRow _ _ _ _ _ _ _ _ _ _ (Q.P + (r + (4 + (width r H w + pad.val))))).1 = zero
    rw [dispatchRow, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

private theorem dispatch_coordinates (g : Fin 2) (v : Fin (2 ^ r)) (f : RowField Q.program n r H w) :
    (PrimedInputRAM.dispatch L n r H w Q.scratchBase Q.P Q.prefixAt (Q.coordinates ((g,v), f)).val).1 =
      (Q.rawRef (cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f)),
        cellOwner L ((g,v), f)) := by
  let j := (rowIndex Q.program Q.fits f).val
  have hj : j < n := (rowIndex Q.program Q.fits f).isLt
  let row := v.val + 2 ^ r * g.val
  have hq : (Q.coordinates ((g,v), f)).val = j + n * row := rfl
  have hrow : (j + n * row) / n = row := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hbit : (j + n * row) % n = j := by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hg : row / 2 ^ r = g.val := by
    rw [show row = v.val + 2 ^ r * g.val by rfl, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r),
      Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  have hv : row % 2 ^ r = v.val := by simp [row, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
  simp only [PrimedInputRAM.dispatch, hq, hrow, hbit, hg, hv]
  exact Q.dispatchRow_eq g v f

/-- Every header or scratch address returned by the natural-number
calculation fits the physical address word before the conversion. -/
theorem dispatch_fetch_lt (i : Fin (positions n r)) {a : ℕ}
    (ha : (PrimedInputRAM.dispatch L n r H w Q.scratchBase
      (UniversalMachine.programPrefix Q.program).length Q.prefixAt i.val).1.1 = .fetch a) : a < 2 ^ w := by
  obtain ⟨⟨⟨g,v⟩, f⟩, rfl⟩ := Q.coordinates.surjective i
  rw [Q.dispatch_coordinates g v f] at ha
  cases hr : cellRef L (UniversalMachine.programPrefix Q.program).get ((g,v), f) with
  | literal b => simp [hr, rawRef] at ha
  | header j =>
    simp [hr, rawRef] at ha
    exact ha ▸ (Q.readHeader j).isLt
  | shared b =>
    simp [hr, rawRef] at ha
    exact ha ▸ (Q.bitAddress (Q.internalOwner b).val).isLt

/-- Convert the arithmetic result into the actual source instruction of a
bounded-word burst RAM. At every valid position the fetch address fits. -/
def compileCopy (bitWord : Bool → Word w) : RawCopy → CopySource w
  | .literal b => .literal (bitWord b)
  | .fetch a => .fetch (Fin.ofNat (2 ^ w) a)

private theorem compile_rawRef (bitWord : Bool → Word w) (ref : Ref L r H w) :
    compileCopy bitWord (Q.rawRef ref) = Q.refSource bitWord ref := by
  cases ref with
  | literal b => rfl
  | header j =>
    apply congrArg CopySource.fetch
    exact Fin.ext (Nat.mod_eq_of_lt (Q.readHeader j).isLt)
  | shared b =>
    apply congrArg CopySource.fetch
    exact Fin.ext (Nat.mod_eq_of_lt (Q.bitAddress (Q.internalOwner b).val).isLt)

/-- Both instructions needed by the two loops at this flattened position. -/
def dispatch (bitWord : Bool → Word w) (i : Fin (positions n r)) : CopySource w × Bool :=
  let d := PrimedInputRAM.dispatch L n r H w Q.scratchBase Q.P Q.prefixAt i.val
  (compileCopy bitWord d.1.1, d.1.2)

/-- The scalar dispatcher recovers both the second-pass copy source and
the first-pass owner decision at every position. -/
theorem dispatch_eq (bitWord : Bool → Word w) (i : Fin (positions n r)) :
    Q.dispatch bitWord i = (Q.source bitWord i, Q.owns i) := by
  obtain ⟨⟨⟨g,v⟩, f⟩, rfl⟩ := Q.coordinates.surjective i
  change (compileCopy bitWord (PrimedInputRAM.dispatch _ _ _ _ _ _ _ _ _).1.1, _) =
    (Q.refSource bitWord (cellRef L (UniversalMachine.programPrefix Q.program).get
      (Q.coordinates.symm (Q.coordinates ((g,v),f)))),
      cellOwner L (Q.coordinates.symm (Q.coordinates ((g,v),f))))
  rw [Equiv.symm_apply_apply, Q.dispatch_coordinates g v f, Q.compile_rawRef]

end Layout
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMOpcodes
section
/-!
# Fixed word code for the two input passes

The persistent cursor ranges first over the chosen-bit rectangle, then over
the assembled-input rectangle. A common dispatch computes the bit's source
and its owner flag. The port arithmetic routine supplies the sender site and
within-port offset. All other field handling, including the three supplied
cut lengths, is given by the explicit word instructions below.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Opcodes

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

/-- Structured word code for the primed input passes, with 48 private registers and 16 public
words. -/
abbrev Code := PrimedInputRAM.Flow 48 16
/-- Index of a private register in the primed input dispatcher. -/
abbrev Reg := Fin 48
/-- Index of a public parameter word of the primed input dispatcher. -/
abbrev Pub := Fin 16

/-- Code for a single arithmetic or word-memory instruction. -/
def line (op : Op 48 16) : Code := .line op

/-- Load a two-bit literal into the destination register. -/
def set (dst : Reg) (value : Word 2) := line (.constant dst value)
/-- Load the indexed public word into a private register. -/
def load (dst : Reg) (j : Pub) := line (.publicWord dst j)
/-- Apply a binary word operation to two registers and store its result in the destination
register. -/
def bin (op : BinaryOp) (dst x y : Reg) := line (.binary op dst x y)
/-- Copy a word by adding the source to register 0, which the parameter loader initializes to
zero. -/
def copy (dst src : Reg) := bin .add dst src 0
/-- Read an external word at the address held in a register into the destination register. -/
def read (dst addr : Reg) := line (.read dst addr)
/-- Write the source register's word to the external address held in the address register. -/
def write (addr src : Reg) := line (.write addr src)

/-- Straight sequence of instructions or structured blocks. -/
def sequence (first : Code) (rest : List Code) : Code := rest.foldl Flow.seq first

/-- Constants, public geometry, persistent cursor, and the pair-specific
cut lengths supplied by the three external header words. -/
def parameterTail : List (Op 48 16) :=
  [.constant 1 1, .constant 2 2, .constant 3 3, .stateWord 4, .publicWord 5 0,
    .publicWord 6 1, .publicWord 7 2, .publicWord 8 3, .publicWord 9 4, .publicWord 10 5,
    .publicWord 11 6, .publicWord 12 7, .publicWord 13 8, .publicWord 14 9, .publicWord 15 10,
    .publicWord 16 11, .publicWord 17 12, .read 18 0, .read 19 1, .read 20 2]

/-- Initialize the constants, load the persistent cursor and public layout words, then read the
three cut lengths from external memory. -/
def loadParameters : Code := parameterTail.foldl (fun a op ↦ .seq a (.line op)) (set 0 0)

/-- Registers 21 through 24 hold the flat index, group, site and within-row
offset. Register 29 is the next persistent cursor and 30 is the output
address of the current pass. -/
def unpackCursor : Code := sequence (bin .mod 21 4 5)
  [bin .div 31 21 6, bin .div 22 31 7, bin .mod 23 31 7, bin .mod 24 21 6,
    bin .add 29 4 1, bin .add 30 11 4]

/-- Result registers are 26 (address or bit), 27 (fetch flag), 28 (owner
flag). Writing all three on each branch also covers a missing or padded bit. -/
def literalZero : Code := sequence (set 26 0) [set 27 0, set 28 0]

/-- Extract the indicated bit by shifting and masking, then mark the result as a literal
without a first-pass choice. -/
def literalBit (src amount : Reg) : Code := sequence (bin .shiftRight 26 src amount)
  [bin .bitAnd 26 26 1, set 27 0, set 28 0]

/-- Run the supplied address computation and flag the result as a memory fetch, recording
whether this cell owns a first-pass choice. -/
def fetched (addressCode : Code) (own : Bool) : Code :=
  sequence addressCode [set 27 1, set 28 (if own then 1 else 0)]

/-- Fetch the index bit of this very group, with zero beyond the supplied
fixed length. Header bit arrays start immediately after the length words. -/
def indexField : Code := .ifLt 23 14
  (fetched (sequence (bin .mul 26 22 14) [bin .add 26 26 23, bin .add 26 26 3]) false)
  literalZero

/-- Compute the fixed base `3 + 2*indexLength` of the advice array. -/
def adviceBase : Code := sequence (bin .mul 26 2 14) [bin .add 26 26 3]

/-- Resolve the site's advice bit to its header address within the supplied advice length, and
to a literal zero beyond it. -/
def adviceField : Code := .ifLt 23 15
  (fetched (sequence adviceBase [bin .add 26 26 23]) false) literalZero

/-- Resolve an incoming outer cut bit using the left cut length and its header offset
immediately after the advice. -/
def leftField : Code := .ifLt 23 18
  (fetched (sequence adviceBase [bin .add 26 26 15, bin .add 26 26 23]) false) literalZero

/-- Resolve an outgoing outer cut bit using the right cut length and its header offset beyond
the reserved left cut array. -/
def rightField : Code := .ifLt 23 20
  (fetched (sequence adviceBase [bin .add 26 26 15, bin .add 26 26 16, bin .add 26 26 23]) false)
  literalZero

/-- A middle cut bit is read from the first group's outgoing slot. -/
def middleField (own : Bool) : Code := .ifLt 23 19
  (fetched (sequence (bin .mul 26 23 6)
    [bin .add 26 26 11, bin .add 26 26 12, bin .add 26 26 8, bin .add 26 26 3]) own)
  literalZero

/-- Dispatch the four one-bit fields using their offset in register 25. -/
def headerFields : Code :=
  .ifEq 25 0 indexField (.ifEq 25 1 adviceField
    (.ifEq 25 2 (.ifEq 22 0 leftField (middleField false)) (.ifEq 22 0 (middleField true) rightField)))

/-- Translate a raw transcript sender into its chosen-bit scratch address.
The port routine sets registers 32 (present), 33 (sender), 34 (offset). -/
def portResult : Code := .ifEq 32 0 literalZero
  (sequence (bin .mul 26 22 7) [bin .add 26 26 33, bin .mul 26 26 6, bin .add 26 26 11,
    bin .add 26 26 12, bin .add 26 26 8, bin .add 26 26 3, bin .add 26 26 1, bin .add 26 26 34,
    set 27 1, .ifEq 23 33 (.ifEq 25 34 (set 28 1) (set 28 0)) (set 28 0)])

/-- Extract the address bit or identify one of the fixed-width header/port
intervals by comparisons against their exclusive ends. Register 35 holds
a temporary boundary; the port block can reuse it after entering. -/
def dispatch (port : Code) : Code := .ifLt 24 12 (literalBit 17 24)
  (sequence (bin .add 35 12 8) [
    .ifLt 24 35 (sequence (bin .sub 25 24 12) [literalBit 23 25])
      (sequence (bin .sub 25 24 35) [bin .add 35 35 3, bin .add 35 35 1,
        .ifLt 24 35 headerFields
          (sequence (bin .sub 25 24 35) [bin .add 35 35 13,
            .ifLt 24 35 (sequence port [portResult]) literalZero])])])

/-- A designated cell has two different paths even if the stored value
already equals the chosen value. A nondesignated cell takes only the
deterministic skip. Second-pass cells always write one output word. -/
def act : Code := .ifLt 4 5
  (.ifEq 28 1 (.branch (write 30 1) (write 30 0)) (set 28 0))
  (.ifEq 27 1 (sequence (read 26 26) [write 30 26]) (write 30 26))

/-- Fixed body of a data call. Its exit register is 29. The terminal cursor
may enter the next phase of the auxiliary machine. -/
def dataCall (port : Code) : Code := sequence loadParameters [unpackCursor, dispatch port, act]

/-- A physical opcode table with constant instruction count across lengths
when the port block is fixed. -/
def table (port : Code) := (dataCall port).template (some 29)

/-- The template executes the control graph with the true burst interpreter
for every raw memory and branch stream. -/
theorem table_executes (port : Code) {w : ℕ} (pub : Pub → Word w) (state : Word w)
    (mem : Memory w) (bits : List Bool) (fuel : ℕ) :
    let cmd := dataCall port
    let M := (table port).instantiate w pub
    execute M.program fuel (M.program.start state) mem bits =
      Flow.run cmd pub state
        (fun left rs mem' bs => execute M.program left ⟨cmd.exitPC,state,rs,fun _ => 0⟩ mem' bs)
        fuel cmd.entry (fun _ => 0) mem bits :=
  Flow.template_executes (dataCall port) (some 29) pub state mem bits fuel

end PrimedInputRAM.Opcodes

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMOpcodeFields
section
/-!
# Native word instructions for literals and header fields

The four header fields choose between a literal zero and an address derived from the
loaded parameters. A middle-cut bit is owned only by the outgoing endpoint of group
zero. All paths in these blocks update only the payload, fetch flag, and owner flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Opcodes

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Register output common to all field decisions. -/
def fieldResult (rs : Regs w 48) (d : RawCopy × Bool) : Regs w 48 :=
  let (value, fetch) := match d.1 with
    | .literal b => (encodeBit w b, (0 : Word w))
    | .fetch addr => ((addr : Word w), 1)
  Function.update (Function.update (Function.update rs (26 : Reg) value) 27 fetch) 28 (encodeBit w d.2)

@[simp] theorem fieldResult_payload (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 26 = match d.1 with
      | .literal b => encodeBit w b
      | .fetch addr => (addr : Word w) := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

@[simp] theorem fieldResult_fetch (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 27 = match d.1 with
      | .literal _ => 0
      | .fetch _ => 1 := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

@[simp] theorem fieldResult_owner (rs : Regs w 48) (d : RawCopy × Bool) :
    fieldResult rs d 28 = encodeBit w d.2 := by
  rcases d with ⟨src, own⟩
  cases src <;> rfl

theorem fieldResult_other (rs : Regs w 48) (d : RawCopy × Bool) (i : Reg)
    (h26 : i ≠ 26) (h27 : i ≠ 27) (h28 : i ≠ 28) : fieldResult rs d i = rs i := by
  rcases d with ⟨src, own⟩
  cases src <;> simp [fieldResult, Function.update_of_ne, h26, h27, h28]

/-- The shift-and-mask implements the mathematical bit, including shifts beyond
the end of the word. -/
theorem readBit_word (hw : 0 < w) (x j : Word w) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval x j) 1 = encodeBit w (x.val.testBit j.val) := by
  have hone := Nat.one_lt_two_pow hw.ne'
  by_cases hj : j.val < w
  · have hshift : x.val / 2^j.val < 2^w := (Nat.div_le_self ..).trans_lt x.isLt
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2^j.val) with hb | hb <;>
      simp [BinaryOp.eval, hj, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hshift,
        Nat.mod_eq_of_lt hone, Nat.testBit_eq_decide_div_mod_eq, hb, encodeBit]
  · have ht := Nat.testBit_lt_two_pow (x := x.val) (i := j.val)
        (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj)))
    simp [BinaryOp.eval, hj, ht, encodeBit]

theorem exec_literalZero (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w) :
    Flow.Exec pub state literalZero rs m (List.replicate 3 .tick)
      (fieldResult rs (.literal false, false)) m :=
  (Flow.once_sound pub state false literalZero rs m rfl).1

theorem exec_literalBit (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w)
    (hw : 0 < w) (hone : rs 1 = 1) (src amount : Reg) :
    Flow.Exec pub state (literalBit src amount) rs m (List.replicate 4 .tick)
      (fieldResult rs (.literal ((rs src).val.testBit (rs amount).val), false)) m := by
  apply (Flow.once_sound pub state false _ rs m ?_).1
  change some (_, Function.update (Function.update (Function.update (Function.update rs (26 : Reg) _)
    26 (BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (rs src) (rs amount)) (rs 1))) 27 0) 28 0, m) = _
  rw [Function.update_idem, hone, readBit_word hw]
  rfl

/-- Register values after loading the public dimensions and cut lengths and
decoding the current row's group, site, and header offset. -/
structure HeaderRegisters (rs : Regs w 48) (L : Lengths) (base n r P g v j : ℕ) : Prop where
  zero : (rs 0).val = 0
  one : (rs 1).val = 1
  two : (rs 2).val = 2
  three : (rs 3).val = 3
  rowWidth : (rs 6).val = n
  siteBits : (rs 8).val = r
  baseAddr : (rs 11).val = base
  prefixWidth : (rs 12).val = P
  indexWidth : (rs 14).val = L.index
  adviceWidth : (rs 15).val = L.advice
  cutCapacity : (rs 16).val = L.cutCapacity
  leftCut : (rs 18).val = L.leftCut
  middleCut : (rs 19).val = L.middleCut
  rightCut : (rs 20).val = L.rightCut
  group : (rs 22).val = g
  site : (rs 23).val = v
  offset : (rs 25).val = j

private theorem regCast {x : Word w} {v : ℕ} (h : x.val = v) : x = (v : Word w) := by
  rw [← h, Fin.cast_val_eq_self]

theorem once_headerFields (pub : Pub → Word w) (state : Word w) (bit : Bool)
    (rs : Regs w 48) (m : Memory w) {L : Lengths} {base n r P g v j : ℕ}
    (h : HeaderRegisters rs L base n r P g v j) (hj : j < 4) :
    ∃ t, Flow.once pub state bit headerFields rs m = some (List.replicate t .tick,
      fieldResult rs (dispatchHeader L base n r P g v j), m) := by
  have ej₀ : rs 25 = rs 0 ↔ j = 0 := by rw [Fin.ext_iff, h.offset, h.zero]
  have ej₁ : rs 25 = rs 1 ↔ j = 1 := by rw [Fin.ext_iff, h.offset, h.one]
  have ej₂ : rs 25 = rs 2 ↔ j = 2 := by rw [Fin.ext_iff, h.offset, h.two]
  have eg : rs 22 = rs 0 ↔ g = 0 := by rw [Fin.ext_iff, h.group, h.zero]
  have vi : rs 23 < rs 14 ↔ v < L.index := by rw [Fin.lt_def, h.site, h.indexWidth]
  have va : rs 23 < rs 15 ↔ v < L.advice := by rw [Fin.lt_def, h.site, h.adviceWidth]
  have vl : rs 23 < rs 18 ↔ v < L.leftCut := by rw [Fin.lt_def, h.site, h.leftCut]
  have vm : rs 23 < rs 19 ↔ v < L.middleCut := by rw [Fin.lt_def, h.site, h.middleCut]
  have vr : rs 23 < rs 20 ↔ v < L.rightCut := by rw [Fin.lt_def, h.site, h.rightCut]
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  case' inl =>
    by_cases hv : v < L.index <;> refine ⟨if v < L.index then 7 else 5, ?_⟩
  case' inr.inl =>
    by_cases hv : v < L.advice <;> refine ⟨if v < L.advice then 8 else 6, ?_⟩
  case' inr.inr.inl =>
    refine ⟨if g = 0 then (if v < L.leftCut then 11 else 8)
      else (if v < L.middleCut then 12 else 8), ?_⟩
    by_cases hg : g = 0 <;> by_cases hv : v < (if g = 0 then L.leftCut else L.middleCut)
    all_goals simp only [hg, ↓reduceIte] at hv
  case' inr.inr.inr =>
    refine ⟨if g = 0 then (if v < L.middleCut then 12 else 8)
      else (if v < L.rightCut then 12 else 8), ?_⟩
    by_cases hg : g = 0 <;> by_cases hv : v < (if g = 0 then L.middleCut else L.rightCut)
    all_goals simp only [hg, ↓reduceIte] at hv
  all_goals
    simp (config := { decide := true }) only [headerFields, Flow.once, indexField, adviceField, leftField, middleField,
      rightField, dispatchHeader, ↓reduceIte, *]
  all_goals first | rfl |
    (simp [fetched, adviceBase, sequence, bin, set, line, Flow.once, Op.effect, BinaryOp.eval,
      fieldResult, rectangleAddress, encodeBit, Function.update_idem, regCast h.group,
      regCast h.indexWidth, regCast h.adviceWidth, regCast h.cutCapacity, regCast h.site,
      regCast h.baseAddr, regCast h.rowWidth, regCast h.prefixWidth, regCast h.siteBits,
      regCast h.two, regCast h.three, add_assoc, add_comm, add_left_comm]; rfl)

/-- Bounded, probe-free execution of all four supplied header fields. -/
theorem exec_headerFields (pub : Pub → Word w) (state : Word w) (rs : Regs w 48) (m : Memory w)
    {L : Lengths} {base n r P g v j : ℕ} (h : HeaderRegisters rs L base n r P g v j) (hj : j < 4) :
    ∃ t ≤ headerFields.length, Flow.Exec pub state headerFields rs m (List.replicate t .tick)
      (fieldResult rs (dispatchHeader L base n r P g v j)) m := by
  obtain ⟨t, ht⟩ := once_headerFields pub state false rs m h hj
  have hs := Flow.once_sound pub state false headerFields rs m ht
  exact ⟨t, by simpa only [List.length_replicate] using hs.2, hs.1⟩

end PrimedInputRAM.Opcodes

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LiveHeaderBits
section
/-!
# Native reads of the distributed live header

One processor location stores its four local header bits in the low end of
one external word. A microcall addresses a single site, extracts a statically
chosen field, and stores one bit in a separate scratch array. The cursor and
the array base are words, independently of the distributed index length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeader

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem testBit_wordBits (x : Word w) (i : Fin w) :
    x.val.testBit i.val = RAMSerialization.wordBits w x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.val / 2 ^ i.val % 2 = 1) = (finFunctionFinEquiv.symm x i == 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff, finFunctionFinEquiv_symm_apply_val]
  rfl

theorem extract_packed_bit (hw : 4 ≤ w) (h : ProcessorInput.Header) (slot : Fin 4) :
    BinaryOp.bitAnd.eval (BinaryOp.shiftRight.eval (ProcessorInput.headerWord hw h)
      (Fin.ofNat _ slot.val)) 1 = PrimedInputRAM.encodeBit w (h slot) := by
  have hlt : slot.val < 2^w := slot.isLt.trans_le (show 4 ≤ 2^w from by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; norm_num at this; omega)
  rw [PrimedInputRAM.Opcodes.readBit_word (by omega), Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
  rw [show slot.val = (slot.castLE hw).val from rfl, testBit_wordBits, ProcessorInput.headerWord_bit]

/-- A slot extractor. Register 0 holds the site address. Register 1 receives
the bit word. The scratch registers are 2 and 3. -/
def fetch (slot : Fin 4) {k : ℕ} : List (Op 12 k) :=
  [.read 1 0, .constant 2 slot, .binary .shiftRight 1 1 2, .constant 3 1, .binary .bitAnd 1 1 3]

/-- Copy one field of the processor at `state - pub 0` to the same offset in
the scratch array beginning at `pub 1`, and advance the persistent cursor.
This is a constant instruction list at every input length. -/
def copyCell (slot : Fin 4) : List (Op 12 2) :=
  [.stateWord 4, .publicWord 5 0, .binary .sub 0 4 5] ++ fetch slot ++
    [.publicWord 6 1, .binary .add 6 6 0, .write 6 1, .binary .add 7 4 3]

/-- The exact interpreter trace of a copy call, on arbitrary external memory. -/
theorem copyCell_trace (hw : 4 ≤ w) (slot : Fin 4) (pub : Fin 2 → Word w)
    (state : Word w) (rs : Regs w 12) (m : Memory w) :
    let addr := state - pub 0
    let dst := pub 1 + addr
    let v := m addr.val
    let b := PrimedInputRAM.encodeBit w (v.val.testBit slot.val)
    ∃ es rs', trace pub state (copyCell slot) rs m = some (es, rs', writeMemory m dst b) ∧
      rs' 7 = state + 1 ∧ es.length = 12 ∧ countProbes es = 2 ∧ choiceBits es = [] := by
  have hlt : slot.val < 2 ^ w := slot.isLt.trans_le (show 4 ≤ 2^w from by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; norm_num at this; omega)
  simp (config := { decide := true }) [copyCell, fetch, trace, Op.effect, Function.update,
    show BinaryOp.add.eval = (· + · : Word w → Word w → Word w) from rfl,
    show BinaryOp.sub.eval = (· - · : Word w → Word w → Word w) from rfl,
    PrimedInputRAM.Opcodes.readBit_word (by omega : 0 < w),
    Nat.mod_eq_of_lt hlt, countProbes, choiceBits]

/-- A correctly packed header is copied to the unpacked destination array as a
single bit. The native program takes two probes and returns the next cursor. -/
theorem copyCell_native (hw : 4 ≤ w) (slot : Fin 4) (pub : Fin 2 → Word w)
    (state : Word w) (m : Memory w) (h : ProcessorInput.Header)
    (hm : m (state - pub 0).val = ProcessorInput.headerWord hw h) :
    let dst := pub 1 + (state - pub 0)
    let machine := (template (copyCell slot) 7).instantiate w pub
    ∃ es, execute machine.program 13 (machine.program.start state) m [] = some ⟨es, some (state + 1)⟩ ∧
      after m es = writeMemory m dst (PrimedInputRAM.encodeBit w (h slot)) ∧
      es.length = 12 ∧ countProbes es = 2 ∧ choiceBits es = [] := by
  dsimp only
  let addr := state - pub 0
  obtain ⟨es, rs, ht, hr, hl, hp, hc⟩ := copyCell_trace hw slot pub state (fun _ => 0) m
  have hbit : (m addr.val).val.testBit slot.val = h slot := by
    change (m (state - pub 0).val).val.testBit (slot.castLE hw).val = h slot
    rw [hm, testBit_wordBits, ProcessorInput.headerWord_bit]
  refine ⟨es, ?_, ?_, hl, hp, hc⟩
  · change execute ((template (copyCell slot) 7).instantiate w pub).program (1 + (copyCell slot).length)
      ⟨_,state,fun _ => 0,fun _ => 0⟩ m [] = _
    rw [execute_template, run_eq_trace, ht]
    simp [hr]
  · have hd : after m es = writeMemory m (pub 1 + addr)
        (PrimedInputRAM.encodeBit w ((m addr.val).val.testBit slot.val)) := by
      simp (config := { decide := true }) [copyCell, fetch, trace, Op.effect, Function.update] at ht
      rw [← ht.1]
      exact ht.2.2
    rwa [hbit] at hd

end LiveHeader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralCurvature
section
/-!
# The squared midpoint inequality for wire metric spaces

Section 4.1 rescales the three segments from a midpoint to the three
marked vertices. In each tangent sector the distance from the first ray at
time `t` to the second ray at time one obeys a Euclidean quadratic law.
The triangle inequality between the opposite rays at arbitrary `t` forces
the comparison at the original midpoint. Saturation forces each original
sector to have its Euclidean distances at every parameter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set

variable (k : Type*) [Field k] {X : Type*} [MetricSpace X] {o x y z : X}

private theorem tangentRay_vertex_sq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (a : RadialSegment o x) (c : RadialSegment o z) (t : ℝ) (ht : 0 ≤ t) :
    dist (tangentRay a t) (tangentRay c 1) ^ 2 =
      t ^ 2 * dist o x ^ 2 + dist o z ^ 2 +
        t * (radialSlope a c ^ 2 - dist o x ^ 2 - dist o z ^ 2) := by
  let f := tangent_hasFractions hf o
  let A := tangentRay a
  let C := tangentRay c
  have hc (r : ℝ) (hr : r ∈ Ici 0) : dist (A r) (C r) = radialSlope a c * r :=
    tangentRay_cross hT a c hr
  have haxis₁ := sectorPoint_axis_left f A C hc ht (show t ∈ Ici 0 from ht)
  have haxis₂ := sectorPoint_axis_right f A C hc (r := 1) zero_le_one (by norm_num : (1 : ℝ) ∈ Ici 0)
  let p : ℝ × ℝ := (t, 0)
  let q : ℝ × ℝ := (0, 1)
  have hp : p ∈ sectorDomain (Ici 0) := ⟨ht, le_rfl, by simpa [p] using ht⟩
  have hq : q ∈ sectorDomain (Ici 0) := ⟨le_rfl, zero_le_one, by norm_num [q]⟩
  have hsq := sectorPoint_dist_sq k f hTT (tangent_realizableConfigurations hr o)
    (convex_Ici _) (by norm_num : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0)
    (fun _ hr _ hs ↦ tangentRay_speed a hr hs) (fun _ hr _ hs ↦ tangentRay_speed c hr hs)
    hc hp hq
  have heq : dist (A t) (C 1) = dist (sectorPoint f A C p) (sectorPoint f A C q) := calc
    dist (A t) (C 1) = dist (C 1) (A t) := dist_comm _ _
    _ = dist (C 1) (sectorPoint f A C p) := PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₁
    _ = dist (sectorPoint f A C p) (C 1) := dist_comm _ _
    _ = _ := (PseudoMetricSpace.dist_eq_of_dist_zero _ haxis₂).symm
  change dist (A t) (C 1) ^ 2 = _
  rw [heq, hsq]
  dsimp only [p,q]
  ring

private theorem opposite_slopes (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) :
    2 * (dist o x ^ 2 + dist o z ^ 2) ≤ radialSlope a c ^ 2 + radialSlope b c ^ 2 := by
  have hx := ho.1
  rw [dist_comm x o] at hx
  have hy : dist o y = dist o x := by linarith only [hx, ho.2]
  apply opposite_ray_quadratic_bound dist_nonneg
    (fun t ↦ dist (tangentRay a t) (tangentRay c 1)) (fun t ↦ dist (tangentRay b t) (tangentRay c 1))
  · intro t ht
    rw [← tangentRay_opposite hT ho a b ht, dist_comm (tangentRay b t) (tangentRay c 1)]
    exact dist_triangle _ _ _
  · exact tangentRay_vertex_sq k hf hT hTT hr a c
  · intro t ht
    simpa only [hy] using tangentRay_vertex_sq k hf hT hTT hr b c t ht

/-- Lemma 4.1's inequality when the segment transport inequalities (2.2)
are given in the space and its rescaling at the marked midpoint. -/
theorem squared_midpoint_of_transport (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (z : X) :
    2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 ≤ dist z x ^ 2 + dist z y ^ 2 := by
  obtain ⟨a⟩ := exists_radialSegment hf hT o x
  obtain ⟨b⟩ := exists_radialSegment hf hT o y
  obtain ⟨c⟩ := exists_radialSegment hf hT o z
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o]
  rw [hx] at h
  linarith only [h, h₁, h₂]

/-- Euclidean (possibly degenerate) distances throughout the filled sector
of two segments. The mixed coefficient is determined by the three boundary
lengths, as in the Euclidean cosine rule. -/
def IsEuclideanSector (hf : HasFractions X) (a : RadialSegment o x) (c : RadialSegment o z) : Prop :=
  ∀ p ∈ sectorDomain (Icc (0 : ℝ) 1), ∀ q ∈ sectorDomain (Icc (0 : ℝ) 1),
    dist (sectorPoint hf a.path c.path p) (sectorPoint hf a.path c.path q) ^ 2 =
      (p.1 - q.1) ^ 2 * dist o x ^ 2 + (p.2 - q.2) ^ 2 * dist o z ^ 2 +
      (p.1 - q.1) * (p.2 - q.2) * (dist o x ^ 2 + dist o z ^ 2 - dist x z ^ 2)

private theorem euclideanSector_of_endpointSlope (hf : HasFractions X) (hT : FractionTransport X)
    (hr : RealizableConfigurations k X) (a : RadialSegment o x) (c : RadialSegment o z)
    (h : radialSlope a c = dist x z) : IsEuclideanSector hf a c := by
  have hc := (radialSlope_eq_endpoint hT a c).mp h
  rw [h] at hc
  intro p hp q hq
  exact sectorPoint_dist_sq k hf hT hr (convex_Icc _ _) (by simp) (by simp)
    a.speed c.speed hc hp hq

/-- At equality in Lemma 4.1, both sectors based at the midpoint, joining
the third vertex to each endpoint, are Euclidean throughout. -/
theorem euclideanSectors_of_midpoint_eq (hf : HasFractions X) (hT : FractionTransport X)
    (hTT : FractionTransport (Tangent o)) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c := by
  have h := opposite_slopes k hf hT hTT hr ho a b c
  have h₁ := (sq_le_sq₀ (radialSlope_nonneg a c) dist_nonneg).mpr (radialSlope_le_dist a c)
  have h₂ := (sq_le_sq₀ (radialSlope_nonneg b c) dist_nonneg).mpr (radialSlope_le_dist b c)
  have hx := ho.1
  rw [dist_comm x o] at hx
  rw [dist_comm z x, dist_comm z y, dist_comm z o] at heq
  rw [hx] at h
  constructor
  · apply euclideanSector_of_endpointSlope k hf hT hr
    apply (sq_eq_sq₀ (radialSlope_nonneg a c) dist_nonneg).mp
    linarith only [h, h₁, h₂, heq]
  · apply euclideanSector_of_endpointSlope k hf hT hr
    apply (sq_eq_sq₀ (radialSlope_nonneg b c) dist_nonneg).mp
    linarith only [h, h₁, h₂, heq]

/-- Equation (4.2) from spectral configurations, using the six-point wire
transport law of Lemma 2.2. No completeness assumption on the target is needed. -/
theorem hasCATZeroSegments_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X) :
    SpectralGeometry.HasCATZeroSegments X := by
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hr
  apply hasCATZeroSegments_of_midpoint hf hT
  intro x y z o ho
  exact squared_midpoint_of_transport k hf hT
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho z

/-- The equality assertion of Lemma 4.1 under the same six-point wire
transport law. The formula applies to every marked point in both sectors. -/
theorem euclideanSectors_of_wire_transport
    (hwire : ∀ (J : Type) [Fintype J] [Nontrivial J] (F : WireTensor.SpectralPoint k J),
      @FractionTransport J F.wirePseudoMetric)
    (hf : HasFractions X) (hr : RealizableConfigurations k X)
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c :=
  euclideanSectors_of_midpoint_eq k hf (fractionTransport_of_realizable hwire hr)
    (fractionTransport_of_realizable hwire (tangent_realizableConfigurations hr o)) hr ho a b c heq

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GeodesicExtension
section
/-!
# The geodesic completion of a spectral wire pseudometric

Corollary 2.5 of *VP and VNP differ over every field* first forms the union
of successive midpoint extensions, then takes its metric completion.
The transport inequality guarantees that midpoints of Cauchy endpoint
sequences converge. Closure of finite configurations preserves spectral
realizability in the completion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor

/-- Fractional points in a space with spectral transport form a unique
constant-speed geodesic between any two endpoints. -/
theorem existsUnique_segment {X : Type*} [MetricSpace X] (hf : HasFractions X)
    (ht : FractionTransport X) (a b : X) :
    ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
      ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  apply SpectralGeometry.existsUnique_constantSpeedSegment _ a b
  intro x y t
  obtain ⟨z, hz⟩ := hf x y t t.property.1 t.property.2
  exact ⟨z, hz, fun _ hw ↦ atFraction_unique ht t.property.1 t.property.2 hw hz⟩

/-- Any distance-preserving map of a pseudometric space into a metric space
induces an isometric embedding of the quotient identifying points at distance
zero. -/
theorem exists_separationQuotient_isometry {A X : Type*} [PseudoMetricSpace A] [MetricSpace X]
    (e : A → X) (he : ∀ a b, dist (e a) (e b) = dist a b) :
    ∃ f : SeparationQuotient A → X, Isometry f ∧ ∀ a, f (.mk a) = e a := by
  let f := SeparationQuotient.lift e (fun x y h ↦ dist_eq_zero.mp ((he x y).trans h.dist_eq_zero))
  refine ⟨f, Isometry.of_dist_eq ?_, fun _ ↦ rfl⟩
  intro x y
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk y
  exact he a b

/-- The completion step of Corollary 2.5, using six-point spectral transport
for Lemma 2.2. The isometric map sends exactly the pairs at wire distance
zero to the same point. -/
theorem exists_geodesic_completion_of_wire_transport {k : Type*} [Field k]
    {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)
    (hwire : ∀ (K : Type) [Fintype K] [Nontrivial K] (G : SpectralPoint k K),
      @FractionTransport K G.wirePseudoMetric) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasFractions X ∧ FractionTransport X ∧
      ∀ a b : X, ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
        ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b := by
  obtain ⟨M, hJ, hR, hm⟩ := F.exists_midpoint_tower
  let : PseudoMetricSpace (J ⊕ ℕ) := M
  let X := UniformSpace.Completion (J ⊕ ℕ)
  have hX : RealizableConfigurations k X := fun n p ↦ RealizableUpToScale.completion (hR n) p
  have hT : FractionTransport X := fractionTransport_of_realizable hwire hX
  have hmid := midpoints_of_dense_isometry ((↑) : J ⊕ ℕ → X)
    UniformSpace.Completion.coe_isometry UniformSpace.Completion.denseRange_coe hm
    (fractionTransport_of_realizable hwire hR)
  have hf : HasFractions X := by
    intro x y t ht ht'
    apply SpectralGeometry.exists_fractionalPoint_of_midpoints _ x y ht ht'
    intro a b
    obtain ⟨z, hl, hr⟩ := hmid a b
    exact ⟨z, by linarith only [hl], by linarith only [hr]⟩
  exact ⟨X, inferInstance, inferInstance, fun a ↦ ((Sum.inl a : J ⊕ ℕ) : X),
    fun a b ↦ (UniformSpace.Completion.dist_eq _ _).trans (hJ a b),
    hX, hf, hT, existsUnique_segment hf hT⟩

/-- Corollary 2.5. Every finite spectral wire pseudometric embeds, after
identifying zero distances, into a complete geodesic space whose finite
configurations are realizable up to scale. Equation (2.2) holds throughout
the extension and the geodesic between each pair is unique. -/
theorem exists_geodesic_completion {k : Type*} [Field k]
    {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasFractions X ∧ FractionTransport X ∧
      ∀ a b : X, ∃! g : unitInterval → X, g 0 = a ∧ g 1 = b ∧
        ∀ s t, dist (g s) (g t) = |(s : ℝ) - t| * dist a b :=
  exists_geodesic_completion_of_wire_transport F (fun _ _ _ G ↦ G.fractionTransport)

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.WireCATZero
section
/-!
# CAT(0) completion and the six-party wire inequality

Combining Corollary 2.5, the shifted crossing rigidity, and the squared
midpoint comparison yields a complete CAT(0) target for each spectral point.
The completion still has finite configurations realized by spectral points
over the same coefficient field. Lemma 6.2 then applies to its six wire parties.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open WireTensor SpectralGeometry

/-- Every geodesic space with finite configurations realized by wire metrics
satisfies the CAT(0) squared-distance comparison (4.2). -/
theorem hasCATZeroSegments_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) : HasCATZeroSegments X :=
  hasCATZeroSegments_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr

/-- At equality in Lemma 4.1, the sectors based at the midpoint and ending
at the third vertex are Euclidean throughout. -/
theorem euclideanSectors_of_realizable (k : Type*) [Field k] {X : Type*} [MetricSpace X]
    (hf : HasFractions X) (hr : RealizableConfigurations k X) {o x y z : X}
    (ho : AtFraction x y (1 / 2) o) (a : RadialSegment o x) (b : RadialSegment o y)
    (c : RadialSegment o z) (heq : 2 * dist z o ^ 2 + (1 / 2 : ℝ) * dist x y ^ 2 =
      dist z x ^ 2 + dist z y ^ 2) : IsEuclideanSector hf a c ∧ IsEuclideanSector hf b c :=
  euclideanSectors_of_wire_transport k (fun _ _ _ G ↦ G.fractionTransport) hf hr ho a b c heq

end WireGeometry

namespace WireTensor.SpectralPoint

open WireGeometry SpectralGeometry

variable {k : Type*} [Field k] {J : Type} [Fintype J] [Nontrivial J] (F : SpectralPoint k J)

/-- A complete CAT(0) space realizes all the distances of the given wire
pseudometric. Its own finite distance arrays remain spectrally realizable. -/
theorem exists_catZero_completion :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (e : J → X),
      (∀ a b, dist (e a) (e b) = F.wireDistance a b) ∧
      RealizableConfigurations k X ∧ HasCATZeroSegments X := by
  obtain ⟨X, _, _, e, he, hr, hf, _, _⟩ :=
    exists_geodesic_completion_of_wire_transport F (fun _ _ _ G ↦ G.fractionTransport)
  exact ⟨X, inferInstance, inferInstance, e, he, hr, hasCATZeroSegments_of_realizable k hf hr⟩

/-- Distance-preserving CAT(0) realization used in the cube obstruction. -/
theorem catZero_embedding :
    ∃ (X : Type) (_ : MetricSpace X) (_ : HasCATZeroSegments X) (e : J → X),
      ∀ a b, dist (e a) (e b) = F.wireDistance a b := by
  obtain ⟨X, _, _, e, he, _, hc⟩ := F.exists_catZero_completion
  exact ⟨X, inferInstance, hc, e, he⟩

/-- Lemma 6.2 for the actual six-party wire distances of a spectral point. -/
theorem sixParty_wire_energy (a b c d m n : J) :
    (1 / 3 : ℝ) * F.wireDistance a b ^ 2 + F.wireDistance c d ^ 2 ≤
      (31 / 16 : ℝ) * ((8 / 31 : ℝ) * (F.wireDistance a c ^ 2 + F.wireDistance b c ^ 2) +
        (4 / 31 : ℝ) * (F.wireDistance a m ^ 2 + F.wireDistance b n ^ 2) +
        (40 / 93 : ℝ) * (F.wireDistance c m ^ 2 + F.wireDistance c n ^ 2) +
        (16 / 31 : ℝ) * (F.wireDistance d m ^ 2 + F.wireDistance d n ^ 2)) := by
  obtain ⟨X, _, hc, e, he⟩ := F.catZero_embedding
  simpa only [he] using sixParty_energy hc (e a) (e b) (e c) (e d) (e m) (e n)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end
