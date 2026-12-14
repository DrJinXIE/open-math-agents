-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0267
import OAI.Fused.B0208
import Mathlib.Algebra.BigOperators.Intervals

-- SOURCE OAI.Computability.BorderVNP.RoutingISAExternalSeed
section
/-! # Native seed-prefix execution and memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA CompactMachine

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The physical prefix invariant, measured in processed boundary words. -/
structure At (initial : Bank w) (original : Memory w) (xs : List Bool) (src dst i : ℕ) (z : NatState) : Prop
    extends Frame initial src xs.length z where
  /-- Number of source bits already processed. -/
  index : z.reg 6 = i
  /-- Next free destination address. -/
  cursor : z.reg 20 = dst+12*i
  /-- Exact completed records, with the original memory everywhere else. -/
  memory : z.mem = readings (putWords original dst (recordPrefix w xs i))

/-- The next reverse source read is still the original word, even after the prefix stores. -/
theorem source_unchanged {initial s : Bank w} {m original : Memory w} {src dst i : ℕ}
    {xs : List Bool} (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length)) :
    m (src+(xs.length-i-1)) = original (src+(xs.length-i-1)) := by
  apply Fin.ext
  have e := congrFun h.memory (src+(xs.length-i-1))
  change _ = (putWords original dst (recordPrefix w xs i) _).val at e
  rw [putWords_outside] at e
  · exact e
  · rw [length_prefix xs hi.le]
    rcases separate with left | right <;> omega

/-- One successful native iteration consumes one reverse input bit and appends its actual record. -/
theorem step_run {initial s : Bank w} {m original : Memory w} {src dst i : ℕ} {xs : List Bool}
    (h : At initial original xs src dst i (.ofWords s m)) (hi : i < xs.length)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w)
    (value : (original (src+(xs.length-i-1))).val = xs[xs.length-i-1].toNat) :
    BoundedRun pub macros step s m step.slots (At initial original xs src dst (i+1)) := by
  let bit := xs[xs.length-i-1]
  let a := dst+12*i
  have live : (m (src+(xs.length-i-1))).val = bit.toNat := (source_unchanged h hi separate) ▸ value
  obtain ⟨es,t,readRun,cost,f,index,digit,cursor⟩ :=
    read_run (pub := pub) (macros := macros) bit h.toFrame hi h.index srcFit live
  have hw : 1 < 2^w := f.one.symm.trans_lt (t 1).isLt
  have regOne : t 1 = word w 1 := Fin.ext (f.one.trans (word_val w 1 hw).symm)
  have regZero : t 0 = word w 0 := Fin.ext (f.zero.trans (word_val w 0 (by omega)).symm)
  have address : t 20 = word w a := by
    rw [cursor]
    exact Fin.ext (h.cursor.trans (word_val w a (by dsimp [a]; omega)).symm)
  have fit : a+recordRegs.length < 2^w := by change dst+12*i+12 < 2^w; omega
  obtain ⟨fs,push,cost'⟩ := pushWords_runs pub macros recordRegs t m a address regOne fit (by decide)
  rw [recordRegs_map t bit regZero regOne digit] at push
  have mem : m = putWords original dst (recordPrefix w xs i) := funext fun j => Fin.ext (congrFun h.memory j)
  have updated : putWords m a ((literalRecord bit).map (fun b => word w b.toNat)) =
      putWords original dst (recordPrefix w xs (i+1)) := by
    rw [prefix_succ xs hi, putWords_append, length_prefix xs hi.le, ← mem]
  rw [updated] at push
  refine ⟨_,_,_,readRun.seq push,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append .., cost']
    change traceCost es + 25 ≤ read.slots + 25
    omega
  · have keep (j : Reg) (hj : j ≠ 20) : (Function.update t 20 (word w (a+recordRegs.length)) j).val =
        (t j).val := congrArg Fin.val (Function.update_of_ne hj ..)
    refine ⟨⟨(keep 0 (by decide)).trans f.zero, (keep 1 (by decide)).trans f.one,
      (keep 3 (by decide)).trans f.source, (keep 4 (by decide)).trans f.length,
      (keep 7 (by decide)).trans f.saved, fun j hj hn => (keep j hn).trans (f.keep j hj hn)⟩,
      (keep 6 (by decide)).trans index,?_,rfl⟩
    change (Function.update t 20 (word w (a+recordRegs.length)) 20).val = dst+12*(i+1)
    rw [Function.update_self, word_val _ _ fit]
    change dst+12*i+12 = dst+12*(i+1)
    omega

/-- The fixed entry routine initializes the scan from the caller's three argument registers. -/
theorem setup_run (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) :
    BoundedRun pub macros setup s m setup.slots (At s m xs src dst 0) := by
  have one := Nat.one_lt_two_pow hw.ne'
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup, Code.block, Code.fixedSafe, Code.safeReadOnly, one]
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor
    all_goals try simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, readings, base, count]
    intro r hr hn
    have ne (j : Reg) (hj : ¬ Preserved j) : r ≠ j := fun e => hj (e ▸ hr)
    simp [readings, Function.update_of_ne, hn, ne 0 (by unfold Preserved; decide), ne 1 (by unfold Preserved; decide),
      ne 6 (by unfold Preserved; decide), ne 7 (by unfold Preserved; decide)]
  · simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat]
  · simpa (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords,
      readings] using dest
  · rfl

/-- The native writer emits the reverse-chronological external records and restores all
caller registers outside the six documented scratch registers. -/
theorem writer_runs (s : Bank w) (m : Memory w) (xs : List Bool) {src dst : ℕ}
    (hw : 0 < w) (base : (s 3).val = src) (count : (s 4).val = xs.length)
    (dest : (s 5).val = dst) (source : CompactWrite.Source m src xs)
    (separate : CompactWrite.Disjoint src xs.length dst (12*xs.length))
    (srcFit : src+xs.length ≤ 2^w) (dstFit : dst+12*xs.length < 2^w) :
    ∃ es t, Runs pub macros writer s m es t
      (putWords m dst ((externalRecords xs).map (fun b => word w b.toNat))) ∧
      traceCost es ≤ setup.slots + (step.slots+1)*xs.length + 2 ∧
      ∀ r, Preserved r → t r = s r := by
  obtain ⟨es,u,mu,r,ct,h⟩ := setup_run (pub := pub) (macros := macros) s m xs hw base count dest
  let I := At s m xs src dst
  have loop := run_counted_loop pub macros 6 4 step xs.length step.slots I
    (fun _ _ f => ⟨f.index, f.length⟩)
    (fun i hi _ _ f => step_run f hi separate srcFit dstFit (source _ (by omega)))
    0 (Nat.zero_le _) u mu h
  obtain ⟨fs,t,mt,loop,cost,final⟩ := loop
  let result := Function.update t 20 (t 7)
  have last : Runs pub macros (.copy 20 7) t mt [tick w] result mt := Runs.localStep _ rfl rfl
  have image : mt = putWords m dst ((externalRecords xs).map (fun b => word w b.toNat)) := by
    have all : recordPrefix w xs xs.length = (externalRecords xs).map (fun b => word w b.toNat) := by
      simp [recordPrefix, externalRecords, List.take_of_length_le (show xs.reverse.length ≤ xs.length by simp)]
    apply funext; intro j; apply Fin.ext
    change (NatState.ofWords t mt).mem j = readings (putWords m dst _) j
    rw [← all]
    exact congrFun final.memory j
  rw [← image]
  refine ⟨_,result,r.seq (loop.seq last),?_,?_⟩
  · simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ _
    rw [Nat.sub_zero, Nat.mul_comm xs.length] at cost
    omega
  · intro j hj
    by_cases he : j = 20
    · subst j
      exact (Function.update_self ..).trans (Fin.ext final.saved)
    · exact (Function.update_of_ne he ..).trans (Fin.ext (final.keep j hj he))

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactBatchRow
section
/-! # Reading and executing one packed cell-preparation task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Actual seed writes establish all payload bits in scratch memory and retain the suffix. -/
theorem Task.source_after_seed (t : Task) (m : Memory w) (hw : 0 < w) (input : t.Input m) :
    CompactWrite.Source (t.seed m) t.scratch t.payload := by
  intro j hj
  let bs := CompactMachine.externalRecords t.external
  let digits := bs.map (fun b => DiagonalResidueRAM.word w b.toNat)
  have len : digits.length = bs.length := List.length_map ..
  change j < (bs ++ t.suffix).length at hj
  change (putWords m t.scratch digits (t.scratch+j)).val = (bs++t.suffix)[j].toNat
  by_cases left : j < bs.length
  · let p : Fin digits.length := ⟨j,len ▸ left⟩
    have h := putWords_read m t.scratch digits p
    change putWords m t.scratch digits (t.scratch+j) = digits[j] at h
    rw [h, List.getElem_append_left left]
    simp only [digits, List.getElem_map]
    apply DiagonalResidueRAM.word_val
    have hh := Nat.one_lt_two_pow hw.ne'
    have hbit := (bs[j]).toNat_le
    omega
  · have le : bs.length ≤ j := by omega
    have pos : j-bs.length < t.suffix.length := by simp only [List.length_append] at hj; omega
    rw [putWords_outside m t.scratch (t.scratch+j) digits (Or.inr (by omega)), List.getElem_append_right le]
    have h := input.2 _ pos
    have hlen : bs.length = 12*t.external.length := CompactMachine.length_externalRecords _
    rwa [show t.scratch+12*t.external.length+(j-bs.length) = t.scratch+j by omega] at h

private theorem kept {table count i : ℕ} {s m es t mt} {c : Code} (r : Runs pub macros c s m es t mt)
    (h : Ready table count i s)
    (h39 : c.keeps 39 = true) (h2 : c.keeps 2 = true) (h32 : c.keeps 32 = true)
    (h33 : c.keeps 33 = true) (h34 : c.keeps 34 = true) (h35 : c.keeps 35 = true) :
    Ready table count i t := by
  simpa only [Ready,r.keepsReg h39,r.keepsReg h2,r.keepsReg h32,r.keepsReg h33,
    r.keepsReg h34,r.keepsReg h35] using h

private theorem fetch_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready table count i s) (row : a.Stored m table i)
    (fits : table+5*count ≤ 2^w) (hi : i < count) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧ Ready table count i t ∧
      (t 3).val = a.extBase ∧ (t 4).val = a.external.length ∧ (t 5).val = a.scratch ∧
      (t 37).val = a.payload.length ∧ (t 38).val = a.dest := by
  have control := ready
  obtain ⟨one,_,base,_,ix,stride⟩ := control
  change readings s 39 = 1 at one
  change readings s 32 = table at base
  change readings s 34 = i at ix
  change readings s 35 = 5 at stride
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits,addressOp,base,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,eq⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨h0,h1,h2,h3,h4⟩ := row
  refine ⟨es,t,r,c,kept r ready (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),?_⟩
  change readings t 3 = _ ∧ readings t 4 = _ ∧ readings t 5 = _ ∧ readings t 37 = _ ∧ readings t 38 = _
  rw [eq]
  simp (config := {decide := true}) [fetch, Code.block, Code.evalNat, addressOp,base,ix,stride,one]
  exact ⟨h0,h1,h2,h3,h4⟩

private theorem move_run (s : Bank w) (m : Memory w) :
    ∃ t, Runs pub macros move s m [tick w,tick w,tick w] t m ∧ t 3=s 5 ∧ t 4=s 37 ∧ t 5=s 38 := by
  let a := Function.update s 3 (s 5)
  let b := Function.update a 4 (a 37)
  let c := Function.update b 5 (b 38)
  have h : Runs pub macros (.copy 3 5) s m [tick w] a m := .localStep m rfl rfl
  have j : Runs pub macros (.copy 4 37) a m [tick w] b m := .localStep m rfl rfl
  have k : Runs pub macros (.copy 5 38) b m [tick w] c m := .localStep m rfl rfl
  exact ⟨_,h.seq (j.seq k),by simp (config := {decide := true}) [c,b,a]⟩

/-- The actual table read and two writers complete one task, preserve the high control
registers, and advance the loop cursor. The bound charges the seed and payload lengths separately. -/
theorem body_run {table count i : ℕ} (a : Task) (s : Bank w) (m : Memory w) (hw : 0 < w)
    (ready : Ready table count i s) (hi : i < count) (room : table+5*count ≤ 2^w)
    (row : a.Stored m table i) (input : a.Input m) (fit : a.Fits w) :
    ∃ es u, Runs pub macros body s m es u (a.write m) ∧ traceCost es ≤ a.cost ∧ Ready table count (i+1) u := by
  obtain ⟨xs,x,fr,fc,hx,x3,x4,x5,x37,x38⟩ := fetch_run (pub := pub) (macros := macros) a s m ready row room hi
  obtain ⟨ys,y,seed,sc,_⟩ := ExternalSeed.writer_runs (pub := pub) (macros := macros)
    x m a.external hw x3 x4 x5 input.1 fit.extSeparate fit.ext fit.prefixFit
  have hy : Ready table count i y :=
    kept seed hx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨z,mv,z3,z4,z5⟩ := move_run (pub := pub) (macros := macros) y (a.seed m)
  have hz := kept mv hy (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k (j : Reg) (hj : ExternalSeed.writer.keeps j = true) : y j = x j := seed.keepsReg hj
  have bs : (z 3).val = a.scratch := (congrArg Fin.val (z3.trans (k 5 (by decide)))).trans x5
  have bl : (z 4).val = a.payload.length := (congrArg Fin.val (z4.trans (k 37 (by decide)))).trans x37
  have bd : (z 5).val = a.dest := (congrArg Fin.val (z5.trans (k 38 (by decide)))).trans x38
  obtain ⟨zs,v,pack,pc⟩ := CompactWrite.writer_runs (pub := pub) (macros := macros) z (a.seed m)
    a.payload hw hz.2.1 bs bl bd (a.source_after_seed m hw input) fit.packSeparate fit.scratch fit.dest
  have hv := kept pack hz (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let u := Function.update v 34 (BinaryOp.add.eval (v 34) (v 39))
  have inc : Runs pub macros (.binary .add 34 34 39) v (a.write m) [tick w] u (a.write m) := .localStep _ rfl rfl
  refine ⟨_,u,fr.seq (seed.seq (mv.seq (pack.seq inc))),?_,?_⟩
  · simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    change _ + (_ + (3+(_+1))) ≤ a.cost
    unfold Task.cost
    change _ ≤ _ + 3 + _ + _ + 2 + 1
    omega
  · obtain ⟨one,width,base,size,index,stride⟩ := hv
    have bound := size.symm.trans_lt (v 33).isLt
    simp (config := {decide := true}) [Ready,u,BinaryOp.eval,Fin.val_add,one,width,base,size,index,
      stride,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactBatchScan
section
/-! # Native batch scan over all compact cell inputs

The scan executes one physical seed writer and one physical packer per cell. Its tick
allowance sums the actual per-row payload and external lengths, including the loop guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {table count : ℕ}

private theorem setup_run (s : Bank w) (m : Memory w) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready table count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change 1 < 2^w ∧ 0 < 2^w ∧ 5 < 2^w
    exact ⟨by omega, Nat.two_pow_pos _, five⟩
  obtain ⟨es,t,r,c,he⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 39 = 1 ∧ readings t 2 = w ∧ readings t 32 = table ∧
    readings t 33 = count ∧ readings t 34 = 0 ∧ readings t 35 = 5
  rw [he]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,base,len]

private theorem loop_run (m : Memory w) (tasks : ℕ → Task) (hw : 0 < w)
    (space : table+5*count ≤ 2^w) (rows : ∀ i < count,
      (tasks i).Stored (written m tasks i) table i ∧ (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (h : Ready table count i s) :
    ∃ es t, Runs pub macros (.whileLt 34 33 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, ((tasks j).cost+1))+1 ∧ Ready table count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 34 < s 33 := show ¬ (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; omega
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega,h⟩
  · have lt : i < count := by omega
    have guard : s 34 < s 33 := show (s 34).val < (s 33).val by rw [h.2.2.2.1,h.2.2.2.2.1]; exact lt
    obtain ⟨stored,input,fit⟩ := rows i lt
    obtain ⟨xs,u,first,c₁,ready⟩ := body_run (pub := pub) (macros := macros)
      (tasks i) s (written m tasks i) hw h lt space stored input fit
    obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows (i+1) lt u ready
    refine ⟨_,t,Runs.whileStep guard first rest,?_,done⟩
    change 1+traceCost (xs++ys) ≤ _
    rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..,
      Finset.sum_eq_sum_Ico_succ_bot lt]
    omega
termination_by count-i

/-- Execute all public descriptor rows, producing the exact accumulated word memory and
paying the sum of the actual task lengths. The team index and public frame are not needed
by this preparation phase. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (five : 5 < 2^w)
    (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) table i ∧
      (tasks i).Input (written m tasks i) ∧ (tasks i).Fits w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots+(∑ i ∈ range count, ((tasks i).cost+1))+1 ∧ Ready table count count t := by
  have hw : 0 < w := by
    cases w with
    | zero => contradiction
    | succ w => exact Nat.succ_pos _
  obtain ⟨xs,u,first,c₁,ready⟩ := setup_run (pub := pub) (macros := macros) s m five width base len
  obtain ⟨ys,t,rest,c₂,done⟩ := loop_run m tasks hw space rows 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,done⟩
  rw [show traceCost (xs++ys) = traceCost xs + traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at c₂
  omega

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end
