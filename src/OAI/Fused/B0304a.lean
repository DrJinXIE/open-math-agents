-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0283x0
import OAI.Fused.B0289
import OAI.Fused.B0233x2
import OAI.Computability.BorderVNP.TransmissionSiteLiteral
import OAI.Fused.B0076x4
import OAI.Fused.B0288

-- SOURCE OAI.Computability.BorderVNP.GeometryOutputTable
section
/-! # Native output of a typed geometry table

After the shared gate program has populated its valuation bank, the compiled
reference directory supplies the operands of the guard and the gather. A
valid frame returns its output words and a false validity flag rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM

variable {o b w u v : ℕ}

/-- Exact number of temporary one-word bits written for the complete geometry output. -/
theorem chunks_flatten_length {σ : Type*} (t : Table σ o b) (x : σ → Bool) :
    (chunks t x).flatten.length = o*b := by
  rw [List.length_flatten,
    List.map_eq_replicate_iff.mpr (chunk_width t x), List.sum_replicate_nat, chunks_length]

private theorem base_le_address {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    base ≤ address base r := by
  cases r with
  | const b => simp [address]
  | var i => cases i <;> simp [address] <;> omega
  | gate i => simp [address,gateBase]; omega

/-- Each gathered output is a constant, input or gate inside the shared valuation bank. -/
theorem outputPairs_address_range (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    base ≤ p.1 ∧ p.1 < gateBase base u v + t.size := by
  refine ⟨?_,outputPairs_address_lt base t x p hp⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact base_le_address base r

/-- A valid typed table returns the specified packed words after exactly the native output
tick count. Either ordering of the temporary buffer and the valuation bank is allowed. -/
theorem table_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (count : l.count = o) (width : l.width = b)
    (fit : l.Fits w) (loaded : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w)
    (disjoint : l.temp+o*b ≤ base ∨ gateBase base u v + t.size ≤ l.temp)
    (valid : validBit t (Sum.elim x y) = true) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l (chunks t (Sum.elim x y))) := by
  obtain ⟨ref,bit,src⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [valid] at bit
  refine code_runs pub mac s m l (address base t.valid) (outputPairs base t _) (chunks t _) fit loaded hb
    ((address_lt base t.valid).trans_le bound) ref bit src ?_ (outputPairs_bits ..)
    ((chunks_length ..).trans count.symm) (fun bs h => (chunk_width t _ bs h).trans width.symm)
  intro p hp
  obtain ⟨lo,hi⟩ := outputPairs_address_range base t _ p hp
  rw [count,width]
  exact disjoint.elim (fun h => .inr (h.trans lo)) (fun h => .inl (hi.trans_le h))

/-- If the typed validity reference evaluates to false, the native output interpreter
rejects before either write loop. This holds for every event trace and final state. -/
theorem table_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (fit : l.Fits w) (loaded : l.loaded pub m)
    (hb : (pub 0).val+108 < 2^w) (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w) (invalid : validBit t (Sum.elim x y) = false)
    {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨ref,bit,_⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [invalid] at bit
  have hr := fit.refsEnd
  exact invalid_no_run pub mac s m l (address base t.valid) loaded hb (by omega)
    ((address_lt base t.valid).trans_le bound) ref bit

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryOutputStaged
section
/-! # Complete native geometry frame evaluation

A single literal packet supplies the gate table, input addresses and all output
references. The machine evaluates the shared table once, checks its validity
wire, and packs every selected word. Geometry inputs are public, so the
returning execution is unique even on arbitrary ambient choice tapes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {w u o b : ℕ}

/-- Count the words encoding the header, program, input list, and output directory. -/
def packetCount (u k o b : ℕ) : ℕ := 6+3*k+u+(o*b+1)

/-- The whole geometry stage on the ordinary native ISA. -/
def staged : Code := .seq GeometryAdvicePrepare.stage code

/-- Exact cost including unpacking, shared gate evaluation, and output scatter. -/
def stagedTicks (w u k o b : ℕ) : ℕ :=
  GeometryAdvicePrepare.stageTicks u k (packetCount u k o b) w + ticks o b

/-- The instruction bound charges each literal bit, gate, query bit and output bit. -/
theorem stagedTicks_le (w u k o b : ℕ) : stagedTicks w u k o b ≤
    8*packetCount u k o b*(w+1) + 7*u + 14*k + 15*o*(b+1) + 97 := by
  have hp := DiagonalTallyBits.ticks_le (packetCount u k o b) w
  have hs := ticks_le o b
  unfold stagedTicks GeometryAdvicePrepare.stageTicks GeometryAdvicePrepare.prepareTicks
  omega

/-- The concrete placements used by the two stages. -/
structure Placement (pub : Arg → Word w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) : Prop where
  /-- All input and program bytes fit the staging layout. -/
  input : GeometryAdvicePrepare.Layout base start dense src t.size w (packetCount u t.size o b)
  /-- Output packing uses a bounded and disjoint workspace. -/
  output : l.Fits w
  /-- One result word for each requested output. -/
  count : l.count = o
  /-- The declared word width is the geometry pin width. -/
  width : l.width = b
  /-- The output references follow the ordinary gate and input packet. -/
  directory : l.refs = start+(6+3*t.size+u)
  /-- The temporary gather cannot overwrite any output source. -/
  temporary : l.temp+o*b ≤ base ∨ gateBase base u 0+t.size ≤ l.temp
  /-- The complete geometry header fits in physical address space. -/
  frameFit : (pub 0).val+108 < 2^w
  /-- Each output header field survives packet materialization and gate evaluation. -/
  frameOutside : ∀ i, 104 ≤ i → i ≤ 108 →
    ((pub 0).val+i < base ∨ gateBase base u 0+t.size ≤ (pub 0).val+i) ∧
    ((pub 0).val+i < start ∨ start+packetCount u t.size o b ≤ (pub 0).val+i)

/-- The packed gate and output advice and the input query exist at real memory addresses. -/
structure Input (pub : Arg → Word w) (m : Memory w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The first packer reads its four true frame words. -/
  packFrame : GeometryAdvicePrepare.frame98 pub m dense start (packetCount u t.size o b)
  /-- The output processor reads its five true frame words. -/
  outputFrame : l.loaded pub m
  /-- The delivered literal packet holds the gate records and the appended output directory. -/
  bits : DiagonalTallyBits.WordsAt m dense
    ((payload w base start t.circuit src ++ referenceWords w base t).map BurstRAM.wordBits)
  /-- The indirect input list points to the actual query bits. -/
  sources : ∀ i, m (src i) = wordBit w (x i)

/-- The complete output array and all memory outside the four writable intervals. -/
structure Result (m mz : Memory w) (l : Layout) (base start : ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- Packed word values agree with the original high-to-low geometry bit numbering. -/
  words : ∀ i : Fin o, mz (l.dest+i.val) =
    word w (ParseBatchSort.value fun j => (t.bit i j).read id (Sum.elim x Fin.elim0)
      (t.program.run (Sum.elim x Fin.elim0)))
  /-- Valuations, packet words, gather bits and packed outputs are the sole mutable regions. -/
  outside : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
    (a < start ∨ start+packetCount u t.size o b ≤ a) →
    (a < l.temp ∨ l.temp+o*b ≤ a) → (a < l.dest ∨ l.dest+o ≤ a) → mz a = m a

private theorem stage_inputs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    ∃ z mz, Exact pub mac GeometryAdvicePrepare.stage s m []
      (GeometryAdvicePrepare.stageTicks u t.size (packetCount u t.size o b) w) z mz ∧
      l.loaded pub mz ∧ Words mz l.refs (referenceWords w base t) ∧
      Knows base x Fin.elim0 (t.program.run (Sum.elim x Fin.elim0)) mz ∧
      ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
  obtain ⟨z,mz,r,_,_,known,packet,keep⟩ := GeometryAdvicePrepare.stage_runs pub mac s m base start dense src
    t.circuit x (referenceWords w base t)
    (by simpa [packetCount] using L.input) (by have := L.frameFit; omega)
    (by simpa [packetCount] using h.packFrame) h.bits h.sources
  have keep' : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
    simpa only [packetCount,referenceWords_length] using keep
  have field (i : ℕ) (lo : 104 ≤ i) (hi : i ≤ 108) : mz ((pub 0).val+i) = m ((pub 0).val+i) :=
    keep' _ (L.frameOutside i lo hi).1 (L.frameOutside i lo hi).2
  refine ⟨z,mz,by simpa only [packetCount,referenceWords_length] using r,?_,?_,known,keep'⟩
  · unfold Layout.loaded
    simp only [field 104 (by decide) (by decide),field 105 (by decide) (by decide),
      field 106 (by decide) (by decide),field 107 (by decide) (by decide),field 108 (by decide) (by decide)]
    exact h.outputFrame
  · simpa only [L.directory,payload_length] using (Words.append packet).2

/-- All geometrical words are obtained by native execution of the staged literal reader,
with no choices and a single gate scan for all result coordinates. -/
theorem staged_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (valid : validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ z mz, Exact pub mac staged s m [] (stagedTicks w u t.size o b) z mz ∧ Result m mz l base start t x := by
  obtain ⟨a,ma,pre,frame,refs,knows,keep⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  obtain ⟨z,run⟩ := table_runs pub mac a ma l base t x Fin.elim0 L.count L.width L.output frame
    L.frameFit refs knows fit L.temporary valid
  let ys := chunks t (Sum.elim x Fin.elim0)
  refine ⟨z,resultMemory ma l ys,?_,?_⟩
  · simpa only [staged,stagedTicks,L.count,L.width,List.nil_append] using pre.seq run
  · constructor
    · intro i
      exact (resultMemory_word ma l ys ⟨i.val,by simp [ys]⟩).trans
        (congrArg (word w) (chunk_value t _ i))
    · intro j hv hp ht hd
      exact (resultMemory_outside ma l ys j (by simpa [ys] using hd)
        (by simpa only [ys,chunks_flatten_length] using ht)).trans (keep j hv hp)

/-- A false validity bit admits no execution through the complete geometry stage.
The shared gate evaluator consumes zero private guesses on its unique returning path. -/
theorem staged_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (invalid : validBit t (Sum.elim x Fin.elim0) = false) {es z mz} :
    ¬ Runs pub mac staged s m es z mz := by
  obtain ⟨a,ma,⟨ds,pre,tr⟩,frame,refs,knows,_⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  intro r
  cases r with
  | atom atomic => cases atomic
  | seq first rest =>
    rename_i ds' z' m' fs
    obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := GeometryAdvicePrepare.stage) (by decide) pre first
      (tail := ds'.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact table_invalid_no_run pub mac _ _ l base t x Fin.elim0 L.output frame
      L.frameFit refs knows fit invalid rest

set_option maxRecDepth 4000 in
/-- On a valid packet, native execution accepts exactly the unique chronological
trace supplied by the returning no-choice path, including the previous value of each store. -/
theorem staged_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz n} (r : Runs pub mac staged s m es z mz) (tr : TraceOK es [] n)
    (tape : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some fs ↔
      fs = es ∧ tape = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := staged) (by decide)]
  constructor
  · rintro ⟨⟨_,_,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := unique_returns (c := staged) (by decide) r run
      (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨z,mz,r⟩,rfl⟩

/-- A native accepting event stream exists exactly when the circuit's validity
output is true, with all circuit inputs supplied by the shared placement. -/
theorem staged_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    (∃ tape es, TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some es) ↔
      validBit t (Sum.elim x Fin.elim0) = true := by
  constructor
  · rintro ⟨_,_,he⟩
    obtain ⟨⟨_,_,run⟩,_⟩ := (Code.execute_iff_runs (c := staged) (by decide)).mp he
    cases hflag : validBit t (Sum.elim x Fin.elim0) with
    | false => exact (staged_invalid_no_run pub mac s m l base start dense src t x L h hflag run).elim
    | true => rfl
  · intro hflag
    obtain ⟨_,_,⟨es,run,_⟩,_⟩ := staged_runs pub mac s m l base start dense src t x L h hflag
    exact ⟨_,es,run.execute⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceCharge
section
/-! # Accounting for the actual geometry packet and its native instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding GeometryAdvice
open TeamScales TeamContraction

/-- Packed word count: six operands, three words per gate, query addresses, the
validity reference, and one address per output bit. -/
def packetWords (k u o b : ℕ) := 6+3*k+u+(o*b+1)

/-- The serialized packet length in the actual literal bit representation. -/
theorem bits_length {u o b W : ℕ} (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (serialized (DiagonalResidueRAM.payload W base start t.circuit src ++
        GeometryOutput.referenceWords W base t)).length = packetWords t.size u o b*W := by
  simp [serialized_length,DiagonalResidueRAM.payload_length,packetWords]

/-- The combined native charge of literal-stripe reads, packet staging and output gathering. -/
def ticks (k u o b W : ℕ) :=
  beginStripe.slots + packetWords k u o b*W*(copyStripeBit.slots+1)+1 +
    GeometryAdvicePrepare.stageTicks u k (packetWords k u o b) W + GeometryOutput.ticks o b

/-- The live interpreter's cost, including serialization, is linear in the
number of wires times the machine word width. The upper bound permits the
four-gate AND/NOT expansion of each geometry frame gate. -/
theorem charge_le {g k u o b W : ℕ} (hk : k ≤ 4*g) (hb : 1 ≤ b) :
    ticks k u o b W + packetWords k u o b*W ≤ 3072*(g+u+o*b+1)*(W+1) := by
  let words := packetWords k u o b
  have hs := GeometryAdvicePrepare.stageTicks_le u k words W
  have ho := GeometryOutput.ticks_le o b
  have hinit : beginStripe.slots ≤ 100 := by decide
  have hbit : copyStripeBit.slots+1 = 10 := by decide
  have hrow : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have hwords : words ≤ 12*(g+u+o*b+1) := by unfold words packetWords; omega
  have charge : ticks k u o b W + words*W ≤ 256*words*(W+1) := by
    unfold ticks
    change beginStripe.slots + words*W*(copyStripeBit.slots+1)+1 +
      GeometryAdvicePrepare.stageTicks u k words W + GeometryOutput.ticks o b + words*W ≤ _
    rw [hbit]
    have hu : u ≤ words := by unfold words packetWords; omega
    have hk' : k ≤ words := by unfold words packetWords; omega
    have hob : o*b ≤ words := by unfold words packetWords; omega
    have seven : 7 ≤ words := by unfold words packetWords; omega
    nlinarith
  calc
    _ ≤ 256*words*(W+1) := charge
    _ ≤ 256*(12*(g+u+o*b+1))*(W+1) := by gcongr
    _ = _ := by ring

/-- Both compact indices used in the site prefix fit the rounded physical address width. -/
theorem indexWidths {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    1 ≤ logWidth r n ∧ Nat.clog 2 (n+1) ≤ logWidth r n ∧ Nat.clog 2 r ≤ logWidth r n := by
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  have hn' := Nat.le_mul_of_pos_right (2*n) hr
  have hr' := Nat.le_mul_of_pos_left r (by omega : 0 < 2*n)
  exact ⟨Nat.clog_pos (by decide) (by omega),
    Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ hr'⟩

/-- The actual program prefix, two input cuts, three startup fields, site metadata
and the separate residue-advice bit all lie in this initial interval. -/
theorem prefix_le (p : UniversalMachine.Program) (args regs W : ℕ) {r n : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) :
    entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤
      (UniversalMachine.programPrefix p).length + (args+regs+12)*W + 12*logWidth r n+16 := by
  obtain ⟨_,h₁,h₂⟩ := indexWidths hr hn
  unfold entryLiteral cutWidth setupWidth ProcessorSlots.prefixCapacity TeamContraction.Wires.frameWidth
  nlinarith

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceRate
section
/-! # Literal reserve and running time for the geometry advice

A fixed polynomial in the rounded address length can be absorbed in the
exponent gap between the input charge and the geometry clock. One eighth of
each literal suffices for its stripe, starting at one quarter. The processor
prefix and the private directory tail are both disjoint from this interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open Filter TeamScales VPVNP TeamContraction

/-- Number of reserved geometry bits per processor, with at least one position
so that the stripe reader's Euclidean division is always defined. -/
def stripeWidth (bits r : ℕ) := max 1 (bits ⌈/⌉ r)

/-- Every serialized bit has a processor and an offset in its stripe. -/
theorem stripe_capacity (bits : ℕ) {r : ℕ} (hr : 1 ≤ r) : bits ≤ r*stripeWidth bits r :=
  (ceilDiv_le_iff_le_mul hr).mp (le_max_right ..)

private theorem charge_bound {g k u o b W r n D E : ℕ} {A B σ : ℝ} (hσ : 0 ≤ σ)
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hb : 1 ≤ b) (hk : k ≤ 4*g)
    (hsize : ((g+u+o*b : ℕ) : ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n : ℝ)^D)
    (hword : (W : ℝ) ≤ B*(logWidth r n : ℝ)^E) :
    ((ticks k u o b W + packetWords k u o b*W : ℕ) : ℝ) ≤
      r * (3072*(A+1)*(B+1)*(n:ℝ)^σ*(logWidth r n : ℝ)^(D+E)) := by
  let L : ℝ := logWidth r n
  let H := (r : ℝ)*(n:ℝ)^σ*L^D
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have hN : 1 ≤ (n:ℝ)^σ := Real.one_le_rpow (by exact_mod_cast hn) hσ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hN) (one_le_pow₀ hL)
  have hS : ((g+u+o*b+1 : ℕ) : ℝ) ≤ (A+1)*H := by
    have hs : ((g+u+o*b : ℕ) : ℝ) ≤ A*H := by simpa [H,L,mul_assoc] using hsize
    rw [Nat.cast_add_one,add_mul,one_mul]
    linarith
  have hW : ((W+1 : ℕ) : ℝ) ≤ (B+1)*L^E := by
    rw [Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add hword (one_le_pow₀ hL)
  have h := charge_le (W := W) (u := u) (o := o) hk hb
  calc
    _ ≤ (3072:ℝ)*((g+u+o*b+1:ℕ):ℝ)*((W+1:ℕ):ℝ) := by exact_mod_cast h
    _ ≤ (3072:ℝ)*((A+1)*H)*((B+1)*L^E) := by
      have nonneg := (Nat.cast_nonneg (g+u+o*b+1)).trans hS
      gcongr
    _ = _ := by simp only [H,L,pow_add]; ring

/-- One team-size exponent suffices for both native time and literal storage,
uniformly for all constants in the fixed polynomial bounds. The input bound uses
the original frame gate count, the query wires, and all output bits. The physical
processor startup uses the actual fixed program, register frame, metadata fields
and the independent residue-advice bit. -/
theorem eventually_fits_exponent (D E : ℕ) {σ γ α : ℝ} (hσ : 0 ≤ σ) (slack : σ < γ) (hα : γ < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n γ ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  let δ := (γ-σ)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hγ : 0 < γ := hσ.trans_lt slack
  obtain ⟨ω,hω,hlog⟩ := exists_polylog_budget (D+E+1) hδ
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  let C := (3072:ℝ)*(A+1)*(B+1)
  let M : ℝ := (UniversalMachine.programPrefix p).length + (args+regs+12:ℕ)*B + 12 + 16
  have clock := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : σ+δ<γ)
    hγ (by norm_num : (0:ℝ)<1) C
  have head := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : δ<γ)
    hγ (by norm_num : (0:ℝ)<1) M
  have room := Packing.eventually_le_rounded_width hα (by linarith) (by norm_num : (0:ℝ)<1) 16
  filter_upwards [hlog,clock,head,room,eventually_ge_atTop 1] with n logN clockN headN roomN hn
  simp only [one_mul] at clockN headN roomN
  intro r g k u o b W hr hrω hb hk hsize hword bits
  let L : ℝ := logWidth r n
  let powN := (n:ℝ)^δ
  let clockWidth := width n γ
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have oneN : 1 ≤ powN := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
  have logPow (i : ℕ) (hi : i ≤ D+E+1) : L^i ≤ powN :=
    (pow_le_pow_right₀ hL hi).trans (logN r hr hrω)
  have hcost : ticks k u o b W + bits ≤ r*clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    calc
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*L^(D+E)) :=
        charge_bound hσ hr hn hb hk hsize hword
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*powN) := by
        have hC : 0 ≤ C := by unfold C; positivity
        gcongr
        exact logPow _ (by omega)
      _ = (r:ℝ)*(C*(n:ℝ)^(σ+δ)) := by
        rw [mul_assoc C, ← Real.rpow_add npos]
      _ ≤ _ := mul_le_mul_of_nonneg_left clockN (by positivity)
  have hpre : entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤ clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hp := prefix_le p args regs W hr hn
    have hw := hword.trans (mul_le_mul_of_nonneg_left (logPow E (by omega)) hB)
    have hl : L ≤ powN := by simpa using logPow 1 (by omega)
    calc
      _ ≤ (((UniversalMachine.programPrefix p).length : ℝ) + (args+regs+12:ℕ)*(W:ℝ) + 12*L+16) := by
        dsimp only [L]
        exact_mod_cast hp
      _ ≤ (UniversalMachine.programPrefix p).length*powN + (args+regs+12:ℕ)*(B*powN) + 12*powN+16*powN := by
        gcongr
        · exact (le_mul_of_one_le_right (by positivity) oneN)
        · linarith
      _ = M*powN := by unfold M; ring
      _ ≤ _ := headN
  have hwpos : 1 ≤ clockWidth := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      (Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) hγ.le)
  have scale : 16*clockWidth ≤ literal α n := by
    have hf : (clockWidth:ℝ) ≤ (n:ℝ)^γ := Nat.floor_le (by positivity)
    exact_mod_cast ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 16)).trans roomN)
  have hs : stripeWidth bits r ≤ clockWidth := max_le hwpos ((ceilDiv_le_iff_le_mul hr).mpr (by omega))
  exact ⟨hcost,by omega,stripe_capacity bits hr,by omega,by omega⟩

/-- The previously used 0.93-to-0.95 rate follows by specializing the two exponents. -/
theorem eventually_fits (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 :=
  eventually_fits_exponent D E (by norm_num) (by norm_num) hα

/-- A 0.92 input exponent leaves a strictly smaller than 0.93 native running
time in Proposition 7.2(ii), including the physical packet. -/
theorem eventually_paper_clock (D E : ℕ) {α : ℝ} (hα : (93/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) := by
  obtain ⟨ω,hω,h⟩ := eventually_fits_exponent D E (σ:=92/100) (γ:=37/40) (by norm_num)
    (by norm_num) (lt_trans (by norm_num : (37/40:ℝ)<93/100) hα)
  refine ⟨ω,hω,fun A B hA hB => ?_⟩
  filter_upwards [h A B hA hB UniversalMachine.emptyProgram 0 0,eventually_ge_atTop 2] with n hn hn2
  intro r g k u o b W hr small hb hk size word
  have ct := (hn r g k u o b W hr small hb hk size word).1
  have floor : ((width n (37/40):ℕ):ℝ) ≤ (n:ℝ)^(37/40:ℝ) := Nat.floor_le (by positivity)
  have nr : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
  have rr : (0:ℝ) < r := by exact_mod_cast (by omega : 0<r)
  exact (by exact_mod_cast ct : ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) ≤
    (r:ℝ)*(width n (37/40):ℝ)).trans_lt (mul_lt_mul_of_pos_left
      (floor.trans_lt (Real.rpow_lt_rpow_of_exponent_lt nr (by norm_num))) rr)

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordAmplitude
section
/-! # Signed binomial-weight lookup for one padded field factor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def selectMode {L : ℕ} (m : Fin L) (a : Bool × Fin L) : Expr (Inputs L) :=
  let del := Expr.input (delPort m)
  .and (isMode m a.2) (.and (if a.1 then del else .not del)
    (.input (.inl (.inr (if a.1 then .inr a.2 else .inl a.2)))))

private theorem selectMode_eval {L : ℕ} (m : Fin L) (a : Bool × Fin L)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (selectMode m a).eval (pack A I J x) = decide ((packet x m).2.1.val = a.2.val ∧
      (packet x m).1 = a.1 ∧ a.2.val ∈ (if a.1 then J else I)) := by
  rcases a with ⟨d,k⟩
  cases d <;> simp only [selectMode, Expr.eval, Bool.false_eq_true, ite_true, ite_false, isMode_eval] <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] <;> simp [pack, delPort, packet]

private theorem entry_zero {σ K : Type*} [Fintype K] (z : K → ℤ) (sel : K → Expr σ)
    (b : ℕ) (g : Fin b → σ) (neg : Bool) (x : σ → Bool) (h : ∀ i, (sel i).eval x = false) :
    (Lookup.entry z sel b g neg).eval x = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [Lookup.entry, Expr.eval_disjoin_true] at ht
  obtain ⟨_, he, hh⟩ := ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  split_ifs at hh <;> simp [Expr.eval, h] at hh

private noncomputable def amplitudeExpr {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool) : Expr (Inputs L) :=
  let z (a : Bool × Fin L) := Padded.coefficient dual a.1 m a.2
  let pad := .and (.not (.input (delPort m))) (.and (Lookup.less _ (modePort m) 1)
      (Lookup.less _ (weightPort m) 1))
  Expr.mux (.input (.inl (.inl m))) (Lookup.entry z (selectMode m) _ (weightPort m) neg)
    (if neg then .const false else pad)

/-- The scalar of the field factor before the exterior and normal-order signs. -/
def amplitudeValue {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    if g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I) then
      signedGuess (Padded.coefficient dual g.1 m g.2.1.val) g.2.2.val else 0
  else if g = Padded.padding L then 1 else 0

private theorem signGuess_flag (z : ℤ) (n : ℕ) (neg : Bool) :
    flag (signedGuess z n) neg = decide ((if neg then z < 0 else 0 < z) ∧ n < z.natAbs) := by
  by_cases hn : n < z.natAbs <;> rcases lt_trichotomy z 0 with hz | rfl | hz <;> cases neg <;>
    simp [flag, signedGuess, *, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, not_lt_of_gt]

private theorem amplitudeExpr_eval {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (amplitudeExpr dual m neg).eval (pack A I J x) = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  let g := packet x m
  rw [amplitudeExpr, Expr.eval_mux]
  change (if decide (m.val ∈ A) then _ else _) = _
  by_cases hm : m.val ∈ A
  · simp only [hm, decide_true, ite_true, amplitudeValue]
    by_cases h : g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I)
    · let i : Bool × Fin L := (g.1, ⟨g.2.1.val, h.1⟩)
      have hi (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = decide (i = a) := by
        rw [selectMode_eval]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        change (g.2.1.val = a.2.val ∧ g.1 = a.1 ∧ _) ↔ _
        constructor
        · rintro ⟨hk,hd,_⟩
          exact Prod.ext hd (Fin.ext hk)
        · rintro rfl
          exact ⟨rfl,rfl,h.2⟩
      rw [ite_eq_left h, signGuess_flag, Lookup.entry_eval _ _ _ _ _ i hi]
      rfl
    · have hn (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = false := by
        rw [selectMode_eval, decide_eq_false_iff_not]
        rintro ⟨hk,hd,hs⟩
        exact h ⟨by rw [show g.2.1.val = a.2.val from hk]; exact a.2.isLt,
          by simpa only [g, hk, hd] using hs⟩
      rw [ite_eq_right h, entry_zero _ _ _ _ _ _ hn]
      cases neg <;> rfl
  · simp only [hm, decide_false, Bool.false_eq_true, ite_false, amplitudeValue]
    have hpad : g = Padded.padding L ↔ g.1 = false ∧ g.2.1.val < 1 ∧ g.2.2.val < 1 := by
      rcases g with ⟨v,k,u⟩
      change (v,k,u) = (false,0,0) ↔ _
      constructor
      · rintro h; cases h; simp
      · rintro ⟨hd,hk,hu⟩
        change k.val < 1 at hk
        change u.val < 1 at hu
        exact Prod.ext hd (Prod.ext (Fin.ext (by change k.val = 0; omega))
          (Fin.ext (by change u.val = 0; omega)))
    cases neg <;> simp only [ite_true, Bool.false_eq_true, ite_false, Expr.eval, Lookup.less_eval]
    · change ((!g.1) && (decide (g.2.1.val < 1) && decide (g.2.2.val < 1))) =
        flag (if g = Padded.padding L then 1 else 0) false
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [← hpad]
      split_ifs <;> simp_all [flag]
    · by_cases he : g = Padded.padding L <;> simp [flag, he, g] at *

/-- The pair of acceptance outputs for the signed binomial and the validity of the selected mode. -/
noncomputable def amplitude {L : ℕ} (dual : Bool) (m : Fin L) : Frame (Inputs L) Bool :=
  (Frame.initial id).step (amplitudeExpr dual m)

theorem amplitude_eval {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool)
    (neg : Bool) :
    (amplitude dual m).eval (pack A I J x) neg = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  simp only [amplitude, Frame.step_eval]
  rw [show (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x by ext; simp]
  exact amplitudeExpr_eval dual m neg A I J x

theorem amplitude_size {L : ℕ} (dual : Bool) (m : Fin L) :
    (amplitude dual m).size ≤ 100 * (L+1)^2 := by
  apply (Frame.step_size_le (Frame.initial id) (amplitudeExpr dual m) (50*(L+1)^2) ?_).trans
  · simp; omega
  intro neg
  have hs (a : Bool × Fin L) : (selectMode m a).size ≤ 6 * Padded.width L + 10 := by
    rcases a with ⟨d,k⟩
    have hk := isMode_size m k
    cases d <;> simp only [selectMode, Expr.size, ite_true, Bool.false_eq_true, ite_false] <;> omega
  have he := Lookup.entry_size (fun a : Bool × Fin L => Padded.coefficient dual a.1 m a.2)
    (selectMode m) _ (weightPort m) neg _ hs
  have h₁ := Lookup.less_size _ (modePort m) 1
  have h₂ := Lookup.less_size _ (weightPort m) 1
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at he
  cases neg <;> simp only [amplitudeExpr, Expr.mux, Expr.size, Bool.false_eq_true, ite_true, ite_false] <;>
    unfold Padded.width at * <;> nlinarith

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordFrame
section
/-!
# Boolean signed verifier for an entire fermionic word

The verifier receives a mask of derivative orders and two endpoint occupation masks.
Each row has a binary packet. Every unused row requires the canonical zero packet.
All local tests are polynomial-size Boolean circuits. Their products and the transitions
on the occupation masks are composed as shared gate fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open CoefficientFrame (times times_value times_size)

private def mismatch {L : ℕ} (k : Fin L) : Expr (Inputs L) :=
  let i := Expr.input (.inl (.inr (.inl k)))
  let j := Expr.input (.inl (.inr (.inr k)))
  Expr.mux i (.not j) j

private noncomputable def finish (L : ℕ) : Frame (Inputs L) Bool :=
  (Frame.initial id).step fun neg =>
    if neg then .const false else .not (Expr.disjoin (List.ofFn (mismatch (L := L))))

private theorem finish_value {L : ℕ} (A I J : Index L) (x : Witnesses L → Bool) :
    CoefficientFrame.value ((finish L).eval (pack A.val I.val J.val x)) = if J.val = I.val then 1 else 0 := by
  have hinput : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A.val I.val J.val x) =
      pack A.val I.val J.val x := by ext; simp
  have htest (k : Fin L) : (mismatch k).eval (pack A.val I.val J.val x) = decide ((k.val ∈ I.val) ≠ (k.val ∈ J.val)) := by
    by_cases hi : k.val ∈ I.val <;> by_cases hj : k.val ∈ J.val <;> simp [mismatch, Expr.eval, pack, *]
  have hdis : (Expr.disjoin (List.ofFn (mismatch (L := L)))).eval (pack A.val I.val J.val x) = decide (J.val ≠ I.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and, htest, decide_eq_true_eq]
    constructor
    · rintro ⟨k,hk⟩ he
      exact hk (by rw [he])
    · intro he
      by_contra! hn
      apply he
      ext j
      by_cases hj : j < L
      · exact iff_of_eq (hn ⟨j,hj⟩).symm
      · have hI : j ∉ I.val := fun h => hj (Finset.mem_range.mp (Finset.mem_powerset.mp I.property h))
        have hJ : j ∉ J.val := fun h => hj (Finset.mem_range.mp (Finset.mem_powerset.mp J.property h))
        simp [hI,hJ]
  simp only [CoefficientFrame.value, finish, Frame.step_eval, hinput, ite_true, Bool.false_eq_true,
    ite_false, Expr.eval, hdis, Bool.toNat_false, Nat.cast_zero, sub_zero]
  by_cases he : J.val = I.val <;> simp [he]

private theorem finish_size (L : ℕ) : (finish L).size ≤ 20 * (L+1) := by
  apply (Frame.step_size_le (Frame.initial id) _ (10*(L+1)) ?_).trans (by simp; omega)
  intro neg
  cases neg with
  | true => change 1 ≤ _; omega
  | false =>
    change (Expr.disjoin (List.ofFn (mismatch (L := L)))).size + 1 ≤ _
    have h := Expr.size_disjoin_le (List.ofFn (mismatch (L := L))) 9 (by
      intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp [mismatch, Expr.mux, Expr.size])
    rw [List.length_ofFn] at h
    omega

private noncomputable def build (dual : Bool) (L : ℕ) : List ℕ → Frame (Inputs L) Bool
  | [] => finish L
  | m :: ms => if h : m < L then
      times (times (phase ⟨m,h⟩ ms.toFinset) (amplitude dual ⟨m,h⟩))
        ((build dual L ms).subst (after ⟨m,h⟩))
    else build dual L ms

/-- The signed field-word verifier. All available derivative orders are scanned in order. -/
noncomputable def frame (dual : Bool) (L : ℕ) : Frame (Inputs L) Bool :=
  build dual L (List.range L)

private theorem value_flags (z : ℤ) (h : z = -1 ∨ z = 0 ∨ z = 1) :
    CoefficientFrame.value (flag z) = z := by rcases h with rfl | rfl | rfl <;> rfl

private theorem sign_cases (n : ℕ) : (-1 : ℤ)^n = -1 ∨ (-1 : ℤ)^n = 1 := by
  rw [neg_one_pow_eq_ite]; split_ifs <;> simp

private theorem phase_cases {L : ℕ} (m : Fin L) (T A I J : Finset ℕ) (g : Padded.Packet L) :
    phaseValue m T A I J g = -1 ∨ phaseValue m T A I J g = 0 ∨ phaseValue m T A I J g = 1 := by
  unfold phaseValue insertionSign
  split_ifs <;> norm_num
  · rw [← pow_add]; exact sign_cases _
  · exact sign_cases _

private theorem amplitude_cases {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (g : Padded.Packet L) :
    amplitudeValue dual m A I J g = -1 ∨ amplitudeValue dual m A I J g = 0 ∨ amplitudeValue dual m A I J g = 1 := by
  unfold amplitudeValue
  split_ifs <;> first | exact signedGuess_values _ _ | norm_num

private theorem local_product {L : ℕ} (dual : Bool) (m : Fin L) (ms : List ℕ) (hn : ms.Nodup)
    (A I J : Finset ℕ) (g : Padded.Packet L) :
    phaseValue m ms.toFinset A I J g * amplitudeValue dual m A I J g =
      Padded.localWeight dual (decide (m.val ∈ A)) m (ms.filter (· ∈ A)).length g I J := by
  have hs : A.filter (· ∈ ms.toFinset) = (ms.filter (· ∈ A)).toFinset := by ext; simp [and_comm]
  have hl : remaining ms.toFinset A = (ms.filter (· ∈ A)).length :=
    (congrArg Finset.card hs).trans (List.toFinset_card_of_nodup (hn.filter _))
  by_cases hm : m.val ∈ A <;> simp [phaseValue, amplitudeValue, Padded.localWeight, hm, hl]

private def indexed {L : ℕ} (ms : List ℕ) (h : ∀ m ∈ ms, m < L) (x : Witnesses L → Bool)
    (i : Fin ms.length) : Padded.Packet L := packet x ⟨ms[i], h _ (List.getElem_mem ..)⟩

private theorem build_eval {L : ℕ} (dual : Bool) (ms : List ℕ) (hn : ms.Nodup)
    (h : ∀ m ∈ ms, m < L) (A I J : Index L) (x : Witnesses L → Bool) :
    CoefficientFrame.value ((build dual L ms).eval (pack A.val I.val J.val x)) =
      Padded.value dual A.val ms (indexed ms h x) I.val J.val := by
  induction ms generalizing I J with
  | nil => exact finish_value A I J x
  | cons m ms ih =>
    let j : Fin L := ⟨m,h m List.mem_cons_self⟩
    let g := packet x j
    let ij := Padded.next (decide (m ∈ A.val)) g I.val J.val
    have hs : ij.1 ⊆ I.val ∧ ij.2 ⊆ J.val := by
      dsimp only [ij, Padded.next]
      split_ifs <;> simp [Finset.erase_subset]
    let i' : Index L := ⟨ij.1, Finset.mem_powerset.mpr (hs.1.trans (Finset.mem_powerset.mp I.property))⟩
    let j' : Index L := ⟨ij.2, Finset.mem_powerset.mpr (hs.2.trans (Finset.mem_powerset.mp J.property))⟩
    have htail (a) (ha : a ∈ ms) := h a (List.mem_cons_of_mem _ ha)
    have hr := ih hn.of_cons htail i' j'
    rw [build, dite_eq_left j.isLt, times_value, times_value]
    have hsub : ((build dual L ms).subst (after j)).eval (pack A.val I.val J.val x) =
        (build dual L ms).eval (pack A.val i'.val j'.val x) := by
      funext b
      rw [Frame.subst_eval, after_eval]
    rw [hsub]
    rw [show (phase j ms.toFinset).eval (pack A.val I.val J.val x) =
        flag (phaseValue j ms.toFinset A.val I.val J.val g) from funext (phase_eval j _ A I J x)]
    rw [show (amplitude dual j).eval (pack A.val I.val J.val x) =
        flag (amplitudeValue dual j A.val I.val J.val g) from funext (amplitude_eval dual j _ _ _ x)]
    rw [value_flags _ (phase_cases ..), value_flags _ (amplitude_cases ..), local_product _ _ _ hn.of_cons]
    change _ * CoefficientFrame.value ((build dual L ms).eval (pack A.val i'.val j'.val x)) = _
    rw [hr]
    rfl

private theorem full_word {L : ℕ} (dual : Bool) (A : Index L) :
    Padded.word (L := L) dual A.val (List.range L) = if dual then dualWord A else derivativeWord A := by
  let row := (List.range L).filter (· ∈ A.val)
  have hs : row.toFinset = A.val := by
    ext i
    have hi (h : i ∈ A.val) := Finset.mem_range.mp (Finset.mem_powerset.mp A.property h)
    simpa [row] using hi
  have hr : row = A.val.sort := by
    rw [← hs]
    symm
    exact (List.toFinset_sort _ (List.nodup_range.filter _)).mpr
      (((List.sortedLT_range L).pairwise.imp (fun h => h.le)).filter _)
  cases dual <;> change row.map _ = _ <;> rw [hr] <;> rfl

/-- The fixed-width Boolean verifier sums to the actual operator entry in either flavor. -/
theorem frame_sum {L : ℕ} (dual : Bool) (A I J : Index L) :
    (∑ x : Witnesses L → Bool, CoefficientFrame.value ((frame dual L).eval (pack A.val I.val J.val x))) =
      let s := if dual then dualWord A else derivativeWord A
      ∑ p : ModePath L s.length, modeWeight s p I.val J.val := by
  let e := (packetEquiv L).trans ((finCongr (List.length_range (n := L)).symm).arrowCongr
    (Equiv.refl (Padded.Packet L)))
  let f (gs : Fin (List.range L).length → Padded.Packet L) := Padded.value dual A.val (List.range L) gs I.val J.val
  calc
    _ = ∑ gs, f gs := by
      apply Fintype.sum_equiv e
      intro x
      rw [frame, build_eval dual (List.range L) List.nodup_range (fun _ hm => List.mem_range.mp hm)]
      apply congrArg (fun p => f p)
      funext i
      simp [indexed, e, packetEquiv, Equiv.arrowCongr, packet]
      exact ⟨rfl,rfl,rfl⟩
    _ = _ := (Padded.value_sum dual A.val (List.range L) (fun _ hm => List.mem_range.mp hm) I.val J.val).trans
      (congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I.val J.val) (full_word dual A))

private theorem build_size (dual : Bool) (L : ℕ) (ms : List ℕ) :
    (build dual L ms).size ≤ 20 * (L+1) + ms.length * (450 * (L+1)^3) := by
  induction ms with
  | nil => simpa [build] using finish_size L
  | cons m ms ih =>
    rw [build]
    split_ifs with hm
    · let j : Fin L := ⟨m,hm⟩
      have ho := times_size (times (phase j ms.toFinset) (amplitude dual j)) ((build dual L ms).subst (after j))
      have hp := times_size (phase j ms.toFinset) (amplitude dual j)
      have ha := amplitude_size dual j
      have he := phase_size j ms.toFinset
      have hx := after_size j
      rw [Frame.subst_size] at ho
      simp only [Inputs, Masks, Witnesses, Fields, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, Padded.width] at hx
      simp only [List.length_cons, Nat.add_mul, one_mul]
      nlinarith
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      omega

/-- A single polynomial gate bound for all source and endpoint masks. -/
theorem frame_size (dual : Bool) (L : ℕ) : (frame dual L).size ≤ (L+2)^20 := by
  have h := build_size dual L (List.range L)
  rw [List.length_range] at h
  apply h.trans
  have h₂ : 2^9 ≤ (L+2)^9 := Nat.pow_le_pow_left (by omega) _
  have h₃ : (L+1)^4 ≤ (L+2)^4 := Nat.pow_le_pow_left (by omega) _
  have hd : (L+2)^13 ≤ (L+2)^20 := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ hd
  calc
    _ ≤ 470 * (L+1)^4 := by nlinarith
    _ ≤ (L+2)^9 * (L+2)^4 := Nat.mul_le_mul (by norm_num at h₂; omega) h₃
    _ = _ := by rw [← pow_add]

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingKernelFrame
section
/-!
# The signed Boolean verifier for each integral mode entry

The packed normally ordered word circuits, the signed scalar circuit and the bounded
occupation-state guesses together give the path descriptions required by Lemma 4.1.
The hidden variables are numbered as one Boolean word. Size and witness bounds hold for
every pair of mode cutoff and source weight, independently of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open CoefficientFrame (Query value query)
open scoped BigOperators

/-- Actual local verifier, with one numbered Boolean witness bank. -/
noncomputable def gates (marked : Bool) (L W : ℕ) : Frame (Query L W ⊕ Fin (width marked L W)) Bool :=
  (assemble marked W (WordFrame.frame true L) (WordFrame.frame false L)).subst
    (Frame.initial (Sum.map id (Fintype.equivFin (Hidden marked L W))))

/-- Lemma 4.1's signed path counts for the marked and bare modes, realized by Boolean circuits. -/
theorem gates_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ y : Fin (width marked L W) → Bool, value ((gates marked L W).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  let e : Hidden marked L W ≃ Fin (width marked L W) := Fintype.equivFin _
  let reindex := e.arrowCongr (Equiv.refl Bool)
  refine (reindex.sum_comp (fun y => value ((gates marked L W).eval (Sum.elim (query r A I J) y)))).symm.trans ?_
  refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_))
    (assemble_sum marked (WordFrame.frame true L) (WordFrame.frame false L) (WordFrame.frame_sum true) (WordFrame.frame_sum false) r A I J)
  apply congrArg value
  funext out
  rw [gates, Frame.subst_eval]
  congr 1
  funext j
  rw [Frame.initial_eval]
  cases j with
  | inl j => rfl
  | inr j => exact congrArg y (e.symm_apply_apply j)

/-- Polynomial number of shared Boolean gates, including all signs and binary multiplicities. -/
theorem gates_size (marked : Bool) (L W : ℕ) : (gates marked L W).size ≤ (L+W+2)^100 := by
  rw [gates, Frame.subst_size, Frame.initial_size, Nat.zero_add]
  exact assemble_size marked _ _ (WordFrame.frame_size true L) (WordFrame.frame_size false L)

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI
end
