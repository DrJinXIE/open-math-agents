-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
import OAI.Fused.B0208
import OAI.Fused.B0233x0
import OAI.Fused.B0135
import OAI.Fused.B0221
import OAI.Fused.B0222

-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMEvaluate
section
/-!
# Native evaluation of an advised bit circuit on a residue-entry query

The RAM fixes its code independently of every field, length and advice word.
Correctness includes arbitrary shared gate references and all gate-free outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Six native operand words for the selected bit verifier. -/
def frame (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Frame :=
  ⟨k,v,advice,base,address base c.output,u⟩

/-- Memory supplies the compiled gate records packed in consecutive words. -/
def hasAdvice (m : Memory w) (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) : Prop :=
  let data := adviceData (w := w) (List.ofFn (rows base c.program))
  ∀ i : Fin data.length, m (advice+i.val) = data[i.val]

/-- Each of the six operands and the compiled advice fit, so the gate reader
reaches the designated value after the two complete loops. Its count of ordinary
instructions is exact for each private tape, independently of its bits. -/
theorem evaluate_stores_preserves (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz ∧
      ∀ a, a < base+2+u ∨ gateBase base u v+k ≤ a → mz a = m a := by
  let d := frame base advice c
  let bs := List.ofFn y
  let rs := List.ofFn (rows base c.program)
  let start := base + 2 + u
  let dest := gateBase base u v
  have hspace : dest + k ≤ advice := hf.1
  have hlimit : advice + 3*k < 2^w := hf.2
  have hword : 1 < 2^w := by dsimp only [dest,gateBase] at hspace; omega
  let e := effect false s m setup
  obtain ⟨hstable,hcursor,hcounter,hmem,htrace⟩ := setup_effect d s m hs
  have hsetup : Exact pub macros setup s m [] 6 e.bank m :=
    ⟨e.trace, by simpa only [hmem] using setup_runs pub macros s m, htrace⟩
  obtain ⟨t,hrguess,ht,hc⟩ := guess_loop pub macros d bs e.bank m 0 start hstable hcounter hcursor
    (by simp [d,frame,bs]) (by dsimp only [d,frame,dest,gateBase] at *; omega)
    (by simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)
  let mt := putBits m start bs
  let t₁ := Function.update t (41 : Reg) (t 39)
  let t₂ := Function.update t₁ (42 : Reg) (t₁ 34)
  have cp₁ : Exact pub macros (.copy 41 39) t mt [] 1 t₁ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have cp₂ : Exact pub macros (.copy 42 34) t₁ mt [] 1 t₂ mt :=
    ⟨_, Runs.localStep mt rfl rfl, by simp [TraceOK,tick]⟩
  have ht₂ : d.stable t₂ := by
    rcases ht with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
    simp [Frame.stable, Frame.loaded, t₂, t₁, Function.update,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  have hi₂ : t₂ 41 = word w 0 := by simp [t₂,t₁,Function.update,ht.2.2]
  have hc₂ : t₂ 40 = word w dest := by simpa [t₂,t₁,Function.update,dest,gateBase,start,bs] using hc
  have hp₂ : t₂ 42 = word w advice := by simpa [t₂,t₁,Function.update] using (show t 34 = word w advice from ht.1.2.2.1)
  have hrows : loadedRows mt advice rs := by
    apply loadedRows_congr _ _ (fun j hj => putBits_outside m start bs j (Or.inr (by
      simp [bs,start]; dsimp only [dest,gateBase] at hspace; omega)))
    apply loadedRows_of_packed m advice rs ha
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have h := rows_addresses base c.program i
    change _ < dest+k ∧ _ < dest+k at h
    exact ⟨h.1.trans_le (by omega),h.2.trans_le (by omega)⟩
  obtain ⟨z,hgate,hz⟩ := gate_loop pub macros d rs t₂ mt 0 dest advice ht₂ hi₂ hc₂ hp₂
    (by simp [rs,d,frame]) (by dsimp only [d,frame]; omega) (by simpa [rs] using hspace)
    (by simpa [rs] using hlimit) hrows
  let mz := putRows mt dest rs
  let z' := Function.update z (42 : Reg) (mz (z 36).val)
  have hload : Exact pub macros (.load 42 36) z mz [] 1 z' mz :=
    ⟨_,Runs.load pub macros _ _ z mz,by simp [TraceOK]⟩
  have full := hsetup.seq (hrguess.seq (cp₁.seq (cp₂.seq (hgate.seq hload))))
  refine ⟨z',mz,?_,?_,?_,?_,?_⟩
  · convert full using 1 <;> simp [evaluate,Code.block,bs,rs]
    omega
  · have houtput := read_output hword (putBits_knows m base x y hx) c
    have haddr := address_lt base c.output
    have hreg : z 36 = word w (address base c.output) := hz.1.2.2.2.2.1
    rw [show z' 42 = mz (z 36).val by simp [z'], hreg, word_val _ _ (by change _ < dest+k at haddr; omega)]
    exact (congrFun (putRows_typed mt base c.program) _).trans houtput
  · simp [z',hz.2.1]
  · change Knows base x y _ (putRows mt (gateBase base u v) (List.ofFn (rows base c.program)))
    rw [putRows_typed]
    exact executeGates_correct hword (putBits_knows m base x y hx) c.program

  · intro a ha
    change putRows mt dest rs a = m a
    rw [putRows_outside mt dest rs a (by simp [dest,rs,gateBase] at *; omega)]
    exact putBits_outside m start bs a (by simp [start,bs,gateBase] at *; omega)

/-- Normal execution materializes every shared input and output wire, including
those read by a subsequent multi-output decoder. -/
theorem evaluate_stores (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 ∧
      Knows base x y (c.program.run (Sum.elim x y)) mz := by
  obtain ⟨z,mz,r,b,one,values,_⟩ := evaluate_stores_preserves pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,r,b,one,values⟩

/-- Normal evaluation returns the circuit's selected output in register 42. -/
theorem evaluate_checked (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) :
    ∃ z mz, Exact pub macros evaluate s m (List.ofFn y) (6*v+14*k+11) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x y)) ∧ z 38 = 1 := by
  obtain ⟨z,mz,run,answer,one,_⟩ := evaluate_stores pub macros base advice c x y s m hf hs hx ha
  exact ⟨z,mz,run,answer,one⟩

/-- A verifier returning one passes the guard and the physical program accepts
after precisely the advertised number of ticks. -/
theorem reader_accepts (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k)
    (x : Fin u → Bool) (y : Fin v → Bool) (s : Bank w) (m : Memory w)
    (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
    (hx : queryLoaded m base x) (ha : hasAdvice m base advice c) (hy : c.eval (Sum.elim x y) = true) :
    ∃ es, TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es ∧
      TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨z,mz,⟨es,run,htr⟩,hz,hone⟩ := evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have accept : z 42 = z 38 := by rw [hz,hone,hy]; rfl
  have ok : Runs pub macros (.ifEq 42 38 .nop .reject) z mz [tick w,tick w] z mz :=
    .ifEq (by rw [ite_eq_left accept]; exact Runs.localStep mz rfl rfl)
  have whole : Runs pub macros reader s m (es++[tick w,tick w]) z mz := .seq run ok
  have finalTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,whole.execute,by simpa [ticks,Nat.add_assoc] using htr.append finalTrace⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMGather
section
/-!
# Native indirect gather of the public residue query

The advised source list contains one physical address per public query bit.
The source address is fetched before the bit at that address is read. Only
the constant bits and the consecutive query destination words are changed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Initialize the valuation bank with its two constants and calculate the address
of the gather list immediately following the gate records. -/
def gatherSetup : Code := .block [
  .constant 38 1, .constant 39 0, .copy 40 35, .store 40 39,
  .binary .add 40 40 38, .store 40 38, .binary .add 40 40 38,
  .constant 42 3, .binary .mul 42 32 42, .binary .add 42 34 42, .copy 41 39]

/-- Gather a bit from the indicated actual shared address. -/
def gatherBody : Code := .block [
  .load 43 42, .load 44 43, .store 40 44,
  .binary .add 40 40 38, .binary .add 42 42 38, .binary .add 41 41 38]

/-- Materialize the full query using the number of bits in the installed frame. -/
def gather : Code := .seq gatherSetup (.whileLt 41 37 gatherBody)

variable {w : ℕ}

/-- Natural multiplication agrees with the machine's modular multiplication. -/
theorem word_mul (w i j : ℕ) : word w (i*j) = word w i * word w j := Fin.ext (Nat.mul_mod ..)

/-- The two constant writes at the start of the valuation bank. -/
def setConstants (m : Memory w) (base : ℕ) : Memory w :=
  Function.update (Function.update m base 0) (base+1) 1

/-- The input lists are an address stream and a canonical bit at each referenced
physical source. -/
def sourcesAt (m : Memory w) (ip : ℕ) : List (ℕ × Bool) → Prop
  | [] => True
  | (addr,b)::xs => m ip = word w addr ∧ addr < 2^w ∧ m addr = wordBit w b ∧ sourcesAt m (ip+1) xs

/-- A write outside the source and gather-list intervals preserves the input table. -/
theorem sourcesAt_update (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool)) (a : ℕ) (b : Word w)
    (h : sourcesAt m ip xs) (he : a < ip) (hs : ∀ t ∈ xs, t.1 ≠ a) :
    sourcesAt (Function.update m a b) ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨addr,bit⟩ := x
    obtain ⟨hh,hf,hb,ht⟩ := h
    have other := hs (addr,bit) (by simp)
    exact ⟨(Function.update_of_ne (by omega : ip ≠ a) ..).trans hh,hf,
      (Function.update_of_ne other ..).trans hb,ih _ ht (by omega) (fun t h => hs _ (by simp [h]))⟩

/-- Word effects of the gather initializer, including the actual two stores. -/
theorem gather_setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s)
    (hb : d.base+1 < 2^w) :
    let e := effect false s m gatherSetup
    d.stable e.bank ∧ e.bank 40 = word w (d.base+2) ∧ e.bank 41 = 0 ∧
      e.bank 42 = word w (d.advice+3*d.gates) ∧ e.mem = setConstants m d.base ∧
      TraceOK e.trace [] 11 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have add1 (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  have mul3 (a : ℕ) : word w a * Fin.ofNat (2^w) 3 = word w (3*a) := by
    rw [Nat.mul_comm,word_mul]; rfl
  simp only [gatherSetup,Code.block,effect]
  simp [Frame.stable,Frame.loaded,Function.update, BinaryOp.eval, TraceOK,tick,setConstants,
    h₀,h₁,h₂,h₃,h₄,h₅,-word_add,word_val _ _ (show d.base<2^w by omega)]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change word w d.base + 1 + 1 = word w (d.base+2)
    rw [add1,add1]
  · rw [word_add,← mul3]
    rfl
  · change Function.update (Function.update m d.base 0) (word w d.base + 1).val 1 =
      Function.update (Function.update m d.base 0) (d.base+1) 1
    rw [add1,word_val _ _ hb]

/-- A complete indirect fetch, write and cursor advance takes six ticks and
leaves the six header operands and the two fixed constants unchanged. -/
theorem gather_body_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (start ip i a : ℕ) (b : Bool) (hstart : s 40 = word w start) (hi : s 41 = word w i)
    (hip : s 42 = word w ip) (hword : m ip = word w a) (hbit : m a = wordBit w b)
    (hsfit : start < 2^w) (hifit : ip < 2^w) (hafit : a < 2^w) :
    let e := effect false s m gatherBody
    d.stable e.bank ∧ e.bank 40 = word w (start+1) ∧ e.bank 41 = word w (i+1) ∧
      e.bank 42 = word w (ip+1) ∧ e.mem = Function.update m start (wordBit w b) ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  simp [gatherBody,Code.block,effect,Frame.stable,Frame.loaded,Function.update,BinaryOp.eval,TraceOK,tick,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hstart,hi,hip,word_val _ _ hsfit,word_val _ _ hifit,word_val _ _ hafit,
    hword,hbit]

/-- Scan all query bits on true memory, maintaining the source addresses and
their values while earlier output words are written. -/
theorem gather_loop (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (d : Frame)
    (s : Bank w) (m : Memory w) (start ip i : ℕ) (xs : List (ℕ × Bool))
    (hs : d.stable s) (hstart : s 40 = word w start) (hi : s 41 = word w i) (hip : s 42 = word w ip)
    (hn : i+xs.length = d.query) (hq : d.query < 2^w) (hsrc : sourcesAt m ip xs)
    (hsep : start + xs.length ≤ ip) (hipFit : ip + xs.length < 2^w)
    (hdis : ∀ t ∈ xs, t.1 < start ∨ start+xs.length ≤ t.1) :
    ∃ t, Exact pub mac (.whileLt 41 37 gatherBody) s m [] (7*xs.length+1) t
      (putBits m start (xs.map Prod.snd)) ∧ d.stable t := by
  induction xs generalizing s m start ip i with
  | nil =>
    have he : i=d.query := by simpa using hn
    exact ⟨s,⟨[tick w],.whileDone (by simp [hi,hs.1.2.2.2.2.2,he]),by simp [TraceOK,tick]⟩,hs⟩
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have hit : i<d.query := by simp at hn; omega
    have guard : s 41 < s 37 := by
      change (s 41).val < (s 37).val
      rw [hi,hs.1.2.2.2.2.2,word_val _ _ (hit.trans hq),word_val _ _ hq]; exact hit
    obtain ⟨ha,haf,hb,ht⟩ := hsrc
    let e := effect false s m gatherBody
    obtain ⟨hst,hst',hi',hip',hm',he⟩ := gather_body_effect d s m hs start ip i a b hstart hi hip
      ha hb (by simp at hsep hipFit; omega) (by simp at hipFit; omega) haf
    have hnext : sourcesAt e.mem (ip+1) xs := by
      rw [show e.mem = _ from hm']
      apply sourcesAt_update _ _ _ _ _ ht (by simp at hsep; omega)
      intro t ht
      have hd := hdis t (by simp [ht])
      simp only [List.length_cons] at hd; omega
    obtain ⟨t,⟨es,hr,tr⟩,hz⟩ := ih e.bank e.mem (start+1) (ip+1) (i+1) hst hst' hi' hip'
      (by simp at hn; omega) hnext (by simp at hsep; omega) (by simp at hipFit; omega)
      (fun t ht => by have hh := hdis t (by simp [ht]); simp only [List.length_cons] at hh; omega)
    have step := Runs.whileStep guard (effect_runs pub mac false s m gatherBody (by decide)) hr
    have tr' := (he.append tr).cons_tick
    refine ⟨t,⟨tick w :: (e.trace++es),?_,?_⟩,hz⟩
    · simpa only [List.map_cons,putBits,← hm'] using step
    · rw [show 7*((a,b)::xs).length+1 = 6+(7*xs.length+1)+1 by simp; omega]
      exact tr'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyScatterLoop
section
/-! # Correctness and trace uniqueness of the native tally scatter loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK)

variable {w : ℕ}

private theorem recordsAt_congr (m m' : Memory w) (rs : List (ℕ × ℕ)) (p : ℕ)
    (h : RecordsAt m p rs) (he : ∀ a, p ≤ a → a < p+2*rs.length → m' a = m a) :
    RecordsAt m' p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a,b,ht⟩ := h
    have hp := he p le_rfl (by simp)
    have hp' := he (p+1) (by omega) (by simp; omega)
    refine ⟨hp ▸ a, hp' ▸ b, ih (p+2) ht (fun j hj hbound => he j (by omega) ?_)⟩
    simp only [List.length_cons] at *
    omega

private theorem word_val_self (a : Word w) : word w a.val = a :=
  Fin.ext (word_val w a.val a.isLt)

private theorem after_cons (base i v p : ℕ) (m : Memory w) (rs : List (ℕ × ℕ))
    (hv : (m (p+1)).val = v) :
    after base rs (Function.update m (base+i) (m (base+i) + m (p+1))) = after base ((i,v)::rs) m := by
  have he : word w v = m (p+1) := hv ▸ word_val_self _
  funext a
  by_cases h : a = base+i
  · subst a
    simp [after, incrementAt, he, add_assoc]
  · simp [after, incrementAt, h, Ne.symm h]

/-- When the natural sum fits the word, reading the final physical tally returns
the integer subtotal without reduction modulo the word width. -/
theorem after_val (base a : ℕ) (rs : List (ℕ × ℕ)) (m : Memory w)
    (h : (m a).val + incrementAt base a rs < 2^w) :
    (after base rs m a).val = (m a).val + incrementAt base a rs := by
  have hi : incrementAt base a rs < 2^w := by omega
  simp only [after, Fin.val_add, word_val w _ hi, Nat.mod_eq_of_lt h]

/-- At tally coordinate `i` the increment is exactly the sum of every record
targeting that coordinate, including repeated visits. -/
theorem incrementAt_coordinate (base i : ℕ) (rs : List (ℕ × ℕ)) :
    incrementAt base (base+i) rs = ((rs.filter (fun r => decide (r.1 = i))).map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 = i <;> simp [incrementAt, h, ih]

/-- The final memory equals the initial memory plus all increments at each address.
The only ticks other than the thirteen ticks per record are the final loop test. -/
theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List (ℕ × ℕ)) {base dim p stop : ℕ}
    (hs : Loaded s base dim p stop) (hend : p+2*rs.length = stop)
    (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop) (hr : RecordsAt m p rs)
    (hcoords : ∀ r ∈ rs, r.1 < dim) (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac (.whileLt 50 51 body) s m es t (after base rs m) ∧
      Loaded t base dim stop stop ∧ Preserved s t ∧ TraceOK es [] (13*rs.length+1) := by
  induction rs generalizing s m p with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hend
    subst stop
    have he : s 50 = s 51 := Fin.ext (hs.2.2.1.trans hs.2.2.2.1.symm)
    have hm : after base [] m = m := by ext; simp [after,incrementAt]
    rw [hm]
    refine ⟨_, s, .whileDone (by simp [he]), hs, (fun _ _ _ _ _ _ _ => rfl), ?_⟩
    simp [TraceOK,tick]
  | cons r rs ih =>
    obtain ⟨i,v⟩ := r
    have hh : p+2+2*rs.length = stop := by simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hend
    have hi := hcoords (i,v) (List.mem_cons_self)
    change i < dim at hi
    have hguard : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      rw [hs.2.2.1,hs.2.2.2.1]; omega
    obtain ⟨hcoord,hinc,hrest⟩ := hr
    have hv : (m (base+i)).val + v < 2^w := by
      have h := htally (base+i)
      simp [incrementAt] at h
      omega
    obtain ⟨es,t,hbody,hloaded,hpres,htrace⟩ := body_runs pub mac s m hs (by omega) hi (by omega)
      hv hcoord hinc
    let m' := Function.update m (base+i) (m (base+i)+m (p+1))
    have hdis := hsep i hi
    have hr' : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ hrest (fun a ha hb => by
      have : a ≠ base+i := by omega
      simp [m',this])
    have hs' : Separate base dim (p+2) stop := by
      intro j hj
      have h := hsep j hj
      omega
    have ht' (a : ℕ) : (m' a).val + incrementAt base a rs < 2^w := by
      have h := htally a
      by_cases ha : a = base+i
      · subst a
        have hadd : (m (base+i)+m (p+1)).val = (m (base+i)).val + v := by
          rw [Fin.val_add, Nat.mod_eq_of_lt (by omega),hinc]
        simpa [m',hadd,incrementAt,Nat.add_assoc] using h
      · simpa [m',incrementAt,ha,Ne.symm ha] using h
    obtain ⟨fs,z,hloop,hz,hpz,hfz⟩ := ih t m' hloaded hh hs' hr' (fun j hj => hcoords _ (.tail _ hj)) ht'
    have run := Runs.whileStep hguard hbody hloop
    change Runs pub mac (.whileLt 50 51 body) s m _ z (after base rs m') at run
    rw [show after base rs m' = after base ((i,v)::rs) m from after_cons base i v p m rs hinc] at run
    refine ⟨_, z, run, hz, hpres.trans hpz, ?_⟩
    have he : 12+(13*rs.length+1)+1 = 13*((i,v)::rs).length+1 := by simp; omega
    simpa only [he, List.nil_append] using (htrace.append hfz).cons_tick

/-- The complete fragment returns after exactly `13 * rs.length + 3` native ticks.
Every address is updated by its natural subtotal, all private choices are empty and
all signs are positive. -/
theorem scatter_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (rs : List (ℕ × ℕ)) {base dim p stop : ℕ} (hs : Loaded s base dim p stop)
    (hend : p+2*rs.length = stop) (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop)
    (hr : RecordsAt m p rs) (hcoords : ∀ r ∈ rs, r.1 < dim)
    (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac scatter s m es t (after base rs m) ∧ Loaded t base dim stop stop ∧
      Preserved s t ∧ TraceOK es [] (13*rs.length+3) := by
  obtain ⟨es,t,run,hz,hpres,htrace⟩ := loop_runs pub mac s m rs hs hend hbase hsep hr hcoords htally
  have he : t 50 = t 51 := Fin.ext (hz.2.2.1.trans hz.2.2.2.1.symm)
  let mt := after base rs m
  have tail : Runs pub mac (.ifEq 50 51 .nop .reject) t mt [tick w,tick w] t mt :=
    .ifEq (by rw [ite_eq_left he]; exact Runs.localStep _ rfl rfl)
  have ht : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,t,.seq run tail,hz,hpres,by simpa [Nat.add_assoc] using htrace.append ht⟩

/-- The emitted native table accepts exactly one trace and its choice tape for a
valid scatter execution. This uses the inverse instruction decoding theorem. -/
theorem scatter_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac scatter s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (scatter.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := scatter) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMReplay
section
/-!
# Uniqueness of the residue reader on ordinary binary choices

An ordinary branch consumes exactly one bit; arithmetic and memory probes
consume none. Two terminating paths whose flattened tapes extend to the same
word consequently agree in every event, register and memory write.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA

variable {w : ℕ} {S : Type*}

/-- A native instruction does not call a private machine with a separate choice tape. -/
def ordinary (i : TeamRAM.Instr w S) : Bool :=
  match i with
  | .call .. => false
  | _ => true

private theorem guess_agrees (i : TeamRAM.Instr w S) (h : ordinary i = true)
    {bs cs rest rest' : List Bool} {old : List (Word w)} {v v' : S × TeamRAM.Sign}
    (hb : i.advance bs old = some v) (hc : i.advance cs old = some v')
    (ht : bs ++ rest = cs ++ rest') : bs = cs := by
  cases i with
  | accept | reject => contradiction
  | call => contradiction
  | localStep | load | store =>
    cases bs <;> cases cs <;> first | rfl | contradiction
  | choose f =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases cs with
      | nil => contradiction
      | cons c cs =>
        cases bs <;> cases cs <;> first | contradiction | simpa using (List.cons.inj ht).1

/-- Native execution without private calls has at most one terminating trace
compatible with a given extended stream of binary guesses. -/
theorem native_unique {P : S → TeamRAM.Instr w S} (ordinaryTable : ∀ s, ordinary (P s) = true)
    {s m es t mt} (a : NativePrefix P s m es t mt) (endA : P t = .accept)
    {fs z mz} (b : NativePrefix P s m fs z mz) (endB : P z = .accept)
    {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons ha _ _ => simp [endA,TeamRAM.Instr.action] at ha
  | @cons s m act bits next sign rs t mt ha hs _ ih =>
    cases b with
    | nil => simp [endB,TeamRAM.Instr.action] at ha
    | @cons _ _ act' bits' next' sign' rs' _ _ ha' hs' run' =>
      have he := Option.some.inj (ha.symm.trans ha')
      subst act'
      simp only [List.flatMap_cons, List.append_assoc] at shared
      obtain rfl := guess_agrees (P s) (ordinaryTable s) hs hs' shared
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
      obtain ⟨rfl,rfl,rfl⟩ := ih endA run' endB (List.append_cancel_left shared)
      exact ⟨rfl,rfl,rfl⟩

/-- An execution of a whole structured program ends at the last native PC
with the very same post-state. -/
theorem at_last {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) :
    NativePrefix (c.program.fetch pub macros) ⟨0,s⟩ m es ⟨Fin.last c.slots,t⟩ mt := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have h := r.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at h
  simpa only [show lab 0 = 0 by ext; simp [lab], show lab c.slots = Fin.last c.slots by ext; simp [lab]] using h

/-- For an all-ordinary opcode table, structured returns on compatible guess
streams agree, including final registers. -/
theorem unique_returns {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} (h : ∀ pc, c.program.tag pc = .native)
    {s m es t mt} (a : Runs pub macros c s m es t mt)
    {fs z mz} (b : Runs pub macros c s m fs z mz) {tail tail' : List Bool}
    (shared : es.flatMap TeamRAM.Event.choices ++ tail = fs.flatMap TeamRAM.Event.choices ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  have ordinaryTable (q) : ordinary (c.program.fetch pub macros q) = true := by
    simp only [TeamOpcode.Program.fetch,h]
    split
    · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> simp [TeamOpcode.nativeAction,ordinary]
      rename_i result
      cases result <;> rfl
    · rfl
  obtain ⟨he, hs, hm⟩ := native_unique ordinaryTable (at_last a) (c.fetch_finish pub macros t)
    (at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMCount
section
/-! # Exact native path multiplicity of the advised residue-entry circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (base advice : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (s : Bank w) (m : Memory w)
variable (hf : (frame base advice c).fits w) (hs : (frame base advice c).loaded s)
variable (hx : queryLoaded m base x) (ha : hasAdvice m base advice c)

include hf hs hx ha in
private theorem eval_cover {es t mt} (r : Runs pub macros evaluate s m es t mt) :
    ∃ y : Fin v → Bool, TraceOK es (List.ofFn y) (6*v+14*k+11) ∧
      t 42 = wordBit w (c.eval (Sum.elim x y)) ∧ t 38 = 1 := by
  let read := es.flatMap TeamRAM.Event.choices
  let stream := read ++ List.replicate v false
  have hlen : v ≤ stream.length := by simp [stream]
  let y (i : Fin v) := stream[i.val]'(i.isLt.trans_le hlen)
  have cut : List.ofFn y = stream.take v := by
    apply List.ext_getElem (by simp [hlen])
    intro i _ _
    simp [y]
  obtain ⟨z,mz,⟨fs,rr,tr⟩,hbit,hone⟩ :=
    evaluate_checked pub macros base advice c x y s m hf hs hx ha
  have ht : es.flatMap TeamRAM.Event.choices ++ List.replicate v false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop v := by
    rw [tr.2.1,cut,List.take_append_drop]
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := evaluate) (by decide) r rr ht
  exact ⟨y,tr,hbit,hone⟩

include hf hs hx ha in
/-- Every native accepting trace comes from one accepting verifier witness;
its signed weight is positive and its exact tick count is independent of the
witness. The result covers every native tape, including malformed blocks. -/
theorem reader_complete {tape es} (ok : TeamRAM.execute (machine.fetch pub macros)
    ⟨0,s⟩ m tape = some es) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧ TraceOK es (List.ofFn y) (ticks k v) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp ok
  change Runs pub macros (.seq evaluate (.ifEq 42 38 .nop .reject)) s m es z mz at run
  cases run with
  | atom h => contradiction
  | @seq _ _ _ _ ds t mt fs _ _ ev guard =>
    obtain ⟨y,tr,hbit,hone⟩ := eval_cover pub macros base advice c x s m hf hs hx ha ev
    have equal : t 42 = t 38 := by
      by_contra hn
      cases guard with
      | atom h => contradiction
      | ifEq branch =>
        rw [ite_eq_right hn] at branch
        cases branch with
        | atom h => contradiction
    have bit : c.eval (Sum.elim x y) = true := by
      cases he : c.eval (Sum.elim x y) with
      | true => rfl
      | false =>
        have bound := hf.1.trans_lt ((Nat.le_add_right advice _).trans_lt hf.2)
        change base + 2 + u + v + k < 2^w at bound
        have hh : 1 < 2^w := by omega
        rw [hbit,hone,he] at equal
        have h₀ : (wordBit w false).val = 0 := wordBit_val hh false
        have h₁ : (1 : Word w).val = 1 := word_val w 1 hh
        exact False.elim (by rw [equal,h₁] at h₀; contradiction)
    have good : Runs pub macros (.ifEq 42 38 .nop .reject) t mt [tick w,tick w] t mt :=
      .ifEq (by rw [ite_eq_left equal]; exact Runs.localStep mt rfl rfl)
    obtain ⟨rfl,rfl,rfl⟩ := good.unique_of_deterministic (by decide) guard
    have endTrace : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
    exact ⟨y,bit,by simpa [ticks,Nat.add_assoc] using tr.append endTrace⟩

/-- The actual accepting event lists, including every shared load, store
and private binary guess. -/
def Paths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (machine.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- The accepted native event traces are in bijection with the accepting
Boolean witnesses, even when different branch choices coincide later. -/
noncomputable def witnessEquiv : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} ≃ Paths pub macros s m := by
  classical
  let path (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) :=
    reader_accepts pub macros base advice c x y.val s m hf hs hx ha y.property
  let f (y : {y : Fin v → Bool // c.eval (Sum.elim x y) = true}) : Paths pub macros s m :=
    ⟨(path y).choose,(path y).choose_spec.1⟩
  have ht (y) : TraceOK (f y).val (List.ofFn y.val) (ticks k v) := (path y).choose_spec.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have hb := (ht a).2.1.symm.trans ((congrArg (fun z : Paths pub macros s m =>
      z.val.flatMap TeamRAM.Event.choices) h).trans (ht b).2.1)
    exact Subtype.ext (List.ofFn_injective hb)
  · intro p
    obtain ⟨y,hy,tr⟩ := reader_complete pub macros base advice c x s m hf hs hx ha p.property
    let a : {y : Fin v → Bool // c.eval (Sum.elim x y) = true} := ⟨y,hy⟩
    refine ⟨a,Subtype.ext ?_⟩
    obtain ⟨⟨z,mz,h₁⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp (f a).property
    obtain ⟨⟨z',mz',h₂⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp p.property
    exact (unique_returns (c := reader) (by decide) h₁ h₂ (tail := []) (tail' := [])
      (by rw [(ht a).2.1,tr.2.1])).1

include hf hs hx ha in
/-- The number of native positive-weight accepting paths is the integer sum
of the bit verifier over its Boolean witnesses. -/
theorem native_count :
    (Nat.card (Paths pub macros s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  classical
  let e := witnessEquiv pub macros base advice c x s m hf hs hx ha
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Finset.sum_boole,
    ← Fintype.card_subtype]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSequence
section
/-!
# Factoring native returning paths at a sequence boundary

A full event records the complete choice tape consumed by its instruction, including a
private cell call. Hence two returns from the same machine state with compatible event
histories reach the same halt. This identifies the dependent sum of consecutive returns
with the returns of the sequenced program, including the sign of each private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Two halted prefixes of one event history agree, including the registers and memory
at the halt. The individual instructions may call private machines. -/
theorem NativePrefix.eq_of_shared_events {S : Type*} {P : S → TeamRAM.Instr w S}
    {s m es t mt fs z mz} (a : NativePrefix P s m es t mt) (ha : P t = .accept)
    (b : NativePrefix P s m fs z mz) (hb : P z = .accept)
    {tail tail' : List (TeamRAM.Event w)} (shared : es ++ tail = fs ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons h _ _ => simp [ha,TeamRAM.Instr.action] at h
  | @cons s m act bits next sign rs t mt actA stepA _ ih =>
    cases b with
    | nil => simp [hb,TeamRAM.Instr.action] at actA
    | @cons _ _ act' bits' next' sign' rs' _ _ actB stepB restB =>
      obtain rfl := Option.some.inj (actA.symm.trans actB)
      have headTail := List.cons.inj shared
      obtain rfl := congrArg TeamRAM.Event.choices headTail.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (stepA.symm.trans stepB))
      obtain ⟨rfl,rfl,rfl⟩ := ih ha restB hb headTail.2
      exact ⟨rfl,rfl,rfl⟩

/-- Two normal returns of the same structured fragment cannot give distinct prefixes
of a common event history. -/
theorem Runs.eq_of_shared_events {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt fs z mz} (a : Runs pub macros c s m es t mt)
    (b : Runs pub macros c s m fs z mz) {tail tail' : List (TeamRAM.Event w)}
    (shared : es ++ tail = fs ++ tail') : es = fs ∧ t = z ∧ mt = mz := by
  obtain ⟨he, hs, hm⟩ := (DiagonalResidueRAM.at_last a).eq_of_shared_events
    (c.fetch_finish pub macros t) (DiagonalResidueRAM.at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

namespace Evaluator

/-- Normal returning executions with their chronological events, final register bank
and final shared memory. -/
def Returns (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros c s m z.1 z.2.1 z.2.2}

variable (a b : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

private def join :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) →
    Returns (.seq a b) pub macros s m
  | ⟨x,y⟩ => ⟨⟨x.val.1 ++ y.val.1,y.val.2⟩,x.property.seq y.property⟩

/-- Joining successive runs is a bijection. The second run starts in exactly the
register bank and shared memory returned by the first. -/
noncomputable def seqReturnEquiv :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) ≃
    Returns (.seq a b) pub macros s m := by
  apply Equiv.ofBijective (join a b pub macros s m)
  constructor
  · rintro ⟨⟨⟨es,t,mt⟩,ra⟩,⟨⟨fs,z,mz⟩,rb⟩⟩ ⟨⟨⟨es',t',mt'⟩,ra'⟩,⟨⟨fs',z',mz'⟩,rb'⟩⟩ h
    have he := congrArg Subtype.val h
    change (⟨es ++ fs,z,mz⟩ : List (TeamRAM.Event w) × Bank w × Memory w) = ⟨es' ++ fs',z',mz'⟩ at he
    obtain ⟨history,final⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl,rfl⟩ := ra.eq_of_shared_events ra' history
    obtain rfl := List.append_cancel_left history
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj final
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,fs,gs,he,ra,rb⟩ := Runs.seq_iff.mp run
    exact ⟨⟨⟨⟨fs,t,mt⟩,ra⟩,⟨⟨gs,z,mz⟩,rb⟩⟩,Subtype.ext (Prod.ext he.symm rfl)⟩

/-- The chronological trace of a composed execution and both pieces of its final
state are the expected ones. -/
theorem seqReturnEquiv_val (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val = (x.val.1 ++ y.val.1,y.val.2) := rfl

/-- The integer weight of the joined execution multiplies the signed weights of its
stages, including the signs returned by private cell programs. -/
theorem seqReturnEquiv_weight (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    TeamContraction.pathWeight (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val.1 =
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  rw [seqReturnEquiv_val]
  simp [TeamContraction.pathWeight]

/-- The sum over a finite family of real sequenced returns is the iterated signed
sum over first-stage runs and the second-stage runs available in each resulting state. -/
theorem seqReturn_signed_sum [Fintype (Returns a pub macros s m)]
    [∀ x : Returns a pub macros s m, Fintype (Returns b pub macros x.val.2.1 x.val.2.2)]
    [Fintype (Returns (.seq a b) pub macros s m)] :
    (∑ p : Returns (.seq a b) pub macros s m, TeamContraction.pathWeight p.val.1) =
    ∑ x : Returns a pub macros s m, ∑ y : Returns b pub macros x.val.2.1 x.val.2.2,
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  classical
  rw [← (seqReturnEquiv a b pub macros s m).sum_comp, Fintype.sum_sigma]
  simp only [seqReturnEquiv_weight]

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAdvice
section
/-! # Copying one literal advice bit per processor to a consecutive array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Read the literal geometry and the destination directory from the true
scratch frame. One word at the designated offset is consumed per processor. -/
def literalAdviceSetup : Code := .block [
  readFrame 30 62 63 1, readFrame 31 62 63 2, readFrame 32 62 63 3, readFrame 33 62 63 4,
  readFrame 34 62 63 26, readFrame 35 62 63 27, readFrame 36 62 63 28,
  .constant 39 0, .constant 40 1, .constant 41 2, requireLt 34 32, .ifLt 31 35 .reject .nop,
  .binary .sub 38 30 40, .binary .mul 38 38 33, .binary .mul 37 32 41, .binary .add 38 38 37]

/-- Read the selected literal bit of the current processor, test its Boolean
word encoding and store the word at its consecutive advice-array address. -/
def literalAdviceBit : Code := .block [
  .binary .mul 42 39 38, .binary .add 42 42 34, .load 43 42, requireLt 43 41,
  .binary .add 44 36 39, .store 44 43, .binary .add 39 39 40]

/-- The finite startup fragment that copies strided program advice into
contiguous addressed memory for the entry-circuit reader. -/
def readLiteralAdvice : Code := .seq literalAdviceSetup (.whileLt 39 35 literalAdviceBit)

end RoutingISA

end BorderVNP
end Computability
end OAI
end
