-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0265
import OAI.Fused.B0233x2
import OAI.Fused.B0208
import OAI.Fused.B0250
import OAI.Fused.B0223
import OAI.Fused.B0221
import OAI.Fused.B0238
import OAI.Fused.B0248x2
import Mathlib.SetTheory.Cardinal.Finite
import OAI.Fused.B0232
import OAI.Fused.B0135
import OAI.Fused.B0268x0
import OAI.Fused.B0269x1
import OAI.Fused.B0021

-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMPrepare
section
/-!
# Complete physical staging from the delivered advice and source bits

The deterministic prefix performs the actual literal-bit packing, header
reads and indirect gathers. Its post-state has the exact circuit and query
required by the fixed reader, independently of all initial scratch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Separated physical source and destination regions for a fixed payload.
The locations may be before or after either writable interval. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (v k w : ℕ) : Prop where
  /-- All valuation words precede the decoded literal region. -/
  valuation : gateBase base u v + k ≤ start
  /-- End of the packed word region, including the gather list. -/
  packed : start+(6+3*k+u) < 2^w
  /-- End of the source bit stream in the physical memory. -/
  denseFit : dense+(6+3*k+u)*w < 2^w
  /-- Packed output words cannot overwrite unread literal bits. -/
  denseSeparate : dense+(6+3*k+u)*w ≤ start ∨ start+(6+3*k+u) ≤ dense
  /-- Query source addresses fit the actual address bank. -/
  sourceFit : ∀ i, src i < 2^w
  /-- The query gather never overwrites an unread query source. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- The advice unpack never overwrites a query source. -/
  sourcePacked : ∀ i, src i < start ∨ start+(6+3*k+u) ≤ src i

/-- Precise instruction cost before the first verifier instruction. -/
def prepareTicks (u k w : ℕ) := 15 + DiagonalTallyBits.ticks (6+3*k+u) w + 12 + 11 + 7*u + 1

private theorem setConstants_preserves {m : Memory w} {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

private theorem gathered_query {m : Memory w} (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (putBits (setConstants m base) (base+2) (List.ofFn x)) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

set_option maxHeartbeats 1600000 in
/-- The deterministic native prefix constructs the entire input for the
residue evaluator from its delivered payload bits and shared source cells. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u k w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧ hasAdvice mz base (start+6) c := by
  let words := payload w base start c src
  let data := words.map BurstRAM.wordBits
  let n := 6+3*k+u
  let d := frame base (start+6) c
  have hlen : data.length = n := by simp [data,words,n,payload_length]
  have hv : gateBase base u v + k ≤ start := L.valuation
  have hp : start+n < 2^w := L.packed
  have hd : dense+n*w < 2^w := L.denseFit
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start n hframe hpub
  obtain ⟨es,z,rp,tp,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro b hb; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; simp [BurstRAM.wordBits]) (hlen ▸ hd)
    (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let m₀ := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks n w) z m₀ :=
    ⟨es,rp,hlen ▸ tp⟩
  have packed := words_after_pack m start words
  obtain ⟨head,advised,whereAt⟩ := payload_parts (m := m₀) packed
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac z m₀ start d
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) (by dsimp [n] at hp; omega) head
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  let e := effect false q m₀ gatherSetup
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m₀ hload (by change base+1 < _; omega)
  let m₁ := setConstants m₀ base
  have gsetup : Exact pub mac gatherSetup q m₀ [] 11 e.bank m₁ := by
    have eqm : (effect false q m₀ gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m₀ gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m₀ _ from setConstants_preserves (Or.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have qs := L.sourceQuery i
      have ps := L.sourcePacked i
      have unp : m₀ (src i) = m (src i) :=
        DiagonalTallyBits.outputMemory_outside _ _ _ _ (by rw [hlen]; exact ps)
      exact ⟨L.sourceFit i, (setConstants_preserves (by omega : src i < base ∨ base+2 ≤ src i)).trans
        (unp.trans (hsrc i))⟩
  obtain ⟨last,gl,hlast⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u<_; dsimp [n] at hp; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; dsimp [n] at hp; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := L.sourceQuery i; rw [hxs]; dsimp; omega)
  have run := rt.seq (packRun.seq (rh.seq (gsetup.seq gl)))
  rw [hb] at run
  refine ⟨last,putBits m₁ (base+2) (List.ofFn x),?_,hlast.1,gathered_query base x,?_⟩
  · rw [show prepareTicks u k w = 15+(DiagonalTallyBits.ticks n w+(12+(11+(7*xs.length+1)))) by
      dsimp only [prepareTicks,n]; rw [hxs]; omega]
    exact run
  · intro i
    rw [putBits_outside _ _ _ _ (Or.inr (by simp; omega))]
    change setConstants m₀ base (start+6+i.val) = _
    rw [setConstants_preserves (Or.inr (by omega))]
    exact advised i

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMStagedCount
section
/-!
# The advised residue trace count on the delivered literal bits

The deterministic staging trace prefixes every accepting verifier trace
once. Splitting a returning path at the first verifier instruction recovers
both parts uniquely, including all previous-word probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ}

/-- Accepting native event histories for the entry reader including all of its staging code. -/
def StagedPaths (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (stagedReader.program.fetch pub mac) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- Removing the uniquely executed staging prefix preserves every native path. -/
noncomputable def prefixEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (prep : Runs pub mac prepare s m es t mt) :
    Paths pub mac t mt ≃ StagedPaths pub mac s m := by
  let f (z : Paths pub mac t mt) : StagedPaths pub mac s m := ⟨es++z.val,by
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp z.property
    exact (show Runs pub mac stagedReader s m (es++z.val) q mq from .seq prep r).execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val he))
  · intro z
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp z.property
    obtain ⟨t',mt',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
    exact ⟨⟨tail,rest.execute⟩,Subtype.ext he.symm⟩

/-- The fully staged reader counts the Boolean verifier on its true query.
Only actually delivered individual literal bits and source words are required
in the initial memory. All ordinary scratch registers may be arbitrary. -/
theorem staged_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    (Nat.card (StagedPaths pub mac s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  obtain ⟨z,mz,⟨_,prep,_⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  rw [← Nat.card_congr (prefixEquiv prep)]
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  exact native_count pub mac base (start+6) c x z mz hfit ready query advice

/-- Every accepted staged path has the exact clock, positive sign and
the same private binary choices as its verifier witness. -/
theorem staged_trace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) (path : StagedPaths pub mac s m) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧
      TraceOK path.val (List.ofFn y) (prepareTicks u k w + ticks k v) := by
  obtain ⟨z,mz,⟨ps,prep,tp⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp path.property
  obtain ⟨z',mz',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
  obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  obtain ⟨y,hy,ht⟩ := reader_complete pub mac base (start+6) c x z mz hfit ready query advice rest.execute
  exact ⟨y,hy,he ▸ (tp.append ht)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAEvaluator
section
/-! # Linking the signed diagonal evaluator's word instructions

The header reader leaves the saved branch bit at the address in register 9.
The unit branch tests all exterior words and the advised distinguished pin.
The evaluation branch performs the public placement, delivery and routing
passes before preparing owned-cell arguments and tallying their exponents.
The residue entry circuit is invoked once by team zero.

The assembler takes static finite instruction fragments for the description
transforms. Each one is inserted into the single instruction table. The
lemmas in this file concern this linkage and its native branch semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Only the team holding the matrix pins evaluates the final entry. -/
def leadEntry : Code := .block [
  readFrame 59 62 63 0, .constant 58 0, .ifEq 59 58 DiagonalResidueRAM.stagedReader .nop]

/-- The unit has no private choices. The whole exterior assignment is zero
and the distinguished team's column pin must equal the advised column. -/
def unit : Code := .seq unitLinks checkIdentityPins

/-- Public intervals become physical table entries; each team checks its
unused positions and both relay legs before receiving its local bit inputs. -/
def route : Code := .block [scheduleTable, checkPadding, checkRelays, transmitRanges]

/-- The evaluation path, in order of the concrete read and write dependencies.
The instruction fragments compute epoch placements, cube groups and transmission
intervals, local packet and cell arguments, and the verified occurrence records. -/
def evaluate (epochs groups arguments occurrences : Code) : Code := .block [
  preparePins, epochs, Packing.Directory.ISA.program, groups, route, arguments,
  callOwnedCells, occurrences, DiagonalTallyRAM.complete, leadEntry]

/-- Load the branch word saved by the broadcast scan, then take its unique
branch. The preceding reference scan has already checked the word is Boolean. -/
def select (eval : Code) : Code := .seq (.load 10 9) (.ifEq 10 0 unit eval)

/-- Assemble all fixed code and the public initialization into one word program. -/
def assemble (frame epochs groups arguments occurrences : Code) : Code := .block [
  bootFrame, readLiteralAdvice, frame, readBroadcast, select (evaluate epochs groups arguments occurrences)]

/-- The one physical memory read preceding the branch, including its actual value. -/
def branchRead {w : ℕ} (addr : ℕ) (m : Memory w) : TeamRAM.Event w :=
  ⟨.ordinary (some (addr,none)), [m addr], [], .plus⟩

/-- On the saved broadcast, running the selector amounts to two fixed unsigned
ticks followed by precisely the selected branch. This preserves the full trace,
including every private choice made in the evaluation branch. -/
theorem select_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (eval : Code) (s : Bank w) (m : Memory w)
    (stable : f.Stable (readings s)) {es t mt} :
    Runs pub macros (select eval) s m es t mt ↔
      ∃ rest, es = branchRead f.dst m :: tick w :: rest ∧
        Runs pub macros (if (m f.dst).val = 0 then unit else eval)
          (Function.update s 10 (m f.dst)) m rest t mt := by
  have dst : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have zero : (s 0).val = 0 := stable.1
  have first := Runs.load pub macros 10 9 s m
  rw [dst] at first
  let z := Function.update s 10 (m f.dst)
  have guard : z 10 = z 0 ↔ (m f.dst).val = 0 := by
    simp only [z,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)]
    rw [←Fin.val_inj,zero]
  constructor
  · intro run
    obtain ⟨u,mu,fs,gs,rfl,load,branch⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := load.unique_of_deterministic rfl first
    obtain ⟨rest,rfl,body⟩ := CellDispatch.eq_split branch
    exact ⟨rest,rfl,by simpa only [←guard] using body⟩
  · rintro ⟨rest,rfl,run⟩
    exact first.seq (Runs.ifEq (by simpa only [←guard] using run))

/-- The linked table has no early accept instruction if all its static
description-transform fragments return normally. -/
theorem assemble_withoutAccept {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) :
    (assemble frame epochs groups arguments occurrences).withoutAccept = true := by
  have boot : bootFrame.withoutAccept = true := by decide
  have advice : readLiteralAdvice.withoutAccept = true := by decide
  have broadcast : readBroadcast.withoutAccept = true := by decide
  have pin : preparePins.withoutAccept = true := by decide
  have dirs : Packing.Directory.ISA.program.withoutAccept = true := by decide
  have routed : route.withoutAccept = true := by decide
  have cells : callOwnedCells.withoutAccept = true := by decide
  have tally : DiagonalTallyRAM.complete.withoutAccept = true := by decide
  have lead : leadEntry.withoutAccept = true := by decide
  have one : unit.withoutAccept = true := by decide
  simp only [assemble, select, evaluate, Code.block, Code.withoutAccept,
    boot,advice,broadcast,pin,dirs,routed,cells,tally,lead,one,hf,he,hg,ha,ho,Bool.and_self]

/-- Every accepting execution of the assembled fixed opcode table follows its
prescribed stages from program counter zero, with its exact choice tape. -/
theorem execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) {s : Bank w} {m bits es} :
    let c := assemble frame epochs groups arguments occurrences
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (assemble_withoutAccept hf he hg ha ho)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeUnit
section
/-! # The unit branch of the native diagonal evaluator

The branch first checks every incident exterior word and then, on team zero, compares
the true secondary pin with the advised distinguished column. It contributes one
positive accepting trace precisely when both physical tests hold.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Compose two actual read-only checks. The second starts in the registers returned
by the first and sees the same complete physical memory. -/
theorem NativeLinkCheck.seq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ca cb : ℕ} {A B : Prop}
    (ha : NativeLinkCheck pub macros a s m ca A)
    (hb : ∀ t, NativeLinkCheck pub macros b t m cb B) :
    NativeLinkCheck pub macros (.seq a b) s m (ca+cb) (A ∧ B) := by
  constructor
  · rintro ⟨hA,hB⟩
    obtain ⟨fs,u,r,ct⟩ := ha.complete hA
    obtain ⟨gs,v,r',ct'⟩ := (hb u).complete hB
    exact ⟨_,v,r.seq r', (Transmission.cost_append fs gs).trans_le (Nat.add_le_add ct ct')⟩
  · intro es t mt r
    obtain ⟨u,mu,fs,gs,_,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,hA⟩ := ha.sound first
    obtain ⟨hm,hB⟩ := (hb u).sound next
    exact ⟨hm,hA,hB⟩

namespace Evaluator

open Pins

/-- The actual physical condition checked on the unit branch. -/
def UnitTest (f : BroadcastFrame) (L : Layout) (m : Memory w) : Prop :=
  (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) ∧ IdentityMatches L m

/-- Charged ticks for the exterior scan and the pin comparison. -/
def unitBudget (f : BroadcastFrame) (L : Layout) : ℕ :=
  f.linkCheckTicks (headerSetup.slots+1) 1 + (pinSetup.slots + 2 + L.width*(1+identityPinStep.slots))

/-- The entire unit branch validates the incident link blocks and the advised H* test in
the actual RAM image, with a concrete tick budget and exact memory preservation. -/
theorem unit_check (f : BroadcastFrame) (L : Layout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (frame : Frame L (readings pub) (readings m)) (hframe : readings pub 0 + 24 < 2^w)
    (ht : 0 < L.teams) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (pins : L.team = 0 → IdentityFits L w) :
    NativeLinkCheck pub macros unit s m (unitBudget f L) (UnitTest f L m) := by
  apply (unitLinks_check f pub macros s m image fit).seq
  intro t
  constructor
  · exact checkIdentityPins_run L pub macros m t frame hframe ht hs hc pins
  · intro fs u mu r
    exact ⟨(checkIdentityPins_effects L pub macros m t frame hframe ht hs hc pins r).1,
      (checkIdentityPins_iff L pub macros m t frame hframe ht hs hc pins).mp ⟨fs,u,mu,r⟩⟩

/-- Actual accepting native paths, including the chronological word used by each fetch. -/
def NativeAccepts (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (List Bool) × List (TeamRAM.Event w) //
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m z.1 = some z.2}

/-- A deterministic table with a single final accepting continuation has at most
one actual accepting tape and event list at fixed input registers and memory. -/
theorem nativeAccepts_subsingleton {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Subsingleton (NativeAccepts c pub macros s m) := by
  constructor
  rintro ⟨⟨b,fs⟩,hb⟩ ⟨⟨b',fs'⟩,hb'⟩
  obtain ⟨⟨u,mu,rr⟩,be⟩ := (Code.execute_iff_runs ha).mp hb
  change fs.map TeamRAM.Event.choices = b at be
  obtain ⟨⟨v,mv,rr'⟩,be'⟩ := (Code.execute_iff_runs ha).mp hb'
  change fs'.map TeamRAM.Event.choices = b' at be'
  subst b; subst b'
  have same : fs = fs' := (rr.unique_of_deterministic det rr').1
  exact Subtype.ext (by simp only [same])

/-- The cardinality of a deterministic native check is its zero-one acceptance indicator. -/
theorem native_check_card {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (chk : NativeLinkCheck pub macros c s m bound test)
    (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Nat.card (NativeAccepts c pub macros s m) = if test then 1 else 0 := by
  have sub : Subsingleton (NativeAccepts c pub macros s m) := nativeAccepts_subsingleton det ha
  by_cases ht : test
  · rw [ite_eq_left ht, Nat.card_eq_one_iff_unique]
    obtain ⟨bs,es,run⟩ := (chk.execute_iff ha).mpr ht
    exact ⟨sub, ⟨⟨⟨bs,es⟩,run⟩⟩⟩
  · rw [ite_eq_right ht]
    have : IsEmpty (NativeAccepts c pub macros s m) :=
      ⟨fun z => ht ((chk.execute_iff ha).mp ⟨z.val.1,z.val.2,z.property⟩)⟩
    simp

/-- The returning unit trace carries no private choices and every event has positive sign. -/
theorem unit_trace {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros unit s m es t mt) :
    es.flatMap TeamRAM.Event.choices = [] ∧ ∀ e ∈ es, e.sign = .plus :=
  ⟨Pins.noChoices r (by decide),r.positive (by decide)⟩

/-- The native selector on a saved zero tag has exactly the returns of the unit branch.
The selected evaluation code is arbitrary. -/
theorem select_zero_check (f : BroadcastFrame) (eval : Code) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (stable : f.Stable (readings s))
    (zero : (m f.dst).val = 0) {b : ℕ} {ok : Prop}
    (h : NativeLinkCheck pub macros unit (Function.update s 10 (m f.dst)) m b ok) :
    NativeLinkCheck pub macros (select eval) s m (2+b) ok := by
  constructor
  · intro yes
    obtain ⟨es,t,r,ct⟩ := h.complete yes
    refine ⟨_,t,(select_iff f eval s m stable).mpr ⟨es,rfl, by simpa [zero] using r⟩,?_⟩
    change 1+(1+traceCost es) ≤ 2+b
    omega
  · intro es t mt r
    obtain ⟨fs,_,rr⟩ := (select_iff f eval s m stable).mp r
    simp only [zero, ite_true] at rr
    exact h.sound rr

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeValue
section
/-! # The signed native evaluator on the true processor initialization

Returning traces can be counted using either structured execution or the fetched opcode
table whenever the code has no early accepting halt. The input to the charged machine
is the actual concatenation of literal, exterior and secondary-pin segments of the
processors, followed in memory by zeros. The bijections retain every instruction event.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction
open scoped BigOperators

variable {w : ℕ} (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w)

/-- Structured returns and native acceptances indexed by their actual per-instruction
choice tapes are in bijection when success occurs at the fall-through halt. -/
noncomputable def returnAcceptEquiv (hc : c.withoutAccept = true) :
    Returns c pub mac s m ≃ NativeAccepts c pub mac s m := by
  let f (x : Returns c pub mac s m) : NativeAccepts c pub mac s m :=
    ⟨(x.val.1.map TeamRAM.Event.choices,x.val.1),x.property.execute⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    have he : x.val.1 = y.val.1 := congrArg (fun z => z.val.2) eq
    obtain ⟨_,ht,hm⟩ := x.property.eq_of_shared_events y.property
      (tail := []) (tail' := []) (by simp only [List.append_nil,he])
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  · intro y
    obtain ⟨⟨z,mz,run⟩,ht⟩ := (Code.execute_iff_runs hc).mp y.property
    exact ⟨⟨(y.val.2,z,mz),run⟩,Subtype.ext (Prod.ext ht rfl)⟩

/-- The accepting history and its private choice tapes are exactly the recorded
history and its event-by-event choice projection. -/
theorem returnAcceptEquiv_val (hc : c.withoutAccept = true) (x : Returns c pub mac s m) :
    (returnAcceptEquiv c pub mac s m hc x).val = (x.val.1.map TeamRAM.Event.choices,x.val.1) := rfl

/-- Passing from returning traces with a final state to accepting traces preserves
the exact integer sum. -/
theorem nativeAccepts_eq_return_sum (hc : c.withoutAccept = true)
    [Fintype (Returns c pub mac s m)] [Fintype (NativeAccepts c pub mac s m)] :
    (∑ z : NativeAccepts c pub mac s m, pathWeight z.val.2) =
      ∑ x : Returns c pub mac s m, pathWeight x.val.1 := by
  rw [← (returnAcceptEquiv c pub mac s m hc).sum_comp (fun z => pathWeight z.val.2)]
  rfl

variable {L : Pins.Layout} (fields : Pins.ProcessorFields L)

/-- Initial shared memory on the literal, exterior and pin input of the processors. -/
def processorMemory (w : ℕ) : Memory w :=
  RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header)

/-- The paper's charged machine input with the actual finite opcode table, entry PC
zero, live registers and full physical processor header. -/
def processorMachine : MachineInput w (TeamOpcode.State w (c.slots+1) 64) where
  program := c.program.fetch pub mac
  start := ⟨0,s⟩
  inputSize := fields.header.length
  header := TeamTapeInputEmit.headerWord w fields.header

variable (ticks burst clock : ℕ)

/-- The native paths at any cutoff are exactly the accepting traces that obey all
three physical budgets, even for a code with an early accepting instruction. -/
def boundedAcceptEquiv :
    {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock where
  toFun z := ⟨z.val.val.2,(TeamRAM.execute_spec z.val.property).2.2.symm ▸ z.val.property,z.property⟩
  invFun p := ⟨⟨(p.val.map TeamRAM.Event.choices,p.val),p.property.1⟩,p.property.2⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (TeamRAM.execute_spec z.val.property).2.2 rfl))
  right_inv _ := rfl

variable (hc : c.withoutAccept = true)
    (budget : ∀ x : Returns c pub mac s (processorMemory fields w), Within ticks burst clock x.val.1)

/-- When each returning trace fits the charged budgets, dropping the redundant
tape and inserting its budget proof is an equivalence to the genuine RAM paths. -/
noncomputable def acceptNativePathEquiv :
    NativeAccepts c pub mac s (processorMemory fields w) ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock := by
  let e : NativeAccepts c pub mac s (processorMemory fields w) ≃
      {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} :=
    { toFun z := ⟨z,by
        obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs hc).mp z.property
        exact budget ⟨(z.val.2,t,mt),run⟩⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (boundedAcceptEquiv c pub mac s fields ticks burst clock)

/-- The signed history itself is unchanged by passing to the native bounded path. -/
theorem acceptNativePathEquiv_events (z : NativeAccepts c pub mac s (processorMemory fields w)) :
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget z).val = z.val.2 := rfl

include hc budget

/-- The charged finite-path theorem also makes the unrestricted returning family
finite on this input once all of its traces satisfy the cutoff. -/
theorem processorReturns_finite : Finite (Returns c pub mac s (processorMemory fields w)) :=
  Finite.of_equiv _ ((returnAcceptEquiv c pub mac s (processorMemory fields w) hc).trans
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget)).symm

/-- The actual charged native value equals the unrestricted signed sum over accepting
traces on the very same physical processor input. -/
theorem nativeValue_eq_accept_sum [Fintype (NativeAccepts c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ z : NativeAccepts c pub mac s (processorMemory fields w), pathWeight z.val.2 := by
  classical
  unfold nativeValue
  let := Fintype.ofFinite (NativePath (processorMachine c pub mac s fields) ticks burst clock)
  exact ((acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget).sum_comp
    (fun z => pathWeight z.val)).symm

/-- The charged machine value is the signed sum of structured returns with their
true chronological trace, post-registers and post-memory. -/
theorem nativeValue_eq_return_sum [Fintype (Returns c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ x : Returns c pub mac s (processorMemory fields w), pathWeight x.val.1 := by
  let := Fintype.ofEquiv _ (returnAcceptEquiv c pub mac s (processorMemory fields w) hc)
  exact (nativeValue_eq_accept_sum c pub mac s fields ticks burst clock hc budget).trans
    (nativeAccepts_eq_return_sum c pub mac s _ hc)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSelection
section
/-! # The signed path value of the native evaluator selector

The saved broadcast bit determines one branch. The selector preserves every accepted
choice tape, final outcome and path sign, charging only its load and conditional jump.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TeamContraction
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem tape_eq {c : Code} {s : Bank w} {m : Memory w} (z : NativeAccepts c pub macros s m) :
    z.val.2.map TeamRAM.Event.choices = z.val.1 := (TeamRAM.execute_spec z.property).2.2

private theorem eq_of_events {c : Code} {s : Bank w} {m : Memory w}
    {a b : NativeAccepts c pub macros s m} (h : a.val.2 = b.val.2) : a = b :=
  Subtype.ext (Prod.ext ((tape_eq a).symm.trans (by rw [h, tape_eq b])) h)

/-- The body selected by the word actually read at the first position of the saved prefix. -/
def selected (f : BroadcastFrame) (eval : Code) (m : Memory w) : Code :=
  if (m f.dst).val = 0 then unit else eval

private theorem selected_fallsThrough (f : BroadcastFrame) {eval : Code} (m : Memory w)
    (he : eval.withoutAccept = true) : (selected f eval m).withoutAccept = true := by
  unfold selected
  split <;> first | decide | exact he

private theorem select_fallsThrough {eval : Code} (he : eval.withoutAccept = true) :
    (select eval).withoutAccept = true := by
  simp only [select,Code.withoutAccept,show unit.withoutAccept = true by decide,he,Bool.and_self]

/-- The actual two unsigned dispatch events followed by the original branch history. -/
def dispatchEvents (f : BroadcastFrame) (m : Memory w) (es : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := branchRead f.dst m :: tick w :: es

private def enterSelector (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    NativeAccepts (select eval) pub macros s m := by
  let es := dispatchEvents f m z.val.2
  refine ⟨⟨es.map TeamRAM.Event.choices,es⟩,?_⟩
  obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (selected_fallsThrough f m he)).mp z.property
  exact ((select_iff f eval s m h).mpr ⟨_,rfl,r⟩).execute

/-- The complete selector and its genuinely chosen branch have the same accepting paths
including all private choice blocks. Only two initial deterministic events are added. -/
noncomputable def selectorEquiv (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true) :
    NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m ≃
      NativeAccepts (select eval) pub macros s m := by
  refine Equiv.ofBijective (enterSelector f h he) ⟨?_,?_⟩
  · intro a b eq
    apply eq_of_events
    have same : dispatchEvents f m a.val.2 = dispatchEvents f m b.val.2 :=
      congrArg (fun z => z.val.2) eq
    simpa only [dispatchEvents,List.cons.injEq,true_and] using same
  · intro z
    obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (select_fallsThrough he)).mp z.property
    obtain ⟨fs,eq,next⟩ := (select_iff f eval s m h).mp r
    exact ⟨⟨⟨_,fs⟩,next.execute⟩,eq_of_events eq.symm⟩

/-- The event-list projection of the dispatch bijection. -/
theorem selectorEquiv_events (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    ((selectorEquiv f h he) z).val.2 = dispatchEvents f m z.val.2 := rfl

/-- Dispatch preserves all per-path signs even if the selected branch contains private calls. -/
theorem selector_signed (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    [Fintype (NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m)]
    [Fintype (NativeAccepts (select eval) pub macros s m)] :
    (∑ z : NativeAccepts (select eval) pub macros s m, pathWeight z.val.2) =
      ∑ z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m, pathWeight z.val.2 := by
  rw [← (selectorEquiv f h he).sum_comp (fun z => pathWeight z.val.2)]
  apply Finset.sum_congr rfl
  intro z _
  rw [selectorEquiv_events]
  simp [dispatchEvents,pathWeight,branchRead,tick,TeamRAM.Sign.value]

/-- Every actually accepted unit history has path weight one. -/
theorem unit_weight {s : Bank w} {m : Memory w} (z : NativeAccepts unit pub macros s m) :
    pathWeight z.val.2 = 1 := by
  obtain ⟨⟨_,_,r⟩,_⟩ := (Code.execute_iff_runs (c := unit) (by decide)).mp z.property
  have plus := (unit_trace r).2
  generalize he : z.val.2 = es at plus ⊢
  clear he
  induction es with
  | nil => rfl
  | cons a es ih =>
    change (a.sign.value * pathWeight es) = 1
    rw [plus a (by simp)]
    exact (one_mul _).trans (ih (fun e h => plus e (by simp [h])))

/-- The total signed unit contribution is the Boolean indicator of the physical test. -/
theorem unit_signed {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (h : NativeLinkCheck pub macros unit s m bound test) [Fintype (NativeAccepts unit pub macros s m)] :
    (∑ z : NativeAccepts unit pub macros s m, pathWeight z.val.2) = if test then 1 else 0 := by
  simp only [unit_weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← Nat.card_eq_fintype_card,native_check_card h (by decide) (by decide)]
  split <;> rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit
section
/-! # Actual broadcast dispatch on the unit branch

The branch bit is read from the reference incident block and copied into scratch.
Both the exterior zero test and the live-column comparison refer to the original
physical input. The only array which may be after the copy is the advised column.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Pins
variable {w : ℕ}

private theorem copied_pinFrame (f : BroadcastFrame) (L : Layout) {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (p : Frame L pub m) : Frame L pub (f.copied m f.header) := by
  have before (j : ℕ) (hj : j ≤ 24) : frameField pub (f.copied m f.header) j = frameField pub m j :=
    f.copied_before m _ _ (by have := fit.frame; omega)
  exact ⟨(before _ (by decide)).trans p.team,(before _ (by decide)).trans p.teams,
    (before _ (by decide)).trans p.processors,(before _ (by decide)).trans p.literal,
    (before _ (by decide)).trans p.link,(before _ (by decide)).trans p.ibase,
    (before _ (by decide)).trans p.hbase,(before _ (by decide)).trans p.width,
    (before _ (by decide)).trans p.starbase⟩

private theorem copied_unit_iff (f : BroadcastFrame) (L : Layout) {base : ℕ} (fit : f.Fits w base)
    (m mu : Memory w) (copied : readings mu = f.copied (readings m) f.header)
    (live : L.processors*L.stride ≤ f.dst) (room : L.width ≤ L.count)
    (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) :
    UnitTest f L mu ↔ UnitTest f L m := by
  have atAddr (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.capacity) :
      readings mu (f.addr v j) = readings m (f.addr v j) := by
    rw [copied]
    exact f.copied_before _ _ _ ((f.addr_lt_input fit hv hd hj).trans_le (fit.input.trans
      (by have := fit.frame; omega)))
  have match_iff (i : ℕ) (hi : i < L.width) : pinMatch L mu i ↔ pinMatch L m i := by
    unfold pinMatch
    rw [←Fin.val_inj,←Fin.val_inj]
    change (readings mu _ = readings mu _) ↔ (readings m _ = readings m _)
    rw [copied, f.copied_before _ _ _ ((livePinAddress_lt L (hi.trans_le room)).trans_le live)]
    have preserved : f.copied (readings m) f.header (L.starbase+i) = readings m (L.starbase+i) := by
      unfold BroadcastFrame.copied
      split_ifs with h <;> first | rfl | omega
    rw [preserved]
  exact and_congr (forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
    forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by rw [atAddr v hv hd j hj])
    (forall_congr' fun _ => forall_congr' fun i => forall_congr' fun hi => match_iff i hi)

private theorem agrees_of_unit (f : BroadcastFrame) {w base} (fit : f.Fits w base) {L : Layout} {m : Memory w}
    (yes : UnitTest f L m) : f.Agrees (readings m) := by
  intro v hv hd j hj
  have partner := f.partner_spec fit.three
  rw [yes.1 _ hv hd j (Nat.zero_le _) (hj.trans_le fit.cap),
    yes.1 _ partner.2 partner.1 j (Nat.zero_le _) (hj.trans_le fit.cap)]

/-- On the physical reference tag zero, the broadcast and full selector accept precisely
the original all-zero incident blocks and the original distinguished column. Both
tests use the actual input bank, and the only memory effect is the public header copy. -/
theorem broadcast_unit (f : BroadcastFrame) (L : Layout) (eval : Code)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (zero : readings m (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings m)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub macros (.seq readBroadcast (select eval)) s m (f.readTicks+(2+unitBudget f L))
      (UnitTest f L m) (fun z => z.mem = f.copied (readings m) f.header) := by
  have ht : 0 < L.teams := by
    have e := frame.teams.symm.trans image.2.1
    rw [e]; exact (by have := fit.three; omega)
  have live : L.processors*L.stride ≤ f.dst := by
    have np := frame.processors.symm.trans image.2.2.1
    have nl := frame.literal.symm.trans image.2.2.2.1
    have nt := frame.teams.symm.trans image.2.1
    have nk := frame.link.symm.trans image.2.2.2.2.1
    have stride : L.stride = f.stride := by simp [Layout.stride,Layout.offset,BroadcastFrame.stride,nl,nt,nk]; omega
    rw [np,stride]
    exact fit.input.trans (by have := fit.frame; omega)
  have hf : readings pub 0 + 24 < 2^w := by have h := fit.frame; have ho := fit.out; change (pub 0).val + 24 < _; omega
  have bcast := readBroadcast_test f pub macros s m image fit bits
  have stage (t : Bank w) (mu : Memory w)
      (post : f.Stable (readings t) ∧ readings mu = f.copied (readings m) f.header) :
      TestRun pub macros (select eval) t mu (2+unitBudget f L) (UnitTest f L m)
        (fun z => z.mem = f.copied (readings m) f.header) := by
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      rw [post.2,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    have check := unit_check f L pub macros (Function.update t 10 (mu f.dst)) mu
      (post.2 ▸ f.copied_image fit image _) fit (post.2 ▸ copied_pinFrame f L fit frame) hf ht hs hc pins
    have selected := select_zero_check f eval pub macros t mu post.1 at0 check
    have same := copied_unit_iff f L fit m mu post.2 live room apart
    constructor
    · intro yes
      obtain ⟨fs,z,r,cap⟩ := selected.complete (same.mpr yes)
      exact ⟨fs,z,mu,r,cap,post.2⟩
    · intro fs z mz r
      obtain ⟨rfl,test⟩ := selected.sound r
      exact ⟨same.mp test,post.2⟩
  have full := bcast.seq stage
  exact ⟨fun yes => full.complete ⟨agrees_of_unit f fit yes,yes⟩,
    fun r => ⟨(full.sound r).1.2,(full.sound r).2⟩⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeUnitWiring
section
/-! # The unit column on actual wired inputs

All teams inspect their incident blocks in the single exterior assignment. Their product
therefore has only one surviving exterior assignment. Its contribution is the standard
basis column selected by the stored distinguished pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- One team's unit test on the original exterior assignment and the live pin. -/
def LocalUnit (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) : Prop :=
  (∀ v : Fin (R+1), ∀ hv : u ≠ v, ∀ a : Fin r, ∀ b : Fin link, ext (blockOf u v hv,a,b) = false) ∧
    (u = 0 → pin = advised)

/-- All local tests refer to the same exterior wires and the same distinguished column. -/
theorem forall_localUnit (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) :
    (∀ u, LocalUnit u pin advised ext) ↔ ext = (fun _ => false) ∧ pin = advised := by
  constructor
  · intro h
    refine ⟨?_,(h 0).2 rfl⟩
    funext i
    obtain ⟨⟨⟨u,v⟩,lt⟩,a,b⟩ := i
    simpa only [blockOf, dite_eq_left lt] using (h u).1 v lt.ne a b
  · rintro ⟨rfl,rfl⟩ u
    exact ⟨fun _ _ _ _ => rfl,fun _ => rfl⟩

/-- Contracting the exact zero-one contributions over all exterior wires gives the
distinguished unit column, including the case of a zero-bit live pin. -/
theorem unit_column (pin advised : Fin d → Bool) :
    (∑ ext : Exterior R r link → Bool, ∏ u : Fin (R+1), if LocalUnit u pin advised ext then (1 : ℤ) else 0) =
      if pin = advised then 1 else 0 := by
  simp_rw [Fintype.prod_boole,forall_localUnit]
  by_cases eq : pin = advised <;> simp [eq,Finset.sum_ite_eq']

variable (G : Wiring R r t d link inner n Edge)

/-- On actual processor fields, the combined native unit test sees exactly the shared
incident wires and the advised pin. The two endpoint orders of a block share its bits. -/
theorem Wiring.unitTest_iff (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 0 < w) (room : d ≤ r*(G.program.length+t)) :
    UnitTest (G.transferFrame u header dst) (G.pinLayout u ibase hbase starbase) m ↔ LocalUnit u pin advised ext := by
  refine and_congr ?_ (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference
    (Nat.one_lt_pow hw.ne' (by decide)) room)
  let f := G.transferFrame u header dst
  have read (v : Fin (R+1)) (hd : u ≠ v) (pos : Fin (r*link)) :
      readings m (f.addr v pos.val) = (ext (blockOf u v hd,finProdFinEquiv.symm pos)).toNat :=
    G.read_exterior_val hw u v hd pin ext ibase hbase starbase m physical pos
  constructor
  · intro zero v hd a b
    let pos := finProdFinEquiv (a,b)
    have cap : pos.val < f.capacity := by simp [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm]
    have z := zero v.val v.isLt (fun e => hd (Fin.ext e.symm)) pos.val (Nat.zero_le _) cap
    change readings m (f.addr v pos.val) = 0 at z
    rw [read v hd pos,show finProdFinEquiv.symm pos = (a,b) from finProdFinEquiv.symm_apply_apply _] at z
    cases h : ext (blockOf u v hd,a,b) <;> simp_all
  · intro zero v hv hd j _ hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hd (congrArg Fin.val eq.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    change readings m (f.addr v' pos.val) = 0
    rw [read v' ne pos,show ext (blockOf u v' ne,finProdFinEquiv.symm pos) = false from zero _ ne _ _]
    rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireRelay
section
/-! # The native relay test on the two physical message positions

Each routed data bit occurs once on each side of its relay. Reading the two
computed addresses in the relay's own RAM gives exactly the pair compared by
the global message check. Both words are genuine Boolean values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Reading a routed address at the relay gives the appropriate physical message
variable, even though the leg is indexed by its logical endpoint. -/
theorem TransferBank.read_relay_hop (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  have hd := hop_ne_relay p
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  have neq : v.val ≠ u.val := fun he => hd (Fin.ext he.symm)
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_eq_right neq]
  exact G.read_message_leg L v u hd.symm pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p (blockOf_swap ..) (readings A.pub) A.schedule.table f5

/-- Equality of the two initialized physical words at the checked quotient is
equivalent to equality of the two legs of this bit in the abstract routing message. -/
theorem TransferBank.relay_hop_iff (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2)) ↔
      (L.exteriorEquiv ext).hop u v p =
        (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  let p' := otherHop L.three L.width p
  have hr := A.read_relay_hop hw p'
  change readings A.mem (routedAddress (readings A.pub) (readings A.mem) p.1 v u (p.2.val/((R+1)-2))) = _ at hr
  rw [RelayWordAgrees,A.read_relay_hop hw p,hr]
  have inj : Function.Injective Bool.toNat := by decide
  exact ⟨fun h => inj h.1,fun h => ⟨congrArg Bool.toNat h,Bool.toNat_lt _⟩⟩

/-- On all relays together, the individual native tests impose precisely the
relay clause of the global physical-assignment check. -/
theorem transfer_relays_iff (hw : 0 < w) (A : ∀ v, TransferBank G pin ext L.width w L.header v) :
    (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
      RelayWordAgrees (readings (A v).pub) (readings (A v).mem) u v p.1 (p.2.val / ((R+1)-2))) ↔
      ∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
        (L.exteriorEquiv ext).hop u v p = (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  exact forall_congr' fun u => forall_congr' fun v => forall_congr' fun p => (A v).relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireBroadcast
section
/-! # Equivalence of the physical broadcast comparison and the message check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

private theorem incident_block {R : ℕ} (u v : Fin (R+1)) (h : u ≠ v) :
    Incident u (blockOf u v h) := by unfold blockOf; split <;> simp [Incident]

private theorem exists_partner {R : ℕ} {u : Fin (R+1)} {b : Block (R+1)} (hu : Incident u b) :
    ∃ (v : Fin (R+1)) (h : u ≠ v), blockOf u v h = b := by
  obtain ⟨⟨x,y⟩,hxy⟩ := b
  rcases hu with rfl | rfl
  · exact ⟨y,hxy.ne,by simp [blockOf,hxy]⟩
  · exact ⟨x,hxy.ne.symm,by simp [blockOf,not_lt_of_gt hxy]⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The concrete header check in one team compares precisely the broadcasts
of its incident blocks. The reference partner is the one selected by the native code. -/
theorem TransferBank.broadcast_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) :
    (G.transferFrame u L.header A.dst).Agrees (readings A.mem) ↔
      ∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header A.dst
  have hv := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,hv.2⟩
  have hp : u ≠ partner := fun h => hv.1 (congrArg Fin.val h.symm)
  have read (v : Fin (R+1)) (h : u ≠ v) (i : Fin L.header) :
      readings A.mem (f.addr v i) = ((L.exteriorEquiv ext).broadcast (blockOf u v h) i).toNat :=
    G.read_message_header L u v h pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  constructor
  · intro h b c hb hc
    obtain ⟨v,hd,rfl⟩ := exists_partner hb
    obtain ⟨z,he,rfl⟩ := exists_partner hc
    funext i
    have hr (v : Fin (R+1)) (hd : u ≠ v) :
        ((L.exteriorEquiv ext).broadcast (blockOf u v hd) i).toNat =
          ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
      (read v hd i).symm.trans ((h v v.isLt (fun he => hd (Fin.ext he.symm)) i i.isLt).trans (read partner hp i))
    have hx := (hr v hd).trans (hr z he).symm
    have inject : Function.Injective Bool.toNat := by decide
    exact inject hx
  · intro h v hv hd j hj
    let z : Fin (R+1) := ⟨v,hv⟩
    have hz : u ≠ z := fun he => hd (congrArg Fin.val he.symm)
    let i : Fin L.header := ⟨j,hj⟩
    have he := congrFun (h _ _ (incident_block u z hz) (incident_block u partner hp)) i
    exact (read z hz i).trans ((congrArg Bool.toNat he).trans (read partner hp i).symm)

/-- Running the physical header comparison at all teams is precisely the common
broadcast condition of the global message check. -/
theorem transfer_broadcasts_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u, (G.transferFrame u L.header (A u).dst).Agrees (readings (A u).mem)) ↔
      LocalBroadcast (L.exteriorEquiv ext).broadcast :=
  forall_congr' (fun u => (A u).broadcast_iff hw)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWirePadding
section
/-! # Padding scans of the physical routing blocks

The scan begins immediately after both directed legs. Its endpoint is the actual
processor count times the link width. In either orientation these are exactly
the padding components of the corresponding unordered block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Scanning one partner's physical suffix is equivalent to requiring all padding
variables in the associated unordered message block to be zero. -/
theorem TransferBank.padding_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (v : Fin (R+1)) (hd : u ≠ v) :
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v ↔
      ∀ i : Fin (L.slack (blockOf u v hd)), (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false := by
  intro f
  let b := blockOf u v hd
  let start := L.header + (legLoad L.three L.width b.val.1 b.val.2 + legLoad L.three L.width b.val.2 b.val.1)
  have hs : f.usedPrefix A.schedule.fit L.width v = start := by
    change L.header + legLoad L.three L.width u v + legLoad L.three L.width v u = _
    by_cases huv : u < v <;> simp [start,b,blockOf,huv,Nat.add_assoc,Nat.add_comm]
  have cap : f.capacity = r*link := Nat.mul_comm ..
  have room : start ≤ r*link := by simpa only [start,Nat.add_assoc] using L.fits b
  have len : L.slack b = r*link-start := by simp only [WireLayout.slack,start,Nat.add_assoc]
  have read (i : Fin (L.slack b)) : readings A.mem (f.addr v (start+i.val)) =
      ((L.exteriorEquiv ext).padding ⟨b,i⟩).toNat := by
    simpa only [start,b,f,BroadcastFrame.addr,Wiring.transferFrame,Nat.add_assoc] using
      G.read_message_padding L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  rw [hs]
  constructor
  · intro h i
    apply Bool.toNat_eq_zero.mp
    rw [← read i]
    apply h _ (Nat.le_add_right ..)
    have hi : i.val < r*link-start := len ▸ i.isLt
    omega
  · intro h j hstart hj
    let i : Fin (L.slack b) := ⟨j-start,by rw [len]; omega⟩
    have he : start+i.val = j := Nat.add_sub_of_le hstart
    exact he ▸ (read i).trans (Bool.toNat_eq_zero.mpr (h i))

/-- All teams' actual suffix scans check exactly all global padding bits. -/
theorem transfer_padding_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u v : Fin (R+1), u ≠ v →
      let f := G.transferFrame u L.header (A u).dst
      f.ZeroFrom (readings (A u).mem) (f.usedPrefix (A u).schedule.fit L.width v) v) ↔
      ∀ i, (L.exteriorEquiv ext).padding i = false := by
  constructor
  · intro h i
    obtain ⟨⟨⟨u,v⟩,huv⟩,i⟩ := i
    have hp := ((A u).padding_iff hw v huv.ne).mp (h u v huv.ne)
    have hb : blockOf u v huv.ne = ⟨(u,v),huv⟩ := by simp [blockOf,huv]
    rw [hb] at hp
    exact hp i
  · intro h u v hd
    exact ((A u).padding_iff hw v hd).mpr fun _ => h _

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireChecks
section
/-! # Reading the complete routing condition in the actual team memories

The fixed header is read at one block. A source reads the payload at its
oriented leg, the intermediate team reads both addressed copies, and the
remaining slots are checked at the physical padding positions. These five
families of memory conditions have exactly one shared exterior assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The source end of the directed leg reads its own initialized RAM word at the
actual frame and table address. -/
theorem TransferBank.read_source_hop (hw : 0 < w) {u v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_true]
  exact G.read_message_leg L u v (hop_ne_relay p) pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p rfl (readings A.pub) A.schedule.table f5

/-- The successive native snapshots, each preserving its own processor input and
scheduling table. Every used leg may be read at a different instant. -/
structure WireSnapshots (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Input to the header check at each team. -/
  header : ∀ u, TransferBank G pin ext L.width w L.header u
  /-- Memory from which the source bit is read. -/
  source : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header u
  /-- Memory used in each comparison of two routed positions. -/
  relay : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header v
  /-- Memory at the beginning of a complete suffix scan. -/
  padding : ∀ u, TransferBank G pin ext L.width w L.header u

/-- Validity of all five physical predicates at their own snapshots. -/
def WireSnapshots.Passes (S : WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (∀ u, (G.transferFrame u L.header (S.header u).dst).Agrees (readings (S.header u).mem)) ∧
  (∀ i : Fin L.header, readings (S.header b.val.1).mem
    (physicalBitAddress b.val.1 (R+1) (G.program.length+t) link b.val.2 i) = (header i).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v), u = sourceTeam high u p.1 p.2.val →
    let A := S.source u v p
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      (payload (min u p.1) (max u p.1) p.2.val).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
    let A := S.relay u v p
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) ∧
  (∀ u v : Fin (R+1), u ≠ v →
    let A := S.padding u
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v)

/-- Different native scratch states give the same five predicates on the one
shared exterior assignment. -/
theorem WireSnapshots.passes_iff (hw : 0 < w) (S : WireSnapshots G pin ext L w)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    S.Passes fixed header high payload ↔ Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) := by
  have inj : Function.Injective Bool.toNat := by decide
  have hf : blockOf fixed.val.1 fixed.val.2 fixed.property.ne = fixed := by
    obtain ⟨⟨u,v⟩,h⟩ := fixed
    simp [blockOf,h]
  let B := S.header fixed.val.1
  have hheader (i : Fin L.header) := G.read_message_header L fixed.val.1 fixed.val.2 fixed.property.ne
    pin ext B.ibase B.hbase B.starbase B.mem B.physical hw i
  simp only [hf] at hheader
  rw [WireSnapshots.Passes, Checks, transfer_broadcasts_iff hw S.header, transfer_padding_iff hw S.padding]
  constructor
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,funext fun i => inj ((hheader i).symm.trans (atFixed i)),
      fun u v p hs => inj (((S.source u v p).read_source_hop hw p).symm.trans (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mp (relays u v p),padding⟩
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,fun i => (hheader i).trans (congrArg Bool.toNat (congrFun atFixed i)),
      fun u v p hs => ((S.source u v p).read_source_hop hw p).trans (congrArg Bool.toNat (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mpr (relays u v p),padding⟩

/-- A single team-bank snapshot for all the physical checks. -/
def WireSnapshots.common (A : ∀ u, TransferBank G pin ext L.width w L.header u) : WireSnapshots G pin ext L w :=
  ⟨A,fun u _ _ => A u,fun _ v _ => A v,A⟩

/-- Validity of the physical tests when each team uses one common bank snapshot. -/
abbrev PhysicalWireChecks (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (WireSnapshots.common A).Passes fixed header high payload

/-- At a common bank snapshot the physical RAM checks are equivalent to the
abstract message predicates. -/
theorem physicalWireChecks_iff (hw : 0 < w) (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    PhysicalWireChecks A fixed header high payload ↔
      Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) :=
  (WireSnapshots.common A).passes_iff hw fixed header high payload

/-- Even when the initialized banks and scratch states depend on the proposed physical
bits, exactly one exterior assignment passes all word-RAM checks for a fixed term. -/
theorem existsUnique_physicalWireChecks (hw : 0 < w)
    (A : ∀ (ext : Exterior R r link → Bool) u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∃! ext, PhysicalWireChecks (A ext) fixed header high payload := by
  obtain ⟨e,pass,unique⟩ := L.existsUnique_exterior fixed header high payload
  refine ⟨e,(physicalWireChecks_iff hw _ ..).mpr pass,fun ext h => ?_⟩
  exact unique ext ((physicalWireChecks_iff hw _ ..).mp h)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireSnapshots
section
/-! # Exterior multiplicity during a sequence of native checks

Scratch memory can change between the source, relay, and padding instructions.
Each snapshot records the currently initialized input and scheduling table. The
same exterior assignment is therefore read throughout all of these checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- In a finite sum over the actual processor-by-partner exterior variables, the
unique passing histories contribute the selected term once, in any additive monoid. -/
theorem sum_physical_snapshots {M : Type*} [AddCommMonoid M] (hw : 0 < w)
    (S : ∀ ext : Exterior R r link → Bool, WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (value : M) :
    (∑ ext : Exterior R r link → Bool, if (S ext).Passes b header high payload then value else 0) = value := by
  obtain ⟨chosen,pass,unique⟩ := L.existsUnique_exterior b header high payload
  have h (ext : Exterior R r link → Bool) : (S ext).Passes b header high payload ↔ ext = chosen :=
    ((S ext).passes_iff hw ..).trans ⟨unique ext, fun he => he ▸ pass⟩
  simp only [h]
  simp

/-- Summing over all original exterior assignments and over the fully assigned
expansion terms returns exactly the original sum. Each term may have its own
leg widths, broadcast payload, and scratch snapshots throughout the checks. -/
theorem sum_expansion_snapshots {M ι : Type*} [AddCommMonoid M] [Fintype ι] (hw : 0 < w)
    (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → M) :
    (∑ ext : Exterior R r link → Bool, ∑ i : ι,
      if (S i ext).Passes (b i) (header i) (high i) (payload i) then value i else 0) = ∑ i, value i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_physical_snapshots hw (S i) (b i) (header i) (high i) (payload i) (value i)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireNative
section
/-! # Native success and soundness at the logical message coordinates

The compiled header, relay and padding instruction fragments return on exactly
their local clauses of the exterior assignment. Their original time bounds
and final memory properties are retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
  {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)

/-- Native header-copy and comparison on an actual processor input, at its proved
clock, return exactly when the incident messages have one common broadcast. -/
theorem TransferBank.native_broadcast (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    TestRun A.pub macros readBroadcast s A.mem f.readTicks
      (∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c)
      (fun z => f.Stable z.reg ∧ z.mem = f.copied (readings A.mem) f.header) := by
  intro f
  have hp := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,hp.2⟩
  have hd : u ≠ v := fun he => hp.1 (congrArg Fin.val he.symm)
  have bits : f.ReferenceBits (readings A.mem) := by
    intro j hj
    exact (G.read_message_header L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical
      hw ⟨j,hj⟩).trans_lt (Bool.toNat_lt _)
  exact (readBroadcast_test f A.pub macros s A.mem A.schedule.frame A.schedule.fit bits).mono
    le_rfl (A.broadcast_iff hw) (fun _ h => h)

/-- Native scan over all incident padding positions. Every return validates the typed
padding bits, and zero padding supplies a returning run within the same cost. -/
theorem TransferBank.native_padding (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    NativeLinkCheck A.pub macros checkPadding s A.mem
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ (v : Fin (R+1)) (hd : u ≠ v) (i : Fin (L.slack (blockOf u v hd))),
        (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false) := by
  intro f
  have h := checkPadding_schedule f A.pub macros s A.mem A.schedule.frame A.schedule.fit L.width
    A.schedule.table A.schedule.pair A.schedule.capacity
  constructor
  · intro good
    exact h.complete (fun v hv => ((A.padding_iff hw v (fun h => hv (congrArg Fin.val h.symm)))).mpr (good v _))
  · intro es q m run
    obtain ⟨hm,pass⟩ := h.sound run
    exact ⟨hm, fun v hd => (A.padding_iff hw v hd).mp (pass v (fun eq => hd (Fin.ext eq.symm)))⟩

/-- On an initialized public scheduling table the actual relay code tests the two
copies of every oriented message bit. The frame bounds apply at the real RAM word width. -/
theorem TransferBank.native_relays (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (l : TableLayout) (row : ℕ → TableRow) (hcount : l.teams = R+1)
    (hwidth : L.width = fun a b => l.widthMatrix row (Fin.cast hcount.symm a) (Fin.cast hcount.symm b))
    (al : l.Allocated w) (fit : l.RowsFit w row) (base : (A.pub 0).val = l.frame)
    (fields : l.frameFields (readings A.mem))
    (widths : ∀ i < l.teams^2, readings A.mem (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun x y => l.partnerLength row x u.val y)
      (readings A.pub) (readings A.mem) u.val) :
    let len := fun x y => l.partnerLength row x u.val y
    TestRun A.pub macros checkRelays s A.mem (relayCheckCost l.teams len)
      (∀ (x : Fin (R+1)) (p : Hop L.three L.width x u),
        (L.exteriorEquiv ext).hop x u p = (L.exteriorEquiv ext).hop p.1 u (otherHop L.three L.width p))
      (RelayState l (readings A.mem) u.val l.teams) := by
  intro len
  obtain ⟨frame,teams,count,records,widthsBase,offsets,used,ordinals⟩ := l
  change teams = R+1 at hcount
  subst teams
  let l : TableLayout := ⟨frame,R+1,count,records,widthsBase,offsets,used,ordinals⟩
  have hmat : L.width = l.widthMatrix row := hwidth
  have chk := checkRelays_test A.pub macros al row s A.mem fit base fields A.schedule.frame.1 u.isLt widths space
  apply chk.mono le_rfl _ (fun _ h => h)
  refine (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).trans ?_
  rw [← hmat]
  exact forall_congr' fun x => forall_congr' fun p => A.relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI
end
