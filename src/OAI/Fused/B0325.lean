-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0313
import OAI.Fused.B0076x4
import OAI.Fused.B0250
import OAI.Fused.B0283x0
import OAI.Fused.B0295x0
import OAI.Computability.BorderVNP.TransmissionSiteProcessor
import OAI.Fused.B0254
import OAI.Fused.B0248x2
import OAI.Fused.B0294x0

-- SOURCE OAI.Computability.BorderVNP.TransmissionJointPacket
section
/-! # Boot, physical packet gather and extended-frame installation before the signed selector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The actual signed-entry verifier, its query-address list, the 81 extended-frame
words, and its selected H* index in one canonical packet. -/
def ReferencePacket.ofCircuit {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) : ReferencePacket w d :=
  ⟨DiagonalResidueRAM.payload w base start c src, extension, star⟩

/-- The certificate charge counts six header words, three words per shared gate, one
word per public query address, 81 extension words, and one bit per reference position. -/
theorem ReferencePacket.certificate_charge {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    (ReferencePacket.ofCircuit base start c src extension star).bits.length =
      w*(6+3*gates+q+81)+d := by
  rw [ReferencePacket.bits_length, ReferencePacket.offset]
  change w*((DiagonalResidueRAM.payload w base start c src).length+81)+d = _
  rw [DiagonalResidueRAM.payload_length]

/-- A word-space budget for all three fixed startup fragments, in actual charged ticks. -/
def jointBudget (count w : ℕ) : ℕ :=
  126+(literalAdviceSetup.slots+count*(literalAdviceBit.slots+1)+1)+(ExtendedFrame.setup.slots+8*81*(w+1)+8)

/-- Both the literal bits and the real boot/gather/install ticks have one common
explicit charge, linear in gate count, query arity and pin width at a fixed RAM width. -/
theorem ReferencePacket.joint_charge_le {q v gates w d : ℕ} (base start : ℕ)
    (c : BooleanTranscript.Circuit (Fin q ⊕ Fin v) gates) (src : Fin q → ℕ)
    (extension : Fin 81 → Word w) (star : Fin d → Bool) :
    let bits := (ReferencePacket.ofCircuit base start c src extension star).bits.length
    jointBudget bits w + bits ≤ 4096*(w+1)*(gates+q+d+1) := by
  intro bits
  have count : bits = w*(6+3*gates+q+81)+d := ReferencePacket.certificate_charge ..
  have setup : literalAdviceSetup.slots ≤ 100 := by decide
  have copy : literalAdviceBit.slots+1 ≤ 16 := by decide
  have frame : ExtendedFrame.setup.slots ≤ 64 := by decide
  have ht := Nat.mul_le_mul_left bits copy
  unfold jointBudget
  rw [count] at ht ⊢
  nlinarith

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Starting in the actual RAM initialized by the contracted processor tapes, the three
native fragments install the public scalar frame, preserve the original processor inputs,
deliver the packed residue certificate, and keep the true reference H* available.
Only the specified scalar operands and numeric memory bounds are assumed at entry. -/
theorem jointPacket_run_coreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
  intro G L F p initial scalar physicalRoom adviceRoom frameRoom offset count star
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac s initial (by have := frameRoom.frameBound; omega)
  have bootFields : PacketFrame L f A p.entry.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact physicalRoom.input
  have bootInput : F.ContainsInput mb := (F.containsInput_initial w).boot pub 31 inputRoom
  have gather := gather_adviceWith physical P (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase pub mac b mb f A
    bootFields.broadcast bootFields.pins bootInput bootFields.advice physicalRoom adviceRoom offset
  obtain ⟨gs,z,mz,gatherRun,gc,image,readSite⟩ := gather.complete trivial
  change readings mz = A.copied f (readings mb) A.count at image
  have gatheredFields : PacketFrame L f A p.entry.length w (readings pub) (readings mz) := by
    apply bootFields.congr
    intro i hi
    exact (congrFun image _).trans (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i hi))
  have gatheredInput : F.ContainsInput mz := by
    intro j hj
    apply Fin.ext
    exact (congrFun image j).trans ((A.copied_outside f (readings mb)
      (adviceRoom.sourceDisjoint j (by rwa [← scalar.input_extent,←F.header_length]))).trans
        (congrArg Fin.val (bootInput j hj)))
  have procs : f.processors = r := bootFields.broadcast.2.2.1.symm.trans bootFields.pins.processors
  have all (i : ℕ) (hi : i < p.bits.length) : (mz (A.dst+i)).val = (p.bits[i]?.getD false).toNat := by
    have hi' := hi.trans_le count
    let j : Fin r := ⟨i,procs ▸ hi'.trans_le adviceRoom.count⟩
    have h := readSite j hi'
    change (mz (A.dst+i)).val = (TeamTapeInputEmit.word w (p.bits[i]?.getD false).toNat).val at h
    have small : (p.bits[i]?.getD false).toNat < 2^w :=
      (Bool.toNat_le _).trans_lt (by have := frameRoom.frameBound; omega)
    exact h.trans (Nat.mod_eq_of_lt small)
  obtain ⟨entryBits,extBits,refBits⟩ := p.word_banks mz A.dst all
  obtain ⟨is,y,install,ic,_⟩ := ExtendedFrame.install_run pub mac z mz A.dst p.entry.length p.extension
    gatheredFields.extension frameRoom extBits
  let mt := ExtendedFrame.installed mz (pub 0).val p.extension
  have outside (j : ℕ) (h : j < (pub 0).val+31 ∨ (pub 0).val+112 ≤ j) : mt j = mz j :=
    ExtendedFrame.installed_outside mz (pub 0).val p.extension j h
  have run : Runs pub mac Evaluator.unitStartup s initial (bs++(gs++is)) y mt := boot.seq (gatherRun.seq install)
  refine ⟨_,_,_,run,?_,run.unsigned_events (by decide),?_,?_,ExtendedFrame.installed_at mz (pub 0).val p.extension,?_,?_,?_⟩
  · rw [show traceCost (bs++(gs++is)) = traceCost bs + traceCost (gs++is) from RAMBuckets.cost_append ..,
      show traceCost (gs++is) = traceCost gs + traceCost is from RAMBuckets.cost_append ..]
    unfold jointBudget
    omega
  · intro j hj
    exact (outside j (.inl (by omega))).trans (gatheredInput j hj)
  · apply gatheredFields.congr
    intro i hi
    exact congrArg Fin.val (outside ((pub 0).val+i) (.inl (by omega)))
  · apply DiagonalTallyBits.words_congr mz mt A.dst w _ entryBits
    · intro bs h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact length_wordBits x
    · intro j hj _
      exact outside j (.inr (frameRoom.separate.trans hj))
  · intro i
    rw [star,outside _ (.inr (by have := frameRoom.separate; omega))]
    apply Fin.ext
    exact (refBits i).trans (Nat.mod_eq_of_lt ((Bool.toNat_le _).trans_lt
      (by have := frameRoom.frameBound; omega))).symm
  · intro i
    rw [outside _ (.inl (Nat.add_lt_add_left i.isLt _))]
    apply Fin.ext
    have gatherKept := (congrFun image ((pub 0).val+i.val)).trans
      (A.copied_outside f (readings mb) (adviceRoom.frameDisjoint i.val i.isLt))
    have orig := boot_field pub initial i.val i.isLt
    simpa only [frameField,zero_add,operand,readings] using gatherKept.trans orig

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_run_core (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      (∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
      ∀ i : Fin 31, mt ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) :=
  jointPacket_run_coreWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A

set_option maxRecDepth 3500 in
/-- The startup interface used by the unit and residue evaluators, with the pin,
certificate, extension and scalar fields needed by their native continuations. -/
theorem jointPacket_runWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      ∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat := by
  intro G L F p initial scalar room advice extended offset count star
  obtain ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference,_⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended offset count star
  exact ⟨es,t,mt,run,cost,events,input,fields,extension,entry,reference⟩

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_run (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    ∃ es t mt, Runs pub mac Evaluator.unitStartup s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mt ∧ PacketFrame L f A p.entry.length w (readings pub) (readings mt) ∧
      (∀ i : Fin 81, mt ((pub 0).val+31+i.val) = p.extension i) ∧
      DiagonalTallyBits.WordsAt mt A.dst (p.entry.map wordBits) ∧
      ∀ i : Fin d, mt (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat :=
  jointPacket_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointRate
section
/-! # Uniform startup and common-prefix charges for the stretched batch in §11

The binary packet contains the residue board, its query addresses, the 81 scalar
extension words and the distinguished live index. The common physical prefix gains
one branch bit and one subtotal field for every team and every coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM ResidueRates Diagonal Filter

/-- Number of new broadcast bits for the mode and all teams' rectangular count vectors. -/
def subtotalPrefix (teams : ℕ) (x : ReaderSizes) := 1+teams*((x.h+x.labels)*x.tally)

/-- Bits and native ticks of the physical startup, native matrix reader, and common
subtotal fields are bounded by a polynomial in the staged-reader charge and team count. -/
theorem ReferencePacket.staged_budget {g v : ℕ} (teams : ℕ) (x : ReaderSizes)
    (base entry : ℕ) (c : BooleanTranscript.Circuit (Fin x.publicBits ⊕ Fin v) g)
    (src : Fin x.publicBits → ℕ) (extension : Fin 81 → Word x.word)
    (star : Fin ((x.h+2)*x.pin) → Bool) :
    let p := ReferencePacket.ofCircuit base entry c src extension star
    p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x ≤
      10000*(teams+1)*(x.stagedCharge g+1)^2 := by
  intro p
  let C := x.stagedCharge g
  have paid := ReferencePacket.joint_charge_le base entry c src extension star
  change jointBudget p.bits.length x.word + p.bits.length ≤
    4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) at paid
  have hg : g+x.publicBits ≤ C := by dsimp [C,ReaderSizes.stagedCharge]; omega
  have hp : (x.h+2)*x.pin ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hh : (x.h+x.labels)*x.tally ≤ x.publicBits := by dsimp only [ReaderSizes.publicBits]; omega
  have hw : x.word ≤ C := by
    have sq := Nat.le_self_pow (by decide : 2 ≠ 0) (x.publicBits+x.guessBits+g+x.word+1)
    dsimp [C,ReaderSizes.stagedCharge]
    omega
  have pm : 4096*(x.word+1)*(g+x.publicBits+(x.h+2)*x.pin+1) ≤ 8192*(C+1)^2 := by
    calc
      _ ≤ 4096*(C+1)*(2*(C+1)) := by gcongr; omega
      _ = _ := by ring
  have ct : teams*((x.h+x.labels)*x.tally) ≤ teams*C := Nat.mul_le_mul_left teams (by omega)
  change p.bits.length + jointBudget p.bits.length x.word + C + (1+teams*((x.h+x.labels)*x.tally)) ≤ _
  change _ ≤ 10000*(teams+1)*(C+1)^2
  calc
    _ ≤ 8192*(C+1)^2 + C+1+teams*C := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le (teams*C*C)]

/-- Every fixed polynomial stage certificate on the §9 chart yields room for the actual
joint processor packet, the live/reference indices and all team subtotals, uniformly in
their values. Multiplying the total charge by any fixed factor still fits the batch. -/
theorem eventually_joint_reader {σ ρ : ℝ} (hs : 0 < σ) (hgap : σ < ρ) (factor A B C D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (teams T g v : ℕ) (x : ReaderSizes),
      teams ≤ adviceScale σ ρ n → T ≤ B*(adviceScale σ ρ n+1)^D → x.stagedCharge g ≤ A*(T+1)^C →
      ∀ (base entry : ℕ) (c : BooleanTranscript.Circuit (Fin x.publicBits ⊕ Fin v) g)
        (src : Fin x.publicBits → ℕ) (extension : Fin 81 → Word x.word) (star : Fin ((x.h+2)*x.pin) → Bool),
        let p := ReferencePacket.ofCircuit base entry c src extension star
        factor*(p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x)
          < stretch ρ n := by
  let T (M : ℕ) := B*(M+1)^D
  let K (M : ℕ) := A*(T M+1)^C
  let cost (M : ℕ) := factor*(10000*(M+1)*(K M+1)^2)
  have ht : PolynomiallyBounded T := (PolynomiallyBounded.const B).mul
    ((PolynomiallyBounded.id.add (.const 1)).pow D)
  have hk : PolynomiallyBounded K := (PolynomiallyBounded.const A).mul ((ht.add (.const 1)).pow C)
  have hc : PolynomiallyBounded cost := (PolynomiallyBounded.const factor).mul
    (((PolynomiallyBounded.const 10000).mul (PolynomiallyBounded.id.add (.const 1))).mul ((hk.add (.const 1)).pow 2))
  obtain ⟨a,b,hab⟩ := hc.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hs hgap (a*2^b) b,eventually_ge_atTop 1] with n bound hn
  intro teams t g v x hteams hT hstage base entry c src extension star p
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp only [M,adviceScale]; omega
  have htM : t ≤ T M := hT
  have charge : x.stagedCharge g ≤ K M := hstage.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ htM) _))
  have estimate := ReferencePacket.staged_budget teams x base entry c src extension star
  change p.bits.length + jointBudget p.bits.length x.word + x.stagedCharge g + subtotalPrefix teams x ≤ _ at estimate
  calc
    _ ≤ factor*(10000*(teams+1)*(x.stagedCharge g+1)^2) := Nat.mul_le_mul_left factor estimate
    _ ≤ cost M := by dsimp only [cost]; gcongr
    _ ≤ a*(M+1)^b := hab M
    _ ≤ a*(2*M)^b := by gcongr; omega
    _ = (a*2^b)*M^b := by rw [mul_pow,Nat.mul_assoc]
    _ < stretch ρ n := bound

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPacketOperands
section
/-! # Constructing the actual 32-operand boot bank for the signed site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Ordinary boot operands reserved by the physical input, packet and broadcast routines.
The caller supplies the public words of every other evaluator stage independently. -/
structure PacketOperands where
  /-- Physical dimensions and pin-array bases. -/
  layout : Layout
  /-- Base of the common scalar frame. -/
  frameBase : ℕ
  /-- Common header width. -/
  header : ℕ
  /-- Address of the team's common-broadcast copy. -/
  broadcastBase : ℕ
  /-- Source offset, count, and destination of the one-bit-per-processor copy. -/
  advice : AdviceLayout
  /-- Number of residue-entry words preceding the 81 extended-frame words. -/
  entryWords : ℕ

/-- Shared physical geometry as used by the common-header reader. -/
def PacketOperands.broadcast (B : PacketOperands) : BroadcastFrame :=
  ⟨B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,B.broadcastBase⟩

/-- Operand zero is the frame base. Operand `i+1` initializes frame word `i`.
Unclaimed operands preserve their supplied caller values. -/
def PacketOperands.value (B : PacketOperands) (w : ℕ) : ℕ → Option ℕ
  | 0 => some B.frameBase
  | 1 => some B.layout.team
  | 2 => some B.layout.teams
  | 3 => some B.layout.processors
  | 4 => some B.layout.literal
  | 5 => some B.layout.link
  | 6 => some B.header
  | 22 => some B.layout.ibase
  | 23 => some B.layout.hbase
  | 24 => some B.layout.width
  | 25 => some B.layout.starbase
  | 26 => some B.broadcastBase
  | 27 => some B.advice.offset
  | 28 => some B.advice.count
  | 29 => some B.advice.dst
  | 30 => some B.entryWords
  | 31 => some w
  | _ => none

/-- The finite list of scalars encoded by the packet allocator. -/
def PacketOperands.values (B : PacketOperands) (w : ℕ) : List ℕ :=
  [B.frameBase,B.layout.team,B.layout.teams,B.layout.processors,B.layout.literal,B.layout.link,B.header,
    B.layout.ibase,B.layout.hbase,B.layout.width,B.layout.starbase,B.broadcastBase,
    B.advice.offset,B.advice.count,B.advice.dst,B.entryWords,w]

/-- A single word-fit condition on the ordinary scalar values is sufficient for the encoder. -/
def PacketOperands.Fits (B : PacketOperands) (w : ℕ) : Prop := ∀ x ∈ B.values w, x < 2^w

/-- Actual finite bank read by the native processor's public operand decoder. -/
def PacketOperands.bank {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg) : Word w :=
  (B.value w i.val).elim (other i) (TeamTapeInputEmit.word w)

/-- Every unclaimed operand retains the exact original word, even if its contents happen
to equal one of the packet values. -/
theorem PacketOperands.bank_other {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg)
    (unclaimed : B.value w i.val = none) : B.bank other i = other i := by
  simp [PacketOperands.bank,unclaimed]

/-- Scalar operands 7 through 21 belong entirely to the independent routing stages. -/
theorem PacketOperands.bank_passthrough {w : ℕ} (B : PacketOperands) (other : Arg → Word w)
    (i : Arg) (lo : 7 ≤ i.val) (hi : i.val ≤ 21) : B.bank other i = other i := by
  apply B.bank_other
  generalize he : i.val = j at lo hi ⊢
  interval_cases j <;> rfl

private theorem read_claim {w x : ℕ} (B : PacketOperands) (other : Arg → Word w) (i : Arg)
    (claim : B.value w i.val = some x) (hx : x < 2^w) : readings (B.bank other) i = x := by
  simp [readings,PacketOperands.bank,claim,TeamTapeInputEmit.word, Nat.mod_eq_of_lt hx]

/-- The concrete bank supplies the true frame-base address. -/
theorem PacketOperands.frameBase_word {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    readings (B.bank other) 0 = B.frameBase :=
  read_claim B other 0 rfl (room _ (by simp [PacketOperands.values]))

/-- The concrete encoding of all required scalar values discharges the pure public-frame
premise of the boot/gather/install theorem. -/
theorem PacketOperands.packetFrame {w : ℕ} (B : PacketOperands) (other : Arg → Word w) (room : B.Fits w) :
    PacketFrame B.layout B.broadcast B.advice B.entryWords w (fun _ => 0) (operand (B.bank other)) := by
  have h (i : Arg) (x : ℕ) (claim : B.value w i.val = some x) (mem : x ∈ B.values w) :
      readings (B.bank other) i = x := read_claim B other i claim (room _ mem)
  constructor
  · unfold BroadcastFrame.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values,PacketOperands.broadcast])
  · constructor
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold AdviceLayout.At
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])
  · unfold ExtendedFrame.Loaded
    repeat' apply And.intro
    all_goals (apply h _ _ rfl; simp [PacketOperands.values])

variable {R r reg w a : ℕ}

/-- Install the allocator on the ordinary 32 public operands of each real team's
site literal. The logical caps, prescribed initial registers and advice stay available. -/
def SiteData.withOperands (S : SiteData R r reg 32 w a) (B : Fin (R+1) → PacketOperands) :
    SiteData R r reg 32 w a :=
  { S with publicWords := fun u => (B u).bank (S.publicWords u) }

/-- Choosing the public operands and the separate distributed literal bit commutes exactly. -/
theorem SiteData.withOperands_withPacket {d : ℕ} (S : SiteData R r reg 32 w a)
    (B : Fin (R+1) → PacketOperands) (pack : Fin (R+1) → ReferencePacket w d) :
    (S.withOperands B).withPacket pack = (S.withPacket pack).withOperands B := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeUnitPacket
section
/-! # The charged unit contribution on the fully initialized, advised processor table

The literals determine the native advice packet and H*. The reference tag in the
original processor input determines the branch. All execution and memory facts needed
by the value theorem are supplied by the actual boot, literal gather and decoder.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- The total charged tick allowance of the real packet reader, broadcast, selector
and physical unit test. -/
def packetUnitBudget (count w : ℕ) (f : BroadcastFrame) (L : Layout) : ℕ :=
  jointBudget count w + (f.readTicks+(2+unitBudget f L))

/-- The native value of the complete assembled table, on the unit tag of the wired
processor input, is one precisely for a zero incident exterior assignment with the
correct live column on its owner. All other traces contribute zero. -/
theorem jointPacket_unit_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
      if LocalUnit u pin p.reference ext then 1 else 0 := by
  intro G L F f p scalar physRoom advice extended off count star zero stride cap room apart pins allowance
  obtain ⟨es,b,mb,run,cost,_,input,frame,_,_,ref⟩ := jointPacket_runWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar physRoom advice extended off count star
  exact G.startup_unit_value u pin p.reference ext header dst ibase hbase starbase pub mac s eval
    fallsThrough (jointBudget A.count w) ticks burst clock run cost input ref frame.broadcast frame.pins
    physRoom zero stride cap room apart (fun eq => pins (Fin.ext eq)) allowance

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_unit_value (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock =
      if LocalUnit u pin p.reference ext then 1 else 0 :=
  jointPacket_unit_valueWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval fallsThrough ticks burst clock

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAEvalCoreTicks
section
/-! # Combined physical clock for startup, pins, and actual transmissions

These passes run on every signed evaluation path. Their sum includes the
original register-frame stores, all true advice and pin reads, the physical
branch, the native route tables, both validators and the per-team payload
scans. Only the group-local data and the public geometry remain to be charged
when applying equation (8.3).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Finset Filter
open TeamContraction.ProcessorSlots

/-- The concrete clock allowances of the linked startup, branch, pin and
transmission instructions on one evaluating team. -/
def coreTicks {w : ℕ} (count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Transmission.Range w) (self : Word w) : ℕ :=
  jointBudget count w + 2 + (pinSetup.slots+17*(f.processors*f.literal)+1) +
  routingCheckTicks f l row +
  (Transmission.setup.slots + (20+Transmission.decision.depth)*l.count +
    (∑ i ∈ range l.count, (actual i).teamCost self) + 1)

/-- At the paper's scales the physical instruction allowances use at most a
fixed multiple of the exterior budget, the public cubic table, the number of
records and processors. This includes every co-located copy or guess. -/
theorem eventually_coreTicks {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in atTop, ∀ (w base count : ℕ) (f : BroadcastFrame) (l : TableLayout)
      (row : ℕ → TableRow) (actual : ℕ → Transmission.Range w) (self : Word w) (u : Fin l.teams)
      (src dst : Fin l.count → Fin l.teams) (data : Fin l.count → Bool),
      f.Fits w base → f.teams = l.teams → f.link = TeamScales.link ξ f.teams n →
      f.literal ≤ TeamScales.literal α n → w ≤ count → count ≤ f.processors →
      (∀ v, ∑ j, Routing.demand (l.widthMatrix row) v j ≤ TeamScales.exterior ξ f.processors n/64) →
      (∀ i : Fin l.count, (self = (actual i).teamA ↔ src i = u) ∧ (self = (actual i).teamB ↔ dst i = u)) →
      256*(Routing.teamBits src (fun i ↦ (actual i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (actual i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (actual i).width.val) data u) ≤ TeamScales.exterior ξ f.processors n →
      Routing.teamBits src (fun i ↦ (actual i).width.val) data u ≤ 3*f.processors*TeamScales.literal α n →
      coreTicks count f l row actual self ≤
        2048*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+f.processors+1) := by
  filter_upwards [TeamScales.eventually_literals_le gap 17] with n hl
  intro w base count f l row actual self u src dst data fit same link lit wc cr traffic ends assigned outgoing
  let X := TeamScales.exterior ξ f.processors n
  have router := routingCheckTicks_le f l row fit same ξ n link traffic
  have bits := Transmission.sum_teamCost_le actual self u src dst data ends
  have ho : 17*(f.processors*f.literal) ≤ X := by
    have hh := (Nat.mul_le_mul_left (17*f.processors) lit).trans (hl f.processors)
    rwa [Nat.mul_assoc] at hh
  have out := Nat.mul_le_mul_left 17 outgoing
  have litOut := hl f.processors
  have factor : 17*(3*f.processors*TeamScales.literal α n) =
      3*(17*f.processors*TeamScales.literal α n) := by ring
  rw [factor] at out
  unfold coreTicks jointBudget
  change 126+(41+count*10+1)+(19+8*81*(w+1)+8)+2+(44+17*(f.processors*f.literal)+1)+
    routingCheckTicks f l row+(19+24*l.count+(∑ i ∈ range l.count, (actual i).teamCost self)+1) ≤ _
  change 17*f.processors*TeamScales.literal α n ≤ X at litOut
  change routingCheckTicks f l row ≤ 768*(X+(l.teams+1)^3+l.count+1) at router
  change _ ≤ X at assigned
  change _ ≤ 2048*(X+(l.teams+1)^3+l.count+f.processors+1)
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeUnitRate
section
/-! # Tick budget for the real unit branch of the signed diagonal evaluator

All 81 extended frame words and the live-column test fit inside the processor
advice-bit count. The two exterior scans visit at most the exterior bit budget,
up to a fixed cost for each team. The resulting bound fits the rounded team clock
at every sufficiently large processor length, uniformly in the batch size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter

/-- The physically placed reference packet includes every bit of every frame word,
and all the bits of the distinguished index. -/
theorem ReferencePacket.dimensions_le {w d count : ℕ} (p : ReferencePacket w d)
    (room : p.bits.length ≤ count) : w ≤ count ∧ d ≤ count := by
  rw [ReferencePacket.bits_length,ReferencePacket.offset,Nat.mul_add] at room
  omega

/-- Uniform numerical bound for the complete native unit path. The bit allowance of
the physical packet controls the word width and the entire pin comparison. -/
theorem packetUnitBudget_le {w d base : ℕ} (p : ReferencePacket w d) (A : AdviceLayout)
    (f : BroadcastFrame) (L : Layout) (ξ : ℝ) (n : ℕ)
    (fit : f.Fits w base) (hlink : f.link = link ξ f.teams n)
    (room : p.bits.length ≤ A.count) (count : A.count ≤ f.processors) (width : L.width = d) :
    packetUnitBudget A.count w f L ≤ 2048*(exterior ξ f.processors n + f.teams + f.processors + 1) := by
  obtain ⟨hw,hd⟩ := p.dimensions_le room
  have b := f.readTicks_le_exterior fit ξ n hlink
  have u := f.linkCheckTicks_le_exterior ξ n (headerSetup.slots+1) 1 hlink
  change f.linkCheckTicks (headerSetup.slots+1) 1 ≤ 97*(exterior ξ f.processors n + f.teams + 1) at u
  unfold packetUnitBudget jointBudget unitBudget
  rw [width]
  change 126+(41+A.count*10+1)+(19+8*81*(w+1)+8) +
    (f.readTicks+(2+(f.linkCheckTicks (headerSetup.slots+1) 1 + (44+2+d*13)))) ≤ _
  omega

/-- At the manuscript scales the measured unit path fits Lemma 7.1's tick cap.
The threshold is independent of the processor count, chosen packet, column, register
width, public scratch locations, and field characteristic. -/
theorem eventually_packetUnitBudget_le_ticks {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (w d base : ℕ) (p : ReferencePacket w d) (A : AdviceLayout)
      (f : BroadcastFrame) (L : Layout), f.Fits w base → f.link = link ξ f.teams n →
      (f.teams:ℝ) ≤ (n:ℝ)^η → p.bits.length ≤ A.count → A.count ≤ f.processors → L.width = d →
      packetUnitBudget A.count w f L ≤ ticks ξ f.processors n := by
  have gap := Packing.eventually_le_rounded_width (show 1-ξ < 1-ξ/2 by linarith)
    (show 0 < 1-ξ/2 by linarith) (by norm_num : (0:ℝ) < 1) 8192
  filter_upwards [gap,eventually_ge_atTop 1] with n gapN hn
  intro w d base p A f L fit hlink teams room count hd
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ f.processors := fit.procs
  have bits : 1 ≤ width n (1-ξ) := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn' (sub_nonneg.mpr hξ'))
  have teams' : f.teams ≤ width n (1-ξ) :=
    Nat.le_floor (teams.trans (Real.rpow_le_rpow_of_exponent_le hn' hη))
  have hX : width n (1-ξ) ≤ exterior ξ f.processors n :=
    Nat.le_mul_of_pos_left _ rpos
  have hr : f.processors ≤ exterior ξ f.processors n := Nat.le_mul_of_pos_right _ bits
  have roomX := (packetUnitBudget_le p A f L ξ n fit hlink room count hd).trans
    (show 2048*(exterior ξ f.processors n+f.teams+f.processors+1) ≤ 8192*exterior ξ f.processors n by omega)
  have rounded : 8192 * width n (1-ξ) ≤ width n (1-ξ/2) := by
    have floor := Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') (1-ξ))
    change (width n (1-ξ):ℝ) ≤ _ at floor
    rw [one_mul] at gapN
    exact_mod_cast (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8192)).trans gapN
  apply roomX.trans
  unfold exterior ticks
  rw [Nat.mul_left_comm]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  gcongr
  exact (Nat.cast_le.mpr rounded).trans (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hn') _))

open VPVNP BurstRAM
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)

/-- At the rounded team clock of Lemma 7.1, the actual unit-tagged computation on the
distributed packet gives the local unit column. The threshold comes before all physical
inputs, teams, layouts and packet choices. -/
theorem eventually_jointPacket_unit_value {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r reg k w a)
      (pack : Fin (R+1) → ReferencePacket w d) (fit : Fits P lib r w a R (link ξ (R+1) n) n e)
      (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r (link ξ (R+1) n) → Bool)
      (header dst ibase hbase starbase : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (s : Bank w) (A : AdviceLayout) (eval : Code), eval.withoutAccept = true →
      ∀ burst clock : ℕ, let G := wiring P lib (S.withPacket pack) d (link ξ (R+1) n) n e fit
        let L := G.pinLayout u ibase hbase starbase
        let F := G.processorFields u pin ext ibase hbase starbase
        let f := G.transferFrame u header dst
        let p := pack u
        (R+1:ℕ) ≤ width n η →
        PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
        f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
        ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
        A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
        readings (processorMemory F w) (f.addr f.partner 0) = 0 →
        L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
        (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
        nativeValue (processorMachine (withStartup eval) pub mac s F) (ticks ξ r n) burst clock =
          if LocalUnit u pin p.reference ext then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro R r w a d e S pack fit u pin ext header dst ibase hbase starbase pub mac s A eval hc
    burst clock G L F f p teamBound scalar physical advice extended off packet star zero stride cap room apart pins
  have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
    (Nat.cast_le.mpr teamBound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have time := budget w d (pub 0).val p A f L physical rfl team packet advice.count rfl
  exact jointPacket_unit_value P lib S pack _ n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval hc _ burst clock scalar physical advice extended off packet star zero stride cap
    room apart pins time

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceLocal
section
/-! # Reindexing the bounded unit traces of one physical processor

At a zero reference tag the startup and unit test are deterministic on actual
memory. The unique accepting trace exists exactly at the prescribed pin and
incident exterior condition. Its native field weight is one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open scoped Classical

variable {w m g : ℕ} {Q Γ : Type} {K : Type*} [Field K]

open private withoutAccept from OAI.Fused.B0313

/-- The unique bounded successful trace of a zero-tag execution represents the
truth of its physical test and carries field value one. -/
theorem unitTrace_of_test {L : Layout} (fields : ProcessorFields L) (pub : Arg → Word w)
    (bank : Bank w) (eval : Code) (fallsThrough : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    {ct ticks burst clock : ℕ} (budget : ct ≤ ticks) {ok : Prop} {post : NatState → Prop}
    (test : TestRun pub (TeamSiteEvents.macros lib fuel) (withStartup eval)
      bank (processorMemory fields w) ct ok post)
    (zero : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) (withStartup eval)
      bank (processorMemory fields w) es t mt → Runs pub (TeamSiteEvents.macros lib fuel)
      (withStartup unit) bank (processorMemory fields w) es t mt) :
    let M := processorMachine (withStartup eval) pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift ok) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (withStartup eval).program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro M
  have runs (p : NativePath M ticks burst clock) : ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel)
      (withStartup eval) bank (processorMemory fields w) p.val t mt :=
    ((Code.execute_iff_runs (withoutAccept fallsThrough)).mp p.property.1).1
  have yes (p : NativePath M ticks burst clock) : ok := by
    obtain ⟨_,_,run⟩ := runs p
    exact (test.sound run).1
  refine ⟨⟨Equiv.ofBijective (fun p => (⟨yes p⟩ : PLift ok)) ⟨?_,?_⟩⟩,?_⟩
  · intro p q _
    obtain ⟨_,_,rp⟩ := runs p
    obtain ⟨_,_,rq⟩ := runs q
    exact Subtype.ext ((zero rp).unique_of_deterministic (by decide) (zero rq)).1
  · intro h
    obtain ⟨es,t,mt,run,_,_⟩ := test.complete h.down
    have lim := (startup_unit_effects eval test zero ⟨(es,t,mt),run⟩).1
    exact ⟨⟨es, run.execute, lim.cost.trans budget, fun e he => (lim.length e he).trans (Nat.zero_le _),
      fun e he => (lim.choices e he).trans (Nat.zero_le _)⟩,Subsingleton.elim ..⟩
  · intro p
    obtain ⟨_,_,run⟩ := runs p
    exact startup_unit_pathProduct eval lib ret fuel run (zero run)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTracePacket
section
/-! # Accepted unit traces from the assembled physical input

The boot, literal-advice gather, reference-column lookup, broadcast and zero-tag
selector yield the exact local trace fiber. Private returns may take any field value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w R r t d link inner n m g : ℕ} {Edge Q Γ : Type} {K : Type*} [Field K]
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)

/-- At a physically selected unit tag the full table has precisely the path for
the incident link and column tests, and its field weight is one. -/
theorem Wiring.startup_unit_trace (pub : Arg → Word w)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8)
    (fuel : ℕ) (s : Bank w)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ct ticks burst clock : ℕ) :
    let mac := TeamSiteEvents.macros lib fuel
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let initial := processorMemory F w
    ∀ {es a ma}, Runs pub mac unitStartup s initial es a ma → traceCost es ≤ ct →
      F.ContainsInput ma → (∀ i : Fin d, ma (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
      f.At (readings pub) (readings ma) → Frame L (readings pub) (readings ma) → f.Fits w (pub 0).val →
      readings initial (f.addr f.partner 0) = 0 → L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
      (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
      ct+(f.readTicks+(2+unitBudget f L)) ≤ ticks →
      let M := processorMachine (withStartup eval) pub mac s F
      Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin advised ext)) ∧
        ∀ path : NativePath M ticks burst clock,
          FieldProcessor.pathProduct (withStartup eval).program pub lib ret fuel ⟨0,s⟩ path.val = 1 := by
  intro mac f L F initial es a ma startRun cost physical reference image frame fit initZero hs hc room apart pins tickFit
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun eq => partner.1 (congrArg Fin.val eq.symm)
  have bits : f.ReferenceBits (readings ma) := by
    intro j hj
    have cap := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    exact (G.read_exterior_val hw u v ne pin ext ibase hbase starbase ma physical pos).trans_lt (Bool.toNat_lt _)
  have zero : readings ma (f.addr f.partner 0) = 0 := by
    have hi := f.addr_lt_input fit partner.2 partner.1 (fit.branch.trans_le fit.cap)
    have lt : f.addr f.partner 0 < F.header.length := by
      rw [F.header_length]
      simpa [f,F,Wiring.transferFrame,Wiring.pinLayout,Layout.stride,Layout.offset,BroadcastFrame.stride,
        Nat.two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi
    exact (congrArg Fin.val ((physical _ lt).trans ((F.containsInput_initial w) _ lt).symm)).trans initZero
  have check := startup_unit_test f L eval startRun cost image fit bits zero frame hs hc room apart pins
  have logical := check.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase
    ma physical reference hw room) (fun _ h => h)
  exact FiniteDiagonal.unitTrace_of_test F pub s eval fallsThrough lib ret fuel tickFit logical
    (fun run => (startup_zero_runs_iff f eval startRun image fit bits zero).mp run)

end TeamContraction

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- A genuine advised packet on the zero tag produces the complete local unit trace
index and its exact multiplicative field weight. -/
theorem jointPacket_unit_trace (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) {Q' Γ' : Type} {K : Type*} [Field K] {m' g' : ℕ}
    (nativeLib : Fin 8 → TeamSite.Macro Q' Γ' m' g') (ret : FieldProcessor.Returns Q' Γ' K m' 8)
    (fuel : ℕ) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (fallsThrough : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let mac := TeamSiteEvents.macros nativeLib fuel
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings (processorMemory F w) (f.addr f.partner 0) = 0 →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (starbase+d ≤ dst ∨ dst+header ≤ starbase) → (u = 0 → IdentityFits L w) →
    packetUnitBudget A.count w f L ≤ ticks →
    let M := processorMachine (withStartup eval) pub mac s F
    Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin p.reference ext)) ∧
      ∀ path : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (withStartup eval).program pub nativeLib ret fuel ⟨0,s⟩ path.val = 1 := by
  intro mac G L F f p scalar physical advice extended off count star zero stride cap room apart pins allowance
  obtain ⟨es,b,mb,run,cost,_,input,frame,_,_,ref⟩ := jointPacket_run P lib S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar physical advice extended off count star
  exact G.startup_unit_trace u pin p.reference ext header dst ibase hbase starbase pub nativeLib ret fuel s eval
    fallsThrough (jointBudget A.count w) ticks burst clock run cost input ref frame.broadcast frame.pins
    physical zero stride cap room apart (fun eq => pins (Fin.ext eq)) allowance

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceTuple
section
/-! # The unit tag indexes exactly the accepted physical unit tuple

The unit summand has no private guesses. The product of the local trace indices
therefore tests the all-zero exterior assignment and the true reference column,
and every such tuple carries field weight one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {F : Type*} [Field F] {R r d w link : ℕ}

/-- Assemble local trace bijections before summing. Only the reference column on
team zero matters, even if the other teams' literal packets have different reference columns. -/
theorem unitTuple_decode {ι S : Type*} (M : Fin (R+1) → MachineInput w S)
    (bnd : ∀ u, Bounds r (M u).inputSize)
    (weight : ∀ u, NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock → F)
    (pin : Fin d → Bool) (ref : Fin (R+1) → Fin d → Bool) (ext : Exterior R r link → Bool)
    (localData : ∀ u, Nonempty (NativePath (M u) (bnd u).ticks (bnd u).burst
      (bnd u).privateClock ≃ PLift (LocalUnit u pin (ref u) ext)) ∧ ∀ p, weight u p = 1) :
    ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
      {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0},
      ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  have equiv (u) := Classical.choice (localData u).1
  have unitValue (p : NativeTuple M bnd) : tuplePathWeight (M := M) (b := bnd) weight p = 1 := by
    simp [tuplePathWeight, fun u => (localData u).2 (p u)]
  have common : (∀ u, LocalUnit u pin (ref u) ext) ↔ ext = (fun _ => false) ∧ pin = ref 0 := by
    rw [← forall_localUnit pin (ref 0) ext]
    constructor <;> intro h u <;> exact ⟨(h u).1,fun hu => by subst u; exact (h 0).2 rfl⟩
  let encode (p : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0}) :
      {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0} :=
    ⟨none,rfl,common.mp fun u => (equiv u (p.val u)).down⟩
  refine ⟨Equiv.ofBijective encode ⟨?_,?_⟩, fun p => ⟨rfl,unitValue p.val⟩⟩
  · intro x y _
    apply Subtype.ext
    funext u
    exact (equiv u).injective (Subsingleton.elim ..)
  · rintro ⟨tag,htag,hOK⟩
    subst tag
    let p : NativeTuple M bnd := fun u => (equiv u).symm ⟨common.mpr hOK u⟩
    exact ⟨⟨p,(unitValue p).trans_ne one_ne_zero⟩,Subtype.ext rfl⟩

/-- Numeric and address placement conditions for a single actual zero-tag packet.
All local trace bijections are derived from these physical frame checks. -/
structure UnitPacketPlacement (pkt : ReferencePacket w d) (f : BroadcastFrame) (L : Layout)
    (fields : ProcessorFields L) (pub : Arg → Word w) (A : AdviceLayout) (offset ticks : ℕ) : Prop where
  /-- The true public operands encode the fixed boot layout. -/
  scalar : PacketFrame L f A pkt.entry.length w (fun _ => 0) (operand pub)
  /-- The broadcast region is in word-address range. -/
  broadcast : f.Fits w (pub 0).val
  /-- The literal-advice region and its source are disjoint and in range. -/
  advice : A.Fits f w (pub 0).val
  /-- The extended boot frame fits the allocated words. -/
  extension : ExtendedFrame.Fits w (pub 0).val A.dst pkt.entry.length
  /-- The advised data start at the actual compiled site offset. -/
  location : A.offset = offset
  /-- All packet bits fit in the literal-advice region. -/
  capacity : pkt.bits.length ≤ A.count
  /-- The reference column is read from the decoded packet. -/
  reference : L.starbase = A.dst+pkt.offset
  /-- The physical reference branch bit is zero. -/
  zeroTag : readings (processorMemory fields w) (f.addr f.partner 0) = 0
  /-- Stride and count fit the architectural register width. -/
  stride : L.stride < 2^w
  /-- The flattened pin slots fit a single register. -/
  count : L.count < 2^w
  /-- The live column fits the flattened processor slots. -/
  room : L.width ≤ L.count
  /-- The broadcast preserves the advised column. -/
  separate : L.starbase+d ≤ f.dst ∨ f.dst+f.header ≤ L.starbase
  /-- The owner can address every bit of both columns. -/
  pins : L.team = 0 → IdentityFits L w
  /-- All three boot phases and the zero-tag check fit the charged clock. -/
  time : packetUnitBudget A.count w f L ≤ ticks

variable {pc reg k routines m g a n e m' g' : ℕ} {Q Γ Q' Γ' : Type} [Fintype Q]

/-- Direct unit summand of the finite diagonal: the accepted bounded native tuples
of the actual assembled processors on a zero tag are indexed by the single unit tag
exactly on the zero exterior and matching column. -/
theorem jointPacket_unitTuple {ι : Type*} (P : TeamOpcode.Program pc reg k routines)
    (lib : Fin routines → TeamSite.Macro Q Γ m g) (S : SiteData R r reg k w a)
    (pack : Fin (R+1) → ReferencePacket w d) (fit : Fits P lib r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : Fin (R+1) → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (bank : Fin (R+1) → Bank w)
    (A : Fin (R+1) → AdviceLayout) (eval : Code) (fallsThrough : eval.withoutAccept = true)
    (nativeLib : Fin 8 → TeamSite.Macro Q' Γ' m' g') (ret : FieldProcessor.Returns Q' Γ' F m' 8)
    (fuel : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L (u) := G.pinLayout u (ibase u) (hbase u) (starbase u)
    let f (u) := G.transferFrame u (header u) (dst u)
    let fields (u) := G.processorFields u pin ext (ibase u) (hbase u) (starbase u)
    let mac := TeamSiteEvents.macros nativeLib fuel
    let M (u) := processorMachine (withStartup eval) (pub u) mac (bank u) (fields u)
    ∀ bnd : ∀ u, Bounds r (M u).inputSize,
      (∀ u, UnitPacketPlacement (pack u) (f u) (L u) (fields u) (pub u) (A u)
        (adviceOffset P lib r w n) (bnd u).ticks) →
      let weight (u) (p : NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock) :=
        FieldProcessor.pathProduct (withStartup eval).program (pub u) nativeLib ret fuel ⟨0,bank u⟩ p.val
      ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
        {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = (pack 0).reference},
        ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  intro G L f fields mac M bnd place weight
  apply unitTuple_decode M bnd weight pin (fun u => (pack u).reference) ext
  intro u
  let h := place u
  exact jointPacket_unit_trace P lib S pack link n e fit u pin ext (header u) (dst u) (ibase u)
    (hbase u) (starbase u) (pub u) nativeLib ret fuel (bank u) (A u) eval fallsThrough
    (bnd u).ticks (bnd u).burst (bnd u).privateClock h.scalar h.broadcast h.advice h.extension
    h.location h.capacity h.reference h.zeroTag h.stride h.count h.room h.separate
    (fun eq => h.pins (congrArg Fin.val eq)) h.time

/-- Identify the decoded unit fiber with the `none` summand in the finite
branch count. The selected data pin equals the reference on its owner. -/
def unitTagsEquiv {ι : Type*} {Edge : Type} {t inner : ℕ} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} (ref : Fin d → Bool) (same : pin = ref)
    (layout : ι → Routing.WireLayout (R+1) r link)
    (banks : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (fixed : ι → Routing.Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → F)
    (ext : Exterior R r link → Bool) :
    {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref} ≃
    {tag : Option ι // tag = none ∧ branchPasses layout banks fixed header high payload ext tag ∧
      branchWeight value tag ≠ 0} :=
  Equiv.subtypeEquivRight fun tag => by
    cases tag with
    | none =>
      change (_ ∧ ext = _ ∧ pin = ref) ↔ (_ ∧ (∀ u, LocalUnit u pin pin ext) ∧ (1:F) ≠ 0)
      simp [forall_localUnit, same]
    | some => simp

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSiteOperands
section
/-! # The assembled signed site decodes its actual packet operand bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RAMTape TeamSite TeamSite.Processor RoutingISA RoutingISA.Pins

/-- Construct the ordinary scalar tuple from the *same* physical geometry as the
signed wiring and the separate allocations for frame, broadcast, packet and pin arrays. -/
def operandsAtSite {R r t d link inner n w : ℕ} {E : Type}
    (G : Wiring R r t d link inner n E) (u : Fin (R+1)) (ibase hbase starbase : ℕ)
    (frame header copy : ℕ) (A : AdviceLayout) (packet : ReferencePacket w d) : PacketOperands :=
  ⟨G.pinLayout u ibase hbase starbase,frame,header,copy,A,packet.entry.length⟩

private theorem startup_public {reg k w : ℕ} (pub : Fin k → Word w) (H limit burst : Word w)
    (ing : List Bool) (i : Fin k) :
    (TeamLocalClock.Startup.input (r := reg) pub H limit burst ing) (.clock (.isa (.pub i))) =
      wordBits (pub i) := by
  have view := Bank.startup_view (r := reg) (d := 0) (fun _ => []) pub H limit burst [] [] [] ing []
  exact (congrFun view (.clock (.isa (.pub i)))).symm

variable {pc reg routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → Macro Q Γ m g)
variable (S : SiteData R r reg 32 w a)

/-- After actual raw-tape startup, each of the 32 architectural public register stacks
contains exactly the encoded scalar from the allocator. Every independent stage operand
travels through the same real public word decoder. The same bank supplies the ordinary
frame hypothesis used by `jointPacket_run`. -/
theorem site_operands_loaded (B : Fin (R+1) → PacketOperands) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w) (hH : 2^e ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Wires.Edge r reg w e (w+1) → Bool) (ibase hbase starbase : ℕ) :
    let T := (S.withOperands B).withPacket pack
    let G := wiring P lib T d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (Processor.machine P lib) (w+1) n (prefixCapacity r 32 reg w n+1+a) R link
    let base := j.val*stride
    (B u).Fits w → 2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks bank, ticks ≤ preludeTime (entryBudget w n e data.length) reg 32 w (last j) ∧
      StackRuns (Processor.code P lib) ticks Processor.start
        (StackCompiler.labeledInput TeamSite.Layout.input (List.ofFn (G.word pin ext int u j)))
        (beginBlock (last j)) bank ∧
      (∀ i : Arg, bank (TeamSite.Layout.site (.clock (.isa (.pub i)))) =
        wordBits ((B u).bank (S.publicWords u) i)) ∧
      PacketFrame (B u).layout (B u).broadcast (B u).advice (B u).entryWords w
        (fun _ => 0) (operand (T.publicWords u)) := by
  intro T G F data stride base scalar room cap
  obtain ⟨ticks,bank,hcost,run,hstartup,_⟩ :=
    sitePrelude P lib T d link n e fit hw hH u j pin ext int ibase hbase starbase room cap
  refine ⟨ticks,bank,hcost,run,?_,(B u).packetFrame (S.publicWords u) scalar⟩
  intro i
  exact (congrFun hstartup (.clock (.isa (.pub i)))).trans (startup_public ..)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionStartupArena
section
/-! # A contiguous physical allocation for the signed processor startup

The native input is followed by the 112 scalar frame cells, the gathered advice
(including the reference index), the copied common header, the guessed substitution
array, and the saved live pin array. Subsequent directory and geometry allocations
start at the first word beyond these regions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- Sizes of actual physical input rows and the two variable-size startup copies. -/
structure StartupArena where
  /-- Number of teams, including the distinguished team. -/
  teams : ℕ
  /-- Physical processors per team. -/
  processors : ℕ
  /-- Width of both the literal and the extra pin field. -/
  literal : ℕ
  /-- Bits per direct peer field per processor. -/
  link : ℕ
  /-- Complete broadcast width (including mode and all proposed counts). -/
  header : ℕ
  /-- Number of distributed literal bits copied to the dense advice region. -/
  copied : ℕ

namespace StartupArena

variable (A : StartupArena)

/-- Whole RAM input width per physical processor. -/
def stride : ℕ := 2*A.literal+(A.teams-1)*A.link
/-- The first writable address, immediately after all physical input words. -/
def frame : ℕ := A.processors*A.stride
/-- First bit word of the residue, extension and H* packet. -/
def dense : ℕ := A.frame+112
/-- Saved header from the exterior block reference scan. -/
def broadcastBase : ℕ := A.dense+A.copied
/-- First substituted pin bit. -/
def ibase : ℕ := A.broadcastBase+A.header
/-- Total width of one full pin field across the team. -/
def count : ℕ := A.processors*A.literal
/-- First saved live pin bit. -/
def hbase : ℕ := A.ibase+A.count
/-- First available scratch address for the demand directory and later stages. -/
def next : ℕ := A.hbase+A.count

/-- Actual scalar operands installed by the packet encoder. Unclaimed fields are
supplied by the subsequent native stages through the public-operand bank. -/
def operands {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d) : PacketOperands :=
  ⟨⟨u.val,A.teams,A.processors,A.literal,A.link,d,A.ibase,A.hbase,A.dense+p.offset⟩,
    A.frame,A.header,A.broadcastBase,⟨off,A.copied,A.dense⟩,p.entry.length⟩

/-- The complete one-team allocation, used to bound the machine's word width. -/
theorem next_eq : A.next = A.processors*(2*A.literal+(A.teams-1)*A.link)+112+
    A.copied+A.header+2*(A.processors*A.literal) := by
  unfold next hbase ibase broadcastBase dense frame stride count; omega

/-- The wired layout and operand tuple agree whenever the arena dimensions are taken
from the very same processor. Thus the operands enter via ordinary site literal bits. -/
theorem operandsAtSite_eq {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (header copied off : ℕ) (p : ReferencePacket w d) :
    let arena : StartupArena := ⟨R+1,r,G.program.length+t,link,header,copied⟩
    arena.operands u off p = operandsAtSite G u arena.ibase arena.hbase (arena.dense+p.offset)
      arena.frame header arena.broadcastBase ⟨off,copied,arena.dense⟩ p := rfl

set_option maxHeartbeats 600000 in
/-- All scalar operands, both pin scans and both native advice/header copies fit
simultaneously, including the extension decoder's sentinel. Only the physical counts,
the source slot, and the ceiling of the single contiguous allocation enter the proof. -/
theorem fits {w d : ℕ} (u : Fin A.teams) (off : ℕ) (p : ReferencePacket w d)
    (three : 2 < A.teams) (procs : 0 < A.processors) (lit : 0 < A.literal) (link : 0 < A.link)
    (hdr : 0 < A.header) (block : A.header ≤ A.link*A.processors) (slot : off < A.literal)
    (packet : p.bits.length ≤ A.copied) (copies : A.copied ≤ A.processors) (ceiling : A.next < 2^w) :
    let B := A.operands u off p
    B.Fits w ∧ B.broadcast.Fits w B.frameBase ∧ B.advice.Fits B.broadcast w B.frameBase ∧
      ExtendedFrame.Fits w B.frameBase B.advice.dst B.entryWords ∧
      LoopFits w B.layout ∧ IdentityFits B.layout w ∧ B.layout.width ≤ B.layout.count := by
  intro B
  have hp : p.offset+d ≤ A.copied := p.bits_length ▸ packet
  have stack : A.frame+112+A.copied+A.header+2*A.count = A.next := by
    dsimp only [next,hbase,ibase,broadcastBase,dense]; omega
  have pos : 0 < w := by
    by_contra! hz
    have eq : w=0 := by omega
    rw [eq,pow_zero] at ceiling
    omega
  have entries : p.entry.length ≤ p.offset := (Nat.le_add_right p.entry.length 81).trans
    (Nat.le_mul_of_pos_left _ pos)
  have lstride : B.layout.stride = A.stride := by
    change A.literal+(A.teams-1)*A.link+A.literal = 2*A.literal+(A.teams-1)*A.link
    omega
  have input := Nat.le_mul_of_pos_left A.stride procs
  change A.stride ≤ A.frame at input
  have slit : A.literal ≤ A.stride := by dsimp [stride]; omega
  have teamlt : A.teams ≤ A.stride := by
    have m := Nat.le_mul_of_pos_right (A.teams-1) link
    dsimp [stride]; omega
  have linklt : A.link ≤ A.stride := by
    have h := Nat.le_mul_of_pos_left A.link (by omega : 0 < A.teams-1)
    dsimp [stride]; omega
  have procnt : A.processors ≤ A.count := Nat.le_mul_of_pos_right _ lit
  have dw : d ≤ A.count := by omega
  have slarge : A.frame+112+A.copied+A.header+2*A.count < 2^w := stack ▸ ceiling
  have ib : A.ibase = A.frame+112+A.copied+A.header := rfl
  have hb : A.hbase = A.frame+112+A.copied+A.header+A.count := rfl
  have strideFit : B.layout.processors*B.layout.stride = A.frame := by rw [lstride]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,dw⟩
  · intro x hx
    change x ∈ [A.frame,u.val,A.teams,A.processors,A.literal,A.link,A.header,A.ibase,A.hbase,d,
      A.dense+p.offset,A.broadcastBase,off,A.copied,A.dense,p.entry.length,w] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : w < 2^w := Nat.lt_two_pow_self
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;>
      first | omega | (dsimp only [dense,broadcastBase]; omega)
  · exact ⟨three,u.isLt,procs,link,hdr,block,le_rfl,by change A.frame+31 ≤ A.frame+112+A.copied; omega,
      by change A.frame+112+A.copied+A.header < 2^w; omega⟩
  · refine ⟨slot,copies,by change A.frame+112+A.copied ≤ 2^w; omega,?_,?_⟩
    · intro x hx
      change x < A.frame at hx
      change ¬ (A.frame+112 ≤ x ∧ _); omega
    · intro j hj
      change ¬ (A.frame+112 ≤ A.frame+j ∧ _); omega
  · refine ⟨by change A.frame+112 < 2^w; omega,le_rfl,?_⟩
    change A.frame+112+p.entry.length*w+81*w < 2^w
    have e : p.entry.length*w+81*w = p.offset := by unfold ReferencePacket.offset; ring
    omega
  · refine ⟨lit, fun x hx => (livePinAddress_lt B.layout hx).trans_le ?_, ?_, ?_⟩
    · rw [strideFit]; omega
    · intro x hx
      change x < A.count at hx
      change A.ibase+x < 2^w
      omega
    · intro x hx _
      change x < A.count at hx
      change A.hbase+x < 2^w
      omega
  · refine ⟨lit,?_,?_⟩
    · intro i hi
      exact (livePinAddress_lt B.layout (show i < B.layout.count from hi.trans_le dw)).trans_le (by rw [strideFit]; omega)
    · intro i hi
      change i < d at hi
      change A.frame+112+p.offset+i < 2^w
      omega

end StartupArena
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointHeaderBoot
section
/-! # Copying the canonical common header after the complete physical packet startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Pins ProcessorSlots

/-- The installed packet and complete common header at the branch instruction. -/
structure BootHeaderState {w d : ℕ} {L : Pins.Layout} (F : ProcessorFields L) (f : BroadcastFrame)
    (A : AdviceLayout) (p : ReferencePacket w d) (pub : Arg → Word w) (bits : List Bool)
    (s : Bank w) (mem : Memory w) : Prop where
  /-- All words of the original signed processor inputs survive the copy. -/
  input : F.ContainsInput mem
  /-- The ordinary boot frame retains its scalar operands. -/
  frame : PacketFrame L f A p.entry.length w (readings pub) (readings mem)
  /-- All 31 ordinary frame values, including caller-supplied cable, slot and cell fields. -/
  core (i : Fin 31) : mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))
  /-- The packed decoder's 81 extended frame values survive. -/
  extension (i : Fin 81) : mem ((pub 0).val+31+i.val) = p.extension i
  /-- The residue entry certificate remains at its packed source. -/
  entry : DiagonalTallyBits.WordsAt mem A.dst (p.entry.map wordBits)
  /-- Every true reference bit is still available in the advised array. -/
  reference (i : Fin d) : mem (L.starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat
  /-- One physical word per bit of the actual canonical common header. -/
  header : FlatAt mem f.dst bits
  /-- Physical geometry and reference partner are available to the branch selector. -/
  registers : f.Stable (readings s)

/-- The actual executed instruction prefix before selecting either signed branch. -/
def bootHeader : Code := .seq Evaluator.unitStartup readBroadcast

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 3500 in
/-- Execute the packet startup on an arbitrary physical wire assignment carrying the common header. -/
theorem packet_header_runCommonWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (wire : Exterior R r link → Bool) (common : ∀ b, (L.exteriorEquiv wire).broadcast b = headerBits bits length)
    (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ext := wire
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt := by
  intro G ext loc F f p initial scalar room advice extended off cap star frameBefore apart
  have hw : 0 < w := by
    by_contra! hz
    have h := extended.frameBound
    simp [show w = 0 by omega] at h
  obtain ⟨bs,b,mb,boot,bc,_,input,frame,extension,entry,ref,core⟩ :=
    jointPacket_run_coreWith physical P S pack link n e fit u pin ext ibase hbase starbase pub mac s f A
      scalar room advice extended off cap star
  obtain ⟨cs,z,mz,copy,cc,stable,stored,values⟩ :=
    native_copy L G u pin ext bits length common
      ibase hbase starbase dst pub mac b mb hw input frame.broadcast room
  change readings mz = f.copied (readings mb) L.header at stored
  have kept (addr : ℕ) (away : addr < dst ∨ dst+L.header ≤ addr) : mz addr = mb addr := by
    apply Fin.ext
    have value := congrFun stored addr
    change readings mz addr = (if dst ≤ addr ∧ addr-dst < L.header then _ else readings mb addr) at value
    change readings mz addr = readings mb addr
    simpa only [ite_eq_right (show ¬ (dst ≤ addr ∧ addr-dst < L.header) by omega)] using value
  have packetWord (addr : ℕ) (lo : A.dst ≤ addr) (hi : addr < A.dst+p.bits.length) :
      mz addr = mb addr := kept addr (by omega)
  have inputRoom : F.header.length ≤ (pub 0).val := by
    rw [F.header_length, scalar.input_extent]
    exact room.input
  have run : Runs pub mac bootHeader s initial (bs++cs) z mz := boot.seq copy
  refine ⟨_,_,_,run,(RAMBuckets.cost_append ..).trans_le (Nat.add_le_add bc cc),
    run.unsigned_events (by decide),?_,?_,?_,?_,?_,?_,flatAt_of_values hw mz dst bits values,stable⟩
  · intro j hj
    exact (kept j (.inl (by omega))).trans (input j hj)
  · apply frame.congr
    intro i hi
    exact congrArg Fin.val (kept ((pub 0).val+i) (.inl (by omega)))
  · intro i
    exact (kept ((pub 0).val+i.val) (.inl (by have := i.isLt; omega))).trans (core i)
  · intro i
    exact (kept ((pub 0).val+31+i.val) (.inl (by omega))).trans (extension i)
  · apply DiagonalTallyBits.words_congr mb mz A.dst w _ entry
    · intro v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact length_wordBits x
    · intro addr lo hi
      have bound : p.entry.length*w ≤ p.bits.length := by
        rw [p.bits_length,ReferencePacket.offset,Nat.mul_comm w (p.entry.length+81),Nat.add_mul]
        omega
      rw [List.length_map] at hi
      exact packetWord addr lo (hi.trans_le (Nat.add_le_add_left bound _))
  · intro i
    change mz (starbase+i.val) = _
    rw [packetWord _ (by omega) (by rw [p.bits_length]; omega)]
    exact ref i

/-- The signed site starts from the genuine time-zero RAM of the canonical exterior
assignment, boots the scalar frame, gathers the advised packet, installs its extended
frame and reads the full broadcast from the real partner blocks. -/
theorem packet_header_runWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ext := exterior L bits length payload
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt := by
  exact packet_header_runCommonWith physical P S pack link n e fit u pin L bits length
    (exterior L bits length payload) (exterior_header L bits length payload)
    ibase hbase starbase dst pub mac s A

/-- The ordinary signed processor instance of the physical packet header result. -/
theorem packet_header_run (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let ext := exterior L bits length payload
    let loc := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u L.header dst
    let p := pack u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    PacketFrame loc f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    (pub 0).val+112 ≤ dst → (A.dst+p.bits.length ≤ dst ∨ dst+L.header ≤ A.dst) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget A.count w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ BootHeaderState F f A p pub bits t mt :=
  packet_header_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin L bits length payload
    ibase hbase starbase dst pub mac s A

set_option maxRecDepth 3500 in
/-- The whole header startup on the site's actual 32-word bank. Every team's literal
contains the encoded frame base, physical header layout and exact packet charge. The
reference address follows the 81 decoded frame words by construction. -/
theorem allocated_packet_header_runWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
    (S : SiteData R r reg 32 w a)
    (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg 32 r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase frameBase dense dst : Fin (R+1) → ℕ) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    let G₀ := wiringWith physical P S d link n e fit
    let A := fun v => (⟨adviceOffsetWith physical r 32 reg w n,(pack v).bits.length,dense v⟩ : AdviceLayout)
    let star := fun v => dense v + (pack v).offset
    let B := fun v => operandsAtSite G₀ v (ibase v) (hbase v) (star v) (frameBase v) L.header (dst v) (A v) (pack v)
    let T := S.withOperands B
    let G := wiringWith physical P (T.withPacket pack) d link n e fit
    let F := G.processorFields u pin (exterior L bits length payload) (ibase u) (hbase u) (star u)
    let f := G.transferFrame u L.header (dst u)
    let pub := T.publicWords u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    (B u).Fits w → f.Fits w (frameBase u) → (A u).Fits f w (frameBase u) →
    ExtendedFrame.Fits w (frameBase u) (dense u) (pack u).entry.length →
    frameBase u+112 ≤ dst u → (dense u+(pack u).bits.length ≤ dst u ∨ dst u+L.header ≤ dense u) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget (pack u).bits.length w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      BootHeaderState F f (A u) (pack u) pub bits t mt := by
  intro G₀ A star B T G F f pub initial bound room advice extended above apart
  have base : (pub 0).val = frameBase u := (B u).frameBase_word (S.publicWords u) bound
  have scalar := (B u).packetFrame (S.publicWords u) bound
  apply packet_header_runWith physical P T pack link n e fit u pin L bits length payload (ibase u) (hbase u) (star u)
    (dst u) pub mac s (A u) scalar
  · exact base.symm ▸ room
  · exact base.symm ▸ advice
  · exact base.symm ▸ extended
  · rfl
  · exact le_rfl
  · rfl
  · exact base.symm ▸ above
  · exact apart

/-- The ordinary signed processor instance of the physical packet header result. -/
theorem allocated_packet_header_run (P : TeamOpcode.Program pc reg 32 routines)
    (lib : Fin routines → TeamSite.Macro Q Γ m g) (S : SiteData R r reg 32 w a)
    (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (pin : Fin d → Bool)
    (L : WireLayout (R+1) r link) (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase frameBase dense dst : Fin (R+1) → ℕ) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    let G₀ := wiring P lib S d link n e fit
    let A := fun v => (⟨adviceOffset P lib r w n,(pack v).bits.length,dense v⟩ : AdviceLayout)
    let star := fun v => dense v + (pack v).offset
    let B := fun v => operandsAtSite G₀ v (ibase v) (hbase v) (star v) (frameBase v) L.header (dst v) (A v) (pack v)
    let T := S.withOperands B
    let G := wiring P lib (T.withPacket pack) d link n e fit
    let F := G.processorFields u pin (exterior L bits length payload) (ibase u) (hbase u) (star u)
    let f := G.transferFrame u L.header (dst u)
    let pub := T.publicWords u
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord w F.header)
    (B u).Fits w → f.Fits w (frameBase u) → (A u).Fits f w (frameBase u) →
    ExtendedFrame.Fits w (frameBase u) (dense u) (pack u).entry.length →
    frameBase u+112 ≤ dst u → (dense u+(pack u).bits.length ≤ dst u ∨ dst u+L.header ≤ dense u) →
    ∃ es t mt, Runs pub mac bootHeader s initial es t mt ∧
      traceCost es ≤ jointBudget (pack u).bits.length w + f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      BootHeaderState F f (A u) (pack u) pub bits t mt :=
  allocated_packet_header_runWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin L bits length payload
    ibase hbase frameBase dense dst mac s

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPreparedInput
section
/-! # Geometry input survives the substituted-index choices at evaluation startup

The pin stage writes the substituted-index interval and the live copy on the lead team. The
geometry evaluator reads the original processor fields, the common copied header and the boot
frame. Separation of those three intervals preserves the geometry input for every guessed index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader

/-- The boot state words read by the geometry evaluator, independent of transient registers. -/
structure ProfileOperands {w d : ℕ} {L : Pins.Layout} (P : Pins.ProcessorFields L) (f : BroadcastFrame)
    (A : AdviceLayout) (rp : ReferencePacket w d) (pub : Arg → Word w) (bits : List Bool) (mem : Memory w) : Prop where
  /-- Original time-zero words on the physical processor tapes. -/
  input : P.ContainsInput mem
  /-- Ordinary scalar frame supplying the broadcast dimensions. -/
  frame : PacketFrame L f A rp.entry.length w (readings pub) (readings mem)
  /-- Extension fields decoded from the reader's actual reference packet. -/
  extension : ∀ i : Fin 81, mem ((pub 0).val+31+i.val) = rp.extension i
  /-- The common exterior header copied word by word. -/
  header : FlatAt mem f.dst bits

/-- The ordinary boot and broadcast-copy postcondition supplies exactly these inputs. -/
theorem ProfileOperands.from_boot {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L} {f A rp pub bits bank mem}
    (h : BootHeaderState (w := w) (d := d) P f A rp pub bits bank mem) : ProfileOperands P f A rp pub bits mem :=
  ⟨h.input,h.frame,h.extension,h.header⟩

/-- A physical interval is disjoint from the two writable pin banks. The live-copy bank
needs only the number of genuine pin positions, even if a literal has unused positions. -/
def PinClear (L : Pins.Layout) (start count : ℕ) : Prop :=
  (start+count ≤ L.ibase ∨ L.ibase+L.count ≤ start) ∧
    (start+count ≤ L.hbase ∨ L.hbase+L.width ≤ start)

private theorem PinClear.read {w : ℕ} {L : Pins.Layout} {start count : ℕ} (clear : PinClear L start count)
    (guess : ℕ → Bool) (m : Memory w) (i : ℕ) (hi : i < count) :
    Pins.preparedMemory L guess m L.count (start+i) = m (start+i) := by
  apply Pins.preparedMemory_other
  · intro x hx; obtain ⟨ha,_⟩ := clear; omega
  · intro x _ active; have hwidth := active.2; obtain ⟨_,hb⟩ := clear; omega

/-- Every possible true pin assignment produces the same profile, advice and geometry
operands on the real post-preparation memory. -/
theorem ProfileOperands.prepared {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f A} {rp : ReferencePacket w d} {pub bits mem} (h : ProfileOperands P f A rp pub bits mem)
    (guess : ℕ → Bool) (input : PinClear L 0 P.header.length) (frame : PinClear L (pub 0).val 112)
    (header : PinClear L f.dst bits.length) : ProfileOperands P f A rp pub bits (Pins.preparedMemory L guess mem L.count) := by
  refine ⟨fun a ha => ?_,h.frame.congr (fun i hi => ?_),fun i => ?_,fun i => ?_⟩
  · have eq := input.read guess mem a ha
    rw [Nat.zero_add] at eq
    exact eq.trans (h.input a ha)
  · exact congrArg Fin.val (frame.read guess mem i (by omega))
  · simpa only [Nat.add_assoc] using (frame.read guess mem (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using h.extension i)
  · exact (header.read guess mem i i.isLt).trans (h.header i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionStartupRate
section
/-! # Word bounds for the physically allocated startup regions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.StartupArena

open Filter TeamScales

/-- At the manuscript widths the entire startup uses less than one processor-length
per processor and leaves another full such region below the word modulus. This estimate
is uniform even at the minimum logarithmic word width, with no restriction on the
number of processors. The second, wide boot copy may use one local block per processor. -/
theorem eventually_fits {ξ α : ℝ} (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r teams header copied w : ℕ),
      0 < r → 2 < teams → header ≤ r*TeamScales.link ξ teams n → copied ≤ r*block ξ n →
      logWidth r n ≤ w →
      let arena : StartupArena := ⟨teams,r,TeamScales.literal α n,TeamScales.link ξ teams n,header,copied⟩
      arena.next < r*n ∧ arena.next+r*n < 2^w := by
  have large := eventually_rpow_gap (by linarith : 1-ξ/3 < 1) 20
  filter_upwards [large,eventually_ge_atTop 226] with n room hn
  intro r teams header copied w hr three hc cp wide arena
  have input := input_fields_le (by omega : 1 ≤ n) hx.le hxa teams
  let H := block ξ n
  have small : 20*H ≤ n := by
    have floor : (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    rw [Real.rpow_one] at room
    exact_mod_cast (show 20*(H:ℝ) ≤ (n:ℝ) by linarith)
  have nativeInput : r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n) ≤ r*(3*H) := Nat.mul_le_mul_left _ input
  have pins : 2*(r*TeamScales.literal α n) ≤ r*(3*H) := by
    rw [←Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    omega
  have maxLink : TeamScales.link ξ teams n ≤ 3*H := (Nat.le_mul_of_pos_left _ (by omega : 0<teams-1)).trans (by omega)
  have hdr := hc.trans (Nat.mul_le_mul_left r maxLink)
  have blockRoom : 10*H+112 < n := by omega
  have per : r*(10*H+112) < r*n := Nat.mul_lt_mul_of_pos_left blockRoom hr
  have constant : 112 ≤ r*112 := Nat.le_mul_of_pos_left _ hr
  have start : arena.next < r*n := by
    rw [StartupArena.next_eq]
    change r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n)+112+copied+header+2*(r*TeamScales.literal α n) < r*n
    change copied ≤ r*H at cp
    calc
      _ ≤ r*(3*H)+r*112+r*H+r*(3*H)+r*(3*H) := by omega
      _ = r*(10*H+112) := by ring
      _ < r*n := per
  have log : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  have fit : 2*n*r ≤ 2^w := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (log ▸ wide))
  exact ⟨start, (Nat.add_lt_add_right start (r*n)).trans_le (by rw [show r*n+r*n = 2*n*r by ring]; exact fit)⟩

end TeamContraction.ProcessorSlots.StartupArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeep
section
/-! # Physical reader words protected across the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

/-- The team selector and the four ordinary operands of the chosen matrix reader. -/
def readerControls : List ℕ := [0,19,28,29,30]

/-- The exact memory reads needed from before subtotal completion, excluding its newly
serialized tally. -/
def ReaderReads (A : StartupArena) (entryWords indexBits w a : ℕ) : Prop :=
  (∃ k ∈ readerControls, a=A.frame+k) ∨ (∃ i < entryWords*w, a=A.dense+i) ∨
  (∃ i < indexBits, a=A.ibase+i) ∨ (∃ i < indexBits, a=A.hbase+i)

/-- On the actual length allocation all four reader ranges end at or before the
first word reserved for subsequent directory and geometry computations. -/
theorem ReaderReads.below {A : StartupArena} {entries pins w x : ℕ}
    (h : ReaderReads A entries pins w x) (packet : entries*w ≤ A.copied) (pin : pins ≤ A.count) :
    x < A.next := by
  rcases h with ⟨k,hk,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  all_goals simp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,
    StartupArena.dense]
  · simp [readerControls] at hk; omega
  all_goals omega

/-- Every other primary field may be changed while these reader words are retained. -/
theorem ReaderReads.ne_field {A : StartupArena} {entries pins w x k : ℕ}
    (h : ReaderReads A entries pins w x) (small : k < 112) (other : k ∉ readerControls) : x ≠ A.frame+k := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · intro eq; exact other ((Nat.add_left_cancel eq) ▸ hj)
  all_goals simp only [StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega

/-- The team selector, reader operands and packed gate advice survive from boot.
The two indexed inputs survive from the actual substituted and live pin snapshot. -/
structure ReaderKept {w : ℕ} (A : StartupArena) (entryWords indexBits : ℕ)
    (boot postPin final : Memory w) : Prop where
  control : ∀ k ∈ readerControls, final (A.frame+k)=boot (A.frame+k)
  dense : ∀ i < entryWords*w, final (A.dense+i)=boot (A.dense+i)
  row : ∀ i < indexBits, final (A.ibase+i)=postPin (A.ibase+i)
  col : ∀ i < indexBits, final (A.hbase+i)=postPin (A.hbase+i)

/-- The team selector tested by the final reader is the team installed by
the boot frame, for every team and every returning run. -/
theorem ReaderKept.teamAt {w entries pins : ℕ} {A : StartupArena} {l : Pins.Layout}
    {pub : Arg → Word w} {boot postPin final : Memory w}
    (kept : ReaderKept A entries pins boot postPin final)
    (head : (pub 0).val=A.frame) (frame : Pins.Frame l (readings pub) (readings boot)) :
    (final (pub 0).val).val=l.team := by
  have retained : final (pub 0).val=boot (pub 0).val := by
    simpa only [head,Nat.add_zero] using kept.control 0 (by decide)
  exact (congrArg Fin.val retained).trans frame.team

/-- A verified RAM update preserving the addressed reads advances the snapshot. -/
theorem ReaderKept.advance {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem before after : Memory w}
    (h : ReaderKept A entries pins boot pinMem before)
    (same : ∀ a, ReaderReads A entries pins w a → after a=before a) :
    ReaderKept A entries pins boot pinMem after := by
  refine ⟨fun k hk => (same _ (Or.inl ⟨k,hk,rfl⟩)).trans (h.control k hk),
    fun i hi => (same _ (Or.inr (Or.inl ⟨i,hi,rfl⟩))).trans (h.dense i hi),
    fun i hi => (same _ (Or.inr (Or.inr (Or.inl ⟨i,hi,rfl⟩)))).trans (h.row i hi),
    fun i hi => (same _ (Or.inr (Or.inr (Or.inr ⟨i,hi,rfl⟩)))).trans (h.col i hi)⟩

/-- The native pin loop stores only in the two high, disjoint input arrays. At its
actual exit both the original gate advice and the four ordinary boot words persist. -/
theorem ReaderKept.of_prepared {w : ℕ} (A : StartupArena) (p : Pins.Layout) (bits : ℕ → Bool)
    (boot : Memory w) (entries pins : ℕ) (packet : entries*w ≤ A.copied)
    (ibase : p.ibase=A.ibase) (hbase : p.hbase=A.hbase) :
    let m := Pins.preparedMemory p bits boot p.count
    ReaderKept A entries pins boot m m := by
  intro m
  have low (x : ℕ) (hx : x<A.ibase) : m x=boot x := by
    apply Pins.preparedMemory_other
    · intro i _; rw [ibase]; omega
    · intro i _ _; rw [hbase]; unfold StartupArena.hbase; omega
  refine ⟨?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro k hk; apply low; simp [readerControls] at hk
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  · intro i hi; apply low; unfold StartupArena.ibase StartupArena.broadcastBase; omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end
