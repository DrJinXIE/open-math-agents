-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0358
import OAI.Fused.B0339
import OAI.Fused.B0356
import OAI.Computability.BorderVNP.TransmissionHeaderPreserved
import OAI.Fused.B0390x1
import OAI.Fused.B0309x0
import OAI.Computability.BorderVNP.CubeHostScatterProgram
import OAI.Fused.B0364
import OAI.Fused.B0293x2
import OAI.Fused.B0309x1
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleInverse
import OAI.Fused.B0375x0
import OAI.Fused.B0375x1
import OAI.Fused.B0360

-- SOURCE OAI.Computability.BorderVNP.FiniteProfileContinuation
section
/-! # Field-valued continuations after the accepted physical profile

The finite positive branch first prepares pins and reconstructs geometry, then executes
private placement and the rest of the actual program. Every charged native path has one
such chronological decomposition. Its field weight is the continuation's field product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction PackedHistoryCircuit GeometryAdvice
open FiniteEvaluator (weight weight_seq positive_weightedBodyEquiv)
open private seq_assoc from OAI.Fused.B0208

/-- The first two commands of the finite positive body in the order actually assembled. -/
def placedBody (placement rest : Code) : Code := .seq preparePins (.seq (.seq reconstruct placement) rest)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

theorem placedBody_split (placement rest : Code) {s m es z mz} :
    Runs pub mac (placedBody placement rest) s m es z mz ↔
      Runs pub mac (.seq pinGeometry (.seq placement rest)) s m es z mz := by
  have shift {t mt fs} : Runs pub mac (.seq (.seq reconstruct placement) rest) t mt fs z mz ↔
      Runs pub mac (.seq reconstruct (.seq placement rest)) t mt fs z mz := seq_assoc.symm
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) rest)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement rest)) _ _ _ _ _
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),shift]

variable {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
variable (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
local notation "macros" => TeamSiteEvents.macros lib fuel

/-- The physical fresh guess and all gates have field weight one. Reassociation of the
opcode fragments preserves every private return identifier of the remaining computation. -/
theorem placedBody_weight (placement rest : Code) {s mem gs t mt fs z mz}
    (front : Runs pub macros pinGeometry s mem gs t mt) (tail : Runs pub macros (.seq placement rest) t mt fs z mz) :
    weight pub lib ret fuel (placedBody placement rest) s (gs++fs) = weight pub lib ret fuel (.seq placement rest) t fs := by
  obtain ⟨a,ma,p,h,hg,pins,geometry⟩ := Runs.seq_iff.mp front
  obtain ⟨b,mb,c,r,hf,place,remaining⟩ := Runs.seq_iff.mp tail
  have neutral := pinGeometry_pathProduct lib ret fuel front
  change weight pub lib ret fuel (.seq preparePins reconstruct) s gs = 1 at neutral
  rw [hg,weight_seq pub lib ret fuel pins geometry] at neutral
  rw [hg,hf,show (p++h)++(c++r) = p++((h++c)++r) by simp [List.append_assoc],placedBody,
    weight_seq pub lib ret fuel pins ((geometry.seq place).seq remaining),weight_seq pub lib ret fuel (geometry.seq place) remaining,
    weight_seq pub lib ret fuel geometry place,weight_seq pub lib ret fuel place remaining]
  rw [mul_assoc,← mul_assoc,neutral,one_mul]

variable {k o : ℕ} {bank : Bank w} {orig : Memory w}

/-- Dependent local histories after one actual substituted pin choice. -/
abbrev TailChoices (body tail : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (E : (Fin k → Bool) ≃ Returns body pub mac bank mem) :=
  Σ q : Fin k → Bool, Returns tail pub mac (E q).val.2.1 (E q).val.2.2

/-- After the true wide boot and positive broadcast copy, accepted physical paths are
indexed by the checked profile's exact fresh choices and by genuine remaining field
histories on its returned memory. A malformed profile has no such path. All cutoffs
refer to the chronological events, including every private callback's actual tape. -/
theorem positive_profile_fibers {L : RoutingISA.Pins.Layout} (fields : RoutingISA.Pins.ProcessorFields L)
    (f : BroadcastFrame) (placement rest : Code) {start post after hs ready saved} (bank : Bank w)
    (boot : Runs pub macros wideStartup bank (processorMemory fields w) start post after)
    (copy : Runs pub macros readBroadcast post after hs ready saved) (stable : f.Stable (readings ready))
    (mode : (saved f.dst).val ≠ 0) (falls : (placedBody placement rest).withoutAccept = true)
    (ticks burst clock : ℕ) (fits : start.length+hs.length+2 ≤ ticks)
    (ok : Prop) (pinTicks dest : ℕ) (words : Fin o → ℕ) {resident : (Fin k → Bool) → Memory w → Prop}
    (checked : ProfilePaths pinGeometry k pub macros (Function.update ready 10 (saved f.dst)) saved ok pinTicks dest words resident) :
    let whole := placedBody placement rest
    let tail := Code.seq placement rest
    let inBank := Function.update ready 10 (saved f.dst)
    let M := processorMachine (dispatchTable wideStartup whole) pub macros bank fields
    let remaining := ticks-(start.length+hs.length+2)
    (Nonempty (NativePath M ticks burst clock) → ok) ∧
    (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub macros inBank saved,
      (∀ q, (E q).val.1.flatMap TeamRAM.Event.choices = List.ofFn q ∧ Within pinTicks 0 1 (E q).val.1 ∧
        resident q (E q).val.2.2 ∧ ∀ i, readings (E q).val.2.2 (dest+i.val) = words i) ∧
      ∃ R : {z : TailChoices pinGeometry tail pub macros inBank saved E //
          Within remaining burst clock ((E z.1).val.1++z.2.val.1)} ≃ NativePath M ticks burst clock,
      ∀ z, (R z).val = dispatchPrefix f saved start hs ++ ((E z.val.1).val.1++z.val.2.val.1) ∧
        weight pub lib ret fuel (dispatchTable wideStartup whole) bank (R z).val =
          weight pub lib ret fuel tail (E z.val.1).val.2.1 z.val.2.val.1) := by
  intro whole tail inBank M remaining
  obtain ⟨wrap,wrapped⟩ := positive_weightedBodyEquiv pub lib ret fuel whole fields f bank boot copy stable mode falls ticks burst clock fits
  let asBody : Returns (.seq pinGeometry tail) pub macros inBank saved ≃ Returns whole pub macros inBank saved :=
    Equiv.subtypeEquivRight (fun _ => (placedBody_split placement rest).symm)
  let join := seqReturnEquiv pinGeometry tail pub macros inBank saved
  constructor
  · rintro ⟨y⟩
    exact checked.passes.mp ⟨(join.symm (asBody.symm (wrap.symm y).val)).1⟩
  · intro valid
    obtain ⟨E,effects⟩ := checked.outputs valid
    let choice := Equiv.sigmaCongrLeft (β := fun v : Returns pinGeometry pub macros inBank saved =>
      Returns tail pub macros v.val.2.1 v.val.2.2) E
    let run := (choice.trans join).trans asBody
    let limited := run.subtypeEquiv (p := fun z => Within remaining burst clock ((E z.1).val.1++z.2.val.1))
      (q := fun z => Within remaining burst clock z.val.1) (fun _ => Iff.rfl)
    refine ⟨E,fun q => ⟨(effects q).1,pinGeometry_within (E q).property (effects q).2.1,
      checked.memory (E q) q (effects q).1,(effects q).2.2.2⟩,limited.trans wrap,fun z => ?_⟩
    have hw := wrapped (limited z)
    exact ⟨hw.1,hw.2.trans (placedBody_weight lib ret fuel placement rest (E z.val.1).property z.val.2.property)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileTeamFront
section
/-! # The unique physical history prefix at a finite field team

The zero matrix-pin width in §3.4 leaves a single returning history for a valid
profile. Its exact register and memory pair carries the copied header, substituted
processor inputs, and emitted geometry words into the remaining field evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator PackedHistoryCircuit
open FiniteEvaluator (weight weight_seq)
open private enterBody bodyReturnsEquiv prefixBounds from OAI.Fused.B0343
open private weight_one selector_weight from OAI.Fused.B0356
open private within_seq from OAI.Fused.B0356
open private PinClear.read from OAI.Fused.B0325

/-- The actual wide startup, selector and positive geometry prefix, linked in that order. -/
abbrev profileFront := dispatchTable wideStartup pinGeometry

variable {R r lit link inner n w o tapes states : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
variable (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ tapes states) (ret : FieldProcessor.Returns Q Γ K tapes 8) (fuel : ℕ)
local notation "mac" => TeamSiteEvents.macros lib fuel
local notation "fields" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "loc" => Wiring.pinLayout G u ib hb sb
local notation "transfer" => Wiring.transferFrame G u header dst
local notation "orig" => processorMemory fields w
local notation "Front" => Returns profileFront pub mac bank orig

/-- The finite pin chooser uses no fresh word on any team, including team zero. -/
theorem finite_guessWidth : (loc).guessWidth = 0 := by simp [Pins.Layout.guessWidth,Wiring.pinLayout]

/-- The only guess available at this physical field site. -/
def noPin : Fin (loc).guessWidth → Bool := fun i => False.elim (by have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega)

/-- A receipt for the actual returned prefix, with its native field scalar, paid time,
common copied header, complete low-memory semantics and physically written row words. -/
structure FrontReceipt (z : Front) (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool)
    (clock fresh origin : ℕ) (words : Fin o → ℕ) : Prop where
  unique (y : Front) : y = z
  bound : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1
  weight : weight pub lib ret fuel profileFront bank z.val.1 = 1
  headerAt : JointHeader.FlatAt z.val.2.2 dst bits
  rows (i : Fin o) : readings z.val.2.2 (origin+i.val) = words i
  source : ∃ (snap : BootSnapshot G u Fin.elim0 ext ib hb sb header dst wideStartup pub mac bank)
      (hs : List (TeamRAM.Event w)) (ready : Bank w) (saved : Memory w)
      (step : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved),
    Runs pub mac readBroadcast snap.registers snap.mem hs ready saved ∧
    (transfer).Stable (readings ready) ∧ (saved dst).val = 1 ∧ JointHeader.FlatAt saved dst bits ∧
    (∀ i : Fin 31, saved ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    (∀ i : Fin 81, saved ((pub 0).val+31+i.val) = extension i) ∧
    z.val = (dispatchPrefix transfer saved snap.events hs ++ step.val.1,step.val.2) ∧
    (∀ i < fresh, z.val.2.2 i = Pins.preparedMemory loc (Pins.extendGuess (noPin G u ib hb sb)) saved (loc).count i)

set_option maxRecDepth 3500 in
/-- For a given canonical exterior, this real processor prefix returns exactly when
its guard passes. On acceptance it has one chronology, with zero private choices. -/
theorem checked_front (count : ℕ) (extension : Fin 81 → Word w) (bits : List Bool) (ok : Prop)
    (clock fresh origin : ℕ) (words : Fin o → ℕ)
    (installed : CheckedProfileBoot G u Fin.elim0 ext ib hb sb header dst pub mac bank count extension bits ok
      clock fresh origin words) (before : dst+bits.length ≤ fresh) (clear : PinClear loc dst bits.length) :
    (Nonempty Front ↔ ok) ∧ (ok → ∃ z : Front,
      FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension bits clock fresh origin words) := by
  obtain ⟨snap,hs,ready,saved,bootTime,read,readTime,stable,mode,core,extended,flat,paths⟩ := installed
  have positive : (saved (transfer).dst).val ≠ 0 := by change (saved dst).val ≠ 0; omega
  let wrap := bodyReturnsEquiv (eval := pinGeometry) transfer snap.run (by decide) read stable positive
  have wrap_val (x : Returns pinGeometry pub mac (Function.update ready 10 (saved dst)) saved) :
      (wrap x).val = (dispatchPrefix transfer saved snap.events hs ++ x.val.1,x.val.2) := by
    change (snap.events++(hs++dispatchEvents transfer saved x.val.1),x.val.2) = _
    simp [dispatchPrefix,dispatchEvents,List.append_assoc]
  refine ⟨wrap.nonempty_congr.symm.trans paths.passes,?_⟩
  intro pass
  obtain ⟨E,effects⟩ := paths.outputs pass
  let empty := noPin G u ib hb sb
  let step := E empty
  let z := wrap step
  have guess := (effects empty).1
  have emptyList : List.ofFn empty = [] := by apply List.eq_nil_of_length_eq_zero; simpa using finite_guessWidth G u ib hb sb
  have noChoices : step.val.1.flatMap TeamRAM.Event.choices = [] := guess.trans emptyList
  have oneGuess (v : Fin (loc).guessWidth → Bool) : v=empty := by
    funext i; have hi := i.isLt; have zero := finite_guessWidth G u ib hb sb; omega
  have paid := (effects empty).2.1
  have pin := pinGeometry_within step.property paid
  have geometry : Within clock 0 0 step.val.1 := ⟨pin.cost,pin.length,fun e he => by
    rw [(List.flatMap_eq_nil_iff.mp noChoices) e he]; decide⟩
  obtain ⟨bc,ct⟩ := prefixBounds transfer snap.run (by decide) (by decide) read
  have loaded : snap.events.length+hs.length+2 ≤ wideStartupBudget w count+(transfer).readTicks+2 := by
    rw [snap.run.deterministic_cost (by decide)] at bootTime
    rw [read.deterministic_cost (by decide)] at readTime
    omega
  have full : Within (wideStartupBudget w count+(transfer).readTicks+2+clock) 0 0 z.val.1 := by
    rw [wrap_val,within_seq]
    exact ⟨⟨bc.cost.trans (by omega),bc.length,bc.choices⟩,
      ⟨geometry.cost.trans (by rw [ct]; omega),geometry.length,geometry.choices⟩⟩
  have phase : Runs pub mac (select pinGeometry) ready saved (dispatchEvents transfer saved step.val.1) step.val.2.1 step.val.2.2 :=
    (select_iff transfer pinGeometry ready saved stable).mpr ⟨_,rfl,by simp only [positive,ite_false]; exact step.property⟩
  have value : weight pub lib ret fuel profileFront bank z.val.1 = 1 := by
    change weight pub lib ret fuel (dispatchTable wideStartup pinGeometry) bank (snap.events++(hs++dispatchEvents transfer saved step.val.1)) = 1
    rw [dispatchTable,weight_seq pub lib ret fuel snap.run (read.seq phase),weight_seq pub lib ret fuel read phase,
      weight_one pub lib ret fuel snap.run (by decide) (by decide),weight_one pub lib ret fuel read (by decide) (by decide),
      one_mul,one_mul,selector_weight pub lib ret fuel transfer stable positive step.property]
    exact pinGeometry_pathProduct lib ret fuel step.property
  have low := paths.memory step empty guess
  refine ⟨z,fun y => ?_,full,value,?_,(effects empty).2.2.2,?_⟩
  · let chosen := E.trans wrap
    exact (chosen.apply_symm_apply y).symm.trans (congrArg chosen (oneGuess (chosen.symm y)))
  · apply flat.congr
    intro i
    exact (low _ (by have := i.isLt; omega)).trans (PinClear.read clear (Pins.extendGuess empty) saved i.val i.isLt)
  · exact ⟨snap,hs,ready,saved,step,read,stable,mode,flat,core,extended,wrap_val step,low⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeReadLocation
section
/-! # Every live cube operand in the length-only allocation

A later host or task write can affect the cube only at an actual lookup frame
word, an address in the packet/triple region, or a word in the installed
fixed field deck. The physical receiving-cell bank lies between the last
two intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyPacketEmit
open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open private packet_end_le from OAI.Fused.B0353x2

variable {F : Type*} [Fintype F] {w : ℕ} (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "deckEnd" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => bankWidth a.n a.b a.h a.K a.s

omit [Fintype F] in
/-- Lookup addresses depend only on the physical vertex triples and the shape of the
fixed deck. The stored words may encode arbitrary scalar positions. -/
theorem read_location_numbered (ids : TableEntry a.n a.b a.h a.K a.s → ℕ) (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.stop ids) := by
  have deck : (CubeConstants.arenaEnd a.stop ids) = a.stop+2+(CubeConstants.recipes a.n a.b a.h a.K a.s).length + 2^argumentWidth a.n a.b a.h a.K a.s := by
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have positive := Nat.two_pow_pos (argumentWidth a.n a.b a.h a.K a.s)
  have sep := a.separated
  have pack : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
  have packets : a.packetEnd ≤ a.singleBank := by unfold CubeArena.Layout.singleBank; omega
  have publicBelow : a.publicBase ≤ a.cellBank := sep.2.2.2.1.trans (Nat.le_add_right ..)
  have tops : a.vertexBase+3*f.count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _
  cases read with
  | frame j hj => exact .inl ⟨j,hj,rfl⟩
  | zero =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop ∧ a.stop < (CubeConstants.arenaEnd a.stop ids)
    omega
  | one =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+1 ∧ a.stop+1 < (CubeConstants.arenaEnd a.stop ids)
    omega
  | recipe j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ a.stop+2+j ∧ a.stop+2+j<(CubeConstants.arenaEnd a.stop ids)
    omega
  | value j bound =>
    apply Or.inr ∘ Or.inr
    change a.stop ≤ CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j ∧
      CubeConstants.idBase a.stop a.n a.b a.h a.K a.s+j < (CubeConstants.arenaEnd a.stop ids)
    unfold CubeConstants.idBase
    omega
  | triple j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ f.triples+j ∧ f.triples+j<a.cellBank
    rw [tripleBase]
    change j < 3*f.count at bound
    omega
  | bank i j bound =>
    apply Or.inr ∘ Or.inl
    change a.header.packetBase ≤ (visits i).base+j ∧ (visits i).base+j<a.cellBank
    obtain ⟨p,hp⟩ := banks i
    rw [hp]
    have upper := packet_end_le A p
    rw [placed] at upper
    change A.packetAddr p+width ≤ a.packetEnd at upper
    have lo : A.packetBase ≤ A.packetAddr p := Nat.le_add_right ..
    rw [placed] at lo
    omega

/-- The only three regions reached by the actual allocated finite-field cube lookup. -/
theorem read_location_frame (f : Frame) (dst : ℕ) (tripleBase : f.triples=a.vertexBase)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) (cap : f.count ≤ a.vertexCap)
    (visits : Fin f.count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table f a.stop visits dst demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_numbered a table (CubeDeck.entry table) f dst tripleBase A placed cap visits banks demand pub read

/-- The original contiguous task reservation is a specialization of the same lookup read geometry. -/
theorem read_location (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase=a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap)
    (visits : Fin count → Visit a.n a.b a.h a.K a.s) (banks : ∀ i, ∃ p, (visits i).base=A.packetAddr p)
    (demand : ℕ) (pub : Arg → Word w) {addr : ℕ}
    (read : CubePacket.ReadAt
      (CubeDeck.inputs table (frame a table B l sw bw count) a.stop visits (after a table B l sw bw).ids demand) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (a.header.packetBase ≤ addr ∧ addr<a.cellBank) ∨ (a.stop ≤ addr ∧ addr<deckEnd) :=
  read_location_frame a table (frame a table B l sw bw count) (after a table B l sw bw).ids rfl A placed cap visits banks demand pub read

end FiniteEvaluator.CubeAllocation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ) (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- This three-way classification holds at every authentic raw word assignment,
using the native team count and true packet addresses. -/
theorem cubeRead_location {addr : ℕ} (read : CubePacket.ReadAt Y pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
      (packetBase ≤ addr ∧ addr < (arena).cellBank) ∨ (fresh ≤ addr ∧ addr < CubeConstants.arenaEnd fresh (CubeDeck.entry table)) := by
  let A := V.bankData R raw packetBase (arena).singleBank
  have count := CubeAllocation.team_count arena (chosen L.bitWidth L.supply raw.1.1) (Fin.val ∘ V.owners R raw.1.1) t.val
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap :=
    (congrArg List.length (V.numbered_pairs R raw t)).symm ▸ count
  exact CubeAllocation.read_location arena table B l sw bw A rfl bounded (V.teamVisit R raw packetBase t)
    (fun i => ⟨((V.teamPairs R raw t).get i).1,rfl⟩) D pub read

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenSuffix
section
/-! # Physical cube operands across the four instructions following ownership

The padding test reads memory without changing it. The host scatter writes
only its owned cable intervals. The stable bundle directory writes ranges and
bundle rows. The control producer writes the four- and six-word owned tables
and frame word 90. These actual images leave the cube operands available
before the subsequent private report preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube Packing

/-- The four fixed instructions following the completed native vertex scan. -/
def code : Code := .block [Padding.verify,HostScatter.program,BundleDirectory.program,CellControlRows.program]

/-- Actual marker-sorted bundle groups and the true tables addressed by the suffix. -/
structure Inputs where
  /-- The stable producer's input and output addresses. -/
  bundles : BundleDirectory.Layout
  /-- Original six-word headers in each cell's sorted order. -/
  groups : ℕ → List BottomReports.BundleHeader
  /-- Width of the physical sorted array. -/
  sortWidth : ℕ
  /-- Addresses of the six-word and four-word per-owned-cell control rows. -/
  control : CellControlRows.Layout

variable {w : ℕ} (H : Inputs) (base : ℕ) (initial : ℕ → ℕ)

/-- The real cable copy into the endpoint cells, after the read-only padding test. -/
def hostImage :=
  let host := HostScatter.Layout.fromFrame base initial
  host.prefix initial host.count

/-- The marker-free bundle table and range stores occur after the cable copies. -/
def Inputs.bundleImage := H.bundles.image H.groups (hostImage base initial) H.bundles.cells

/-- Final image includes the common owned-cell count published in frame word 90. -/
def Inputs.image := H.control.published (H.bundleImage base initial)

/-- Numerical and physical input premises of the four native subroutines, using
the actual preceding writer's image at each boundary. -/
structure Ready (w : ℕ) : Prop where
  paddingHeader : Padding.HeaderFits w base initial
  padding : (Padding.Layout.fromFrame base initial).Fits w initial
  host : (HostScatter.Layout.fromFrame base initial).Fits w initial
  frameRoom : base+94 < 2^w
  headerRoom : initial (base+63)+8 < 2^w
  bundleLoaded : H.bundles.loaded base (hostImage base initial)
  bundleFit : H.bundles.Fits w H.sortWidth
  sections : H.bundles.Sections H.groups H.sortWidth (hostImage base initial)
  total : BundleDirectory.«prefix» H.groups H.bundles.cells=H.bundles.bundles
  controlBase : H.control.frame=base
  fields : H.control.Fields (H.bundleImage base initial)
  controls : H.control.Room w

/-- Chronological bound on this suffix, charging the true local widths and group counts. -/
def Inputs.cost :=
  let p := Padding.Layout.fromFrame base initial
  let h := HostScatter.Layout.fromFrame base initial
  p.budget initial + (68+82*h.count+22*h.incident initial +
    (BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1 +
      (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)))

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

/-- The four actual programs return exactly when the checked padding is valid,
and every successful chronology produces the same computed word image. -/
theorem run (ready : Ready H (pub 0).val (readings mem) w) :
    TestRun pub mac code s mem (H.cost (pub 0).val (readings mem))
      ((Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
      (fun z => z.mem=H.image (pub 0).val (readings mem)) := by
  let init := readings mem
  let pos := (pub 0).val
  let host := HostScatter.Layout.fromFrame pos init
  let bound := 68+82*host.count+22*host.incident init
  let bundleCost := BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1
  let ctlCost := CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots
  let write (t : Bank w) (mt : Memory w) (eq : readings mt=H.bundleImage pos init) :
      BoundedRun pub mac CellControlRows.program t mt ctlCost (fun z => z.mem=H.image pos init) := by
    have r := CellControlRows.program_run pub mac t mt H.control ready.controlBase.symm (eq ▸ ready.fields) ready.controls
    exact r.mono le_rfl (fun _ hz => hz.trans (congrArg H.control.published eq))
  have next (t : Bank w) (mt : Memory w) (eq : readings mt=hostImage pos init) :
      BoundedRun pub mac (.seq BundleDirectory.program CellControlRows.program) t mt (bundleCost+ctlCost)
        (fun z => z.mem=H.image pos init) := by
    have r := BundleDirectory.program_runs pub mac t mt H.bundles H.groups (eq ▸ ready.bundleLoaded)
      ready.bundleFit (eq ▸ ready.sections) ready.total
    exact r.seq (fun u mu he => write u mu (he.trans (congrArg (fun x => H.bundles.image H.groups x H.bundles.cells) eq)))
  have cable (t : Bank w) (mt : Memory w) (eq : readings mt=init) :
      BoundedRun pub mac (.seq HostScatter.program (.seq BundleDirectory.program CellControlRows.program)) t mt
        (bound+(bundleCost+ctlCost)) (fun z => z.mem=H.image pos init) := by
    have r := HostScatter.run_fromFrame pub mac t mt (eq ▸ ready.host) ready.frameRoom (eq ▸ ready.headerRoom)
    rw [eq] at r
    exact r.seq (fun u mu he => next u mu he.2.2)
  have pad := Padding.test_verify pub mac s mem pos rfl ready.paddingHeader ready.padding
  apply (pad.seq (fun t mt h => (cable t mt h).asTest (by decide))).mono le_rfl (by simp only [and_true,pos]) (fun _ h => h)

/-- An address outside the actual host-cable intervals, both bundle tables and
both control tables plus the published count survives the entire suffix. -/
theorem image_outside (a : ℕ)
    (cables : let h := HostScatter.Layout.fromFrame base initial
      ∀ i < h.count, ∀ side, h.Owned initial i side → a < h.dest initial i side ∨ h.dest initial i side+h.width initial i ≤ a)
    (ranges : a < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ a)
    (rows : a < H.bundles.output ∨ H.bundles.output+6*BundleDirectory.«prefix» H.groups H.bundles.cells ≤ a)
    (ctrl : ¬H.control.outputs a) : H.image base initial a=initial a := by
  have count : a≠H.control.frame+90 := fun eq => ctrl (.inr (.inr eq))
  rw [Inputs.image,CellControlRows.Layout.published,Function.update_of_ne count,CellControlRows.image_outside H.control _ le_rfl ctrl,
    Inputs.bundleImage,H.bundles.image_outside H.groups _ H.bundles.cells a ranges rows]
  exact HostScatter.Layout.prefix_outside _ _ _ _ cables

/-- The four actual output arrays of the bundle and control producers begin
at or above the end of the immutable cube deck. -/
structure AfterDeck (deckEnd : ℕ) : Prop where
  ranges : deckEnd ≤ H.bundles.ranges
  bundles : deckEnd ≤ H.bundles.output
  four : deckEnd ≤ H.control.four
  six : deckEnd ≤ H.control.six

/-- The length-only report and task allocation places these four arrays after
the installed cube deck, for all possible reached local lengths. -/
theorem afterDeck_of_allocation {deckEnd : ℕ} (a : DiagonalTallyAllocation.BeforeTasks)
    (allocated : deckEnd ≤ a.start) (range : H.bundles.ranges=a.ranges) (bundle : H.bundles.output=a.bundleTable)
    (four : H.control.four=a.four) (six : H.control.six=a.six) : AfterDeck H deckEnd := by
  constructor
  all_goals
    simp only [range,bundle,four,six,DiagonalTallyAllocation.BeforeTasks.bundleTable,
    DiagonalTallyAllocation.BeforeTasks.ranges,DiagonalTallyAllocation.BeforeTasks.six,
    DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
    DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
    DiagonalTallyAllocation.BeforeTasks.tailWidths]
    omega

variable {F : Type*} [Fintype F] {n b h K d : ℕ}
variable (P : CubePacket.Inputs n b h K d F) (a : CubeArena.Layout) (deckEnd : ℕ)

omit [Fintype F] in
/-- Every genuine returning path of the four-stage suffix preserves the cube's
actual addressed words. The host writes only inside its assigned receiving cells.
The two row producers write above the deck and publish only frame word 90. -/
theorem cube_words (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : ∀ x, CubePacket.ReadAt P pub x → mt x=mem x := by
  have image : readings mt = H.image (pub 0).val (readings mem) := ((run H ready).sound returned).2
  have first : a.header.packetBase ≤ a.cellBank := by
    have p : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
    have row := a.separated
    have last : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
    omega
  have cellsEnd : a.cellBank ≤ a.stop := Nat.le_add_right ..
  intro x hx
  have marked := location x hx
  have whereAt : (x<a.cellBank ∨ a.stop ≤ x) ∧ x<deckEnd ∧ x ≠ (pub 0).val+90 := by
    rcases marked with ⟨j,hj,rfl⟩ | ⟨lo,hi⟩ | ⟨lo,hi⟩
    · simp [CubePacket.frameWords] at hj; omega
    · omega
    · omega
  apply Fin.ext
  change readings mt x = readings mem x
  rw [image]
  apply image_outside H (pub 0).val (readings mem) x
  · dsimp only
    intro i hi side own
    obtain ⟨start,endAt⟩ := hostDest i hi side own
    rcases whereAt.1 with lt|le
    · exact .inl (lt.trans_le start)
    · exact .inr (endAt.trans le)
  · exact .inl (whereAt.2.1.trans_le allocated.ranges)
  · exact .inl (whereAt.2.1.trans_le allocated.bundles)
  · have four := allocated.four
    have six := allocated.six
    have eq := ready.controlBase
    simp only [CellControlRows.Layout.outputs,eq]
    omega

/-- The lookup precondition produced by the genuine owned-group return still
holds after padding, cable scatter, stable bundle compaction and cell controls. -/
theorem preserve (original : CubePacket.Prepared P pub mem) (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : CubePacket.Prepared P pub mt :=
  original.transfer P (cube_words H P a deckEnd ready returned low past location hostDest allocated)

end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterPhysicalReadback
section
/-! # Genuine crossing words after the four native control producers

The endpoint owner's scatter starts from its recovered physical banks.
The subsequent compact directory and control-row writes preserve this
absolute destination inside the cell's supplied block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical NativeIntervals HostAddress Crossing Tally VPVNP.MotifBase
open RoutingISA VPVNP.BurstRAM FiniteEvaluator.OpenSuffix

variable {D m n d blocks b h K s : ℕ} {P : Type*} {bits : P → ℕ} {Cell Team : Type}
variable {N : Network D P bits} {cell : N.Site → Cell} {il : NativeIntervals.Layout}
variable {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin il.count}
variable {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1)=il.alphabet}
variable {i : Fin (n+1)} {team : Fin d → Team} {number : Team ↪ ℕ}
variable {w : ℕ} {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8}
variable {before dir : Team → ℕ → ℕ} {initial : Team → Memory w}
variable {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ blocks*(h*b))

/-- Host layout decoded from each original team's public frame and returned ownership memory. -/
abbrev hostLayout (pub : Team → Arg → Word w) (mem : Team → Memory w) (t : Team) :=
  Layout.fromFrame (pub t 0).val (readings (mem t))

/-- The sparse row is visited at the exact owner of the chosen endpoint. Its
word after the host copy is the routed assignment's physical endpoint bit. -/
theorem crossing_after_host (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) (side : Bool)
    (data : ∀ t, ResidentRows (hostLayout pub initial t) il (before t) (dir t) (readings (initial t)) n d blocks b h K s)
    (rows : ∀ t, PhysicalRows N cell il (before t) ord row cells label (productCode n d il.alphabet hz))
    (img : ∀ t, il.Image (before t) il.count (dir t))
    (teamID : ∀ t, (hostLayout pub initial t).team = number t)
    (cellOwner : ∀ t c, readings (initial t) ((hostLayout pub initial t).cells+2*cells c) = number (team (label c i)))
    (separate : ∀ t, (hostLayout pub initial t).SeparateDestinations (readings (initial t)))
    (banks : EndBanks i team (fun t => (hostLayout pub initial t).packets) (fun t => (hostLayout pub initial t).singles)
      (fun t => readings (initial t)) single ends K s) :
    let q := packedSlotEmbedding N cell ord label blocks (h*b) cap ⟨e,j⟩
    let t := endOwner i team side q.1
    let l := hostLayout pub initial t
    let mem := readings (initial t)
    l.prefix mem l.count (l.dest mem (row (ord e)).val side+j.val)=(readEnd single ends side q).toNat := by
  intro q t l mem
  let k := row (ord e)
  have col := (data t).crossing (rows t) e j
  change l.cell mem k.val false = cells (crossSrc N cell e) ∧ l.cell mem k.val true = cells (crossDst N cell e) ∧
    l.width mem k.val = N.width e.val at col
  have labelEq := (packedSlot_address N cell ord label blocks (h*b) cap e j).1
  have own : l.Owned mem k.val side := by
    refine ⟨fun eq => (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) (col.2.2.symm.trans eq),?_,?_⟩
    · intro eq
      exact e.property (cells.injective (col.1.symm.trans (eq.trans col.2.1)))
    · change mem (l.cells+2*l.cell mem k.val side) = l.team
      rw [teamID t]
      cases side with
      | false =>
        rw [col.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team false p) labelEq).symm)
      | true =>
        rw [col.2.1]
        exact (cellOwner t _).trans (congrArg number (congrArg (fun p => endOwner i team true p) labelEq).symm)
  have inRange : k.val < l.count := (data t).count.symm ▸ k.isLt
  have within : j.val < l.width mem k.val := by rw [col.2.2]; exact j.isLt
  rw [l.prefix_owned_bit (separate t) inRange le_rfl own within]
  rw [(data t).source_eq (rows t) (img t) cap e j side]
  exact banks.read q.1.1 q.1.2 q.2 side

/-- The actual successful control run preserves each word copied into the supplied
block wherever the two directory outputs and both per-owned-cell tables are disjoint. -/
theorem read_host_after_controls {p : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r z : Bank w}
    {mem mz : Memory w} {es : List (TeamRAM.Event w)} (H : Inputs)
    (ready : Ready H (p 0).val (readings mem) w) (run : Runs p mac code r mem es z mz)
    (addr : ℕ) (ranges : addr < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ addr)
    (bundle : addr < H.bundles.output ∨ H.bundles.output+6*Packing.BundleDirectory.«prefix» H.groups H.bundles.cells ≤ addr)
    (ctrl : ¬ H.control.outputs addr) : readings mz addr = hostImage (p 0).val (readings mem) addr := by
  have im := ((FiniteEvaluator.OpenSuffix.run H ready).sound run).2
  change readings mz = H.image (p 0).val (readings mem) at im
  rw [im,Inputs.image,CellControlRows.Layout.published,Function.update_of_ne (fun eq => ctrl (.inr (.inr eq))),
    CellControlRows.image_outside H.control _ le_rfl ctrl,Inputs.bundleImage,H.bundles.image_outside _ _ _ _ ranges bundle]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleBoot
section
/-! # Installed finite-field cube deck followed by the genuine owned-group scan

The code first installs the entire fixed finite table beyond the true inputs
and output reservations. It then runs the native team traversal on exactly
that memory. Both directions preserve the actual lookup deck and the published
column, without a preloaded table or an assumed inter-stage transfer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

/-- First word following every routed input, immutable source and vertex
reservation, even if an owner, powers or view array follows the vertex column. -/
def deckStart (l : TeamRowPrepare.Layout) (power n stop : ℕ) :=
  max stop (max (l.ownerBase+l.d) (max (power+n+1) (l.viewBase+l.stride*(l.d*l.d))))

private theorem stop_before : stop ≤ deckStart l power n stop := le_max_left ..

include P in
private theorem source_before (a : ℕ) (ha : a ∈ source l power n) : a < deckStart l power n stop := by
  have before : A.packetBase ≤ stop := (Nat.le_add_right ..).trans (P.allocation.orderPackets.trans
    ((Nat.le_add_right ..).trans (P.allocation.orderSingles.trans ((Nat.le_add_right ..).trans P.capacity))))
  have hi := stop_before (l:=l) (power:=power) (n:=n) (stop:=stop)
  unfold deckStart
  rcases ha with (decl|owners)|(((frame|header)|powers)|views)
  · exact (decl.2.trans_le P.allocation.declaration).trans_le (before.trans hi)
  · exact owners.2.trans_le ((le_max_left ..).trans (le_max_right ..))
  · exact (frame.2.trans_le P.allocation.frame).trans_le (before.trans hi)
  · exact (header.2.trans_le P.allocation.header).trans_le (before.trans hi)
  · exact powers.2.trans_le ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · exact views.2.trans_le ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))

include P in
private theorem setup_transfer (keep : ∀ a ∈ source l power n, mem a=original a) :
    PhysicalSetup A owner power base stop actual claimed rows pub mem := by
  obtain ⟨frame,dir,owners⟩ := P.inventory keep
  have views (a : ℕ) (ha : a ∈ Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))) : mem a=original a :=
    keep a (Or.inr (Or.inr ha))
  have own (g : Fin l.d) : readings mem (l.ownerBase+g.val)=owner g := by
    simpa only [wordOwner,dite_eq_left g.isLt] using owners g.val g.isLt
  exact { P with
    seed := P.seed.transfer keep
    fields := frame
    directory := dir
    owners := own
    image := P.image.transfer keep
    selectorWords := fun p h here => (P.selectorWords p h here).congr views
    crossingWords := fun p h here => (P.crossingWords p h here).congr views }

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame)
variable (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

/-- The actual two consecutive source fragments in the finite-field branch. -/
noncomputable def installGroups : Code := .seq (CubeDeck.install table) (ownedGroups n b h K s)

include P in
/-- Every physical lookup operand of the native installer is provided by the
pointer words. Its return transfers the entire routed input setup. -/
theorem install_groups_run (r : Bank w) (mac : TeamOpcode.Macros w 8)
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original)) :
    TraceRun pub mac (installGroups table) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      ((CubeDeck.install table).slots+(4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11)))
      (fun _ mt => CubeDeck.At table f fresh (readings mt) ∧
        (∃ start, Readback (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a)) := by
  have start := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  let ready (m : Memory w) := CubeDeck.At table f fresh (readings m) ∧ ∀ a ∈ source l power n, m a=original a
  have boot : TraceRun pub mac (CubeDeck.install table) r original [] (CubeDeck.install table).slots (fun _ m => ready m) := by
    obtain ⟨xs,t,mt,run,cost,atDeck,unchanged,clean⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
    exact ⟨xs,t,mt,run,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,
      cost,atDeck,fun a ha => unchanged a ((source_before P a ha).trans_le place)⟩
  change TraceRun pub mac (.seq _ _) _ _ ([]++_) _ _
  apply boot.seq
  intro t mt loaded
  have actual := setup_transfer P loaded.2
  exact (native_run actual mac t).mono le_rfl fun _ after ret =>
    ⟨ret.deck table f f fresh start loaded.1,mt,ret,loaded.2⟩

include P in
/-- The same fixed table and selected vertex list are present on every native
return of the linked two-stage program, with its genuinely recovered group
history and the real intermediate input memory. -/
theorem install_groups_sound {r t : Bank w} {es mt}
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    CubeDeck.At table f fresh (readings mt) ∧ ∃ xs u start ys,
      es=xs++ys ∧ Runs pub mac (CubeDeck.install table) r original xs u start ∧
        Nonempty (OwnedReturnTrace pub mac l n b h K s u start ys t mt) ∧
        PublicColumn (l := l) A owner power base stop start mt ∧ ∀ a ∈ source l power n, start a=original a := by
  have startRoom := (stop_before (l := l) (power := power) (n := n) (stop := stop)).trans place
  have before : (pub 0).val+112 ≤ fresh := by
    have frame : (pub 0).val=l.frame := P.seed.frame
    have fa := P.allocation.frame
    have pack := P.allocation.orderPackets
    have single := P.allocation.orderSingles
    have vc := P.capacity
    omega
  obtain ⟨xs,u,start,ys,rfl,installed,groups⟩ := RoutingISA.CellDispatch.seq_split run
  obtain ⟨xs',u',m',boot,_,atDeck,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original before address wide fields
  have det (c : Code) (yes : c.unsigned=true) : c.deterministic=true := by induction c <;> simp_all [Code.unsigned,Code.deterministic]
  obtain ⟨rfl,rfl,rfl⟩ := installed.unique_of_deterministic (det _ (CubeConstants.install_unsigned _).1) boot
  have same (a : ℕ) (ha : a ∈ source l power n) : start a=original a := keep a ((source_before P a ha).trans_le place)
  obtain ⟨H,_,observed⟩ := native_return (setup_transfer P same) groups
  refine ⟨CubeDeck.At.preserve table f fresh atDeck f (fun a lo _ => congrArg Fin.val (observed.above a (startRoom.trans lo))),xs,u,start,ys,rfl,installed,⟨H⟩,observed,same⟩

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridModel
section
/-! # Concrete finite-field bottom cells model the grouped physical grid

The initial immutable scalar directory represents the contraction of the
actual fine tables, including every original hidden wire and every field
element. Copies use independent hidden wire choices. Channel padding and
the selected external group lanes are taken from the public wide network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fs" => scalarFactors N cell v siteID edgeID portID
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The actual immutable bottom site with one scalar gadget factor per fine
site, followed by its fine ties and both physical padding checks. -/
noncomputable def finiteBorn (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    Site :=
  BottomRepeat.bornWith G channelID groupID v copies capFine (slab₀ capFine fit).stride (fs T ++ W capFine)

local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v

omit [Fintype P] in
private theorem slice_words (copies : ℕ) (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) (i : Fin copies) :
    slice₀ copies (inputWords (BottomRepeat.wide G copies) channelID groupID v z x) i =
      inputWords G channelID groupID v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k))) := by
  funext k
  obtain ⟨u,rfl⟩ := (sourceOrder G channelID groupID v).surjective k
  rcases u with ⟨e,k⟩ | ⟨p,k⟩ <;>
    simp only [scalarSlice,Equiv.symm_apply_apply,BottomRepeat.repeatInput,inputWords_wire,inputWords_port]

/-- The true repeated packed grid table, with the copies sharing each
physical incidence word and the original fine bits occupying their named group slots. -/
noncomputable abbrev repeatedTable (T : N.Tables F) (copies : ℕ) : (BottomRepeat.wide G copies).Tables F :=
  ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
    (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T)))

local notation "table₀" => repeatedTable N cell position pack width owner lane aligned

/-- A field dictionary can contain other gadget values as long as its
allocated fine scalar codes denote the original elements. -/
theorem finiteBorn_models_of_dictionary (T : N.Tables F) (copies capFine : ℕ)
    (fit : GridBoxes.stride N cell v ≤ capFine) (values : ℕ → F)
    (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight values) (table₀ T copies) := by
  intro z x
  let input := inputWords (BottomRepeat.wide G copies) channelID groupID v z x
  let t (i : Fin copies) := (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
    v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))
  let s := slab₀ capFine fit
  let u := fine₀ copies input
  let b (g : Fin copies → Fin (guessedSize N cell v) → Bool) := bits
    (scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g) input
  have hw : fieldWeight values = fun os => (os.map (fieldEntry values)).prod := funext (fieldWeight_eq_prod values)
  have hs := scalarBox_value N cell position pack width owner lane aligned edgeID portID channelID groupID v
    copies capFine fit (fs T) (fieldEntry values) (by simp [fieldEntry]) input
  have factor_eq (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies) :
      BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride i.val =
        factor N cell v edgeID portID T (g i) (u i) :=
    scalarFactors_product N cell v siteID edgeID portID T (b g) (i.val*s.stride) i.val (g i) (u i)
      (scalarWork_fine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies capFine fit input g i)
      values lookup
  have hc (i : Fin copies) : (if pad (slice₀ copies input i) then
      ∑ g, factor N cell v edgeID portID T g (u i) else 0) = t i := by
    change (if pad (slice₀ copies input i) then ∑ g, factor N cell v edgeID portID T g
      (fun k => slice₀ copies input i (fineIndex k)) else 0) = t i
    simp only [input,slice_words,t]
    exact oneCopy_entry N cell position pack width owner lane aligned edgeID portID channelID groupID v T _ _
  change (birth T copies capFine fit).value (fieldWeight values) input = _
  rw [hw]
  refine hs.trans (Eq.trans ?_ (repeated_entry N cell position pack width owner lane aligned v copies T z x))
  change (if ∀ i, pad (slice₀ copies input i) then
    ∑ g, ∏ c : Fin copies, BottomRepeat.boxProduct (fieldEntry values) (fs T) (b g) s.stride c.val else 0) = ∏ i, t i
  simp only [factor_eq]
  by_cases hp : ∀ i, pad (slice₀ copies input i)
  · rw [ite_eq_left hp,← Fintype.prod_sum (fun (i : Fin copies) g => factor N cell v edgeID portID T g (u i))]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hp i)).symm.trans (hc i)
  · rw [ite_eq_right hp]
    obtain ⟨i,hi⟩ := not_forall.mp hp
    exact (Finset.prod_eq_zero (Finset.mem_univ i) ((hc i).symm.trans (ite_eq_right hi))).symm

/-- Every concrete finite-field bottom site realizes its actual grid table
under the canonical finite scalar dictionary. -/
theorem finiteBorn_models (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (birth T copies capFine fit).Models (BottomRepeat.wide G copies) channelID groupID v rfl
      (fieldWeight (scalarValue F)) (table₀ T copies) :=
  finiteBorn_models_of_dictionary N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v T copies capFine fit (scalarValue F) scalarValue_code

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridLocality
section
/-! # Physical locality and size of the original finite-field boxes

Each fine site is stored once in its immutable box. Its relative lanes fit
the allocated fine slab, its rows lie in the finite scalar alphabet, and its
copied observations depend only on its own site's bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped BigOperators Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner

omit [Fintype C] [Field F] in
/-- Every retained fine site contributes exactly one stored scalar factor,
independently of the number of copies in the public bundle. -/
theorem scalarFactors_length (T : N.Tables F) :
    (scalarFactors N cell v siteID edgeID portID T).length = Fintype.card {z : N.Site // cell z = v} := by
  simp [scalarFactors]

omit [Fintype C] [Field F] in
/-- A fine site of degree at most three stores at most three physical lane
addresses and eight genuine scalar codes, each inside the field alphabet. -/
theorem scalarFactor_size (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (h : Fintype.card (FieldDirectory.Lane N z.val) ≤ 3) :
    (scalarAddresses N cell v edgeID portID z).length ≤ 3 ∧
      (FieldDirectory.rowIds N T z.val).length ≤ 8 ∧
      ∀ j ∈ FieldDirectory.rowIds N T z.val, j < Fintype.card F := by
  refine ⟨by simpa [scalarAddresses] using h,(FieldDirectory.literal_size N T z.val h).2,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hj
  exact (Fintype.equivFin F (FieldDirectory.row N T z.val k.val)).isLt

omit [Fintype C] [Field F] in
/-- Each scalar gadget reads only an allocated lane of its own fine site. -/
theorem scalarFactors_within (T : N.Tables F) (stride : ℕ) (h : GridBoxes.stride N cell v ≤ stride) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, BottomRepeat.FactorWithin stride f := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  intro k hk
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  exact (GridBoxes.lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).isLt.trans_le h

omit [Field F] in
/-- The initial concrete finite-field site is local for every copy count and
every fine capacity fitting the original hidden and supplied wires. -/
theorem finiteBorn_local (T : N.Tables F) (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      T copies capFine fit).Local := by
  apply BottomRepeat.bornWith_local
  · exact le_rfl
  · rw [List.forall_mem_append]
    exact ⟨scalarFactors_within N cell siteID edgeID portID v T _ (fit.trans (Nat.le_add_right _ _)),
      wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine fit⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWeightedValue
section
/-! # Ordinary guard value of the weighted original site

Before a final cell checks externally named uses, each private report is
already forced by its selected fine wire. Reindexing the private work sum
therefore counts each passing fine assignment once. All observations in
this immutable box have the positive sign and carry no gadget position.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
open private bits_right from OAI.Fused.B0349x0

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "box₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "idx" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

private def HeadChecks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool) (x : Fin s.incoming → Bool) : Prop :=
  (∀ j : Fin s.supplied, read (s.guessed+j.val) = u j) ∧
  (∀ j < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+j) = false) ∧
  ∀ j : Fin s.incoming, read (s.capFine+j.val) = x j

private theorem heads (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool)
    (boxes : List (List Factor)) :
    let s := s₀ capFine capReport hf hc
    let bank := bits work input
    ((∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    (∀ i : Fin copies, HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (slice₀ copies input i)) ∧
      ∀ i, pad (slice₀ copies input i) := by
  intro s bank
  have sc : s.capFine = capFine := rfl
  let x := slice₀ copies input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  have hx : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
      copies s.stride bank = x := by funext i k; apply bits_right
  rw [public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v, hx]
  let bound (i : Fin copies) := ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = x i j
  have row (i : Fin copies) (t : bound i) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
      HeadChecks s (fun j => bank (i.val*s.stride+j)) (fine₀ copies input i) (x i) ∧ pad (x i) := by
    simp only [wiring,List.forall_mem_append]
    rw [← List.all_eq_true, fineTies_pass,← List.all_eq_true, fineZeros_pass,← List.all_eq_true]
    have p := GridPadding.factors_pass pack v qAddr
      (fun q k => x i (sourceOrder G channelID groupID v (.inl ⟨q,k⟩))) bank (i.val*s.stride) i.val
      (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using t (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)))
    rw [p]
    constructor
    · rintro ⟨⟨ft,fz⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz,fun j => ?_⟩,pd⟩
      · simpa only [scalarFine,Nat.add_assoc] using t (idx j)
      · simpa only [sc,Nat.add_assoc] using t j
    · rintro ⟨⟨ft,fz,_⟩,pd⟩
      refine ⟨⟨fun j => (ft j).trans ?_,fz⟩,pd⟩
      simpa only [scalarFine,Nat.add_assoc] using (t (idx j)).symm
  constructor
  · rintro ⟨hp,hw⟩
    exact ⟨fun i => ((row i (hp i)).mp (hw i)).1,fun i => ((row i (hp i)).mp (hw i)).2⟩
  · rintro ⟨hs,hp⟩
    have hb (i : Fin copies) : bound i := by
      intro j
      simpa only [sc,Nat.add_assoc] using (hs i).2.2 j
    exact ⟨hb,fun i => (row i (hb i)).mpr ⟨hs i,hp i⟩⟩

/-- Ordinary gate checks in a single copy on its original fine wire bank.
The weighted unary locations have already determined their private report. -/
noncomputable def finePass (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool) : Prop :=
  ∀ w, (rules w).base (fun l => copyBits N cell v g u (GridBoxes.lane N cell v edgeID portID w l)) = true


/-- Each weighted vertex's actual selected bit, read on the same fine hidden
wire assignment used by every ordinary Boolean guard. -/
noncomputable def selectedUses (g : Fin (guessedSize N cell v) → Bool) (u : Fin (suppliedSize N cell v) → Bool)
    (j : Fin (count fs)) : Bool :=
  copyBits N cell v g u (selectedWire N cell v siteID edgeID portID rules j)

local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules

/-- The unsupplemented native birth site already forces every real report bit
and every padding bit. Its only independent choices are the original fine
wire guesses passing the ordinary Boolean guards. -/
theorem weighted_acceptance (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (work : Fin (copies*(s₀ capFine capReport hf hc).stride) → Bool) :
    let s := s₀ capFine capReport hf hc
    let u := fine₀ copies input
    let x := slice₀ copies input
    let uses := fun (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) => select₀ (g i) (u i)
    ((birth copies capFine capReport).observe (bits work input)).isSome = true ↔
      s.DynamicChecks copies u x uses work ∧ (∀ i, pad (x i)) ∧
        ∀ i, pass₀ (s.decodeWork copies work i) (u i) := by
  intro s u x uses
  let bank := bits work input
  let g := s.decodeWork copies work
  let box := box₀ capFine capReport
  let row (f : Factor) (i : Fin copies) := (f.observe bank (i.val*s.stride) i.val).isSome = true
  let ties := ∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid [box] bank
  let wire := ∀ (i : Fin copies) f, f ∈ W capFine → row f i
  let staged (i : Fin copies) := ∀ f ∈ stage s.orig fs, row f i
  let zero (i : Fin copies) := ∀ f ∈ reportZeros s.orig s.used capReport, row f i
  have actual : ((birth copies capFine capReport).observe bank).isSome = true ↔
      (ties ∧ wire) ∧ ∀ i, staged i ∧ zero i := by
    have h := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
    apply h.trans
    have hmem (i : Fin copies) : (∀ f ∈ box, row f i) ↔
        (staged i ∧ ∀ f ∈ W capFine, row f i) ∧ zero i := by
      simp only [box,stored,List.forall_mem_append]
      rfl
    constructor
    · rintro ⟨ht,hb⟩
      have h₁ (i : Fin copies) := (hmem i).mp (hb i i.isLt)
      exact ⟨⟨ht,fun i => (h₁ i).1.2⟩,fun i => ⟨(h₁ i).1.1,(h₁ i).2⟩⟩
    · rintro ⟨⟨ht,hw⟩,hrest⟩
      exact ⟨ht,fun i hi => (hmem ⟨i,hi⟩).mpr ⟨⟨(hrest ⟨i,hi⟩).1,hw ⟨i,hi⟩⟩,(hrest ⟨i,hi⟩).2⟩⟩
  have hh := heads N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
    copies capFine capReport hf hc input work [box]
  have selected (i : Fin copies) (head : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i)) :
      staged i ↔ pass₀ (g i) (u i) ∧
        ∀ j : Fin s.used, bank (i.val*s.stride+(s.orig+j.val)) = uses g i j := by
    have fineRead (k : Fin (GridBoxes.stride N cell v)) :
        bank (i.val*s.stride+k.val) = copyBits N cell v (g i) (u i) k :=
      s.readFine copies work input i (u i) head.1 k
    have h := stage_pass bank (i.val*s.stride) i.val s.orig fs
    refine h.trans (and_congr ?_ ?_)
    · refine (ordinary_grid N cell v siteID edgeID portID rules bank (i.val*s.stride) i.val).trans ?_
      simp only [finePass,fineRead]
    · apply forall_congr'
      intro j
      have w := fineRead (selectedWire N cell v siteID edgeID portID rules j)
      change (bank (i.val*s.stride+s.orig+j.val) = bank (i.val*s.stride+(selectedWire N cell v siteID edgeID portID rules j).val)) ↔ _
      rw [Nat.add_assoc,w]
      rfl
  have ziff (i : Fin copies) : zero i ↔ ∀ j < s.capReport-s.used,
      bank (i.val*s.stride+(s.orig+s.used+j)) = false := by
    change (∀ f ∈ reportZeros s.orig s.used s.capReport, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔ _
    rw [← List.all_eq_true,reportZeros_pass]
  have chk := s.workChecks_bits copies u x work input (uses g)
  constructor
  · intro ha
    obtain ⟨wiring,hrows⟩ := actual.mp ha
    obtain ⟨head,hpad⟩ := hh.mp wiring
    have sel (i : Fin copies) := (selected i (head i)).mp (hrows i).1
    refine ⟨chk.mpr ?_,hpad,fun i => (sel i).1⟩
    intro i
    exact ⟨(head i).1,(head i).2.1,(head i).2.2,(sel i).2,(ziff i).mp (hrows i).2⟩
  · rintro ⟨good,hpad,passing⟩
    have ok := chk.mp good
    have head (i : Fin copies) : HeadChecks s (fun j => bank (i.val*s.stride+j)) (u i) (x i) :=
      ⟨(ok i).1,(ok i).2.1,(ok i).2.2.1⟩
    exact actual.mpr ⟨hh.mpr ⟨head,hpad⟩,fun i =>
      ⟨(selected i (head i)).mpr ⟨passing i,(ok i).2.2.2.1⟩,(ziff i).mpr (ok i).2.2.2.2⟩⟩


private theorem mapM_constant {α β : Type*} (xs : List α) (f : α → Option β) (b : β)
    (h : ∀ x ∈ xs, f x = some b) : xs.mapM f = some (List.replicate xs.length b) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.mapM_cons,ha,ih ht,Option.pure_def,Option.bind_eq_bind,Option.bind_some,
      List.length_cons,List.replicate_succ]

/-- All observations of a passing original box are the same positive untagged
read, one for each of its real private factor occurrences. -/
theorem weighted_observations (copies capFine capReport : ℕ) (bank : ℕ → Bool)
    (passing : ((birth copies capFine capReport).observe bank).isSome = true) :
    (birth copies capFine capReport).observe bank =
      some (List.replicate (copies*(box₀ capFine capReport).length) (false,none)) := by
  let sz := bottomStride (capFine+incoming G v) capReport
  let box := box₀ capFine capReport
  let state := BottomRepeat.bornWith G channelID groupID v copies capFine sz box
  change state.observe bank = _
  obtain ⟨ht,hf⟩ := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine sz box bank).mp passing
  rw [Site.observe,ite_eq_left ((BottomRepeat.bornWith_rows_valid G channelID groupID v copies capFine sz box bank).mpr ht),
    Directory.observations,BottomRepeat.bornWith_occurrences]
  rw [mapM_constant _ _ (false,none)]
  · simp [List.length_flatMap,box]
  · intro o ho
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hmem,rfl⟩ := List.mem_map.mp hm
    have ok := hf i (List.mem_range.mp hi) f hmem
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules capFine capReport f hmem
    change (Factor.truth ws rs).observe bank (i*sz) i = some (false,none)
    unfold Factor.observe at ok ⊢
    split <;> simp_all

/-- The field-valued local table of the unlinked weighted source site sums each
passing tuple of original fine wires once. The report bits are included in the
physical sum and eliminated by their checked bijection. -/
theorem weighted_value {K : Type*} [Field K] (values : ℕ → K) (copies capFine capReport : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    (birth copies capFine capReport).value (fieldWeight values) input =
      if ∀ i, pad (slice₀ copies input i) then ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ i : Fin copies, if pass₀ (g i) (fine₀ copies input i) then (1:K) else 0 else 0 := by
  let s := s₀ capFine capReport hf hc
  let u := fine₀ copies input
  let x := slice₀ copies input
  let uses (g : Fin copies → Fin s.guessed → Bool) (i : Fin copies) := select₀ (g i) (u i)
  let valid := s.DynamicChecks copies u x uses
  let pass (g : Fin copies → Fin s.guessed → Bool) := ∀ i, pass₀ (g i) (u i)
  let state := birth copies capFine capReport
  have point (work : Fin (copies*s.stride) → Bool) :
      (state.observe (bits work input)).elim 0 (fieldWeight values) =
        if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then 1 else 0 := by
    have h := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    by_cases p : (state.observe (bits work input)).isSome = true
    · rw [ite_eq_left (h.mp p),weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) p]
      simp [fieldWeight_eq_prod,fieldEntry]
    · rw [ite_eq_right (fun q => p (h.mpr q))]
      cases e : state.observe (bits work input) with
      | none => rfl
      | some => simp [e] at p
  change (∑ work : Fin (copies*s.stride) → Bool, (state.observe (bits work input)).elim 0 (fieldWeight values)) = _
  simp_rw [point]
  by_cases hp : ∀ i, pad (x i)
  · rw [ite_eq_left hp]
    let read (work : Fin (copies*s.stride) → Bool) : K := if pass (s.decodeWork copies work) then 1 else 0
    have sep (work : Fin (copies*s.stride) → Bool) :
        (if valid work ∧ (∀ i, pad (x i)) ∧ pass (s.decodeWork copies work) then (1:K) else 0) =
        if valid work then read work else 0 := by by_cases hh : valid work <;> simp [hh,hp,read]
    simp_rw [sep]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := valid) _ (fun _ => by simp) read]
    rw [← (s.dynamicGuessEquiv copies u x uses).sum_comp (fun w => read w.val)]
    apply Finset.sum_congr rfl
    intro g _
    change (if pass (s.decodeWork copies ((s.checkedGuessEquiv copies u x (uses g) g).val)) then (1:K) else 0) = _
    refine (congrArg (fun y => if pass y then (1:K) else 0) (s.decode_checked copies u x (uses g) g)).trans ?_
    rw [Fintype.prod_boole]
    by_cases hg : pass g <;> simp only [pass,u] at hg ⊢ <;> simp [hg]
  · rw [ite_eq_right hp]
    simp [hp]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
