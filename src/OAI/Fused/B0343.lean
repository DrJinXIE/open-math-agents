-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0324
import OAI.Fused.B0325
import OAI.Fused.B0313
import OAI.Fused.B0294x7
import OAI.Fused.B0220x0

-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeEvalPacket
section
/-! # The evaluation tag on the genuine joint-packet processor header

After the fixed boot, literal gathering and extended-frame decode, the common tag is
read from the true shared exterior input. A disagreeing broadcast has no native paths.
A common positive tag invokes the evaluation branch with its true remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical
open private linked_iff withoutAccept from OAI.Fused.B0313
open private copied_pinFrame from OAI.Fused.B0281x1

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The physical broadcast setup sees the same real exterior words as the initialized
processor header, and every reference word in its prefix is a genuine bit. -/
theorem Wiring.broadcast_input (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    {base : ℕ} (fit : (G.transferFrame u header dst).Fits w base) :
    let f := G.transferFrame u header dst
    let F := G.processorFields u pin ext ibase hbase starbase
    f.ReferenceBits (readings m) ∧ ∀ v < f.teams, v ≠ f.team → ∀ j < f.capacity,
      readings m (f.addr v j) = readings (processorMemory F w) (f.addr v j) := by
  intro f F
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have hp := f.partner_spec fit.three
  let partner : Fin (R+1) := ⟨f.partner,hp.2⟩
  have ne : u ≠ partner := fun he => hp.1 (congrArg Fin.val he.symm)
  refine ⟨?_,?_⟩
  · intro j hj
    have h := hj.trans_le fit.cap
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using h⟩
    exact (G.read_exterior_val hw u partner ne pin ext ibase hbase starbase m physical pos).trans_lt (Bool.toNat_lt _)
  · intro v hv hd j hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have hne : u ≠ v' := fun he => hd (congrArg Fin.val he.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    exact (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase m physical pos).trans
      (G.read_exterior_val hw u v' hne pin ext ibase hbase starbase (processorMemory F w) (F.containsInput_initial w) pos).symm

namespace ProcessorSlots

variable {pc reg k routines m g R r w a d : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

set_option maxRecDepth 4000 in
/-- The fully initialized evaluator either rejects a disagreeing physical broadcast or
continues from the actual post-copy state. On tag one, the value is the evaluation
body's finite signed path sum at the exact residual clock. The unchanged physical inputs,
preserved scalar fields and copy of the header are available for that continuation. -/
theorem jointPacket_eval_valueCoreWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  obtain ⟨pre,z,mz,start,ct,_,phys,packet,extended,entry,ref,core⟩ := jointPacket_run_coreWith physical P S pack link n e fit u
    pin ext ibase hbase starbase pub mac s f A scalar fits adv ex off count star
  obtain ⟨bits,real⟩ := G.broadcast_input u pin ext ibase hbase starbase header dst mz phys fits
  have partner := f.partner_spec fits.three
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (i : ℕ) (hi : i < f.header) :=
    real v hv hd i (hi.trans_le fits.cap)
  have agrees : f.Agrees (readings mz) ↔ f.Agrees (readings initial) :=
    forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
      forall_congr' fun i => forall_congr' fun hi => by rw [eq v hv hd i hi,eq _ partner.2 partner.1 i hi]
  have test := readBroadcast_test f pub mac z mz packet.broadcast fits bits
  constructor
  · intro bad
    have empty : IsEmpty (NativePath (processorMachine (withStartup eval) pub mac s F) ticks burst clock) := by
      constructor
      intro x
      obtain ⟨⟨b,mb,r⟩,_⟩ := (Code.execute_iff_runs (withoutAccept he)).mp x.property.1
      obtain ⟨_,_,_,_,_,first,tail⟩ := Runs.seq_iff.mp (linked_iff.mp r)
      obtain ⟨_,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
      obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
      exact bad (agrees.mp (test.sound bc).1)
    simp [value,nativeValue]
  · intro good
    obtain ⟨hs,b,mb,bc,cap,stable,copy⟩ := test.complete (agrees.mpr good)
    change readings mb = f.copied (readings mz) f.header at copy
    have dest (j : ℕ) (hj : j < f.header) : readings mb (f.dst+j) = readings initial (f.addr f.partner j) := by
      rw [copy,f.copied_at _ hj,eq _ partner.2 partner.1 j hj]
    have nonzero : (mb f.dst).val ≠ 0 := by
      have h := dest 0 fits.branch
      simpa only [Nat.add_zero,readings] using h.trans_ne one
    have used : pre.length+hs.length+2 ≤ jointBudget A.count w + f.readTicks + 2 := by
      have pLen := start.deterministic_cost (by decide)
      have bLen := bc.deterministic_cost (by decide)
      omega
    have fh : F.header.length ≤ (pub 0).val := by
      rw [F.header_length,scalar.input_extent]
      exact fits.input
    have live : F.ContainsInput mb := by
      intro a ha
      have before : a < f.dst := (ha.trans_le fh).trans_le (by have := fits.frame; omega)
      apply Fin.ext
      change readings mb a = _
      rw [copy,f.copied_before _ _ _ before]
      exact congrArg Fin.val (phys a ha)
    have frame : Frame L (readings pub) (readings mb) := copy ▸ copied_pinFrame f L fits packet.pins
    refine ⟨pre.length+hs.length+2, Function.update b 10 (mb f.dst), mb, used, live, frame, dest,
      ⟨mz,packet,extended,entry,ref,core,copy⟩,?_⟩
    have val := startup_selected_value f eval F s start bc stable he ticks burst clock (used.trans allowance)
    simpa only [selected,ite_eq_right nonzero] using val

/-- The same signed native value with the selected pin and certificate readback. -/
theorem jointPacket_eval_valueWith (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r k reg w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) := by
  intro G L F f p initial value scalar fits adv ex off count star one allowance
  have full := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock scalar fits adv ex off count star one allowance
  refine ⟨full.1,fun good => ?_⟩
  obtain ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,_,copy⟩,result⟩ := full.2 good
  exact ⟨used,b,mb,cap,inp,frame,dest,⟨booted,pf,ef,entry,ref,copy⟩,result⟩

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem jointPacket_eval_value (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (header dst ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (A : AdviceLayout)
    (eval : Code) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (withStartup eval) pub mac s F) ticks burst clock
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffset P lib r w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 →
    jointBudget A.count w + f.readTicks + 2 ≤ ticks →
    (¬ f.Agrees (readings initial) → value = 0) ∧
    (f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks + 2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      value = boundedValue eval pub mac b mb (ticks-used) burst clock) :=
  jointPacket_eval_valueWith (TeamSite.Processor.machine P lib) P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A eval he ticks burst clock

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceHeader
section
/-! # Common first bit on every accepted full tuple of finite team processors

The startup may be the multi-bit loader. Soundness of the actual broadcast
comparison forces agreement at the two ends of each shared physical link.
Every accepting team therefore reads the same zero-or-one selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

/-- The chronological startup, shared-header read and branch selection of one team. -/
def dispatchTable (boot eval : Code) : Code := .seq boot (.seq readBroadcast (select eval))

/-- A returning boot on the genuine header with the unchanged exterior words and
the installed scalar frame used by the following broadcast scan. -/
structure BootSnapshot {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (boot : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) where
  /-- True chronological startup events. -/
  events : List (TeamRAM.Event w)
  /-- Post-startup register bank. -/
  registers : Bank w
  /-- Post-startup shared memory. -/
  mem : Memory w
  /-- Normal execution from the physical processor input. -/
  run : Runs pub mac boot bank (processorMemory (G.processorFields u pin ext ibase hbase starbase) w)
    events registers mem
  /-- Every original processor input word has its true value. -/
  input : (G.processorFields u pin ext ibase hbase starbase).ContainsInput mem
  /-- The scalar frame points at this team's physical broadcast and destination. -/
  frame : (G.transferFrame u header dst).At (readings pub) (readings mem)
  /-- All addresses and the nonempty reference prefix fit the physical word width. -/
  fit : (G.transferFrame u header dst).Fits w (pub 0).val

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {boot eval : Code}

/-- A bounded path of the complete fetched table can exist only if the actual
post-startup memory passes the incident-header comparisons. -/
theorem BootSnapshot.agrees {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst boot pub mac bank)
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true)
    {ticks burst clock : ℕ}
    (p : NativePath (processorMachine (dispatchTable boot eval) pub mac bank
      (G.processorFields u pin ext ibase hbase starbase)) ticks burst clock) :
    (G.transferFrame u header dst).Agrees (readings b.mem) := by
  obtain ⟨⟨z,mz,run⟩,_⟩ := (Code.execute_iff_runs returns).mp p.property.1
  obtain ⟨s,m,_,_,_,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic det b.run
  obtain ⟨_,_,_,_,_,bc,_⟩ := Runs.seq_iff.mp tail
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  exact ((readBroadcast_test _ pub mac _ _ b.frame b.fit bits).sound bc).1

/-- The word tested at the reference position by every team in an accepting native tuple
is one common Boolean value, including on the all-batch finite boot program. -/
theorem acceptedTuple_commonTag
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      boot (pub u) (mac u) (bank u))
    (det : boot.deterministic = true) (returns : (dispatchTable boot eval).withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let M (u) := processorMachine (dispatchTable boot eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize, NativeTuple M bnd →
      ∃ tag : Bool, ∀ u, readings (snap u).mem ((f u).addr (f u).partner 0) = tag.toNat := by
  intro f M bnd paths
  let val (u : Fin (R+1)) := readings (snap u).mem ((f u).addr (f u).partner 0)
  have atEdge (u v : Fin (R+1)) (hne : u ≠ v) :
      readings (snap u).mem ((f u).addr v 0) = val u :=
    (snap u).agrees det returns (paths u) v v.isLt (fun h => hne (Fin.ext h.symm)) 0 (snap u).fit.branch
  have allEqual (u v : Fin (R+1)) : val u = val v := by
    by_cases he : u = v
    · rw [he]
    have cap := (snap u).fit.branch.trans_le (snap u).fit.cap
    let pos : Fin (r*link) := ⟨0, by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using cap⟩
    have wire := G.read_exterior_swap u v he pin ext (ibase u) (hbase u) (starbase u)
      (ibase v) (hbase v) (starbase v) (snap u).mem (snap v).mem (snap u).input (snap v).input pos
    exact (atEdge u v he).symm.trans ((congrArg Fin.val wire).trans (atEdge v u (Ne.symm he)))
  have bits := (G.broadcast_input 0 pin ext (ibase 0) (hbase 0) (starbase 0) (header 0) (dst 0)
    (snap 0).mem (snap 0).input (snap 0).fit).1 0 (snap 0).fit.branch
  change val 0 < 2 at bits
  by_cases hz : val 0 = 0
  · exact ⟨false,fun u => (allEqual u 0).trans hz⟩
  · exact ⟨true,fun u => (allEqual u 0).trans (by change val 0 = 1; omega)⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceWideBoot
section
/-! # The actual all-batch boot supplies the finite team's broadcast snapshot

The joint literal image can carry the field-valued machine prefix. Its serialized
stripe is read from the original physical processor tapes, including at batch size
one. Both boot stages preserve the input region and scalar frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open FiniteBoot GeometryAdvice

/-- The ordinary scalar boot followed by the wide finite-field advice loader. -/
def wideStartup : Code := .seq bootFrame FiniteBoot.installFrame

/-- Charged tick allowance for the deterministic wide startup on a given advice count. -/
def wideStartupBudget (w count : ℕ) : ℕ :=
  126 + (FiniteBoot.setup.slots+count*(copyStripeBit.slots+1)+1 +
    (ExtendedFrame.setup.slots+8*81*(w+1)+8))

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot_fields (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      PacketFrame L f a pre.length w (readings pub) (readings b.mem) ∧
      (∀ i : Fin 81, b.mem ((pub 0).val+31+i.val) = extension i) ∧
      (∀ i : Fin 31, b.mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
      traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  let initial := processorMemory fields w
  let mb := bootMemory pub initial 31
  obtain ⟨bs,b,boot,bc⟩ := bootFrame_run pub mac bank initial (by have := space.frameBound; omega)
  have bootFields : PacketFrame L f a pre.length w (readings pub) (readings mb) :=
    scalar.congr (boot_field pub initial)
  have inputRoom : fields.header.length ≤ (pub 0).val := by
    rw [fields.header_length,scalar.input_extent]
    exact fit.input
  have bootInput : fields.ContainsInput mb := (fields.containsInput_initial w).boot pub 31 inputRoom
  have cap : (serialized (pre ++ List.ofFn extension)).length ≤ L.processors*stripe.width := by
    simp only [serialized_length,List.length_append,List.length_ofFn]
    change (pre.length+81)*w ≤ f.processors*width a.count f.processors
    rw [← count]
    exact capacity a.count f.processors fit.procs
  have same := joint.stripe_install_eq true stripe _ (by simp) (Nat.zero_lt_succ _) cap
  have loaded : (stripe.install fields (serialized (pre++List.ofFn extension))).ContainsInput mb := by rw [same]; exact bootInput
  obtain ⟨fs,z,wide,ct,_⟩ := initialize_run a f pub mac b mb pre extension fields bootFields.broadcast
    bootFields.pins bootFields.advice fit bootFields.extension count room space loaded
  let dest := stripe.image f.stride mb a.count
  let mt := ExtendedFrame.installed dest (pub 0).val extension
  have below (j : ℕ) (hj : j < (pub 0).val+31) : mt j = mb j := by
    apply (ExtendedFrame.installed_outside dest (pub 0).val extension j (.inl hj)).trans
    exact stripe.image_outside mb (.inl (by change j < a.dst; have := space.separate; omega))
  have keep : fields.ContainsInput mt := fun j hj =>
    (below _ (by have := hj.trans_le inputRoom; omega)).trans (bootInput j hj)
  have post : PacketFrame L f a pre.length w (readings pub) (readings mt) :=
    bootFields.congr fun i hi => by
      change (mt ((pub 0).val+i)).val = (mb ((pub 0).val+i)).val
      exact congrArg Fin.val (below _ (by omega))
  let snap : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank :=
    ⟨bs++fs,z,mt,boot.seq wide,keep,post.broadcast,fit⟩
  refine ⟨snap,post,fun i => ExtendedFrame.installed_at ..,fun i => ?_,?_⟩
  · exact (below _ (by have := i.isLt; omega)).trans (by
      simp only [mb,bootMemory,Nat.le_add_right,Nat.add_sub_cancel_left,i.isLt,and_self,dite_true]
      apply congrArg pub; apply Fin.ext
      exact (Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val+1 < 32)).symm)
  · change traceCost (bs++fs) ≤ 126+_
    exact (Transmission.cost_append bs fs).trans_le (Nat.add_le_add bc.le ct)

/-- Every actual jointly installed packet yields the post-startup snapshot for
the common-tag theorem and the pin frame for the unit and evaluation branches. -/
theorem wideBootSnapshot (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase header dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w)
    (a : AdviceLayout) (pre : List (Word w)) (extension : Fin 81 → Word w)
    (D : Packing.Directory.Layout) (start tail : ℕ) (geom : Stripe) (geomBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) :
    let L := G.pinLayout u ibase hbase starbase
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let stripe := bootStripe a f (pre.length+81)
    PacketFrame L f a pre.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val →
    a.count = (pre.length+81)*w → a.offset+width a.count f.processors ≤ f.literal →
    ExtendedFrame.Fits w (pub 0).val a.dst pre.length →
    JointImage D start tail stripe geom (serialized (pre ++ List.ofFn extension)) geomBits strings u.val fields →
    ∃ b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub mac bank,
      Frame L (readings pub) (readings b.mem) ∧ traceCost b.events ≤ wideStartupBudget w a.count := by
  intro L f fields stripe scalar fit count room space joint
  obtain ⟨b,frame,_,_,time⟩ := wideBootSnapshot_fields G u pin ext ibase hbase starbase header dst
    pub mac bank a pre extension D start tail geom geomBits strings scalar fit count room space joint
  exact ⟨b,frame.pins,time⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceDispatch
section
/-! # The unit path with the all-batch finite-field startup

After any deterministic unsigned prefix delivering the actual physical words, the
zero-tag selector enters the unit check. The trace bijection uses the full fetched
program with this prefix, so it also applies to the wide field-valued startup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {w m g : ℕ} {Q Γ : Type} {K : Type*} [Field K]

private theorem deterministic_branch_trace {L : Layout} (fields : ProcessorFields L)
    (pub : Arg → Word w) (bank : Bank w) (actual alt : Code)
    (fallsThrough : actual.withoutAccept = true) (det : alt.deterministic = true)
    (unsigned : alt.unsigned = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    {ct ticks burst clock : ℕ} (budget : ct ≤ ticks) {ok : Prop} {post : NatState → Prop}
    (test : TestRun pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) ct ok post)
    (mirror : ∀ {es t mt}, Runs pub (TeamSiteEvents.macros lib fuel) actual bank (processorMemory fields w) es t mt →
      Runs pub (TeamSiteEvents.macros lib fuel) alt bank (processorMemory fields w) es t mt) :
    let M := processorMachine actual pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift ok) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct actual.program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro M
  have runs (p : NativePath M ticks burst clock) : ∃ t mt, Runs pub (TeamSiteEvents.macros lib fuel)
      actual bank (processorMemory fields w) p.val t mt := ((Code.execute_iff_runs fallsThrough).mp p.property.1).1
  have yes (p : NativePath M ticks burst clock) : ok := by
    obtain ⟨_,_,h⟩ := runs p
    exact (test.sound h).1
  refine ⟨⟨Equiv.ofBijective (fun p => (⟨yes p⟩ : PLift ok)) ⟨?_,?_⟩⟩,?_⟩
  · intro p q _
    obtain ⟨_,_,hp⟩ := runs p
    obtain ⟨_,_,hq⟩ := runs q
    exact Subtype.ext ((mirror hp).unique_of_deterministic det (mirror hq)).1
  · intro h
    obtain ⟨es,t,mt,run,ct',_⟩ := test.complete h.down
    have hAlt := mirror run
    have extra (e) (he : e ∈ es) : e.action.extra = 0 := by
      obtain ⟨probe,hp⟩ := ordinary_of_deterministic hAlt det e he
      rw [hp]; rfl
    refine ⟨⟨es,run.execute,ct'.trans budget,fun e he => (extra e he).le.trans (Nat.zero_le _),?_⟩,Subsingleton.elim ..⟩
    intro e he
    rw [(hAlt.unsigned_events unsigned e he).1]
    exact Nat.zero_le _
  · intro p
    obtain ⟨_,_,run⟩ := runs p
    have hAlt := mirror run
    exact pathProduct_ordinary_positive _ _ _ _ _ _ _ (TeamRAM.execute_spec run.execute).1
      (ordinary_of_deterministic hAlt det) (fun e he => (hAlt.unsigned_events unsigned e he).2)

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {u : Fin (R+1)} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {ibase hbase starbase header dst : ℕ} {pub : Arg → Word w} {bank : Bank w}

/-- The local trace index for a full wide-boot field machine, at its zero header bit.
The numerical field outputs of all private routines are arbitrary. -/
theorem BootSnapshot.unitTrace (advised : Fin d → Bool)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (b : BootSnapshot G u pin ext ibase hbase starbase header dst wideStartup pub (TeamSiteEvents.macros lib fuel) bank)
    (eval : Code) (fallsThrough : (dispatchTable wideStartup eval).withoutAccept = true)
    (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let L := G.pinLayout u ibase hbase starbase
    let fields := G.processorFields u pin ext ibase hbase starbase
    (∀ i : Fin d, b.mem (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat) →
    readings b.mem (f.addr f.partner 0) = 0 → Frame L (readings pub) (readings b.mem) →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count →
    (L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) → (L.team = 0 → IdentityFits L w) →
    traceCost b.events + (f.readTicks+(2+unitBudget f L)) ≤ ticks →
    let M := processorMachine (dispatchTable wideStartup eval) pub (TeamSiteEvents.macros lib fuel) bank fields
    Nonempty (NativePath M ticks burst clock ≃ PLift (LocalUnit u pin advised ext)) ∧
      ∀ p : NativePath M ticks burst clock,
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program pub lib ret fuel ⟨0,bank⟩ p.val = 1 := by
  intro f L fields ref zero frame stride count room apart pins budget
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib fuel
  have hw : 0 < w := by
    by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have := b.fit.frame; have := b.fit.out; simp at *; omega
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst b.mem b.input b.fit).1
  have localTest := broadcast_unit f L eval pub mac b.registers b.mem b.frame b.fit bits zero frame
    stride count room apart pins
  have tailTest := localTest.mono le_rfl (G.unitTest_iff u pin advised ext header dst ibase hbase starbase b.mem
    b.input ref hw room) (fun _ h => h)
  have test : TestRun pub mac (dispatchTable wideStartup eval) bank (processorMemory fields w)
      (traceCost b.events+(f.readTicks+(2+unitBudget f L))) (LocalUnit u pin advised ext)
      (fun _ => True) := by
    constructor
    · intro ok
      obtain ⟨es,z,mz,go,cost,_⟩ := tailTest.complete ok
      exact ⟨b.events++es,z,mz,b.run.seq go,(Transmission.cost_append ..).trans_le
        (Nat.add_le_add_left cost _),trivial⟩
    · intro es z mz run
      obtain ⟨s,m,_,_,_,boot,tail⟩ := Runs.seq_iff.mp run
      obtain ⟨_,rfl,rfl⟩ := boot.unique_of_deterministic (by decide) b.run
      exact ⟨(tailTest.sound tail).1,trivial⟩
  apply deterministic_branch_trace fields pub bank _ (dispatchTable wideStartup unit) fallsThrough
    (by decide) (by decide) lib ret fuel budget test
  intro es z mz run
  obtain ⟨s,m,fs,gs,joined,pre,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic (by decide) b.run
  obtain ⟨bb,mm,hs,qs,rfl,bc,branch⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,stable,copy⟩ := (readBroadcast_test f pub mac _ _ b.frame b.fit bits).sound bc
  have at0 : (mm f.dst).val = 0 := by
    change readings mm f.dst = _
    change readings mm = f.copied (readings b.mem) f.header at copy
    rw [copy,←Nat.add_zero f.dst,f.copied_at _ b.fit.branch,zero]
  obtain ⟨body,eq,inside⟩ := (select_iff f eval bb mm stable).mp branch
  exact Runs.seq_iff.mpr ⟨_,_,fs,hs++qs,joined,pre,Runs.seq_iff.mpr ⟨_,_,hs,qs,rfl,bc,
    (select_iff f unit bb mm stable).mpr ⟨body,eq,by simpa only [at0,ite_true] using inside⟩⟩⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceSplit
section
/-! # Partition of the field-weighted native tuples by their common physical tag -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {eval : Code}

/-- A successful ordinary or wide dispatch cannot halt early if its startup
and evaluation branch fall through. -/
theorem dispatchTable_withoutAccept {boot : Code} (hb : boot.withoutAccept = true)
    (he : eval.withoutAccept = true) : (dispatchTable boot eval).withoutAccept = true := by
  simp only [dispatchTable,Code.withoutAccept,hb,select,he,
    show unit.withoutAccept = true by decide,show readBroadcast.withoutAccept = true by decide,
    Bool.and_self]

/-- A common bit partitions the nonzero-weight original tuples, without changing the
underlying tuple or any of its private chronological events. -/
noncomputable def splitOnTag {X : Type*} (tag : Fin (R+1) → ℕ)
    (common : X → ∃ v : Bool, ∀ u, tag u = v.toNat) :
    X ≃ ({_x : X // ∀ u, tag u = 0} ⊕ {_x : X // ∀ u, tag u = 1}) := by
  classical
  refine (Equiv.sumCompl (fun _ : X => ∀ u, tag u = 0)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun x => ?_))
  constructor
  · intro h
    obtain ⟨v,hv⟩ := common x
    cases v with
    | false => exact (h hv).elim
    | true => exact hv
  · intro h h'
    have a := h 0
    have b := h' 0
    omega

/-- The actual finite-field evaluator's nonzero trace tuples split into its unit
and evaluation fibers. A mixed zero/one reference input has no successful tuple. -/
noncomputable def wideTupleTagEquiv {K : Type*} [Field K]
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (mac u) (bank u)) (he : eval.withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let tag (u) := readings (snap u).mem ((f u).addr (f u).partner 0)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ (bnd : ∀ u, Bounds r (M u).inputSize) (weight : NativeTuple M bnd → K),
      let Paths := {p : NativeTuple M bnd // weight p ≠ 0}
      Paths ≃ ({_p : Paths // ∀ u, tag u = 0} ⊕ {_p : Paths // ∀ u, tag u = 1}) := by
  intro f tag M bnd weight Paths
  apply splitOnTag tag
  intro x
  exact acceptedTuple_commonTag ibase hbase starbase header dst pub mac bank snap (by decide)
    (dispatchTable_withoutAccept (by decide) he) bnd x.val

/-- The actual wide-boot tuple on the zero tag reindexes onto the one unit summand.
The startup snapshots may come from any field-machine prefix and batch size. -/
theorem wide_unitTuple {K ι : Type*} [Field K] {Q Γ : Type} {m g : ℕ}
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (bank : Fin (R+1) → Bank w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (TeamSiteEvents.macros lib fuel) (bank u)) (he : eval.withoutAccept = true)
    (ref : Fin (R+1) → Fin d → Bool) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let L (u) := G.pinLayout u (ibase u) (hbase u) (starbase u)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (TeamSiteEvents.macros lib fuel) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize,
      (∀ u, (∀ i : Fin d, (snap u).mem (starbase u+i.val) = TeamTapeInputEmit.word w (ref u i).toNat) ∧
        readings (snap u).mem ((f u).addr (f u).partner 0) = 0 ∧
        Frame (L u) (readings (pub u)) (readings (snap u).mem) ∧
        (L u).stride < 2^w ∧ (L u).count < 2^w ∧ (L u).width ≤ (L u).count ∧
        ((L u).starbase+(L u).width ≤ (f u).dst ∨ (f u).dst+(f u).header ≤ (L u).starbase) ∧
        ((L u).team = 0 → IdentityFits (L u) w) ∧
        traceCost (snap u).events + ((f u).readTicks+(2+unitBudget (f u) (L u))) ≤ (bnd u).ticks) →
      let weight (u) (p : NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock) :=
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program (pub u) lib ret fuel ⟨0,bank u⟩ p.val
      ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
        {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0},
        ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  intro f L M bnd h weight
  apply unitTuple_decode M bnd weight pin ref ext
  intro u
  obtain ⟨href,hzero,hframe,hs,hc,hr,ha,hi,ht⟩ := h u
  exact (snap u).unitTrace (ref u) lib ret fuel eval (dispatchTable_withoutAccept (by decide) he)
    (bnd u).ticks (bnd u).burst (bnd u).privateClock href hzero hframe hs hc hr ha hi ht

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceSelected
section
/-! # Reindexing positive-tag wide-boot native traces onto their evaluation-body returns

Every bounded body return extends to the unique accepted full trace on the true
initialized RAM, with the original chronological choices and final registers.
Only the actual startup, broadcast and two dispatch ticks are deducted.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open private within_prefix from OAI.Fused.B0324

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
  {boot eval : Code} {bank mem pre post after hs b mb}

private def enterBody (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (dispatchTable boot eval) pub mac bank mem := by
  have branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using x.property⟩
  exact ⟨(pre++(hs++dispatchEvents f mb x.val.1),x.val.2),startup.seq (header.seq branch)⟩

private noncomputable def bodyReturnsEquiv (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (header : Runs pub mac readBroadcast post after hs b mb)
    (stable : f.Stable (readings b)) (positive : (mb f.dst).val ≠ 0) :
    Returns eval pub mac (Function.update b 10 (mb f.dst)) mb ≃ Returns (dispatchTable boot eval) pub mac bank mem := by
  apply Equiv.ofBijective (enterBody f startup header stable positive)
  constructor
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre++(hs++dispatchEvents f mb x.val.1),x.val.2) =
      (pre++(hs++dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨_,_,_,_,rfl,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := startup.unique_of_deterministic det first
    obtain ⟨_,_,_,_,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨body,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(body,z,mz),by simpa only [positive,ite_false] using go⟩,rfl⟩

private theorem prefixBounds (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (det : boot.deterministic = true) (unsigned : boot.unsigned = true)
    (header : Runs pub mac readBroadcast post after hs b mb) :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
    traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    rw [startup.deterministic_cost det,header.deterministic_cost (by decide)]
    omega
  have ordinary {c : Code} {s m es t mt} (r : Runs pub mac c s m es t mt)
      (d : c.deterministic = true) (u : c.unsigned = true) (e) (he : e ∈ es) :
      e.action.extra = 0 ∧ e.choices = [] := by
    obtain ⟨p,hp⟩ := ordinary_of_deterministic r d e he
    exact ⟨by rw [hp]; rfl,(r.unsigned_events u e he).1⟩
  have unitEvents (e : TeamRAM.Event w) (he : e ∈ dispatchPrefix f mb pre hs) :
      e.action.extra = 0 ∧ e.choices = [] := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h | h | rfl | rfl
    · exact ordinary startup det unsigned _ h
    · exact ordinary header (by decide) (by decide) _ h
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  exact ⟨⟨cost.le,fun e he => (unitEvents e he).1.le,fun e he => by rw [(unitEvents e he).2]; rfl⟩,cost⟩

/-- Bijection from charged body returns at the actual post-broadcast memory onto full
native traces. The event equation identifies the appended trace, including every
old word and every branch choice in the private library. -/
theorem charged_positiveBodyEquiv {L : Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (startup : Runs pub mac wideStartup bank (processorMemory fields w) pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
        Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
      ∀ x, (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 := by
  intro M
  let lift := bodyReturnsEquiv (eval := eval) f startup (by decide) header stable positive
  have hc := dispatchTable_withoutAccept (boot := wideStartup) (by decide) he
  let conv := lift.trans (returnAcceptEquiv (dispatchTable wideStartup eval) pub mac bank (processorMemory fields w) hc)
  have events (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      (conv x).val.2 = dispatchPrefix f mb pre hs ++ x.val.1 := by
    change pre++(hs++dispatchEvents f mb x.val.1) = _
    simp [dispatchPrefix,dispatchEvents]
  have budgets (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1 ↔
        Within ticks burst clock (conv x).val.2 := by
    rw [events]
    have hp := prefixBounds f startup (by decide) (by decide) header
    exact (within_prefix hp.1 hp.2 fits).symm
  let E := (conv.subtypeEquiv budgets).trans
    (boundedAcceptEquiv (dispatchTable wideStartup eval) pub mac bank fields ticks burst clock)
  exact ⟨E,fun x => events x.val⟩

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}

/-- The full positive-tag tuple really starts its evaluator body in the unique
post-broadcast bank and memory. The reindex uses the remaining exact tick budget,
preserves every event of the body, and prepends only the true deterministic prefix. -/
theorem BootSnapshot.positiveBody (snap : BootSnapshot G u pin ext ibase hbase starbase header dst
      wideStartup pub mac bank) (he : eval.withoutAccept = true) (ticks burst clock : ℕ) :
    let f := G.transferFrame u header dst
    let fields := G.processorFields u pin ext ibase hbase starbase
    let M := processorMachine (dispatchTable wideStartup eval) pub mac bank fields
    f.Agrees (readings snap.mem) → readings snap.mem (f.addr f.partner 0) = 1 →
    traceCost snap.events + f.readTicks + 2 ≤ ticks →
    ∃ (hs : List (TeamRAM.Event w)) (b : Bank w) (mb : Memory w),
      Runs pub mac readBroadcast snap.registers snap.mem hs b mb ∧
      readings mb = f.copied (readings snap.mem) f.header ∧ f.Stable (readings b) ∧
      ∃ E : {x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb //
          Within (ticks-(snap.events.length+hs.length+2)) burst clock x.val.1} ≃ NativePath M ticks burst clock,
        ∀ x, (E x).val = dispatchPrefix f mb snap.events hs ++ x.val.val.1 := by
  intro f fields M agree positive ticksFit
  have bits := (G.broadcast_input u pin ext ibase hbase starbase header dst snap.mem snap.input snap.fit).1
  obtain ⟨hs,b,mb,go,cost,stable,copied⟩ :=
    (readBroadcast_test f pub mac _ _ snap.frame snap.fit bits).complete agree
  change readings mb = f.copied (readings snap.mem) f.header at copied
  have branch : (mb f.dst).val ≠ 0 := by
    change readings mb f.dst ≠ 0
    rw [copied,←Nat.add_zero f.dst,f.copied_at _ snap.fit.branch,positive]
    decide
  have hfit : snap.events.length+hs.length+2 ≤ ticks := by
    rw [snap.run.deterministic_cost (by decide)] at ticksFit
    rw [go.deterministic_cost (by decide)] at cost
    omega
  exact ⟨hs,b,mb,go,copied,stable,charged_positiveBodyEquiv fields f snap.run go stable branch he _ _ _ hfit⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePacketColumn
section
/-! # The assembled, clocked processor tables give the complete unit column

A local unit contribution is selected by the true bit at the reference address of
the original processor input. The complete machine in each term uses the very same
table, public parameters, register state and private routines as its physical literal.
The product and sum share a single exterior assignment for every pair of endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open TeamScales Filter Diagonal.Layout
open scoped BigOperators Classical

/-- Public scratch intervals and the number of saved broadcast bits. -/
structure UnitAddresses where
  /-- Common prefix length. -/
  header : ℕ
  /-- Destination of the common broadcast. -/
  dst : ℕ
  /-- Substituted-column base. -/
  ibase : ℕ
  /-- Live-column base. -/
  hbase : ℕ
  /-- Reference-column base in the gathered advice. -/
  starbase : ℕ
  /-- Processor-literal gather parameters. -/
  advice : AdviceLayout

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The advertised operands and disjoint, word-sized physical ranges at a single
team. These conditions do not depend on the exterior assignment or the chosen live pin. -/
structure UnitAddresses.Fitted (a : UnitAddresses) (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (p : ReferencePacket w d) (pub : Arg → Word w) (offset : ℕ) : Prop where
  /-- Broadcast, pin and packet fields in the pinned public arguments. -/
  operands : PacketFrame (G.pinLayout u a.ibase a.hbase a.starbase) (G.transferFrame u a.header a.dst)
    a.advice p.entry.length w (fun _ => 0) (operand pub)
  /-- Physical inputs precede the broadcast frame. -/
  physical : (G.transferFrame u a.header a.dst).Fits w (pub 0).val
  /-- The designated literal position and advice output fit the physical allocation. -/
  gather : a.advice.Fits (G.transferFrame u a.header a.dst) w (pub 0).val
  /-- The 81-word suffix can be decoded into the extended frame. -/
  extended : ExtendedFrame.Fits w (pub 0).val a.advice.dst p.entry.length
  /-- The gather reads the actual prescribed advice position in each literal. -/
  literalOffset : a.advice.offset = offset
  /-- The full encoded packet fits the literal advice-bit gather. -/
  packet : p.bits.length ≤ a.advice.count
  /-- H* begins immediately after the packed words. -/
  reference : a.starbase = a.advice.dst+p.offset
  /-- Broadcast scratch and the reference slice are disjoint. -/
  apart : a.starbase+d ≤ a.dst ∨ a.dst+a.header ≤ a.starbase

/-- The live secondary positions, literal divisions and reference reads all fit
at the real word width. The ordinary packet and gather allocation implies these bounds. -/
theorem UnitAddresses.Fitted.pinRoom {a : UnitAddresses} {G : Wiring R r t d link inner n Edge}
    {u : Fin (R+1)} {p : ReferencePacket w d} {pub : Arg → Word w} {off : ℕ}
    (h : a.Fitted G u p pub off) :
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    L.stride < 2^w ∧ L.count < 2^w ∧ L.width ≤ L.count ∧ IdentityFits L w := by
  intro L
  let f := G.transferFrame u a.header a.dst
  have physical : f.Fits w (pub 0).val := h.physical
  have stride : L.stride = f.stride := by
    simp [L,f,Wiring.pinLayout,Wiring.transferFrame,Layout.stride,Layout.offset,BroadcastFrame.stride]
    omega
  have procs : 0 < L.processors := physical.procs
  have total : L.processors*L.stride ≤ (pub 0).val := stride ▸ physical.input
  have hs := ((Nat.le_mul_of_pos_left L.stride procs).trans total).trans_lt (pub 0).isLt
  have lit : 0 < L.literal := (Nat.zero_le _).trans_lt h.gather.literal
  have hc : L.count ≤ L.processors*L.stride :=
    Nat.mul_le_mul_left _ (show L.literal ≤ L.stride by simp [Layout.stride])
  have hd : L.width ≤ L.count := (p.dimensions_le h.packet).2.trans
    (h.gather.count.trans (Nat.le_mul_of_pos_right _ lit))
  have hp := h.packet
  rw [ReferencePacket.bits_length] at hp
  have endStar : a.starbase+d ≤ 2^w := by
    have out := h.gather.dest
    rw [h.reference,Nat.add_assoc]
    exact (Nat.add_le_add_left hp a.advice.dst).trans out
  exact ⟨hs,(hc.trans total).trans_lt (pub 0).isLt,hd,lit,fun i hi =>
    ((livePinAddress_lt L (hi.trans_le hd)).trans_le total).trans (pub 0).isLt,
    fun i hi => (Nat.add_lt_add_left hi a.starbase).trans_le endStar⟩

/-- A successful logical unit assignment gives the zero tag at the reference address
in the original, unbooted physical processor memory. -/
theorem UnitAddresses.tag_zero_of_local {a : UnitAddresses} (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    {base : ℕ} (fit : (G.transferFrame u a.header a.dst).Fits w base) (ok : LocalUnit u pin advised ext) :
    let f := G.transferFrame u a.header a.dst
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    readings (processorMemory F w) (f.addr f.partner 0) = 0 := by
  intro f F
  have hw : 0 < w := by by_contra! hz; obtain rfl := Nat.eq_zero_of_le_zero hz; have := fit.frame; have := fit.out; simp at *; omega
  have partner := f.partner_spec fit.three
  let v : Fin (R+1) := ⟨f.partner,partner.2⟩
  have ne : u ≠ v := fun he => partner.1 (congrArg Fin.val he.symm)
  let pos : Fin (r*link) := ⟨0,Nat.mul_pos fit.procs fit.width⟩
  have read := G.read_exterior_val hw u v ne pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) pos
  exact read.trans (by rw [ok.1 v ne _ _]; rfl)

variable {m g a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The unit-tag part of one local native value. The tag is read from the genuine
exterior input of the machine before startup. -/
noncomputable def wiredUnitValueWith (physical : UniversalMachine.Program) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) : ℤ :=
  let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d link n e fit
  let f := G.transferFrame u args.header args.dst
  let F := G.processorFields u pin ext args.ibase args.hbase args.starbase
  if readings (processorMemory F w) (f.addr f.partner 0) = 0 then
    nativeValue (processorMachine (withStartup eval) (S.publicWords u) mac
      (S.registers u) F) S.limit.val S.burst.val (n^25)
  else 0

/-- Unit-tag value specialized to the ordinary signed processor. -/
noncomputable def wiredUnitValue (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : Fits (withStartup eval).program lib r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) (fuel : ℕ) : ℤ :=
  wiredUnitValueWith (TeamSite.Processor.machine (withStartup eval).program lib) eval (TeamSiteEvents.macros lib fuel)
    S pack link n e fit pin ext u args

/-- For every sufficiently large processor length, summing the full initialized native
tables on the unit branch over the one shared exterior assignment gives the basis column
at the advised H* of team zero. Both program and macro library are the ones encoded in
the processor literals; the clock and burst parameters are read from those same literals. -/
theorem eventually_wired_unit_columnWith {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code) (mac : TeamOpcode.Macros w 8)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValueWith physical eval mac S pack _ n e fit pin ext u (args u)) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_packetUnitBudget_le_ticks hξ hξ' hη] with n budget
  intro physical R r w a d e eval mac S pack fit args pin hc hteams hlimit ready
  let P := (withStartup eval).program
  let l := TeamScales.link ξ (R+1) n
  let G := wiringWith physical P (S.withPacket pack) d l n e fit
  have localValue (ext : Exterior R r l → Bool) (u : Fin (R+1)) :
      wiredUnitValueWith physical eval mac S pack l n e fit pin ext u (args u) =
        if LocalUnit u pin (pack 0).reference ext then 1 else 0 := by
    let a := args u
    let p := pack u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    have h : a.Fitted G u p (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) := ready u
    have same : LocalUnit u pin p.reference ext ↔ LocalUnit u pin (pack 0).reference ext := by
      by_cases hu : u = 0
      · subst u; rfl
      · simp [LocalUnit,hu]
    by_cases zero : readings (processorMemory F w) (f.addr f.partner 0) = 0
    · unfold wiredUnitValueWith
      rw [ite_eq_left zero,←propext same]
      have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
        (Nat.cast_le.mpr hteams).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have time := budget w d ((S.publicWords u) 0).val p a.advice f L h.physical rfl team h.packet h.gather.count rfl
      obtain ⟨hs,hn,hd,ids⟩ := h.pinRoom
      exact jointPacket_unit_valueWith physical P S pack l n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
        (S.publicWords u) mac (S.registers u) a.advice eval hc
        S.limit.val S.burst.val (n^25) h.operands h.physical h.gather h.extended h.literalOffset
        h.packet h.reference zero hs hn hd h.apart (fun _ => ids) (time.trans hlimit)
    · have fail : ¬ LocalUnit u pin (pack 0).reference ext := fun ok =>
        zero (UnitAddresses.tag_zero_of_local G u pin _ ext h.physical (same.mpr ok))
      unfold wiredUnitValueWith
      rw [ite_eq_right zero,ite_eq_right fail]
  refine Eq.trans ?_ (unit_column (R := R) (r := r) (link := l) pin (pack 0).reference)
  apply Finset.sum_congr rfl
  intro ext _
  exact Finset.prod_congr rfl (fun u _ => localValue ext u)

/-- Complete unit column for the ordinary signed processor literal. -/
theorem eventually_wired_unit_column {ξ η : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hη : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r w a d e : ℕ) (eval : Code) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
      (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : Fits (withStartup eval).program lib r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (fuel : ℕ), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      (let G := wiring (withStartup eval).program lib (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
       ∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffset (withStartup eval).program lib r w n)) →
      (∑ ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool, ∏ u : Fin (R+1),
        wiredUnitValue eval lib S pack _ n e fit pin ext u (args u) fuel) =
        if pin = (pack 0).reference then 1 else 0 := by
  filter_upwards [eventually_wired_unit_columnWith hξ hξ' hη] with n uniform
  intro R r w a d e eval lib S pack fit args pin fuel
  exact uniform (TeamSite.Processor.machine (withStartup eval).program lib) R r w a d e eval
    (TeamSiteEvents.macros lib fuel) S pack fit args pin

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeModes
section
/-! # Agreement of the physical branch tag in the global signed contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool)

/-- Original input image at the team, before the common prefix is copied. -/
noncomputable abbrev modeMemory (u : Fin (R+1)) : Memory w :=
  processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w

/-- Tag read from the team's designated reference partner. -/
noncomputable def modeTag (u : Fin (R+1)) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w := w) G args pin ext u) (f.addr f.partner 0)

/-- If two teams have both accepted the common-prefix guard, their native
branch instructions necessarily read the same tag on the shared link. -/
theorem modeTag_eq {u v : Fin (R+1)} {bu bv : ℕ}
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w bu)
    (fv : (G.transferFrame v (args v).header (args v).dst).Fits w bv)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w := w) G args pin ext v))) :
    modeTag (w := w) G args pin ext u = modeTag (w := w) G args pin ext v := by
  by_cases same : u = v
  · exact congrArg (modeTag (w := w) G args pin ext) same
  let zero : Fin (r*link) := ⟨0,Nat.mul_pos fu.procs fu.width⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have cross := G.read_exterior_swap u v same pin ext _ _ _ _ _ _
    (processorMemory A w) (processorMemory B w) (A.containsInput_initial w) (B.containsInput_initial w) zero
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) 0 fu.branch).symm.trans
    ((congrArg Fin.val cross).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) 0 fv.branch))

/-- Every incident block checked by a successful unit computation is zero
at every prefix position, so the broadcast guard has accepted. -/
theorem mode_agrees_of_unit {u : Fin (R+1)} {base : ℕ} (advised : Fin d → Bool)
    (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (unit : LocalUnit u pin advised ext) :
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)) := by
  let f := G.transferFrame u (args u).header (args u).dst
  let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have zero (v j : ℕ) (hv : v < f.teams) (hne : v ≠ f.team) (hj : j < f.header) :
      readings (modeMemory (w := w) G args pin ext u) (f.addr v j) = 0 := by
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hne (congrArg Fin.val eq.symm)
    let i : Fin (r*link) := ⟨j,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using hj.trans_le fit.cap⟩
    have eq := G.read_exterior_val hw u v' ne pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) i
    exact eq.trans (by rw [unit.1 v' ne i.divNat i.modNat]; rfl)
  intro v hv ne j hj
  exact (zero v j hv ne hj).trans (zero f.partner j (f.partner_spec fit.three).2 (f.partner_spec fit.three).1 hj).symm

private theorem product_modes (tag : Fin (R+1) → ℕ) (v : Fin (R+1) → ℤ)
    (agree : ∀ i j, v i ≠ 0 → v j ≠ 0 → tag i = tag j) :
    (∏ i, v i) = (∏ i, if tag i = 0 then v i else 0) + (∏ i, if tag i = 0 then 0 else v i) := by
  by_cases zero : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := zero
    have a : (if tag i = 0 then v i else 0) = 0 := by simp [hi]
    have b : (if tag i = 0 then 0 else v i) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,Finset.prod_eq_zero (Finset.mem_univ i) a,
      Finset.prod_eq_zero (Finset.mem_univ i) b,zero_add]
  · have live : ∀ i, v i ≠ 0 := not_exists.mp zero
    have same (i : Fin (R+1)) : tag i = tag 0 := agree i 0 (live i) (live 0)
    by_cases unit : tag 0 = 0
    · simp [same,unit]
    · simp [same,unit]

/-- Split the complete exterior contraction into its all-unit and all-evaluation
products. A mixed tuple has a zero team contribution by the actual link reads,
even when the proposed exterior assignment disagrees between different blocks. -/
theorem sum_mode_products (args : Fin (R+1) → UnitAddresses)
    (base : Fin (R+1) → ℕ) (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (value : (Exterior R r link → Bool) → Fin (R+1) → ℤ)
    (guarded : ∀ ext u, value ext u ≠ 0 →
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u))) :
    (∑ ext, ∏ u, value ext u) =
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then value ext u else 0) +
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then 0 else value ext u) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ext _
  exact product_modes _ _ fun u v hu hv =>
    modeTag_eq G args pin ext (fit u) (fit v) (guarded ext u hu) (guarded ext v hv)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
