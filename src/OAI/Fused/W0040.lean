-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0016
import OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
import OAI.Fused.B0358
import OAI.Fused.W0007
import OAI.Fused.W0004
import OAI.Computability.BorderVNP.PackedInheritedProfileValue
import OAI.Fused.B0361a
import OAI.Fused.W0023
import OAI.Fused.W0018a
import OAI.Fused.B0378x0
import OAI.Fused.B0365
import OAI.Computability.BorderVNP.PackedSeedBirthMass
import OAI.Computability.BorderVNP.PackedSeedCellRecords
import OAI.Fused.W0026b
import OAI.Computability.BorderVNP.PackedSiteRecords
import OAI.Fused.W0027a

-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenSignedExtension
section
/-! # Actual boot operands shared by the cube and signed residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.BurstRAM RoutingISA Branch Crossing TeamContraction TeamContraction.ProcessorSlots
open ResidueBox ResiduePins GeometryAdvice DiagonalResidueRAM PackedHistoryCircuit
open private PinClear.read from OAI.Fused.B0325

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally w width : ℕ}
variable (reader : ChosenReader chart (teams+1) r multBits tally w width)
variable (l : SignedTaskArena.Layout) (A : StartupArena) (valuation entry totals raw team subtotal : ℕ)
    (old : Fin 81 → Word w) (fresh profile gates outputs bits off ell d n blocks b h t : ℕ)
local notation "signed" => l.extension raw team subtotal old
local notation "overlay" => fun v => CubeHeaderInstall.jointFields v fresh profile gates outputs bits off ell d n blocks b h t
local notation "initial" => CubeHeaderInstall.pinFields signed (Allocation.stop fresh profile gates outputs bits w)
  d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h t)
local notation "ext" => Allocation.fields initial fresh profile gates outputs bits off ell
local notation "packet" => reader.packetAt (ReaderPlacement.inArena A valuation entry totals ext)

/-- The actual stripe allocation and signed task directory define one reference
packet. On this packet the pinned cube fields have exactly the table used by
the cube checker and the residue reader has its required full extension. -/
theorem ChosenReader.signedStartup_packet :
    (packet).extension = overlay (l.cube.extension signed) ∧
    packet = reader.nativePacket valuation entry A.ibase A.hbase totals (l.extension raw team subtotal (overlay old)) := by
  constructor
  · rw [l.cube_extension_signed raw team subtotal old]
    rfl
  · exact congrArg (reader.nativePacket valuation entry A.ibase A.hbase totals)
      (l.extension_joint raw team subtotal old fresh profile gates outputs bits off ell d n blocks b h t)

/-- On every real post-boot memory the copied primary fields and common header
satisfy the cube checker and the same 81 words give all signed task controls. -/
theorem ChosenReader.signedStartup_boot {L : Pins.Layout}
    {F : Pins.ProcessorFields L} {f : BroadcastFrame} {loc : AdviceLayout}
    {pub : Arg → Word w} {header : List Bool} {reg : Bank w} {mem : Memory w}
    (boot : JointHeader.BootHeaderState F f loc packet pub header reg mem) :
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header mem ∧
    ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have installed := reader.signedStartup_packet l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t
  refine ⟨⟨boot.frame.broadcast.1,boot.frame.broadcast.2.1,boot.frame.broadcast.2.2.2.2.2.2,
    fun j => (boot.extension j).trans (congrFun installed.1 j),boot.header⟩,?_⟩
  intro j
  exact (boot.extension j).trans (congrArg (fun p => ReferencePacket.extension p j) installed.2)

/-- After the guessed pin writes and arbitrary successful geometry reconstruction,
the actual whole lower bank (including the residue advice), indexed cube operands
and signed tally operands still come from the one common boot. -/
theorem ChosenReader.signedStartup_afterGeometry {u : Fin A.teams} {adviceOffset : ℕ}
    {f : BroadcastFrame} {loc : AdviceLayout} {pub : Arg → Word w} {header : List Bool} {reg : Bank w}
    {F : Pins.ProcessorFields (A.operands u adviceOffset packet).layout}
    {before after : Memory w} (boot : JointHeader.BootHeaderState F f loc packet pub header reg before)
    (guess : ℕ → Bool) (sameFrame : (pub 0).val=A.frame)
    (copyEnd : f.dst+header.length ≤ A.ibase)
    (keep : ∀ i < A.next, after i = Pins.preparedMemory (A.operands u adviceOffset packet).layout guess before
      (A.operands u adviceOffset packet).layout.count i) :
    (∀ i < A.ibase, after i = before i) ∧
    LocalRow.BootPins pub f (overlay (l.cube.extension signed)) header after ∧
    ∀ j : Fin 81, after ((pub 0).val+31+j.val) = l.extension raw team subtotal (overlay old) j := by
  have clear : PinClear (A.operands u adviceOffset packet).layout 0 A.ibase := by
    refine ⟨Or.inl (Nat.zero_add _).le, Or.inl ?_⟩
    change 0+A.ibase ≤ A.ibase+A.count
    omega
  have low : ∀ i < A.ibase, after i = before i := by
    intro i hi
    have room : A.ibase ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
    exact (keep i (hi.trans_le room)).trans (by simpa only [Nat.zero_add] using PinClear.read clear guess before i hi)
  have frameRoom : (pub 0).val+112 ≤ A.ibase := by
    rw [sameFrame]
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot l A valuation entry totals raw team subtotal old
    fresh profile gates outputs bits off ell d n blocks b h t boot
  exact ⟨low,pins.below frameRoom copyEnd (fun i hi => congrArg Fin.val (low i hi)),fun j =>
    (low _ (by have := j.isLt; omega)).trans (fields j)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
section
/-! # The signed scheduler's genuine boot operands on the profile memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA TeamContraction ProcessorSlots Packing
open RoutingISA.LocalRow RoutingOutputs
open private PinClear.read from OAI.Fused.B0325

variable {w d : ℕ} (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    {f : BroadcastFrame} {A : AdviceLayout} {F : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {z : Bank w} {saved actual : Memory w}
    {bits : List Bool} (guess : ℕ → Bool)
local notation "L" => PacketOperands.layout (a.operands u slot packet)

/-- A real positive startup preserves all public scalar fields and every bit
of its parsed header on the selected pin. This holds for arbitrary payload
and padding outside the common header. -/
theorem signed_profile_pins (frame : (pub 0).val=a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, actual j=Pins.preparedMemory L guess saved (L).count j)
    (dst : f.dst=a.broadcastBase) (length : bits.length=a.header) :
    BootPins pub f packet.extension bits actual := by
  have inputs := profileRouteInputs_of_boot a u slot packet frame boot resident
  have extension := (resident_frames a u slot packet guess frame boot resident).2
  refine ⟨inputs.broadcast.1,inputs.broadcast.2.1,inputs.broadcast.2.2.2.2.2.2,extension,?_⟩
  intro i
  have bound : a.broadcastBase+a.header ≤ a.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have fit : i.val < a.header := length ▸ i.isLt
  rw [dst]
  refine (resident _ (by omega)).trans ?_
  exact (PinClear.read (arena_pin_clear a u slot packet).2.2 guess saved i.val fit).trans (dst ▸ boot.header i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProfileGuardTags
section
/-! # Local tagged observation fiber for a profile selector or terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Packing.Inherited BankSite CellSparse Diagonal.CellEntries
open private bits_left bits_right from OAI.Fused.B0349x0
open private exterior read_inputs from OAI.Computability.BorderVNP.PackedInheritedProfileValue
open scoped Classical

/-- A field and a tagged table with the same Boolean indicator agree on success, and
the passing tagged indicator has zero scalar multiplicity at every position. -/
theorem guard_agrees {K Param Gadget : Type*} [Field K] (check : Prop) [Decidable check] :
    let f := if check then (1 : K) else 0
    let z := if check then (1 : Entry Param Gadget) else 0
    (f = 1 ↔ z ≠ 0) ∧ ∀ a, (counters z).2 a = 0 := by
  by_cases h : check <;> simp only [h,ite_true,ite_false,ne_eq,zero_ne_one,one_ne_zero,
    not_false_eq_true,not_true_eq_false,eq_self,iff_self,true_and]
  all_goals intro a; rfl

/-- Read a guard on the actual incident and exterior inputs. Its unique work vector
depends only on those inputs. Its successful native report is empty. -/
theorem guard_tag_read {D ne np : ℕ} {P K Param Gadget : Type} [Fintype P] [Field K]
    {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    (aux : N.Site → ℕ) (rows : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (site : Site) (work : site.work = aux v) (inc : site.incoming = incoming N v)
    (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val)
    (table : N.Tables K) (target : N.Assignment → Fin site.work → Bool)
    (observe : ∀ ext bank,
      let y := (cellView N aux bank).wires rows ports v
      site.observe bank = if (fun k : Fin site.work => bank k.val) = target y ∧
        N.read table y ext v = 1 then some [] else none)
    (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ a : Attached N v, Fin (bits a.val) → Bool)
    (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (agree : (table v z x = 1 ↔ tag ≠ 0) ∧ ∀ a, (counters tag).2 a = 0) :
    Nonempty (site.TagRead (inputWords N rows ports v z x ∘ Fin.cast inc) (fun _ => True) tag number) := by
  let raw := inputWords N rows ports v z x
  let inp := raw ∘ Fin.cast inc
  let zero := fun _ : Fin (aux v) => false
  let base := Inherited.bits zero raw
  let y := (cellView N aux base).wires rows ports v
  let ext := exterior N v x
  have ht : N.read table y ext v = table v z x := read_inputs N rows ports v aux noLoop zero z x table
  refine ⟨⟨target y,[],trivial,?_,?_⟩⟩
  · intro g os _
    let b := Inherited.bits g inp
    have hw : (cellView N aux b).wires rows ports v = y := by
      apply view_wires_eq N v aux rows ports noLoop b base
      intro i
      calc
        b (aux v+i.val) = b (site.work+(Fin.cast inc.symm i).val) := congrArg b (by rw [work]; rfl)
        _ = inp (Fin.cast inc.symm i) := bits_right g inp _
        _ = raw i := rfl
        _ = base (aux v+i.val) := (bits_right zero raw i).symm
    have hg : (fun i : Fin site.work => b i.val) = g := funext (bits_left g inp)
    have h := observe ext b
    dsimp only at h
    rw [hw,hg,ht,agree.1] at h
    change site.observe b = some os ↔ _
    rw [h]
    by_cases ok : g = target y ∧ tag ≠ 0
    · simp [ok,eq_comm]
    · rw [ite_eq_right ok]
      simp only [reduceCtorEq,false_iff]
      tauto
  · intro _ a
    rw [agree.2 a]
    rfl

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteChosenPins
section
/-! # The chosen signed profile supplies the cube boot pins

The real profile path retains its own pin-prepared startup region. Its copied
header, all 81 literal extension words and ordinary packet frame thereby
supply the cube boot on the same returned memory and demand publication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing LocalRow

variable {w d k : ℕ} (start : StartupArena) (u : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d)
variable {F : Pins.ProcessorFields (start.operands u slot packet).layout} {f : BroadcastFrame} {A : AdviceLayout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w}
variable {initial profile : Memory w} {g : Fin k → Bool}

/-- The same returning path carries all physical startup operands through its
own signed substitutions and guarded geometry evaluation. -/
theorem BootResidence.profileOperands
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header) :
    ProfileOperands F f A packet pub bits profile := by
  obtain ⟨_,_,saved,_,boot,resident⟩ := path
  obtain ⟨input,fr,_,_⟩ := routeInput_room start u slot packet F
  obtain ⟨inputClear,frameClear,copyClear⟩ := arena_pin_clear start u slot packet
  have prep := (ProfileOperands.from_boot boot).prepared (Pins.extendGuess g)
    (F.header_length ▸ inputClear) (base ▸ frameClear) (dst ▸ length ▸ copyClear)
  have copyRoom : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  refine ⟨fun j hj => (resident j (by omega)).trans (prep.input j hj),prep.frame.congr ?_,?_,?_⟩
  · intro i hi
    exact congrArg Fin.val (resident ((pub 0).val+i) (by omega))
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.extension i)
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.header i)

/-- The true reference packet reaches the subsequent public cube scheduler with
its extension intact and with the copied declaration still at its original
broadcast address. The compact rows use the native private and live placements. -/
theorem BootResidence.publishedPins {origin edges cells gap : ℕ} {placed : Memory w}
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header)
    (D : Directory.Layout) (place : (RoutingOutputs.privateLayout start.frame origin edges cells
      D.entries D.description gap).Image (readings profile) D.entries (readings placed)) (room : start.next ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    BootPins pub f packet.extension bits (Directory.ISA.publish placed start.frame start.next rows) := by
  intro tables rows
  have pins := BootPins.ofProfile (path.profileOperands start u slot packet base dst length) rfl
  have frame := (routeInput_room start u slot packet F).2.1
  have copied : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have apart : (pub 0).val+9 < f.dst := by
    rw [base,dst]
    unfold StartupArena.broadcastBase StartupArena.dense
    omega
  rw [← base] at place ⊢
  exact pins.placedDirectory origin edges cells D.entries D.description gap start.next rows place
    (by omega) (copied.trans room) (base ▸ frame) copied (Or.inl apart)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryBankBirth
section
/-! # The common geometry templates of the installed crossing sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankPacket Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedBank InheritedProfile CellSparse Word
open scoped Classical

variable {D m ns ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (old : p.layout.Site → Site)
    (cuts : p.layout.Site → List Inherited.Slice)

local notation3 "rel(" s ")" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "site(" s "," v ")" =>
  roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨s,v⟩)

/-- After rewiring into the common frame, a profile site's birth block still
reads its true virtual singleton-cell input and its actual histogram words. -/
theorem profile_emitted (s : S) (r : Unit ⊕ (Fin D × Bool)) :
    emitted e first (rel(s)) (profileNode e r) =
      emitted e first (InheritedProfile.raw e p bin perm positive first q s siteID edgeID portID) (profileNode e r) := by
  have fields := relative_profile_words e p bin perm positive first q s edgeID portID siteID r
  unfold emitted
  rw [funext fields]

/-- All complete fixed-format seed records, with the extra terminal hook rows in
their actual per-terminal order. This is the physical successor site installed by
the combining step, including all its merged box ordinals and shifted bit slots. -/
theorem placed_birth (s : S) (v : TemplateSite e) (off idx : ℕ) :
    let x := Sum.elim (fun b => if b then idx else off) (word e (rel(s)))
    let hooks := match v with
      | .inr (.inl t) => hookRows e p bin perm positive first q s siteID edgeID portID binName t
      | _ => []
    (placedRowsCode e first v).map (RecordCode.read x) ++ hooks.map (fun r => (r.shift off).rebaseBox idx) =
      (site(s,v)).placedRows off idx := by
  intro x hooks
  rw [placedRowsCode_read]
  rcases v with ⟨⟩ | t | ⟨a,v⟩
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inl ())
    change emitted e first (rel(s)) (.inl ()) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,originSite,Site.placedRows,Site.rows,profileNode]
  · have eqn := profile_emitted e p bin perm positive first q siteID edgeID portID s (.inr t)
    change emitted e first (rel(s)) (.inr (.inl t)) = _ at eqn
    rw [eqn]
    simp [hooks,roundSites,terminalSite,Site.placedRows,Site.rows,profileNode]
  · rw [PaidSite.relative_emitted e p bin perm positive first q s a v edgeID portID position]
    simp [hooks,roundSites,Site.placedRows]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeRound
section
/-! # A shortening node's complete immutable public tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedBank InheritedProfile
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Existing history at a retained site. Seed sites start at the current stage. -/
def carriedRows : SiteShape e p A → List Record := Sum.elim (fun v => (old v).rows) (fun _ => [])

/-- New interval rows at the old endpoint, in the physical cut order. -/
def layerRows : SiteShape e p A → List Record :=
  Sum.elim (fun v => (cuts v).map (Slice.record (old v))) (fun _ => [])

/-- Main intrinsic row block of a newly inserted origin, terminal or paid site. -/
noncomputable def birthRows : SiteShape e p A → List Record :=
  Sum.elim (fun _ => []) (fun z => emitted e first (relativeRaw e p bin perm positive first q z.1 edgeID portID) z.2)

/-- A terminal's compact gathered-hook rows follow its main profile checks. -/
noncomputable def terminalRows : SiteShape e p A → List Record
  | .inr ⟨a,.inr (.inl t)⟩ => hookRows e p bin perm positive first q a siteID edgeID portID binName t
  | _ => []

local notation3 "tapes₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Every site in the genuine sewn branch has exactly these four chronological
blocks. Old choices, paid-box rows and the separate clipped terminal checks
retain their physical order. -/
theorem round_rows (v : SiteShape e p A) :
    carriedRows e p old v ++ (layerRows e p old cuts v ++
      (birthRows e p bin perm positive first q edgeID portID v ++
        terminalRows e p bin perm positive first q binName siteID edgeID portID v)) = (tapes₀ v).rows := by
  rcases v with v | ⟨a,⟨⟩ | t | ⟨b,v⟩⟩
  · simp [carriedRows,layerRows,birthRows,terminalRows,roundSites,Site.retain_rows]
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inl ())
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,originSite,Site.rows,profileNode] using he
  · have he := profile_emitted e p bin perm positive first q siteID edgeID portID a (.inr t)
    simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites,terminalSite,Site.rows,profileNode] using
      congrArg (· ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t) he
  · simpa [carriedRows,layerRows,birthRows,terminalRows,roundSites] using
      PaidSite.relative_emitted e p bin perm positive first q a b v edgeID portID position

section Joint

variable {R₀ R₁ R₂ R₃ B₀ B₁ B₂ B₃ σ : Type*} [Fintype σ]
variable [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃]
variable [Fintype B₀] [Fintype B₁] [Fintype B₂] [Fintype B₃]
variable (S₀ : Schema R₀ B₀) (S₁ : Schema R₁ B₁) (S₂ : Schema R₂ B₂) (S₃ : Schema R₃ B₃)
variable {d : ℕ} (f₀ : Frame σ (Pins R₀ B₀ d)) (f₁ : Frame σ (Pins R₁ B₁ d))
variable (f₂ : Frame σ (Pins R₂ B₂ d)) (f₃ : Frame σ (Pins R₃ B₃ d))

/-- Fixed schema of the carried, newly clipped, seed-main and terminal-hook arrays. -/
def nodeSchema := S₀.append (S₁.append (S₂.append S₃))

/-- Join the four real emitters on their common source table. This frame is independent
of the geometric branch and retains both presence and complete scalar payloads. -/
noncomputable def nodeFrame := appendFrame f₀ (appendFrame f₁ (appendFrame f₂ f₃))

/-- Each component gate list is charged once. Chronological wiring adds no gates. -/
theorem nodeFrame_size : (nodeFrame f₀ f₁ f₂ f₃).size = f₀.size + (f₁.size + (f₂.size+f₃.size)) := by
  simp only [nodeFrame,appendFrame_size]

/-- The owner keys of the public frame can be any common injection of the real sites.
Physical operand addresses still use the actual cable and site ordinals. -/
theorem node_image_key (key : SiteShape e p A ↪ ℕ) (x : σ → Bool)
    (h₀ : S₀.Section (f₀.eval x) key (carriedRows e p old))
    (h₁ : S₁.Section (f₁.eval x) key (layerRows e p old cuts))
    (h₂ : S₂.Section (f₂.eval x) key (birthRows e p bin perm positive first q edgeID portID))
    (h₃ : S₃.Section (f₃.eval x) key
      (terminalRows e p bin perm positive first q binName siteID edgeID portID)) :
    (nodeSchema S₀ S₁ S₂ S₃).Image ((nodeFrame f₀ f₁ f₂ f₃).eval x) key tapes₀ := by
  have z := appendFrame_section S₂ S₃ f₂ f₃ x key _ _ h₂ h₃
  have y := appendFrame_section S₁ (S₂.append S₃) f₁ (appendFrame f₂ f₃) x key _ _ h₁ z
  have whole := appendFrame_section S₀ (S₁.append (S₂.append S₃)) f₀ (appendFrame f₁ (appendFrame f₂ f₃)) x key _ _ h₀ y
  exact Schema.Section.image _ whole tapes₀ (round_rows e p bin perm positive first q binName position siteID edgeID portID old cuts)

/-- On the shared physical source, the four actual public sections form a complete
image of the persistent site programs on this histogram. -/
theorem node_image (x : σ → Bool)
    (h₀ : S₀.Section (f₀.eval x) (siteID.trans Fin.valEmbedding) (carriedRows e p old))
    (h₁ : S₁.Section (f₁.eval x) (siteID.trans Fin.valEmbedding) (layerRows e p old cuts))
    (h₂ : S₂.Section (f₂.eval x) (siteID.trans Fin.valEmbedding) (birthRows e p bin perm positive first q edgeID portID))
    (h₃ : S₃.Section (f₃.eval x) (siteID.trans Fin.valEmbedding)
      (terminalRows e p bin perm positive first q binName siteID edgeID portID)) :
    (nodeSchema S₀ S₁ S₂ S₃).Image ((nodeFrame f₀ f₁ f₂ f₃).eval x) (siteID.trans Fin.valEmbedding) tapes₀ :=
  node_image_key e p bin perm positive first q binName position siteID edgeID portID old cuts
    S₀ S₁ S₂ S₃ f₀ f₁ f₂ f₃ (siteID.trans Fin.valEmbedding) x h₀ h₁ h₂ h₃

end Joint

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRoundModels
section
/-! # Exact local contraction for every installed site of a combining round

The public interval order determines the list of inherited equality checks.
Permuting that list preserves all observations and thus every weight, while
the profile and paid birth programs directly realize the new physical factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile CellSparse
open scoped Classical

/-- Retaining the same cut rows in a different enumeration preserves every signed observation. -/
theorem Site.retain_observe_perm (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (bank : ℕ → Bool) : (s.retain n a).observe bank = (s.retain n b).observe bank := by
  simp only [Site.observe_retain]
  congr 1
  exact propext (forall_congr' fun _ => imp_congr_left h.mem_iff)

/-- The contraction therefore survives reordering the newly emitted intrinsic interval list. -/
theorem Site.retain_value_perm {R : Type*} [AddCommMonoid R] (s : Site) (n : ℕ) {a b : List Slice}
    (h : a.Perm b) (weight : List (Bool × Option ℕ) → R) (input : Fin n → Bool) :
    (s.retain n a).value weight input = (s.retain n b).value weight input := by
  change (∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n a).observe (bits g input)).elim 0 weight) =
    ∑ g : Fin (s.work+s.incoming) → Bool, ((s.retain n b).observe (bits g input)).elim 0 weight
  exact Finset.sum_congr rfl fun g _ => congrArg (fun o => Option.elim o 0 weight) (s.retain_observe_perm n h (bits g input))

variable {D m ne ns np oe : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (binName : S → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Edge ↪ Fin oe)
    (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (hin : ∀ v, (old v).incoming = incoming p.layout v) (loc : ∀ v, (old v).Local)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID))

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "installed₀" => roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts
local notation3 "size₀" => roundSites_incoming e p bin perm positive first q binName position siteID edgeID portID old cuts

include hin loc sorted in
/-- All installed sparse state is local to its finite work and input extents. -/
theorem roundSites_local (v : (G₀).Site) : (installed₀ v).Local := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old v).local_retain (loc v) (cuts v) _
      ((Layer.covers_perm (sorted v) (layer_covers e p bin perm binName positive first q v oldID edgeID portID)).castOld (hin v))
  · exact origin_local e p bin perm positive first q a siteID edgeID portID
  · exact terminal_local e p bin perm positive first q a siteID edgeID portID binName t
  · exact PaidSite.physical_local e p bin perm positive first q a i v edgeID portID position

variable (values : ℕ → K) (paid : ∀ i, values (position i) = e.entry i)
    (models : ∀ v, (old v).Models p.layout oldID portID v (hin v) (fieldWeight values) p.table)

include loc sorted paid models in
/-- Every retained and newly created site's actual program realizes exactly its
field-valued local factor after the full sum over its private auxiliary bits. -/
theorem roundSites_models (v : (G₀).Site) :
    (installed₀ v).Models G₀ edgeID portID v (size₀ v) (fieldWeight values) (output e p bin perm positive first q).table := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · intro z x
    exact ((old v).retain_value_perm (incoming G₀ (.inl v)) (sorted v) (fieldWeight values) _).trans
      (retained_models e p bin perm binName positive first q v oldID edgeID portID (old v) (hin v) (loc v)
        (fieldWeight values) (models v) z x)
  · exact origin_models e p bin perm positive first q a siteID edgeID portID (fieldWeight values) (by simp [fieldWeight])
  · exact terminal_models e p bin perm positive first q a siteID edgeID portID binName t (fieldWeight values) (by simp [fieldWeight])
  · exact PaidSite.models_birth e p bin perm positive first q a i v edgeID portID position values paid

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedBaseCaps
section
/-!
# Initial public and expanded site caps of the actual wired verifier

The original site has one public box name and a fixed number of grouped ties.
Its private descriptor, single stored factor sweep, replicated work slab and
replicated visits are all charged to the expanded account on the same tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- Uniform bound on one plus the original public local record count. -/
def seedPublicBase (degree : ℕ) := 1036*(2*degree+2)+2*degree+4

/-- Uniform bound on one plus the original expanded local record count,
including the full private delivery charged once per repeated copy. -/
def baseMass (degree cap H copies dB : ℕ) :=
  seedPublicBase degree + 12 + 810487*cap + copies*(2*cap+dB+(2*degree+1)*H)

/-- The fixed geometric direction catalog determines one coefficient for both
initial caps, independently of the amount of private verifier data. -/
theorem baseMass_scale (n r q depth degree copies dB : ℕ) (hc : 0 < copies) :
    let A := seedPublicBase degree + 12 + 810489*(11+2*degree) + (2*degree+1) + 1
    let H := seedChannelWidth n r q depth
    seedPublicBase degree ≤ A*copies ∧
    baseMass degree (seedBoxCapacity n r q depth degree) H copies dB ≤ A*copies*(1+H+dB) := by
  intro A H
  have hk : seedBoxCapacity n r q depth degree ≤ (11+2*degree)*H := seedBoxCapacity_le ..
  let B := seedPublicBase degree+12
  have hB : B ≤ B*copies := Nat.le_mul_of_pos_right _ hc
  have hK : 810487*seedBoxCapacity n r q depth degree ≤ copies*(810487*((11+2*degree)*H)) :=
    (Nat.mul_le_mul_left 810487 hk).trans (Nat.le_mul_of_pos_left _ hc)
  have hw := Nat.mul_le_mul_left copies (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) dB) ((2*degree+1)*H))
  have hA : seedPublicBase degree ≤ A := by dsimp only [A]; omega
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  change B+810487*seedBoxCapacity n r q depth degree+copies*(2*seedBoxCapacity n r q depth degree+dB+(2*degree+1)*H) ≤ _
  apply (Nat.add_le_add (Nat.add_le_add hB hK) hw).trans
  let D := 810489*(11+2*degree)+(2*degree+1)
  have hBD : B ≤ A := by dsimp only [A,B]; omega
  have hDA : D ≤ A := by dsimp only [D,A]; omega
  have h1 : 1 ≤ A := by dsimp only [A]; omega
  calc
    _ = copies*(B+D*H+1*dB) := by dsimp only [D]; ring
    _ ≤ copies*(A+A*H+A*dB) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hBD
      (Nat.mul_le_mul_right _ hDA)) (Nat.mul_le_mul_right _ h1))
    _ = A*copies*(1+H+dB) := by ring

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
open private seedDegree from OAI.Fused.W0026b

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedBaseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)

local notation "site" => W.seedBorn position code siteID edgeID portID channelID groupID

set_option maxHeartbeats 1800000 in
/-- The genuine private birth program pays the fixed public row count and
the complete one-copy static and repeated dynamic cost on its original tile. -/
theorem seedBirth_metrics (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    (site c copies).publicNodes ≤ 1036*(2*deg+2) ∧
    (site c copies).staticNodes ≤ 1036*(2*deg+2)+12+810487*K₀ ∧
    (site c copies).expandedLoad ≤ copies*(2*K₀) := by
  let fine := W.routedFine position
  let b := W.seedStored position code siteID edgeID portID channelID groupID c
  let stride := bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀
  let N := W.seedGrouped position
  let factors := fun v : {v : fine.Site // cell position W.route v=c} => W.routedRules position (sidecarReport code) v.val
  have hroom := W.seedBorn_room position c
  have hcount : Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+1 := by
    have hinc : Fintype.card (Incident N c) ≤ 2*deg := GridPadding.cayley_ends (step q (depth+2)) c
    let eqv : Attached N c ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨by
      intro x y _
      apply Subtype.ext
      exact order.injective (x.property.trans y.property.symm),fun _ => ⟨⟨order.symm c,order.apply_symm_apply _⟩,rfl⟩⟩
    have hport : Fintype.card (Attached N c) = 1 := (Fintype.card_congr eqv).trans Fintype.card_unique
    change Fintype.card (Incident N c ⊕ Attached N c) ≤ _
    rw [Fintype.card_sum,hport]
    exact Nat.add_le_add_right hinc 1
  have hlen : b.length ≤ K₀ := (stored_length_le fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀
    (W.seed_stride_le position c)).trans hroom
  have hh := born_charges fine (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c factors (3*S₀) S₀ copies
    (W.seed_stride_le position c) (seedDegree W position)
  have hm := hh.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 1)
  have hs := hh.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hroom) 5)
  have bound := BottomRepeat.bornWith_static_charge N channelID groupID c copies (3*S₀) stride b K₀ hm hs
  have pub := BottomRepeat.bornWith_publicNodes N channelID groupID c copies (3*S₀) stride b
  have row : 1+Fintype.card (BottomRepeat.Row N c) ≤ 2*deg+2 := by omega
  refine ⟨pub.trans (Nat.mul_le_mul_left _ row),bound.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ row) _) _),?_⟩
  exact BottomRepeat.bornWith_expandedLoad N channelID groupID c copies (3*S₀) stride b K₀
    ((Nat.le_add_left _ _).trans hroom) hlen

variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

/-- The two physical accounting modes share the true birth program. The
sparse account omits delivered private tables, while the expanded one
charges every factor, sweep, work lane, visit and padded private bit. -/
noncomputable def seedFields (expanded : Bool) : RecordData N₀ :=
  ⟨fun v => if expanded then (site v copies).staticNodes else (site v copies).publicNodes,
    fun v => (site v copies).expandedLoad + copies*dB⟩

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

/-- Both local bounds at the original physical tile of each verifier birth
program. All unused channel positions have their true declared widths. -/
theorem seedFields_cell (c : Fin q → Deck (depth+2)) :
    1+localRecords N₀ false (fields false).prior (fields false).payload (fun v => v=c) ≤ seedPublicBase deg ∧
    1+localRecords N₀ true (fields true).prior (fields true).payload (fun v => v=c) ≤ baseMass deg K₀ H₀ copies dB := by
  have hm := W.seedBirth_metrics position code siteID edgeID portID channelID groupID c copies
  rw [seed_localRecords G q depth order position copies false,seed_localRecords G q depth order position copies true]
  simp only [seedFields,boxCost,recordCost,Bool.false_eq_true,ite_false,ite_true,add_zero]
  refine ⟨?_,?_⟩
  · dsimp only [seedPublicBase]
    omega
  · have hg := Nat.mul_le_mul_left copies (seed_capacity_le n r q depth).1
    have bound := Nat.add_le_add hm.2.1 hm.2.2
    dsimp only [baseMass,seedPublicBase]
    nlinarith only [bound,hg]

/-- The original route bank, using any integral lifts of the same numbered
tiles, satisfies the exact sparse and expanded geometric input caps. -/
theorem seedFields_siteCap {K : Type*} (table : (N₀).Tables K) {I : Type} [Fintype I] {L : ℝ}
    (route : SiteRoutes (Pack.mk N₀ table) I (depth+1) L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (depth+2)))
    (origins : ∀ v, reduceMove (depth+1) (route.origin v) = coord v) :
    SiteCap route (fields false) false (seedPublicBase deg) ∧
      SiteCap route (fields true) true (baseMass deg K₀ H₀ copies dB) := by
  have test (c : I → Deck (depth+2)) : (fun v => reduceMove (depth+1) (route.origin v) = c) =
      (fun v => v=coord.symm c) := by
    funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
  constructor
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
  · intro c; rw [test c]
    exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedSelectedCaps
section
/-!
# The two final cell thresholds for the actual initialized grid

The numeric bounds already include the full native birth table and the
length of its opaque bit payload. They apply simultaneously to every
processor count in the allowed range and every chosen initial cover level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter

/-- Both final thresholds and the input threshold with the published base
budgets substituted. The integral one-plus local-record counts are what
the geometric record recurrence propagates. -/
theorem eventually_seed_actual_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q headerFactor : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let degree := Fintype.card (Direction q)
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let B := baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ width n (1/100) ∧
        7*(C^T*B) ≤ width n (1/5) ∧ B ≤ width n (1/5) := by
  let deg := Fintype.card (Direction q)
  let A := seedPublicBase deg + 12 + 810489*(11+2*deg)+(2*deg+1)+1
  obtain ⟨ω,hω,h⟩ := eventually_seed_sewn_caps hα hα' hτ ht hfan hc fanGrowth growth q deg headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  intro r hr hm depth hd degree H cap dB b T B
  have hpos : 0 < b := by
    change 1 ≤ ⌊(n:ℝ)^α⌋₊
    exact Nat.le_floor (by simpa using (Real.one_le_rpow (by exact_mod_cast hn1) hα.le))
  obtain ⟨hp,he⟩ := baseMass_scale n r q depth degree b dB hpos
  exact hn r hr hm depth hd _ _ hp he

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedInstalledCaps
section
/-! # Transport of the real birth fields to an installed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedInstallDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "H₀" => seedChannelWidth n r q depth
local notation "deg" => Fintype.card (Direction q)
local notation "K₀" => seedBoxCapacity n r q depth deg

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)


variable (copies dB : ℕ)
local notation "N₀" => seedBundle G q depth order position copies

local notation "fields" => W.seedFields position code siteID edgeID portID channelID groupID copies dB

variable {K : Type*} {p : Pack D (Fin (GridHosts.tileCount q depth)) (fun _ => copies*GridHosts.inputBlockWidth r n q depth) K}

/-- The true initialized fields on a pack whose installed physical layout is
the published grouped wired grid. -/
noncomputable def installedSeedFields (installed : p.layout = N₀) (expanded : Bool) : RecordData p.layout :=
  cast (congrArg RecordData installed.symm) (fields expanded)

/-- A stored input may use any equivalent numbering of the chosen deck
coordinates. Transport the real private birth fields to this physical
layout before propagating the geometric caps. -/
theorem installedSeed_cap {I : Type} [Fintype I] {lev : ℕ} {L : ℝ}
    (installed : p.layout = N₀) (route : SiteRoutes p I lev L)
    (coord : (Fin q → Deck (depth+2)) ≃ (I → Deck (lev+1)))
    (origins : ∀ v, reduceMove lev (route.origin v) = coord (cast (congrArg Crossing.Network.Site installed) v)) :
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed false)
      false (seedPublicBase deg) ∧
    SiteCap route (W.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed true)
      true (baseMass deg K₀ H₀ copies dB) := by
  cases p with
  | mk layout table =>
    change layout = N₀ at installed
    subst layout
    have test (c : I → Deck (lev+1)) :
        (fun v => reduceMove lev (route.origin v) = c) = (fun v => v=coord.symm c) := by
      funext v; rw [origins]; exact propext coord.eq_symm_apply.symm
    constructor
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).1
    · intro c; rw [test c]
      exact (W.seedFields_cell position code siteID edgeID portID channelID groupID copies dB _).2

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkRound
section
/-! # Arithmetic widths of the actual selected sewing step

The previous full extents are the work fields of retained sites. Origin,
terminal and paid sites instead receive the intrinsic work of their accepted
histogram. The same fixed circuit works for every physical stage and every
selected branch in its rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open InheritedProfile BankJoint ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s n ne np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
variable (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
variable (oldID : p.layout.Site ↪ Fin s)
local notation3 "G₀" => (output e p bin perm positive first q).layout
variable (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

local notation3 "installed" => roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
  edgeID portID old cuts

/-- For every physical site, its program's literal work prefix is exactly the
routed previous extent or the template work computed from this histogram. -/
theorem installed_work (v : (G₀).Site) : (installed v).work =
    Sum.elim (fun t => (old t).size) (fun z => intrinsicWork e (blocks p.layout bin perm m z.1) (q z.1).val z.2) v := by
  rcases v with t | ⟨a,⟨⟩ | t | ⟨i,t⟩⟩
  · rfl
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inl ())).symm
  · exact (work_profile e _ _ (profileCounts_total e _ q a) (.inr t)).symm
  · exact (PaidSite.raw_work e i t _ _).symm

variable {σ : Type*} [Fintype σ] (prev : Frame σ (Fin s × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))

/-- Construct the actual work table using only the previous extent words and
the current matched/profile count words. The gates precede every choice of
physical pack, saved histogram, cut ordering and installed site program. -/
theorem exists_round :
    ∃ f : Frame σ (Fin (siteCapacity e s n) × Fin w),
      f.size ≤ prev.size + counts.size + 2 + Fintype.card A * birthNodes e * (100*(w+1)^2) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
        (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
        (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ) (oldID : p.layout.Site ↪ Fin s)
        {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
        (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (x : σ → Bool),
        let state := roundSites e p bin perm positive first q binName position (siteRows e p oldID seed)
          edgeID portID old cuts
        Covers oldID (fun v => (old v).size) prev x →
        (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
        (∀ v, (state v).size < 2^w) → Covers (siteRows e p oldID seed) (fun v => (state v).work) f x := by
  obtain ⟨born,hs,hborn⟩ := exists_birth e counts
  refine ⟨route e seed prev born,?_,?_⟩
  · have h := route_size e seed prev born
    omega
  · intro P _ bits p bin perm positive first q binName position oldID ne np edgeID portID old cuts x state hp hc room
    let newWork (a : A) (v : TemplateSite e) := intrinsicWork e (blocks p.layout bin perm m a) (q a).val v
    have hwork (v) : (state v).work = Sum.elim (fun t => (old t).size) (fun z => newWork z.1 z.2) v :=
      installed_work e seed p bin perm positive first q binName position oldID edgeID portID old cuts v
    have hnew (a : A) (v : TemplateSite e) : value (fun j => born.eval x ((a,v),j)) = newWork a v := by
      have h := hborn x a v
      dsimp only [Function.comp_def] at h
      simp only [hc,Option.elim_none,Option.elim_some] at h
      apply h
      have hwork' := hwork (.inr ⟨a,v⟩)
      change (state (.inr ⟨a,v⟩)).work = newWork a v at hwork'
      exact hwork'.symm.trans_lt ((Nat.le_add_right _ _).trans_lt (room (.inr ⟨a,v⟩)))
    exact (funext hwork).symm ▸ route_covers e seed prev born p oldID x (fun t => (old t).size) newWork hp hnew

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end
