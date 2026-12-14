-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0032
import OAI.Fused.W0031
import OAI.Fused.W0011
import OAI.Fused.W0039
import OAI.Fused.B0378x0
import OAI.Fused.B0370x0
import OAI.Fused.W0006
import OAI.Fused.B0341
import OAI.Fused.B0390x1
import OAI.Fused.W0041
import OAI.Fused.B0353x0
import OAI.Fused.B0297x0
import OAI.Fused.B0279x8
import OAI.Fused.W0037
import OAI.Fused.W0017
import OAI.Fused.W0029

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenBoot
section
/-! # The signed profile and the native private placement supply the open-suffix frame

The primary team and cell counts are ordinary packet operands. The actual
reference extension supplies the live, bundle, control and cell-bank fields.
The native demand publication preserves these words and the two physical sort
banks while populating its own seven-word directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA Evaluator Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM
open TeamContraction ProcessorSlots

variable {w d : ℕ}

/-- Recover every frame operand of the two directory writers from a genuine
selected-profile boot return with the pinned scalar bank and signed reference. -/
theorem BootResidence.open_fields (t : SignedTaskArena.Layout) (a : StartupArena) (team : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d) (D : Directory.Layout) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw subtotal fresh profile gates outputs width off ell : ℕ)
    (teams : D.teams=a.teams)
    (selected : p.extension = signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val
      subtotal fresh profile gates outputs width off ell) {f : BroadcastFrame} {A : AdviceLayout}
    {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w} {initial after : Memory w}
    {k b : ℕ} {g : Fin k → Bool} :
    let B := a.operands team slot p
    let args := core (withDemandBase (t.routeBank a.frame other) a.next) origin t.cube.cables t.cube.cells
    let pub := B.bank args
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F:=F) a team slot p f A pub mac bits initial bank g after →
      t.OpenRoom a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (2^b) w →
      t.OpenFields team.val a.frame table.ends control table.livePairs (D.teams*D.sites) D.entries (readings after) := by
  intro B args pub table control fits F path room
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  have fp : (pub 0).val=a.frame := B.frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames a team slot p (Pins.extendGuess g) fp boot resident
  rw [fp] at ordinary extended
  have val (i : Fin 31) : readings after (a.frame+i.val)=(pub (Fin.ofNat 32 (i.val+1))).val :=
    congrArg Fin.val (ordinary i)
  have ext (i : Fin 81) : readings after (a.frame+(31+i.val)) =
      (signedProfileExtension t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile
        gates outputs width off ell i).val := by
    rw [←Nat.add_assoc,readings,extended,selected]
  have teamFit : a.teams < 2^w := fits B.layout.teams (by simp [PacketOperands.values])
  have teamBound := team.isLt.trans teamFit
  have ⟨_,host,pre⟩ := t.open_table_order
  have controlFit := room.bundle_fit.controlEnd
  change control+21 < 2^w at controlFit
  have top := room.top
  have post : t.before.start ≤ t.before.limit := by rw [DiagonalTallyAllocation.BeforeTasks.footprint]; omega
  have hdir : t.cube.hostDirectory < 2^w := by omega
  have cells : t.cube.cells < 2^w := by omega
  have sizes := room.markers
  have endSort := room.bundle_fit.rankEnd
  have entries : D.entries < 2^w := by omega
  have offBound : table.ends < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveBound : table.livePairs < 2^w := by dsimp [table,control,controlsBase,bases] at controlFit ⊢; omega
  have liveFit : D.teams*D.sites ≤ control := by dsimp [control,controlsBase,bases]; omega
  have positive : 1 ≤ D.teams := by rw [teams]; have := team.isLt; omega
  have sites : D.sites < 2^w := by
    have h := Nat.mul_le_mul_right D.sites positive
    rw [Nat.one_mul] at h; omega
  have cables : t.cube.cables < 2^w := by dsimp [control,controlsBase,bases] at controlFit; omega
  have proc : readings after a.frame=team.val := by
    have e := val 0
    exact e.trans (Nat.mod_eq_of_lt teamBound)
  have nr : readings after (a.frame+1)=D.teams :=
    (val 1).trans ((Nat.mod_eq_of_lt teamFit).trans teams.symm)
  have c72 := ext 41
  rw [signedProfileExtension_taskWord t old D origin t.cube.cables t.cube.cells raw team.val subtotal fresh profile gates outputs width off ell 41 (by decide)] at c72
  refine ⟨proc,(val 15).trans (Nat.mod_eq_of_lt cells),(ext 35).trans (Nat.mod_eq_of_lt entries),
    c72.trans (signed_hostWord t old raw team.val subtotal hdir),
    (ext 56).trans (Nat.mod_eq_of_lt offBound),(val 7).trans (Nat.mod_eq_of_lt cables),
    (ext 34).trans (Nat.mod_eq_of_lt liveBound),?_,(ext 61).trans (Nat.mod_eq_of_lt (by omega : control < 2^w))⟩
  rw [nr,show readings after (a.frame+67)=D.sites from (ext 36).trans (Nat.mod_eq_of_lt sites)]

/-- Both parts of the emitted literal control vector are read from the same
geometry return, before the private placement and directory stores. -/
theorem profile_open_controlWords {S Z : Type*} [Fintype S] [Fintype Z]
    {s edges n cells e k b J ports o origin : ℕ} (t : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 37, t.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells e k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin J → Fin s) (live : Fin ports → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (GeometryFrameEncoding.Outputs o b))
    (source : VerifierNetwork.Frame Z S) (input : Z → Bool) (width : b ≤ w) (profile : Memory w) :
    let vector := allTaskControls t b fits
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    (∀ i, readings profile (origin+i.val)=ParseBatchSort.value (fun j =>
      (controlEmitter F hk old live (withControls tail rest) source head).eval input (i,j))) →
    ∀ i : Fin 37, readings profile (controlsBase origin edges cells J ports+i.val)=t.controls i.val := by
  intro vector head tail output
  obtain ⟨primary,extra,_⟩ := sparse_argument_controls F hk old live rest source head tail input origin profile width output
  refine Fin.addCases (m:=28) (n:=9) (fun i => primary i) (fun j => ?_)
  have h : readings profile (controlsBase origin edges cells J ports+28+j.val)=t.controls (28+j.val) := extra j
  simpa only [Fin.val_natAdd,Nat.add_assoc] using h

/-- The stable marker certificate and signed directory fields survive the real
private-prefix stores and publication of the demand records before the geometry. -/
theorem open_directory_published {t : SignedTaskArena.Layout} {D : Directory.Layout} {frame origin next gap team b : ℕ}
    {m placed : Memory w} (pp lp : ℕ → ℕ × ℕ)
    (owner : Fin D.entries → Fin t.cube.cells) (header : Fin D.entries → BottomReports.BundleHeader)
    (rect : t.cube.cells+6*D.entries+t.cube.cells ≤ 2^b)
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings m) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) :
    let control := controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
    let table := bases origin t.cube.cables t.cube.cells D.entries
    let fields := t.OpenFields team frame table.ends control table.livePairs (D.teams*D.sites) D.entries
    let published := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    fields (readings m) → (∀ i : Fin 37, readings m (control+i.val)=t.controls i.val) →
      BottomReports.BundleSort.SectionSpec rect owner header (readings m) t.p.bundlePayload → control ≤ t.p.bundlePayload →
      fields published ∧ (∀ i : Fin 37, published (control+i.val)=t.controls i.val) ∧
      BottomReports.BundleSort.SectionSpec rect owner header published t.p.bundlePayload := by
  intro control table fields published frameOk controls sort payload
  have row := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have geometry (addr : ℕ) (hi : control ≤ addr) : published addr=readings m addr := by
    have eq : addr=control+(addr-control) := by omega
    rw [eq]
    exact congrArg Fin.val (directoryPublished_control (live:=D.teams*D.sites) (D.directory pp lp)
      place low (by omega) (addr-control))
  refine ⟨frameOk.transfer t (fun i hi => ?_),fun i => (geometry _ (Nat.le_add_right ..)).trans (controls i),
    sort.transfer (fun addr lo _ => geometry _ (payload.trans lo))⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  exact congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega) _ (by omega) (by omega))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenPlacement
section
/-! # Original bundle slots at the actual pre-writer native directory return

The grouped allocator's scheduled input and physical cell directory recover
the same six bundle words as the real RAM returned after both native directory
programs. Private placement pairs live below the secondary header and survive
the positive-width demand publication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Packing BottomReports RoutingOutputs DiagonalTallyAllocation

variable {ar : CubeArena.Layout} {W frame origin next gap R : ℕ} {D : Directory.Layout}
variable (axis : Fin (ar.n+1)) (pp lp : ℕ → ℕ × ℕ)
variable {profile placed : Memory W} {entry input : ℕ → ℕ}

local notation "ctrl" => controlsBase origin ar.cables ar.cells D.entries (D.teams*D.sites)
local notation "l" => privateLayout frame origin ar.cables ar.cells D.entries D.description gap
local notation "banks" => ar.cellWriter frame ctrl axis
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The actual checked schedule supplies the two private words consulted by
each source header and the installed bank pointer of its true owner. The
result identifies every six-word header with the final physical memory. -/
theorem NativeEntry.open_placement {bits : ℕ} (native : NativeEntry ar frame ctrl axis R input pubMem entry)
    (place : (l).Image (readings profile) D.entries (readings placed))
    (fit : (l).Fits bits (readings profile)) (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (controlEnd : ctrl+37 ≤ ar.header.header) :
    (l).raw+2*D.entries ≤ (banks).dest ∧
    ∃ scheduled, (∀ i : Fin D.entries, scheduled ((l).raw+2*i.val)=readings placed ((l).raw+2*i.val) ∧
      scheduled ((l).raw+2*i.val+1)=readings placed ((l).raw+2*i.val+1)) ∧
      ∀ i : Fin D.entries, ∀ copies base fine incoming cap,
        rawHeader ((banks).written scheduled ar.cells) (l).raw ar.hostDirectory i.val copies base fine incoming cap =
          rawHeader entry (l).raw ar.hostDirectory i.val copies base fine incoming cap := by
  obtain ⟨scheduled,_,img⟩ := native.image
  have head := ar.writer_order
  have group := ar.group_order
  have before : (l).raw+2*D.entries ≤ ctrl := by dsimp only [privateLayout,controlsBase,bases]; omega
  have start : origin ≤ (l).raw := by dsimp only [privateLayout,bases]; omega
  have hdr : ar.header.header ≤ (banks).dest := by
    change ar.header.header ≤ ar.hostDirectory
    omega
  have cap := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have atPlaced (a : ℕ) (lo : origin ≤ a) (hi : a<ar.header.header) : entry a=readings placed a :=
    (native.low a hi).trans (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
      (by omega) (.inr (by omega))))
  have clear (i : Fin D.entries) (j : ℕ) (hj : j<2) :
      scheduled ((l).raw+2*i.val+j) = readings placed ((l).raw+2*i.val+j) := by
    have h := i.isLt
    have bounds : (l).raw+2*i.val+j < ar.header.header := by omega
    exact (img.beforeHeader _ bounds).symm.trans (atPlaced _ (by omega) bounds)
  refine ⟨before.trans ((by omega : ctrl ≤ ar.header.header).trans hdr),scheduled,
    fun i => ⟨clear i 0 (by decide),clear i 1 (by decide)⟩,?_⟩
  intro i copies base fine incoming capWords
  let c := (l).owner (readings profile) i.val
  have owner := place.owner_eq fit i.isLt
  have count : c<ar.cells := fit.owners i.val i.isLt
  let actual := (banks).written scheduled ar.cells
  have same (j : ℕ) (hj : j<2) : actual ((l).raw+2*i.val+j)=entry ((l).raw+2*i.val+j) := by
    have h := i.isLt
    have e : (l).raw+2*i.val+j<ar.header.header := by omega
    exact ((banks).written_outside scheduled ar.cells _ (.inl (e.trans_le hdr))).trans (img.beforeHeader _ e).symm
  have raw : entry ((l).raw+2*i.val) = c :=
    (atPlaced _ (by omega) (by have := i.isLt; omega)).trans owner
  have ptr : actual (ar.hostDirectory+2*c+1)=entry (ar.hostDirectory+2*c+1) := by
    have cell := ((banks).written_at scheduled count).2
    apply cell.trans
    rw [Nat.mul_comm 2 c]
    exact (img.hostRows c count).2.symm
  change rawHeader actual _ _ _ _ _ _ _ _ = _
  have first : actual ((l).raw+2*i.val)=entry ((l).raw+2*i.val) := same 0 (by decide)
  simp only [rawHeader,first,same 1 (by decide),raw,ptr]

/-- Signed geometry words encode the absolute receiving base and bundle site.
The fit of control 11 alone bounds the complete cube reservation, including
the bank end, in the geometry output width. -/
theorem signed_cellWriter_fit (t : SignedTaskArena.Layout) (axis : Fin (t.cube.n+1)) {bits frame control : ℕ}
    (positive : 0 < t.cube.header.d) (low : frame+112 ≤ t.cube.header.header)
    (ctl : control+37 ≤ t.cube.header.header) (fit : t.controls 11 < 2^bits) :
    (t.cube.cellWriter frame control axis).Fits bits := by
  have deck : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have after := t.constants_le_before
  have four : t.before.start ≤ t.before.four := by
    dsimp only [BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  change t.before.four < 2^bits at fit
  exact t.cube.cellWriter_fits frame control axis positive low (by omega) (deck.trans (after.trans four) |>.trans_lt fit)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenProfile
section
/-! # Original signed bundle headers and controls at the native data-writer entry

The signed geometry output gives both marked sort banks. The physical placement
of the private originals and the native receiving-bank writer give the actual
six fields of each header at data-writer entry. The emitter's controls, sort
and required frame fields all survive into that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM VerifierNetwork GeometryFrameEncoding ParseBatchSort Packing PackedHistoryCircuit
open BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {W r s n d k bits b q o frame origin next gap team R : ℕ}
variable {P : Type} [Fintype P] {len : P → ℕ} {N M : Network r P len}
variable (t : SignedTaskArena.Layout) (D : Directory.Layout) (axis : Fin (t.cube.n+1))
variable (pp lp : ℕ → ℕ × ℕ) (retain : Retains N M) (cell : M.Site → Fin t.cube.cells)
variable (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin n)
variable (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (F : Fields s t.cube.cables n t.cube.cells d k bits (S ⊕ Bool)) (hk : k ≤ bits)
variable (shape : Fin D.entries → Shape) (valid : Frame (S ⊕ Bool) Unit)
variable (first : Frame (S ⊕ Bool) (Fin q × Fin bits)) (rest : Frame (S ⊕ Bool) (Outputs o bits))
variable (sewn : Frame Z S) (input : Z → Bool) (profile placed : Memory W) (entry : ℕ → ℕ)

local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "tables" => bases origin t.cube.cables t.cube.cells D.entries
local notation "l" => privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap
local notation "banks" => t.cube.cellWriter frame ctrl axis
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- All three pre-writer sources on the genuine checked-group return, with
the absolute bundle fields read from the returned physical RAM. The global
signed frame can be supplied by the chosen-profile boot and the output bounds
by the signed arena's length ceiling. -/
theorem NativeEntry.open_sources_of_profile {inputMem : ℕ → ℕ}
    (native : NativeEntry t.cube frame ctrl axis R inputMem pubMem entry)
    (room : t.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^b) W)
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (payload : t.p.bundlePayload=ctrl+37+q) (rank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (fitControls : ∀ i : Fin 37, t.controls i.val < 2^bits)
    (frameWords : t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings profile))
    (place : (l).Image (readings profile) D.entries (readings placed))
    (positive : 0<t.cube.header.d) (word : bits ≤ W) (keysFit : t.cube.cells < 2^k)
    (descFit : D.description < 2^bits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^bits)
    (copies : ∀ i, (shape i).copies < 2^bits)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^bits)
    (codes : ∀ c, (F.cells c).val=c.val)
    (cellFit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^bits)
    (capacity : ∀ c, suppliedSize M cell c+gap+Directory.DataSlabs.size (cell ∘ retain.site ∘ original)
      (fun _ => D.description) c ≤ t.cube.cellStride) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let header := fun i => geometryHeader retain siteID F (x:=x) (l) entry t.cube.hostDirectory original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let vector := allTaskControls t bits fitControls
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    let headers := withHeaderBanks (banks) F b old D.description gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls tail suffix) sewn head
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries entry ∧ (∀ i : Fin 37, entry (ctrl+i.val)=t.controls i.val) ∧
        SectionSpec room.markers (cell ∘ host) header entry t.p.bundlePayload := by
  intro x host old header vector head tail headers suffix emit net words
  have bound := room.controlEnd
  have start : origin ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have firstWord : frame+112 ≤ t.cube.header.header := by omega
  have fitBanks := signed_cellWriter_fit t axis positive firstWord bound (fitControls 11)
  have fitWord : t.before.four < 2^bits := fitControls 11
  have before : t.before.start ≤ t.before.four := by
    dsimp only [DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
      DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
      DiagonalTallyAllocation.BeforeTasks.tailWidths]; omega
  have headerFit := (t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt fitWord
  have liveEnd : (tables).livePairs ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have geo := (profile_headerBanks (banks) F hk old (portID ∘ live) D.description gap shape valid first rest sewn
    head tail input origin profile word words).1
  have loc := frameWords.controlWord
  have layoutFit := geo.privateFit_of_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap (by omega) (by rw [loc]; omega) (by omega) (fitControls 10) capacity
  obtain ⟨separate,scheduled,keep,same⟩ := native.open_placement axis pp lp place layoutFit low reserve bound
  have positioned : 2^b ≤ 2^bits := by have := room.payloadEnd; omega
  have fitsCell c := (geo.private_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap c).trans_le (capacity c)
  have h := profile_header_sections (banks) F hk D.description gap shape valid first rest sewn head tail input
    origin profile word retain cell aux siteID edgeID portID original live frame (readings placed) scheduled
    room.markers keysFit positioned fitBanks descFit scanFit copies stride codes cellFit net place layoutFit
    keep (.inl separate) fitsCell words
  have originalSort : SectionSpec room.markers (cell ∘ host) header (readings profile) t.p.bundlePayload := by
    rw [payload]
    apply Eq.mp _ h
    congr 1
    funext i
    exact same i _ _ _ _ _
  have ctl := profile_open_controlWords t fitControls F hk old (portID ∘ live) suffix sewn input word profile words
  obtain ⟨f,actual,sort⟩ := open_directory_published pp lp (cell ∘ host) header room.markers place low reserve
    frameWords ctl originalSort (by omega)
  refine ⟨f.transfer t (fun i hi => native.low _ (by simp at hi; omega)),fun i => ?_,
    sort.transfer (fun a _ hi => native.low a (by have := room.rankEnd; omega))⟩
  · exact (native.low _ (by have := i.isLt; omega)).trans (actual i)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReportPublishedWidths
section
/-! # Physical canonical widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical

variable {dim sites cables ports cells cellBits lenBits bits w frame origin next gap : ℕ}
variable {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
variable (cell : N.Site → Fin cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports)
variable (F : Fields sites cables ports cells cellBits lenBits bits σ) {x : σ → Bool}
variable (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local notation "tables" => bases origin cables cells D.entries
local notation "plan" => privateLayout frame origin cables cells D.entries D.description gap

/-- Private placement and demand publication preserve the entire cable
geometry and canonical-width prefix, including every occupied and unused row. -/
theorem published_geometry {D : Directory.Layout} {frame origin cables cells next gap : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (start : origin ≤ a) (stop : a < (bases origin cables cells D.entries).counters) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  dsimp only [bases] at stop
  have old := place.outside a (fun j _ => by dsimp only [privateLayout,bases]; omega)
    (Or.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans old

/-- Publishing the sparse demand directory preserves the native canonical
supplied widths. Each width is the original network's true sum of supplied
bits at this cell, also for a cell with no incoming data. -/
theorem Image.published_supplied
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (plan).Image (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp))
      ((tables).ends+2*cables+c.val)=suppliedSize N cell c := by
  have orig := (image.placed N cell aux siteID edgeID portID F net codes fits original live origin (readings profile)).2.1 c
  let a := (tables).ends+2*cables+c.val
  have hi := c.isLt
  have addr : a=(tables).supplied+c.val := by dsimp only [a,bases]; rw [Nat.mul_comm cables 2]
  exact (published_geometry pp lp place low reserve a (by dsimp only [a,bases]; omega)
    (by dsimp only [a,bases]; omega)).trans (addr ▸ orig)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenControlSources
section
/-! # Reading the physical control and sort operands appended to the frozen terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM VerifierNetwork GeometryFrameEncoding ParseBatchSort Packing PackedHistoryCircuit
open CellPacketGeometry BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {Z : Type*} [Fintype Z] {W r s n d k bits b frame origin next gap team R : ℕ}
variable {P : Type} [Fintype P] {len : P → ℕ} {N M : Network r P len}
variable (t : SignedTaskArena.Layout) (D : Directory.Layout) (axis : Fin (t.cube.n+1))
variable (pp lp : ℕ → ℕ × ℕ) (retain : Retains N M) (cell : M.Site → Fin t.cube.cells)
variable (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin n)
variable (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (F : Fields s t.cube.cables n t.cube.cells d k bits Z) (x : Z → Bool)
variable (shape : Fin D.entries → Shape) (valid : Frame Z Unit)
variable (profile placed : Memory W) (entry : ℕ → ℕ)

local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "tables" => bases origin t.cube.cables t.cube.cells D.entries
local notation "l" => privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap
local notation "banks" => t.cube.cellWriter frame ctrl axis
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The signed geometry producer may append its two pre-sorted bundle banks
after the complete cell packet. Their actual emitted words, together with the
routing image and the 37 controls on that same profile run, determine all
original absolute slot and incidence fields in the post-directory RAM. -/
theorem NativeEntry.open_sources_of_frozen_words {inputMem : ℕ → ℕ}
    (native : NativeEntry t.cube frame ctrl axis R inputMem pubMem entry)
    (room : t.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^b) W)
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (payload : ctrl ≤ t.p.bundlePayload) (rank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (fitControls : ∀ i : Fin 37, t.controls i.val < 2^bits)
    (frameWords : t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings profile))
    (place : (l).Image (readings profile) D.entries (readings placed))
    (positive : 0<t.cube.header.d) (keysFit : t.cube.cells < 2^k)
    (descFit : D.description < 2^bits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^bits)
    (copies : ∀ i, (shape i).copies < 2^bits)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^bits)
    (codes : ∀ c, (F.cells c).val=c.val)
    (cellFit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^bits)
    (capacity : ∀ c, suppliedSize M cell c+gap+Directory.DataSlabs.size (cell ∘ retain.site ∘ original)
      (fun _ => D.description) c ≤ t.cube.cellStride) :
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let header := fun i => geometryHeader retain siteID F (x:=x) (l) entry t.cube.hostDirectory original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let up := geometryHeaders F old D.description (bankConfig (banks) gap valid) shape
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    Image F old (portID ∘ live) x origin (readings profile) →
    (∀ j : Fin 37, readings profile (ctrl+j.val)=t.controls j.val) →
    (∀ j : Fin (2^b+2^b), readings profile (t.p.bundlePayload+j.val) =
      value (fun h => (geometry (source t.cube.cells b up)).eval x (.inl (j,h)))) →
      t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries entry ∧ (∀ i : Fin 37, entry (ctrl+i.val)=t.controls i.val) ∧
        SectionSpec room.markers (cell ∘ host) header entry t.p.bundlePayload := by
  intro host old header up net geo ctl sorted
  have bound := room.controlEnd
  have start : origin ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have firstWord : frame+112 ≤ t.cube.header.header := by omega
  have fitBanks := signed_cellWriter_fit t axis positive firstWord bound (fitControls 11)
  have fitWord : t.before.four < 2^bits := fitControls 11
  have before : t.before.start ≤ t.before.four := by
    dsimp only [DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
      DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
      DiagonalTallyAllocation.BeforeTasks.tailWidths]; omega
  have headerFit := (t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt fitWord
  have liveEnd : (tables).livePairs ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have loc := frameWords.controlWord
  have layoutFit := geo.privateFit_of_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap (by omega) (by rw [loc]; omega) (by omega) (fitControls 10) capacity
  obtain ⟨separate,scheduled,keep,same⟩ := native.open_placement axis pp lp place layoutFit low reserve bound
  have positioned : 2^b ≤ 2^bits := by have := room.payloadEnd; omega
  have fitsCell c := (geo.private_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap c).trans_le (capacity c)
  let after := (banks).written scheduled t.cube.cells
  let publishedHeader := fun i => geometryHeader retain siteID F (x:=x) (l) after (banks).dest original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
  have placedSort : SectionSpec room.markers (cell ∘ host) publishedHeader (readings profile) t.p.bundlePayload := by
    refine SectionSpec.of_cellBanks retain (banks) cell aux siteID edgeID portID F net codes cellFit frame origin
      D.description gap original live valid shape (readings profile) (readings placed) scheduled (readings profile)
      t.p.bundlePayload room.markers keysFit positioned
      (fun c => bankConfig_fits (banks) fitBanks gap (by change gap ≤ t.cube.cellStride; have h := capacity c; omega) c)
      descFit scanFit copies stride geo place layoutFit keep (.inl separate) ?_ sorted
    intro i
    exact bankHeader_fits (banks) (l) fitBanks (readings profile) (readings placed) scheduled layoutFit rfl place
      keep (.inl separate) fitsCell i _ _ _ _ _
  have originalSort : SectionSpec room.markers (cell ∘ host) header (readings profile) t.p.bundlePayload := by
    apply Eq.mp _ placedSort
    congr 1
    funext i
    exact same i _ _ _ _ _
  obtain ⟨f,actual,sort⟩ := open_directory_published pp lp (cell ∘ host) header room.markers place low reserve
    frameWords ctl originalSort (by omega)
  refine ⟨f.transfer t (fun i hi => native.low _ (by simp at hi; omega)),fun i => ?_,
    sort.transfer (fun a _ hi => native.low a (by have := room.rankEnd; omega))⟩
  · exact (native.low _ (by have := i.isLt; omega)).trans (actual i)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportPublishedExtent
section
/-! # The two report widths after private placement and demand publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

/-- The complete tail after the private placement pairs survives the two
native writers. This includes every live pair, every private cell extent and
the word that points to the original site inside that cell. -/
theorem published_after_private_pairs {D : Directory.Layout} {frame origin cables cells next gap w : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (a : ℕ) (above : (bases origin cables cells D.entries).livePairs ≤ a) :
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  dsimp only [bases] at above
  have packed := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  have h := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inr (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame next (D.directory pp lp) a
    (by omega) (.inr (by omega)))).trans h

/-- The first appended column at a cell retains its entire private extent. -/
theorem published_private_extent {D : Directory.Layout} {frame origin cables cells next gap w ports : ℕ}
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin) (c : Fin cells) :
    let a := (bases origin cables cells D.entries).livePairs+2*ports+c.val
    readings (Directory.ISA.publish placed frame next (D.directory pp lp)) a=readings profile a := by
  intro a
  exact published_after_private_pairs pp lp place low reserve a (by dsimp only [a]; omega)

variable {dim sites cables ports cells cb lb bits w frame origin next gap o : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (cell : N.Site → Fin cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites)
    (edgeID : N.Edge ↪ Fin cables) (portID : P ↪ Fin ports) (F : Fields sites cables ports cells cb lb bits σ)
    {x : σ → Bool} (D : Directory.Layout) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
local notation "table" => bases origin cables cells D.entries
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- The columns used by the report preparation are the supplied size and
the sum of the guessed wires and the private program sizes on this exact
network, including empty cells. -/
theorem Image.published_reportWidths
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (c : Fin cells) :
    published ((table).ends+2*cables+c.val)=suppliedSize N cell c ∧
      published ((table).livePairs+2*(D.teams*D.sites)+c.val)=guessedSize N cell c+siteSize N cell c aux := by
  refine ⟨image.published_supplied N cell aux siteID edgeID portID F D original live pp lp net codes fit place low reserve c,
    (published_private_extent pp lp place low reserve c).trans ?_⟩
  exact (owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).1 c

/-- At each originally present site ordinal, the published pointer is the
actual start of that site's private program bank in its receiving cell. -/
theorem published_original_siteBase
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (place : (privateLayout frame origin cables cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((cells+(D.entries+cells))+o),
      profile (origin+cables*3+count cables cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (i : Fin D.entries) :
    published ((table).livePairs+2*(D.teams*D.sites)+cells+i.val)=
      siteBase N cell (cell (original i)) siteID aux ⟨original i,rfl⟩ := by
  exact (published_after_private_pairs pp lp place low reserve _ (by omega)).trans
    ((owned_words N cell aux siteID edgeID portID F net fit original rest origin profile width words).2.1 i)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
section
/-! # Address space of the actual host cable scatter

Every cable-table read, including a padded sparse row, lies below the
receiving-cell banks. The native physical-source readback places live bit
sources below the vertex directory. The external bit intervals lie wholly
inside receiving cells, so no copy can change any read of a later row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA Packing
open RoutingOutputs

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)

local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Static public words and table pointers for the physical host copy. -/
structure HostWords : Prop where
  labels : (H).labels = a.publicBase
  alphabet : (H).alphabet = a.alphabet
  ordinals : (H).ordinals = a.ordinalBase
  cells : (H).cells = a.hostDirectory
  pairs : (H).pairs = a.pairDirectory
  blocks : (H).blocks = a.header.blocks
  width : (H).bc = a.h*a.b
  packetWidth : (H).bankWidth = Tally.bankWidth a.n a.b a.h a.K a.s

private theorem host_order :
    a.header.header ≤ a.cellBank ∧ a.publicBase+a.cells ≤ a.cellBank ∧
      a.ordinalBase+a.cables ≤ a.cellBank ∧ a.hostDirectory+2*a.cells ≤ a.cellBank ∧
      a.pairDirectory+3*a.alphabet^2 ≤ a.cellBank ∧ a.vertexBase ≤ a.cellBank := by
  obtain ⟨_,cells,owners,pair,host,records,pairBase,_⟩ := a.writer_order
  have group := a.group_order
  have power : a.ordinalBase+a.cables=a.powerBase := rfl
  have later : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  omega

private theorem metadata_low {origin J : ℕ} (header : Header frame origin a.cables a.cells J mem)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (names : ∀ i < (H).count, ∀ side, (H).cell mem i side < a.cells → mem ((H).labels+(H).cell mem i side)<a.alphabet) {i x : ℕ} (hi : i<(H).count) (side : Bool)
    (cells : ∀ s, (H).cell mem i s < a.cells) (read : x ∈ (H).rowReads mem i side) : x < a.cellBank := by
  obtain ⟨hs,labelsEnd,ord,host,pair,_⟩ := host_order a
  have src := cells false
  have dst := cells true
  have own := cells side
  have cable : (H).cables=origin := header.cables
  have count : (H).count=a.cables := header.edges
  have relative : (H).relative=origin+a.cables*3 := header.ends
  have bound : (H).key mem i < a.alphabet^2 := by
    rw [HostScatter.Layout.key,words.alphabet,pow_two]
    have le := Nat.mul_le_mul_right a.alphabet (Nat.succ_le_of_lt (names i hi false src))
    rw [Nat.succ_mul] at le
    exact (Nat.add_lt_add_left (names i hi true dst) _).trans_le le
  have bit : side.toNat ≤ 1 := by cases side <;> decide
  simp only [HostScatter.Layout.rowReads, List.mem_cons,List.not_mem_nil,or_false,
    words.cells,words.labels,words.pairs,words.ordinals,cable,relative] at read
  omega

/-- Every numerical side condition and the full immutable-read separation
of the host scatter follow from the physical layout, bounded real sources
and assigned endpoint intervals. Zero-width sparse rows are included. -/
theorem host_fits_of_arena {origin J w : ℕ} (header : Header frame origin a.cables a.cells J mem)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (radix : 0 < a.header.d) (width : 0 < a.h*a.b) (room : a.stop < 2^w)
    (names : ∀ i < (H).count, ∀ side, (H).cell mem i side < a.cells → mem ((H).labels+(H).cell mem i side)<a.alphabet)
    (allCells : 0<a.cells → ∀ i < (H).count, ∀ side, (H).cell mem i side<a.cells)
    (positiveCells : ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 → (H).cell mem i side<a.cells)
    (bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride)
    (slots : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride)
    (ordinals : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      mem ((H).ordinals+i)+(H).width mem i ≤ a.header.blocks*(a.h*a.b))
    (bits : ∀ i < (H).count, ∀ side, (H).Owned mem i side → ∀ j < (H).width mem i, (H).source mem i side j < a.vertexBase) :
    (H).Fits w mem := by
  obtain ⟨secondary,_,_,host,_,vertex⟩ := host_order a
  have bankTop : a.cellBank ≤ a.stop := Nat.le_add_right ..
  have cnt : (H).count = a.cables := header.edges
  have cable : (H).cables = origin := header.cables
  have posBank : 0<Tally.bankWidth a.n a.b a.h a.K a.s := by
    have digit := (Tally.demandOffset_range (K:=a.K) ((0 : Vertex a.n),false) (⟨0,width⟩ : Fin (a.h*a.b))).2
    unfold Tally.bankWidth
    omega
  have stride := (Padding.physicalRoom_of_arena a frame 0 0 radix room).stride
  have dest := host_dest a frame mem words.cells bank
    (fun i hi side owned => ⟨positiveCells i hi side owned.1,slots i hi side owned⟩)
  refine ⟨⟨words.width ▸ width,words.packetWidth ▸ posBank⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · intro i hi side nz _
    have bound := positiveCells i hi side nz
    rw [words.cells]; omega
  · intro i hi side owns x read
    exact ((metadata_low a frame mem header before words names hi side
      (fun s => positiveCells i hi s owns.1) read).trans_le bankTop).trans room
  · intro i hi side owns j hj
    exact ((bits i hi side owns j hj).trans_le (vertex.trans bankTop)).trans room
  · simpa only [words.blocks,words.width] using stride
  · simpa only [words.blocks,words.width] using ordinals
  · intro i hi side own
    exact (dest i hi side own).2.trans room.le
  · intro i hi side owns x input
    have positive := Nat.zero_lt_of_lt (positiveCells i hi side owns.1)
    obtain ⟨k,hk,s,metadata | ⟨live,j,hj,rfl⟩⟩ := input
    · exact .inl ((metadata_low a frame mem header before words names hk s (allCells positive k hk) metadata).trans_le (dest i hi side owns).1)
    · exact .inl ((bits k hk s live j hj).trans_le (vertex.trans (dest i hi side owns).1))

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostReady
section
/-! # Executable host-copy bounds from the authenticated physical tables

The original sparse circuit headers, genuine directed-interval image and
published cell directory together justify the host pass. This proves the
word width and nonaliasing properties used by the native instruction
sequence on the post-ownership word memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

variable {D v n d k w geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows in
omit [Fintype P] in
private theorem label_fit (i : ℕ) (hi : i < (H).count) (side : Bool) (hc : (H).cell mem i side < a.cells) :
    mem ((H).labels+(H).cell mem i side) < a.alphabet := by
  let j : Fin il.count := ⟨i,data.count ▸ hi⟩
  let c : Fin a.cells := ⟨(H).cell mem i side,hc⟩
  have lookup : previous (il.labels+(H).cell mem i side)=(productCode a.n a.header.d il.alphabet hz (label c)).val :=
    rows.labels c
  exact ((data.labels j side).trans lookup).trans_lt ((productCode a.n a.header.d il.alphabet hz (label c)).isLt.trans_eq hz.symm)

omit [Fintype P] in
/-- The canonical padding or internal row of the geometry producer has both
cell words zero. Thus even the unexecuted metadata read addresses in the
host's immutable input predicate stay in the directory when there is a cell. -/
theorem host_zero_cells {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (i : ℕ) (hi : i < (H).count) (zero : (H).width mem i=0) : ∀ side, (H).cell mem i side=0 := by
  let j : Fin a.cables := ⟨i,header.edges ▸ hi⟩
  have col (u : Fin 3) : mem ((H).cables+3*i+u.val) = CableTriples.get (CableTriples.row F x j) u := by
    have base : (H).cables=origin := header.cables
    have hi := j.isLt
    have hu := u.isLt
    change i < a.cables at hi
    rw [base,Nat.mul_comm 3 i,readGeo _ (by omega) (by omega)]
    exact image.cable j u
  have width : (CableTriples.row F x j).width=0 := (col 2).symm.trans zero
  have blank : CableTriples.row F x j=⟨0,0,0⟩ := by
    simp only [CableTriples.row] at width ⊢
    split
    · rfl
    · rename_i h
      rw [ite_eq_right h] at width
      exact (h (.inr width)).elim
  intro side
  cases side with
  | false => exact (col 0).trans (congrArg (fun c => CableTriples.get c 0) blank)
  | true => exact (col 1).trans (congrArg (fun c => CableTriples.get c 1) blank)

include data rows interval cap in
/-- The actual copied cable slots supply both divisor and source bounds.
The retained scalar cable columns justify all receiving intervals, and the
native cell directory gives the start address of every one of them. -/
theorem host_fits_of_publication (rep : Represents N cell aux siteID edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J mem) (image : Image F old ports x origin geometry)
    (readGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → mem z=geometry z)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {initial scheduled written : ℕ → ℕ}
    (directory : CubeArena.DirectoryImage a frame controls axis teams initial scheduled written)
    (keepBank : ∀ c<a.cells, mem (a.hostDirectory+c*2+1) = written (a.hostDirectory+c*2+1)) :
    (H).Fits w mem := by
  have ends := host_ends_positive a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom header image readGeo
  have allCells (pos : 0<a.cells) (i : ℕ) (hi : i < (H).count) (side : Bool) : (H).cell mem i side<a.cells := by
    by_cases nz : (H).width mem i=0
    · rw [host_zero_cells a frame mem F header image readGeo i hi nz side]; exact pos
    · exact (ends i hi side nz).1
  have bank (c : ℕ) (hc : c < a.cells) : mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride := by
    rw [Nat.mul_comm 2 c,keepBank c hc]
    exact (directory.hostRows c hc).2
  exact host_fits_of_arena a frame mem header before words radix width room (label_fit a frame mem N cell data rows)
    allCells (fun i hi side nz => (ends i hi side nz).1) bank (fun i hi side own => (ends i hi side own.1).2)
    (fun i hi side own => by simpa only [words.blocks,words.width] using host_ordinal a data rows interval cap i hi side own)
    (host_source a data rows interval cap packet single)

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPaddingField
section
/-! # The native padding guard and the actual finite-field term

The completed group scans expose both physical end words of every unused
slot. The native padding caches use the same occupied intervals as the
selected sparse geometry. Their joint validity is therefore the exact pin
test in the field contraction term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open NativeIntervals RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable {interval : NativeIntervals.Layout} {before dir : ℕ → ℕ}
variable {row : Fin L.count ↪o Fin interval.count} {cells : L.Cell ↪ ℕ}
variable {hz : L.alphabet^(L.dimension+1)=interval.alphabet}
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "owner" => V.owners R (Sigma.fst (Prod.fst raw))

/-- On the actual routed assignment, all native padding passes return exactly
when both ends of every unused packed slot have the required zero bit. -/
theorem padding_valid_iff
    (physical : PhysicalRows N L.cell interval before L.order row cells L.label
      (productCode L.dimension L.alphabet interval.alphabet hz))
    (widths : interval.Image before interval.count dir) (pub : Fin (R+1) → Arg → Word w)
    (out : Fin (R+1) → Memory w) (hw : 0<w)
    (views : ∀ t (x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)),
      owner (x.row axis).1=t →
        let l := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
        (V.bankData R raw l.packets l.singles).Holds (out t) x)
    (headers : ∀ t, Padding.TailHeader axis owner Fin.valEmbedding t
      (Padding.Layout.fromFrame (pub t 0).val (readings (out t))) (readings (out t))
      (fun j => dir (interval.widths+j)) L.blocks L.bitWidth L.copies L.alternatives L.supply) :
    (∀ t, (Padding.Layout.fromFrame (pub t 0).val (readings (out t))).Valid (readings (out t))) ↔
      FieldSiteDirectory.pinsPass L (V.owners R) raw.1 := by
  let l (t : Fin (R+1)) := Padding.Layout.fromFrame (pub t 0).val (readings (out t))
  let A := V.bankData R raw 0 0
  have endWords := A.endBanks_of_views hw owner (fun t => (l t).packets) (fun t => (l t).singles) out views
  have result := Padding.valid_iff_pins physical widths L.capacity endWords headers
  let z := FieldSiteDirectory.cubeInputs L (V.owners R) raw.1
  have singles : (fun q => A.value q.1.val q.2)=z.1 := funext (V.bank_single R raw 0 0)
  rw [singles] at result
  exact result

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskReturns
section
/-! # Native returns from the five public sparse task producers

The fragment emitter and stable sort determine every word of the task
builder's input. The builder publishes the compact task rows, the
supplemental pass patches their descriptors, and the sparse pass writes the
compressed exterior. All five runs use their predecessors' actual words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w}

/-- After the finite scalar guesser, the sparse finite evaluator uses the same
five native producers as the signed preparation before typed serialization. -/
theorem prepare_split : prepareSparseTasks = .seq prepareReports SignedPrep.beforeTyped := rfl

/-- Lengths, tables and occupied fragment rows used by the physical task
preparation on the scalar report's returned memory. -/
structure Inputs (pub : Arg → Word w) (m : Memory w) where
  /-- The fragment directory decoded from the public arguments and the returning scalar report memory. -/
  fragments : ScheduleClock.FragmentDirectoryInput pub m
  /-- Layout in which the typed builder publishes the compact task rows. -/
  tasks : TypedTaskBuilder.Layout
  /-- Number of seven-word tasks visited by the supplemental patch pass. -/
  count : ℕ
  /-- Base address of the four-word control records for supplemental descriptor patching. -/
  controls : ℕ
  /-- Supplemental cell descriptor indexed by task ordinal. -/
  merge : ℕ → Batch.Cell
  /-- Layout for the compressed exterior words written after task patching. -/
  exterior : SparseExterior.Layout
  /-- Owned exterior row used to write each task’s sparse input. -/
  owned : ℕ → SparseExterior.Owned

variable (X : Inputs pub m)

/-- Complete output of the fragment producer and its stable per-cell bucket. -/
noncomputable def Inputs.bucketImage : ℕ → ℕ :=
  let f := X.fragments
  let tags := f.layout.bucketTag f.fit f.bucket f.rows f.cells
  let fields := fun i => FragmentRows.fieldValue (f.layout.bucketRow (readings m) f.bucket f.rows i)
  f.bucket.wordImage tags fields (f.layout.image (readings m))

/-- Word RAM of the typed task builder, computed from the preceding bucket output. -/
noncomputable def Inputs.built : Memory w :=
  fun a => word w (X.tasks.published X.bucketImage a)

/-- Physical patched task descriptors immediately before sparse encoding. -/
noncomputable def Inputs.patched : Memory w := Batch.written X.built X.merge X.count

/-- Final word values, including the compressed exterior bits and their two
replacement operands in each seven-word task record. -/
noncomputable def Inputs.image : ℕ → ℕ :=
  SparseExterior.written X.exterior X.owned (readings X.patched) X.exterior.count

/-- Sum of the actual component allowances at the public loop bounds of the
fragment, task, supplemental and exterior writers. -/
noncomputable def Inputs.cost : ℕ :=
  ScheduleClock.fragmentDirectoryTicks X.fragments.layout (readings m) +
    (TypedTaskBuilder.setup.slots+X.tasks.cells*(TypedTaskBuilder.body.slots+1)+2) +
    (17+62*X.count) + (SparseExterior.setup.slots+
      (∑ i ∈ Finset.range X.exterior.count, (X.owned i).charge w)+1)

/-- Physical operands at the three successive computed memories. -/
structure Inputs.Ready : Prop where
  taskFrame : (pub 0).val=X.tasks.frame
  taskFields : X.tasks.Fields X.bucketImage
  taskRoom : X.tasks.Room X.bucketImage w
  supplement : TaskReadback.Launch pub X.tasks X.merge X.count X.controls X.built
  sparseFrame : (pub 0).val=X.exterior.frame
  sparseHeader : X.exterior.control+36<2^w
  sparseLoaded : X.exterior.Loaded (readings X.patched)
  sparseRows : ∀ i < X.exterior.count, (X.owned i).Initial X.exterior i X.patched
  independent : ∀ i < X.exterior.count, ∀ j < i, ∀ a,
    (X.owned i).Source X.exterior i a → (X.owned j).Outside X.exterior j a

/-- One normal execution at each boundary in the actual fixed native suffix. -/
structure Visits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- Return of the fragment emitter from the original register bank and memory. -/
  rows : Returns FragmentRows.program pub mac s m
  /-- Return of the stable bucket pass on the emitted fragment rows. -/
  bucket : Returns FragmentBucket.program pub mac rows.val.2.1 rows.val.2.2
  /-- Return of the typed task builder on the bucketed fragment directory. -/
  typed : Returns TypedTaskBuilder.program pub mac bucket.val.2.1 bucket.val.2.2
  /-- Return of the supplemental pass that patches the descriptors referenced by the typed tasks. -/
  supplement : Returns Batch.entry pub mac typed.val.2.1 typed.val.2.2
  /-- Return of the exterior writer after supplemental descriptor patching. -/
  exterior : Returns SparseExterior.prepare pub mac supplement.val.2.1 supplement.val.2.2

/-- Chronological concatenation, carrying the actual last registers and RAM. -/
def Visits.join (v : Visits pub mac s m) : Returns SignedPrep.beforeTyped pub mac s m :=
  ⟨(v.rows.val.1++(v.bucket.val.1++(v.typed.val.1++(v.supplement.val.1++v.exterior.val.1))),v.exterior.val.2),
    v.rows.property.seq (v.bucket.property.seq (v.typed.property.seq (v.supplement.property.seq v.exterior.property)))⟩

/-- Exact chronological cost on the five returned event streams. -/
theorem Visits.cost (v : Visits pub mac s m) : traceCost v.join.val.1 =
    traceCost v.rows.val.1+traceCost v.bucket.val.1+traceCost v.typed.val.1+
      traceCost v.supplement.val.1+traceCost v.exterior.val.1 := by
  simp only [Visits.join,Transmission.cost_append]
  omega

/-- The genuine output, chronological cost and empty positive private tape. -/
def Inputs.ReturnImage (r : Returns SignedPrep.beforeTyped pub mac s m) : Prop :=
  TraceOK r.val.1 [] r.val.1.length ∧ traceCost r.val.1 ≤ X.cost ∧ readings r.val.2.2 = X.image

/-- All five actual executions, including the exact stable-bucket memory,
seven-word compact task publication and the physically patched descriptors. -/
theorem run_visits (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ∃ v : Visits pub mac s m, readings v.rows.val.2.2=X.fragments.layout.image (readings m) ∧
      readings v.bucket.val.2.2=X.bucketImage ∧ v.typed.val.2.2=X.built ∧
      v.supplement.val.2.2=X.patched ∧ X.ReturnImage v.join := by
  let f := X.fragments
  let tag := f.layout.bucketTag f.fit f.bucket f.rows f.cells
  let field := fun i => FragmentRows.fieldValue (f.layout.bucketRow (readings m) f.bucket f.rows i)
  obtain ⟨e₁,s₁,m₁,run₁,time₁,out₁⟩ := FragmentRows.program_run pub mac s m f.layout f.loaded f.fit
  change readings m₁=f.layout.image (readings m) at out₁
  obtain ⟨e₂,s₂,m₂,run₂,time₂,result⟩ := FragmentBucket.program_runs pub mac s₁ m₁ f.bucket tag field
    (readings pub 0) f.control f.room (out₁ ▸ f.layout.bucket_input f.fit f.bucket f.base f.rows f.cells)
    rfl (out₁ ▸ f.header) f.frame f.controlRoom
  have out₂ : readings m₂=X.bucketImage := (result.memory f.bucket tag field).trans
    (congrArg (f.bucket.wordImage tag field) out₁)
  obtain ⟨e₃,s₃,m₃,run₃,time₃,out₃⟩ := TypedTaskBuilder.program_run pub mac s₂ m₂ X.tasks ready.taskFrame
    (out₂ ▸ ready.taskFields) (out₂ ▸ ready.taskRoom)
  have built : m₃=X.built := by
    funext a
    apply Fin.ext
    have actual := congrFun (out₃.trans (congrArg X.tasks.published out₂)) a
    change (m₃ a).val = _ at actual
    change (m₃ a).val = (word w (X.tasks.published X.bucketImage a)).val
    rw [←actual,word_val _ _ (m₃ a).isLt]
  subst m₃
  have launch := ready.supplement
  obtain ⟨e₄,s₄,run₄,time₄,_,_⟩ := Batch.entry_run (pub:=pub) (mac:=mac) s₃ X.built X.merge f.frame
    launch.pointer launch.len launch.base launch.control launch.taskRoom launch.controlRoom launch.stored launch.apart
  obtain ⟨e₅,s₅,m₅,run₅,time₅,out₅,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s₄ X.patched
    X.exterior X.owned ready.sparseFrame ready.sparseLoaded (ready.sparseFrame ▸ f.frame)
    ready.sparseHeader ready.sparseRows ready.independent
  let v : Visits pub mac s m := ⟨⟨(_,_,_),run₁⟩,⟨(_,_,_),run₂⟩,⟨(_,_,_),run₃⟩,⟨(_,_,_),run₄⟩,⟨(_,_,_),run₅⟩⟩
  have clean := v.join.property.unsigned_events (by decide)
  refine ⟨v,out₁,out₂,rfl,rfl,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,
    fun e he => (clean e he).2⟩,?_,out₅⟩
  rw [v.cost]
  change traceCost e₁+traceCost e₂+traceCost e₃+traceCost e₄+traceCost e₅ ≤ _
  change traceCost e₁ ≤ 256*(2*f.layout.host.count+f.layout.count+1) at time₁
  rw [f.cells,f.rows] at time₂
  unfold Inputs.cost ScheduleClock.fragmentDirectoryTicks
  change _ ≤ 256*(2*f.layout.host.count+f.layout.count+1)+(31+19*f.layout.cells+38*(f.layout.stream (readings m)).length)+_+_+_
  omega

/-- Determinism identifies the chronological trace, registers, and entire RAM
of any two normal returns of these five native stages. -/
theorem return_eq (a b : Returns SignedPrep.beforeTyped pub mac s m) : a=b := by
  obtain ⟨ev,reg,mem⟩ := a.property.unique_of_deterministic (by decide) b.property
  exact Subtype.ext (Prod.ext ev (Prod.ext reg mem))

/-- Exactly one physical suffix return from the genuine prepared report memory. -/
theorem return_unique (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ∃! r : Returns SignedPrep.beforeTyped pub mac s m, X.ReturnImage r := by
  obtain ⟨v,_,_,_,_,good⟩ := run_visits X ready mac s
  exact ⟨v.join,good,fun q _ => return_eq q v.join⟩

/-- Every returning sparse finite preparation has the actual computed word
memory and cost at this cut, independently of later private call choices. -/
theorem return_facts (ready : X.Ready) (r : Returns SignedPrep.beforeTyped pub mac s m) : X.ReturnImage r := by
  obtain ⟨q,hq,_⟩ := return_unique X ready mac s
  exact return_eq q r ▸ hq

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices
section
/-! # The genuine report choices of the complete sparse preparation

The scalar-report producer is followed by the actual fragment writer, stable
bucket, typed table, supplemental splice and sparse exterior emitter. Every
fixed legal report matrix determines one full native return. Every native
return recovers its matrix and the final compressed memory of those stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w}
  {l : Reports.Layout} {rows : List Reports.Row}
  (start : Reports.Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
  (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

local notation "Values" => TaskReadback.Matrices F l.digits rows
local notation "first" => Reports.Start.matrixEquiv start mac s F fields
local notation "before" => SignedPrep.beforeTyped
local notation "join" => seqReturnEquiv prepareReports before pub mac s m

variable (X : ∀ c : TaskReadback.Matrices F l.digits rows,
  Inputs pub ((Reports.Start.matrixEquiv start mac s F fields) c).val.2.2)
  (ready : ∀ c, (X c).Ready)

include X ready in
/-- The actual unique five-stage suffix from the report producer's physical
bank and memory. -/
noncomputable def suffixReturn (c : Values) :
    Returns before pub mac ((first) c).val.2.1 ((first) c).val.2.2 :=
  (return_unique (X c) (ready c) mac ((first) c).val.2.1).exists.choose

include X ready in
/-- Genuine choice matrices are in bijection with all native histories of
the real six-stage field task preparation. -/
noncomputable def matrixReturns : Values ≃ Returns prepareSparseTasks pub mac s m := by
  let forward := fun c : Values => (join) ⟨(first) c,suffixReturn start mac s F fields X ready c⟩
  refine Equiv.ofBijective forward ⟨?_,?_⟩
  · intro c d same
    exact (first).injective (congrArg Sigma.fst ((join).injective same))
  · intro full
    obtain ⟨⟨head,tail⟩,back⟩ := (join).surjective full
    obtain ⟨c,rfl⟩ := (first).surjective head
    exact ⟨c,(congrArg (fun v => (join) ⟨(first) c,v⟩) (return_eq _ tail)).trans back⟩

/-- The entire chronology, exact compressed final image, real middle report
image, signed output, and native charge all belong to this same run. -/
theorem matrixReturns_spec (c : Values) :
    let out := matrixReturns start mac s F fields X ready c
    let head := (first) c
    let tail := suffixReturn start mac s F fields X ready c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    out.val.1=head.val.1++tail.val.1 ∧ out.val.2=tail.val.2 ∧
    TraceOK out.val.1 bs out.val.1.length ∧
    traceCost out.val.1 ≤ Reports.setup.slots+Reports.ticks rows+(X c).cost ∧
    readings head.val.2.2=Reports.image l (Reports.rebit rows bs) (readings m) ∧
    readings out.val.2.2=(X c).image := by
  let head := (first) c
  let tail := suffixReturn start mac s F fields X ready c
  obtain ⟨earlier,upper,report⟩ := start.matrixEquiv_spec mac s F fields c
  obtain ⟨suffix,lower,done⟩ := return_facts (X c) (ready c) tail
  refine ⟨rfl,rfl,?_,?_,report,done⟩
  · change TraceOK (head.val.1++tail.val.1) _ (head.val.1++tail.val.1).length
    simpa only [List.append_nil,List.length_append] using earlier.append suffix
  · change traceCost (head.val.1++tail.val.1) ≤ _
    rw [Transmission.cost_append]
    exact Nat.add_le_add upper lower

/-- At every actual six-stage endpoint the recovered matrix has exactly the
bit-major report written by the guesser at each real owned row. -/
theorem matrixReturns_bits (c : Values) (i : Fin rows.length) :
    let out := matrixReturns start mac s F fields X ready c
    ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=FiniteScalarRounds.stream F (c i) := by
  intro out
  let get (bs : List Bool) := ((Reports.rebit rows bs)[i.val]'(by simp)).bits
  refine (congrArg get (matrixReturns_spec start mac s F fields X ready c).2.2.1.2.1).trans ?_
  exact TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end
