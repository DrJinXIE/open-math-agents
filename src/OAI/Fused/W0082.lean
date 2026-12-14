-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0060
import OAI.Computability.BorderVNP.CubeLabelCommonTeams
import OAI.Fused.W0043
import OAI.Fused.W0015
import OAI.Computability.BorderVNP.PackedNativeDemandPlacement
import OAI.Fused.B0371x1b
import OAI.Fused.W0012
import OAI.Fused.W0068
import OAI.Fused.B0381x1
import OAI.Fused.W0045
import OAI.Fused.W0073
import OAI.Fused.W0013
import OAI.Fused.W0064b

-- SOURCE OAI.Computability.BorderVNP.CubeRouteTeamOwners
section
/-! # Common source and receiving teams in the native schedules of all processors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission

variable {R w : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (saved : T → ℕ) (selected orig final : T → ℕ → ℕ)

local notation "input" => fun u => powerHeaderImage a (saved u) (selected u)
local notation "group" => fun (u : T) (g : Fin a.header.d) => TeamNative.owner R (GroupWeights.Layout.weight (weightLayout a frame axis.val) ((input) u)) (Fin.val g)
local notation "owner" => fun (u : T) => a.receivingOwner frame axis R ((input) u)

/-- Physical owner comparison for two exterior inputs or two different teams.
Only the stored true declaration and the actual chosen label and incoming demand at
each cell must agree with the designated reference execution. -/
theorem native_exterior_owners (pub : T → Arg → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1) (positive : 0 < a.header.d)
    (native : ∀ u, NativeEntry a frame controls axis R ((input) u) (orig u) (final u))
    (sources : ∀ u, DirectorySources a frame controls axis
      (fun mem => a.ScannerWords frame (team u).val axis.val (fun g => ((group) u g).val) (pub u) mem rows) w (final u))
    (labels : ∀ u c, c < a.cells → selected u (a.publicBase+c)=selected ref (a.publicBase+c) ∧
      selected u (a.demands+c)=selected ref (a.demands+c)) :
    ∀ u, (group) u = (group) ref ∧ ∀ c < a.cells, (owner) u c = (owner) ref c := by
  have stored (u : T) := (native u).stored_rows a frame axis R (sources u) rows axes (fun _ words => words.table)
  intro u
  have same (c : ℕ) (hc : c < a.cells) := labels u c hc
  have inputSame (c : ℕ) (hc : c < a.cells) :
      (input) u (a.publicBase+c)=(input) ref (a.publicBase+c) ∧ (input) u (a.demands+c)=(input) ref (a.demands+c) := by
    obtain ⟨lu,du⟩ := cell_words_after_header a (selected u) (saved u) c hc
    obtain ⟨lz,dz⟩ := cell_words_after_header a (selected ref) (saved ref) c hc
    exact ⟨lu.trans ((same c hc).1.trans lz.symm),du.trans ((same c hc).2.trans dz.symm)⟩
  have owners := common_owners a frame axis R positive rows (stored u) (stored ref) inputSame
  exact ⟨funext owners.2.1,owners.2.2⟩


end RoutingISA.Evaluator

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission

variable {R w : ℕ} (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (saved : Fin (R+1) → ℕ) (selected orig final : Fin (R+1) → ℕ → ℕ)

local notation "input" => fun u => powerHeaderImage a (saved u) (selected u)
local notation "group" => fun (u : Fin (R+1)) (g : Fin a.header.d) => TeamNative.owner R (GroupWeights.Layout.weight (weightLayout a frame axis.val) ((input) u)) (Fin.val g)
local notation "owner" => fun (u : Fin (R+1)) => a.receivingOwner frame axis R ((input) u)

/-- Each genuine team computes the same symbol owners and the same receiver for every placed cell.
The canonical assignment may consequently be read from team zero. The two inputs that must agree
across the actual label runs are the chosen label and total incoming demand at each cell. -/
theorem native_common_owners (pub : Fin (R+1) → Arg → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1) (positive : 0 < a.header.d)
    (native : ∀ u, NativeEntry a frame controls axis R ((input) u) (orig u) (final u))
    (sources : ∀ u, DirectorySources a frame controls axis
      (fun mem => a.ScannerWords frame u.val axis.val (fun g => ((group) u g).val) (pub u) mem rows) w (final u))
    (labels : ∀ u c, c < a.cells → selected u (a.publicBase+c)=selected 0 (a.publicBase+c) ∧
      selected u (a.demands+c)=selected 0 (a.demands+c)) :
    ∀ u, (group) u = (group) 0 ∧ ∀ c < a.cells, (owner) u c = (owner) 0 c :=
  native_exterior_owners (fun u => u) 0 a frame controls axis saved selected orig final pub rows axes positive
    native sources labels

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteExteriorOwners
section
/-! # Canonical owner tables across arbitrary exterior and team indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex

/-- The native public prefix on every indexed exterior/team input computes one common group and cell assignment
from the actual compacted network. All label and demand words and their table bases
are read from the corresponding native histories. -/
theorem packed_exterior_owners {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w)) (final : T → ℕ → ℕ)
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, NativeEntry a frame controls axis R (input u) (readings (mem u)) (final u)) →
      (∀ u, DirectorySources a frame controls axis (fun m => a.ScannerWords frame (team u).val axis.val
        (fun g => (group u g).val) (readings (pub u)) m rows) w (final u)) →
      ∀ u, group u=group ref ∧ ∀ c < a.cells, owner u c=owner ref c := by
  intro dir cells input group owner edges data place native sources
  obtain ⟨_,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  obtain ⟨_,labelsEnd,startData,dataEnd,widthBase⟩ := arena_label_arrays a
  have powEnd : a.powerBase+a.n+1=a.groupWeights := by simp only [CubeArena.Layout.groupWeights,Nat.add_assoc]
  have alph : a.alphabet ≤ a.alphabet^2 := by
    rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
  have f48 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=48) (value:=a.publicBase) rfl (by omega)
  have f51 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=51) (value:=a.demands) rfl (by omega)
  have f56 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=56) (value:=a.alphabet) rfl (by omega)
  have f57 (u : T) := (pins u).arenaOperand a (old u) fresh profile gates outputs bits off ell
    (k:=57) (value:=a.widthBase) rfl (by omega)
  have asc {k l : ℕ} (h : k=l) : (List.finRange l).map (finCongr h).symm=List.finRange k := by
    subst l; simp
  have same := GroupWeights.common_selected_words N cell recv width pub mac banks mem selected trace afterLabels labelRun fit
    (a.alphabet-1) (List.finRange a.cells) cells edges data place (fun u => asc _) (fun u => congrArg (·-1) (f56 u)) (fun u => by
      change (dir u).data+(dir u).cells ≤ readings (mem u) ((pub u 0).val+57)
      have d51 : (dir u).data=a.demands := f51 u
      have d11 : (dir u).cells=a.cells := count u
      have d57 : readings (mem u) ((pub u 0).val+57)=a.widthBase := f57 u
      rw [d51,d11,d57]; exact dataEnd)
  apply native_exterior_owners team ref a frame controls axis (fun u => (f u).dst) (fun u => readings (selected u))
    (fun u => readings (mem u)) final (fun u => readings (pub u)) rows axes positive native sources
  intro u c hc
  have word := same u ref ⟨c,hc⟩
  change readings (selected u) (readings (mem u) ((pub u 0).val+48)+c) =
      readings (selected ref) (readings (mem ref) ((pub ref 0).val+48)+c) ∧
      readings (selected u) ((dir u).data+c)=readings (selected ref) ((dir ref).data+c) at word
  have label (t : T) : readings (mem t) ((pub t 0).val+48)=a.publicBase := f48 t
  have demand (t : T) : (dir t).data=a.demands := f51 t
  rwa [label,label,demand,demand] at word

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCanonicalWriters
section
/-! # Identifying native writer receipts across the physical teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout}
variable {pp lp pp' lp' : ℕ → ℕ × ℕ} {owner owner' : ℕ → Fin (R+1)}
variable {decl : LengthDeclaration a.n a.header.d} {group group' : Fin a.header.d → Fin (R+1)}
variable {pins : Pins.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
variable {H : WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) pub mac r m es t mt}

/-- Receipts use only the genuine compacted delivery rows, the physical cells and the
greedy symbol owners. They transport to a common representative across all teams. -/
theorem ReturnedWriters.congr_tables (src : ReturnedWriters a D pp lp owner decl group pins H)
    (directory : D.directory pp lp = D.directory pp' lp')
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (placement : BankPlacement D pp' lp' I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, owner c = owner' c) (symbols : group = group') :
    ReturnedWriters a D pp' lp' owner' decl group' pins H := by
  subst group'
  have demand := DemandInput.congr_owner a R (src.emission.demand.congr_directory directory) placement bounds same
  have size := congrArg List.length directory
  refine ⟨⟨demand,src.emission.pinLayout,?_,?_,?_⟩,src.low,?_⟩
  · simpa only [← size] using src.emission.sharedFields
  · simpa only [← size] using src.emission.sharedFit
  · simpa only [← size] using src.emission.symbols
  · simpa only [← size] using src.written

/-- Every admitted local public schedule has a concrete return, with its own native entry
memories, precise choice of receiving cells and chronological clock. -/
theorem PublicSchedule.joint_forward {Team : Type*} {pp lp : Team → ℕ → ℕ × ℕ}
    {owner : Team → ℕ → Fin (R+1)} {group : Team → Fin a.header.d → Fin (R+1)} {pins : Team → Pins.Layout}
    {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8} {reg : Team → Bank w} {mem : Team → Memory w}
    {ticks : Team → ℕ} {pass : Team → Prop}
    (schedule : ∀ u, PublicSchedule a D (pp u) (lp u) (owner u) decl (group u) (pins u) (pub u) (mac u)
      (reg u) (mem u) (ticks u) (pass u)) (allowed : ∀ u, pass u) :
    ∃ (log : Team → List (TeamRAM.Event w)) (regs : Team → Bank w) (final : Team → Memory w),
      ∃ H : ∀ u, WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) (pub u) (mac u) (reg u) (mem u) (log u) (regs u) (final u),
      ∀ u, ReturnedWriters a D (pp u) (lp u) (owner u) decl (group u) (pins u) (H u) ∧ traceCost (log u) ≤ ticks u := by
  choose logs regs final histories result using fun u => (schedule u).1 (allowed u)
  exact ⟨logs,regs,final,histories,result⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCommonPlacement
section
/-! # A common signed source directory on physically different pinned memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Packing Packing.Directory TeamContraction VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Tally LocalRow JointHeader

variable {w : ℕ} {ar : CubeArena.Layout} {D : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- The native input on this particular pinned memory can use the common
representative's placement table. Equality of the actual destination keys
suffices even if unused physical cells of the two tables differ. -/
noncomputable def SlottedWriter.commonPlacement (writer : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (ref : BankPlacement D pp' lp' I cell id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    SlottedWriter ar D pp' lp' pins pub slotted base cell id width where
  pinFrame := writer.pinFrame
  pointers := writer.pointers
  rawStart := writer.rawStart
  rawEnd := by
    rw [←writer.placement.directory_eq ref same writer.destinations]
    exact writer.rawEnd
  teams := writer.teams
  fields := writer.fields
  tailRoom := writer.tailRoom
  active := writer.active
  processors := writer.processors
  literal := writer.literal
  tapeRoom := writer.tapeRoom
  substituteRoom := writer.substituteRoom
  placement := ref
  destinations := writer.destinations
  slabs := writer.slabs

variable {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs widthBits off ell controls : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {word : Broadcast ar.n ar.header.d ar.header.cap}
    {R X : ℕ}

/-- The raw scheduler guard reads the identical seven-word demand list after
renumbering unused placement addresses. Its reached memory is unchanged. -/
theorem SignedPrep.PinnedRawInput.commonPlacement
    (cert : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X)
    (same : D.directory pp lp=D.directory pp' lp') :
    SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp') (lp:=lp') (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X := by
  obtain ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩ := cert
  rw [same] at boot labels cells pointers records
  exact ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedPlacementKeys
section
/-! # Moving the canonical signed setup to the same physical placement RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing RoutingISA Directory CellAddresses CellAddressCircuit CellAddressPhysical

variable {D C ne np ns d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (width : ∀ j,bits (live j)=dir.block) (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (F : Fields ns ne np C d k b σ) (x : σ → Bool)
    (net : Represents N cell aux ids edges ports F x) (code : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (head origin : ℕ) (before after : ℕ → ℕ)

local notation3 (prettyPrint := false) "originals" => privatePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "residents" => livePair N cell edges ports dir old live gap
local notation3 (prettyPrint := false) "tabs" => bases origin ne C dir.entries
local notation3 (prettyPrint := false) "pr" => privateLayout head origin ne C dir.entries dir.description gap
local notation3 (prettyPrint := false) "pp" => ISA.placement after (tabs).privatePairs
local notation3 (prettyPrint := false) "lp" => ISA.placement after (tabs).livePairs

include width net code wireFit in
/-- Every in-range private and live table entry has the same cell and displacement
on the physical placement return as on the canonical network representation. -/
theorem returned_key_placements (img : Image F (ids ∘ old) (ports ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (pr).Image before dir.entries after) (room : (pr).Fits w before) :
    ∀ j,dir.keyPlacement originals residents j=dir.keyPlacement pp lp j := by
  let actual := img.networkPlacement N cell aux ids edges ports F net code wireFit dir old live width
    head origin gap before after run room
  let reference := referenceBank N cell edges ports dir old live gap width
  intro j
  have eqn : actual.key j=reference.key j :=
    networkPlacement_key_reference N cell edges ports dir old live gap width aux ids F x net code wireFit
      head origin before after img run room j
  have value := actual.entry j
  rw [eqn] at value
  exact (reference.entry j).trans value.symm

end Packing.RoutingOutputs.NativeDemands

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Packing Packing.Directory TeamContraction

/-- Reinterpret the emitted writer at another table with the same values at all
real destination keys, retaining its own embedding of supplied words. -/
noncomputable def SlottedWriter.withKeyPlacements {w base : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout}
    {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub : Arg → Word w} {mem : Memory w}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar D pp lp pins pub mem base cell id width)
    (keys : ∀ k,D.keyPlacement pp lp k=D.keyPlacement pp' lp' k) :
    SlottedWriter ar D pp' lp' pins pub mem base cell id width :=
  writer.commonPlacement ⟨writer.placement.key,writer.placement.width_eq,fun k => (keys k).symm.trans (writer.placement.entry k)⟩
    (fun _ => rfl)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOpeningNativePlacement
section
/-! # Native table addresses for the writer entering the report opener -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Packing RoutingOutputs NativeDemands Crossing CellAddresses CellAddressCircuit

variable {D s p d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {ar : CubeArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (edges : N.Edge ↪ Fin ar.cables) (ports : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (aux : N.Site → ℕ) (ids : N.Site ↪ Fin s) (F : Fields s ar.cables p ar.cells d k b σ)
    (x : σ → Bool) {pins : Pins.Layout} {pub : Arg → Word w} {after : Memory w}
    {base : ℕ} {I : Type*} [Fintype I] {resides : I → Fin ar.cells} {key : I ↪ ℕ} {size : I → ℕ}

local notation3 (prettyPrint := false) "canonicalPrivate" => privatePair N cell edges ports dir original live gap
local notation3 (prettyPrint := false) "canonicalLive" => livePair N cell edges ports dir original live gap

/-- The retained writer on the middle memory can use the private and live
placement arrays actually read from that memory. Each address comparison is
restricted to an original entry or a live team/site key. -/
noncomputable def SlottedWriter.onNativePlacement
    (writer : SlottedWriter ar dir canonicalPrivate canonicalLive pins pub after base resides key size)
    (head origin : ℕ) (before : Memory w)
    (net : CellAddressPhysical.Represents N cell aux ids edges ports F x) (codes : ∀ c, (F.cells c).val=c.val)
    (extent : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (liveWidth : ∀ p, bits (live p)=dir.block)
    (image : Image F (ids ∘ original) (ports ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (privateLayout head origin ar.cables ar.cells dir.entries dir.description gap).Image
      (readings before) dir.entries (readings after))
    (fit : (privateLayout head origin ar.cables ar.cells dir.entries dir.description gap).Fits w (readings before)) :
    let raw := (privateLayout head origin ar.cables ar.cells dir.entries dir.description gap).raw
    let table := bases origin ar.cables ar.cells dir.entries
    SlottedWriter ar dir (Directory.ISA.placement (readings after) raw)
      (Directory.ISA.placement (readings after) table.livePairs) pins pub after base resides key size :=
  writer.withKeyPlacements (returned_key_placements N cell edges ports dir original live gap
    liveWidth aux ids F x net codes extent head origin (readings before) (readings after) image placed fit)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedNativePlacementCast
section
/-! # Placements and writers at equal finite cable rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing

/-- Reindexing the numbered cables along their size equality preserves both
complete native placement functions. -/
theorem placements_beforeCableCast {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) {cables : ℕ} (same : ne = cables) (atCable : N.Edge ↪ Fin cables)
    (retained : HEq atCable edge) :
    privatePair N cell atCable port dir old live gap = privatePair N cell edge port dir old live gap ∧
    livePair N cell atCable port dir old live gap = livePair N cell edge port dir old live gap := by
  subst cables
  cases eq_of_heq retained
  exact ⟨rfl,rfl⟩

end Packing.RoutingOutputs.NativeDemands

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM
/-- The same physical writer on two equal private/live placement functions. -/
def SlottedWriter.atEqualPlacements {w : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub : Arg → Word w} {mem : Memory w}
    {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar D pp lp pins pub mem base cell id width)
    (pp' lp' : ℕ → ℕ × ℕ) (same : pp=pp' ∧ lp=lp') :
    SlottedWriter ar D pp' lp' pins pub mem base cell id width := by
  rcases same with ⟨rfl,rfl⟩
  exact writer

end RoutingISA.Evaluator

namespace Diagonal
open Lean Meta RoutingISA.Evaluator ExternalSew.Fragments Packing.RoutingOutputs

private def nativeWriterType (type : Expr) : MetaM Expr := do
  let some writer ← whnfUntil type ``SlottedWriter | throwError "expected a native slotted writer"
  return writer

private def nativeArgument (app : Expr) (key : Name) : MetaM Expr := do
  let mut t := (← getConstInfo app.getAppFn.constName!).type
  for v in app.getAppArgs do
    if t.bindingName! == key then return v
    t := t.bindingBody!
  throwError "missing native argument {key}"

/-- Recover equality of the two physical placement functions from the original
observed cable count and the returned writer's literal edge-index cast. -/
def fundedPlacementFunctionEquality (observed donorType requiredType : Expr) : MetaM Expr := do
  let actual ← nativeWriterType donorType
  let wanted ← nativeWriterType requiredType
  let some src ← whnfUntil (← nativeArgument actual `pp) ``NativeDemands.privatePair | throwError "expected returned placements"
  let some dst ← whnfUntil (← nativeArgument wanted `pp) ``NativeDemands.privatePair | throwError "expected funded placements"
  let some came ← whnfUntil (← inferType observed) ``CableRows | throwError "expected the recorded cable rows"
  let some edged ← whnfUntil (← nativeArgument came `edgeID) ``Function.Embedding.trans | throwError "expected the calibrated cable renumbering"
  let some adjusted ← whnfUntil edged.getAppArgs.back! ``Equiv.toEmbedding | throwError "missing the calibrated finite equivalence"
  let some he ← whnfUntil adjusted.getAppArgs.back! ``finCongr | throwError "missing the observed cable count equality"
  let edge ← nativeArgument src `edgeID
  let some castEdge ← whnfUntil edge ``cast | throwError "expected the returned edge cast"
  let aligned := mkAppN (mkConst ``cast_heq castEdge.getAppFn.constLevels!) castEdge.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``NativeDemands.placements_beforeCableCast)
    (dst.getAppArgs ++ #[← nativeArgument src `ne,he.getAppArgs.back!,edge,aligned])

/-- Move an actual returned writer to the original funded edge rectangle using
the same observed cable rows and the funded reader's SlottedWriter domain. -/
def fundedNativeWriterAt (observed donor requiredType : Expr) : MetaM Expr := do
  let input ← inferType donor
  let src ← nativeWriterType input
  let dst ← nativeWriterType requiredType
  let same ← fundedPlacementFunctionEquality observed input requiredType
  return mkAppN (mkConst ``SlottedWriter.atEqualPlacements src.getAppFn.constLevels!)
    (src.getAppArgs ++ #[donor,← nativeArgument dst `pp,← nativeArgument dst `lp,same])

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReindexedOpeningWriter
section
/-! # The original slotted writer at the physical cable width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Packing RoutingOutputs NativeDemands Crossing
open Lean Meta Elab Term

/-- The private and live addresses of a canonical writer are preserved when the
embedding of its network cables is transported along an equality of widths. -/
def SlottedWriter.reindexCanonicalCables {w D ne np : ℕ} {P : Type} {I : Type*} [Fintype P] [Fintype I]
    {nb : P → ℕ} {N : Network D P nb} {ar : CubeArena.Layout} {dir : Directory.Layout}
    {cell : N.Site → Fin ar.cells} {edge : N.Edge ↪ Fin ne} {port : P ↪ Fin np}
    {old : Fin dir.entries ↪ N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P} {gap : ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {after : Memory w} {base : ℕ}
    {resides : I → Fin ar.cells} {key : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter ar dir (privatePair N cell edge port dir old live gap)
      (livePair N cell edge port dir old live gap) pins pub after base resides key size)
    (he : ne = ar.cables) :
    SlottedWriter ar dir (privatePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap)
      (livePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap)
      pins pub after base resides key size := by
  simpa only [privatePair_cast_cables, livePair_cast_cables] using writer

private def nativeSlotParameters (args : Array Expr) (actual : Array Expr) : Array (FVarId × Expr) :=
  (args.zip actual).filterMap fun (arg,val) => if arg.isFVar then some (arg.fvarId!,val) else none

/-- Recover the exact network and address parameters of the issued writer and apply
the cable reindexing theorem to them. -/
elab (name := writerAcrossCables) "writerAcrossCables% " previous:ident cableEq:ident : term => do
  let writer ← getFVarFromUserName previous.getId
  let equality ← getFVarFromUserName cableEq.getId
  addTermInfo' previous writer
  addTermInfo' cableEq equality
  let some source ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "missing the issued slotted writer"
  let rule ← mkConstWithFreshMVarLevels ``SlottedWriter.reindexCanonicalCables
  forallTelescope (← inferType rule) fun args _ => do
    let names ← args.mapM (fun a => a.fvarId!.getUserName)
    let some i := names.idxOf? `writer | throwError "missing input writer in cable reindexing rule"
    let some formal ← whnfUntil (← inferType args[i]!) ``SlottedWriter | throwError "unexpected original writer"
    unless ← isDefEq formal.getAppFn source.getAppFn do throwError "different writer universe"
    let mut inputs := nativeSlotParameters formal.getAppArgs source.getAppArgs
    for template in formal.getAppArgs, value in source.getAppArgs do
      if template.getAppFn.isConstOf ``privatePair then
        let some concrete ← whnfUntil value ``privatePair | throwError "issued private slots do not come from the original demand rows"
        inputs := inputs ++ nativeSlotParameters template.getAppArgs concrete.getAppArgs
    let result ← args.mapM fun field => do
      let n ← field.fvarId!.getUserName
      if n == `writer then return writer
      if n == `he then return equality
      let some (_,result) := inputs.find? (·.1 == field.fvarId!) | throwError "writer and original demand do not supply {n}"
      return result
    return mkAppN rule result

/-- Restore the original frame address of the private placement written on the middle memory. -/
theorem actualPrivateImageOnFrame {old head origin cables cells entries desc gap slots : ℕ}
    {before after : ℕ → ℕ} (agree : old = head)
    (observed : (privateLayout old origin cables cells entries desc gap).Image before slots after) :
    (privateLayout head origin cables cells entries desc gap).Image before slots after := by
  subst head
  exact observed

/-- The actual table-fit proof is retained on replacing its frame by an equal original address. -/
theorem actualPrivateFitOnFrame {old head origin cables cells entries desc gap w : ℕ}
    {before : ℕ → ℕ} (agree : old = head)
    (observed : (privateLayout old origin cables cells entries desc gap).Fits w before) :
    (privateLayout head origin cables cells entries desc gap).Fits w before := by
  subst head
  exact observed

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPreparedFinish
section
/-! # The actual selected cube and checked cell arrays construct the signed finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena FiniteEvaluator
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
local notation "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "params" => sa.p.parameters
local notation "gadgets" => sa.p.report.gadgets
local notation "teams" => sa.cube.teams
local notation "PacketIndex" => Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks
local notation "Position" => TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

variable (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Cell → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (t : Fin sa.cube.teams) (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin sa.cube.teams) (Fin sa.p.parameters) B → UseRead)
    (cells : ∀ c : Cell,CellRead {v : N.Site // cell v=c} sa.p.report.gadgets)
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)
    (reports : Cell → ReportCell (reportLayout sa.before sa.after (pub 0).val control sa.p.parameters fieldWidth bodyCap sa.cube.stop))

local notation "ordering" => Orders.withNativeVertices tags words label team a t o
local notation "tablePosition" => fun (_ : PacketIndex) => id
local notation "rows" => physicalRow slot tags x tablePosition words label team a
local notation "cs" => teamReports tags words label team a t ordering reports
local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap

include packets

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
/-- The owned cube scan and cell scanner produce the exact chronological operands
for this physical term. Reading the authentic parsed header then gives the
positive finish receipt on every proposed common subtotal word. -/
theorem preparedFinish {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
    (alloc : ReportAllocation sa.before sa.after banks layout cs cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val mem)
    (selected : CubePacket.WordPrepared X sa.id pub mem)
    (report : supplied mem (cellEnd cs cursor) (cursor).descriptors (cellOperands cs cursor))
    (count : (mem ((pub 0).val+35)).val=(cellOperands cs cursor).length)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count ≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap teams sa.dim width)
    (placed : A.next ≤ sa.cube.header.header) {u v k : ℕ} (endFit : sa.endAddress w u v k<2^w)
    (teamFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ a', let i := (source a').val
      occurrencePair cs a'=(i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
      gadgets (layout).countWidth)
    (digits : ∀ c g j,(reports c).counts g j=(cells c).bank
      ((reports c).privateWires+(reports c).supplied+g.val*(layout).countWidth+j.val))
    (bounded : ∀ c,rows t c<2^w) :
    ∃ receipt : FinishInput t rows width pub mac state mem p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k = mem k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width := by
  obtain ⟨frameFit,rawLow,rawHigh,room,dimFit,localFit,_⟩ := finishSeedRoom sa A headerSize placed endFit
  rw [←frame] at frameFit rawLow
  have fresh : sa.after.fresh<2^w := (Nat.le_add_right sa.after.fresh (2*sa.after.bound.operands)).trans_lt localFit
  have actual (j : Fin (ordering).nVertex) :
      sa.id (((X).visits j).entry D)=(pathPacketID tablePosition a ((ordering).vertices j).val).val := by
    rw [codes]
    exact congrArg Fin.val (nativeVisit_id (d':=sa.cube.scanner (pub 0).val t.val (data).axis.val sa.cube.rowSelectorBits)
      sa.cube.header.packetBase sa.cube.singleBank team a label t rfl id j)
  have equalIDs : (fun j => sa.id (((X).visits j).entry D))=
      (fun j : Fin (ordering).nVertex => (pathPacketID tablePosition a ((ordering).vertices j).val).val) := funext actual
  obtain ⟨es,s,mt,prepare,clock,_,suppliedRows,total,cap,sep,kept⟩ :=
    gadgetOperands sa pub (Fin.val ∘ team) t.val D data alloc bankStart bankCount bankStride rfl rfl
      mac state mem selected report count parsed.seed.words.1 parsed.parameters vertexCap digitsFit frameFit fresh
      (fun i => (codes _).symm ▸ (id (((X).visits i).entry D)).isLt) dimFit.le
  erw [equalIDs] at suppliedRows total cap sep
  let receipt := finishReceipt slot tags x tablePosition words label team a t ordering uses cells packets reports p
    sa.after pub mac state s mem mt es cursor raw (sa.cube.stop+1) prepare parsed.seed kept frameFit rawLow rawHigh room
    teamFit widthFit wpos useBit siteID source align fields digits parsed.subtotal bounded suppliedRows total cap sep
  exact ⟨receipt,rfl,rfl,rfl,kept,clock⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedFinishSizes
section
/-! # The actual owned cube vertices and original power slots charged after the private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Crossing BorderVNP.Cube Physical Padding.Banks Cube.TeamRows TeamRowClock FiniteEvaluator VPVNP.BurstRAM
open Evaluator.ScheduleClock
open scoped Classical BigOperators

variable {w : ℕ} (sa : Layout) (pub : Arg → Word w) (owner : Fin sa.cube.header.d → ℕ) (R : ℕ)
    (u : Fin (R+1)) (demand : ℕ) (data : Data sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b
        sa.cube.h sa.cube.K sa.cube.s) (before after : ℕ → ℕ)
local notation "groups" => sa.cube.header.d
local notation "scan" => sa.cube.scanner (Fin.val (pub 0)) u.val data.axis.val sa.cube.rowSelectorBits
local notation "weights" => LocalRow.weightLayout sa.cube (Fin.val (pub 0)) data.axis.val
local notation "teams" => LocalRow.teamLayout sa.cube R

/-- Every reference actually emitted for this team's signed cube tally was
visited in the physical group scan. Its local budget uses exactly the groups
assigned by the checked owner memory. -/
theorem gadgetLookup_visited_le {Operand : Type*} [Fintype Operand]
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    {label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d}
    {recv : Operand → Fin sa.cube.cells} {incoming : Operand → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams before after)
    (image : GroupWeights.PhysicalImage weights before sa.cube.header.blocks sa.cube.b sa.cube.K sa.cube.h
      decl label recv incoming) (stored : ∀ i : Fin groups, owner i = after ((teams).owners+i.val))
    (X : ℕ) (positive : 0 < sa.cube.h*sa.cube.b) (alphabet : 0<groups)
    (pass : (TeamBudget.Layout.mk (R+1) X (teams).totals).Passes after) :
    (gadgetLookup sa pub owner u.val demand data).frame.count ≤
      physicalCoefficient sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s * ((groups^(sa.cube.n+1))^2+X) := by
  let cap := groups*groups
  have seen := CubeTriple.prefix_length (l:=scan) data.axis sa.cube.header.blocks owner cap le_rfl
  have full : CubeTriple.visited data.axis sa.cube.header.blocks owner u.val cap =
      CubeVisits.teamList data.axis sa.cube.header.blocks owner u.val := by
    simp only [CubeTriple.visited,CubeVisits.teamList,List.take_of_length_le (show (List.finRange (groups*groups)).length ≤ cap by simp [cap])]
  change (CubeTriple.visited data.axis sa.cube.header.blocks owner u.val cap).length =
    vertexPrefix scan (wordOwner owner) sa.cube.n sa.cube.header.blocks cap at seen
  change (CubeVisits.teamList data.axis sa.cube.header.blocks owner u.val).length ≤ _
  rw [←full,seen]
  have names : vertexPrefix scan (wordOwner owner) sa.cube.n sa.cube.header.blocks cap =
      vertexPrefix scan (fun i => after ((teams).owners+i)) sa.cube.n sa.cube.header.blocks cap := by
    unfold vertexPrefix
    apply Finset.sum_congr rfl
    intro j hj
    let i : Fin (groups*groups) := ⟨j,Finset.mem_range.mp hj⟩
    have word : wordOwner owner (j/groups) = after ((teams).owners+j/groups) := by
      change wordOwner owner i.divNat.val = after ((teams).owners+i.divNat.val)
      simpa only [wordOwner,dite_eq_left i.divNat.isLt,Fin.eta] using stored i.divNat
    exact congrArg (fun v => if v = u.val ∧ j/groups ≠ j%groups then
      strictVertices sa.cube.n groups sa.cube.header.blocks else 0) word
  rw [names]
  exact (vertexPrefix_le_roleTicks scan (fun i => after ((teams).owners+i)) sa.cube.n sa.cube.header.blocks
    sa.cube.b sa.cube.h sa.cube.K sa.cube.s (d:=groups) rfl decl.1).trans
    (checkedTeamTicks_le_sq scheduled image u scan rfl rfl X sa.cube.s positive alphabet pass)

end RoutingISA.SignedTaskArena

namespace DiagonalTallyCellReports

open Diagonal.CellEntries
open scoped BigOperators

/-- Each unary operand occupies one cell, bundle and marked copy ordinal. -/
theorem teamWeighted_eq_card {l : ReportLayout} (cs : List (ReportCell l)) :
    teamWeighted cs = Fintype.card (UseOccurrence cs) := by
  rw [occurrence_card]
  simp only [←List.sum_ofFn]
  have inner (c : ReportCell l) :
      (List.ofFn (fun j : Fin c.bundles.length => c.bundles[j].useCount)).sum = weightedCopies c.bundles :=
    congrArg List.sum (List.ofFn_getElem_eq_map c.bundles ReportBundle.useCount)
  simp_rw [inner]
  exact (congrArg List.sum (List.ofFn_getElem_eq_map cs (fun c => weightedCopies c.bundles))).symm

/-- The expanded count of unary operands at an owning team fits the global
original slot roster, even when some unchecked shared report bits are zero. -/
theorem teamWeighted_le_powerSlots {l : ReportLayout} {Team Param : Type} [Fintype Team] [Fintype Param]
    {B : ℕ} (cs : List (ReportCell l)) (toSlot : UseOccurrence cs ↪ PowerSlot Team Param B) :
    teamWeighted cs ≤ Fintype.card (PowerSlot Team Param B) := by
  rw [teamWeighted_eq_card]
  exact Fintype.card_le_of_injective _ toSlot.injective

/-- Embed the work positions of a local returning report into its actual
reserved capacity, using the complete physical owned-cell permutation. This
counts arbitrary locally received words before any cross-team acceptance. -/
noncomputable def ReportAllocation.ownedUseSlots {l : ReportLayout} {p : DiagonalTallyAllocation.BeforeTasks}
    {a : DiagonalTallyAllocation.AfterTasks} {banks : BorderVNP.RoutingISA.CellBanks.Layout}
    {q : ReportCursor} {cs : List (ReportCell l)} (space : ReportAllocation p a banks l cs q)
    {C R H B : ℕ} (owner : Fin C → ℕ) (u : ℕ) (reports : Fin C → ReportCell l)
    (order : Fin cs.length ≃ {c : Fin C // owner c=u})
    (grouped : ∀ j, cs[j].bundles=(reports (order j).val).bundles) (reserved : a.bound.uses ≤ R*(H*B)) :
    ((c : {c : Fin C // owner c=u}) × UsePositions (reports c.val).bundles) ↪
      PowerSlot (Fin R) (Fin H) B := by
  classical
  let slots := PowerSlot (Fin R) (Fin H) B
  let retained : UseOccurrence cs ≃ ((c : {c : Fin C // owner c=u}) × UsePositions (reports c.val).bundles) :=
    (Equiv.sigmaCongrRight fun i => Equiv.cast (congrArg UsePositions (grouped i))).trans
      (Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // owner c=u} => UsePositions (reports c.val).bundles) order)
  have fits : Fintype.card (UseOccurrence cs) ≤ Fintype.card slots := by
    rw [←teamWeighted_eq_card]
    simpa only [slots,PowerSlot,Fintype.card_prod,Fintype.card_fin] using space.uses.trans reserved
  exact retained.symm.toEmbedding.trans ((Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb fits |>.trans (Fintype.equivFin slots).symm.toEmbedding))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankProgramCapacity
section
/-! # Descriptor and expanded capacity of the same genuine site program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Public words and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem bankRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.bankFields,Subdivision.publicProgramData] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its public fields and its separate expanded load. -/
theorem flatPrivatePrograms_bankRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.publicNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.bankFields.prior current.bankFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.publicNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_public_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := bankRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))


end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end
