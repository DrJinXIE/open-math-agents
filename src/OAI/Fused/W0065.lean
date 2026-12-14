-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0010
import OAI.Fused.W0051
import OAI.Fused.W0031
import OAI.Fused.W0043
import OAI.Fused.W0042
import OAI.Fused.W0032
import OAI.Fused.B0298x0
import OAI.Fused.W0054
import OAI.Computability.BorderVNP.PackedBankInheritedScalarBounds
import OAI.Fused.W0037
import OAI.Fused.B0390x1
import OAI.Fused.W0047
import OAI.Fused.W0056
import OAI.Fused.W0033
import OAI.Fused.W0028
import OAI.Fused.W0045

-- SOURCE OAI.Computability.BorderVNP.FiniteBottomPaidDictionary
section
/-! # One field dictionary for original and paid factors in a physical history

Fine rows and paid factors use their true field-element codes. Equal
scalars share one tally position. The one dictionary used by the finite
field processor realizes the initial programs and all later paid births.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Shortening Inherited BottomGridBank
open scoped Classical

variable (F : Type*) [Field F] [Fintype F] {E : Type*}

/-- The real finite tally slot for a paid identity entry. Equal field values
use the same position throughout the history. -/
noncomputable def scalarPaidCode (paid : E → F) (t : E) : ℕ := (Fintype.equivFin F (paid t)).val

/-- The finite scanner's dictionary returns the true paid value. -/
theorem scalarPaidCode_value (paid : E → F) (t : E) : scalarValue F (scalarPaidCode F paid t) = paid t :=
  scalarValue_code (paid t)

omit [Field F] in
/-- Every paid table row lies inside the actual field processor's report vector. -/
theorem scalarPaidCode_lt (paid : E → F) (t : E) : scalarPaidCode F paid t < Fintype.card F :=
  (Fintype.equivFin F (paid t)).isLt

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
variable (T : N.Tables F) (copies capFine : ℕ) (fit : ∀ v, GridBoxes.stride N cell v ≤ capFine)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "birth" => finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID

/-- The genuine bottom pack at the input of a normalized history. -/
noncomputable abbrev bottomPack : Pack D A (fun a => copies*width a) F :=
  ⟨BottomRepeat.wide G copies,repeatedTable N cell position pack width owner lane aligned T copies⟩

/-- The private lineages begin at the actual sparse field directories and
carry their concrete incidence sizes. -/
noncomputable def bottomPrograms : Site.Programs (BottomRepeat.wide G copies) :=
  fun v => Site.Lineage.start (birth v T copies capFine (fit v)) rfl

/-- Every bottom lineage satisfies the joint field invariant used by the
stage installation theorem, with all original and paid codes realized. -/
theorem bottomPrograms_models :
    Site.Programs.FieldModels (bottomPack F N cell position pack width owner lane aligned T copies)
      channelID groupID (bottomPrograms F N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID T copies capFine fit) (scalarValue F) := fun v =>
  ⟨finiteBorn_local N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v),
    finiteBorn_models N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v T copies capFine (fit v)⟩

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedLookupWriter
section
/-! # Signed field lookup operands at the actual routing writer

The chosen joint reference spells the signed task arena's five field lookup
words and four fixed table pointers. The verified nine-stage public prefix
retains these low frame cells. The data compiler then writes the descriptor
rows and publishes their count, giving the pointer words on the actual input
of the shared writer and at the returned transmission.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open LocalRow TeamContraction DiagonalTallyPacketEmit Transmission

variable {w width : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
variable (D : Packing.Directory.Layout) (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {f : BroadcastFrame} {copy : List Bool}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
local notation "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell
local notation "boot" => ExtendedFrame.installed m (Fin.val (pub 0)) (task.extension raw team subtotal old)
local notation "idBase" => CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s

private theorem joint_operand (pins : BootPins pub f ext copy m)
    (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
    readings m ((pub 0).val+j) = readings boot ((pub 0).val+j) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at field
  have fit : j-31 < 81 := by omega
  let i : Fin 81 := ⟨j-31,fit⟩
  have place : (pub 0).val+31+i.val=(pub 0).val+j := by dsimp [i]; omega
  have actual := (pins.extension i).trans (signedProfileExtension_lookupWord task old D origin edges cells raw team subtotal
    fresh profile gates outputs bits off ell i (by dsimp only [i]; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
  exact congrArg Fin.val (place ▸ actual.trans (ExtendedFrame.installed_at m (pub 0).val _ i).symm)

variable (H : WriterHistory task.cube.n width pub mac r m es t mt)

/-- The primary frame words at the true shared writer entry equal those in the
original signed packet. The prefix certificate is checked on this history's
actual prefix, followed by its real data descriptor writer. -/
theorem WriterHistory.signed_lookup_fields (template : Frame) (visits : ℕ)
    (pins : BootPins pub f ext copy m) (room : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (controls R : ℕ) (axis : Fin (task.cube.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    {ticks : ℕ} {ok : Prop} (cert : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks ok
      (fun z => NativeEntry task.cube (pub 0).val controls axis R input (readings m) z.mem ∧ P z.mem))
    (ready : DataReady pub H.dataInput)
    (records : (DataWriter.layout (readings pub) (readings H.dataInput)).output=task.cube.records) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) ∧
      CubeConstants.Fields (CubeConstants.inArena template task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
        (pub 0).val idBase (readings H.sharedInput) := by
  have native := (cert.sound H.prefixRun).2.1
  have before (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
      readings H.sharedInput ((pub 0).val+j)=readings boot ((pub 0).val+j) := by
    have bounds : j<112 ∧ j≠13 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      omega
    have low := (Nat.add_lt_add_left bounds.1 (pub 0).val).trans_le primary
    have keep : H.sharedInput ((pub 0).val+j)=H.dataInput ((pub 0).val+j) := by
      rw [H.dataImage ready,DataWriter.publish,Function.update_of_ne (Nat.add_left_cancel.mt bounds.2),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (records ▸ low.trans_le (secondary_le_records task.cube)))]
    exact (congrArg Fin.val keep).trans ((native.low _ low).trans
      (joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell pins j field))
  have lookup := task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room
  obtain ⟨zero,one,rec,ids⟩ := task.constantFields_at_boot template (pub 0).val raw team subtotal m old room
  refine ⟨lookup.transfer (fun j hj => before j ?_), (before 81 (by decide)).trans zero,(before 82 (by decide)).trans one,
    (before 79 (by decide)).trans rec,(before 47 (by decide)).trans ids⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer and returned transmission retain the actual four signed
table pointers in the memory where the native installer starts. -/
theorem SharedWriters.returned_constant_fields (writer : SharedWriters f g src) (a : CubeArena.Layout)
    (frame count : ℕ) (tab : f.table = a.table frame count) (primary : frame+112 ≤ a.header.header)
    (fr : g.frame = frame) (template : Frame) (idBase : ℕ) (u : Fin (R+1))
    (fields : CubeConstants.Fields template frame idBase (src u)) :
    CubeConstants.Fields template frame idBase (readings (H u).history.val.2.2) := by
  have keep (j : ℕ) (lo : j<112) (diff : j≠13) := writer.returned_static a frame count tab u (frame+j)
    (((Nat.add_lt_add_left lo frame).trans_le primary).trans_le (Evaluator.secondary_le_records a))
    (by rw [fr]; exact Nat.add_left_cancel.mt diff)
  exact ⟨(keep 81 (by decide) (by decide)).trans fields.1,(keep 82 (by decide) (by decide)).trans fields.2.1,
    (keep 79 (by decide) (by decide)).trans fields.2.2.1,(keep 47 (by decide) (by decide)).trans fields.2.2.2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeDictionary
section
/-! # Complete signed field cube histories from the actual returned transmission

Fix the exterior transmission and its decoded common rows. The signed
initializer and native team traversal run from the actual routing endpoint.
Their full return tuples are in bijection with the remaining private choices.
The task and lookup addresses include the genuine sparse fragment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ group
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "fresh" => CubeArena.Layout.stop ar
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

set_option maxHeartbeats 1600000 in
/-- All physical installer and owned-group paths on the observed exterior
and true signed allocation are represented exactly once. Their final lookup
operands and entire field product correspond to their recovered raw term. -/
theorem signed_route_dictionary
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) ((mac) u) ((regs) u) ((original) u)),
      ∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            (∀ x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth), group (x.row axis).1=u →
              (V.bankData R next packet single).Holds out.val.2.2 x) ∧
            (∃ mid : Memory w, CubeTriple.Readback
              (l:=(ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits)
              (V.bankData R next packet single) number (ar).powerBase (ar).vertexBase (ar).publicBase mid out.val.2.2 ∧
              ∀ a < fresh, mid a=(original) u a)) ∧
          (∏ u, ∏ i, (Y u).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let fr (u : Fin (R+1)) := (sa).lookupFrame (V.teamPairs R raw u).length
  let A := V.bankData R raw packet single
  have space (u : Fin (R+1)) : readings ((pub) u) 0+112 ≤ fresh ∧ CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w := by
    have cap := (congrArg List.length (V.numbered_pairs R raw u)).symm ▸ CubeAllocation.team_count ar axis number u.val
    obtain ⟨lo,ds,_,_,rf,ids,top⟩ := (sa).lookup_rooms A rfl cap (reportCap u) digits (room u).primary word
    exact ⟨lo,ds.trans_lt (by omega)⟩
  have loadedFields u := writer.returned_constant_fields ar (readings ((pub) u) 0) count (tab u) (room u).primary
    (frame u) _ ptr u (fields u)
  have one (u : Fin (R+1)) : ∃ x : Evaluator.Returns (CubeDeck.install table) ((pub) u) ((mac) u) ((regs) u) ((original) u),
      DiagonalResidueRAM.TraceOK x.val.1 [] x.val.1.length ∧ traceCost x.val.1 ≤ (CubeDeck.install table).slots ∧
        CubeDeck.At table (fr u) fresh (readings x.val.2.2) ∧ ∀ a < fresh, x.val.2.2 a=(original) u a := by
    obtain ⟨es,z,mz,run,cost,deck,keep,clean⟩ := CubeDeck.install_run table (fr u) fresh ((pub) u) ((mac) u) ((regs) u)
      ((original) u) (space u).1 (space u).2 wide (loadedFields u)
    exact ⟨⟨(es,z,mz),run⟩,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,cost,deck,keep⟩
  choose init ok cost deck kept using one
  let loaded (u : Fin (R+1)) := (init u).val.2.2
  let scan (u : Fin (R+1)) := (ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits
  let actual := (ar).header.header+13
  let claim := (ar).header.header+13+(ar).header.entries
  have setup (u : Fin (R+1)) : PhysicalSetup (l:=scan u) A number (ar).powerBase (ar).vertexBase (ar).publicBase actual claim
      (decl).2 ((pub) u) (loaded u) := by
    have fit := CubeDeck.fits table (fr u) fresh (readings ((pub) u) 0) (space u).1 (space u).2 wide
    obtain ⟨metadata,received⟩ := writer.replayInputs_after_install ar decl group symbols u (fr u) (CubeDeck.entry table) count
      banks spacing (room u) (tab u) (frame u) (scanner u) fit (loadedFields u) (init u).property
    exact (ar).replaySetup (V.owners R) Fin.valEmbedding raw.1 u ((pub) u) (loaded u) decl (delivery.receivedRows g group)
      rfl emits (room u) metadata received
  have primary (u : Fin (R+1)) (j : ℕ) (low : j<112) (other : j≠13) :
      readings (loaded u) (readings ((pub) u) 0+j)=src u (readings ((pub) u) 0+j) := by
    have a := (Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (room u).primary
    have keep := congrArg Fin.val (kept u _ ((Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (space u).1))
    exact keep.trans (writer.returned_static ar (readings ((pub) u) 0) count (tab u) u _
      (a.trans_le (Evaluator.secondary_le_records ar)) (by rw [frame u]; exact Nat.add_left_cancel.mt other))
  have originalFrame (u : Fin (R+1)) : Frame.resident {(fr u) with count:=readings (loaded u) (readings ((pub) u) 0+46)}
      (readings ((pub) u)) (readings (loaded u)) := by
    obtain ⟨ds,_,rf,wd,vt⟩ := pointers u
    obtain ⟨z,o,rec,_⟩ := fields u
    exact ⟨rfl,(primary u 78 (by decide) (by decide)).trans (scanner u).triples,(primary u 79 (by decide) (by decide)).trans rec,
      (primary u 80 (by decide) (by decide)).trans rf,(primary u 45 (by decide) (by decide)).trans ds,
      (primary u 81 (by decide) (by decide)).trans z,(primary u 82 (by decide) (by decide)).trans o,
      (primary u 83 (by decide) (by decide)).trans wd,(primary u 84 (by decide) (by decide)).trans vt⟩
  obtain ⟨E,cert⟩ := V.native_owned_dictionary R raw scan (fun _ => packet) (fun _ => single) (fun _ => (ar).powerBase)
    (fun _ => (ar).vertexBase) (fun _ => (ar).publicBase) (fun _ => actual) (fun _ => claim) (decl).2 pub mac
    (fun u => (init u).val.2.1) loaded setup
  let c := ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply
  let J := Equiv.piCongrRight (fun u => CubeDeck.prepend table c (init u))
  refine ⟨E.trans J,fun f => ?_⟩
  let next := V.withPrivate R raw f
  obtain ⟨teams,product⟩ := cert f
  constructor
  · intro u
    obtain ⟨bits,charge,read,_⟩ := teams u
    have ready := V.signed_cube_of_readback R next u header profile cells cables maxRows stride table params ((pub) u)
      (loaded u) (E f u).val.2.2 (offsets u) (control u) read (deck u) (originalFrame u)
      ((primary u 47 (by decide) (by decide)).trans (fields u).2.2.2)
      ((primary u 71 (by decide) (by decide)).trans (pointers u).destination) (room u).primary word (reportCap u) digits
    change DiagonalResidueRAM.TraceOK ((init u).val.1++(E f u).val.1) _ ((init u).val.1++(E f u).val.1).length ∧
      traceCost ((init u).val.1++(E f u).val.1) ≤ _ ∧ _
    exact ⟨by simpa only [List.nil_append,List.length_append] using (ok u).append bits,
      (RAMBuckets.cost_append ..).trans_le (Nat.add_le_add (cost u) charge),ready.1,ready.2,
      fun x own => read.views x (congrArg Fin.val own),loaded u,read,kept u⟩
  · refine (Finset.prod_congr rfl fun u _ => ?_).trans product
    exact V.cubeInputs_product R next u packet _ rfl table fresh _ fixed

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteProduct
section
/-! # Native field contraction at a returned physical routing assignment

All teams read the actual common transmission words. Their constant installers
and owned-group scans identify the distributed private payload fiber. Each
remaining field continuation starts in its own verified memory, on the
fragment-inclusive task allocation and the true residual clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local notation "ar" => planArena L R header profile cells cables maxRows stride
local notation "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ group
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "fresh" => CubeArena.Layout.stop ar
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local notation "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local notation "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local notation "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local notation "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local notation "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

variable (length : ℕ) (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock length
local notation "actual" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

section Codec

variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "cactual" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_stage
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel assembled ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) := by
  obtain ⟨E,hE⟩ := V.signed_route_dictionary R raw header profile cells cables maxRows stride table params
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits fixed
  let cast (u : Fin (R+1)) : Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) ((mac) u) ((regs) u) ((original) u) ≃
      Evaluator.Returns (CubeTriple.installGroups table) ((pub) u) cactual ((regs) u) ((original) u) :=
    Equiv.subtypeEquivRight fun _ => by change Runs _ (H u).macros _ _ _ _ _ _ ↔ Runs _ cactual _ _ _ _ _ _; rw [model u]
  let live := E.trans (Equiv.piCongrRight cast)
  refine ⟨live,?_,?_⟩
  · intro f
    obtain ⟨hs,prod⟩ := hE f
    exact ⟨fun u => ⟨(hs u).1,(hs u).2.1,(hs u).2.2.1,(hs u).2.2.2.1,(hs u).2.2.2.2.1⟩,prod⟩
  · exact OwnedContinuation.routed_product_stage table length codec prep pub regs original ticks burst clock live
      (fun f u => ((hE f).1 u).2.1.trans (roomTicks u)) choice

end Preparation

set_option maxHeartbeats 1800000 in
/-- Codec-specific physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product_for
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=cactual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) cactual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) clib cret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) clib cret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_stage (codec:=codec) (prep:=prepareTasks) R raw header profile cells cables maxRows stride table params
    length ticks burst clock writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields
    wide word reportCap digits fixed model roomTicks choice

end Codec

set_option maxHeartbeats 1800000 in
/-- Physical product of bounded field-program values after the returned routing
prefix. The attained private assignment index determines every continuation
and all actual signed-arena lookup operands at the same time. -/
theorem signed_route_product
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table)
    (model : ∀ u, (H u).macros=actual)
    (roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ≤ ticks u)
    (choice : 1 ≤ clock) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) actual ((regs) u) ((original) u)),
      ((∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            ∀ x, group (x.row axis).1=u → (V.bankData R next packet single).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (Y u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight ((pub) u) lib ret fuel whole ((regs) u) ((original) u) (ticks u) burst clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight ((pub) u) lib ret fuel OwnedContinuation.code z.val.2.1 z.val.2.2 (ticks u-traceCost z.val.1) burst clock) :=
  V.signed_route_product_for (codec:=.dense) R raw header profile cells cables maxRows stride table params length ticks burst clock
    writer symbols emits count offsets control banks spacing tab frame room scanner pointers fields wide word reportCap digits
    fixed model roomTicks choice

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteReceipt
section
/-! # Physical input to a signed finite-field route and its exact path sum

The common returned delivery, all per-team pointers and program bounds are
recorded at the same decoded raw assignment. The conclusion derives the
distributed private fiber and the residual program weight from that evidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F}
variable {S : FieldSiteDirectory N T}

/-- A single reached routing branch and the shared, checked operands for its
native cube and private finite-field continuation. -/
structure SignedRouteReceipt (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (codec : Cells.Codec := .dense) where
  /-- Word width of this actual machine. -/
  w : ℕ
  /-- Address of the secondary cube header. -/
  header : ℕ
  /-- Length of the geometry profile before the cube declaration. -/
  profile : ℕ
  /-- Number of receiving cells in the common arena. -/
  cells : ℕ
  /-- Number of public cable slots. -/
  cables : ℕ
  /-- Reserved capacity of the transmission row arrays. -/
  maxRows : ℕ
  /-- Word capacity of each physical receiving-cell bank. -/
  stride : ℕ
  /-- The field deck installed by all participating teams. -/
  table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F
  /-- Report, fragment, geometry and scratch dimensions in the signed task allocation. -/
  params : SignedTaskArena.Parameters
  /-- Number of processors in each team. -/
  r : ℕ
  /-- Number of literal bits following the common validator program at each site. -/
  t : ℕ
  /-- Number of pinned Boolean inputs. -/
  d : ℕ
  /-- Number of exterior bits per processor and partner block. -/
  link : ℕ
  /-- Number of processor slots for interior wires. -/
  inner : ℕ
  /-- Common processor tape length, including padding. -/
  n : ℕ
  /-- Index type of the internal wires on a team. -/
  Edge : Type
  /-- Placement of program, literal, exterior and internal wire slots. -/
  G : Wiring R r t d link inner n Edge
  /-- Values of the pinned input bits. -/
  pin : Fin d → Bool
  /-- Common exterior Boolean wire assignment. -/
  ext : Exterior R r link → Bool
  /-- Layout of the two transmission legs and the shared prefix. -/
  wire : WireLayout (R+1) r link
  /-- The private and live rows decoded by the native demand producer. -/
  dir : Packing.Directory.Layout
  /-- Private-row placement as a cell number and relative word offset. -/
  pp : ℕ → ℕ × ℕ
  /-- Live-row placement as a cell number and relative word offset. -/
  lp : ℕ → ℕ × ℕ
  /-- The team assigned to a receiving cell. -/
  owner : ℕ → Fin (R+1)
  /-- Start of the destination banks of the completed delivery. -/
  origin : ℕ
  /-- Width between consecutive banks of that delivery. -/
  sendStride : ℕ
  /-- The complete native histories and pin layouts at the routing return. -/
  H : Fin (R+1) → TeamHistory w
  /-- Each team's prepared pin layout. -/
  pins : Fin (R+1) → Pins.Layout
  /-- Actual returned histories for the physical routing table. -/
  delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins
  /-- Layout used by the common-row writer. -/
  g : SharedRows.Layout
  /-- Word memories from which the teams wrote their common rows. -/
  src : Fin (R+1) → ℕ → ℕ
  /-- Team whose reference words identify the transmitted symbols. -/
  anchor : Fin (R+1)
  /-- Number of populated transmission records. -/
  count : ℕ
  /-- Each team's pointer to the geometry offset table. -/
  offsets : Fin (R+1) → ℕ
  /-- Each team's pointer to its signed task controls. -/
  control : Fin (R+1) → ℕ
  /-- Input length determining the installed macro interpreter clock. -/
  length : ℕ
  /-- Native instruction budget of each team. -/
  ticks : Fin (R+1) → ℕ
  /-- Maximum number of addressed words in one native call burst. -/
  burst : ℕ
  /-- Maximum number of private Boolean choices at any instruction in a bounded trace. -/
  clock : ℕ
  /-- Source evidence of the two actual native writers and the common transmitted symbols. -/
  writer : SharedWriters delivery g src
  symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1) (V.owners R raw.1.1)
  emits : sharedWords (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1)
    (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g (V.owners R raw.1.1)
  /-- Group streams, public directory and scanner words in the actual signed arena. -/
  banks : g.banks=(planArena L R header profile cells cables maxRows stride).pairBase
  spacing : g.stride=(planArena L R header profile cells cables maxRows stride).pairStride
  tab : ∀ u, delivery.table=(planArena L R header profile cells cables maxRows stride).table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  room : ∀ u, (planArena L R header profile cells cables maxRows stride).ReplayRoom w (readings (H u).pub 0)
  scanner : ∀ u, (planArena L R header profile cells cables maxRows stride).ScannerWords (readings (H u).pub 0) u.val
    (chosen L.bitWidth L.supply raw.1.1).val (Fin.val ∘ V.owners R raw.1.1) (readings (H u).pub) (src u)
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1).2
  /-- Published lookup pointers and four field-deck words in each reached memory. -/
  pointers : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    ∀ u, LookupPointers (sa.lookupFrame (V.teamPairs R raw u).length) sa.after.ids (readings (H u).pub 0) (src u)
  fields : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    let fresh := (planArena L R header profile cells cables maxRows stride).stop
    ∀ u, let f := sa.lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings (H u).pub 0) (CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply) (src u)
  /-- Physical address, actual count and bit-width limits of the lookup. -/
  wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w
  word : (signedPlanArena L R header profile cells cables maxRows stride table params).after.packed ≤ 2^w
  reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices
  digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth
  /-- Every path uses the public packet's fixed field table. -/
  fixed : ∀ p, L.table p=table
  /-- The chosen codec and native clock install the executed team macros. -/
  model : ∀ u, (H u).macros=TeamSiteEvents.macros (w:=w) (Cells.library F codec) (CompactMachine.nativeClock length)
  /-- The whole installation and owned-group prefix fits its team's clock. -/
  roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride
    (fun j => (H j).pub) u ≤ ticks u
  choice : 1 ≤ clock

namespace SignedRouteReceipt

variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec}
variable (a : SignedRouteReceipt V R raw codec)

/-- Cube header and receiving bank layout of the actual routing history. -/
noncomputable abbrev arena := planArena L R a.header a.profile a.cells a.cables a.maxRows a.stride

/-- Complete signed allocation, including the fragment and report regions. -/
noncomputable abbrev signedArena := signedPlanArena L R a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

/-- Public argument words, by team. -/
abbrev pub (u : Fin (R+1)) := (a.H u).pub

/-- Registers reached on the actual native route, by team. -/
abbrev regs (u : Fin (R+1)) := (a.H u).history.val.2.1

/-- Memory reached on the actual native route, by team. -/
abbrev original (u : Fin (R+1)) := (a.H u).history.val.2.2

/-- The installed macros for this route's true cell decoder and length. -/
noncomputable abbrev macros := TeamSiteEvents.macros (w:=a.w) (Cells.library F codec) (CompactMachine.nativeClock a.length)

/-- Lookup operands indexed by the actual distributed private choice. -/
noncomputable abbrev inputs (f : CubeTriple.Fiber raw.1.2) (u : Fin (R+1)) :=
  V.signedInputs R (V.withPrivate R raw f) u a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock a.length

set_option maxHeartbeats 1800000 in
/-- The real installer and owned-group returns form exactly the private fiber.
The product of bounded machine sums uses those same histories, with each
prefix's actual cost subtracted before the private continuation. -/
noncomputable abbrev Product (prep : Code) : Prop :=
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
        (a.pub u) a.macros (a.regs u) (a.original u)),
      ((∀ f, let next := V.withPrivate R raw f
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install a.table).slots+
              V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u ∧
            CubePacket.Prepared (a.inputs f u) (a.pub u) out.val.2.2 ∧
            CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u)) ∧
            ∀ x, group (x.row axis).1=u →
              (V.bankData R next a.arena.header.packetBase a.arena.singleBank).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (a.inputs f u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq prep privateReturns)) (a.regs u) (a.original u) (a.ticks u) a.burst a.clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2
            (a.ticks u-traceCost z.val.1) a.burst a.clock)

set_option maxHeartbeats 1800000 in
/-- Split the native installation and group program from an arbitrary actual
private task stage, retaining the precise residual budgets. -/
theorem product_stage (prep : Code) : a.Product prep :=
  V.signed_route_product_stage (prep:=prep) (codec:=codec) R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params
    a.length a.ticks a.burst a.clock a.writer a.symbols a.emits a.count a.offsets a.control
    a.banks a.spacing a.tab a.frame a.room a.scanner a.pointers a.fields a.wide a.word a.reportCap a.digits
    a.fixed a.model a.roomTicks a.choice

/-- The signed product for the finite evaluator's standard task preparation. -/
theorem product : a.Product prepareTasks := a.product_stage prepareTasks

end SignedRouteReceipt

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedConstantInstall
section
/-! # Installing the signed cube dictionary on the actual returned shared routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical DiagonalTallyPacketEmit
open private detOfUnsigned from OAI.Fused.B0323x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "ids" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

include writer in
/-- The physical route copies all constant pointers through to the real
installer. Each actual installation is unique and preserves the published
four-array image with its own clock charge. The decoded values may be zero. -/
theorem SharedWriters.signedInstallOnRoute
    (physical : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (initial : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) ids (src u))
    (low : ∀ u, readings (H u).pub 0+112 ≤ ar.header.header)
    (privateRegion : ∀ u, readings (H u).pub 0+112 ≤ ar.stop)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (total : CubeConstants.arenaEnd ar.stop id < 2^w) (values : CubeConstants.valueBound id < 2^w) :
    ∀ u, let base := readings (H u).pub 0
      let before := (H u).history.val.2.2
      CubeConstants.Fits pack w base ids id ∧ CubeConstants.Fields pack base ids (readings before) ∧
      ∃! z : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 before,
        traceCost z.val.1 ≤ (CubeConstants.install id).slots ∧
          readings z.val.2.2 = CubeConstants.image pack ids id (readings before) := by
  intro u base before
  have fit := CubeConstants.inArena_fits template ar.stop base id (privateRegion u) total values
  have fields := writer.returned_constant_fields ar base count (physical u) (low u) (frame u) pack ids u (initial u)
  obtain ⟨es,s,m,h,cost,image⟩ := CubeConstants.install_run (H u).pub (H u).macros
    (H u).history.val.2.1 before pack ids id fit fields
  refine ⟨fit,fields,⟨(es,s,m),h⟩,⟨cost,image⟩,?_⟩
  intro z _
  obtain ⟨trace,reg,ram⟩ := z.property.unique_of_deterministic
    (detOfUnsigned _ (CubeConstants.install_unsigned id).1) h
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldScalarBounds
section
/-! # Relative scalar bounds after restoring the old field site's supplied intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew CellSparse FiniteDiagonal

/-- A staged zero or equality row contains only unit tags, its width, and
the actual starting positions of the selected old and new intervals. -/
theorem Interval.marked_le (p : Interval) (s : Site) {n : ℕ} (old : p.oldStart+p.width ≤ s.incoming)
    (new : ∀ j, p.source=some j → j+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  cases h : p.source with
  | none =>
    rw [Interval.record,h] at ha
    change a ∈ [(Kind.plain,0),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),(.plain,0),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [Site.size] <;> omega
  | some j =>
    rw [Interval.record,h] at ha
    exact Slice.marked_le ⟨p.oldStart,j,p.width⟩ s old (new j h) a ha

/-- The maximum of the previous scalar bound and the actual successor site
extent controls all retained and newly appended row operands. -/
theorem stage_scalarBound (s : Site) {n U : ℕ} (before : s.ScalarBound U) (runs : List Interval)
    (read : Fin s.incoming → Option (Fin n)) (cover : Covers runs read) :
    (stage s n runs).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [Site.markedWords,stage_rows,List.flatMap_append,List.mem_append] at ha
  rcases ha with old | extra
  · exact (before a old).trans (le_max_left ..)
  · obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp extra
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact (p.marked_le s (cover.oldFit p hp) (cover.newFit p hp) a h).trans (le_max_right ..)

variable {D : ℕ} {A P Free Cable U : Type} [Fintype A] [Fintype P] [Fintype Cable] [Fintype U]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

/-- Apply the scalar bound to the actual private sewn site. The published
incoming widths and the genuine `programRead` provide every interval bound. -/
theorem sewnSite_scalarBound (v : N.Site) {bound : ℕ} (old : (S.site v).ScalarBound bound) :
    (site₀ v).ScalarBound (max bound (max 1 (site₀ v).size)) :=
  let f := programRead N lane B gw freeLane owner aligned edge port S v
  stage_scalarBound (S.site v) old (intervals f) f (intervals_cover f)

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteReject
section
/-! # Zero field contribution when the shared routing words cannot be decoded

A shared route may return before any team runs the private owned-group
instructions. Every complete family of subsequent returns must reproduce
a genuine checked declaration and the exact received shared rows. If this
pair is absent, at least one team's sum over owned-group returns is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical

variable {Team : Type*} [Fintype Team] {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Team → Arg → Word w) (regs : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- If the actual private prefixes cannot all return, one of the local
bounded sums has no terms. This applies for every choice of residual clocks. -/
theorem zero_of_no_tuple (empty : ((u : Team) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) → False) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock) = 0 := by
  have miss : ¬ ∀ u, Nonempty (Evaluator.Returns head (pub u) mac (regs u) (mem u)) :=
    fun complete => empty (fun u => Classical.choice (complete u))
  obtain ⟨u,none⟩ := not_forall.mp miss
  apply Finset.prod_eq_zero (Finset.mem_univ u)
  rw [group_sum_stage table length codec prep (pub u) (regs u) (mem u) (ticks u) burst clock]
  exact Finset.sum_eq_zero (fun p _ => (none ⟨p.val⟩).elim)

end FiniteEvaluator.OwnedContinuation

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows FiniteEvaluator RoutingISA TeamContraction VPVNP.BurstRAM
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (header profile cells cables maxRows stride : ℕ)
local notation "ar" => planArena L R header profile cells cables maxRows stride
variable (decl : LengthDeclaration L.dimension L.alphabet) (group : Fin L.alphabet → Fin (R+1))
variable (shared : Symbols L.alphabet → List Bool)

omit [Fintype F] in
/-- The declaration and shared words read by a genuine complete joint family
belong to the exact finite received class of the selected field network. -/
theorem observed_received (family : TeamRows.Returns (Fin (R+1)) ar w)
    {q : NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)}
    (actual : ObservedOwned ar decl group family (V.owners R) shared q) :
    (decl,shared) ∈ Set.range (V.receivedWords R) := by
  let z := Assignment.Routed.wordsEquiv (V.owners R) L.bitWidth L.supply q
  have all := (Assignment.Routed.realizes_iff (V.owners R) Fin.valEmbedding (family.layout ar Fin.valEmbedding decl)
    (fun _ => (ar).header.packetBase) (fun _ => (ar).singleBank) (fun _ => rfl) (fun _ => rfl) q (family.observed ar decl shared)).mp actual.observed
  exact ⟨z,congrArg (fun z => (z.declaration,z.shared)) all⟩

variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (length : ℕ) (codec : Cells.Codec) (prep : Code)
variable (pub : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
variable (ticks : Fin (R+1) → ℕ) (burst clock : ℕ)
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prep privateReturns)

/-- A fixed physical broadcast absent from the received public fibers has
zero weight. The reconstructed histories supply both their observed words
and their actual decoded assignments. -/
theorem invalid_received_zero
    (recover : ((u : Fin (R+1)) → Evaluator.Returns head (pub u) mac (regs u) (mem u)) →
      ∃ family : TeamRows.Returns (Fin (R+1)) ar w, ∃ q, ObservedOwned ar decl group family (V.owners R) shared q)
    (invalid : (decl,shared) ∉ Set.range (V.receivedWords R)) :
    (∏ u, boundedWeight (pub u) lib ret fuel whole (regs u) (mem u) (ticks u) burst clock)=0 := by
  apply OwnedContinuation.zero_of_no_tuple table length codec prep pub regs mem ticks burst clock
  intro paths
  obtain ⟨family,q,observed⟩ := recover paths
  exact invalid (V.observed_received R header profile cells cables maxRows stride decl group shared family observed)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskReadback
section
/-! # The actual physical words across sparse finite task preparation

The emitter and bucket operands are constructed from the real arena and its
37 published control words. The following readbacks identify both encoded
task operands, the compressed bit bank, and the retained cube input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The earlier signed arena publication determines all stable-bucket bases,
the true number of occupied rows, and their word-address bounds. -/
noncomputable def FragmentDirectoryInput.ofPublishedSignedArena {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
    (fit : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).Fits w (readings m))
    (ptr : readings m (readings pub 0+92)=ctl) (words : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (low : readings pub 0+112≤ctl) (below : ctl+37≤a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).host.count=a.cube.cables)
    (raw : readings m (readings pub 0+9)≤a.cube.maxRows) (cells : readings m (readings pub 0+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w) : FragmentDirectoryInput pub m := by
  let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  let b := a.fragments.bucket (f.stream (readings m)).length
  obtain ⟨room,header,frame,control⟩ := FragmentArena.bucket_after_emitter a (readings m) ptr words low below cables raw high
  refine ⟨f,b,ctl,rfl,fit,?_,rfl,cells.symm,room,header,frame,control⟩
  change a.fragments.quads=readings m (readings m (readings pub 0+92)+28)
  rw [ptr]
  exact (words (28 : Fin 37)).symm

end RoutingISA.Evaluator.ScheduleClock

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable (X : Inputs pub m)

/-- The three true task-builder operands suffice for the computed compact word
publication, prior to establishing the supplemental and sparse entry conditions. -/
theorem Inputs.built_of_bucket (mac : TeamOpcode.Macros w 8) (bank : Bank w) (sorted : Memory w)
    (output : readings sorted=X.bucketImage) (frame : (pub 0).val=X.tasks.frame)
    (fields : X.tasks.Fields X.bucketImage) (room : X.tasks.Room X.bucketImage w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨_,_,built,_,_,words⟩ := TypedTaskBuilder.program_run pub mac bank sorted X.tasks frame
    (output ▸ fields) (output ▸ room)
  have actual : readings built=X.tasks.published X.bucketImage := words.trans (congrArg X.tasks.published output)
  funext a
  change (word w (X.tasks.published X.bucketImage a)).val=X.tasks.published X.bucketImage a
  exact word_val _ _ ((congrFun actual a) ▸ (built a).isLt)

/-- The actual typed word memory has exactly the seven-word task publication
computed on the stable bucket, including the global call owners and compact count. -/
theorem Inputs.built_words (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨v,_,sorted,_,_,_⟩ := run_visits X ready mac s
  exact X.built_of_bucket mac v.bucket.val.2.1 v.bucket.val.2.2 sorted ready.taskFrame ready.taskFields ready.taskRoom

/-- All words below the fragment reservations except the one published count
are retained from the actual post-report RAM. -/
theorem Inputs.bucket_below (a : ℕ) (low : a<X.fragments.layout.quads)
    (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) : X.bucketImage a=readings m a := by
  unfold Inputs.bucketImage FragmentBucket.Layout.wordImage
  simp only [not_le_of_gt pairs,not_le_of_gt triples,not_le_of_gt cursors,false_and,dite_eq_right,not_false_eq_true]
  exact FragmentArena.image_below X.fragments.layout (readings m) a low clear

/-- Words below the fragment arena, outside the task, supplemental and sparse
output rows, survive all five stages in the true returned word RAM. -/
theorem Inputs.word_below (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    (a : ℕ) (low : a<X.fragments.layout.quads) (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) (tasks : ¬X.tasks.outputAt a)
    (supp : ∀ i < X.count, (X.merge i).Outside a)
    (sparse : ∀ i < X.exterior.count, (X.owned i).Outside X.exterior i a) : ret.val.2.2 a=m a := by
  apply Fin.ext
  change readings ret.val.2.2 a=readings m a
  rw [(return_facts X ready ret).2.2,Inputs.image,SparseExterior.written_preserve X.exterior X.owned
    (readings X.patched) (i:=0) (Nat.zero_le _) a (fun j _ hj => sparse j hj)]
  change readings (Batch.written X.built X.merge X.count) a=readings m a
  have kept := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count) a (fun i _ hi => supp i hi))
  exact kept.trans ((congrFun (X.built_words ready mac s) a).trans
    ((Batch.task_published_outside X.tasks X.bucketImage a tasks).trans (X.bucket_below a low clear pairs triples cursors)))

/-- Read both published exterior operands and every actual compressed bit from
any five-stage return, at the exact task record and destination stride. -/
theorem Inputs.exterior_words (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    {original : ℕ → TypedBatch.Task} (safe : SparseExterior.Protected X.exterior X.owned original)
    (i : ℕ) (hi : i<X.exterior.count) :
    let l := X.exterior
    let o := X.owned i
    readings ret.val.2.2 (l.tasks+7*i+2)=o.dest l ∧
      readings ret.val.2.2 (l.tasks+7*i+3)=o.field.bytes.length ∧
      ∀ j : Fin o.field.bytes.length, readings ret.val.2.2 (o.dest l+j.val)=o.field.bytes[j].toNat := by
  intro l o
  have post := (return_facts X ready ret).2.2
  have later (a : ℕ) (apart : ∀ j, i < j → j < l.count → (X.owned j).Outside l j a) :
      readings ret.val.2.2 a=o.image l i (SparseExterior.written l X.owned (readings X.patched) i) a := by
    rw [post]
    exact SparseExterior.written_preserve l X.owned (readings X.patched) (i:=i+1) hi a (fun j h h' => apart j h h')
  have task (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj h => safe.row i hi j h hj.ne' k hk)
  have counter : l.counts+o.global ≠ l.tasks+7*i+2 ∧ l.counts+o.global ≠ l.tasks+7*i+3 := safe.counter i hi
  have distinct : l.tasks+7*i+2 ≠ l.tasks+7*i+3 := by omega
  constructor
  · rw [task 2 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.1.symm,
      Function.update_of_ne distinct,Function.update_self]
  constructor
  · rw [task 3 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.2.symm,Function.update_self]
  · intro j
    have separate := safe.self i hi j.val j.isLt
    rw [later _ (fun k h h' => safe.bytes i hi j.val j.isLt k h' h.ne'),SparseExterior.Owned.image,
      Function.update_of_ne separate.2.2,Function.update_of_ne separate.2.1,Function.update_of_ne separate.1]
    exact CellPacketEncode.putDigits_read _ _ _ j

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWeightedTagRead
section
/-! # The pointwise tagged read of an original weighted sparse box

Fixing the original guesses leaves exactly one compatible passing work vector
when the corresponding term is live. Every reported scalar observation in this
box has positive sign and carries no gadget identifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Inherited.Site.Programs

/-- Equality of the extracted original guess tuple is exactly agreement at
the numerical copy-stride offsets of the offset-zero birth region. -/
theorem Slab.decodeWork_eq_iff (s : Slab) (copies : ℕ) (work : Fin (copies*s.stride) → Bool)
    (guess : Fin copies → Fin s.guessed → Bool) :
    s.decodeWork copies work = guess ↔
      ∀ (i : Fin copies) (k : Fin s.guessed), extendWork work (i.val*s.stride+k.val) = guess i k := by
  have atGuess (i : Fin copies) (k : Fin s.guessed) :
      s.decodeWork copies work i k = extendWork work (i.val*s.stride+k.val) := by
    have kfit : k.val < s.stride := by
      have h := s.fineFits
      have h' := k.isLt
      simp only [Slab.stride, Slab.orig, bottomStride]
      omega
    let p := finProdFinEquiv (i,(⟨k.val,kfit⟩ : Fin s.stride))
    have ix : p.val = i.val*s.stride+k.val := by dsimp [p, finProdFinEquiv]; ac_rfl
    rw [←ix, extendWork, dite_eq_left p.isLt]
    rfl
  constructor
  · intro h i k
    exact (atGuess i k).symm.trans (congrFun (congrFun h i) k)
  · intro h
    exact funext fun i => funext fun k => (atGuess i k).trans (h i k)

end Packing.BottomReports

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ w : {u : N.Site // cell u = v}, Rule N w.val)
variable (copies capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "s" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules capFine capReport hf hc
local notation "state" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules copies capFine capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport
local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v copies
local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v copies
local notation "select₀" => selectedUses N cell siteID edgeID portID v rules
local notation "pass₀" => finePass N cell edgeID portID v rules
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

variable (input : Fin (incoming (BottomRepeat.wide
  (grouped (src := src) (dst := dst) (H := H) N cell position width owner) copies) v) → Bool)

/-- All compatible physical observations of the weighted box, including a
canonical work vector when the designated term fails. The compatibility
predicate refers only to the original independent digits. -/
noncomputable def weightedTagRead {Param Gadget : Type*} (tag : Entry Param Gadget) (number : Gadget ↪ ℕ)
    (guess : Fin copies → Fin (guessedSize N cell v) → Bool)
    (live : tag ≠ 0 ↔ (∀ i, pad (slice₀ input i)) ∧ ∀ i, pass₀ (guess i) (fine₀ input i))
    (empty : (counters tag).2 = 0) :
    Site.TagRead state input (fun work => ∀ (i : Fin copies) (k : Fin (s).guessed),
      Site.Programs.extendWork work (i.val*(s).stride+k.val) = guess i k) tag number := by
  let uses := fun (g : Fin copies → Fin (s).guessed → Bool) i => select₀ (g i) (fine₀ input i)
  let E := (s).dynamicGuessEquiv copies (fine₀ input) (slice₀ input) uses
  have decode : (s).decodeWork copies (E guess).val = guess := E.symm_apply_apply guess
  let obs := List.replicate (copies*(box).length) ((false,none) : Bool × Option ℕ)
  refine ⟨(E guess).val, obs, ((s).decodeWork_eq_iff copies _ _).mp decode, ?_, ?_⟩
  · intro work os agree
    have gEq := ((s).decodeWork_eq_iff copies _ _).mpr agree
    have accepted := weighted_acceptance N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport hf hc input work
    constructor
    · intro seen
      have pass := congrArg Option.isSome seen
      obtain ⟨checked,padding,guards⟩ := accepted.mp pass
      let w : {w // (s).DynamicChecks copies (fine₀ input) (slice₀ input) uses w} := ⟨work, checked⟩
      have orig : E.symm w = guess := gEq
      have eqWork : work = (E guess).val :=
        congrArg Subtype.val ((E.apply_symm_apply w).symm.trans (congrArg E orig))
      rw [gEq] at guards
      have value := weighted_observations N cell position pack width owner lane aligned siteID edgeID portID
        channelID groupID v rules copies capFine capReport (bits work input) pass
      exact ⟨live.mpr ⟨padding,guards⟩, eqWork, Option.some.inj (seen.symm.trans value)⟩
    · rintro ⟨alive,rfl,rfl⟩
      obtain ⟨padding,guards⟩ := live.mp alive
      apply weighted_observations N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      apply accepted.mpr
      rw [decode]
      exact ⟨(E guess).property,padding,guards⟩
  · intro _ g
    simp only [obs, List.filterMap_replicate_of_none (show Prod.snd ((false,none) : Bool × Option ℕ) = none from rfl),
      List.count_nil, empty, Finsupp.zero_apply]

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
