-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0016
import OAI.Fused.B0321x1
import OAI.Fused.B0221
import OAI.Fused.B0312
import OAI.Fused.W0019
import OAI.Fused.W0007
import OAI.Fused.W0013
import OAI.Fused.B0324
import OAI.Fused.W0020
import OAI.Fused.B0346
import OAI.Fused.B0338
import OAI.Fused.B0348ba
import OAI.Fused.W0026b
import OAI.Fused.B0171x8
import OAI.Fused.B0363x0
import OAI.Fused.B0374x0
import OAI.Fused.W0024

-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSparseProtection
section
/-! # Physical separation for the sparse serializer's patched task and source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellDispatch
open private batch_regions from OAI.Fused.W0016

variable (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
local notation "l" => batchLayout a frame ctl count

private theorem output_windows
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride) (i : ℕ) (hi : i < count) :
    a.fragments.external ≤ (owned i).dest l ∧ (owned i).dest l+(owned i).field.bytes.length ≤ a.fragments.counts ∧
    a.fragments.counts+(owned i).global < a.fragments.limit ∧ a.fragments.limit ≤ (l).tasks := by
  have pos := global i hi
  have size := width i hi
  have last := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt pos)
  rw [Nat.succ_mul] at last
  obtain ⟨low,high⟩ := batch_regions a
  change a.fragments.external ≤ a.fragments.external+(owned i).global*a.fragments.stride ∧ _ ≤ a.fragments.counts ∧ _ < a.fragments.limit ∧ a.fragments.limit ≤ (a.tasks 0 0 0 0).tasks
  change _ ∧ a.fragments.external+(owned i).global*a.fragments.stride+(owned i).field.bytes.length ≤ a.fragments.counts ∧ _ ∧ _
  simp only [FragmentArena.Layout.counts,FragmentArena.Layout.limit] at low ⊢
  omega

/-- Immutable physical input addresses lie below the compact streams, between their
count bank and the typed task table, or beyond all patched task rows. -/
def inputRegion (a : SignedTaskArena.Layout) (count addr : ℕ) : Prop :=
  addr < a.fragments.external ∨
  (a.fragments.limit ≤ addr ∧ addr < (a.tasks 0 0 0 0).tasks) ∨
  (a.tasks 0 0 0 0).tasks+7*count ≤ addr

/-- Every sparse store avoids the complete designated input regions. -/
theorem inputRegion_outside
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    {i addr : ℕ} (hi : i < count) (region : inputRegion a count addr) :
    (owned i).Outside l i addr := by
  obtain ⟨lo,hi',top,tasks⟩ := output_windows a frame ctl count owned global width i hi
  have fc : a.fragments.external ≤ a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  change (_ ∨ _) ∧ addr≠(l).tasks+7*i+2 ∧ addr≠(l).tasks+7*i+3 ∧ addr≠a.fragments.counts+(owned i).global
  change addr < a.fragments.external ∨ (a.fragments.limit ≤ addr ∧ addr < (l).tasks) ∨ (l).tasks+7*count ≤ addr at region
  rcases region with lower | middle | upper <;> omega

/-- Distinct owned global ordinals place every compact byte in its own physical stride.
The two patched external words are the only stores in each real seven-word task row. -/
theorem protected_from_arena (original : ℕ → TypedBatch.Task)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (sources : ∀ i < count, ∀ addr, TypedSources (original i) addr → inputRegion a count addr) :
    Protected l owned original := by
  have W := output_windows a frame ctl count owned global width
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  have separate (i j : ℕ) (hi : i<count) (hj : j<count) (ne : j≠i) :
      (owned i).dest l+(owned i).field.bytes.length ≤ (owned j).dest l ∨
      (owned j).dest l+(owned j).field.bytes.length ≤ (owned i).dest l := by
    have different : (owned j).global ≠ (owned i).global := fun eq =>
      ne (congrArg Fin.val (distinct (show (fun z : Fin count => (owned z.val).global) ⟨j,hj⟩ =
        (fun z : Fin count => (owned z.val).global) ⟨i,hi⟩ from eq)))
    have earlier (x y : ℕ) (hx : x<count) (less : (owned x).global < (owned y).global) :
        (owned x).dest l+(owned x).field.bytes.length ≤ (owned y).dest l := by
      have hxw := width x hx
      have step := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt less)
      rw [Nat.succ_mul] at step
      change a.fragments.external+(owned x).global*a.fragments.stride+(owned x).field.bytes.length ≤ a.fragments.external+(owned y).global*a.fragments.stride
      omega
    rcases lt_or_gt_of_ne different with first | second
    · exact Or.inr (earlier j i hj first)
    · exact Or.inl (earlier i j hi second)
  constructor
  case scalar =>
    intro i hi j hj k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  case bytes =>
    intro i hi k hk j hj ne
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    have disjoint := separate i j hi hj ne
    change (_ ∨ _) ∧ _ ≠ (l).tasks+7*j+2 ∧ _ ≠ (l).tasks+7*j+3 ∧ _ ≠ a.fragments.counts+(owned j).global
    rcases disjoint with less | less <;> omega
  case self =>
    intro i hi k hk
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    change _ ≠ (l).tasks+7*i+2 ∧ _ ≠ (l).tasks+7*i+3 ∧ _ ≠ a.fragments.counts+(owned i).global
    omega
  case counter =>
    intro i hi
    obtain ⟨_,_,top,tasks⟩ := W i hi
    change a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+2 ∧ a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+3
    omega
  case row =>
    intro i hi j hj ne k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> omega
  case original =>
    intro i hi addr source j hj
    exact inputRegion_outside a frame ctl count owned global width hj (sources i hi addr source)

/-- Both the actual scalar frame and each three-word global call owner are outside all
sparse stores. The owner bank lies between the fragment arena and the seven-word tasks. -/
theorem frame_owners_outside (f : CellDispatch.Frame)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (early : frame+112 ≤ a.fragments.external) (calls : f.base=a.before.limit) (cells : f.count ≤ a.cube.cells) :
    (∀ i < count, ∀ j < 112, (owned i).Outside l i (frame+j)) ∧
    (∀ i < count, ∀ j < f.count, (owned i).Outside l i (f.address j)) := by
  have lower : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  refine ⟨fun i hi j hj => inputRegion_outside a frame ctl count owned global width hi (.inl (by omega)),?_⟩
  intro i hi j hj
  apply inputRegion_outside a frame ctl count owned global width hi
  apply Or.inr ∘ Or.inl
  change a.fragments.limit ≤ j*3+f.base ∧ j*3+f.base < a.before.limit+3*a.cube.cells
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSparseOriginals
section
/-! # Genuine descriptor and private-body sources remain outside the RLE stores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet

/-- The original task's descriptor prefix, opaque boxes, geometry rows and reported
count words lie in the low source region. The patched merged count and supplemental
records live between the fragment output and the call table. These bounds prove the
entire read-footprint condition of the physical sparse serializer. -/
theorem supplemental_inputRegion {Site : Type} (a : SignedTaskArena.Layout) (count : ℕ)
    (o : Supplement.Batch.Owned Site)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (tailEnd : o.layout.tail+12 ≤ a.fragments.external)
    (inputs : ∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external)
    (geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external)
    (merged : a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit)
    (supplement : a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)
    {addr : ℕ} (source : TypedSources o.typed addr) : inputRegion a count addr := by
  have calls : a.before.limit ≤ (a.tasks 0 0 0 0).tasks := Nat.le_add_right _ _
  rcases source with ⟨_,hi⟩ | ⟨c,member,lo,hi⟩
  · change addr < o.placed.descriptorBase+3*(Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra).length at hi
    rw [CellPacket.descriptors_length] at prefixEnd
    rw [List.length_append,show (Supplement.tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add] at hi
    exact Or.inl (by omega)
  · change c ∈ Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra at member
    rcases List.mem_append.mp member with first | last
    · exact Or.inl (hi.trans_le (inputs c first))
    · simp only [Supplement.tailChunks,List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl | rfl | rfl | rfl <;> simp only [Chunk.base,Chunk.endSource,List.length_cons,List.length_nil] at lo hi
      · exact Or.inr (Or.inl ⟨merged.1.trans lo,hi.trans_le (merged.2.trans calls)⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨supplement.1.trans lo,hi.trans_le (supplement.2.trans calls)⟩)
      · exact Or.inl (by omega)

/-- Distinct compact global-cell ordinals and the actual original-site windows imply
every independent typed task pointer, descriptor and data chunk survives publication. -/
theorem protected_supplemented {Site : Type} (a : SignedTaskArena.Layout) (frame ctl count : ℕ)
    (owned : ℕ → Owned) (old : ℕ → Supplement.Batch.Owned Site)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (placed : ∀ i < count, let o := old i
      o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail ∧
      o.layout.tail+12 ≤ a.fragments.external ∧
      (∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external) ∧
      o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external ∧
      (a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit) ∧
      (a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)) :
    Protected (batchLayout a frame ctl count) owned (fun i => (old i).typed) := by
  apply protected_from_arena a frame ctl count owned _ global width distinct
  intro i hi addr reads
  obtain ⟨first,last,boxes,geometry,merged,extra⟩ := placed i hi
  exact supplemental_inputRegion a count (old i) first last boxes geometry merged extra reads

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePublishedWindow
section
/-! # The real geometric profile and demand-directory clock before routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP VPVNP.BurstRAM Crossing GeometryFrameEncoding GeometryAdvice Packing
open BorderVNP.Cube CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open private seq_assoc from OAI.Fused.B0208

variable {w u o b : ℕ}

set_option maxRecDepth 4000 in
/-- A returning reconstruction has the charged true geometry result, including the
memory frame, even when its interpreter contains dormant free-input instructions. -/
theorem geometry_return_cost (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (input : PhysicalInput pub m f a L P l base start src t x)
    (r : Returns reconstruct pub mac s m) :
    GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true ∧
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) r.val.2.2 l base start t x := by
  have ok : GeometryOutput.validBit t (Sum.elim x Fin.elim0)=true := by
    by_contra failed
    exact reconstruct_invalid pub mac s m f a L P l base start src t x fit space layout input
      (Bool.eq_false_iff.mpr failed) r.property
  obtain ⟨es,z,mz,run,charge,empty,result⟩ := reconstruct_runs pub mac s m f a L P l base start src t x
    fit space layout input ok
  obtain ⟨events,_,memory⟩ := DiagonalResidueRAM.unique_returns (c := reconstruct) (by decide)
    run r.property (tail := r.val.1.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [empty])
  rw [←events,←memory]
  refine ⟨ok,?_,result⟩
  simpa only [GeometryAdvice.cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
    GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using charge

private theorem before_iff (dim bits : ℕ) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz} :
    Runs pub mac (beforeRoute epochPlacement (scheduleGroups dim bits)) s m es z mz ↔
      Runs pub mac (.seq reconstruct (.seq (.seq PrivatePlacement.program Directory.ISA.program)
        (scheduleGroups dim bits))) s m es z mz := by
  change Runs pub mac (.seq (.seq reconstruct PrivatePlacement.program) (.seq _ _)) s m es z mz ↔ _
  rw [←seq_assoc]
  simp only [Runs.seq_iff (a := reconstruct),seq_assoc]
  rfl

variable {D sites wires ports cells axes k digit : ℕ} {Port : Type*} [Fintype Port] {width : Port → ℕ}
variable {σ : Type*} [Fintype σ]

/-- Starting from the true profile circuit and the real network placements, every completed
before-route pass has the charged public clock. The third stage reads the directory produced
by the first two in the same memory, with the actual published seven-word rows. -/
theorem published_before_cost (dir : Directory.Layout) (N : Network D Port width) (cell : N.Site → Fin cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin wires)
    (portID : Port ↪ Fin ports) (F : Fields sites wires ports cells axes k digit σ) {bits : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F bits) (code : ∀ c, (F.cells c).val = c.val)
    (wordFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^digit)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → Port)
    (origin base gap extent : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (g : GeometryOutput.Layout) (work start : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (placed : GeometryOutput.Placement pub g work start a.dense src t)
    (input : PhysicalInput pub m f a L P g work start src t x)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (siteCount : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (capacity : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (room : let v := bases origin wires cells dir.entries
      Directory.ISA.wordBound (Directory.ISA.placementBound dir v.privatePairs v.livePairs extent) < 2^w)
    (emission : ∀ gm, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      Image F (siteID ∘ original) (portID ∘ live) bits origin (readings gm) ∧
      Header (pub 0).val origin wires cells dir.entries (readings gm) ∧
      Directory.ISA.frameLayout (readings pub) (readings gm) = dir ∧
      frameField (readings pub) (readings gm) 8 = base ∧
      readings gm (readings gm ((pub 0).val+92)+8) = gap ∧ readings gm ((pub 0).val+92)+8 < 2^w)
    (z dim selectorBits : ℕ) (p : ScheduleClock.Placements)
    (group : ∀ gm mid v,
      GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x →
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) →
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      ScheduleClock.AtEntries pub mac (ScheduleClock.passes pub mac z dim selectorBits result p) v result)
    (r : Returns (beforeRoute epochPlacement (scheduleGroups dim selectorBits)) pub mac s m) :
    ∃ gm mid : Memory w, GeometryOutput.Result (a.image f.stride m (a.words*w)) gm g work start t x ∧
      (privateLayout (pub 0).val origin wires cells dir.entries dir.description gap).Image
        (readings gm) dir.entries (readings mid) ∧
      let d := bases origin wires cells dir.entries
      let result := Directory.ISA.publish mid (pub 0).val base
        (dir.directory (Directory.ISA.placement (readings mid) d.privatePairs) (Directory.ISA.placement (readings mid) d.livePairs))
      let labels := LabelIndex.layout (pub 0).val (readings result)
      traceCost r.val.1 ≤ GeometryAdviceRate.ticks t.size u o b w +
        ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries +
        ScheduleClock.descriptorTicks labels (readings result) z p.header.a p.groups p.teams +
        ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim selectorBits := by
  obtain ⟨v,gm,gs,rest,events,geometry,tail⟩ := Runs.seq_iff.mp ((before_iff dim selectorBits).mp r.property)
  obtain ⟨t₀,dm,ds,ss,rfl,directory,schedule⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,cg,result⟩ := geometry_return_cost pub mac s m f a L P g work start src t x fit space placed input ⟨(gs,v,gm),geometry⟩
  obtain ⟨img,hdr,shape,dest,readGap,controlRoom⟩ := emission gm result
  obtain ⟨es,fs,z₀,t₁,mid,_,pref,_,run,ct,_⟩ := img.publish_directory dir N cell aux siteID edgeID portID F
    net code wordFit original live origin base gap extent pub mac v gm hdr shape dest readGap controlRoom
    before reserve bounds teams fields siteCount originals capacity room
  obtain ⟨events',bank',mem'⟩ := directory.unique_of_deterministic (by decide) run
  subst dm
  have sched := ScheduleClock.scheduleGroups_traceCost pub mac z dim selectorBits p (group gm mid t₀ result pref) schedule
  refine ⟨gm,mid,result,pref,?_⟩
  rw [events,events']
  change traceCost gs ≤ _ at cg
  have scan : traceCost (es++fs) ≤ ScheduleClock.beforeDirectory dir.teams dir.sites dir.entries := by
    simpa only [PackedHistoryCircuit.deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using ct
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at cg scan sched ⊢
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCalibratedWindow
section
/-! # Residual clock from the calibrated §11 evaluator allowance -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock

variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)

/-- Use the physical complete allowance, with independent pre- and post-call cube charges.
The remaining arguments are the measured return bounds of the five native phases, at their
actual chronological boundaries. The resulting window feeds the signed product at the
processor's true residual clock. -/
def SignedStageWindow.ofPhaseAllowance
    (used limit core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H
      publicWords powers exterior rectangle reader : ℕ)
    (bound : completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits
      (2*F) H w publicWords powers exterior (rectangle+reader) ≤ limit) :=
  let c := phaseCharges core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
    publicWords powers exterior rectangle reader
  SignedStageWindow.ofCharges id pub routines gen n s m pins used limit c.core c.before c.argumentsCalls c.finish c.reader
    ((sum_le_completeAllowance core geometry fixed R V entries cells bundles desc decl cables cubeUnits F H w
      publicWords powers exterior rectangle reader).trans bound)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowDenseEpoch
section
/-! # Physical sparse row arrays on the sorted site factory's exact histograms -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {M : Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : Normalized.SiteExecution S M input route)

omit [NeZero D] in
/-- The capacity of the site-only lookup is exactly the site component of
the public recurrence that also reserves the cable bands. -/
theorem capacities_eq (fan : ℕ) (seeds : ℕ → ℕ) (base : Shape) (n : ℕ) :
    capacities e fan base.sites seeds n = (combineRows e fan seeds base n).sites := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change StaticRows.siteCapacity e (fan*capacities e fan base.sites seeds n) (seeds n) =
      StaticRows.siteCapacity e (fan*(combineRows e fan seeds base n).sites) (seeds n)
    rw [ih]

variable {s : Shape}

/-- Actual rows of an installed leaf, including the equality sites inserted
by the dense site schedule's initial routes. -/
noncomputable def denseInstalledRows (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) :
    Rows (s.subdivide ⌈S.budget/S.radius⌉₊) (run.flat i).val.pack.layout := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  exact sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Initial subdivision in the actual dense execution keeps an original
attachment's integer row. -/
theorem denseInstalledRows_attach (i : Fin (S.fanIn^S.rounds)) (old : Rows s (input i).layout) (p : P) :
    ((denseInstalledRows run i old).site ((run.flat i).val.pack.layout.attach p)).val =
      (old.site ((input i).layout.attach p)).val := by
  let a := run.initialSites i
  let orig := sameRows (congrArg Pack.layout (run.originalPack i).symm) old
  let sub := orig.siteRoutes a.routes S.radius
  refine (congrArg Fin.val (sameRows_attach (congrArg (fun p => p.pack.layout) a.realizes.symm) sub p)).trans ?_
  exact congrArg Fin.val (sameRows_attach (congrArg Pack.layout (run.originalPack i).symm) old p)

variable (base : Shape) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level d (i.val+1)+1)) × (S.source.asPath.pattern i).Bin) ↪ Fin (seeds i.val))

/-- The stable sparse edge IDs through both physical sorts of a normalized
stage. Old-band, hook and seed edges use the actual sorted allocator. -/
noncomputable def denseEdges :
    (n : ℕ) → (hn : n ≤ S.rounds) → (flat : Fin (S.fanIn^n) → S.State d P bits 0) →
    (∀ i, (flat i).val.pack.layout.Edge ↪ Fin base.edges) →
    (q : (M.F.system.histories n hn (leavesEquiv S.fanIn _ n flat)).Index) →
    (state M.F.system n hn (leavesEquiv S.fanIn _ n flat) q).val.pack.layout.Edge ↪
      Fin (combineRows e S.fanIn seeds base n).edges
  | 0, _, _, rows, _ => rows 0
  | n+1, hn, flat, rows, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin S.rounds := ⟨n,hl⟩
    let f := fun j : Fin S.fanIn => fun x => flat (copyIndex S.fanIn n (j,x))
    let c := fun j : Fin S.fanIn => state M.F.system n hl.le (leavesEquiv S.fanIn _ n (f j)) (q.1 j)
    let st := M.F.stage i c
    let old := PublicParallel.parallelName
      (fun j => denseEdges n hl.le (f j) (fun x => rows (copyIndex S.fanIn n (j,x))) (q.1 j))
    let actual := (Names.denseSlot (Normalized.raw fun j => (c j).val).layout st.slot).symm.toEmbedding.trans old
    let out := StaticRows.outputRows e st.input st.label st.perm st.orient (0,false) q.2 actual (seed i)
    let after := (M.after i c st q.2).number
    change (M.F.advance i c q.2).val.pack.layout.Edge ↪ _
    rw [M.stored i c q.2]
    exact (Names.denseSlot (st.result e q.2).pack.layout after).symm.toEmbedding.trans out

/-- The public site's exact row and the true cable's stable sparse ID at
every terminal histogram of the normalized site epoch. -/
noncomputable def denseEpochDirectory (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms) :
    Rows (combineRows e S.fanIn seeds (base.subdivide ⌈S.budget/S.radius⌉₊) S.rounds)
      (run.expansion.pack q).layout := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact ⟨(historyRows step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q)).trans
    (finCongr (capacities_eq (e := e) S.fanIn seeds sub S.rounds)).toEmbedding,
    denseEdges (M := M) sub seeds seed S.rounds le_rfl run.flat (fun i => (initial i).edge) (run.enum q)⟩

/-- Every public port in the attained sorted epoch is at the original row
plus the predetermined offsets of its row-major leaf digits. -/
theorem denseEpochDirectory_attach (rows : ∀ i, Rows base (input i).layout) (q : Fin run.expansion.terms)
    (u : Fin (S.fanIn^S.rounds)) (p : P) :
    ((denseEpochDirectory run base seeds seed rows q).site ((run.expansion.pack q).layout.attach (u,p))).val =
      flatOffset (fun level j => j.val * capacities e S.fanIn
        (base.subdivide ⌈S.budget/S.radius⌉₊).sites seeds level) S.rounds u +
        ((rows u).site ((input u).layout.attach p)).val := by
  let sub := base.subdivide ⌈S.budget/S.radius⌉₊
  let initial := fun i => denseInstalledRows run i (rows i)
  let step := normalized e sub.sites seeds seed M.F (DenseSiteReplay.storage M)
  exact (flat_attach step S.rounds le_rfl run.flat (fun i => (initial i).site) (run.enum q) u p).trans
    (congrArg (_ + ·) (denseInstalledRows_attach run u (rows u) p))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRowOuter
section
/-! # Fixed numeric host lookup through all outer sorted site epochs

The row allocated to an original public port is computed from the initial
site row and the leaf digits in each epoch's padded schedule. The complete
site and cable directories use the measured dense factory's own branch index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round CellEntries PublicCapacity
open PackedHistoryCircuit
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Actual seed rectangle size for a given outer level and inner round. -/
noncomputable def seedCount (start t n : ℕ) :=
  if hi : n < S.rounds then
    Fintype.card ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (n+1)+1)) ×
      (S.source.asPath.pattern ⟨n,hi⟩).Bin)
  else 0

/-- The seed names are fixed before the profile, in the full public rectangle. -/
noncomputable def seedNumber (start t : ℕ) (i : Fin S.rounds) :
    ((Cube D → Deck (S.level (start-S.drop*(t+1)-1) (i.val+1)+1)) ×
      (S.source.asPath.pattern i).Bin) ↪ Fin (seedCount S start t i.val) :=
  (Fintype.equivFin _).toEmbedding.trans (finCongr (by simp only [seedCount,dite_eq_left i.isLt])).toEmbedding

/-- The scheduled padded site and cable dimensions at an outer boundary. -/
noncomputable abbrev outerShape (start : ℕ) (initial : Shape) :=
  epochRows e S.fanIn S.rounds ⌈S.budget/S.radius⌉₊ (seedCount S start) initial

/-- Fixed child offset of a given outer epoch, computed from the inner child
digits and the same public row capacities used by the dense program. -/
noncomputable def outerOffset (start : ℕ) (initial : Shape) (t : ℕ) (u : Fin (S.fanIn^S.rounds)) :=
  let base := (outerShape S start initial t).subdivide ⌈S.budget/S.radius⌉₊
  flatOffset (fun j (i : Fin S.fanIn) => i.val*capacities e S.fanIn base.sites (seedCount S start t) j) S.rounds u

variable {S} (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (initial : Shape)

/-- The actual rows produced by one physical sorted epoch, together with its
numeric lookup for every supplied original port. -/
noncomputable def stageRows {t : ℕ} (ht : t < T)
    (c : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (rows : ∀ j, Rows (outerShape S start initial t) (c j).pack.layout) :
    ∀ q : ((Factory.ofDenseSchedule program).epoch deep t c).Index,
      {s : Rows (outerShape S start initial (t+1))
          (((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout //
        ∀ i p, (s.site ((((Factory.ofDenseSchedule program).epoch deep t c).term q).pack.layout.attach (i,p))).val =
          outerOffset S start initial t i + ((rows i).site ((c i).pack.layout.attach p)).val} := by
  unfold Factory.epoch
  rw [dite_eq_left ht]
  intro q
  let run := DenseTerminal.execution program deep ht c
  exact ⟨denseEpochDirectory run _ (seedCount S start t) (seedNumber S start t) rows q,
    denseEpochDirectory_attach run _ (seedCount S start t) (seedNumber S start t) rows q⟩

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (rows : Rows initial bottom.pack.layout)

/-- Replay all selected sparse row embeddings along the actual outer history. -/
noncomputable def outerDirectory :
    (n : ℕ) → n ≤ T → (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index) →
    Rows (outerShape S start initial n) (((Factory.ofDenseSchedule program).histories deep bottom n).term q).pack.layout
  | 0, _, _ => rows
  | n+1, hn, q =>
    (stageRows program deep initial (Nat.lt_of_succ_le hn)
      (fun j => ((Factory.ofDenseSchedule program).histories deep bottom n).term (q.1 j))
      (fun j => outerDirectory n (Nat.le_of_succ_le hn) (q.1 j)) q.2).val

/-- Arithmetic evaluation of the original port row in the true attained
terminal directory. All quantities on the right precede the history index. -/
theorem outerDirectory_attach (n : ℕ) (hn : n ≤ T)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom n).Index)
    (p : Port (Factory.ofDenseSchedule program).fan P n) :
    let F := Factory.ofDenseSchedule program
    let z := portEquiv F.fan P n p
    ((outerDirectory program deep initial bottom rows n hn q).site
      (((F.histories deep bottom n).term q).pack.layout.attach p)).val =
      flatOffset (outerOffset S start initial) n z.1 + (rows.site (bottom.pack.layout.attach z.2)).val := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    rcases p with ⟨i,p⟩
    let F := Factory.ofDenseSchedule program
    let H := F.histories deep bottom n
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin F.fan => H.term (q.1 j)
    let old := fun j : Fin F.fan => outerDirectory program deep initial bottom rows n hl.le (q.1 j)
    have he := (stageRows program deep initial hl c old q.2).property i p
    have hi := ih hl.le (q.1 i) p
    dsimp only at hi ⊢
    refine he.trans ((congrArg (outerOffset S start initial n i + ·) hi).trans ?_)
    let z := portEquiv F.fan P n p
    let f := outerOffset S start initial
    let leaf := (rows.site (bottom.pack.layout.attach z.2)).val
    change f n i + (flatOffset f n z.1 + leaf) = flatOffset f (n+1) (copyIndex F.fan n (i,z.1)) + leaf
    exact (Nat.add_assoc ..).symm.trans (congrArg (· + leaf) (flatOffset_succ f n i z.1).symm)

/-- The numeric ID of the retained original attachment can be computed
without reading a history bit. The left side follows the true compressed
host map and the real sparse row table for that history. -/
theorem retained_name (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let host := denseOuterHosts program deep bottom q
    ((outerDirectory program deep initial bottom rows T le_rfl q).site (host.site ⟨u,bottom.pack.layout.attach p⟩)).val =
      flatOffset (outerOffset S start initial) T u + (rows.site (bottom.pack.layout.attach p)).val := by
  let F := Factory.ofDenseSchedule program
  let lookup (z : Fin (F.fan^T) × P) :=
    flatOffset (outerOffset S start initial) T z.1 + (rows.site (bottom.pack.layout.attach z.2)).val
  let host := denseOuterHosts program deep bottom q
  let dir := outerDirectory program deep initial bottom rows T le_rfl q
  exact (congrArg (fun v => (dir.site v).val) (host.attach (u,p)).symm).trans
    ((outerDirectory_attach program deep initial bottom rows T le_rfl q ((portEquiv F.fan P T).symm (u,p))).trans
      (congrArg lookup ((portEquiv F.fan P T).apply_symm_apply (u,p))))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewNumericName
section
/-! # History-independent numeric site names in the exterior field writer

The team selects a bottom group by division by the copy count. The block number
is the original row in that group's deck enumeration. Each enclosing public
epoch adds the fixed offsets of its child rectangles. Encoding that sum with
the original site column gives the pointer bits of the actual sewn fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open PackedHistoryCircuit Epoch Epoch.Round CellEntries PublicCapacity TeamContraction
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)

/-- The fixed reserved rectangles of the actual grouped deck grid. -/
noncomputable abbrev bottomShape (axes gridDepth : ℕ) :=
  gridShape (GridHosts.tileCount axes gridDepth) (Fintype.card (Direction axes))

/-- The actual grouped bottom grid uses the supplied tile order for its site
names and the tile/direction product for its cable names. -/
noncomputable def groupedGridRows (copies : ℕ) :
    Rows (bottomShape axes gridDepth) ((wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies) where
  site := order.symm.toEmbedding
  edge := ((Equiv.prodCongr order.symm (Fintype.equivFin (Direction axes))).trans finProdFinEquiv).toEmbedding

variable (bottom : (Factory.ofDenseSchedule program).State
    (fun _ : Fin (GridHosts.tileCount axes gridDepth) => copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The initial public row of a supplied tile is exactly its tile ordinal. -/
theorem bottom_row (i : Fin (GridHosts.tileCount axes gridDepth)) :
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)).site (bottom.pack.layout.attach i) = i :=
  (sameRows_attach installed.symm _ i).trans (order.symm_apply_apply i)

/-- The complete final site and cable row embeddings on a selected branch
above the actual installed deck grid. -/
noncomputable def gridDirectory (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  outerDirectory program deep (bottomShape axes gridDepth) bottom
    (sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)) T le_rfl q

/-- The concrete block-host map used by the normalized factory's sewn term. -/
noncomputable def gridHosts (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :=
  let F := Factory.ofDenseSchedule program
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm).trans
    (denseOuterHosts program deep bottom q)
  GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained

/-- The numeric row of every true original block host is computed from
the initial block ordinal and the fixed outer child digits, independently
of the selected motions and histograms. -/
theorem grid_host_row (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : Fin (GridHosts.tileCount axes gridDepth)) :
    ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
      ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i.val))).val =
      flatOffset (outerOffset S start (bottomShape axes gridDepth)) T
        (GridHosts.teamBlocks ((Factory.ofDenseSchedule program).fan^T) copies count u).1 + i.val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let base := sameRows installed.symm (groupedGridRows G axes gridDepth order position copies)
  let ret := Retains.ofEq installed.symm
  let final := denseOuterHosts program deep bottom q
  let code := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
  have hb : ret.site (GridHosts.baseHost (S := Fin axes → Deck (gridDepth+2)) order i.val) = bottom.pack.layout.attach i :=
    (congrArg ret.site (GridHosts.baseHost_val order i)).trans (ret.attach i).symm
  refine (congrArg (fun v => (code (final.site ⟨group,v⟩)).val) hb).trans ?_
  exact (retained_name program deep (bottomShape axes gridDepth) bottom base q group i).trans
    (congrArg (_ + ·) (congrArg Fin.val (bottom_row program G axes gridDepth order position bottom installed i)))

/-- The public integer code used by the exterior pointer columns. It has
no history argument. Indices beyond the address rectangles receive zero. -/
noncomputable def originalNumericName (S : Normalized.SiteSchedule e) (start T copies : ℕ)
    (initial : Shape) {d : ℕ} (codes : Fin (outerShape S start initial T).sites ↪ Fin (2^d))
    (team block : ℕ) : ℕ :=
  if hu : team/copies < (S.fanIn^S.rounds)^T then
    let row := flatOffset (outerOffset S start initial) T ⟨team/copies,hu⟩ + block
    if hr : row < (outerShape S start initial T).sites then (codes ⟨row,hr⟩).val else 0
  else 0

/-- Exact host-name agreement required by the Boolean sewn-field representation
on every original team and block. The site code table is fixed in advance. -/
theorem originalNumericName_host {d : ℕ} (codes :
    Fin (outerShape S start (bottomShape axes gridDepth) T).sites ↪ Fin (2^d))
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (u : Fin (R+1)) (i : ℕ) (hi : i < GridHosts.tileCount axes gridDepth) :
    originalNumericName S start T copies (bottomShape axes gridDepth) codes u.val i =
      (codes ((gridDirectory program G axes gridDepth order position deep bottom installed q).site
        ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i)))).val := by
  let F := Factory.ofDenseSchedule program
  let group := (GridHosts.teamBlocks (F.fan^T) copies count u).1
  let initial := bottomShape axes gridDepth
  let v := (gridDirectory program G axes gridDepth order position deep bottom installed q).site
    ((gridHosts program G axes gridDepth order position deep count bottom installed q).host (u,i))
  have hv : v.val = flatOffset (outerOffset S start initial) T group + i :=
    grid_host_row program G axes gridDepth order position deep count bottom installed q u ⟨i,hi⟩
  have hu : u.val/copies < (S.fanIn^S.rounds)^T := group.isLt
  have hr : flatOffset (outerOffset S start initial) T group+i < (outerShape S start initial T).sites :=
    hv ▸ v.isLt
  unfold originalNumericName
  rw [dite_eq_left hu]
  change (if h : flatOffset (outerOffset S start initial) T group+i < _ then
    (codes ⟨flatOffset (outerOffset S start initial) T group+i,h⟩).val else 0) = (codes v).val
  rw [dite_eq_left hr]
  exact congrArg (fun z => (codes z).val) (Fin.ext hv.symm)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedLiteralMatrix
section
/-! # Original private descriptions on the row-major signed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open VPVNP

/-- The label printed on a real private sidecar is its coordinate in the
numbered coefficient table of the live reader. -/
noncomputable def signedLiteralCode {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :
    GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1) ↪ ℕ :=
  (numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding

theorem signedLiteralCode_bound {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (p : GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) :
    signedLiteralCode ord p < Fintype.card (GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) := by
  rw [Fintype.card_congr (numberedLabelEquiv ord k s),Fintype.card_fin]
  exact (numberedLabelEquiv ord k s p).isLt

end ParseTable

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- A private entry is indexed by the original outer batch and tile, each of
which contains a bundle of copies of the same immutable factor description. -/
noncomputable def seedLiteralMatrix (bundles H : ℕ) :
    Fin (bundles*tiles) → Fin (seedDescriptionWidth n r axes d H body) → Bool :=
  fun j => W.seedTape pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2) H

/-- The live private factor list addressed by each original directory entry. -/
noncomputable def seedLiteralFactors (bundles : ℕ) (j : Fin (bundles*tiles)) :=
  W.seedStored pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2)

variable {bundles factor hw : ℕ} (j : Fin (bundles*GridHosts.tileCount axes d)) (mem : BurstRAM.Memory hw) (slot : ℕ)

/-- Reading the reserved slot of this matrix returns the true factor body
and the exact ordered report labels, bit places and local addresses of the
original tile. The proof applies to every copy of the tile and every reader. -/
theorem seedLiteralMatrix_decoded (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (small : cap ≤ n)
    (lengthRoom : seedDescriptionWidth n r axes d (factor*logWidth r n) body ≤ n)
    (bounded : ∀ z, code z < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ u : Fin (seedDescriptionWidth n r axes d (factor*logWidth r n) body),
      (mem (slot+u.val)).val = (W.seedLiteralMatrix pos code sites edges ports copies bundles (factor*logWidth r n) j u).toNat) :
    let H := factor*logWidth r n
    let c := ord (finProdFinEquiv.symm j).2
    let fs := W.seedLiteralFactors pos code sites edges ports copies bundles j
    let ps := W.seedPositions pos code sites edges ports c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body) (TallySidecar.words H ps) ∧
      (TallySidecar.words H ps).map TapeWord.value = TallySidecar.fields ps :=
  W.seedTape_decoded pos code sites edges ports channels groups _ mem slot hr hg hf small lengthRoom bounded received

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedLiteralReportRoom
section
/-! # Native report arithmetic on a delivered original signed descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

open DiagonalTallyCellReports Inherited
local notation "oneCopy" => seedSiteCapacity n r axes d

/-- All original body bytes, report fields and staged lanes fit at their
physical origin. Only the assigned header and its retained absolute end
address are needed from placement. The choice of report uses is arbitrary. -/
theorem seedLiteralReport_siteRoom {bundles factor hw : ℕ} (j : Fin (bundles*tiles))
    (b : ReportBundle) (layout : ReportLayout)
    (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (small : cap ≤ n)
    (bounded : ∀ z, code z < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (fieldWidth : layout.fieldWidth=factor*logWidth r n) (bodyWidth : layout.bodyCap=body)
    (bodyEq : b.factors=W.seedLiteralFactors pos code sites edges ports copies bundles j)
    (sidecar : b.positions=W.seedPositions pos code sites edges ports (ord (finProdFinEquiv.symm j).2))
    (capRoom : oneCopy ≤ b.header.cap)
    (origin : b.header.orig = 3*oneCopy+incoming (W.seedGrouped pos) (ord (finProdFinEquiv.symm j).2))
    (endAddr : b.header.boxBase+(b.header.orig+b.header.cap)<2^hw) :
    b.SiteRoom layout hw (seedDescriptionWidth n r axes d (factor*logWidth r n) body) := by
  let c := ord (finProdFinEquiv.symm j).2
  let start := 3*oneCopy+incoming (W.seedGrouped pos) c
  let ps := W.seedPositions pos code sites edges ports c
  have length : ps.length ≤ oneCopy := W.seedPositions_length pos code sites edges ports c
  have marked : b.positions.length ≤ b.header.cap := sidecar ▸ length.trans capRoom
  refine ⟨?_,?_,?_,marked,?_,?_⟩
  · rw [bodyEq,bodyWidth]
    exact W.seedBody_room pos code sites edges ports channels groups c
  · rw [fieldWidth,bodyWidth,sidecar]
    exact sidecar_room _ _ ps length
  · rw [fieldWidth,sidecar]
    exact W.seedPositions_fit pos code sites edges ports c hr hg hf small bounded
  · omega
  · intro i hi
    have hj : i < ps.length := by
      simpa only [sidecar] using hi
    have rel : (ps[i]).stagedReportRel=start+i :=
      (W.sidecarEquiv_fields pos code sites edges ports c start ⟨i,hj⟩).2.2
    have val : b.relative i=start+i := by
      unfold ReportBundle.relative
      rw [sidecar]
      change ((ps[i]?).map TallySidecar.Position.stagedReportRel).getD 0 = _
      rw [List.getElem?_eq_getElem hj]
      exact rel
    rw [val,← show b.header.orig = start from origin]
    omega

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNativeReportMarkBounds
section
/-! # Actual parameter and exponent indices on every original report sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)


/-- Genuine original sidecars name finite exponent places. A place fits in the
bit *index* of a machine word, as required for the dynamic decoder shift. -/
theorem seedReport_marks {w : ℕ} (c : Fin axes → Deck (d+2))
    (hr : 0<r) (word : logWidth r n ≤ w) (label : ∀ s, code s<2^w) :
    ∀ p∈W.seedPositions pos code sites edges ports c, p.parameter<2^w ∧ p.place<w := by
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let start := 3*seedSiteCapacity n r axes d+Inherited.incoming (W.seedGrouped pos) c
  let j := W.sidecarEquiv pos code sites edges ports c start i
  obtain ⟨param,place,_⟩ := W.sidecarEquiv_fields pos code sites edges ports c start i
  have room : r*(2*len.val+1)+1 ≤ 2*n*r := by
    have slots : 2*len.val+2 ≤ 2*n := by have := len.isLt; omega
    nlinarith [Nat.mul_le_mul_left r slots]
  have limited : Nat.clog 2 (r*(2*len.val+1)+1) ≤ logWidth r n := by
    rw [public_logWidth]
    exact Nat.clog_mono_right _ room
  exact ⟨param.symm ▸ label j.val.1,place.symm ▸ j.val.2.isLt.trans_le (limited.trans word)⟩

end Packing.DeckGrid.WiredWitness

namespace DiagonalTallyCellReports.ReportDirectory

/-- The native filtering and stable grouping preserve the concrete bounds on
all parameter names and shift amounts, including empty source and cell rows. -/
theorem sourceCells_marks {J C w : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)
    (team : ℕ) (owner bank supplied wire : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (fields : ∀ j, ∀ p∈(payload j).positions, p.parameter<2^w ∧ p.place<w) :
    ∀ c∈sourceCells l home payload team owner bank supplied wire digits,
    ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w := by
  intro c hc b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  change b ∈ (Packing.BundleDirectory.sourceRows home i).map payload at hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact fields j

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedDenseSiteReplay
section
/-! # Field-specialized replay on the enriched public site machine

The branch states can contain an entire assigned public pin vector, its sparse
directory and auxiliary metadata. The replay follows the very program that reads
these states. Its indices are the actual stored histograms of that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
open private sameStorage from OAI.Fused.B0300x5
attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Transport leaf factors and unary positions from the original network through
the equality subdivision stored in this enriched public machine state. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (view 0 (run.flat i)).pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact out.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- Reading the tagged values through the true subdivision gives the original
specialized tensor for each supplied free-port tuple. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (out.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The actual sparse output cable IDs determine the physical dense save on every
enriched transition. The extra data in a branch are retained by the true `F.advance`. -/
noncomputable def storage (save : F.SaveNames) : DenseReplay.Saved F :=
  fun i c q => by
    rw [save.stored i c q]
    exact Storage.dense _ (save.number i c q)

variable (save : F.SaveNames) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The specialized terminal on an actual enriched-history index, before any
ordinal conversion. The same index addresses the terminal motion and pin transcript. -/
noncomputable def term (q : F.Hist run.flat) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  Replay.publicFlat F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) q

/-- The complete product of the supplied leaf values is obtained by summing over
the actual full enriched histories, with all public pin and directory data attached. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term run save y hy pos t q).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  exact Replay.publicFlat_sum F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) values (DenseReplay.move_exact F y hy pos (storage save) values lookup)
    S.rounds le_rfl run.flat leaf x

/-- Access the same terminal at the enumerated output ordinal, for clients
which operate on the public flat expansion. -/
noncomputable def ordinal (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  term run save y hy pos t (run.enum j)

/-- The finite output numbering preserves the entire enriched replay sum. -/
theorem sum_ordinals (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((ordinal run save y hy pos t j).valued values).tensor x :=
  (sum_terms run save y hy pos t values lookup x).trans
    (run.enum.sum_comp (fun q => ((term run save y hy pos t q).valued values).tensor x)).symm

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI
end
