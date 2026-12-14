-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0036
import OAI.Computability.BorderVNP.FragmentRowsOwnedFit
import OAI.Fused.W0071
import OAI.Fused.W0032
import OAI.Fused.W0029
import OAI.Fused.W0047
import OAI.Fused.W0063

-- SOURCE OAI.Computability.BorderVNP.FragmentRowsSparseReadback
section
/-! # Physical sparse inputs through the fragment, task and supplemental stores

The native bucket provides each row's true starting triple and span count.
The typed task and supplemental writers preserve these arrays, the compact
six-word headers, and the original cell bits and report suffix. All uses of
the bucketed memory below refer to this same emitted stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments SparseExterior SignedTaskArena
open DiagonalTallyAllocation TypedTaskBuilder
open private ordered_stop from OAI.Computability.BorderVNP.FragmentRowsOwnedFit

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
variable {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
local notation "B" => a.fragments.bucket (List.length (f.stream (readings orig)))
local notation "tag" => f.bucketTag fit B rfl cells
local notation "quad" => f.bucketRow (readings orig) B rfl

/-- The two real consecutive fragment program outputs in the signed allocation. -/
structure SparseEmission (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : Memory w)
    (fit : f.Fits w (readings orig)) (cells : a.fragments.cells=f.cells) where
  /-- State immediately after the fragment emitter. -/
  middle : NatState
  /-- Registers returned by the stable bucket program. -/
  bank : Bank w
  /-- Word RAM returned by the same stable bucket program. -/
  output : Memory w
  image : middle.mem=f.image (readings orig)
  result : FragmentBucket.Result (a.fragments.bucket (f.stream (readings orig)).length)
    (f.bucketTag fit (a.fragments.bucket (f.stream (readings orig)).length) rfl cells)
    (fun i => fieldValue (f.bucketRow (readings orig) (a.fragments.bucket (f.stream (readings orig)).length) rfl i))
    middle (.ofWords bank output)
  quads : f.quads=a.fragments.quads
  cables : f.host.count=a.cube.cables
  raw : f.count≤a.cube.maxRows

variable (e : SparseEmission a f orig fit cells)
include e

/-- The two genuine cable passes and the raw directory fit the single reserved capacity. -/
theorem SparseEmission.capacity : (f.stream (readings orig)).length≤a.fragments.capacity := by
  have size := stream_length f.host (readings orig) (fun c => readings orig (f.supplied+c))
    ((List.range f.count).map (f.row (readings orig)))
  simp only [List.length_map,List.length_range] at size
  change (f.stream (readings orig)).length≤2*f.host.count+f.count at size
  rw [e.cables] at size
  change _ ≤ 2*a.cube.cables+a.cube.maxRows+1
  have := e.raw; omega

/-- A word outside the fragment reservation, except for control 29, is unchanged
by both native programs. This includes previously published six-word rows above it. -/
theorem SparseEmission.original (addr : ℕ) (clear : addr≠f.control+29)
    (outside : addr<a.fragments.start ∨ a.fragments.limit≤addr) : readings e.output addr=readings orig addr := by
  let l := a.fragments
  have ordered : l.start ≤ l.pairs ∧ l.pairs+2*l.cells ≤ l.triples ∧ l.triples+3*l.capacity ≤ l.cursors ∧
      l.cursors+l.cells ≤ l.limit := by
    simp only [FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.triples,
      FragmentArena.Layout.cursors,FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external]
    omega
  have size := e.capacity
  change (f.stream (readings orig)).length≤l.capacity at size
  have old : readings e.output addr=e.middle.mem addr := by
    apply e.result.other addr
    · change addr<l.pairs ∨ l.pairs+2*l.cells ≤ addr; change addr<l.start ∨ l.limit≤addr at outside; omega
    · change addr<l.triples ∨ l.triples+3*(f.stream (readings orig)).length ≤ addr
      change addr<l.start ∨ l.limit≤addr at outside; omega
    · change addr<l.cursors ∨ l.cursors+l.cells ≤ addr; change addr<l.start ∨ l.limit≤addr at outside; omega
  rw [old,e.image,Layout.image,Function.update_of_ne clear]
  apply Packing.BottomReports.Writer.write_outside
  rw [quadWords_length,e.quads]
  change addr<l.start ∨ l.start+4*(f.stream (readings orig)).length≤addr
  rcases outside with h|h
  · exact .inl h
  · apply Or.inr
    have pair : l.start+4*l.capacity=l.pairs := rfl
    change l.limit ≤ addr at h; omega

/-- The true occupied triple subarray of a chosen cell lies inside the allocated table. -/
theorem SparseEmission.triples_bound (data : ℕ → ℕ → Bool) (c : Fin a.fragments.cells) :
    FragmentBucket.start tag c.val + (spans (f.stream (readings orig)) data c.val).length ≤ a.fragments.capacity := by
  have h := (Layout.bucket_header fit B rfl cells data c e.result).2
  have len := (e.result.counts c).symm.trans h
  rw [←len]
  change FragmentBucket.start tag c.val+FragmentBucket.count tag c ≤ a.fragments.capacity
  rw [←FragmentBucket.start_step tag c]
  exact (FragmentBucket.start_le_rows tag (Nat.succ_le_of_lt c.isLt)).trans e.capacity

variable {team frame offsets ctl live ports : ℕ} {Site : Type}
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => readings e.output
local notation "O" => readings orig
variable (x : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output)) (place : a.SparsePlacement frame ctl)
include x place

/-- Controller operands surviving the native emitter and stable bucketer are
read in the chronological supplemental output, including the newly emitted count. -/
theorem SparseEmission.loaded (control : f.control=ctl) (fields : (R).toLayout.Fields (src))
    (controls : ∀ j : Fin 37, (O) (ctl+j.val)=a.controls j.val) :
    (batchLayout a frame ctl ((R).before (src) (R).cells)).Loaded (readings x.memory) := by
  apply x.loaded_in_arena a place fields
  intro k hk
  have order := a.sparse_order place.cells
  have before := place.beforeBank
  have small := k.isLt
  exact (e.original _ (by rw [control]; omega) (.inl (by omega))).trans (controls k)

/-- Both writers preserve the populated native fragment arrays and each actual
receiving bank, irrespective of the shapes of the other teams' sparse arguments. -/
theorem SparseEmission.patch_region (addr : ℕ) (lo : a.cube.cellBank≤addr) (hi : addr<a.fragments.limit) :
    readings x.memory addr=(src) addr := by
  have order := a.sparse_order place.cells
  have merged : addr < (R).merged := hi.trans_le order.2.2.1
  apply x.original _ (.inr (place.sortedBank.trans lo)) (.inl merged)
  have call : (R).merged ≤ (R).calls := (a.task_bounds team frame offsets ctl).1
  have tasks : (R).merged ≤ (R).tasks := (a.task_bounds team frame offsets ctl).2.1
  have before := place.beforeBank
  have head := place.beforeControl
  change ¬(((R).tasks≤addr ∧ _) ∨ (∃ c<(R).cells,addr=(R).calls+3*c) ∨ addr=frame+90)
  rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega

/-- All six native words at a valid compact ordinal survive the subsequent
fragment, task, and supplemental passes. -/
theorem SparseEmission.six_word (control : f.control=ctl) {i k : ℕ} (hi : i<a.cube.cells) (hk : k<6) :
    readings x.memory (a.before.six+6*i+k)=(O) (a.before.six+6*i+k) := by
  let addr := a.before.six+6*i+k
  have order := a.sparse_order place.cells
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have above : a.fragments.limit≤addr := by dsimp only [addr]; omega
  have bank : a.cube.cellBank≤addr := by omega
  have ctlLo := place.beforeBank
  have frameLo := place.beforeControl
  have srcWord := e.original addr (by rw [control]; omega) (.inr above)
  apply Eq.trans _ srcWord
  have full : (R).merged+(R).cells≤addr := by change a.before.merged+a.cube.cells≤addr; dsimp only [addr]; omega
  apply x.original addr (.inr (place.sortedBank.trans bank)) (.inr full)
  have last : addr < a.before.limit := by dsimp only [addr]; omega
  have calls : (R).calls=a.before.limit := rfl
  have tasks : a.before.limit ≤ (R).tasks := Nat.le_add_right ..
  change ¬(((R).tasks≤addr ∧ _) ∨ (∃ c<(R).cells,addr=(R).calls+3*c) ∨ addr=frame+90)
  rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
section
/-! # Launching the physical sparse encoder from the actual report memory

Every bounded owned ordinal is decoded by the true typed-task producer.
The report memory supplies its compact cell header, live physical bits and
raw suffix. The fragment and patch images transport those words to the
sparse encoder, with explicit separation between all successive row writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments SparseExterior SignedTaskArena TypedTaskBuilder
open private ordered_stop from OAI.Computability.BorderVNP.FragmentRowsOwnedFit

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
variable {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}

/-- The actual cell in the chronological report memory, before fragment emission. -/
structure SparseCell (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : Memory w)
    (data : ℕ → ℕ → Bool) (i : ℕ) where
  /-- Global cell number of the compact task. -/
  number : Fin a.fragments.cells
  /-- Raw chronological count and use bits of this report. -/
  tail : List Bool
  bank : readings orig (f.host.cells+2*number.val+1)=a.cube.cellBank+number.val*a.cube.cellStride
  full : readings orig (f.supplied+number.val)+tail.length≤a.cube.cellStride
  sixNumber : readings orig (a.before.six+6*i)=number.val
  sixWidth : readings orig (a.before.six+6*i+2)=readings orig (f.supplied+number.val)
  tailLength : readings orig (a.before.tailWidths+number.val)=tail.length
  ordered : Ordered (readings orig (f.supplied+number.val)) 0 (spans (f.stream (readings orig)) data number.val)
  sources : ∀ r ∈ spans (f.stream (readings orig)) data number.val, r.Reads orig
  reports : CompactWrite.Source orig (readings orig (f.host.cells+2*number.val+1)+readings orig (f.supplied+number.val)) tail
  extent : (encode (readings orig (f.supplied+number.val)) tail 0 (spans (f.stream (readings orig)) data number.val)).length ≤ a.fragments.stride

variable (e : SparseEmission a f orig fit cells)
variable {team frame offsets ctl live ports : ℕ} {Site : Type} {data : ℕ → ℕ → Bool}
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => readings e.output
local notation "O" => readings orig
local notation "num" => TypedTaskBuilder.Layout.before (CellControlRows.Layout.toLayout R) (readings e.output) a.cube.cells
variable (x : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output)) (place : a.SparsePlacement frame ctl)

/-- The fragment collector and task builder address the same physical bank
and the same supplied-width array in the public geometry layout. -/
structure SparseGeometry (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (offsets ctl : ℕ) : Prop where
  control : f.control=ctl
  controller : ctl+37≤a.cube.header.header
  banks : f.host.cells=a.cube.hostDirectory
  widths : f.supplied=offsets+2*a.cube.cables
  widthEnd : f.supplied+a.cube.cells≤ctl

/-- Native sparse record for the compact owned cell of the selected ordinal. -/
noncomputable def SparseCell.owned {i : ℕ} (c : SparseCell a f orig data i) : SparseExterior.Owned :=
  emittedOwned a f (O) fit cells c.number data ((O) (f.host.cells+2*c.number.val+1))
    ((O) (f.supplied+c.number.val)) c.tail

include e x place in
/-- A live cell's real six-word header, bank and raw report bits in the
post-report memory suffice for its exact native sparse-entry precondition. -/
theorem SparseEmission.initial_in_patch {u v k i : ℕ} (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) (hi : i<num) (c : SparseCell a f orig data i)
    (global : c.number.val=globalCell (R).toLayout (src) i) :
    (c.owned (fit:=fit) (cells:=cells)).Initial (batchLayout a frame ctl num) i x.memory := by
  let g := c.number.val
  let width := (O) (f.supplied+g)
  let dense := (O) (f.host.cells+2*g+1)
  have ord := a.sparse_order place.cells
  have order := arena_order a
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have gc : g<a.cube.cells := c.number.isLt
  have index : i<a.cube.cells := hi.trans_le ((R).before_le (src) (R).cells)
  have pairRoom : a.fragments.start≤a.fragments.pairs ∧ a.fragments.pairs+2*a.fragments.cells ≤ a.fragments.triples ∧
      a.fragments.triples+3*a.fragments.capacity≤a.fragments.cursors ∧ a.fragments.cursors≤a.fragments.limit := by
    simp only [FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.triples,
      FragmentArena.Layout.cursors,FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external]; omega
  have size := e.capacity
  have kept (addr : ℕ) (ht : (a.fragments.pairs≤addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream (O)).length)) : readings x.memory addr=(src) addr :=
    e.patch_region x place _ (by omega) (by omega)
  have task := x.dense_task (show (R).sorted+(R).padded ≤ (R).tasks by have sorted := place.sortedBank; change a.p.sorted+a.p.padded ≤ (a.tasks 0 0 0 0).tasks; omega)
    (show (R).merged+(R).cells≤(R).tasks by change a.before.merged+a.cube.cells≤(a.tasks 0 0 0 0).tasks; omega) hi
  rw [←global] at task
  have hdr := geo.controller
  have group := a.cube.writer_order
  have limit := place.beforeBank
  have ptr : (src) ((R).banks+2*g+1)=dense := by
    change (src) (a.cube.hostDirectory+2*g+1)=_
    dsimp only [dense]; rw [geo.banks]
    apply e.original _ (by rw [geo.control]; omega) (.inl ?_)
    change _ < a.fragments.quads; omega
  have supplied : (src) ((R).offsets+2*(R).cables+g)=width := by
    change (src) (offsets+2*a.cube.cables+g)=_
    rw [←geo.widths]
    have before := geo.widthEnd
    exact e.original _ (by rw [geo.control]; omega) (.inl (by omega))
  have tail : (src) ((R).tails+g)=c.tail.length := by
    change (src) (a.before.tailWidths+g)=_
    have reserve : a.fragments.limit ≤ a.before.tailWidths := le_rfl
    exact (e.original _ (by rw [geo.control]; omega) (.inr (by omega))).trans c.tailLength
  have beforeCell (z : ℕ) (lo : a.cube.cellBank≤z) (upper : z<a.cube.stop) : readings x.memory z=(O) z :=
    (e.patch_region x place z lo (by omega)).trans (e.original _ (by rw [geo.control]; omega) (.inl (by omega)))
  have location (r : Span) (hr : r ∈ spans (f.stream (O)) data g) : r.source=dense+r.start := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq,tag⟩ := List.mem_filter.mp hq
    have eq : q.cell=g := of_decide_eq_true tag
    have found := (stream_located f.host (O) (fun j => (O) (f.supplied+j)) _ q hq).2
    change q.source=dense+q.start
    rwa [eq] at found
  have bank : dense=a.cube.cellBank+g*a.cube.cellStride := c.bank
  have full : width+c.tail.length≤a.cube.cellStride := c.full
  have spanReads (r : Span) (hr : r ∈ spans (f.stream (O)) data g) : r.Reads x.memory := by
    intro j hj
    have bound := ordered_stop c.ordered hr
    change r.start+r.bits.length ≤ width at bound
    have loc := location r hr
    apply (beforeCell _ (by omega) ?_).trans (c.sources r hr j hj)
    rw [loc,bank,Nat.add_assoc]
    exact cell_address gc (by omega)
  have tailReads : CompactWrite.Source x.memory (dense+width) c.tail := by
    intro j hj
    apply (beforeCell (dense+width+j) (by omega) ?_).trans (c.reports j hj)
    rw [bank,Nat.add_assoc]; exact cell_address gc (by omega)
  exact owned_initial_in_arena a f (O) fit cells c.number data c.tail frame ctl num i u v k e.bank e.output x.memory
    e.result kept c.bank c.full e.cables e.raw ⟨index,index.trans_le place.cells⟩ high
    ((e.six_word x place geo.control index (k:=0) (by decide)).trans c.sixNumber)
    ((e.six_word x place geo.control index (k:=2) (by decide)).trans c.sixWidth)
    (task.1.trans ptr) (task.2.trans (congrArg₂ Nat.add supplied tail)) c.ordered spanReads tailReads c.extent

/-- The total array used by the native loop. Its unused entries have empty fields,
so this definition also covers zero cells and zero owned rows. -/
noncomputable def SparseEmission.ownedArray {count : ℕ} (atRow : (i : Fin count) → SparseCell a f orig data i.val)
    (i : ℕ) : SparseExterior.Owned :=
  if hi : i<count then (atRow ⟨i,hi⟩).owned (fit:=fit) (cells:=cells) else ⟨0,0,0,⟨0,[],[]⟩⟩

include e x place in
/-- All actual sparse entry inputs and independence of earlier writes follow
simultaneously from the post-report owned rows and the genuine native bucket. -/
theorem SparseEmission.launch {u v k : ℕ} (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) (atRow : (i : Fin num) → SparseCell a f orig data i.val)
    (global : ∀ i, (atRow i).number.val=globalCell (R).toLayout (src) i.val) :
    let os := SparseEmission.ownedArray (fit:=fit) (cells:=cells) atRow
    let l := batchLayout a frame ctl num
    (∀ i < l.count, (os i).Initial l i x.memory) ∧
      ∀ i < l.count, ∀ j < i, ∀ addr, (os i).Source l i addr → (os j).Outside l j addr := by
  intro os l
  have row (i : ℕ) (hi : i<num) : os i=(atRow ⟨i,hi⟩).owned (fit:=fit) (cells:=cells) :=
    dite_eq_left hi
  refine ⟨fun i hi => (row i hi) ▸ e.initial_in_patch x place geo high hi (atRow ⟨i,hi⟩) (global _),?_⟩
  apply batch_independent a frame ctl num os (((R).before_le (src) (R).cells).trans place.cells)
  · intro i hi; rw [row i hi]; exact (atRow ⟨i,hi⟩).number.isLt
  · intro i hi; rw [row i hi]; exact e.triples_bound data (atRow ⟨i,hi⟩).number
  · intro i hi; rw [row i hi]; exact (atRow ⟨i,hi⟩).extent
  · intro i hi; rw [row i hi]; let c := atRow ⟨i,hi⟩
    exact (owned_bank_bounds a f (O) c.number data c.tail c.bank c.full c.ordered).2
  · intro i hi; rw [row i hi]; let c := atRow ⟨i,hi⟩
    exact (owned_bank_bounds a f (O) c.number data c.tail c.bank c.full c.ordered).1

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedScannerNetwork
section
/-! # Scanner results at the original report's physical network addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows.SparseGeometry

open Packing.RoutingOutputs

/-- A returned fragment's sparse directory lies at the offsets and control
pointers of the physical network identified by the registered task. -/
theorem atPhysicalAddresses {physical planner : SignedTaskArena.Layout}
    (same : physical = planner) {f : FragmentRows.Layout} {origin entries ports : ℕ}
    (stored : SparseGeometry planner f (bases origin planner.cube.cables planner.cube.cells entries).ends
      (controlsBase origin planner.cube.cables planner.cube.cells entries ports)) :
    SparseGeometry planner f (bases origin physical.cube.cables physical.cube.cells entries).ends
      (controlsBase origin physical.cube.cables physical.cube.cells entries ports) := by
  subst physical
  exact stored

open Lean Meta Elab Term in
/-- Recover the emitted record's own directory and native port count when the
scanner is consumed at the original network. -/
elab "issuedAtPhysicalGeometry%" same:term:max record:term:max : term => do
  let same ← elabTerm same none
  let record ← elabTerm record none
  let some layouts ← whnfUntil (← inferType same) ``Eq | throwError "expected equality of native layouts"
  let some geometry ← whnfUntil (← inferType record) ``SparseGeometry | throwError "expected native fragment geometry"
  let fields := geometry.getAppArgs
  let some ends ← whnfUntil fields[2]! ``Bases.ends | throwError "expected directory offsets"
  let some rectangle ← whnfUntil ends.getAppArgs.back! ``bases | throwError "expected native routing addresses"
  let some controls ← whnfUntil fields[3]! ``controlsBase | throwError "expected the native control pointer"
  let layout := layouts.getAppArgs
  let base := rectangle.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``atPhysicalAddresses)
    #[layout[1]!, layout[2]!, same, fields[1]!, base[0]!, base[3]!, controls.getAppArgs.back!, record]

/-- All 37 words read on the original emission agree at the physical
routing rectangle of the same signed task. -/
theorem controlsAtPhysicalAddresses {w : ℕ} {physical planner : SignedTaskArena.Layout}
    (same : physical = planner) {m : VPVNP.BurstRAM.Memory w} {origin entries ports : ℕ}
    (words : ∀ i : Fin 37, readings m
      (controlsBase origin planner.cube.cables planner.cube.cells entries ports + i.val) =
      planner.controls i.val) :
    ∀ i : Fin 37, readings m (controlsBase origin physical.cube.cables physical.cube.cells entries ports + i.val) =
      planner.controls i.val := by
  subst physical
  exact words

open Lean Meta Elab Term in
/-- Recover the saved RAM and address from the quantified control-word proof
produced by the returning scanner. -/
elab "issuedControlsAtPhysicalNetwork%" same:term:max words:term:max : term => do
  let same ← elabTerm same none
  let words ← elabTerm words none
  let some layouts ← whnfUntil (← inferType same) ``Eq | throwError "expected equality of task layouts"
  forallBoundedTelescope (← inferType words) (some 1) fun _ point => do
    let some equality ← whnfUntil point ``Eq | throwError "expected a native control-word equality"
    let some read ← whnfUntil equality.getAppArgs[1]! ``readings | throwError "expected the returned report RAM"
    let some index ← whnfUntil read.getAppArgs.back! ``Nat.add | throwError "expected the control slot"
    let some address ← whnfUntil index.getAppArgs[0]! ``controlsBase | throwError "expected the actual control pointer"
    let layout := layouts.getAppArgs
    let ram := read.getAppArgs
    let coords := address.getAppArgs
    return mkAppN (←mkConstWithLevelParams ``controlsAtPhysicalAddresses)
      #[ram[1]!, layout[1]!, layout[2]!, same, ram[2]!, coords[0]!, coords[3]!, coords[4]!, words]


end RoutingISA.FragmentRows.SparseGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentDirectoryReturn
section
/-! # The real fragment emitter and stable bucket on every returning path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator.ScheduleClock

variable {w u v k ctl : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => Layout.fromFrame head mem

/-- Recover the sparse emitter's actual intermediate image and the stable bucket
result at the final registers and memory of the given native return. -/
theorem emission_of_return (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (low : head+112 ≤ ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count = a.cube.cables) (raw : mem (head+9) ≤ a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    {es t mt} (run : Runs pub mac emitBucket s m es t mt) :
    ∃ e : SparseEmission a f m fit cellCount.symm, e.bank=t ∧ e.output=mt := by
  obtain ⟨_,_,_,rr,_,_,r,middle,_,image,_,result⟩ :=
    emitBucket_run pub mac s m a ctl u v k fit ptr words low below cables raw cellCount high
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) rr
  have quads : (f).quads=a.fragments.quads := by
    change mem (mem (head+92)+28)=_
    rw [ptr]
    exact words ⟨28,by decide⟩
  exact ⟨⟨.ofWords r middle,_,_,image,result,quads,cables,raw⟩,rfl,rfl⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
section
/-! # Physical task-frame readback after native emission and stable bucketing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena

variable {w team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cells)

local notation "old" => readings m
local notation "newMem" => readings e.output
local notation "task" => a.tasks team frame offsets ctl
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Task-builder frame fields and eight task allocation operands in the
actual native bucket's final RAM. They are the real report/control input
words, outside both the compact fragment arrays and count publication. -/
theorem SparseEmission.task_fields (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (outer : (R).Fields old)
    (calls : old (frame+14)=a.before.limit) (tasks : old (frame+89)=(task).tasks)
    (words : ∀ i : Fin 37, old (ctl+i.val)=a.controls i.val) : (task).Fields newMem := by
  have before := place.beforeControl
  have banks := place.beforeBank
  obtain ⟨cellStop,stop,_,_,_,_⟩ := a.sparse_order place.cells
  have fr (i : ℕ) (hi : i < 112) : (newMem) (frame+i) = old (frame+i) :=
    e.original _ (by rw [control]; omega) (.inl (by omega))
  have hdr (i : Fin 8) : (newMem) (ctl+i.val) = a.controls i.val := by
    have n := i.isLt
    exact (e.original _ (by rw [control]; omega) (.inl (by omega))).trans (words ⟨i.val,by omega⟩)
  obtain ⟨id,num,host,ends,nc,_,_,ptr⟩ := outer.frame
  have atZero := fr 0 (by decide)
  simp only [Nat.add_zero] at atZero
  have cZero := hdr ⟨0,by decide⟩
  simp only [Nat.add_zero] at cZero
  constructor
  · exact ⟨atZero.trans id,(fr 7 (by decide)).trans nc,(fr 14 (by decide)).trans calls,
      (fr 15 (by decide)).trans num,(fr 72 (by decide)).trans host,(fr 87 (by decide)).trans ends,
      (fr 89 (by decide)).trans tasks,(fr 92 (by decide)).trans ptr⟩
  · exact ⟨cZero,hdr 1,hdr 2,hdr 3,hdr 4,hdr 5,hdr 6,hdr 7⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskDirectoryRoom
section
/-! # Typed task-builder windows at the actual returned stable bucket memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena TypedTaskBuilder DiagonalTallyAllocation
open private before_order from OAI.Fused.W0032

variable {w u v k team frame offsets ctl : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cells)
local notation "old" => readings m
local notation "nowMem" => readings e.output
local notation "task" => a.tasks team frame offsets ctl

/-- Physical marker and supply bounds before native fragment emission. The
signed allocation locates the descriptor inverse rows below the receiving bank
and the report-tail counts above the fragment arena. -/
structure TaskSourceGeometry (a : SignedTaskArena.Layout) (frame offsets ctl : ℕ) (mem : ℕ → ℕ)
    (team : Option ℕ := none) : Prop where
  banks : frame+112 ≤ a.cube.hostDirectory
  offsetsLow : frame+112 ≤ offsets
  offsetsEnd : offsets+2*a.cube.cables+a.cube.cells ≤ ctl
  inverseEnd : a.p.sorted+2*a.p.padded ≤ a.cube.cellBank
  inverseControl : ctl+37 ≤ a.p.sorted ∨ a.p.sorted+2*a.p.padded ≤ ctl
  markers : a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded
  ranks : ∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
    mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded
  /-- The sparse emitter overwrites one low word at `ctl+29`. A
  team-specific bound is valid whenever its physical owner table survives
  that write. A uniform bound works for any placement of the controller. -/
  extents :
    let fits := fun c => mem (offsets+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride
    let allFit := ∀ c<a.cube.cells, fits c
    match team with
    | none => allFit
    | some u => allFit ∨
        ((∀ c<a.cube.cells, a.cube.hostDirectory+2*c ≠ ctl+29) ∧
          ∀ c<a.cube.cells, mem (a.cube.hostDirectory+2*c)=u → fits c)

/-- A source with a bound on every cell also bounds each team's owned cells. -/
theorem TaskSourceGeometry.atTeam {mem : ℕ → ℕ} (g : TaskSourceGeometry a frame offsets ctl mem) (t : ℕ) :
    TaskSourceGeometry a frame offsets ctl mem (some t) :=
  ⟨g.banks,g.offsetsLow,g.offsetsEnd,g.inverseEnd,g.inverseControl,g.markers,g.ranks,Or.inl g.extents⟩

/-- A true marker/supply geometry and the signed arena's single address ceiling
give every field of the native task-builder room certificate on the actual
returned bucket memory. -/
theorem SparseEmission.task_room_owned (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (g : TaskSourceGeometry a frame offsets ctl old (some team)) (high : a.endAddress w u v k < 2^w) :
    (task).Room nowMem w := by
  have before := place.beforeControl
  have banks := place.beforeBank
  have host := a.open_table_order.2.1
  have cellsCap : a.cube.cells ≤ a.before.bound.cells := place.cells
  have first := place.primary
  have offLo := g.offsetsLow
  have offEnd := g.offsetsEnd
  have invEnd := g.inverseEnd
  obtain ⟨lowStop,stopFrag,_,_,_,_⟩ := a.sparse_order place.cells
  have frags : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have tailBase : a.before.tailWidths=a.fragments.limit := rfl
  have tailStop : a.before.tailWidths+a.cube.cells ≤ a.before.limit := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := before_order a.before
    change a.before.start+a.cube.cells ≤ a.before.limit
    have first : a.before.start+a.before.bound.cells=a.before.supplement := rfl
    omega
  have low (a₀ : ℕ) (ne : a₀≠ctl+29) (hi : a₀<a.cube.cellBank) : (nowMem) a₀ = old a₀ :=
    e.original _ (control ▸ ne) (.inl (hi.trans_le (lowStop.trans stopFrag)))
  have rank (c : ℕ) (hc : c<a.cube.cells) : (nowMem) (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      (nowMem) (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded := by
    have mk := g.markers
    have separate := g.inverseControl
    rw [low _ (by omega) (by omega),low _ (by omega) (by omega)]
    exact g.ranks c hc
  have ext (c : ℕ) (hc : c<a.cube.cells) (belongs : (task).owner nowMem c=team) :
      (nowMem) (offsets+2*a.cube.cables+c)+(nowMem) (a.before.tailWidths+c) ≤ a.before.limit := by
    rw [low _ (by omega) (by omega),e.original _ (by rw [control]; omega) (.inr (by omega))]
    have size : old (offsets+2*a.cube.cables+c)+old (a.before.tailWidths+c) ≤ a.cube.cellStride := by
      obtain allFit | ⟨separate,ownedFit⟩ := g.extents
      · exact allFit c hc
      · apply ownedFit c hc
        change (nowMem) (a.cube.hostDirectory+2*c)=team at belongs
        rw [low _ (separate c hc) (by omega)] at belongs
        exact belongs
    have single := Nat.mul_le_mul_right a.cube.cellStride (show 1 ≤ a.cube.cells by omega)
    rw [Nat.one_mul] at single
    change a.cube.cellBank+a.cube.cells*a.cube.cellStride ≤ a.fragments.start at stopFrag
    omega
  have inputs : (task).InputBounds nowMem a.before.limit := by
    refine ⟨?_,?_,?_,g.markers,rank,ext⟩
    · change frame+112 ≤ _ ∧ ctl+28 ≤ _; omega
    · change a.cube.hostDirectory+2*a.cube.cells ≤ _ ∧ offsets+2*a.cube.cables+a.cube.cells ≤ _ ∧
        a.before.tailWidths+a.cube.cells ≤ _ ∧ a.p.sorted+2*a.p.padded ≤ _
      omega
    · change frame+112 ≤ a.cube.hostDirectory ∧ frame+112 ≤ offsets ∧ frame+112 ≤ a.before.tailWidths ∧ frame+112 ≤ a.p.sorted
      have := g.banks; omega
  have endFit : a.after.start < 2^w := by
    have last : a.after.start ≤ a.after.localBase := by rw [AfterTasks.localBase,a.after.footprint]; omega
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits] at high
    omega
  exact windows_room task nowMem a.before.limit a.p.scratchStride a.p.burstStride w inputs endFit

/-- The original fully bounded source can likewise be used at any team. -/
theorem SparseEmission.task_room (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (g : TaskSourceGeometry a frame offsets ctl old) (high : a.endAddress w u v k < 2^w) :
    (task).Room nowMem w :=
  e.task_room_owned control place (g.atTeam team) high

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskDirectoryReturn
section
/-! # Typed input fields and numerical room on each native stable-bucket return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "task" => a.tasks team head offsets ctl

/-- Every native return of the joined fragment emitter and bucket has the
exact field loads and numeric room used by the next task builder. The two
predicates refer to the actual output memory of that particular return. -/
theorem task_inputs_of_return_owned (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m) :
    (task).Fields (readings x.val.2.2) ∧ (task).Room (readings x.val.2.2) w := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,_,out⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below
    cables raw cellCount high x.property
  rw [←out]
  exact ⟨e.task_fields ptr place outer calls tasks words,e.task_room_owned ptr place geometry high⟩

/-- A source bounded at every cell supplies the same native task-builder input. -/
theorem task_inputs_of_return (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m) :
    (task).Fields (readings x.val.2.2) ∧ (task).Room (readings x.val.2.2) w :=
  task_inputs_of_return_owned pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks (geometry.atTeam team) x

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskGeometryPublication
section
/-! # Address and marker bounds from the signed geometry output reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Packing Packing.RoutingOutputs GeometryAdvice

/-- The signed geometry emits its complete descriptor inverse after the
37 scalar controls and before the cube header. Its published marker and report
width bounds therefore suffice for the source geometry of the actual task scan. -/
theorem task_geometry_of_publication_at (a : SignedTaskArena.Layout) (mem : ℕ → ℕ) (scope : Option ℕ)
    {frame fresh profile gates outputs bits w J A descriptorColumn : ℕ}
    (low : frame+112 ≤ fresh) (cellCap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w) :
    let origin := Allocation.dest fresh profile gates outputs bits
    let tbl := bases origin a.cube.cables a.cube.cells J
    let ctl := controlsBase origin a.cube.cables a.cube.cells J A
    a.p.sorted=ctl+37+descriptorColumn →
    a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded →
    (∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded) →
    (∀ c < a.cube.cells, scope.elim True (fun team => mem (a.cube.hostDirectory+2*c)=team) →
      mem (tbl.ends+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride) →
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame tbl.ends ctl mem scope := by
  intro origin tbl ctl sorted markers ranks widths
  have start : frame+112 ≤ origin := by dsimp [origin,Allocation.dest,Allocation.temp]; omega
  have stop : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,origin]; omega
  have address : frame+112 ≤ tbl.ends ∧ tbl.ends+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [tbl,ctl,controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have headerBank := a.open_table_order.1
  obtain ⟨hdr,_,_,_,_,_,power,powers,group,team,owners,pairs,_⟩ := a.cube.group_order
  constructor
  · exact ⟨by omega,by omega,.inl (by omega),by omega,by omega,cellCap⟩
  · refine ⟨by omega,address.1,address.2.1,by omega,.inl (by omega),markers,ranks,?_⟩
    cases scope with
    | none => exact fun c hc => widths c hc trivial
    | some t => exact Or.inr ⟨fun c _ => by omega,fun c hc owned => widths c hc owned⟩

/-- An all-cell extent bound gives the unrestricted version of the same
physical marker and report geometry. -/
theorem task_geometry_of_publication (a : SignedTaskArena.Layout) (mem : ℕ → ℕ)
    {frame fresh profile gates outputs bits w J A descriptorColumn : ℕ}
    (low : frame+112 ≤ fresh) (cellCap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w) :
    let origin := Allocation.dest fresh profile gates outputs bits
    let tbl := bases origin a.cube.cables a.cube.cells J
    let ctl := controlsBase origin a.cube.cables a.cube.cells J A
    a.p.sorted=ctl+37+descriptorColumn →
    a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded →
    (∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded) →
    (∀ c < a.cube.cells, mem (tbl.ends+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride) →
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame tbl.ends ctl mem := by
  intro origin tbl ctl sorted markers ranks widths
  exact task_geometry_of_publication_at a mem none low cellCap total cube sorted markers ranks (fun c hc _ => widths c hc)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentArgumentInputArena
section
/-! # Real public argument inputs on the signed fragment and task arenas -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "task" => a.tasks team head offsets ctl

/-- Place the emitter, stable bucket and task builder in the actual signed
argument stage. The final sparse continuation is queried at its own builder's
published image for each returning bucket memory. -/
noncomputable def ArgumentInput.ofOwnedArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (continuation : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m,
      ∀ result : Memory w, readings result=(task).published (readings x.val.2.2) → SparseCallInput pub result) :
    ArgumentInput pub mac s m := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  have src := task_inputs_of_return_owned pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry
  exact ⟨FragmentDirectoryInput.ofArena pub m a fit ptr words place.beforeControl below cables raw cellCount high,
    task,rfl,fun x => (src x).1,fun x => (src x).2,continuation⟩

/-- Construct the public argument input when every cell extent is already fitted. -/
noncomputable def ArgumentInput.ofArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (continuation : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m,
      ∀ result : Memory w, readings result=(task).published (readings x.val.2.2) → SparseCallInput pub result) :
    ArgumentInput pub mac s m :=
  ArgumentInput.ofOwnedArena pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks
    (geometry.atTeam team) continuation

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalArgumentFromReachedTask
section
/-! # Preparing an argument input from its reached task-builder memory

The first two deterministic native producers can run before any sparse call
has returned. A sparse input on their one reached memory suffices on every
published image in the report continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "task" => a.tasks team head offsets ctl

/-- Run the emitter, stable bucket and typed task builder on the post-report
memory, then use the sparse source at their actual return. Observing a full
argument return is unnecessary for constructing the inverse report fiber. -/
theorem ArgumentInput.ofOwnedTask (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9)≤a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (sparse : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(task).published (readings e.output) → Nonempty (SparseCallInput pub next.val.2.2)) :
    Nonempty (ArgumentInput pub mac s m) := by
  have order := a.sparse_order place.cells
  have below := place.beforeBank.trans (order.1.trans order.2.1)
  let fr := FragmentDirectoryInput.ofArena pub m a fit ptr words place.beforeControl below cables raw cellCount high
  obtain ⟨events,bank,bucket,run,_,_⟩ := fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom
  let first : Returns emitBucket pub mac s m := ⟨(events,bank,bucket),run⟩
  obtain ⟨e,hb,hm⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below cables raw cellCount high run
  have fields := e.task_fields ptr place outer calls tasks words
  have room := e.task_room_owned (team:=team) ptr place geometry high
  obtain ⟨trace,r,mt,rb,_,image⟩ := TypedTaskBuilder.program_run pub mac e.bank e.output task rfl fields room
  let next : Returns TypedTaskBuilder.program pub mac e.bank e.output := ⟨(trace,r,mt),rb⟩
  obtain ⟨arg⟩ := sparse first e hb hm next image
  refine ⟨ArgumentInput.ofOwnedArena pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry ?_⟩
  intro x result published
  have settled := (x.property.unique_of_deterministic (by decide) run).2.2
  have eqReads : readings result=readings mt :=
    published.trans ((congrArg (fun z : Memory w => (task).published (readings z)) (settled.trans hm.symm)).trans image.symm)
  have eqMemory : mt=result := funext fun z => Fin.ext (congrFun eqReads z).symm
  exact eqMemory ▸ arg

/-- Specialize the reached-task construction when all global extents are fitted. -/
theorem ArgumentInput.ofReachedTask (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9)≤a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (sparse : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(task).published (readings e.output) → Nonempty (SparseCallInput pub next.val.2.2)) :
    Nonempty (ArgumentInput pub mac s m) := by
  exact ArgumentInput.ofOwnedTask pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks
    (geometry.atTeam team) sparse

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSparseReports
section
/-! # Physical operands after every real sparse field-report preparation

The genuine producer, bucket, patch and compression images determine a
word RAM at each field report. A proof on that computed image supplies
all rows and cube operands for the team, uniformly across returning paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open Crossing Packing FiniteDiagonal VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w}

/-- Word RAM of the computed five-stage result at the chosen report bits. -/
noncomputable def Inputs.imageMemory (a : Inputs pub m) : Memory w := fun i => word w (a.image i)

/-- Each actual final memory equals this word RAM at every address. -/
theorem Inputs.eq_imageMemory (a : Inputs pub m) (out : Memory w) (same : readings out=a.image) :
    out=a.imageMemory := by
  funext i
  apply Fin.ext
  change (out i).val=(word w (a.image i)).val
  have atI := congrFun same i
  change (out i).val=a.image i at atI
  rw [←atI,word_val _ _ (out i).isLt]

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {D n b h K t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  {l : Reports.Layout} {rows : List Reports.Row} (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  (start : Reports.Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w) (fields : l.scalars=Fintype.card F)
  (a : ∀ c : TaskReadback.Matrices F l.digits rows, Inputs pub ((Reports.Start.matrixEquiv start mac s F fields) c).val.2.2)
  (ready : ∀ c, (a c).Ready) (Y : CubePacket.Inputs n b h K t F)
  (length previous ticks : ℕ)

local notation "Values" => TaskReadback.Matrices F l.digits rows

include ready in
/-- Native reports and all physical private-call operands, from numerical
source conditions on the actual computed compression image. Each report can
have its own sparse description for the same physical driver. -/
theorem preparedReports
    (operands : ∀ c : Values, let final := (a c).imageMemory
      ∃ (X : Cells.Inputs F) (sparse : ℕ → SparseExterior.Field),
        Cells.Prepared X pub final length (.sparse sparse) ∧ CubePacket.Prepared Y pub final ∧ CubePacket.Sources Y X.layout ∧
        Merged.RowInputs V R bank z u l.digits rows order X c ∧
        (∀ i < X.layout.cells, (final (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        previous+(Reports.setup.slots+Reports.ticks rows+(a c).cost)+X.validatorCost pub final+X.scalarCost+Y.cost ≤ ticks) :
    ∃ E : Values ≃ Returns prepareSparseTasks pub mac s m, ∀ c, let out := E c
      (∀ i : Fin rows.length, ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∃ (X : Cells.Inputs F) (sparse : ℕ → SparseExterior.Field),
        Cells.Prepared X pub out.val.2.2 length (.sparse sparse) ∧ CubePacket.Prepared Y pub out.val.2.2 ∧
        CubePacket.Sources Y X.layout ∧ Merged.RowInputs V R bank z u l.digits rows order X c ∧
        CellDispatch.Frame.ofMemory pub out.val.2.2=⟨X.layout.team,X.layout.calls,X.layout.cells⟩ ∧
        (∀ i < X.layout.cells, (out.val.2.2 (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        previous+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+Y.cost ≤ ticks := by
  let E := matrixReturns start mac s F fields a ready
  refine ⟨E,fun c => ⟨matrixReturns_bits start mac s F fields a ready c,?_⟩⟩
  obtain ⟨X,desc,ok,cube,sites,host,owners,time⟩ := operands c
  obtain ⟨_,_,_,cost,_,image⟩ := matrixReturns_spec start mac s F fields a ready c
  change traceCost (E c).val.1 ≤ Reports.setup.slots+Reports.ticks rows+(a c).cost at cost
  have memEq : (E c).val.2.2=(a c).imageMemory := (a c).eq_imageMemory _ image
  rw [memEq]
  refine ⟨X,desc,ok,cube,sites,host,?_,owners,by omega⟩
  unfold CellDispatch.Frame.ofMemory
  rw [ok.pointer]
  congr 1
  · exact ok.fields.outer.1
  · exact ok.fields.outer.2.2.1
  · exact ok.fields.outer.2.2.2.1

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI
end
