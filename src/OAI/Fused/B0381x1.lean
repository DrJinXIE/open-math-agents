-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0381x0
import OAI.Fused.B0356
import OAI.Computability.BorderVNP.CubeTeamOwnedArenaFacts
import OAI.Fused.B0340x0
import OAI.Fused.B0363x0
import OAI.Fused.B0345

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksAllocation
section
/-! # Joint physical allocation for the finite-field cube lookup

The immutable cube deck follows the routed input arena. Report controls follow
that deck, then the signed task windows and the three cube lookup arrays.
All reservations use the original public length capacities. Only the owned
vertex prefix is written and read by the team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation DiagonalTallyPacketEmit
open private packet_end_le from OAI.Fused.B0353x2

variable {F : Type*} [Fintype F] (a : CubeArena.Layout)
variable (table : TableEntry a.n a.b a.h a.K a.s → F) (B : Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)

local notation "stop" => CubeConstants.arenaEnd a.stop (CubeDeck.entry table)
local notation "width" => argumentWidth a.n a.b a.h a.K a.s
local notation "bank" => bankWidth a.n a.b a.h a.K a.s

/-- Use the true cube shape and the maximal public vertex count in the report allocation. -/
noncomputable def sizes : Bounds := {B with vertices := a.vertexCap, cubeWidth := width}

/-- The report controls and supplemental row source banks begin after the fixed field deck. -/
noncomputable def before : BeforeTasks := ⟨stop,sizes a B⟩

/-- All writable cell call, task, scratch and burst words follow the public inputs. -/
noncomputable def tasks : TypedTaskBuilder.Layout := l.windows (before a table B).limit sw bw

/-- Lookup rows, bit references and selected scalar words follow all signed task windows. -/
noncomputable def after : AfterTasks := ⟨l.windowsEnd (before a table B).limit sw bw,sizes a B⟩

/-- Frame supplied to the scalar cube lookup. The dynamic count is exactly the
published number of owned triples. -/
noncomputable def frame (count : ℕ) : Frame :=
  ⟨count,a.vertexBase,a.stop+2,(after a table B l sw bw).lookupRefs,(after a table B l sw bw).lookupRows,
    a.stop,a.stop+1,width,Fintype.card (Vertex (a.n+1))⟩

/-- Native counts of the real ordered roles fit the preallocated triple column. -/
theorem team_count (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ) (t : ℕ) :
    (CubeVisits.teamList axis a.header.blocks owner t).length ≤ a.vertexCap := by
  let scan := a.scanner 0 t axis.val 0
  let total := scan.d*scan.d
  have c := CubeTriple.prefix_length (l:=scan) axis a.header.blocks owner total le_rfl
  have full : CubeTriple.visited axis a.header.blocks owner t total = CubeVisits.teamList axis a.header.blocks owner t := by
    simp only [CubeTriple.visited,CubeVisits.teamList,total,scan,CubeArena.Layout.scanner,
      List.take_of_length_le (show (List.finRange (a.header.d*a.header.d)).length ≤ a.header.d*a.header.d by simp)]
  have published := (congrArg List.length full).symm.trans c
  have cap := a.scanner_capacity 0 t axis.val 0 (TeamRows.wordOwner owner)
  change a.vertexBase+3*TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexBase+3*a.vertexCap at cap
  exact published.le.trans (show TeamRows.vertexPrefix scan (TeamRows.wordOwner owner) a.n a.header.blocks total ≤ a.vertexCap by omega)

private theorem order : a.header.header ≤ a.header.packetBase ∧ a.header.packetBase ≤ a.packetEnd ∧
    a.packetEnd ≤ a.singleBank ∧ a.singleBank ≤ a.vertexBase ∧ a.publicBase ≤ a.stop ∧
    a.stop ≤ stop ∧ stop ≤ (before a table B).limit ∧ (before a table B).limit ≤ (after a table B l sw bw).start := by
  have sep := a.separated
  have pair : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  refine ⟨?_,Nat.le_add_right ..,?_,sep.2.1,sep.2.2.2.1.trans (pair.trans sep.2.2.2.2.2),?_,?_,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · unfold CubeArena.Layout.singleBank; omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · rw [BeforeTasks.footprint]; dsimp only [before]; omega
  · dsimp only [after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The deck, triple directory and every true packet-bank interval all precede
the cell call table and scratch arena, for this one fixed allocation. -/
theorem sources (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {count : ℕ} (cap : count ≤ a.vertexCap) :
    let C := tasks a table B l sw bw
    C.SourceRange a.stop (stop-a.stop) ∧ C.SourceRange a.vertexBase (3*count) ∧
      ∀ p, C.SourceRange (A.packetAddr p) bank := by
  intro C
  obtain ⟨_,_,packetHi,singleHi,publicHi,deckStart,limit,_⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have keep (base len : ℕ) (h : base+len ≤ (before a table B).limit) : C.SourceRange base len :=
    ⟨h.trans (by dsimp [C,tasks,TypedTaskBuilder.Layout.windows]; omega),.inl h⟩
  refine ⟨keep _ _ (by omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have row := packet_end_le A p
  rw [placed] at row
  change A.packetAddr p+bank ≤ a.packetEnd at row
  omega

/-- Every bound used by the native field lookup holds on the allocated addresses.
Only the top word needs to fit in the actual machine width. -/
theorem rooms (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (placed : A.packetBase = a.header.packetBase) {w count origin : ℕ} (cap : count ≤ a.vertexCap)
    (frameRoom : origin+112 ≤ a.header.header) (space : (after a table B l sw bw).packed ≤ 2^w) :
    let f := frame a table B l sw bw count
    let dst := (after a table B l sw bw).ids
    origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*width ≤ dst ∧ dst+f.count < 2^w := by
  intro f dst
  obtain ⟨head,packetLo,packetHi,singleHi,publicHi,deckStart,limit,afterStart⟩ := order a table B l sw bw
  have vertexHi : a.vertexBase+3*count ≤ a.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have vertexLo : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have start : stop ≤ f.descriptors := limit.trans afterStart
  have ref : f.refs = f.descriptors+2*a.vertexCap := rfl
  have pos : dst = f.refs+a.vertexCap*width := rfl
  have words : dst+a.vertexCap+1 ≤ 2^w := space
  change origin+112 ≤ a.stop ∧ stop ≤ f.descriptors ∧ a.vertexBase+3*count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bank ≤ f.descriptors) ∧
      f.descriptors+2*count ≤ f.refs ∧ f.refs+count*width ≤ dst ∧ dst+count < 2^w
  refine ⟨by omega,start,by omega,fun p => ?_,by omega,?_,by omega⟩
  · have row := packet_end_le A p
    rw [placed] at row
    change A.packetAddr p+bank ≤ a.packetEnd at row
    omega
  · rw [pos]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleNative
section
/-! # The field lookup directory returned by the complete native team traversal

The team receives the installed fixed deck above the mutable vertex arena.
The actual strict and diagonal callbacks thread the complete triple column
through every ordered role. The publication returns both its length and each
owned vertex's physical input bank in the same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA RoutingISA.Owned
open DiagonalTallyPacketEmit (Visit Frame)
open scoped Classical

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} (A : Data n l.d blocks b h K s)
variable (owner : Fin l.d → ℕ)

local notation "vertices" => CubeVisits.teamList A.axis blocks owner l.teamID
local notation "reading" => visit A.packetBase (bankWidth n b h K s) A.select A.demand A.supply

/-- Concrete chronological visits and their actual field lookup inputs on this team. -/
noncomputable def visits (i : Fin (vertices).length) : Visit n b h K s := reading ((vertices).get i)

/-- Physical readout returned to the cube lookup and the subsequent cell routines. -/
structure Readback (power base stop : ℕ) (original mem : Memory w) : Prop where
  count : readings mem (l.frame+46)=(vertices).length
  pointer : readings mem (l.frame+78)=base
  triples : ∀ i, (visits (l := l) A owner i).tripleAt (readings mem) (base+3*i.val)
  views : ∀ x : View n l.d blocks (h*b), owner (x.row A.axis).1=l.teamID → A.Holds mem x
  sourceWords : ∀ a ∈ source l power n, a ≠ l.frame+46 → mem a=original a
  above : ∀ a, stop ≤ a → mem a=original a

variable {A owner} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {original mem : Memory w}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- The real `ownedGroups` program executes on its physical length advice and
routed packet input. Its actual returned memory contains every triple in the
team's chronological list and every incident bank, and retains the fixed deck
placed above the column. -/
theorem native_run (mac : TeamOpcode.Macros w 8) (r : Bank w) :
    TraceRun pub mac (ownedGroups n b h K s) r original (choices l (wordOwner owner) (A.privateTapeAt l))
      (4+(ticks l (wordOwner owner) (physicalCostAt l blocks b h K s A.axis)+11))
      (fun _ mt => Readback A owner power base stop original mt) := by
  let J (q : ℕ) (mu : Memory w) := Past (l := l) A owner base q mu ∧ ∀ a, stop ≤ a → mu a=original a
  have start : J 0 original := ⟨past_zero A owner base original,fun _ _ => rfl⟩
  have skip (v : Fin l.d × Fin l.d) (miss : owner v.1 ≠ l.teamID) (mu : Memory w) (old : J (key v) mu) :
      J (key v+1) mu := by
    let q := finProdFinEquiv v
    have pair : pairAt l.d q = v := finProdFinEquiv.symm_apply_apply _
    exact ⟨old.1.skip q (pair ▸ miss),old.2⟩
  have step (v : Fin l.d × Fin l.d) (own : owner v.1 = l.teamID) (u : Bank w) (mu : Memory w) (t : Bank w) (mt : Memory w)
      (old : J (key v) mu) (cursor : readings u 7=base+3*vertexPrefix l (wordOwner owner) n blocks (key v))
      (stages : PhysicalStages A power actual pub u mu t mt v) : J (key v+1) mt :=
    ⟨stage P v own cursor old.1 stages,fun a upper => (stage_above P v own cursor stages a upper).trans (old.2 a upper)⟩
  apply (P.physical_run_induction mac r J start skip step).mono le_rfl
  intro t mt done
  obtain ⟨pre,⟨past,above⟩,rfl⟩ := done.publication
  have ptr : readings pre (l.frame+78)=base := by
    have same := done.sourceWords _ (primary (by decide : 78<112)) (by omega)
    rw [publishVertexCount_other _ _ _ _ (by omega)] at same
    exact (congrArg Fin.val same).trans P.directory
  obtain ⟨count,here,triples⟩ := published A owner base pre t past ptr (frame_before P) done.vertex
  refine ⟨count,here,triples,done.views,done.sourceWords,?_⟩
  intro a upper
  have before := frame_before P
  have stopRoom : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  exact (publishVertexCount_other _ _ _ _ (by omega)).trans (above a upper)

/-- Every selected triple's vertex input is available at its physical local bank. -/
theorem Readback.banks (done : Readback (l := l) A owner power base stop original mem) (i : Fin (vertices).length) :
    let v := visits (l := l) A owner i
    VertexAt mem v.base v.selector v.vertex v.ends v.supply := by
  let pv := (vertices).get i
  let x : View n l.d blocks (h*b) := .vertex pv.1 pv.2
  have owns := (CubeVisits.mem_teamList A.axis blocks owner l.teamID pv).mp (List.get_mem vertices i)
  apply done.views x
  exact (View.vertex_row_owner A.axis pv.1 pv.2) ▸ owns

/-- The genuine fixed field deck survives the entire row traversal and publication.
The final frame may use its newly computed directory count. -/
theorem Readback.deck {F : Type*} [Fintype F] (done : Readback (l := l) A owner power base stop original mem)
    (table : TableEntry n b h K s → F) (before after : Frame) (fresh : ℕ) (place : stop ≤ fresh)
    (boot : CubeDeck.At table before fresh (readings original)) : CubeDeck.At table after fresh (readings mem) :=
  CubeDeck.At.preserve table before fresh boot after fun a lo _ => congrArg Fin.val (done.above a (place.trans lo))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalSignedVisitOrder
section
/-! # Actual owned-cube triple ranks for the signed path tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal Diagonal.CellEntries RoutingISA FiniteEvaluator
open BorderVNP.Cube.Tally VPVNP.BurstRAM
open scoped Classical

variable {n d blocks b h K s D B T H U : ℕ} {P : Type*} {bits : P → ℕ}
    {Cell : Type} [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T)
    (a : Path N cell n d blocks b h K s) (t : Fin T)

/-- The genuine vertex ordering of the team's native directed symbol-pair scan. The
grouping coordinate is chosen from this very path's packet selectors. -/
noncomputable def nativeVertexOrder :
    Fin (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length ≃
      {v // pathOwner label team a (.inr v)=t} :=
  (CubeVisits.teamEquiv (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).trans
    (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

/-- Keep the proven cell and use orders and number the owned vertices by their
physical rank in the true generated three-word column. -/
noncomputable def Orders.withNativeVertices (o : Orders tags words label team a t) :
    Orders tags words label team a t :=
  { o with
    nVertex := (CubeVisits.teamList (chosen b s a.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
    vertices := nativeVertexOrder label team a t }

/-- The packet selectors, incident words and edge assignments passed to the native
lookup are those of the same physical path. The singleton reservation is filled
from its actual singleton word at each legal lane. -/
noncomputable def pathBanks (base singles : ℕ) : Padding.Banks.Data n d blocks b h K s :=
  ⟨chosen b s a.2.2.2.1,base,singles,a.2.2.2.1,a.2.2.1,a.2.2.2.2,
    Scatter.SingleRowData.extendSlots a.2.1⟩

variable {d' : TeamRowPrepare.Layout} {NN : Network D P bits} {host : NN.Site → Cell}

omit [DecidableEq Cell] in
/-- Reading the actual triple at its finite native rank returns the table position
of that packet and vertex in the mathematical signed expansion. -/
theorem nativeVisit_id (base singles : ℕ) (owner : Fin d'.d → Fin T)
    (path : Path NN host n d'.d blocks b h K s) (labels : Cell → Label (n+1) d'.d)
    (thisTeam : Fin T) (same : d'.teamID=thisTeam.val) (id : TableEntry n b h K s → Fin U)
    (i : Fin (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) thisTeam.val).length) :
    id ((CubeTriple.visits (l:=d') (pathBanks path base singles) (Fin.val ∘ owner)
      (Fin.cast (by rw [same]; rfl) i)).entry D) =
      pathPacketID (fun _ => id) path ((nativeVertexOrder labels owner path thisTeam) i).val := by
  let line := fun v => CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ owner) v
  have get {A : Type} {xs ys : List A} (hxy : xs=ys) (j : Fin xs.length) :
      ys.get (Fin.cast (congrArg List.length hxy) j)=xs.get j := by subst ys; rfl
  have agree := get (congrArg line same.symm) i
  let atEntry := fun pv : Packet n d'.d blocks × Vertex (n+1) =>
    id (packetEntry D b s (path.2.2.2.1 pv.1) pv.2 (path.2.2.1 pv.1) (path.2.2.2.2 pv.1))
  exact congrArg atEntry agree

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end
