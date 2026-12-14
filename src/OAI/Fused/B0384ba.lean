-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0384a
import OAI.Fused.B0321x0
import OAI.Fused.B0321x1

-- SOURCE OAI.Computability.BorderVNP.CellTeamPreparedPaths
section
/-! # Live operand words and charged histories through the native private-cell stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CompactMachine

variable {w count : ℕ} {Site : Type}

/-- The typed-task producer writes only its compact rows, the global call owner
column and its returned row count. -/
theorem task_published_outside (l : TypedTaskBuilder.Layout) (m : ℕ → ℕ) (a : ℕ) (clear : ¬ l.outputAt a) :
    l.published m a = m a := by
  have frame : a ≠ l.frame+90 := fun h => clear (.inr (.inr h))
  rw [TypedTaskBuilder.Layout.published,Function.update_of_ne frame,l.image_outside m l.cells le_rfl a clear]

/-- Read back any genuine live descriptor, reference, source field or guessed bit
that lies outside all three mutation regions. This holds for every private signed
call outcome and includes every intermediate store of the packet preparation. -/
theorem preserved_after_calls {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (l : TypedTaskBuilder.Layout) (m m₁ : Memory w) (owned : ℕ → Owned Site)
    (published : readings m₁=l.published (readings m)) (a : ℕ) (clear : ¬ l.outputAt a)
    (outside : ∀ i < count, (owned i).cell.Outside a ∧ (owned i).typed.Outside w a) :
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    (pub 0).val+15 < 2^w →
    (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w →
    ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf → mf a=m a := by
  intro patched mt frame room s es t mf run
  obtain ⟨_,_,_,_,_,done⟩ := directory_decode frame room run
  rw [done]
  have typed : mt a=patched a :=
    TypedBatch.preserve patched (fun i => (owned i).typed) (i:=0) (Nat.zero_le count) a
      (fun i _ hi => (outside i hi).2)
  have patch : patched a=m₁ a :=
    preserve m₁ (fun i => (owned i).cell) (i:=0) (Nat.zero_le count) a (fun i _ hi => (outside i hi).1)
  rw [typed,patch]
  apply Fin.ext
  change readings m₁ a=readings m a
  rw [published,task_published_outside l _ a clear]

/-- Accepted histories of the combined supplemental prepass, real typed initializer
and signed directory calls fit the actual accumulated sparse charge. The private
tape clock and probe width apply separately to every instruction. -/
theorem within_prepared {table controls n : ℕ} {pub : Arg → Word w}
    (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (owned : ℕ → Owned Site)
    (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched rows count
    let f := Frame.ofMemory pub patched
    let mac := install TypedBatch.cellDriver n routines
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    f.base+3*f.count ≤ 2^w →
    ∀ bits es, TeamRAM.execute ((prepareArguments.seq callOwnedCells).program.fetch pub mac) ⟨0,s⟩ m bits = some es →
      TeamContraction.Within (nativeCharge owned f mt count) (TeamScales.width n (1/2)) (n^25) es := by
  intro rows patched mt f mac placed control space bits es returned
  obtain ⟨pre,t,prep,cost,flags,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len
    base ctrl taskFit controlFit init alloc
  have ff : Frame.ofMemory pub mt=f := control.survives.1
  have fit : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ space
  have mem := ((CompactBatch.mem_prepared_iff_of (by decide) (by decide) prep
    (mem_choices TypedBatch.cellDriver n routines) (by omega) fit).mp returned).1
  rw [ff] at mem
  obtain ⟨post,hpost,rfl⟩ := Finset.mem_map.mp mem
  have bounded := TypedBatch.directory_within TypedBatch.cellDriver routines placed alloc.typed
    (fun i hi => (init i hi).typedRoom.2) control post hpost
  have ordinary (e : TeamRAM.Event w) (he : e ∈ pre) : e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have zero := prep.deterministic_extra (by decide) e he
    rw [(flags e he).1]
    exact ⟨by omega,Nat.zero_le _⟩
  change TeamContraction.Within _ _ _ (pre++post)
  refine ⟨?_,fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).1) (bounded.length e),
    fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).2) (bounded.choices e)⟩
  rw [VPVNP.RAMBuckets.cost_append]
  exact Nat.add_le_add cost bounded.cost

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorSupplementalCost
section
/-! # Charging the supplemental initializer after native exterior compression -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse Cube.TeamRowClock

variable {Site : Type} {w : ℕ}

/-- The cell placement used by the initializer after the sparse pass publishes
the address and length of its encoded field. -/
def Owned.placed (o : Owned) (l : Layout) (p : Placed Site) : Placed Site :=
  { p with externalBase := o.dest l, external := o.field.bytes }

/-- Updating the exterior preserves the typed public and original-site parts. -/
theorem Owned.placed_parts (o : Owned) (l : Layout) (p : Placed Site) :
    (o.placed l p).parts = p.parts := rfl

/-- The compressed placements still describe the cells in the live geometry sort. -/
theorem supplemental_shape {S : Type} {C : ℕ} {D : CellPacketGeometry.SiteWords.Directory S Site C}
    (l : Layout) (o : Fin C → Owned) (p : Fin C → Placed Site) (shape : TypedBatch.SourceShape p D) :
    TypedBatch.SourceShape (fun c => (o c).placed l (p c)) D :=
  ⟨shape.privateWires,shape.boxes,shape.records,shape.reports⟩

/-- The supplemental task in the same compact slot after publishing its sparse field. -/
def Owned.supplemental (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    Supplement.Batch.Owned Site :=
  { src with placed := o.placed l src.placed }

/-- Its seven-word initializer is exactly the task whose row and sources were
established by the native sparse writer. -/
theorem Owned.supplemental_typed (o : Owned) (l : Layout) (src : Supplement.Batch.Owned Site) :
    (o.supplemental l src).typed = o.typed l src.typed := rfl

/-- The compact ordinal selects both the true original supplemental task and
the exterior encoded for its global cell. -/
noncomputable def supplementalRow (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (i : ℕ) : Supplement.Batch.Owned Site :=
  (cells (TypedTaskBuilder.globalCell l.toLayout mem i)).supplemental sl
    (Supplement.Batch.produced l mem p geom extra i)

/-- Read the compact task row, encoded bytes, and original chunk sources from the
native sparse pass's output. The prepass only supplies the old row and its geometry. -/
theorem produced_stored_after (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (before after : Memory w) (i : ℕ) (hi : i < sl.count) :
    let owned := fun j => cells (TypedTaskBuilder.globalCell l.toLayout mem j)
    let tasks := fun j => (Supplement.Batch.produced l mem p geom extra j).typed
    readings after = written sl owned (readings before) sl.count →
      Protected sl owned tasks →
      (tasks i).Stored before sl.tasks i →
      WordsAt (readings before) (tasks i).cell.descriptorBase (descriptors (tasks i).cell.chunks) →
      (∀ c ∈ (tasks i).cell.chunks, c.Stored (readings before)) →
      let task := (supplementalRow l mem sl cells p geom extra i).typed
      task.Stored after sl.tasks i ∧ task.cell.Stored after := by
  intro owned tasks post safe row desc chunks
  exact stored_after sl owned tasks before after post safe i hi row desc chunks

/-- Sum the compressed task units in their physical row order. Relocation of the
descriptor, scratch, and burst addresses does not affect the global cell charge. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (w description : ℕ) :
    let rows := supplementalRow l mem sl cells p geom extra
    (∑ i ∈ Finset.range (l.before mem l.cells), Supplement.units (rows i).placed (rows i).extra w description) =
      assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description) := by
  intro rows
  rw [←Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem
    (fun c => Supplement.units ((cells c).placed sl (p c)) (extra c) w description)

/-- Bound the supplemental prepass, typed initializer, and dispatch using the
stored sources of the compressed cells and the exact global owner-indexed sum. -/
theorem produced_nativeCharge_le (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout)
    (cells : ℕ → Owned) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (description : ℕ) (f : CellDispatch.Frame) (m mt : Memory w) (hw : 0<w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells p geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (p c).headerWidth+(Packet.Source.boxBody ((p c).factors j)).length ≤ description) :
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells p geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+308*(assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
        (fun c => Supplement.units ((cells c.val).placed sl (p c.val)) (extra c.val) w description)) := by
  rw [←produced_units l mem sl cells p geom extra w description]
  apply Supplement.Batch.nativeCharge_of_stored m _ description f mt hw stored
  intro i hi
  obtain ⟨hc,ho,_⟩ := TypedTaskBuilder.global_spec l.toLayout mem hi
  exact body _ hc ho

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorProducedCharge
section
/-! # Native charge for the produced tasks with compressed exterior inputs

The seven-word row producer uses global cell ordinals in the physical owner
table. Its cost can therefore be summed in the same cell order as the
group-schedule geometry and delivery bounds. Each compressed field contributes
its encoded prefix and its actual count and individual-use suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports VPVNP.BurstRAM

private theorem assigned_cell_count {n m : ℕ} (same : n=m) (owner cost : ℕ → ℕ) (team : ℕ) :
    assignedSum (fun c : Fin n => owner c.val) team (fun c => cost c.val) =
      assignedSum (fun c : Fin m => owner c.val) team (fun c => cost c.val) := by
  subst m
  rfl

/-- Bound the native initializer and call-directory charges of the actual
compacted rows using the two geometry sorts, the scheduled deliveries, the
encoded supplied prefixes, and the original per-use power slots. -/
theorem prepared_nativeCharge_le {Site E I A : Type} [Fintype A] {s dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val)
    (T : LiveWords.Template E I Site s (g.cells+1)) (site : Fin s → Fin (g.cells+1)) (arg : E → ℕ)
    (fields : Fin s → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (T.directory site arg fields))
    (p d : ℕ) (pf : (g.cells+1)+T.atoms.length+(g.cells+1) ≤ 2^p)
    (df : (g.cells+1)+(Schema.coords T.chunkLabels.length).length+(g.cells+1) ≤ 2^d)
    (rl : ReportLayout) (r : Fin g.cells → ReportCell rl) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c : Fin g.cells, (places c.val).reports.length=rl.gadgets)
    (digits : ∀ c : Fin g.cells, ∀ v ∈ (places c.val).reports, v.length=rl.countWidth)
    (tail : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.tail.length=(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1)
      (fun _ => description) recv incoming)
    (f : CellDispatch.Frame) (m mt : Memory w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (limit R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c : Fin g.cells, l.owner mem c.val=owner c) →
    assignedSum owner team.val (fun c => (cells c.val).field.prefix.length) ≤ limit →
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells places geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+
        308*(2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B)) := by
  intro owner owners supplied bindings input original
  let compact (c : Fin g.cells) := (cells c.val).placed sl (places c.val)
  have exterior (c : Fin g.cells) (hc : owner c=team.val) : (compact c).external.length =
      (cells c.val).field.prefix.length+(r c).tailWidth := by
    change (cells c.val).field.bytes.length = _
    rw [Field.bytes_eq,List.length_append,tail c hc]
  have shapes := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df
  have units := TypedBatch.prepared_by_width schedule image team X w description positive pass
    compact p d shapes rl r cursor bundleBase memory rc digits (fun c => (cells c.val).field.prefix.length)
    limit exterior hidden bundles R H B supplied input original
  let cost (c : ℕ) := Supplement.units ((cells c).placed sl (places c)) (extra c) w description
  have paid : assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team (fun c => cost c.val) ≤
      2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B) := by
    rw [assigned_cell_count cellCount (l.owner mem) cost,teamId,show (fun c : Fin g.cells => l.owner mem c.val)=owner
      from funext owners]
    apply le_trans _ units
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    apply Finset.sum_le_sum
    intro c hc
    change Supplement.units (compact c) (extra c.val) w description ≤ _
    rw [bindings c (Finset.mem_filter.mp hc).2]
  have native := produced_nativeCharge_le l mem sl cells places geom extra description f m mt hw stored body
  exact native.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 308 paid) _)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorSignedScales
section
/-! # The rounded team clock for the physical sparse argument path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP CellPacketGeometry

/-- Sum the actual prepared-call, sparse exterior and occurrence allowances.
Each coefficient is independent of the stretched batch length and the team. -/
theorem sparse_cell_charge {p d w X R H B global localCount units prefixSize prepared compression reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (encoded : prefixSize ≤ 6*(w+1)*(2*(1000000*X/256)+X+global))
    (mass : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+prefixSize+R*(H*B))
    (typed : prepared ≤ 64+11*global+100*localCount+308*units)
    (sparse : compression ≤ 40+200*(w+1)*(global+(2*(1000000*X/256)+X))+7*(2^p+R*(H*B)))
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prepared+compression+reports ≤ 5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  let G := (w+1)*(2^p+2^d)
  let L := (w+1)*X
  have pub : 2^p ≤ G := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one : 1 ≤ 2^p := Nat.one_le_two_pow
  have live : X ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have geo : (w+1)*global ≤ G := Nat.mul_le_mul_left _ (fit.trans (Nat.le_add_right ..))
  have div : 1000000*X/256 ≤ 4000*X := by omega
  have volume : (w+1)*(2*(1000000*X/256)+X) ≤ 8001*L :=
    (Nat.mul_le_mul_left (w+1) (show 2*(1000000*X/256)+X ≤ 8001*X by omega)).trans_eq (by dsimp only [L]; ring)
  rw [Nat.mul_assoc,Nat.mul_add] at encoded
  rw [Nat.mul_assoc 200,Nat.mul_add (w+1),Nat.mul_add 7] at sparse
  rw [Nat.mul_assoc 2,Nat.mul_assoc 18] at mass
  change units ≤ 2*G+18*L+2*X+prefixSize+R*(H*B) at mass
  change prepared+compression+reports ≤ 5000*G+700000000*L+500*(R*(H*B))
  omega

/-- Apply the real geometry and word-size allowances to the actual RLE schedule. -/
theorem sparse_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D) (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 5000*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 500*positions) :
    (cost : ℝ) ≤ 5000*A*publicWork a α r n R+(700000000*L+500)*localWork a D α ξ r n R := by
  simpa using cell_scale 5000 700000000 500 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
