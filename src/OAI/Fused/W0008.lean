-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0363x0
import OAI.Fused.B0282x1b
import OAI.Fused.B0324
import OAI.Fused.B0300x0
import OAI.Fused.B0279x8
import OAI.Fused.B0321x0
import OAI.Fused.B0252x0
import OAI.Fused.B0239
import OAI.Fused.B0298x0
import OAI.Computability.BorderVNP.CubeLabelDirectoryProgram
import OAI.Fused.B0266x0
import OAI.Fused.B0268x0
import OAI.Fused.B0296
import OAI.Fused.B0236x3
import OAI.Fused.B0299x2
import OAI.Fused.B0261x6
import OAI.Fused.B0250
import OAI.Fused.B0309x0
import OAI.Computability.BorderVNP.CubeHostScatterProgram
import OAI.Fused.B0345
import OAI.Fused.B0327x1
import OAI.Fused.B0293x0
import OAI.Fused.B0278x0
import OAI.Fused.B0301x2
import OAI.Fused.B0307x2
import OAI.Fused.B0353x2
import OAI.Fused.B0367x2
import OAI.Fused.B0323x1
import OAI.Fused.B0313
import OAI.Fused.B0360
import OAI.Fused.B0343
import OAI.Fused.B0236x0
import OAI.Fused.B0293x2

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAlign
section
/-! # Aligning the sparse records before the fixed-address residue query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize

/-- Frame word 34 initially names the length-only local subtotal bank. Move the record
start back by two words per actual operand. Subsequent allocation restores the fixed
subtotal pointer by adding exactly this runtime record length. -/
def alignTallies : Code := .block [readFrame 48 60 61 34,readFrame 49 60 61 35,
  .binary .add 49 49 49,.binary .sub 48 48 49,writeFrame 48 60 61 34]

/-- Native address alignment before materialization. All earlier input words apart from
the destination pointer remain available to the subsequent indirect reads. -/
theorem alignTallies_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base count : ℕ) (hb : (m ((pub 0).val+34)).val=base)
    (hc : (m ((pub 0).val+35)).val=count) (room : (pub 0).val+35<2^w) (fit : 2*count ≤ base) :
    ∃ es t mt, Runs pub mac alignTallies s m es t mt ∧ traceCost es ≤ alignTallies.slots ∧
      readings mt=Function.update (readings m) ((pub 0).val+34) (base-2*count) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) := by
  let z := NatState.ofWords s m
  have bl : base<2^w := hb ▸ (m ((pub 0).val+34)).isLt
  have safe : alignTallies.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,
      NatState.ofWords,z,readings,hb,hc]; omega
  obtain ⟨es,t,mt,r,cost,eq⟩ := alignTallies.runFixed pub mac s m safe
  have e := congrArg NatState.mem eq
  refine ⟨es,t,mt,r,cost,?_,ordinary_run (by decide) r⟩
  simpa (config := {decide := true}) [alignTallies,readFrame,writeFrame,Code.block,Code.fixedEval,
    Code.evalNat,addressOp,Function.update,NatState.ofWords,z,readings,hb,hc,two_mul] using e

/-- The length-only local-bank endpoint replaces just the initial records pointer
of the same ordinary source frame. -/
def Arena.alignedSeed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  ({a with fresh := a.fresh+2*a.count} : Arena).seed pub m p

/-- The single native pointer update supplies exactly the ordinary allocator's expected input. -/
theorem Arena.seed_after_align {w : ℕ} (a : Arena) (pub : Arg → Word w) (m mt : Memory w)
    (p : ℕ) (before : a.alignedSeed pub m p)
    (image : readings mt=Function.update (readings m) ((pub 0).val+34) a.fresh) : a.seed pub mt p := by
  obtain ⟨dim,_,count,raw,teams,team,width,ptr,hw⟩ := before
  have read (j : ℕ) : (mt ((pub 0).val+j)).val=(Function.update (readings m) ((pub 0).val+34) a.fresh)
      ((pub 0).val+j) := congrFun image _
  simp [Arena.seed,read,Function.update,readings,dim,count,raw,teams,team,width,ptr,hw]

end DiagonalTallyRAM

namespace DiagonalTallyAllocation

open DiagonalTallyRAM

/-- The true scatter-record interval ends at the fixed subtotal address on every history. -/
def AfterTasks.arenaFor (a : AfterTasks) (count raw dim teams team width : ℕ) : Arena :=
  ⟨a.localBase-2*count,raw,dim,count,teams,team,width⟩

/-- Every prior physically emitted descriptor precedes the dynamically aligned record array. -/
theorem AfterTasks.arena_lower (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width : ℕ) :
    a.fresh ≤ (a.arenaFor count raw dim teams team width).fresh := by
  change a.fresh ≤ a.fresh+2*a.bound.operands-2*count
  omega

/-- The local subtotal and entry-reader addresses depend only on the public length parameters.
In particular every legal history with the same dimensions uses the identical Fourier query bank. -/
theorem AfterTasks.fixed_outputs (a : AfterTasks) {count : ℕ} (bound : count ≤ a.bound.operands)
    (raw dim teams team width w : ℕ) :
    let ar := a.arenaFor count raw dim teams team width
    ar.frame.localBase=a.localBase ∧ ar.frame.claims=a.localBase+dim ∧
      ar.frame.totals=a.localBase+dim+teams*dim+dim ∧
      (ar.bitFrame w).dst=a.localBase+dim+teams*dim+dim+dim+1 := by
  have hb : 2*count ≤ a.localBase := by unfold localBase; omega
  simp [arenaFor,Arena.frame,Arena.bitFrame,Nat.sub_add_cancel hb]

/-- The length-only upper endpoint supplies the complete arithmetic arena bound. -/
theorem AfterTasks.arena_fits (a : AfterTasks) {count raw dim teams team width w frame : ℕ}
    (countBound : count ≤ a.bound.operands) (dir : frame+45 ≤ a.fresh)
    (rawBefore : raw+teams*dim*width ≤ a.fresh)
    (endFit : a.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamFit : team<teams) (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w) :
    (a.arenaFor count raw dim teams team width).Fits w frame := by
  have lo := a.arena_lower countBound raw dim teams team width
  have out := (a.fixed_outputs countBound raw dim teams team width w).2.2.2
  exact ⟨dir.trans lo,rawBefore.trans lo,by rw [out]; exact endFit,teamFit,teamsFit,widthFit,wpos⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAlignedEvaluation
section
/-! # Complete fixed-address evaluation on the actual sparse operand count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize
open private supplied_unchanged from OAI.Fused.B0282x1b

/-- Align the runtime record interval, initialize the fixed-address sums, and compute the
entire residue query at the length-only address installed in the entry-reader frame. -/
def alignedAllocateAndEvaluate : Code := .seq alignTallies allocateAndEvaluate

/-- Every operand still lies before a later fresh record boundary. -/
theorem supplied_mono {w : ℕ} (m : Memory w) {lo hi : ℕ} (hle : lo ≤ hi) (p : ℕ) (os : List Operand)
    (input : supplied m lo p os) : supplied m hi p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨word,before,res,fit,tail⟩ := input
    exact ⟨word.trans hle,⟨before.1.trans_le hle,before.2.1.trans_le hle,before.2.2.1.trans hle,
      fun j hj => (before.2.2.2 j hj).trans_le hle⟩,res,fit,ih _ tail⟩

/-- The same genuine sparse input and broadcast produce the exact common query bits,
with the additional alignment update touching only the dedicated frame pointer. -/
theorem alignedAllocateAndEvaluate_natural_runs {w : ℕ} (a : Arena) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (os : List Operand)
    (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (seed : a.alignedSeed pub m p) (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101<2^w)
    (ops : supplied m a.fresh p os)
    (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q≠(pub 0).val+34)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (bits : DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows))
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t m', Runs pub mac alignedAllocateAndEvaluate s m es t m' ∧
      traceCost es ≤ alignTallies.slots+allocateTallies.slots+a.work w os ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j))=
        word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨a₀,u,mu,r₀,c₀,img,trace₀⟩ := alignTallies_runs pub mac s m _ _ seed.2.1 seed.2.2.1
    (by omega) (Nat.le_add_left _ _)
  change readings mu=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at img
  rw [Nat.add_sub_cancel] at img
  have keep (j : ℕ) (hn : j≠(pub 0).val+34) : mu j=m j := by
    apply Fin.ext
    change readings mu j=readings m j
    rw [img,Function.update_of_ne hn]
  have raw' : DiagonalTallyBits.WordsAt mu a.raw (broadcast a.width rows) :=
    DiagonalTallyBits.words_congr m mu a.raw a.width _ bits (by
      intro b hb
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb
      exact length_wordBits _) (by
      intro j hj hi
      simp only [broadcast,List.length_ofFn] at hi
      exact keep _ (rawSep _ hj hi).2)
  have ops' := supplied_unchanged m mu p a.fresh os ops (fun j hj => keep j (opSep j hj).2)
  obtain ⟨b,t,mt,r₁,c₁,tr₁,data⟩ := allocateAndEvaluate_natural_runs a pub mac u mu os p rows
    (a.seed_after_align pub m mu p seed img) fit hdir ops' (fun j hj => (opSep j hj).1)
    (fun j hj hi => (rawSep j hj hi).1) count coords raw' localCounts rowFit sumFit
  refine ⟨_,t,mt,r₀.seq r₁,?_,?_,data⟩
  · rw [show traceCost (a₀++b)=traceCost a₀+traceCost b from VPVNP.RAMBuckets.cost_append ..,Nat.add_assoc]
    exact Nat.add_le_add c₀ c₁
  · intro e he
    exact (List.mem_append.mp he).elim (trace₀ e) (tr₁ e)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocationRate
section
/-! # Polynomial address room for length-only residue query pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- One-past-last query bit produced for any legal count in the indicated dimensions. -/
def AfterTasks.endAddress (a : AfterTasks) (dim teams w : ℕ) :=
  a.localBase+dim+teams*dim+dim+dim+1+dim*w

/-- A fixed polynomial controls the entire post-task region including the right-aligned
sparse record bank, common subtotal arrays and all serialized Fourier query words. -/
theorem AfterTasks.endAddress_le (a : AfterTasks) {K dim teams w : ℕ}
    (hb : a.bound.Le K) (hd : dim ≤ 2*K) (ht : teams ≤ K) (hw : w ≤ K) :
    a.endAddress dim teams w ≤ a.start+64*(K+1)^3 := by
  have b := a.polynomial_room hb
  have td := Nat.mul_le_mul ht hd
  have dw := Nat.mul_le_mul hd hw
  have cg := Nat.mul_le_mul hb.cells hb.gadgets
  unfold endAddress localBase Bounds.operands
  nlinarith [hb.uses,hb.vertices]

/-- The allocation formulas separate the live geometry sources and the complete
per-cell counter, row and header banks from the later typed task windows. -/
theorem BeforeTasks.ordered (a : BeforeTasks) :
    a.tailWidths+a.bound.cells ≤ a.supplement ∧
    a.supplement+a.bound.cells*a.bound.supplementStride ≤ a.counters ∧
    a.counters+2*a.bound.cells ≤ a.merged ∧ a.merged+a.bound.cells ≤ a.four ∧
    a.four+4*a.bound.cells ≤ a.six ∧ a.six+6*a.bound.cells ≤ a.ranges ∧
    a.ranges+2*a.bound.cells ≤ a.bundleTable ∧ a.bundleTable+6*a.bound.bundles ≤ a.limit := by
  exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedAssembly
section
/-!
# Signed evaluation using the public rows, routed bits and owned cell tasks

The public part computes its labels from the actual delivered rows, installs
and decodes the true broadcast declaration, checks its least coordinate and
its load budget, and constructs all destination banks and routed lists.
The local part checks the real packet and singleton padding, writes the
original cable ends to the host cells, prepares their compact private tasks,
and reads only the accepted report and packet bits into the residue tally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- Reconstruct the publicly encoded epoch and determine each private
description's concrete slot in its final receiving cell. -/
def epochPlacement : Code := .seq GeometryAdvice.reconstruct PrivatePlacement.program

/-- Complete public group scheduling, followed by the physical literal and
shared-range output tables consumed by `route`. The selector code width
and dimension are fixed parameters of the cube identity. -/
def scheduleGroups (n selectorBits : ℕ) : Code := .block [
  LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n selectorBits, HeaderDecode.program, CubeLengths.minimum,
  GroupWeights.checkedSchedule, CellBanks.install, PairDirectory.directory,
  Transmission.DataWriter.program, SharedRows.program]

/-- The native preparation before the last seven-word typed initializer. Every
true exterior, report, bucket and supplemental task operand is established here. -/
noncomputable def signedInputPrefix {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : List Code := [
  CubeConstants.install id, ownedGroups, Padding.verify, HostScatter.program, Packing.BundleDirectory.program,
  CellControlRows.program, DiagonalTallyCellReports.prepareCellReports, FragmentRows.program,
  FragmentBucket.program, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry,
  SparseExterior.prepare]

/-- Install the physical sparse inputs and publish the compact typed bursts for the
private calls. -/
noncomputable def signedInputs {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code := .block (signedInputPrefix id ownedGroups ++ [TypedBatch.entry])

/-- The typed initializer starts from exactly the state produced by the fragment,
supplement and sparse exterior writers. The split preserves every actual event. -/
theorem signedInputs_split {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) (ownedGroups : Code)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank mem es z mz} :
    Runs pub mac (signedInputs id ownedGroups) bank mem es z mz ↔
      Runs pub mac (.seq (.block (signedInputPrefix id ownedGroups)) TypedBatch.entry) bank mem es z mz :=
  Runs.block_append_iff (a := signedInputPrefix id ownedGroups) (b := [TypedBatch.entry])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

/-- After the private calls, derive the actual cube position IDs, append
those increments, align the counters at a length-only address, allocate
the counter arrays, materialize all occurrences
and initialize the fresh counters. `evaluate` next runs the fixed tally
aggregation and invokes the matrix entry reader on team zero. -/
def signedOccurrences : Code := .block [
  DiagonalTallyPacketEmit.producePacketIDs, DiagonalTallyCubeSuffix.appendCubeOperands,
  DiagonalTallyRAM.alignTallies, DiagonalTallyRAM.allocateTallies, DiagonalTallyRAM.prepareTallies]

/-- Assemble the signed evaluator from its fixed cube format and the code
scanning assigned packet and singleton blocks on each owned group. -/
noncomputable def signedAssembly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    (ownedGroups : Code) : Code :=
  assemble ExtendedFrame.install epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id ownedGroups) signedOccurrences

private theorem header_returns (n bits : ℕ) : (CubeHeaderInstall.install n bits).withoutAccept = true := by
  have rep (op : VPVNP.BurstRAM.PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).withoutAccept = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.withoutAccept, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.withoutAccept,
    rep,show CubeHeaderInstall.setup.withoutAccept = true by decide,
    show HeaderInstall.width.withoutAccept = true by decide,
    show CubeHeaderInstall.nextWidth.withoutAccept = true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).withoutAccept = true by decide,Bool.and_self]

/-- The entire schedule returns to its caller on each admitted group table. -/
theorem scheduleGroups_returns (n bits : ℕ) : (scheduleGroups n bits).withoutAccept=true := by
  simp only [scheduleGroups,Code.block,Code.withoutAccept,header_returns,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,
    show NativeIntervals.prepare.withoutAccept=true by decide,show CubePowers.install.withoutAccept=true by decide,
    show HeaderDecode.program.withoutAccept=true by decide,show CubeLengths.minimum.withoutAccept=true by decide,
    show GroupWeights.checkedSchedule.withoutAccept=true by decide,show CellBanks.install.withoutAccept=true by decide,
    show PairDirectory.directory.withoutAccept=true by decide,show Transmission.DataWriter.program.withoutAccept=true by decide,
    show SharedRows.program.withoutAccept=true by decide,Bool.and_self]

/-- The compact cell inputs and their reported counts are prepared before private dispatch. -/
theorem signedInputs_returns {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) {ownedGroups : Code}
  (hg : ownedGroups.withoutAccept = true) : (signedInputs id ownedGroups).withoutAccept=true := by
  simp only [signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned id).2,hg,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,
    show DiagonalTallyCellReports.prepareCellReports.withoutAccept=true by decide,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show CellControlRows.program.withoutAccept=true by decide,show TypedTaskBuilder.program.withoutAccept=true by decide,
    show CellPacket.Supplement.Batch.entry.withoutAccept=true by decide,show TypedBatch.entry.withoutAccept=true by decide,
    show FragmentRows.program.withoutAccept=true by decide,show FragmentBucket.program.withoutAccept=true by decide,
    show SparseExterior.prepare.withoutAccept=true by decide,
    Bool.and_self]

/-- The native table accepts at its final instruction exactly when all the
linked scans return normally on the actual memory and choice tape. -/
theorem signedAssembly_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {ownedGroups : Code}
    (hg : ownedGroups.withoutAccept=true) {bank : Bank w} {m bits es} :
    let c := signedAssembly id ownedGroups
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  exact execute_iff (by decide) (by decide) (scheduleGroups_returns ..) (signedInputs_returns id hg) (by decide)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedProgram
section
/-! # The fixed signed team program of Sections 8 and 11 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA
open private scan Indexing Indexing.lookup Indexing.advance ownerCode from OAI.Fused.B0254

private theorem mode_program_returns (xs : List Mode) : (program xs).withoutAccept = true := by
  have hc (a : Mode) : a.code.withoutAccept=true := by cases a <;> rfl
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [program,Code.withoutAccept,hc,ih,Bool.and_self]

private theorem scan_returns (key : Reg) (advance : Code) (ha : advance.withoutAccept=true)
    {k : ℕ} (branches : Fin k → Code) (hb : ∀ j,(branches j).withoutAccept=true) :
    (scan key advance branches).withoutAccept=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [scan,Code.withoutAccept,hb,ha,ih (branches ∘ Fin.succ) (fun j ↦ hb j.succ),Bool.and_self]

private theorem lookup_returns (idx : Indexing) {k : ℕ} (branches : Fin k → Code)
    (hb : ∀ j,(branches j).withoutAccept=true) : (Indexing.lookup idx branches).withoutAccept=true := by
  have ha : (Indexing.advance idx).withoutAccept=true := by cases idx <;> rfl
  simp only [Indexing.lookup,Code.withoutAccept,scan_returns _ _ ha _ hb,Bool.and_self]

/-- Every compiled packet layout and the full selector dispatch return to the
enclosing group scan, including the final selector comparison. -/
theorem ownedPacket_returns (n b h K s : ℕ) : (ownedPacket n b h K s).withoutAccept=true := by
  have dp : (scatterPacket n b h K s).withoutAccept=true := by
    unfold scatterPacket dispatch
    apply lookup_returns
    intro k
    apply lookup_returns
    intro i
    simp only [ownerCode,Code.withoutAccept,mode_program_returns,Bool.and_self]
  simp only [ownedPacket,ownedPrefix,copySelectors,Code.withoutAccept,dp,mode_program_returns,
    show startPacket.withoutAccept=true by decide,show decodeOwner.withoutAccept=true by decide,Bool.and_self]

end Cube.Scatter

namespace Cube.TeamRows

open RoutingISA BorderVNP.Cube.Scatter
open private singleTail from OAI.Fused.B0222

/-- The complete two-sided traversal contains only returning or rejecting
instructions, regardless of the dimension and the fixed finite cube tables. -/
theorem ownedGroups_returns (n b h K s : ℕ) : (ownedGroups n b h K s).withoutAccept=true := by
  have pf (k : ℕ) : (Owned.packetFilter k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && ((Owned.packetFilter k).withoutAccept && true))=true; rw [ih]; rfl
  have sf (k : ℕ) : (singleTail k).withoutAccept=true := by
    induction k with
    | zero => rfl
    | succ k ih => change (true && (true && (singleTail k).withoutAccept))=true; rw [ih]; rfl
  have pc : (Owned.packetCandidate n).withoutAccept=true := by
    change (true && (Owned.packetFilter n).withoutAccept) = true
    rw [pf]; rfl
  have sc : (Owned.singleCandidate n).withoutAccept=true := by
    change (true && (true && (singleTail n).withoutAccept)) = true
    rw [sf]; rfl
  have lit (x : ℕ) : (Constants.literal (Constants.digits x)).withoutAccept=true :=
    (Constants.literal_unsigned _).2
  have pa : (OwnedRowSetup.parameters n b h K s).withoutAccept=true := by
    simp only [OwnedRowSetup.parameters,Code.block,Code.withoutAccept,lit,Bool.and_self]
  have ph (x : ℕ) : (LocalRow.pushLiteral x).withoutAccept=true := by
    simp only [LocalRow.pushLiteral,Code.withoutAccept,lit,show (LocalRow.push 58).withoutAccept=true by decide,Bool.and_self]
  simp only [ownedGroups,startVertices,finishVertices,scan,body,select,strictRole,diagonalRole,
    OwnedStages.strictSide,OwnedStages.diagonalSide,OwnedStages.strictScatter,OwnedStages.packetStage,
    OwnedStages.doubleStage,OwnedStages.singleStage,OwnedRowSetup.packet,OwnedVertex.vertexRow,
    Owned.rowLoop,LocalRow.strictChecked,LocalRow.diagonalChecked,LocalRow.setup,LocalRow.prime,LocalRow.metadata,
    DeclaredRow.strict,SingleTally.oriented,SingleTally.row,Code.block,Code.withoutAccept,pc,sc,pa,
    ownedPacket_returns,ph,Bool.and_self,Bool.and_true,Bool.true_and]
  rfl

end Cube.TeamRows

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- One fixed native signed team program for the given finite cube identity.
All tables depending on the input length are initialized from the ordinary
literal and broadcast streams or computed by its linked word instructions. -/
noncomputable def signedProgram {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  signedAssembly id (TeamRows.ownedGroups n b h K s)

/-- Acceptance by the actual fetched word program is equivalent to a
normal return of the complete signed evaluator on the exact choice tape. -/
theorem signedProgram_execute_iff {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((signedProgram id).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (signedProgram id) bank m es t mt) ∧ es.map TeamRAM.Event.choices=bits :=
  signedAssembly_execute_iff id (TeamRows.ownedGroups_returns ..)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSignedTags
section
/-! # The actual evaluation body and its ordinary memory probes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube BorderVNP.Cube.Tally VPVNP.BurstRAM

/-- The genuine residue-evaluation branch inside the fixed signed processor program. -/
noncomputable def signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) : Code :=
  evaluate epochPlacement (scheduleGroups n (selectorWidth n K h))
    (signedInputs id (TeamRows.ownedGroups n b h K s)) signedOccurrences

/-- The three startup fragments, broadcast and tag selection contain exactly the signed body. -/
theorem withStartup_signedBody {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    withStartup (signedBody id) = signedProgram id := rfl

/-- Acceptance occurs at the end of the whole fixed evaluation body. -/
theorem signedBody_withoutAccept {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (signedBody id).withoutAccept = true := by
  have input := signedInputs_returns id (TeamRows.ownedGroups_returns n b h K s)
  simp only [signedBody,evaluate,Code.block,Code.withoutAccept,scheduleGroups_returns,input,
    show preparePins.withoutAccept = true by decide,show epochPlacement.withoutAccept = true by decide,
    show Packing.Directory.ISA.program.withoutAccept = true by decide,show route.withoutAccept = true by decide,
    show callOwnedCells.withoutAccept = true by decide,show signedOccurrences.withoutAccept = true by decide,
    show DiagonalTallyRAM.complete.withoutAccept = true by decide,show leadEntry.withoutAccept = true by decide,
    Bool.and_self]

/-- Every reported cube ID, materialization, counter initialization and occurrence scan is deterministic. -/
theorem signedOccurrences_deterministic : signedOccurrences.deterministic = true := by decide

private theorem header_native (n bits : ℕ) : (CubeHeaderInstall.install n bits).nativeOnly = true := by
  have rep (op : PrivateRAM.BinaryOp) (x y : Reg) (k : ℕ) :
      (CubeHeaderInstall.repeatOp op x y k).nativeOnly = true := by
    induction k <;> simp [CubeHeaderInstall.repeatOp,Code.nativeOnly, *]
  simp only [CubeHeaderInstall.install,CubeHeaderInstall.volumeCode,Code.nativeOnly,rep,
    show CubeHeaderInstall.setup.nativeOnly=true by decide,show HeaderInstall.width.nativeOnly=true by decide,
    show CubeHeaderInstall.nextWidth.nativeOnly=true by decide,
    show (Packing.Directory.ISA.pushWords CubeHeaderInstall.columns).nativeOnly=true by decide,Bool.and_self]

private theorem groups_native (n bits : ℕ) : (scheduleGroups n bits).nativeOnly = true := by
  simp only [scheduleGroups,Code.block,Code.nativeOnly,header_native,
    show LabelIndex.directoryProgram.nativeOnly = true by decide,show NativeIntervals.prepare.nativeOnly=true by decide,
    show CubePowers.install.nativeOnly=true by decide,show HeaderDecode.program.nativeOnly=true by decide,
    show CubeLengths.minimum.nativeOnly=true by decide,show GroupWeights.checkedSchedule.nativeOnly=true by decide,
    show CellBanks.install.nativeOnly=true by decide,show PairDirectory.directory.nativeOnly=true by decide,
    show Transmission.DataWriter.program.nativeOnly=true by decide,show SharedRows.program.nativeOnly=true by decide,
    Bool.and_self]

private theorem owned_native (n b h K s : ℕ) : (TeamRows.ownedGroups n b h K s).nativeOnly = true := by
  have strict := (LocalRow.strictChecked n b h K s).nativeOnly_of_unsigned (LocalRow.strictChecked_unsigned ..)
  have diag := (LocalRow.diagonalChecked n b h K s).nativeOnly_of_unsigned (LocalRow.diagonalChecked_unsigned ..)
  simp only [TeamRows.ownedGroups,TeamRows.scan,TeamRows.body,TeamRows.select,TeamRows.strictRole,TeamRows.diagonalRole,
    Code.block,Code.nativeOnly,OwnedStages.strictSide_nativeOnly,OwnedStages.diagonalSide,OwnedStages.singleStage_nativeOnly,
    strict,diag,Bool.and_self,Bool.true_and]
  rfl

/-- All preparations, even the binary selector and routing guesses, use no private bursts.
The only such bursts in the signed evaluator occur in the subsequent cell dispatcher. -/
theorem signedPrepare_nativeOnly {n b h K s : ℕ} (id : TableEntry n b h K s → ℕ) :
    (prepareExpansion epochPlacement (scheduleGroups n (selectorWidth n K h))
      (signedInputs id (TeamRows.ownedGroups n b h K s))).nativeOnly = true := by
  have constants := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
  simp only [prepareExpansion,signedInputs,signedInputPrefix,List.cons_append,List.nil_append,Code.block,Code.nativeOnly,groups_native,constants,owned_native,
    show epochPlacement.nativeOnly = true by decide,show Packing.Directory.ISA.program.nativeOnly=true by decide,
    show route.nativeOnly=true by decide,show Padding.verify.nativeOnly=true by decide,
    show HostScatter.program.nativeOnly=true by decide,show Packing.BundleDirectory.program.nativeOnly=true by decide,
    show CellControlRows.program.nativeOnly=true by decide,show DiagonalTallyCellReports.prepareCellReports.nativeOnly=true by decide,
    show FragmentRows.program.nativeOnly=true by decide,show FragmentBucket.program.nativeOnly=true by decide,
    show TypedTaskBuilder.program.nativeOnly=true by decide,show CellPacket.Supplement.Batch.entry.nativeOnly=true by decide,
    show SparseExterior.prepare.nativeOnly=true by decide,
    show TypedBatch.entry.nativeOnly=true by decide,Bool.and_self]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSignedWindow
section
/-! # The residual clock of the actual signed evaluator

Preparation, the physical cell directory, tally completion and the matrix reader
are charged on their own returned traces. Their finite enumerations therefore retain
the real private spellings after the startup and common-tag ticks have been spent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open BorderVNP.Cube BorderVNP.Cube.Tally
open scoped BigOperators Classical
variable {w dim box lanes selectors symbols : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
local notation "mac" => install gen n routines
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)
local notation "prepare" => prepareExpansion epochPlacement groups args
local notation "expand" => expansionBody epochPlacement groups args signedOccurrences
local notation "finish" => finishExpansion signedOccurrences
variable {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)
/-- Returning public and private-input preparation for one actual guessed column. -/
abbrev SignedPreps (b : Fin k → Bool) := Returns prepare pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "preps" => SignedPreps id pub routines gen n s m pins
/-- Returning preparation, owned private cells and checked tally for one guessed column. -/
abbrev SignedExpansions (b : Fin k → Bool) := Returns expand pub mac (pins b).val.2.1 (pins b).val.2.2
local notation "expansions" => SignedExpansions id pub routines gen n s m pins

/-- Actual tick charges needed by the public preparation, the native cell calls, the occurrence
scan and the final reader. The cell charge is determined by its physical directory. -/
structure SignedStageWindow (used limit : ℕ) where
  /-- The physical allowance for all post-cell occurrence and tally scans. -/
  tallyTicks : ℕ
  /-- The physical allowance for the final team's reader, including its guard. -/
  readerTicks : ℕ
  /-- Startup and all ordinary and private phases fit the available logical clock. -/
  fitted : ∀ b (p : preps b), used+traceCost (pins b).val.1+traceCost p.val.1+
    privateDirectoryTicks pub p.val.2.2+tallyTicks+readerTicks ≤ limit
  /-- Charge of a returning actual tally stage on a true post-call image. -/
  tally : ∀ b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
    (t : Returns finish pub mac c.val.2.1 c.val.2.2), traceCost t.val.1 ≤ tallyTicks
  /-- Charge of a returning actual lead/nonlead reader after the true expansion. -/
  reader : ∀ b (x : expansions b) (y : Returns leadEntry pub mac x.val.2.1 x.val.2.2),
    traceCost y.val.1 ≤ readerTicks

variable {used limit : ℕ} (A : SignedStageWindow id pub routines gen n s m pins used limit)

include A in
/-- The finite enumeration of true preparing prefixes includes those whose later checks reject. -/
theorem SignedStageWindow.preparationFinite (b : Fin k → Bool) : Finite (preps b) := by
  apply finiteReturns_of_within _ _ _ _ _ limit 0 1
  intro z
  have cost := A.fitted b z
  exact (z.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono (by omega) le_rfl le_rfl

/-- At the actual residual clock the signed evaluation program factors into the independently
guessed column, genuine packed owned cells and the checked residue reader. The bounded sum
itself supplies the finite indexing, without a global termination hypothesis on the program. -/
theorem signedBody_bounded_product (hn : 1 ≤ n) (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (hf : (pub 0).val+15 < 2^w) (room : ∀ b (p : preps b), let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ b (p : preps b), GeneratedCells gen n pub p.val.2.2) :
    let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
    boundedValue (signedBody id) pub mac s m (limit-used) burst (n^25) =
      ∑ b : Fin k → Bool, ∑ p : preps b, pathWeight p.val.1 *
        ((C b p).product * tallyValue pub mac (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2
          signedOccurrences signedOccurrences_deterministic) := by
  let (b : Fin k → Bool) := @Fintype.ofFinite (preps b) (A.preparationFinite id pub routines gen n s m pins b)
  have calls b (p : preps b) : Finite (Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :=
    Finite.of_equiv _ (cellHistoriesEquiv pub mac _ _ (mem_choices gen n routines) hf (room b p)).symm
  have tail b (p : preps b) (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2) :
      Finite (Returns finish pub mac c.val.2.1 c.val.2.2) :=
    finiteReturns_of_within _ _ _ _ _ A.tallyTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) le_rfl le_rfl
  let (b : Fin k → Bool) := @Fintype.ofFinite (expansions b)
    (Finite.of_equiv _ (expansionReturnEquiv pub mac _ _ epochPlacement groups args signedOccurrences))
  let (b : Fin k → Bool) (x : expansions b) := @Fintype.ofFinite (Returns leadEntry pub mac x.val.2.1 x.val.2.2)
    (finiteReturns_of_within _ _ _ _ _ A.readerTicks 0 1 fun z =>
      (z.property.nativeOnly_limits (by decide)).mono (A.reader b x z) le_rfl le_rfl)
  let e := evaluateReturnEquiv pub mac epochPlacement groups args signedOccurrences s m pins
  let : Fintype (Returns (evaluate epochPlacement groups args signedOccurrences) pub mac s m) := Fintype.ofEquiv _ e
  have clock : 1 ≤ n^25 := Nat.one_le_pow _ _ hn
  have budget (z : Returns (signedBody id) pub mac s m) : Within (limit-used) burst (n^25) z.val.1 := by
    obtain ⟨⟨b,x,y⟩,rfl⟩ := e.surjective z
    change Within _ _ _ ((pins b).val.1 ++ (x.val.1 ++ y.val.1))
    have yr := (y.property.nativeOnly_limits (by decide)).mono (A.reader b x y) (Nat.zero_le burst) clock
    obtain ⟨⟨p,c,z⟩,rfl⟩ := (expansionReturnEquiv pub mac (pins b).val.2.1 (pins b).val.2.2
      epochPlacement groups args signedOccurrences).surjective x
    have pr := (p.property.nativeOnly_limits (signedPrepare_nativeOnly id)).mono le_rfl (Nat.zero_le burst) clock
    have cr := ((C b p).within routines hf (room b p) c).mono le_rfl cap le_rfl
    have zr := (z.property.nativeOnly_limits (by decide)).mono (A.tally b p c z) (Nat.zero_le burst) clock
    have pin := ((pins b).property.nativeOnly_limits (by decide)).mono le_rfl (Nat.zero_le burst) clock
    have fit := A.fitted b p
    exact (pin.append ((pr.append (cr.append zr)).append yr)).mono (by omega) le_rfl le_rfl
  exact (boundedValue_eq_sum (evaluate epochPlacement groups args signedOccurrences) pub mac s m (limit-used) burst (n^25) budget).trans (evaluate_packed_product pub routines s m gen n
    epochPlacement groups args signedOccurrences pins signedOccurrences_deterministic hf room C)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPositiveProgram
section
/-! # Joint weighted preparations of the real positive signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

open scoped BigOperators Classical

variable {dim box lanes selectors symbols w : ℕ} (id : TableEntry dim box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n : ℕ)

/-- Concrete returning state after the packet boot on a team of the
positive branch, with the private-call and total budgets on that state. -/
structure PositiveTeam (w : ℕ) where
  /-- Public word registers fixed in the genuine processor header. -/
  pub : Arg → Word w
  /-- The fixed private routine table; slot zero executes the cell generator. -/
  routines : TeamOpcode.Macros w 8
  /-- Post-boot register file and the physically initialized shared memory. -/
  bank : Bank w
  /-- Shared memory at entry to the positive branch. -/
  memory : Memory w
  /-- Number of independent substituted bits on this team (zero off the lead team). -/
  guessWidth : ℕ
  /-- All and only genuine returns from the signed machine's pin preparation. -/
  pins : (Fin guessWidth → Bool) ≃ Pins.Return pub (install gen n routines) bank memory
  /-- Ticks already charged by the actual startup. -/
  used : ℕ
  /-- Initial native cutoff from the physical packet. -/
  limit : ℕ
  /-- Native burst allowance. -/
  burst : ℕ
  /-- Room for each actual bounded cell burst. -/
  burstFit : TeamScales.width n (1/2) ≤ burst
  /-- Addressability of the native cell-dispatch prefix. -/
  frameFit : (pub 0).val+15 < 2^w
  /-- Directory extent for every returning preparation. -/
  room : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    let f := Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- Physically addressed sparse cell inputs and their genuine generator receipts. -/
  cells : ∀ b (p : SignedPreps id pub routines gen n bank memory pins b),
    GeneratedCells gen n pub p.val.2.2
  /-- Bounds for the actual preparation, private calls, deterministic tally and residue reader. -/
  window : SignedStageWindow id pub routines gen n bank memory pins used limit

namespace PositiveTeam

variable {id gen n} (S : PositiveTeam id gen n w)

/-- The substituted local pin guess and actual physical preparation return. -/
abbrev Prefix := Σ b : Fin S.guessWidth → Bool,
  SignedPreps id S.pub S.routines gen n S.bank S.memory S.pins b

/-- Finiteness follows from the charged public-stage runs, also on rejected
continuations, so the sum retains the whole true prefix domain. -/
noncomputable instance prefixFinite : Fintype S.Prefix := by
  letI (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  unfold Prefix
  infer_instance

/-- Memory produced by this actual prefix, including its materialized cell directory. -/
abbrev postMemory (p : S.Prefix) := p.2.val.2.2

/-- Genuine sparse private input contract for that preparation's own frame. -/
noncomputable abbrev generated (p : S.Prefix) := S.cells p.1 p.2

/-- Signed contribution of the exact native events preceding the private call. -/
def prefixWeight (p : S.Prefix) := pathWeight p.2.val.1

private theorem native_positive (c : Code) (native : c.nativeOnly = true) : c.positive = true := by
  induction c <;> simp_all [Code.nativeOnly,Code.positive,Bool.and_eq_true]

/-- The true preparation uses only ordinary bit choices and unsigned RAM
operations, so its entire chronological prefix contributes one. -/
theorem prefixWeight_one (p : S.Prefix) : S.prefixWeight p = 1 := by
  apply List.prod_eq_one
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  change TeamRAM.Sign.value a.sign = 1
  rw [(p.2.property.positive (native_positive _ (signedPrepare_nativeOnly id))) a ha]
  rfl

/-- Actual deterministic subtotal check followed by the lead-team matrix
entry count, or the other team's unit check. -/
noncomputable def readerWeight (p : S.Prefix) :=
  let mac := install gen n S.routines
  tallyValue S.pub mac (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2
    signedOccurrences signedOccurrences_deterministic

/-- The bounded positive body factors through its actual local prefix,
independent owned cell calls and deterministic subtotal continuation. -/
theorem local_sum (hn : 1 ≤ n) :
    boundedValue (signedBody id) S.pub (install gen n S.routines) S.bank S.memory
      (S.limit-S.used) S.burst (n^25) =
      ∑ p : S.Prefix, S.prefixWeight p * ((S.generated p).product * S.readerWeight p) := by
  let (b : Fin S.guessWidth → Bool) := @Fintype.ofFinite _ (S.window.preparationFinite id S.pub S.routines
    gen n S.bank S.memory S.pins b)
  have source := signedBody_bounded_product id S.pub S.routines gen n S.bank S.memory S.pins S.window hn S.burst
    S.burstFit S.frameFit S.room S.cells
  refine source.trans ?_
  exact (Fintype.sum_sigma (fun p : S.Prefix => S.prefixWeight p * ((S.generated p).product * S.readerWeight p))).symm

end PositiveTeam

/-- Complete product on all agreeing positive-branch teams. The remaining
indices are true joint native prefixes and one independently guessed private
bit vector per actually owned cell. -/
theorem joint_positive_program {teams : ℕ} (hn : 1 ≤ n) (S : Fin teams → PositiveTeam id gen n w)
    (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
      JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : (u : Fin teams) → (S u).Prefix, ∑ z : (joint a).Private,
        (∏ u, (S u).prefixWeight (a u)) * (joint a).privateWeight z * (∏ u, (S u).readerWeight (a u)) := by
  refine (Finset.prod_congr rfl fun u _ => (S u).local_sum hn).trans ?_
  exact joint_private_sum (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated)
    (fun u => (S u).prefixWeight) (fun u => (S u).readerWeight) joint

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointAcceptedTerms
section
/-! # Accepting preparation and tally fibers of the genuine positive body -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped BigOperators Classical

variable {dim box lanes selectors symbols w teams n : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} (S : Fin teams → PositiveTeam id gen n w)

/-- Whether the actual deterministic tally checks return on the prepared cell bank.
This condition precedes any lead-team field computation. -/
def PositiveTeam.tallyReturns (T : PositiveTeam id gen n w) (p : T.Prefix) : Prop :=
  Nonempty (Returns (finishExpansion signedOccurrences) T.pub (install gen n T.routines)
    (cellBank T.pub (install gen n T.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2)

/-- A rejected native tally has no continuation weight. -/
theorem PositiveTeam.readerWeight_reject (T : PositiveTeam id gen n w) (p : T.Prefix)
    (bad : ¬ T.tallyReturns p) : T.readerWeight p = 0 := by
  let mac := install gen n T.routines
  let bank := cellBank T.pub mac p.2.val.2.1 p.2.val.2.2
  let : IsEmpty (Returns (finishExpansion signedOccurrences) T.pub mac bank p.2.val.2.2) :=
    not_nonempty_iff.mp bad
  unfold PositiveTeam.readerWeight tallyValue
  exact Finset.sum_eq_zero fun x _ => isEmptyElim x

variable (joint : ∀ a : (u : Fin teams) → (S u).Prefix,
    JoinedCells (fun u => (S u).pub) (fun u => (S u).postMemory) (fun u => (S u).generated) a)

/-- A joint preparation and all physical private cell bits. Each prefix
already contains its actual local pin guess. -/
abbrev PositiveAssignment := (a : (u : Fin teams) → (S u).Prefix) × (joint a).Private

/-- The physical cell validations and each team's own completed native
subtotal checks are exactly the predicates defining this finite fiber. -/
def positivePass (a : PositiveAssignment S joint) : Prop :=
  (joint a.1).privateWeight a.2 ≠ 0 ∧ ∀ u, (S u).tallyReturns (a.1 u)

/-- The remaining local cell sign times the actual native residue continuation
on all teams. No reduction of the field value is needed to define acceptance. -/
noncomputable def positiveWeight (a : PositiveAssignment S joint) : ℤ :=
  (joint a.1).privateWeight a.2 * ∏ u, (S u).readerWeight (a.1 u)

/-- The product of the bounded, agreeing evaluation bodies is the sum on
true passing native preparations and private cells. Real zero-valued residue
entries remain in the fiber. -/
theorem joint_accepted_sum (hn : 1 ≤ n) :
    (∏ u, boundedValue (signedBody id) (S u).pub (install gen n (S u).routines)
      (S u).bank (S u).memory ((S u).limit-(S u).used) (S u).burst (n^25)) =
      ∑ a : {a : PositiveAssignment S joint // positivePass S joint a}, positiveWeight S joint a.val := by
  refine (joint_positive_program id gen n hn S joint).trans ?_
  simp only [PositiveTeam.prefixWeight_one,Finset.prod_const_one,one_mul]
  refine (Fintype.sum_sigma (fun a : PositiveAssignment S joint => positiveWeight S joint a)).symm.trans ?_
  have no (a : {a : PositiveAssignment S joint // ¬ positivePass S joint a}) :
      positiveWeight S joint a.val = 0 := by
    by_cases z : (joint a.val.1).privateWeight a.val.2 = 0
    · exact mul_eq_zero_of_left z _
    · have failure : ¬ ∀ u, (S u).tallyReturns (a.val.1 u) := fun h => a.property ⟨z,h⟩
      obtain ⟨u,hu⟩ := not_forall.mp failure
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ u) ((S u).readerWeight_reject _ hu))
  have h := Fintype.sum_subtype_add_sum_subtype (positivePass S joint) (positiveWeight S joint)
  simpa only [no,Finset.sum_const_zero,add_zero] using h.symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeRootProduct
section
/-! # The positive common-tag branch on the actual physical signed processor input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube BorderVNP.Cube.Tally CellMacro.Generator
open scoped BigOperators Classical

variable {dim box lanes selectors symbols R r w a d : ℕ}
variable (physical : Program) (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)

/-- On a common positive exterior tag, the fully initialized signed processor reduces at its
true remaining clock to the product of actual packed cell weights and the staged residue value.
The continuation has the copied common header, both live pin and reference banks, and all
81 extended words available for certifying its actual directory and phase charges. -/
theorem jointPacket_signed_productWith (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (pub : Arg → Word w) (s : Bank w) (A : AdviceLayout)
    (gen : Fragment IO) (limit burst : ℕ) (hn : 1 ≤ n) (cap : TeamScales.width n (1/2) ≤ burst) :
    let P := (signedProgram id).program
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    let f := G.transferFrame u header dst
    let p := pack u
    let initial := processorMemory F w
    let value := nativeValue (processorMachine (signedProgram id) pub mac s F) limit burst (n^25)
    PacketFrame L f A p.entry.length w (fun _ => 0) (operand pub) →
    f.Fits w (pub 0).val → A.Fits f w (pub 0).val → ExtendedFrame.Fits w (pub 0).val A.dst p.entry.length →
    A.offset = adviceOffsetWith physical r 32 64 w n → p.bits.length ≤ A.count → starbase = A.dst+p.offset →
    readings initial (f.addr f.partner 0) ≠ 0 → jointBudget A.count w + f.readTicks+2 ≤ limit →
    f.Agrees (readings initial) → ∃ used b mb,
      used ≤ jointBudget A.count w + f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings pub) (readings mb) ∧
      (∀ j < header, readings mb (dst+j) = readings initial (f.addr f.partner j)) ∧
      (∃ booted, PacketFrame L f A p.entry.length w (readings pub) (readings booted) ∧
        (∀ i : Fin 81, booted ((pub 0).val+31+i.val) = p.extension i) ∧
        DiagonalTallyBits.WordsAt booted A.dst (p.entry.map wordBits) ∧
        (∀ i : Fin d, booted (starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
        (∀ i : Fin 31, booted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
        readings mb = f.copied (readings booted) f.header) ∧
      ∀ {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) b mb)
        (window : SignedStageWindow id pub mac gen n b mb pins used limit),
        letI (i : Fin k → Bool) := @Fintype.ofFinite (SignedPreps id pub mac gen n b mb pins i)
          (window.preparationFinite id pub mac gen n b mb pins i)
        ∀ (C : ∀ i (prep : SignedPreps id pub mac gen n b mb pins i), GeneratedCells gen n pub prep.val.2.2),
        (pub 0).val+15 < 2^w →
        (∀ i (prep : SignedPreps id pub mac gen n b mb pins i), let frame := CellDispatch.Frame.ofMemory pub prep.val.2.2
          frame.base+3*frame.count ≤ 2^w) →
        value = ∑ i : Fin k → Bool, ∑ prep : SignedPreps id pub mac gen n b mb pins i,
          pathWeight prep.val.1 * ((C i prep).product * tallyValue pub (install gen n mac)
            (cellBank pub (install gen n mac) prep.val.2.1 prep.val.2.2) prep.val.2.2 signedOccurrences
            signedOccurrences_deterministic) := by
  intro P mac G L F f p initial value scalar physicalRoom advice extended offset count star tag time good
  have result := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext header dst ibase hbase starbase
    pub mac s A (signedBody id) (signedBody_withoutAccept id) limit burst (n^25) scalar physicalRoom advice
    extended offset count star tag time
  obtain ⟨used,b,mb,spent,input,frame,copy,boot,valueEq⟩ := result.2 good
  refine ⟨used,b,mb,spent,input,frame,copy,boot,?_⟩
  intro k pins window C hf room
  have macEq : mac = install gen n mac := siteLibrary_installed gen n
  apply valueEq.trans
  conv_lhs => arg 3; rw [macEq]
  exact signedBody_bounded_product id pub mac gen n b mb pins window hn burst cap hf room C

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJoinedPrivateBank
section
/-! # The private bits and checked observations of the physically owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CellDispatch CellMacro.Generator CellSparse
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO} {Prefix : Fin teams → Type}
    {pub : Fin teams → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre)

/-- Identify the private bits of every issued native call with the actual
flat bank at the corresponding cell. The width includes both its internal
cables and the staged site words. -/
def bankEquiv {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c)) :
    J.Private ≃ ((c : Cell) → Fin (size c) → Bool) :=
  Equiv.piCongr number fun c => Equiv.arrowCongr (finCongr (width c)) (Equiv.refl Bool)

/-- Reading a transported bank digit gives the corresponding literal
private choice at its true cell and offset. -/
theorem bankEquiv_read {Cell : Type} (number : J.Cell ≃ Cell) (size : Cell → ℕ)
    (width : ∀ c, (J.cells c).privateWires = size (number c))
    (z : J.Private) (c : J.Cell) (i : Fin (J.cells c).privateWires) :
    J.bankEquiv number size width z (number c) (Fin.cast (width c) i) = z c i := by
  rw [bankEquiv,Equiv.piCongr_apply_apply]
  rfl

/-- The addressed physical word sequence presented to one signed sparse
checker, including the guessed private bank followed by the delivered
external data and its reported subtotals. -/
def bankAt (z : J.Private) (c : J.Cell) : ℕ → Bool :=
  lookup (List.ofFn (z c) ++ (J.cells c).external)

/-- Joint passing is exactly one successful guarded observation list
and truthful report for each actual cell. -/
theorem privateWeight_ne_zero_iff (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private) :
    J.privateWeight z ≠ 0 ↔ ∀ c, ∃ os, (J.cells c).directory.guardedObservations (J.bankAt z c) = some os ∧
      countsValid (J.bankAt z c) (J.cells c).directory.reportedCounts os := by
  unfold privateWeight
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr' fun c => ?_
  rw [(free c).weight_guarded]
  change (if _ then (1:ℤ) else 0) ≠ 0 ↔ _
  split_ifs with h <;> simp_all [bankAt]

/-- Every passing physical assignment has unit sign, regardless of the
field scalar identified by any one of its selected table positions. -/
theorem privateWeight_one (free : ∀ c, (J.cells c).directory.SignFree) (z : J.Private)
    (passed : J.privateWeight z ≠ 0) : J.privateWeight z = 1 := by
  have all := (J.privateWeight_ne_zero_iff free z).mp passed
  apply Finset.prod_eq_one
  intro c _
  exact ((free c).weight_guarded _).trans (ite_eq_left (all c))

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI
end
