-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
import OAI.Computability.BorderVNP.CubeISALocalRowLabelPrefix
import OAI.Fused.B0208
import OAI.Fused.B0253x1
import OAI.Fused.B0308x1

-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowLabelBoot
section
/-! # The native label, interval, powers and declaration prefix on the pinned cube

The memory entering the powers pass is the actual deterministic return of the
first two programs. Its low words still spell the copied broadcast and the
cube's physical scalar and address operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader
open private seq_assoc from OAI.Fused.B0208

/-- The secondary header and its dense claims precede the public label scratch. -/
theorem header_le_publicBase (a : CubeArena.Layout) : a.header.header ≤ a.publicBase := by
  have bank : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have endBank := (arenaExtents a).1
  have single : a.packetEnd+8+a.h = a.singleBank := rfl
  have bounds := a.separated
  omega

/-- Every returning label-and-interval trace preserves the low memory. In
particular the actual geometric cell count in frame word eleven survives. -/
theorem labelPrefix_preserved {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {r out : Bank w} {m result : Memory w} {es : List (TeamRAM.Event w)}
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es out result) :
    (∀ x < readings m ((pub 0).val+48), readings result x = readings m x) ∧
      readings result ((pub 0).val+11) = readings m ((pub 0).val+11) := by
  obtain ⟨_,_,_,actual,_,keep⟩ := labelPrefix_run pub mac r m fit
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) actual
  have start := fit.frame
  exact ⟨keep,keep _ (by omega)⟩

/-- Execute the label and directed-width programs and continue with the actual
power table and dense declaration. Every successful path sees the same selected
label memory and every rejected declaration has no such continuation. -/
theorem labelBoot_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelPass : Code := .seq LabelIndex.directoryProgram NativeIntervals.prepare
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical →
    (pub 0).val+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
    0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
    LabelPrefixFits (pub 0).val w (readings m) →
    ∃ tr mid selected, Runs pub mac labelPass r m tr mid selected ∧ traceCost tr ≤ labelTicks ∧
      (∀ x < a.publicBase, readings selected x = readings m x) ∧ BootPins pub f ext raw selected ∧
      TestRun pub mac (.block [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
        install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]) r m
        (labelTicks+publicBootCost a f.dst) (declarationInRange decl)
        (DecodedRows a (readings pub) f.dst decl (readings selected)) := by
  intro raw physical ext labelPass labelTicks pins eq frame stream alphabet blocks stride high fit
  have bounds := a.separated
  have pubRoom : a.publicBase < 2^w := by omega
  have lab : readings m ((pub 0).val+48) = a.publicBase :=
    pins.arenaOperand a old fresh G.length gates outputs width off ell rfl pubRoom
  obtain ⟨es,t,mt,prefixRun,clock,kept⟩ := labelPrefix_run pub mac r m fit
  have low (x : ℕ) (hx : x < a.publicBase) : readings mt x = readings m x := kept x (lab ▸ hx)
  have start := header_le_publicBase a
  have middle := pins.below (frame.trans start) (stream.trans start) low
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad decl
    middle eq frame stream alphabet blocks stride high
  refine ⟨es,t,mt,prefixRun,clock,low,middle,⟨?_,?_⟩⟩
  · intro valid
    obtain ⟨fs,u,mu,execute,ticks,rows⟩ := boot.complete valid
    exact ⟨es++fs,u,mu,seq_assoc.mpr (prefixRun.seq execute),
      (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock ticks),rows⟩
  · intro fs u mu execute
    have joined : Runs pub mac (.seq labelPass (publicBoot a.n (selectorWidth a.n a.K a.h))) r m fs u mu :=
      seq_assoc.mp execute
    cases joined with
    | atom ha _ _ => cases ha
    | seq rp rb =>
      obtain ⟨_,rfl,rfl⟩ := rp.unique_of_deterministic (show labelPass.deterministic=true by decide) prefixRun
      exact boot.sound rb

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowBootMinimum
section
/-! # Native least-coordinate check on the physical public declaration

The six secondary words read by the minimum program come from the actual
powers and header image. Its comparisons use the column sums of the received
words, with strict inequality for every earlier coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall

/-- Every claimed count on any returning range check fits the public cap. -/
theorem declarationInRange.row_le {n d cap : ℕ} {decl : Broadcast n d cap}
    (test : declarationInRange decl) (p : Sym2 (Fin d)) (j : Fin (n+1)) :
    readCode (cap+1) (decl.2 p j) ≤ cap := Nat.le_of_lt_succ (test.2 p j)

/-- The claimed coordinate equals the first minimizer of the actual declared column sums. -/
def declaredMinimum {n d cap : ℕ} (decl : Broadcast n d cap) : Prop :=
  readCode (n+1) decl.1 = (firstMinimum (fun j => ∑ p, readCode (cap+1) (decl.2 p j))).val

/-- Clock of the native least-coordinate verifier for a cube of dimension `n+1`. -/
def minimumCost (n : ℕ) :=
  CubeLengths.minSetup.slots+CubeLengths.pivot.slots+(n+1)*(CubeLengths.minBody.slots+1)+2

/-- All six words addressed by the minimum verifier, including the raw chosen coordinate. -/
theorem DecodedRows.minimumLayout (a : CubeArena.Layout) (p : Arg → ℕ) (saved : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a p saved decl before z) (axes : a.header.a = a.n+1) :
    CubeLengths.layout p z.mem =
      ⟨a.header.header+13,a.header.header+13+a.header.entries,a.header.entries,
       a.header.header+13+2*a.header.entries,a.n+1,readCode (a.n+1) decl.1⟩ := by
  obtain ⟨image,loaded,actual,claimed,index,_⟩ := decoded
  have entry (j : ℕ) (hj : j < 13) (hk : j ≠ 5) :
      z.mem (a.header.header+j) = a.header.value a.n (selectorWidth a.n a.K a.h) j := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ hj hk]
  have header : frameField p z.mem 63 = a.header.header := loaded.header
  simp only [CubeLengths.layout,header,Nat.add_zero]
  rw [actual,claimed,entry 2 (by decide) (by decide),
    entry 3 (by decide) (by decide),entry 4 (by decide) (by decide),index]
  simp only [Inputs.value,axes]

/-- The sixth instruction of public scheduling tests precisely the claimed first
minimum, preserving the entire decoded declaration and all addresses. -/
theorem DecodedRows.minimum_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : CubeArena.Layout) (saved : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (before : ℕ → ℕ) (r : Bank w) (m : Memory w)
    (decoded : DecodedRows a (readings pub) saved decl before (.ofWords r m))
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac CubeLengths.minimum r m (minimumCost a.n) (declaredMinimum decl)
      (CubeLengths.Kept (readings r) (readings m)) := by
  let l := CubeLengths.layout (readings pub) (readings m)
  have fields : l = _ := decoded.minimumLayout a (readings pub) saved decl before _ axes
  have dim : l.coordinates = a.n+1 := congrArg CubeLengths.Layout.coordinates fields
  have sums : l.totals = (a.header.decoder saved).totals := congrArg CubeLengths.Layout.totals fields
  have choose : l.chosen = readCode (a.n+1) decl.1 := congrArg CubeLengths.Layout.chosen fields
  have bank := (arenaExtents a).1
  have tail := (arenaExtents a).2.1
  have stop := (arenaExtents a).2.2
  change a.packetEnd+8+a.h ≤ a.powerBase at tail
  change a.header.header+13+2*a.header.entries+a.header.a ≤ a.packetEnd at bank
  have head : frameField (readings pub) (readings m) 63 = a.header.header := decoded.2.1.header
  have fit : CubeLengths.Fits w (readings pub) (readings m) := by
    refine ⟨by change (pub 0).val+63 < _; omega,by rw [head]; omega,?_,?_,?_⟩
    · change l.actual+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.claimed+l.entries ≤ _
      rw [fields]; dsimp only; omega
    · change l.totals+l.coordinates ≤ _
      rw [fields]; dsimp only; omega
  have actual : (fun j : Fin (a.n+1) => readings m (l.totals+j.val)) =
      fun j => ∑ p, readCode (a.header.cap+1) (decl.2 p j) := by
    funext j
    rw [sums]
    exact decoded.2.2.2.2.2.2 j
  apply (CubeLengths.minimum_run (mac := mac) r m fit).mono
  · change _+l.coordinates*_+2 ≤ _
    rw [dim]
    exact le_rfl
  · change CubeLengths.Least l _ ↔ _
    rw [CubeLengths.least_iff_first _ _ dim,choose,actual]
    rfl
  · exact fun _ h => h

/-- Both native public tests succeed on the canonical coordinate and local rows of
every physical selector tuple. -/
theorem broadcast_passes_minimum {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) :
    declarationInRange (broadcast b s select) ∧ declaredMinimum (broadcast b s select) := by
  let decl := broadcast b s select
  have checked : passesBroadcast b s select decl := (passesBroadcast_iff b s select decl).mpr rfl
  obtain ⟨i,code,correct⟩ := checked
  let D : LengthDeclaration n d := (i,fun p j => readCode _ (decl.2 p j))
  have rows : passesLengths b s select D := correct
  have bounds (p : Sym2 (Fin d)) (j : Fin (n+1)) : D.2 p j ≤ declarationCap n d blocks b h s :=
    (declared_entry_le b s select D rows p j).trans (cutWidth_le_cap b s select j)
  exact ⟨⟨code.trans_lt i.isLt,fun p j => Nat.lt_succ_of_le (bounds p j)⟩,code.trans (congrArg Fin.val rows.2)⟩

/-- Append the minimum instruction at its real block boundary. Both tests reflect
exactly the raw fields, and the returned memory still has the complete decoded row image. -/
theorem append_minimum {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : CubeArena.Layout) (saved : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (before : ℕ → ℕ) (r : Bank w) (m : Memory w) (front : List Code) (cost : ℕ) (valid : Prop)
    (started : TestRun pub mac (.block front) r m cost valid (DecodedRows a (readings pub) saved decl before))
    (nonempty : front ≠ []) (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (room : a.stop < 2^w) :
    TestRun pub mac (.block (front++[CubeLengths.minimum])) r m (cost+minimumCost a.n)
      (valid ∧ declaredMinimum decl) (DecodedRows a (readings pub) saved decl before) := by
  have run := started.seq (b := CubeLengths.minimum) (cb := minimumCost a.n) (ob := declaredMinimum decl)
    (Q := DecodedRows a (readings pub) saved decl before) (fun t mt d => by
      apply (d.minimum_run pub mac a saved decl before t mt axes primary room).mono le_rfl Iff.rfl
      intro z kept
      change DecodedRows a (readings pub) saved decl before ⟨z.reg,z.mem⟩
      rw [kept.1]
      exact d)
  refine ⟨?_,fun h => run.sound ((Runs.block_append_iff nonempty (List.cons_ne_nil _ _)).mp h)⟩
  intro good
  obtain ⟨es,t,mt,path,clock,h⟩ := run.complete good
  exact ⟨es,t,mt,(Runs.block_append_iff nonempty (List.cons_ne_nil _ _)).mpr path,clock,h⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupLayout
section
/-! # Public histogram and assignment arrays in the physical cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Tally

/-- Read the histogram on the physical product labels, incoming demands, and decoded dense rows. -/
def weightLayout (a : CubeArena.Layout) (frame axis : ℕ) : GroupWeights.Layout :=
  ⟨frame,a.header.header,a.header.d,a.n+1,axis,a.header.header+13+a.header.entries,
    a.header.volume a.n (selectorWidth a.n a.K a.h),a.groupWeights,a.cells,a.publicBase,
    a.demands,a.powerBase,a.alphabet,a.h*a.b,a.header.blocks⟩

/-- The group histogram, team totals, and ownership table share the length-only arena. -/
def teamLayout (a : CubeArena.Layout) (r : ℕ) : TeamNative.Layout :=
  ⟨r,a.header.d,a.groupWeights,a.teamTotals,a.ownerBase⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowLabelArena
section
/-! # The label and interval passes in the pinned cube arena

The incoming sparse tables determine the actual cable, delivery and cell counts.
The arena supplies the remaining nine words of the chooser and interval frame
through the jointly overlaid processor literal. A single high-water bound covers
all of these words and both scratch spans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM CubeHeaderInstall

/-- The chooser's contiguous scratch chain ends below the power table. -/
private theorem label_arena_order (a : CubeArena.Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.heads ≤ a.nodes ∧
    a.nodes ≤ a.demands ∧ a.demands ≤ a.cableMean ∧ a.cableMean ≤ a.dataMean ∧
    a.dataMean ≤ a.widthBase ∧ a.alphabet ≤ a.widthBase ∧ a.widthBase ≤ a.ordinalBase ∧
    a.ordinalBase ≤ a.powerBase := by
  have first := (arenaExtents a).1
  unfold Inputs.packetBase at first
  dsimp only [CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank,
    CubeArena.Layout.heads,CubeArena.Layout.nodes,CubeArena.Layout.demands,CubeArena.Layout.cableMean,
    CubeArena.Layout.dataMean,CubeArena.Layout.widthBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.powerBase]
  omega

/-- Recover the chooser and directed-interval room from the physical pin vector
and the counts in the published sparse frame. The only content-dependent bounds
are on the incoming sparse row names and their total encoded width. -/
theorem BootPins.labelPrefixFits {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame}
    {bits : List Bool} {m : Memory w} (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m) :
    let base := (pub 0).val
    let before := readings m
    let t := LabelIndex.layout base before
    LabelIndex.Endpoints t before → t.cableCount = a.cables → t.cells = a.cells →
    t.cables+t.cableCount*3 ≤ a.publicBase → t.deliveries+t.deliveryCount*7 ≤ a.publicBase →
    base+58 < a.header.header → 0 < a.header.d → a.stop < 2^w →
    LabelIndex.wordEnvelope a.alphabet (LabelIndex.inputWidth t before) < 2^w →
    LabelPrefixFits base w before := by
  intro base before t ep count cells cab del frame positive top env
  obtain ⟨header,labels,heads,nodes,demand,cable,data,alphabet,widths,ordinals⟩ := label_arena_order a
  have endPower := (arenaExtents a).2.2
  have field (k v : ℕ) (eq : a.operand k = some v) (le : v ≤ a.powerBase) : before (base+k) = v :=
    pins.arenaOperand a old fresh profile gates outputs width off ell eq (by omega)
  have p48 := field 48 _ (show a.operand 48 = some a.publicBase from rfl) (by omega)
  have p49 : t.heads = a.heads := field 49 _ rfl (by omega)
  have p50 : t.nodes = a.nodes := field 50 _ rfl (by omega)
  have p51 : t.data = a.demands := field 51 _ rfl (by omega)
  have p52 : t.cableMean = a.cableMean := field 52 _ rfl (by omega)
  have p53 : t.dataMean = a.dataMean := field 53 _ rfl (by omega)
  have p56 : t.labels = a.alphabet := field 56 _ rfl (by omega)
  have p57 : before (base+57) = a.widthBase := field 57 _ rfl (by omega)
  have p58 : before (base+58) = a.ordinalBase := field 58 _ rfl (by omega)
  have alloc : LabelIndex.Allocated t := by
    refine ⟨by omega,by omega,?_,?_,?_,?_⟩
    · rw [p49,cells,p50]; rfl
    · rw [p50,count,p51,Nat.mul_comm a.cables 8]; rfl
    · rw [p51,cells,p52]; rfl
    · rw [p52,p56,p53,← pow_two]; rfl
  refine ⟨ep,alloc,p56 ▸ pow_pos positive _,?_,?_,?_,?_,by change LabelIndex.wordEnvelope t.labels _ < _; rwa [p56],?_,?_,?_⟩
  · rwa [p48]
  · rw [p48]; omega
  · change before (base+48)+t.cells ≤ t.heads
    rw [p48,cells,p49]; rfl
  · change t.dataMean+t.labels ≤ 2^w
    rw [p53,p56]; exact (show a.widthBase ≤ 2^w by omega)
  · change before (base+48)+t.cells ≤ before (base+57)
    rw [p48,p57,cells]; exact (show a.heads ≤ a.widthBase by omega)
  · change before (base+57)+t.labels^2 ≤ before (base+58)
    rw [p57,p56,p58]; rfl
  · change before (base+58)+t.cableCount ≤ 2^w
    rw [p58,count]; exact (show a.powerBase ≤ 2^w by omega)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupRoom
section
/-! # Address and word bounds of the native histogram and team assignment

The histogram writes above both its claimed-row input and the data returned by
the label chooser. Each team's total and each group's owner occupy their own
intervals above the histogram. The aggregate scaled load bounds all histogram
words before the allocator runs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube Finset

private theorem groupIntervals (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.demands ∧
    a.demands+a.cells ≤ a.powerBase ∧ 2*a.alphabet ≤ a.powerBase ∧ a.pairDirectory ≤ a.stop := by
  have header := (arenaExtents a).1
  have ⟨raw,single,vertex,_,_,_⟩ := a.separated
  have twice := Nat.le_self_pow (by decide : 2 ≠ 0) a.alphabet
  refine ⟨by omega,?_,?_,?_,?_⟩
  · unfold CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
      CubeArena.Layout.dataMean CubeArena.Layout.cableMean
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  · unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega

private theorem groupPointers (a : CubeArena.Layout) :
    a.powerBase+(a.n+1) = a.groupWeights ∧ a.groupWeights+a.header.d = a.teamTotals ∧
    a.teamTotals+a.teams = a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem row_before_public (a : CubeArena.Layout) (frame axis s t : ℕ)
    (axes : a.header.a = a.n+1) (valid : axis < a.n+1) (hs : s < a.header.d) (ht : t < a.header.d) :
    (weightLayout a frame axis).rowAddr s t < a.publicBase := by
  have minLt := (min_le_left s t).trans_lt hs
  have maxLt := max_lt hs ht
  have row : min s t*a.header.d+max s t < a.header.d*a.header.d := by
    have step := Nat.mul_le_mul_right a.header.d minLt
    rw [Nat.succ_mul] at step
    omega
  have cell := Nat.mul_le_mul_right (a.n+1) row
  rw [Nat.succ_mul] at cell
  have head := (groupIntervals a).1
  unfold CubeHeaderInstall.Inputs.packetBase at head
  have count : a.header.entries = a.header.d*a.header.d*(a.n+1) := by simp [CubeHeaderInstall.Inputs.entries,axes]
  change a.header.header+13+a.header.entries+(min s t*a.header.d+max s t)*(a.n+1)+axis < a.publicBase
  omega

/-- The checked aggregate histogram bounds every intermediate group sum.
The compact rows, chosen labels, and incoming demands all precede the histogram. -/
theorem weightFits_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (valid : axis < a.n+1)
    (high : a.stop < 2^w)
    (mass : ∑ i ∈ range a.header.d, (weightLayout a frame axis).weight mem i < 2^w) :
    (weightLayout a frame axis).Fits w mem := by
  let l := weightLayout a frame axis
  obtain ⟨head,labels,data,_,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have square : a.header.d*a.header.d ≤ a.header.entries := by
    change _ ≤ a.header.d*a.header.d*a.header.a
    apply Nat.le_mul_of_pos_right
    omega
  have hdr : a.header.entries ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  refine ⟨alphabet,by change a.header.d*a.header.d < 2^w; omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    change s < a.header.d at hs
    change a.groupWeights+s < 2^w
    omega
  · intro s hs t ht
    exact (row_before_public a frame axis s t axes valid hs ht).trans (by omega)
  · intro c hc
    change c < a.cells at hc
    change a.publicBase+c < 2^w
    omega
  · intro c hc
    change c < a.cells at hc
    change a.demands+c < 2^w
    omega
  · intro s hs t ht u _
    have row := row_before_public a frame axis s t axes valid hs ht
    change (weightLayout a frame axis).rowAddr s t ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.publicBase+c ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.demands+c ≠ a.groupWeights+u
    omega
  · intro s hs
    exact (single_le_sum (f := l.weight mem) (fun _ _ => Nat.zero_le _) (mem_range.mpr hs)).trans_lt mass

/-- Frame reads, the power lookup at the selected axis, and twice the label
alphabet all fit; the histogram bounds the remaining intermediate products. -/
theorem weightSetup_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (primary : frame+112 ≤ a.header.header) (valid : axis < a.n+1) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (fit : (weightLayout a frame axis).Fits w mem) :
    (weightLayout a frame axis).SetupRoom w := by
  obtain ⟨head,labels,data,twice,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have hHead : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  apply GroupWeights.Layout.setupRoom_of_fits fit rfl (Nat.succ_pos _)
  · change frame+75 < 2^w
    omega
  · change a.header.header+7 < 2^w
    omega
  · change a.powerBase+axis < 2^w
    omega
  · exact million
  · change 2*a.alphabet < 2^w
    omega

/-- The native assignment's two writable intervals are disjoint and follow
the exact range of input group words. -/
theorem teamAllocated_of_arena (a : CubeArena.Layout) (w r : ℕ)
    (teams : a.teams = r+1) (high : a.stop < 2^w) : (teamLayout a r).Allocated w := by
  have stop := (groupIntervals a).2.2.2.2
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  constructor <;> dsimp only [teamLayout] <;> intros <;> (try have hj := (‹Fin (r+1)›).isLt) <;> omega

/-- The fixed scale constant and the scaled volume fit before either capacity
division. All team total addresses come from the actual allocated table. -/
theorem budgetFits_of_arena (a : CubeArena.Layout) (w frame r X : ℕ)
    (teams : a.teams = r+1) (primary : frame+112 ≤ a.header.header) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (scaled : 1000000*X*(r+1) < 2^w) :
    (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fits frame w := by
  have head := (groupIntervals a).1
  have below := a.separated
  have ext := (groupIntervals a).2.2.2.2
  have hh : a.header.header ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  refine ⟨?_,million,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt scaled,scaled,?_⟩
  · have pub := below.2.2.2.1
    have pair := below.2.2.2.2.1
    have endCell := below.2.2.2.2.2
    omega
  · intro i hi
    change i < r+1 at hi
    change a.teamTotals+i < 2^w
    omega

/-- The full primary frame survives all group-weight, team-total, and owner
stores, including the frame fields subsequently read by the guard. -/
theorem groupFrame_before (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header) :
    frame+112 ≤ a.groupWeights ∧ frame+112 ≤ a.teamTotals ∧ frame+112 ≤ a.ownerBase := by
  obtain ⟨head,labels,data,_,_⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,_⟩ := groupPointers a
  unfold CubeHeaderInstall.Inputs.packetBase at head
  omega

/-- Every addressed primary field lies outside all three scheduling arrays. -/
theorem groupFrame_ne (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header)
    (k : ℕ) (hk : k < 112) :
    (∀ i, frame+k ≠ a.groupWeights+i) ∧ (∀ j, frame+k ≠ a.teamTotals+j) ∧
      (∀ i, frame+k ≠ a.ownerBase+i) := by
  obtain ⟨hw,ht,ho⟩ := groupFrame_before a frame primary
  exact ⟨fun i => by omega, fun j => by omega, fun i => by omega⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupRawRoom
section
/-! # Histogram bounds before the physical row checks

Every ordered symbol pair can charge at most one group, and every delivery
charges exactly one group. These facts give a uniform upper bound for all
in-range declaration streams, including those rejected by the later row checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Finset

private theorem rowCharge_sum_le (l : Layout) (mem : ℕ → ℕ) (cap q : ℕ)
    (positive : 0 < l.groups) (hq : q < l.groups*l.groups)
    (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.rowCharge mem q s ≤ cap+l.selectors := by
  have hs := (Nat.div_lt_iff_lt_mul positive).mpr hq
  have ht := Nat.mod_lt q positive
  rw [sum_eq_single_of_mem (q/l.groups) (mem_range.mpr hs)]
  · unfold Layout.rowCharge
    split
    · exact Nat.add_le_add_right (row _ hs _ ht) _
    · exact Nat.zero_le _
  · intro s _ diff
    simp [Layout.rowCharge,Ne.symm diff]

private theorem dataCharge_sum (l : Layout) (mem : ℕ → ℕ) (c : ℕ) (positive : 0 < l.groups) :
    ∑ s ∈ range l.groups, l.dataCharge mem c s = mem (l.demands+c) := by
  have pos : l.symbol mem c < l.groups := Nat.mod_lt _ positive
  rw [sum_eq_single_of_mem (l.symbol mem c) (mem_range.mpr pos)]
  · simp [Layout.dataCharge]
  · intro s _ diff
    simp [Layout.dataCharge,Ne.symm diff]

/-- A legal but incorrect declaration can change each incident row word by at
most the cap. It cannot duplicate a cell's incoming demand across groups. -/
theorem histogram_mass_le (l : Layout) (mem : ℕ → ℕ) (cap : ℕ)
    (positive : 0 < l.groups) (row : ∀ s < l.groups, ∀ t < l.groups, mem (l.rowAddr s t) ≤ cap) :
    ∑ s ∈ range l.groups, l.weight mem s ≤
      1000000*(l.groups*l.groups*(cap+l.selectors) + ∑ c ∈ range l.cells, mem (l.demands+c)) + l.groups*l.raw := by
  have shared : ∑ s ∈ range l.groups, l.sharedTotal mem (l.groups*l.groups) s ≤
      l.groups*l.groups*(cap+l.selectors) := by
    unfold Layout.sharedTotal
    rw [sum_comm]
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (fun q hq => rowCharge_sum_le l mem cap q positive (mem_range.mp hq) row))
  have data : ∑ s ∈ range l.groups, l.dataTotal mem l.cells s = ∑ c ∈ range l.cells, mem (l.demands+c) := by
    unfold Layout.dataTotal
    rw [sum_comm]
    exact sum_congr rfl (fun c _ => dataCharge_sum l mem c positive)
  simp only [Layout.weight,TeamNative.scaledWeight,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,data]
  omega

end Cube.GroupWeights

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical Finset

/-- The actual accepted bit decoder places in-range row values at the exact
addresses used by the histogram's sorted-pair reads. -/
theorem histogramRow_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (s : ℕ) (hs : s < a.header.d) (t : ℕ) (ht : t < a.header.d) :
    z.mem ((weightLayout a frame axis).rowAddr s t) ≤ a.header.cap := by
  let i : Fin (a.n+1) := ⟨axis,valid⟩
  let u : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let v : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have order : u ≤ v := (min_le_left s t).trans (le_max_left s t)
  have rows := decoded.2.2.2.2.2.1 u v i
  rw [CubeLengths.entryOrder_val,ite_eq_left order] at rows
  have word := rangeOk.2 (Sym2.mk u v) i
  have eq : z.mem ((weightLayout a frame axis).rowAddr s t) = readCode (a.header.cap+1) (decl.2 (Sym2.mk u v) i) := by
    simpa only [weightLayout,GroupWeights.Layout.rowAddr,CubeHeaderInstall.Inputs.decoder,u,v,i,Nat.add_assoc] using rows
  omega

/-- The reserved pair views dominate every in-range row and selector word.
The two raw endpoints of an ordered wire contribute to at most two groups.
Consequently the full histogram fits a fixed multiple of the actual allocation
plus its incoming demand, independent of the correctness of the claimed lengths. -/
theorem rawHistogram_le (a : CubeArena.Layout) (pub : Arg → ℕ) (saved frame axis : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) (before : ℕ → ℕ) (z : NatState)
    (decoded : DecodedRows a pub saved decl before z) (rangeOk : declarationInRange decl)
    (valid : axis < a.n+1) (positive : 0 < a.header.d) :
    ∑ s ∈ range a.header.d, (weightLayout a frame axis).weight z.mem s ≤
      1000000*(a.stop+∑ c ∈ range a.cells, z.mem (a.demands+c)) + 2*a.stop := by
  let l := weightLayout a frame axis
  have sum := GroupWeights.histogram_mass_le l z.mem a.header.cap positive
    (histogramRow_le a pub saved frame axis decl before z decoded rangeOk valid)
  have ⟨_,_,vertex,publicLe,views,endCell⟩ := a.separated
  have stride : a.header.cap+l.selectors ≤ a.pairStride := by
    unfold CubeArena.Layout.pairStride
    dsimp only [l,weightLayout]
    omega
  have shared := Nat.mul_le_mul_left (a.header.d*a.header.d) stride
  rw [pow_two] at views
  have bound : a.header.d*a.header.d*(a.header.cap+l.selectors) ≤ a.stop := by omega
  let bc := a.header.blocks*(a.h*a.b)
  let q := a.alphabet/a.header.d
  have first : a.header.d*q ≤ a.alphabet := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have raw : a.header.d*l.raw ≤ 2*a.stop := calc
    _ = bc*((a.header.d*q)*(2*a.alphabet-q)) := by
      dsimp only [l,weightLayout,GroupWeights.Layout.raw,bc,q]
      ring
    _ ≤ bc*(a.alphabet*(2*a.alphabet)) :=
      Nat.mul_le_mul_left bc (Nat.mul_le_mul first (Nat.sub_le ..))
    _ = 2*(a.alphabet^2*bc) := by ring
    _ ≤ 2*a.stop := by
      have reserve : a.alphabet^2*bc ≤ a.vertexBase := Nat.le_add_left ..
      exact Nat.mul_le_mul_left 2 (by omega)
  change _ ≤ 1000000*(a.header.d*a.header.d*(a.header.cap+l.selectors)+
    ∑ c ∈ range a.cells, z.mem (a.demands+c)) + a.header.d*l.raw at sum
  exact sum.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)) raw)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end
